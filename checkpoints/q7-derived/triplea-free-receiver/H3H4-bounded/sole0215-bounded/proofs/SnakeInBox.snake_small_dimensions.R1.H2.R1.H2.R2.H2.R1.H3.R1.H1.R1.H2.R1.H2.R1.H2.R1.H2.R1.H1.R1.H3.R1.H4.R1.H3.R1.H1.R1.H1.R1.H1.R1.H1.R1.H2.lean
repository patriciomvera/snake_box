import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469895)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1322240c809)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21bc34851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c4688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3043085109211421842083) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x42004)) (.fork (leaf 0x1141a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbb56f238)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1822fc58841)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b22844c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3346588d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x20238450861)) (.fork (leaf 0x13a2344280d) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d642c6)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3746685d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b235c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x3a06c0a813)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1762cc51893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1181c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a26c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x43)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3346284d)) (.fork (leaf 0x108175) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1822844c891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394718c5)) (.fork (leaf 0x15e23c4380f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb85692d0)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15222442809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e21c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c237c68861)) (.fork (leaf 0x15626c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2cc51893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6388f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5a034)) (.fork (leaf 0x1c62cc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc21741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d639c71863)) (.fork (leaf 0x11318d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b886)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1422744c895)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e234464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229442825) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1101bf)) (.fork (leaf 0xee19c31847) (leaf 0x121892))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1131ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846c861)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb4561234)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x15229444885)) (.fork (leaf 0x1622bc5588f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a233464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x73)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x10b133) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c230450821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10615d) (leaf 0xba56d2d8)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d234464849)) (.fork (leaf 0x10716f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c49853)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x16e2a453887) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c828))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c51827) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc28831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb0559232)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x113183) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbbd70238)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17626c1d81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c234464891)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11e80c)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237450861)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11a884)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746689d)) (.fork (leaf 0x18e23c44887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c2344668c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x64048)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x820f41882d)) (.fork (leaf 0x1762ac5182b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1e43b867) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422444788d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xb956b2d4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47687d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19226448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822c454891) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c49853)) (.fork (leaf 0x10117b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x9211404805)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2644b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc458123c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2644b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1622a4538a5) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c436851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x14227c4d88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c50861)) (.fork (leaf 0x13a23445885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x18210418821) (leaf 0x5d03a)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13225444819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c228430821)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3346284d)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d638c51863)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13222442809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x16e25c1b817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x20238468861)) (.fork (leaf 0x15a27446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb4d622c2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a25446885)) (.fork (leaf 0x17e2c45788f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbfd7823a)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x12621441803) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c888)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc36869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a453827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc6585308)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x116a2b)) (.fork (leaf 0x19623c4688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x110a1f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe21a428849)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x4c018)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644b819) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a32c4684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1422744d895) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13222443885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225442815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a25449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11d80a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762ac5188b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x10a175) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da394718a5)) (.fork (leaf 0x19e23c4380f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d2344648c5)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x15226448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1e2304588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x3205404805)) (.fork (leaf 0x15229c51827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1131a7) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b428831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023846f861)) (.fork (leaf 0x1962ac4788b) (leaf 0x108609264))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc49833) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x105177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 73, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822c450841)) (.fork (leaf 0xf21c434849) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644a819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c236464899)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c23045089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ce38c51863)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7567236)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2324638c5)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b452885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc257d23c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31827) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da344668cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450861)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb45612c0)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1141fb)) (.fork (leaf 0x17626c4981b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231444885)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf3)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1101f7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6989b)) (.fork (leaf 0x11621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x820fc1e83b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f4788c1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10915d) (leaf 0x11c808)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b634c49853)) (.fork (leaf 0x10c17b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5a09406805)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13225c49817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc5d84306)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4988b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x115183) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc21742884d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1be33c6588f)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x54028)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x820f41081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1e43a855) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ca38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce31c43847)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444887) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1c234464851)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11e88c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x16e25c43817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c236468861)) (.fork (leaf 0x13a24446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb3d60234)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10f1fb)) (.fork (leaf 0x1b62744d81b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c43883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x6604c)) (.fork (leaf 0x15229451885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23a454869)) (.fork (leaf 0x16a25449885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xbe57523a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1622844888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10215d) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2364688c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f46e87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a448889) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1e2304588a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1b635c69853)) (.fork (leaf 0x102a03) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x107145) (leaf 0x11221404805)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13225c49887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19a23445885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108177) (leaf 0x1298a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x60040)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xde1b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1111d9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c628c31823)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da3346288d)) (.fork (leaf 0x105175) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19e23c4580f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b2344648c7)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444885) (leaf 0x131832))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622b454891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2a04c02803)) (.fork (leaf 0x16a29442825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13225c4a819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c23045089f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4581b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x18e29c47887) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466851)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2644a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc057923a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xa213424845)) (.fork (leaf 0x1622b45588d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4708c1)) (.fork (leaf 0x1121a1) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbad6e238)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1922a444809) (leaf 0x106605408))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16e2d459893) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2a453887) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc6d8630a)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314409fcc31027f30cc09fcc27027f30a409fcc1f027f303c09fcbff027f2fb409fcbe5027f2f9c09fc13f04db19ac56240b5807202d613080b584d602d613280b584d202d613180b584ce02d601b80b5816a09b607e826d986a09b65e2826d989e09b65ed826d98d609b65f7826d989609b6600826d986209b66088c20807300e4136c267184500e601c826d84c6304a01cc269007300e4601426984ca09a61348bf284cb0994136c26b17b90996130826584ca2f2a130c25f04c309845d7425f974e097e1108ba881fb316407ec0fd18ad008e011825f84ce097e131825f8072097e134825f84d6097e132825f98da097e637825f98ae097e62c825f806e097e627825f816a097e61a825f9846097e609825f9806097e5f9825f97ba097e5e480fd977603f65808bbc816b316405acc57016b309c05acb17185100de62c803798ae00de61e8037963630fa011c023006f09a401bc039006f099c01bc263006f09ac01bc261006f314c01bcc55006f30f401bcc3f006f02d401bcbdd006f2fcc01bcc03006f304c01bcc23006f30d401bcc37006f309c01bcc29006f308401bcc11006f300401bcbef006f2f6c01bc03701fb2ebc07ecbc501fb2eec07ecbbd01fb03f412fc61d158500de5d38037806e2ea205ac265016b098405acbc9016b2f2c05acbbd016b2ebc05ac0b51751008e12f802384ce008e13180238072008e134802384d6008e132802384c2008e12e80239872008e61d8023984e008e61180239826008e601802397e2008e5f9802397ca008e5ee80239792008e5e580239776008e5d88023804609b65c98b9884d309ac134c26917bd09ae5e9826b84562f5212fc26704bf097c6124267982e099e0018c1884bf098c12fc25f1829098e6038263845a302212fc03904bf097c602403984da00e6134803997ea00e65fb803997ca00e65ef803997a600e601c8bd484bf097c131c26d17f1097e131825f84be2f8a131c26704c7098c5e8426784d6099e1338bb884d709bc135c26b174909be7c8826f9f1e2e42136c25f04db09a45f0425f84c6097e12f8bce84c7099c131c263176d099e135826784ce2e8a135cf8f04d73e345c7426984be09a61328bcc84bf098c12fc25f1769098e133826384c62e82133cf8d04cf3e2c5c6426584be09961308bb284bf098c12fc25f173d098e7c582639f122e2a130c25f04c309745ce425f9f12097e7c38b8884bb3e1c12ecf85170d096612c8f4c84b73d2c12ccad91e91002e0058e2684af002c71242558016388a126c00b1c4108f670f800b95a2386a004c00900172d54005423b801208ee5a9800a800f0024003cb51001500160028007969e001a11cc00504732d340034237800a08de5a58006846b002411acb2f0015000e00280039626001a000c00100072c340014233800208ce5858002845f0004117cb09000508b6000822d960e000a115c00104572c0c00142218002088657f8002843b2b6c10ecad315d5086656c821995a22ba210bcad3042f2b6c573421595a2085656c8ae48427279c005421193ca002a107c9e3001508364f0800a8417277c00541fd93ba002a0fcc9d9001507de4e3800a83e3271400541e79386002a0f1c9c10015077e4df800a83b326f400541d7936a002a0e7c00b039f26b400441cd801607364d580088397002c0e5c9a90011071600581c5934a00220dfc941000d06e649f8006836f24ec00341b59272001a0d8c937000d06be49a8006834b24c400341a3923a001a0d0c91b000d067e48c8006833b245c003419b922a001a0ccc913000d065e4888006832b243c0034193921a001a0c7c90b000d061e483800682ef240c003417391fe001a0b7c8fd000d05ae003816b91f600120b4c00702d323e40024167800e059e47b800482cb001c0b2c8f50009058e003816391e600120b0c8cd0005057e46480028297231c0014145918a000a0a0c8c3000504de3b18002826b1d8400141338ebe000a098c759000504be368800a825b1b3c00541298d9a002a093c6cb00150496364800a82471b1c00541218d8a002a08ec6c30015046e348800282331a3c00141178d1a000a08ac5cb000d04362e48006820f171c00341058b8a001a081c5c3000d03fe2e0800681ef16fc00340f58b7a001a078c5bb000d03862db800281af162c00140c18b12000a05fc581000502f62af80028177157400140b98ab6000a05bc559000502d62a98002816710f400440b188760022057c439001102ae21b8008815310bc00440a7882e0022052c4130011028e20880088143103c004409f8806002204ec4010011026e004809b87fa002a04cc00901330fdc00540978012025e1fa800a812b0e3c0024093871a0012048c38b000902061c4800480ff0e1400240798706001203bc381000901ce1be800480e30dec002406f86f20012036c371000901ae1b7800480d30014034c363000d019e0d0800880cb0674004406383360022030c1950011017e0b4800080b702fc0024059817a0012028c0b70009013e05a8004809b02bc00240498002012604f8002808f0004023c09d0005011600080458136000a021c001008702540014041800201060498002807f000401fc091000500f60378000807701ac000403980ce000201bc047000100ae0208000805300fc000402780760002012c0390001) (ReplayFast.packedGroup 6 0xe9e1b383a78ef62b321cdc36b093d0c5e5658317862e1f321ccc5e707331b8c3d64391851a0e46111839188a207fa125c24b159500c6560803195fa00c60188ac0870f0e1c7674385870a3c6a1c7c3871da10e361c38ed287170e1478e43898ca61a0a1c3cecb070f08e476643859e2e0e1611d8f1887070d941c1c21707071dfc3d643318e5a0cc21c0c3bd07030e541f7437f85420dfe565837f85420dfe154837f959a0df63bd87ca868f0d1c770437b868e3b8a1bcc3471dc90dde778837787963bca1b9cf3706e711c479c43718ff20dc63ff837190020dc6565837195be0dc625c824a86df2b141b7c36506df085c1b7c6490d010db6003840c86d711941b5c45d04310da63ff883686cf1fc456643658baa0d962f6821684a7094c5654363846e0d8e253837486bf12dc1afc23906bd0d8632a8acc86bf0f041bf43598ff220da1aac807106d06ce37e81b383662b2a1a9c94506a7253c10b43479dba0d1e0028ede868b1acc4184343945a2b2217fc73505fd0cfe15082d8867b2b3c19ec18b059d0cee4a5833b92b6085a19cc779158d0cde0d183378c120cde0ce833795960cde1508335954e2b7a198c72904390cb6066832d8bc20cb62ed832d82a201c60428ac080d70134035c07100d701ac1f440a7814e0862194c59f116d0c9e02b83278ae22b02038c3eb00e30fa4038c071064f01dc10a431988560c62192ca03064b115456b418383060c963538ac486470fbc191cb4707d50c8624f83219692126a078c0f1042d0c7e565831f8f9a0c7e3e3831f8efe0c760ce82168637259c10b431986ae126a18bc2f9062b1bec10e43138c261f2a188c8d515ad0c3e216830f958e0c362bc871a861306b40ff43078d660c1e355830795860c1e5628307810e0c1e0648150860b139c182ca5315bd0c0e566830394960c0e33087f0860314d456f42ff8e720bfe0e482ff843a0bfe11d821885fb178431942fb8a662b7a17ccacb05f31bc417cc77d0f990bde56782f7850620c217ac18105eb0614178c831159d0b8e7c18f9284cb099475442dd84ca3a9a16dc2651d490b4e1328ea2816b02d46ae42cb816a356a162c0b51ab10b0605a8d56857f02d46aa42bd816a354a011c02319d903ee07d8cd8857703ec66b42b781f6335215ac0fb19a50ace07d8cd084d309a465842b184d232ba157c26919590ab61348caa855709a465440398072327a153c0391939035606a8c80854b035463f413f827e312214fc13f188d03460688c2c853b0344615426784ce307214dc2671835098e1318c0c8533098c605413982722ff2047c08f17d50a5e0478be884d709ac5ec429584d62f5a12fc25f17590a4e12f8baa84bb09745cd428984ba2e62143cf8517090a165608285805a0a16576802e85071ad4141c17d15850a0641b8ace806b00d4560427f89722b2a128c251159509f6215827d86ae09f6228827d8446126213dc18b04f7060413dcac304f72b1413dc57904f7176c319427995a609e6560827995ae09e6176884e84ef1bcc13bc703043909d65218a8484df118c137c46b0431099674f826580023a8205acd4f016b08cc6a8403981aa00e66428039807202d2130c0ed04c303bc130cacb04c30854130c61904c308dc10b40d5827e035606a82608073035401cc03918a104fe068813f827e30ba06ac13f01ab099461940d1984e034661480cd819a034656280d18bbe03462f580d1958603460688ac0819b0354066c0cd04df2b04137c5e315850986626826198ca09866338261806e311a09fc13f04c3099c60f413f827e09861318c0e827f04e409fc26117fd04e60478139827e2fb2047cbe5011f2f9c045c08f01172b14045c5a10117022c560402381f6008e0118cda81f7333407dc235199d008e01180fb807203ee13280fb999203ee65a80fb996e03ee13980fb827203ee63480fb989e03ee62880fb987a03ee61f80fb986203ee61380fb985203ee07d826f8c362b0a09cc2690273008c09cc13f0273098409cc2630273099409cc2670273332409cc2730273332c09cccb1027309c409ccc9d0273320c09cc26f02732fb409ccbff027304e413acc0f04eb307c6194273996e09ce65a827398ae09ce58f8c5884e332dc138ccb504e3322c138cb2b191904e609f813984c204e6131813984ce04e665b8139996a04e66418139990a04e6638813998e604e66328139989a04e6137813997da04e65ff8139981e04e660f8139985e04e66138139985204e609c82718cc62b12137cc7304df31c4137ccb704df32d4137cbe504df2f9c137c13b04df1994562402384d2008e0118cb284d33294134c22f194d008e011826984ca09a601c8269994209a66518269991609a6646826984d209be618826f98a209be05a826f990609b6638826d964631ca05ac0b518d109a66468269991609a66138269963230a201cc265007300e461b426584ca09a61338c2084cb0994134c26318210996130826584d23002011c13f0045098609f826184ca2fba09fc13f04c309ac5ed413f84c204fe12f813f84ba04fe5e2813f978e04fe5dd813f977a04fe5d6813f973204fe5c9813f95ee2e52011c023027f099409fc269027f00e409fc267027f098c09fcc89027f02d409fcc69027f321c09fcc73027f31c409fcbef027f300409fcc11027f308409fcc37027f)) (q (ReplayFast.packedGroup 6 0x1182246c463091b2b14246c3a9091b0614246c151091b0fbc246c48d099b1cb4566448d842612360fe848d86ba12361a7848d86ae123656a848d958a12361d4848d85221236233848d8126123622f848d88d2123624684cd87c2133624884cd8186133603784cd8952137225ecac5097b022c25ec5a3097b0f8425ec0c91581118e108846383fa118e1a7846395ae118e2528463899a118e56184638426118e1ae846386ae118e56a846389a2118e5608463899e118e421846389ae118e23184bd851a12f656784bd897a139625584e582a2139610684e587fa139656684e59592139625684e59596139607584e581b6139610a84e5870213961ca84e595be13961f784e58ffe13961df8aa489af0e7c26bc0cf06c5133e56b84cf9182133e33b88bc895b2b34256c7f90959118e109846383fa118e1ae8463869e118e1ab846395aa118e26884639582118e26684639586118e108846395ae118e2528463899e118e26b846389ca118e04584638b4a118e33884638982118e22f84638672118e1048463835a118e2318acc89cb084c272c1fd09cb0d74272c34f09cb2b5c272c95f0891130622f84c089af084426bc21309af07f426bc35d09af0d3c26bc35709af2b5426bc4d109af2b0426bcad709af129426bc4c509af1cb456644d195ae13462cf84d1908222f2267cacf099f088c19e44cd83fa13361a784cd8422133656b84cd894a133625584cd8d46133656784cd851a133611182ce891b0a4424644cb800a085a264cf57099312ec7ac44c78352131e0d5836a898b0a34262c45f098b088c260c451040d12f633284bd8cce1122233cac508cf2b5c233c15508cf055c233c08b08cf2be423344b38f5a2b22258cf791ef512be1d38aca895b1dec1b344ab832212ae3568ace894b257c54244978ef610c2247c63715851236228848d86ba12361ab848d840612362348ad4891730f4245c60b187d028624e80a18142126223fccef08ff1bf4678443b8df22b8a103c43b040d11a60468468885b10b456e447d95f2055223dcad708f722ec23dcb75117111e61cb84798742085223bc549158111d656f8475880611c2239c26b011d11c65548ade88d738a4235c84d1c5511a656b8469811611a60428467917a119e4208ac088b7119c22444578bf2115e304821682a307f40a8c21102a326840a8c99502a3054454242098402082659b820888ab022c22ac08d08910c1e5558ade82a3116c0a8c151044b0894183c339159d054622d815187fe0546109815183fa05464ca8151933e054622b8151889205461d18151965a05464d0815188aa054611181518d5605461838151958e0546562815195820546046815182a211a60668469959211a6371846988c62b3222dc21308b707f422dc99508b7267c22dc45708b7112422dc45b08d30ffc234c45f08d311a4235cac508d70234235c20308d71cb456644698d56115222bc08b08af1d2422bc45f08af115c234c22907ff0a341ffc29107ff0ffc5674229845211a6228820288af1d2422bc45f08af022c22bcb2d08af268422bc45108af115422bc6ab08af2b1422bc3a908af0a4422bc45708d30f84234cac108d30334234cac908d3080c234c20108d3088c234c6ef08d3118c566446795ae119e5af88c088c72b24231c83708c31f4c3d6445f8e722b3222acacf08ab0a3422a44578116115e59684578752115e33c84578522115e1f084578192115e56184578d66115e5678455844611565678455965a0b3a224c8bb15ad111e5528ade888718d4561443f8d462b1221ecac7087b1b7c21ec56f0e350cce56b8333865e0cce57e833288772bec1014439877a10e61e08214886f021421bc1a903fd10d65618433880e10ce075810a861f10ac187c30f15a90a0e14184338752055a218cacb08631fe43e644079586101e1fe840787b6101e5878406885f12e426b4429959e10a6141883488432224210c89315c510764008acc85731a8c15cc3a907c10aa615482b985721076567841d90122b2a089cac30227036c089c0c50225106e567841b85420b4220cc8530833216c1e74417924a105e4948216882b0e4c20ac3bd07e1104e3ff883488232b04208c55108232d6c2a544038806104651a8aca86570cac56b41bb83760862207c68915891036351840d958a1036042840d87520542205cadd081703ac205c0db08170854205c4a709b110260628407819e0852202c6ab07dd100e2628adc82b7056c56244018c762b0a1ffc6ab15890ff656183fd82160ff6579810e849f093c56543fb89ae2b72027c6dd158d0136565804d809e0136026824e87f31ddc56343f795ae0fde174832a87eb12a456e434b95ae0d2e1a583e785be0caa1f2c92707cb248410b43e182a22b12065c45303fd030e06580c3818608521efcacb07bf1dec1efc8110f990f6e0848ac287b30a841ecc2a307b32b7c1eccacd07b3290c55443d795be0f5e52183d78ffe0f5e5598aa886170c2c56a43d5958a0f5634283d596ce1a221e9ca0907a7281c10e43d1941e0f46509821c879f19041e7c64d15c50f3656283cd86ca0f3610b83cd8c921a1218ac6f106290f1e2c883c78b322b8a1ddcb3505a10ee635783b98d560b521dbc0cd0f590ed656083b58b3e0ed6420854887670d3424c43b18dce2b1a1d7c223075f114424c43a78552) (ReplayFast.packedGroup 6 0x86a2c5c3a30b130d3c1f4425d84ba2f0a2c3c25d178113c62788d628b0b13c46b2458389e2359a2c0cdbb1b7d15f66dd8dc08ae7378c6f345719bc637a2277c4ef1bed15b62778df889db13b476243ab87563baa003c0071e2513ae2758f2289d313a479544cd899a3d4a264c4c91eb5139e2738f6a8acb13c46b4456389e235aa2b0cdbb1b85157e6dd8dc48abb36ec6e3455b9bc637aa2accde31bd9155e6f18dee8aab13bc6fd455389de37f22a6c4ed1d8d152e2768ec88a930eac776454787563bba2a2c0071e29150e2758f248a8313a4796453f89e235b229ec4ef1bfd14ee2738f6c807300e46754535899a3d52299c4c91eb9008e0118d02861b0c34563452788e2149e1e58aac897712ec56e451d8dc6147636e851d9582147604283088a371b8c560451995be14660c78519832a2a9a26cc4d915b9133e56684cf8786133e4bc84cf8186133e10b84cf8f0a133e267851986ce146613981568a2b1b9c28ac6e30a2b01c41c845139586144e2b785138afe144e560851381920f6a286c4d515b9142e3bb871a8a0b253422b45038116140e04285038d06140e5b4868089ff078c10e44fd8246087227dc9f715ad13e60c583e884031b8c100c6dd04031b9c100cac10403021410044f78ca60d9a27acac909eb0f4c27ac27109e71df43d644e3841a0872153c0f706cd0a8e07f82a3820a0d9a144c77b0f5909ce32482738ca6085a138c6e504e31b541e9426b8a9a2b02134c2a304d32054565425f92a6097e5588a848257138c2994033958200ce016803395de00ca080c0ff042d03f6095821481f70c543e6408f81fa3182011c023007303ec01ccac70073097c01cc13f0073034401cc2670073098c01cc1390073023c01cc26b0073097401ccbc100732ef401ccbbb007300e4080c57b158500e612f8039827e00e6068803984ce00e61318039827200e6047803984d600e612e8039978200e65dd8039807204066628101996a040614f8101820230f212fc25f04d30354134c03904d33314134c27318c1097e01c825f998e097e158825f998a097e1388c9881fb03f412fc03704bf0a7c63140fd81fa097e12e825f9782097e135825f811e097e09c825f84c6097e133825f81a2097e01b8c4284bb097c12ec25d04d30a1c134cb8304d32e04134c28904d32e4c134caf1172900e6134803980720a9e15282a798e60a9e63882a7854e13ce64584f396463232278cd5f09e308946b044ef959a13be27784f195be13c66f984f1902637c2277cdf309df0aa46f844ed9d8213b611b8ec2875713b41d5cac507573ba41d5c3ab1dcd13b677484ed92c63b9a003cf0f000f001c78844eb9e4213ae2168f1e89d33c9c274c0091e51139e7b384e79ed213465268acc899b3d3c1a144c99eae13267ac84c98992100e2018ade8993132456e44c5875213161d58a8488d30dac18044678ade119e371871a8293052456e44639c52118e4218e2a8673390c19cce450673218c19cc85715c507f606f81fd81ca2b820d6c6dd0e3506160628185819e10e20a4c35702932b540a4c34f02930d740a4c151029307f40a4c213029308440a4c0090293118c0a4cac5029306140a4c1ad02932a140a4c34302930eac0a4c3ef0293119c0a4c4690293052419ccac906730ce4262c4c5099b117c26644c5898a134656084d18192134656184d189aa013e027830e8673084419cc1ad067307f419cc46306732b1419cc1850673054419cca8506730eac19cc3ef0673119c19cc46906730d0c19cc34f06732b5c19cc9590673252419ccacd06732b2419cc1490673033419cc28b06732b3c19cc00906731cb419cc73906730ce4268c4d109cf085c273c78509cf1eb4273c3b109cf0814273c48709a913963e58aca89a30d3c268cad709a30d5c268c35d09a31354268c4d115a911a62318469958a11a60c28469835a11a60a88469842211a60fe8469950a11a61d5846987de11a62338469851611a65678469868611a61a7846995ae11a64ac8469929211a61ab846995aa11a61ae8469801211a623484e582b2139656684e58e5a139639c84e59592139626684e5903a139619c84e5899e139610b84e589aa134621684d1883e134621284d1890e134610c84d1958e134610284d18352134656084d1908213462b784d1910213460c9887a899f2b34267c65b099f1e141b344cd89aa133621684cd883e133621284cd890e133624884cd8432133656384cd840a133637384cd8e3613360d4848d8ade2b02234c46308d32b14234c1fd08d30d5c234cad508d30d74234c21308d1119e562846783fa119e1ab846795aa119e1ae84678426119e23484678426119e0fe846786ba119e1a7846786ae119e56a8467958a119e1088467950a119e1d5846788ce1236049848d868612361f0848d9622123624684cd898a133656084cd81a6133610a84cd80de1362262cad7098b2104262c5a31179123622f848d88c212361a184d488c3121c230c4910405116e3d88aca835b0d3c0d6c35d035b07f40d6c213035b06b422dcac108b7116c53e41ad891a06b656181ad842606b60fe81ad86ba06b61ab81ad95aa06b623181ad958a06b60c281ad852206b656681ad8e5a06b639c81ad898a06b626081ad88d206b656781ad867206b615c81ad841206b656481ad906e06b606681ad835a))) (q (q (ReplayFast.packedGroup 6 0x97612e866681a30dec068458186f61602047c37b011d19c61bd866682730dec09c44f186f613c2277c37b09dd0a561bd829489930dec264447386f611ca1d5c37b07550e3e1bd838e856b0dec15a42ad86f60ab21c2c37b07090e1e1bd8386827f0dec09f465f86f6197a14fc37b053d19b640d88508cd7286c47740d5947a24ba047c08f01a9199e0478c7a8cbf023c333429f853e197a2c0c29f0b010e161c28c76870f0e1c63b40d181a231da333c38518f9197e1c38c7c8b03034463e413f81a204fa29dc53b1ee5096679e8258868f0d1c79a45718ae23cd2165c2cb0b0115b62b685808ca30b2c77d464d8ada3bea132ce8904c9159674485648c8f3a1c2b246459cb639c231fce591ce1157672d8e728017002c71f45498aba38fa15fc549057d151e2a382be8aab15242aa463b8a8e15522c3cd871b3916166c28d9c89db36146cf40b59a6602d21c6cd3501690ac669a84ec8047008c68d42a5854a0ac206ac0d50719160e152838c870b0e1462e40d181a231721c3c0d1070d15ce7bb8f7a850f2e541434379972a0de2003c0071e650b1616285728b030b1477e457d858a3bda160c2c11de915ce1608ef881a30344621408f81a2023a1c2c0d1070914ee7b1853a89cf3d8427342599e8a096212dcf4304b50d1e78483468ae33c1c1a342cb9d720b2a2b6ceb70595099674e82648acb3a6c13242dd9d320b722b1ce9705b90b6e74a82da8ac33a4c16d42d39d220b4a2afce8f05a5002e70c800a8abb385c00542579c2a095a2adce1304ad095670882548ab3383c12a424d9c1a09322abce0b049908f6703823c857f378415f45559bbe0afa15ecddd0579154e6ed82bc85673764159454d9bae0aca155cdd50555152e6e982aa853b373c14e45499b7215722a3cdb70ab915166da855e8a8736cc2af45419b62158229fcdaf0ac114f66d6857c8a6b36ac2be413982721602299cda70b0104e66d481398272362a278cd8f027304e46b944ef827235da05acd4b016913b66a680b48537352414d44eb9a8e0a6a14ccd45053113a66a18298852f350414b44cd9a7e0a5a14ac4cd05290a4e69d8294827304e414944cd9a7a04e609c8d208993349409cc1391a1111ce6868139827233ca1d5ccf7027304e4670438f8272339215dccc105750ade65f82b6856b0e3c15a426799760ad209cc13904cd0e3e09c8cbc8563326c158438d99320ac2157cc97055d0e2e64a82ae855b0e2c156426399220ab209cc26302710e2e649826384c631d209fc26318f1023e09f808e853f0a7c047426384c6316a1c3cc5f04c7098c620438584c6311212ec25d08e50dee2c3847285c73dfc171428797020a1a1bccb83050d096612c853284b7096c264425984b214d212dc25b09990d1e1a38540800f001c2744347868e150a003c00709d50d1e1a3838a800f001c1c243479e1a1512003cf0b000d0b2e1658546858b0b142a442c185820eaa165c2cb06f10b16162837a85830b041a342cb85963b6a162c2c51db10b061608ed685970b2c1c642c5858a0e3a160c2c1070d0b2e75f854a858b3af42a642c19d7613b215fc5570a790af62ac85528567156c2aa42ab8ae215b214ec57309dd02d605a853e85370b2c2b14299858a159214bc2c10b050a5615f8584852713c4149cd390579099e65c82b28273323c15540d182720342131c263053904e609c826684c70a4c14d41398272098a149c29905272fec149c29705272efc14a428785260a1e1438b968c7315e431cc57f0c7303341ed44cf9efa133e7bf82e2881b05ec267438387062b2215cc6b508190a0e35a82b884f70a0c5624191832209ea089c579022512f62d284bc8a2b1b7428a46378bb62b22289c5790a2518d62098ace88530604214439987322b221a2c345159d169e04585a689ab135456e4633906e2b3a018c031006911060048440834f08d40d3424984922b2a297c52f15bd18be3fa8acc8c5b20d4567462b90722b3a30fc7ed1599183e3f78acc8c17135456e460795462b7a301caa115bd18063428ac4805f00bc56045fd8f8e2b2a2f9c7f3159917c63e78aca8bd71f3456545e38f922b2a2efc6811589000600088ce8bbb00144a145d991722b5a2e6c00913d1172e00185cc84c30374130423b847627222e4c239123d08be43f8ad482db08bc0b645318a622b7a29bc53715bd171e45e8ad6845b230456b410f821e2b0a056c22d01590b461688ace85af0b5c56745c58e422b1a26ec4dd15b9136e26d8adc859f0b3c56742d585aa2b3a2e1c71d158d17063918ac68b7f1c6c56345bd8e3e2b1a2ddc683158916e633f8ac48aa31544560454f8a9e2b020aac1551589042e0858ac28223044456145b78c662b0a0abc157158905660ac8ac4865f0cbc56b4375846e0dd20a9c153158916d631c8ac2805b00b456045b3845a16e22d8c87d15a916be4408ad48b5b21ec56a44bb841a12ea2d4cac50b53255c2d1c6ab0d090bfe0ea82fe8b43088c2d0c44d03fd166656685998246166609287f28b2f0d3c24c4591916e2b5a084c05502110c161828acc8b1f274c2c7c9cf0439044e5618113864e044e2b7811382262b02199c0db066703ac10a408185420206566808194862b7a03bc07701030204199458d95ba13f625c84d88977078c27e4403958e100e18a8720846712ec201421b8466) (ReplayFast.packedGroup 6 0x1d0e0508743893a1d0e21286d68e8314a426c459d958a16762ce87418bce16e239ec1730e7b065c139473b8ef60c5a1d9c42b07651cb63968ac68e733ce439cc6791e6d036606c82148b3302042cc472d8dba1b6a394c42d0a191c96756872586ba3aaa391c06b021519e633c826e8e4328a436d46c5873a1b1238fc3df15991c76722871d9682390a176ce2905db0bb4715471b84e6177a388cacf0e230a8416a470b8daa12ca384ce650e133ac4384ce810ac11bae33886eb98e61baa383cc730e0f195463847059af23642380ccf10e0306ec67746fd9a3e1bf617f8d1c8b3313fc2ccc5990dfb0f6437ec1f104391bde36186f792ae0fa2379cc3d0de703b461f46ef9cee1bbe5a28e748ddb1b8c2de46eb8ce21bae63883608dd338a4374c8491c5507660ec844688ef11dc56641d983b20cd2373c9cd0dcf274410e427799e209de13b8cee8dc303e422346df959e1b7e11182ce8db72b1c36dc4030db70c5436ccb650b81184e2cc821c84c3184c13046d7815e0862369cac70da71704369c5bf0da7274418a46d18b821b465b685bc8d8f364436346cf94922b3227fc59909fd1b3637286cd8daa087228dcac70a370c9c28dc0550a37146c2df46cb8666043a364cc3d0d93184c61f46c78a6a152a362c39304291a4e56b869391aa1a4a361c9630d872584361cac50d870e9456b41bb84ee06ee00481ba810708e410b407b80f6020e0418ae08d733bc435cc9751de51ade07782148d5f03e419a4695869e2b5a134c26915bd132e30c84cb899608522f4c7070d29174e2e985e98bd2085a353cacd0d4f09cc353c2170d4f1e44317469f820a1a7e0cb8216863b06dc18e46958e0a0872349c8410b21195e56786578316195a348c1f70439195e567865784460b3a325c6570c97192c10b468f93d61a3e4fa83148c9f096429d46438c86193e3278ae285c338a4170c2e11c5510ee37a843a8d1b1bd4346c6f9079d0cb6196868d8bb62b121f3c73907cf1cd410e43b187622b221a6c569069b15e41a6cac1069b2b541a6cad7069b0d341f3431186222b52343c2a915bd0c2e56a830b869a0c2a166c2cd05e101c62ed80718bc201c60388ac48bff39dc2ffce750bff0c6c2ffc8910beb17d42ffc5ff042d19fe79c867f84de3cda18dce77063739d418dc5510637222c57140f992de0c6a079c0f901e703cc10a41bb836606ea33cc23507a10f9e56b83e781120f9a2a8ce770aa3225c73a43e787ce2b5a04ac095159113c61e98474863b03fc18e426b958209ae13584f196be154223ec3150b850c1603280a68573022c33f424995aa09262b58249908216b204ac4510129034e15a8334812b13c404ac81d012b20a404ac6b3012b2b7404ac6a3012b2b1404ac3a9012b1ad404ac305012b12a404ac47d012b2b0404ac249012b0ae404ac0d3012b031c04ac0950cf31a3433cc6790d0f0cd4343c23309b111f6278847d95ba11f623e86878d6a1a1e35986878d461a1e562868787521a1e196868789521a1e11286878b8e1a1e56a86878ad61a1e1d5868787d21a1e1ae8687869e1a1e56b868790821a1e343868f8e9a1a3e3a7868f8b2229f2343c1ff0d0f080c343c0610d0f02cc343c4d50ca3107c328c4250431161e7788587856a3bca2c1cf390b070f4479b44f195ba13c623e84f1895213c6187860a8757022c1d5c08d075702141d54477843a11de3c184778e5217ca1d5c4770757210456b42ef85de0db215ac97d0d0d09761bd825d84ba0ad61c582b5856e0ad667382b5856a0eae15683ab9a1e0eae26483ab899a0eae2c183ab85760eae67483ab99fa0eae68a83ab80720eae01183ab9a020eae68b83ab871a0eae69783ab89d60eae2c383ab875613c669584f189d213c66c184f19afe13c627886519b3219466ca86519b2219462aa86518a8a19462a086518a7a19462a486518aa619462a686518a96194631f86518ab619462ac86518aae194671d86519c6e194671986519caa194672886519c9a194673686519cd2194673286518aca194674286519d021942346c2150d1b0f0c1f7447d88a211f6351847d8d6a11f6359847d958e11f6562847d875211f6371847d958211f615c847d849211f604a847d8cf611f61f7847d80de11f628e847d958a11f61d4847d87d211f624883fa85cb0fbc172c06f09b909ee172836c84931a8c124cac504930ea4124c6b5049311f413d405b895a2b2a028c05b00a30144124468990aa2b8a343c979042d1a16566868585fe17ca2fbc5f7042d1a0e73b8683912239d2340ce570d03394c340c6470d0119f617f867c8d0339b4340ce690d033a0c340ce7f0ca3158c328c5610ca33acc328ceb10ca31944340c57d0d033c0c2b8417782ee085a0dec1bd043119fe3a881fe8cfb1dec2f945c786ae0fa20d2c591034b171c0d2c16f034b069410b467b818e19ee06982148987130c26c467988720fba33bc59b15c519d67308e7c8ce7398473c46679c5e392214ece2f1c9d093614e824c847b0a7411e453d9b1a14f2299cd8d0a650a5614a8d7485270a4c6ba44f1852a35ea277cd0b1a4513266858d2888e7338c67a42ad99c633ea133c2ad04cd098e1318266827311cc09c440d877e1032239c4f1075713bc14ac295071f13241c7c47306f70eac1bdc38f056b0ab415a427b8d4609ea156c13f0559)) (q (ReplayFast.packedGroup 6 0x20c63298831895a20c65658831897220c61a184d88d172b3c345cab30c69134656084d18bce13462b783b48883252c220cac9088307cc220c1e108831344220c1bf08831104345c68b10630864418c1a9158120962328825893e209620f8adc90372b2c40cc53110332ce429b4817862a20563bd81a290232044567468b8bce1a2e2cf868a90273944409ce4d102739a4409ce6510273a1409048118eee0bc2406c5e71017167c2dc4809885a2026564880983d220260f988098762202624f8809898e20265638809958220265b288098bce0ed2402cac9100b1754402c4b3100b1e14566446385c2118e2318ad690071a8c401c5db0b7101ee03d820490032b3c400c6b30ffb2b3c3fec7f90c591fd61608f048fe7290c22347f18f0608723f7cac30fdf15e43ca42fb95be0bee15482fa8fdb022410240f1834603c607885f08fd739743f5c71d0ccd0486740812185ba04863ed87e2823b087408ec11d024304842f847e9878a2b823f3c7910fcf11e41f4422f845e1f9e5ba85b08fc71e943f1c7250fc73ac416547e194021f7e4a48a84854f0d241f440f581ea0a9a07ec11f01f91f7616e87dd85961f7675887db8ac21f6e16d87db8dde39ea26fc4b909bd1f661ab83ea8faf2b2c3ebc7f90faf115c2f8426d929209b21e1c3c30faf0efc3ebc2b50faf000c10a47d3959a1f4e52185f286532b5c194c84106511f3e1ab83e88f6b1ed456e47cd83be1f360f384708eb31d6456e411d83ae047608e821c834717ac0d1c1a30be11f1e56287c78d561f1a3e5c35d07d11f2656187c9864e042a3e3c9570b711f0e3838acc86c331cc1b0c36118e1001e7808007800e3cea00dcac100370a1c00dc01b06f11f0661e87c181ba30fa3dec2b70ec11c2638482ca8f6b10ac1fd472f9a3e1cbe3978d1c85973acc165c2cb0f6b15f43da47b98f72391238dc5790e372b5438dc42b05bd01de03b83f087db0fb438dc7910e351c8e39183da8f73218472143ed87260fb61de83ec8e3708542e9c39d07d10bb656282ed8ba61c6a170c2ed05c30b8456047b59e0615c23d7c6ab05a11eb611984e48bd333c42f4c5e919dd1eae56f87ab94861aba37ccd6f0df335c437cc7871599138e56584e38be2138e5b885e289b70f4430144bf883e12fe25f84da83b30764271c4e3088d1bd656186f588861bd65b4848e88431bd4210c6f90843108418a47a9851614723d3ca2b08ad1e967a087a586e609623d1ce450f472174721479995961e663bd85f0828305043014797950a1e5e3678797945216623cacac30f2b176c3cac6a50b6d165625d860e81af2b5c06bc59501af1d5c06bc0d708f50eae04283ab95820eae37183aa8f2728ac3c9c78d08ad1e461e083ea8f1b2b343c6c77b06051e2e21c83ea8f1319243c4c653082d1e0618a85bc8e8710dc3a1c74304051de61d283e08ecf1fe43b3c7ff0ecf2b7c3b3c58d15951d963fc87658ffe1d96565876389722b7a225c44b0ec7109424c41af924a06be49481af81fe06be0d78763882e1d8e0df8a848dd716e4375c1af081d1ba606586e984061ba603087428d030cec2dd40a780c6029a2c0c76d158d15ee1de83ee80bb0174375438f8dd20e3e76a868084bb15ec12eced504bb017412ec6e904b90b1676a82c4827315ec09cc05d02710dee02e837b8af60e3a05ac57b016b01741bd4023804602d21c6c02307190ac601182b081a30174068438780ba16021c2c05d07090aee02e8386827f017409f429f80ba0a7a156c57b0559099e02e8266811f023c15d467180ba19c22b6ced50ad90b2e76a82ca868f1ba41a344738af611ca2b8c6e90ae1001e37480068c9b3b54326457d9daa15f2160ced505810a5602e82958af60a523b0c57b19cd12262bd8ce8807300e46804309892a0c2624483088b3309a42ccc3150b33166456541af81fe06be0d782168ebf2b243afc77b07311d0e3a184988ebb115c2724327864e2b1a3adc2a90eb72b7c3adc7ff15991d66215850c86270c4c565474595aa1d1642087448eab204c3aac7ff05a11d4e562875384e61802395c8d70e57236c24c472784d21c9e150872781021c9e19b8569955e2b7a213c72b084f1c9c57140a7815e029a173c6dd0611070617381c190862b520dec1c103790a1673b8285912a39d201dc02f00770a1401dc03b15c109ee213827a85fb2b0c17ec56905f919ce3778672854b2534136ca4b1509008e01c80239a0a008a047c05d011f023c136cc8d04db322c136c26d05491bbe74586ef8dde3a32374cf310dd30c947974039807215ee66e857b8762337a02ecbbd00bb01742bdcad50af72b1c2bdc57f177501765de805d8af60176561805d80ba2eea2bdcbbd0af72eec2bdc57b158d0a9633882a485c30b84374c6e915a91d1e3a382168ea315e42db46fd8dfa2b3232fc7ff107503ce61e80f381e630fa185ce2906170b9c71542df95aa0b7e2bd82df8ad20b7e18582df85be2b02234c46915bd0a7e14f865f806e197a36bc0a10daf1b5c24e474f874a16223a6c42b0e9b0d5c24c474b893a1d2e5a1849e8e9310ac56a465b98e6196e32d8c708e8f183c3a3c10d0be504560838115822a0d9a198cacd06630cc42f940a5814a0942134c2a904d11d162b785ac863f2b3418fca430cf906d60da831f952a0c7e54d831e8db32b1c36cc6d90b89) (ReplayFast.packedGroup 6 0x1ddc097ca27025f2a5c31940558762015602a812f959204be560812f8bce04be259812f958e04be561812f958204be2f3812f95aa04be567812f8eee04be1ab812f825e08ae115810a825f0c9c097c51b025f09ac097c12f0dcd08ae03583da80ab2b5402acac300ab0154115c35704570ff4115c06b07b5015e0f4805783e6015e02b822b95aa08ae3a68adc80af016c02bcad700af2b2402bc1e900af07cc02bc3b100af2b7402bc05704572b1c115c4d1045706ac115c1a90457131c115c49f0457107c115c219045710d4115cac904572b1c115ca2904570024115cacf04572b2c115c807045708ac345c2170d172904345c68b0e1314dc566468b80121a2e564868b94621a2e10e868b8efa1a2e259868b8cc612b2115cacb045728cc1154435897212ba115c00904572b1c115cacb0457201c115c5371599015e56b80579592015e1d8805780ae08ae2688ac680af06ac02bc1a900af2b1c02bcac900af2b3c02bcab300af07cc02bc1e900af016c02bc6a300af1a6402bc6a900af2b5c02bc95f00af12ac02bc1e100af0ec402bc22b00af085c02bca4100af2a1402bc9ef00af2b3402bca4100af001402bc4d100af2b3c02bc34300af28a402bcab300af257c02bc7ff00af09cc02bc28100af1dac02bc057086b2b2c21ac537086b1dec21ac315086b08cc21aca31086b1fdc21ac4dd086b087421ac733086b10b421ac5bd03c7159c0f1cae303c725dc0f1c8870bb9015e1a180579452015e561805789aa015e2578057886a015e216805788ea015e02b81e38b7a078e25d81e383c61a2e3f887f684572b5c115c4d104572b3c115c343045728a4115cac304572b74115c74d04572acc115c95f04572b34115c7ff0457290c115c27504570a04115c519045727bc115c76b04571a2c115cacb04571354115c4af04570ff4115c42d045708cc115c47504570394115c23f04570914115c0df04570cd4115c26f04570584115c19904571274115c21b0457236c115c34904570d6c115c5b104572b84115c567045708ac571468b8ef61a2e519868b862a1a2e19a868b833a1f421e5c4af0797091c1fe405b80b62b32099cf4102672b74099cf5f02671d34099c53b02673974099c70904b1016e099805b80b60f2e3458ade8267016c099cac9026707a4099c1f302670ec4099cad702670a34099c28b0267257c099c80d02672b04099c1ab026706a4099cad702672b7c099c95f02672b34099ca43026701bc099cac702672b24099c80d02672b04099cadd02671d34099cad5026728a4099c13307972acc1e5c3cb0e53062c394c7550e530b44394c3430e5312bc394c60b0e531ca439dc2330e77028c39dc2190e77002439dc5370e7708fc39dc3fd0e77176c39dc5790e771d4c39dc3d50e7716f439dc9250e7713fc39dc63d0e770c74301413392be04ce56f8133959a04ce1a1813384ea04ce4f78133958e04ce514813395be04ce5668133948604ce4af8133879604ce0c581338eaa04ce2578133846604ce23a8133866a04ce27f813382c204ce36c813382661cee39d88098e5216f239dc5670e7715dc39dc6390e770f3c1ea43cb95860f2e22083cb8bb60f2e0b3875280df27dc037caaf1509016e564805b8762016e56b805b80b601be10b806f80de0f2e14583cb959a0f2e4af83cb901a0f2e56083cb83560f2e0d483cb958e0f2e56e83cb8796178e56485e39596178e3bd85e39452178e25985e3819a178e2ed85e39586178e0c585e3895e178e08785e38466178e25a85e38c32178e10c85e38bc61cee004831487972b741e5c4b9095d01be1e5806e8aff2b2c2bfc7f91029064e2d78193832616b229bc73b159501be564806f83d201be0f9806f876201be56b806f80de14de56a8537904a14de563853789a214de0d58537835214de10c853795ba14de5668537801214de5648537958e14de5148537959e14de29b857f959615fe3fc88168a6f12e4257c34309b1110656184418bb6110620b875087972b3c1e5cabb07972044563405b9592016e0f4805b95ae016e02d83cb879611065678441957611064088ac68797252c1e5c16707970a341e5c28b07972b341e5c9f70797194c1e5ca4b07971d4c1e5ca850797176c1e5cabb07972b0c1e5c18b0551016e56b805b9296016e0b3805b9592016e0f4805b80de016e02d83cb85160f2e56683cb8ca60f2e52583cb8ea60f2e2ed83cb95860f2e0c583cb85520f2e25683cb95960f2e2c683428553106c154c4af05a101be0f4806f83e601be3a68adc80b72b2402dc1e900b707cc02dc3b100b72b5c02dcad500b7016c037c49d00df131c418405b95ae016e56a805b9012016e567805b9296016e002805b9592016e0f4805b83e6016e1d8805b904a016e419805b893e016e56e805b813e016e220805b958e016e448805b9452016e268805b8352016e10c805b8012016e058805b80b601be316806f855201be03783cb900e0f2e1a183cb95960f2e25c84d880df2b1c037c53100df0c04037c06f07970f741e5c4b907972b2c1e5c315079716f41e5c579079715fc203405b959e016e559805b959a016e329805b9496016e2ee805b8796016e29b805b8972016a419cac910670ec4419c4c710631344563444183e611060f484419592110656b8441904a1106567844195ba11062208831959a)))) (q (q (q (ReplayFast.packedGroup 6 0xe54120c39f0665034e25580d3959a034e56f80d38ffe034e56f80d387ea034e26c80d38466034e28780d394d2034e06983ee845707cc115c02304570a34115cadf04572acc56741f380b607ce01181f3851a07ce56781f3959a07ce56481f3876207ce0f9822b959608ae3bd822b896608ae331822b94d212b20f9c02303e7142402b41e9958607a656e81e9897207a620583fc826707a4099c1f30267131c24f412f8ffe0bea02bc4fd15b9008e02b8023804604be56f812f80b604be255812f959204be0f4812f83e604be1d8812f95ae04be56e812f958e04be268812f835604be0d4812f826604be1b5812f893e04be20f812f843204be115812f825e0906120826b897212ba115cad704570ec4115cac90457015c115c02304572b7c115cadd04572b1c115c4d1045706ac115c1a90457016c115c133045707a4115c1f304570dac115c49f0457107c115c219045712ac115c26b04572b3c115c41b045708ac154cacd0553178c154ca65055309cc154426b876209ae56f826b886a090656382419592090600482419452090656582418db6090618a8241903a090656682418ef609062bf824189660906078824184e6090652584ac82670ec4099cac902672b1c099c4d1026706a4099c1ab0267257c099c4ab026707a4099c9f70267235c099c9d5026704cc120ca85048308ac120c7770483289c120c4350483082c120c721159508ae567822b883608ae566822b8bc608ae136821682672aec09740578046015e56f805780b6015e255805783d2015e0f9805795aa015e56e80578e9a015e02b8133957604ce563812f83d204be20d812f959604be566812f876204be3af812f958204be0d5812f835204be564812f959e04be2f1812f84e604be52e82a880af2b5c02bc1f300af07a402bcad500af008c02bcadf00af2b7402bc74d00af27dc02bc95f00af2b2402bc3b100af2a1402bca2900af2b1c02bc057025f2b04097c1ab025f06a4097c12f026710b4099c42302670864099c009026704cc115cacf04571ddc115c40303eb10d45654133868604ce56e8133959a04ce1368133842e04ce2c685e2825f0d0c305405795ae015e2cf80579592015e2f380578686015e56e805792be015e1d880578c16015e216805780ae04be145812f8bbe04be566812f8fca12ca02bcacf00af1ddc02bc4b300af18cc02bc5c500ab10d422d402395ae008e4af802383d2008e0f98023959a008e521802380de008e011805595aa01563a68adc80470154011cad70047257c011cacd0047290c011c06f00470b8c011c05b004712ac011ccb500470a2c011cc8b00471c1c011c67100470e2c011c2b700471d84011cdc90047161c011cf6f00472b24011c1e900470ec4011c057004720bc011cab100473bfc011c13300471d54011c2d1004708ac011c3fd004728a4011c023025f2b2c097c77b025f12cc097c66306cd008e0f9802383d2008e56e80238e9a008e72e802388c6008e56480238df2008e6c4802383ea008e69b802383c2008e68e8023804604be2c2812f996a04be047812f891204be01c812f99fe04be68c812f9a5e04be275812f9b0204be6cc812f8aaa04be701812f8a9204be682812f9a2604be695812f89d204be6be812f9b2a04be2a2812f8aa604be2ad812f9c7604be322812f835604be0d4812f8cfe04be20d812f848204be2b9812f9b4604ba115cac904570ec4115c4d1158d04ce0f9813383d204ce56b813392be04ce02a8133959a04ce521813380de04ce02d813380ae04ce56e81338e9a04ce72e813388c604ce6e48133959204ce37c81339b1204ce0fa81339a6e04ce0f081339a3a04ce01181338b0a04ce2558133996a04ce0478133891204ce01c8133851604ce64581338e0e04ce3388133871604ce15b81338ec204ce67f81339a3204ce697813389d604ce6c081339b3204ce2aa8133905e04ce70181338a9204ce55881339dfe04ce17181338b0e04ce7b78133876204ce5b48133896604ce3bd81338f0604ce5148133959604ce6d181338b0604ce20d81338a8604ce2b981338aa604ce2ad81339c7604ce3228133845604be7a0812f9ebe04be29d812f84b204be0f9812f83d204be56e812f8e9a04be72e812f8e4a04be231812f959204be37c812f83ea04be69b812f83c204be68e812f9b1204be745812f95ae04be0d5812f958e04be682812f8e0204be689812f99f204be695812f9a1e04be274812f9a4e04be6be812f899a04be6ca812f9af204be29f812f9b2204be2a6812f8a6a04be2ac812f8a9604be71b812f8aae04be72b812f9c6604be736812f9ca604be1c7812f8aca04be734812f8d0604be742812f842e04be2b1812f8f4604be726813280af257c02bcacd00af12ac02bcac900af07a402bc3b100af09d402bca2900af27bc02bc057025f1a8c097cb69025d08ae560822b8ad60ed2097cac9025f2b1c097c579025f12cc097c783025f163c097c5bd025f166416840578686015e5148057959a015e52180578956015e25780578eaa015e1198057958e015e29b805789a2015e2c6805787fa015e2388057847e015e27f805785a2015e41586d880ab2b5c02ac95f00ab016c02ac4ab00ab2b3c02ac6a300ab1aac02acab300ab015c02ac9f700ab01bc02aca3f00ab0154097c8d7025f2b1c097c9d5025f) (ReplayFast.packedGroup 6 0x1cee1cb873b87421cee041873b95be1cee566873b89b21cee119873b89721cea255cabb0957204456340839482020e04184aa871f1d9456641ad959e06b60c082d4827706b4563405982760166049805980b200d2165c4950597395c165ce53059739bc165ce830597158c165c26505970b2c1c7c38f102b3ac440ac5e31029209e25c82508a17142c56347dd8de62b0a37cce4d0df3399423cc49508f1184e3558613957e20ea0fbc1f70c2511e674087dc87e70fcc23cc47907d10fce1e083ea81e7122c079c0f3159503ee07d8aca871b209c1f942b180720ac6158838d959a0e361c686f98e5e34da01cc08f0073341401c446388fe341a185c6f915910b8623182e195aa0b86170830b86162b5a158cd2f0561104e2098ace90732aec41cc77705e90d460c08351959e0d463b682f486830d041a8c35115c120de0ff8837840620de03086d6811f023c382ccb70e0b05f465a446b892a11ae564846b8df211ae6c4846b9a4e11ae14c846b9afa11ae6ca846b8a7e11ae2a6846b8ab211ae71b846b871e11ae719846b8aae11ae2a5846b89de11ae29a846b852e1c12185c46b06170c2c560405980b20852065c0890195048673481219c9a048674281219cca048613281208f4b1e9429d469592be1a5634a86f681a72b34069c80f01a520d62158835863220d61ab883589ba20d628f83ea90672924542483181121ba2279cac909e71b5427946e988a61ba61a786e888930d74224c34f08932b5c224c5a50891134656084d18dc61342412cacd104b1dec412c27306cd0a3e1478825830220961d4832c803b0a1c00ec01d06f11c7624a871d8cda1c76741871d8ac61c762b2871d9ca61c761b9871d9e821c7612c871d8fc61c761c7871d8ac21c7672e871d9cfe1c7638e88259c9a39aa3f7c28b0fdf06043f7c3a506591ea63308acc8f031e04563411f8bc2047e560811f8bca047e2ed811f8ba2047e066811f810a047e196811f823e056a3c0c58f0f0119b672b866d9cda19b6737866d9cba19b638e8e508b57365429f45a7911a08b2160c2230f51001e2be80078582001e781800684f322cc13cc5a704f309e42d5c66d0b551e5e15a83ee823f047c3cbc3030f2f020c23c477195861dc649587ee8da32b1c368c9d50da31dc4368c6dd06191a3e05982048bf317e420b41a590820692287cac50a1f257c36844959d5a12561ae8eaa88632b3c218c7650c550cf6134833d81020cd2188c33d06232b7c188cac906232624188c99d06230d0c188ca2906232b74188c60b062312bc188c2330623088c188c31108630c1c218ca4315990c46215831195aa0c464718311884a0c461ae83118cf20c46188849c87e709a4168433d84460cf656e833d87e60cf6215833d867a2b521f9c60b06850cf60c5833d867a0fce1ae83f391aa0fce56b83f391a60fce47283f395920fce34783f3892a0fce56383f386860fce51483f3895e0fce11983f388a60fce56683f3893a0fce3bd83f38a3e0fce29083f387e610c61688431874a10c6287843188621e5e56287978a6e1e5e34687f08d1f2b7421a449595ba12565658434867b0cf424ac49510490cf6563833d95920cf64ce833d933e0cf64c9833d83160cf6418833d95960cf61a1833d895e0cf6119833d959a0cf6419833d85a20cf638f833d8d1e0cf63cb833d851a0cf2419c50f102d20c656e8434904b182c1a1431188560c462298310902f1ddc41d48159c9a20562b088159cd639fa406c42d0c1520265678809956618d238fc2a10e3d2016562880592aa1b42401c0190431138656784e184460b3a105c20d0417082c2f9409b95be026e04d84e189c211a23f8cacd0fe31fe43f8c77b0fe312b43f5c2110c5d00be01a802f95ea00ba3f2c51f09411e461ab879187520fa2166c17d059b0894166477d90761df6316877d844a0b623b1c3c107dd1d6e0bc82f6858f0b1c3adc2250eb71d6c1404687858e1a1e112868785e21a1e315868796e61a1a164c17d05930b24315476182fa1d86164862c814b029c052473b8eca1392394cabd0e53254c5424725845e2b52384c17b0e130fa4384c79108f11b462d285b88d6b1a8c41d46778b2619da065c22301951ab656f86ad866a1ab65be8602802b003c00ac01515c11a2e4a68752829b022c0a6467f957a0bc20a6c963029b05342dc45e39cbe178e38e8e5c89131224566456b8eb22b5228dcacd0a37072c28dca490661143e3ff850f8ff2143e56f850f80ae2b2a27ecadf09fb28bc27ec97b09fb284430144f7959a13de52584f6862f292418bca43062f1d8c18b44ab842a12ae56684ab823e122652184898ffe0d9a123c3fd048f091c26c418389862b720bec17d0307060c561415f82be2b8a22dc21308f5108e56584238c321392206c3db07eb0c9c2df43b5958a0ed64b18752866f25f420640398072345a047c08f09110bee61e82fb987e0bee37982fb84c22b2a0c6c96d031b25c4571417d82fa0636562818d8d5a06360c68ace83071ad40c1c183159d04760eb811c85bf0a2456442b9901a2b1215bc80315890aa62bc82de84d709a419b422b87620ae20f9c6d1158d008e01181f3959228aa011c3b10047008c40240d394860d9a02dce6500b7399c02dc7eb1cbd008e011805b851a016e567805b83e6016e115805b80b6034e1ff80d28483)) (q (ReplayFast.packedGroup 6 0x1e7c1fccd8907f33d7c1fccacd07f312d41fcc42d07f310941fcc42b07f3013c1fcc30f07f32b1c1fccad507f334dc1fcc22507f315e41fcc08507f320c41fcc15307f33a2c1fcc44307f305f41fcc17b07f320241fcc4b107f314ec1fcc3f90e2b107438ac81f0e2b1c543a1c3250e8709b44324715884a1c562c0874287f305ec1fcc17d07f337241fccad507f30ddc1fcc42907f30c0c1fccabd07f3085c1fcc41707f33bfc1fc4443896a110e3d08443959e110e21684438856110e56a8443958e110e2bc84438b7a110e56684438f3e110e0ad8443823e110e3fc8443886a2b2a08fc0cd023f176c08fc5e1023f2b0408fc085023f054c08fcad5023f15e408fc5e5023f174408fc11f08870c0c221c62f08870d9c221c2170887105c221c12308872924221460d959e1836119860d897218363b2860d90ae10c225acacd096b1e7c25ac343096b056c25acacf096b178425acac1096b176c25ac5e5096b033425ac085096b054c25ac4dd096b08cc25ac4b9096b1d9425acacb096b139425ac4570605125606684958bb612562f0849595821256042849582a612562f2849589ba12561198495897212563b2849595961256181875c80db12d426e4059987a01663068c3e80772cdc01dcac10077021401dc0590077131c01dc03b0411016643084a080772b0401dc0850077054c01dc03d007705c401dcb290077087c01dc2270077121401dc46d007700ec02ccae100b30fc402cc3c100b3137402cc06d00b310e402cc059092b009c028444395aa110e5148494873710dc1cd43f985620fe656a83f98f460fe672e83f998ae0fe63b583f98eea0fe62bc83f994520fe61fc844388861c5637e87158e2a219e30488678c1a219e30288678bfe219e01c886799e2219e68288679b46219e61e886789d6219e3d488678c76219e1c388679092219e68988678a92219e1c588679b32219e69588678c7e219e18588678a86219e274886799f2219e2a988679096219e68788678ab6219e6ca88679a4e219e42288678a7e219e26688678a9a219e42988678ab2219e6c88867908e219e29a88678e3a219e2a5885f8aae21423a1c0850e8710dc3a1c74310bf0dac42f4865842e219620b83f88b03081c2c0c4370b0302cc32844958b1e125624a821c809f1604027486388da218e1a4849a90c30f74297485f87ba14c20adcadd02b70d0c0adc7a102b7056c42fc22510bf0c3c26a415b959e056e56f815b9566056e1a8815b959a056e31a815b9486056e0be815b898a0cb20a9c15302b521760d4820890af186c27241539652054a1a8ca2906a31e7c1a8c5e106a32b041a8c32506a328041a8ca6506a3081c1a8c08506a307fc1a8c1ab06a32b341a8c7ff0d0901c62ed8071819a01c6038835186a20f8242ac85105951ef639d8c708e0b1324382c4cd0e0b214c382cd910e0b14d4382c2b30e0b1564382c8470e0b0b2c382c8510e0b155c370c54b1b91199e27782928c3b0c54078402f805e2b021d3c1ab03fd09be0d5826f898e09be13783a78dc22b7a0d6c1ad074f0a2c1d3449590b208ba1fccad507f3110c1fcc1a1045d0e9e56783a795760e9e56683a7874e0fe617883f985020fe631383f986860fe63d083f98b7e0fe656e83f9885a0fe63b284dc874f2b3c1d3c777158d08e60cf822e835b0fe40d6c28f035b08e40d6c3f9035b06b41d3c495074f2b7c1d3cacd074f0a841d3cacb074f1dec1d3c269074f06041d3c11f074f0e9c52e423987f208e60d68239892a08e656f8239959a08e61508239959608e63bd823993ee08e61348239830208e62f282398ba208e61368239842e08e6078823988ae08e611c861d86fe18760f8861d865a1876566861d8bb61876066861d8d8618761d0861d90661876514861d843a1876038861d824618760ad861d81fa18ba24ac9f7092b0fe424ac181092b2abc24acacd092b290c24ac4c506590fe60d683f9959e0fe620e83f995760fe61fc828088d716f4235c61d0f310b86170846a80b70b8402d430b8e0a1ef212ec70504bb0b8412ec49504b904e618581398e0a04e21bdc70506f502d638280b484cf1c1413342638e0a098a005c2e10015193617086668adb12542b6429d85c20a722c2c4950c9915261708548852b1c1414ac30b05290a4e185829285630ac42c2c30b0b0913b618584ed856213b2429c30b1af121461708e32909f12547574039807234ba047c08f19fd213601c8d3090970c2c6be484986163602423c2e11c6d21161708e3a907f12547584815892a3aca3d4c08f19f91e4e722879390ca390a39dcc730f5112ae18a87d6835b06b4255cabb095701c4255c4ab0e770ea439dc1ad0e77176c39dc0cd0e770f8439dc3f905e912ae0d684ab93ee12ae255873b83021cee39d87938d860cb239dcabb0e77178439dcac10e77176c39dc5e50e77174439dc0cd0e772a1439dc3430e771e7c39dc0850e772b7439dc3e10e77056c39dc3970e770e8439dc0830e772b7c39dc4d90e772b3439dc2330e7712e439dc7650e772b2c39dc79309c912ae0d684ab93ee12ae55d84ab89561cee0be873b90222b1a255c4ab0e771b0c19644ab957612ae2f084ab958212ae2ed84ab8bca12ae2e884ab819a12ae54284ab868612ae3cf84ab810a12ae56e84ab89561cee0be873b8c361cee1f0873b82b6) (ReplayFast.packedGroup 6 0x2dcc31541318e76085a041c683042d01c62158adc80772b3c01dc03b00e32b7c038c00100e31784038cac100e30334038c07101070214041c2830107202456640718522000201dc03b00e310b4038c00100e306b4038cacf00e31784038cac100e3176c038c5e500e31744038c0cd00e30ea4038c08500e30a44038c45100e30cb4038c28300e3054c038c17b00e32b1c038c07101070894041c2cd0107298c041cadd01071094041c42b01070c3c041cad501071e6c041c6e501070804041c57901072b34041c2ff0107187c041c66110c901c6567807180e2020e1488083810a020e22880838752020e0ff8083840e020e21b8083813e020e26380838dae020e1ee80839452020e041813195ba04c631681318b0204c620e81318a2204c6269853881071144041c29101070214041c1ff0107131c041c09f0107081c041ca6301072acc041cadd01071604041c0a9103501c60278adc8077000401dc1ad0077178401dc5db0077033401dc3a9007701c401dc29100770cb401dcadd00772b3c01dcac100770a4401dc4510077020c01dc08500770a0c01dc225007718ac01dc34500771a1c01dcacd0077202401dc43100771fe401d4083810a020e1d3839a80e30004038c3a900e3020c038cac700e301c453940bd8abe213a041c29100010056272801583e21e62000c08300030a2c000cadd000328a4000c79f00031e84000c34300032b3c000c001002b2b7c00acab3002b2b3400ac489002b202400ac7ff002b290c00ac629002b189c00ac6b1002b1a7400ac7d3002b0a0400ac0c1002b04c400ac4d5002b10b400ac42b002b16f400acad5002b048c00ac22f002b076400ac0bd02bd00065678001835a000656e80019ebe00066c48001945200063cf80018f4200062ed8001991a00062f08001958200062f280018ba2000656380018cfa0006565800188fe000633f8001959a00063fc8001836e00060008015885a005621280158856005618780159a0a0056235801595aa005672e80158ed600563ba80158e26005616e8015842e005622b8015882e005611c84e480032b1c000c67d0003020c000c67f00032b34000c1b700032b2c000c49500032b3c000c1ad00033624000ca2900031e7c000c7a100030d0c000c5e100032b04000c5db00031794000c0cd000304cc000c6c70003005400041b7959e06de56581b78ff206de51481b793de06de53781b7862a06de30d87fc80032b74000c13300033d7c000402f8f4a12c200acadd002b033400ac4dd002b183400ac225002b218c00ac02f002b2ca400a40019a0a00065668001959e00065258001895a000632c8001837200060db80018ff200062f9800181820006181800192920006042800188fe0006646800195aa000617980018c56000636c8001861a00060be80018d62000625d8001887600060ac800191a2000600086f9874a1be6435822c85e73974179cad505e72524179cacf05e70894179c76b05e71dd4179c2dd05e705fc179c44d05e51b1e56586c7959a1b1e3fc86c788ae1b1e27286c78466137233fc67d0cff2b2c33fcac70cff2b3c33fca290cff1e7c33fc76d0cff2b3433fc7f90cff146c33fc62b0cff0c5430dc61b0f310b7656682dd94960b7634182dd9c020b766e482dd85620b7669b82dd8dfa0b7601c82dd89d60b7642482dd9b320b762aa82dd8a920b763d482dd9a260b7669582dd89d20b7642582dd9b2a0b762a282dd8aa60b762ad82dd908a0b7632282dd844a0b761bb82dd959e0b7617182dd9ede0b7613682dd8e520b7655982dd903e0b7677f82dd89620b7618182dd8d0a0b762f982dd86ce0b7629d82dd98e20b7606082dd8cb20b7633882dd86720b761c582dd9caa0b7618582dd9cda0b7667c82dd9d060b7668782dd84ca0b7669382dd899a0b7642982dd9b220b762a082dd8a9a0b762ac82dd908e0b7672882dd9cd20b7673f82dd85ba19fe3f1867f8ac219fe745867f869e19fe229867f893a19fe26387ec8cfb10d456e453188a6165a25ac559108d0db668e836d8dfa0db60f2836d82fe0bce39582f386da0bce179822c892b2b3c24acabd10010f9e68f83e787ce34721fccad507f339741fcc33907f11196359867e88871334221c5570887214c363412195aa048672e81218f4604821a2cacf068b2af41a243f99cd21be21f9c3c90fd10d46242853082ff0d3c2254171899a214a0adc55902b7155c0adc84710a902a656680a98ff219f2017cac1005f0214017c319005f0d5c017c74d005f0fcc017c02f015302a40adc46502b711344014015958200560428015863200563a680158b8e0056017801588de0056226801582fe00560b88015802a0daa08fc0d104c5020e56e808382b6020e0c080838106047e216811f8856047e563811f95aa047e2bc811f8446047e16c811f84d2047e566811f8f42047e3cf811f823e16f2041c15b0107088c041c15b01070604041c2cf01070d0c041c79f0107020c1a8cadf06a3125456640838f3e020e0ad80838302020e1a880839566020e2f080839582020e2ed80838bca020e2e88083819a020e0428083865a020e0a98083872e020e1d08083810613120adcadd02b7056c1fcc5d107f317941fcc1ad07f32b3c1fcc2e307f338041fccf6f07f3176c1fccc8d07f317841fccac107f303341fcc7a107f3))) (q (q (ReplayFast.packedGroup 6 0xa4400c41a788e6069e3338532830f0c2c0c3c38b030f0abc0c3cc8d02871c1c06840fd8ac220fa00ccacf00332af400cc00100332b0c00cc17b00332acc00ccadf00332b7400cc01901fb1f3c07ecad501fb0fbc07ec3c101fb1d3c07ecad701fb1f2c07ec0cd01fb0d0c07ec18701fb1e7c07eca2901fb29bc07eca7101fb297407ec43501fb2b2c07ecac701fb2c1407ecacd01fb12b407ec7f901fb19bc07ec5f301fb056407ec78d01fb03f40a1c0f102870dd40a1c3150287210c0a1c213045902c6131847281072b1c041c9cf0107144c2df401980020066567801995ba006655e8019958600660bd80199566006656f80198032020e215808386ae020e1f580838686020e41a808389ba020e28f808383da128200cc0cd0033000400ccacf00332af400ccac3003305ec00cc39700330e8400cc0870033368400ccacb0033053c00ccc8d0033050c00ccc71003319c400cc38b00330c2c00cc08f00331b0c00ccab300332b7c00ccf5f00333dbc00cc2e3003312c400cc53b00331d3c00cce8b00332b5c00cc37700333bfc00cce0100332b5400cce5d00330064041cd3701073624041cacd01073724041c2b101071fe4041c77b010702c4041c63b01072b04041c54901072d84041c5d7010717bc041ca2901072974041c5f301072b1c041cd05010711fc041c56f0107344c041ccf901072134041cd0f010713ac041cd2d01072124041c4e901073664041c84b0107150c041cd950107154c041c53f0107156c041c54d01072114041c55901071914041c8470107020c0d3c851034f155c0d3c54b034f14d40d3cd91034f214c0d3c4cd034f349c0d3cd1d034f1cd40d3c45f0f0102c656680b1959602c63bd80b1959e02c63fc80b19b1202c615880b19b9202c672e80b195aa02c66d080b1811e02c655980b195be02c67af80b19ede02c656e80b185c602c625880b18a7602c655e80b186ee02c677f80b19c0202c656380b19a0a02c651480b19a2602c642680b189d602c642480b19b3202c62aa80b18a9202c623f80b18a8602c667c80b18aa602c668780b18ab602c669680b1908a02c627480b18c8a02c642580b19b2a02c629f80b18a9a02c62ac80b1908e02c61a180b1830e02c653780b194ba02c625680b181ea02c604180b190a202c62ab80b18a9602c629a80b19b2202c642980b1899a02c669380b19a3a02c637e80b187ce02c60f080b183b602c621280b18df602c61b680b1837203c2043c6cb1585006656e801995aa006656780199452006656380198eda006636e8019959a00663cf8019886a006656580198db600663fc851a80032b74000c01900031784000cac100030004043cad7010f021c058c5db01630334058c0b1034f0a2c00cc2310033069c00cc01904a32b3c128c41d04a30a04128c777158d08c60d3823195762b3a0d3c1a704630064118cacf04631074118c00104632b5c118c62d04631d84118c6b304630e94118c34f07d1069e00081a795ae069e56781a7957a069e55981a795be069e00c81a7834e08c60be874e834f114c0d3c34f034f0e940d3cacf034f1a1c0d3c49d034f14ac1f8415385d20d8a058c1810ef102ae6d180ab8f8a368200cc01901570004055c7ef15ad029e28f84dc80a31acc1794019959e0066000801995ae00665668019814e00661128019846a006600c80518ff20146315805182fa1d3a00ccacd0033029c00cc225003307ec00ccadf00332b2c00cc4b90033033400cc5e10033176c00cc00100332b1c00ccad700330e9400ccac10033021c00cc34f0033114c00cc0ab00330cbc00cc3f700330d3400cc251003310b400cc41f0033120c00cc30f0033170c00cc52f00330c0400cc3b100331b9400cc1bb003310e400cc0b10033014400cc2190033054c00cc231003300640d3c1db034d0bae15984b484a32b7c128cacb04a312e41fd423588ca2b3a0fdc30d159d02ae56b80ab88b202ae175832a814f0004053cad7014f2b3c053c5e1014f1744053c5e5014f2b34053c1fb014f029c055cabb01572b1c055c77701570d14055c2f701570d3c055c3a507d1029e56b80a79582029e04380a7958e029e22980a7959e029e1d280a782fe029e1a780a7865e029e24e80a78142029e05580a78432029e11a80a78352029e10280a7814e09460e4825180ce0946128830395be0c0e404830382fa0c0e359874e84a30944181cacf06071fe4181c77b060717cc181ca4b06072924181ca290607085c181c45706070c54181c21d060728dc3e842519596094625c825083f72b3c0fdc5e103f72b040fdc00103f72b5c0fdc08703f7176c0fdc0cd03f70c0c0fdcabb03f71dcc0fdc2f703f70e940fdc3e103f71b440fdcad503f707ec1a5430380020c0e1818ad6861b2acc1b44303959e0c0e027830388a6165a0dbc4ef036f155c0dbc293036f21440dbc533036f394c0dbc23d036d0bce55b865e851f3dc4267403b95be00ee55887aa8003000401dc28f00750b7611282f084730024328422f8aae08be428822f9ca6057a0dbce6f02bd06b60bd8790802f11b400bc34909410046560801186f2004614380118022005e00b8ae082bf0a740afce6b02bf016c090ce8502bd007600e8ac081072b54041c66d01073d04041c37301070964041ce5301070b2c041c1210105057e13284788267) (ReplayFast.packedGroup 6 0x2b2424bcac7092f1b7424bc5130a15084624b8aca829308440a4c1490bc313141f445d7949612b22e8c4551599165e2da859796c61002184c3430c15032656e80c98b2e032656180c99592032656a80c98612032606485d18ada2b02184cad506130c242e8c9d5158d0c2656a830995860c265648309958e0c263bb83098ada0c265608309810a0c262e883098612175e1fa83da8ba3182c1a145978686165e21584d4872f076c1cbc3970b0b2b7c2c2c3ef0b0b0efc29c457388be2b2a2b8c6ab134515b6563856d8dc615b62b7850a825f1d940974565958e159616c85658a2615962cc85bc834b02140d2c48d034b2b240d2c08b034b02140d2c3ab034b069456045638ff218aa036c06d0431142e2858ac6874b0e942b1cad70ac72aec2b1c9f70989142e4ea850a8147182c051c0a309b1158610985f28abf27bc2afc9fd0f010fe656a83f98cda0fe613283f99cba0fe672983f985960fe673483f98aa20fe674283f88ab729242f945598a722b7a197c39b065d0b8e04a8510805f00bc17144b189620b8a2abc57305c514e652185398ffe0cd224dc4a109372cdc24d452b90662b3228fc9ef1065099e299826784ce199a28dcd2b053513ae67c808e85a719d416944d3987a134e61f84d38f821ada0bcc2f102f320ec0bcc26902f10a76108847080b70a7402d43fb88a61272017c02f15bd037625c80dd87f6037611980dd8eca037625c80dd8c5a037606e8ade88fb10ac30542db85b62b1a0bcc17905b10b6e373847c85a70b6c169c4d305a73c0c169c2c505a702f4169c67305a50c4618889a289d30c94274c45309d31ca456b44e7869e139e04684e788a620da267c7f509cd096e277825b84b2096e149825b8a76096e299825b899e096e11e825a868f15b41a344e78b0a0d1a269c56d0ae1132e2c2857085a70b4c427429b909a0a6a01cc0390995133642684ca811f023c68a4473811e344a156c7a91a25098e13182ac84cf099c239424d849a214216dc2db107d095e12b884484ab0954423429b85362122265c4eb10910a6614c884a861713a442542af855e0c2a137c1a904dd125641a8adc85ab1df416a431784660c5a22ac455159d11e61448ac8867b0d0c26c40a585420cf204bc097014911ae1ae88ec88cb05f435e446182fa1aea13dc44d04f505660ac8ac488bf206456f445b8686203222cc41d0ec111563fc82808887115c31e443b9b2210ee687835487171a0c1c544379cda10de3368e5e852f0a5c42943fb84ea2b7a1eecacd07bb2924342425b9ee2001e003825b84b6139a196cd0f06590f0652087de874f158c40a439b8ab621121c5c3450bfd0486732812080b330f402ccc3f00b301641c5c5fb042d0e1669380ef81de06da1b9c66b0d8104c663881318cb604c215dc0b109dd00de1c28037806e0aea1b6c48b1b4509962b2826584ca0db63778e82865b0cb4165432b81160caa1b4c6c906d3085c1b1cc3d06c7186461f43559a4e05c2003c29d000f016c003ce6b000f3a04003ce7b000f1f6c003c55f000f20fc003c84f000d0d2e1aa8ace868b18142fb432f8c8a1c120dbcacd036f37240dbc3e7036f152c0db432d90a20cb6693844281df03bc29a430d80720c36275830d90920c366cc830d85620c362a1830d857e0c362a4830d8f520c36338830d87160c36185830d99f20c3668a830d9a560c36274830d90960c366ca830d8a7e0c362a6830d8ab20c36423830d9cae0c362ae830d9a1e0c36693830d899a0c36429830d9b220c3629a830d8a960c362ab830d90a20c36729830d85960c36737830d82be0c3611e830d8a660c36149830d89de0c36239830d84c60c36068830d987a0c3661f830d8c2a0c3630b831a860727bc181c9fd04390bde216850a85e71db43ad415982ae0566582815884f706ac13d4251864e0f6a0d3c263034d08c61c5830a823f047c239422d8a9608b6687822d8a6a08b669380ef82e2364204dcc3d013730fc04dc0ef013507b60be81ed82f218b20dcc2ff0409069656b81a58bae069206eca4301bb261419a409b987a026e61f809b8d92026e3e084ca80332b3c00ccabd0031026604c809a8033000400ccac3003305ec00ccacf0033033400ccab300332b7c00cc1b90033076c00cc01901bb2b5406ec5c701bb0d5c06ec3a101bb1c2406ec08701bb2b3406ec77b01bb1fe406ecac301bb043c06ec7b501bb03743d6401980321e820edc3970af500665678019819a006600080198032076e55981db95be076e56381db8372076e56681db9452076e11681db84a2076e56081db8bae076e2f781db8ade076e3fc81db8ef6076e56181db95ba076e0bd81db821e076e0ed81ed846207b621681ed884a07b62df81ed8b7a07b63ba81ed862a07b652481ed815207b2128c00104a308b4128cac304a305ec128cadd04a328a4128c08504a3144c128c25105e710b4179c42505e716f4179c31505e70024179ca4905e71944179c0a910b90946305834283db07b4128c233095d07b60bd81ed8e9e07b656b81ed862a07b64f781ed89ca07b621181ed81ba07b630a81ed842e07b63f381ed884207b64a481ec8463182c1a1422d8ff208b63bd822d945208b63b6822d8e5a146a0f6c35d03db115423041e188b61d5a0edcadd086906e656781b9956606e656f81b995ba06e656584348033)) (q (ReplayFast.packedGroup 6 0x96e1c3825b830e096e351825b8d62096e34e825b924a096e239825b991a096e098825b9a56096e068825b8616096e131825b9b2a096e687825b8a8a096e693825b8aa6096e0b8825b8016096e6c8825b8a82096e2a6825b84ae096e322825b8576096e2a5825b84b617de3b385f7851617de11185f785b217de41585d684b7014412dc74f04b73a2c12dcdc904b72b2412dcf5f04b728ac12dc42504b710ac12dcad504b728a412dc6fd04b7362412dc57904b7000412dc3ab04b7341412dce5d04b734dc12dceff04b73d0412dce0104b7024c12dc4b504b719b412dc85f04b7394c12dc2af04b739a412dc73904b707ec12dce8504b7089412dc3a704b7178412dc4b304b711e412dc78504b72b2c12dcda304b7085c12dc58704b71c0412dc68304b5178656485e1876217863ce8594857714d415dc53d0577368c15dc293057711fc15d45958ffe165652185958d0a16561028595864a165624385e08aeb1d3c2bacac90aeb2b0c2bac0010aeb0bd42baca2b0aeb0d0c2bac3090aeb10942bac42b0aeb2b542baca290aeb1bf42bacd890aeb15e42bac3ab0aeb34dc2bac42d0aeb15d42cac7670b2b0a2c2cac2230b2b0b642cac4af0b2b08cc2cac5d70b2b165c2cac0810b2b0f642cac0a50b2b0e942cac31d0b2b16542de45d78856175e56a85d78af2175e21285d7885a175e18785d78b86175e1d885d78f3a175e2cc85d787ba08222bace8b0aeb0c242bac42b0aeb2b0c2bac4250aeb10b42bac5750baf18842ebc62d0baf1d942574575807215d66cc8575856215d66e485758aaa15d670085758a9215d65648575812615d67af8575945615d656a8575945215d656185758af215d600085759a0a15d672e85759ede15d602885758b6e15d62ba85d78e4a175e35185d78d3a175e0d085d78bde175e64685d78262175e2eb85f78ce217de56585f79b4617de11885f78e0217de2a185f788e617de67c85f78aa617de69585f79a1e17de1cd85f7861617de69385f78c8a17de6ca85f782e217de29f85f79b2217de2a685f78a6a17de25a85f78a9617de42f85f7855e17de3ff85f7948617de24485f7854617de3ce85f7842e17de2de85f784da17de4f781f681df19c4077c23101df0874077c00901df0864077c1b301df0074077ccef01df00dc077ccf901df02c4077cd0f01df132407745d78bae115a2f7c0bb0bdf06842f7c0ff0bdf085c2f7c26d0bdf19742f7c68906050abe77f82af95be0abe01782af86ee0fe20aecacb02bb1fe40aeca490a6d055e564815782ba055e0ab82af810a1342088c7e507d500a60258029822200a6014803484cf0ab4133c4cd04cf3664133c54304cf154c133c39b04cf0ac4133c2bf04cf1524133cd2b04cf0c2c133cd9504cf14fc133c54d04cf12d4133ce5704cf1574133c67104cf00dc133c2af04cf33e4133cd0f04cf349c133c17104cf3644133c53504cf152c133c85f04cf394c133c2cb04cf39bc133c15f04cf1a0c133c23d04cf0da4133432d855a0cb6266832d9b320cb62a1832d9a560cb6185832d9b2a0cb629f832d857a0cb61cd832d85620cb615f832d8a920cb66e4832d86ce0cb62a6832d8cd20cb625a832d991a0cb672b832d84620cb62ae832d99f20cb22f4c6710bd30e1c2f4c3630261069e01c81a79b32069e2a181a78aa6069e23981a79a56069e18581a79b2a069e29f81a78a9a069e12b81a78562069e31d81a78016069e25a81a79cae069e2ae81a784c6069e68781a79a4e069e0b881a79b22069e29a81a78a96069e42f81a79ca6069e16581a79cde069e0af81a7850a069e11e81a78bd2069a2bacac30aeb15d42f7c6b10b6d17963ce85e58e1a17aa2e2cf5f005d08b642f822d99f208b208ec0150239165e10885979596165e386847889572b2c255cac909570004255c4790957188c1f0c70d0f310d56564835595960d563bd8355844a0d5638683558a3a0d561aa87d6874b2b241d2c3b1074b1e741d2c51d074b08241d2c44d0d090d56192826c85eb1e0c38542e58a7e0b92049c76b01250b962a682e5896a0b9674582e595ae0b9668282e5958e0b961c582e587f20b9638282e590be0b9605882e58a960b9667882e599de0b9629a82e58e060b966c882e587ce0d5212dc2cb04b702c412d405180a22b320fac1a903eb06ac10c40c98f3a03263d885c480a32b1c028c83900a1024e3fd828080a32b1c028c77700a32b74028c2f500a32aec028c05101270324049c28b012707ec049c455012707d456f4051958e01463bb80518126014655d8051846a0146359805180a20b9614582e590760b9656f82e58ff20b9656582e584460cfa049c09305cb20e4563409381262b720aac6850409024e04981558eee2b1a049cac701272b34049c2f501272aec049cac901270d0c049ca29012728ac049c59701272b2c049c45501271fe4049c77b01270a2c049c83b01270324049c6a301270004049c4b301271b8c049cac101270214049c09302ab0e940aaca4902ab292c255409387d2024e1f7809382aa024e1f080938926024e04982e585ca19ea2cbc3430b2f2b342cbc4d50b2f124c2cbc3e90b2f0e942cbca430b2f2b7c2cbc4b9095d142e2b68ac0892f165c56142f595ba0bd2154c2a915ad0bd63b982f595760bd617a84978686125e24b850b95aa142e21584d4892f) (ReplayFast.packedGroup 6 0x4f60a4813d84da1d1a09acacb026b115409ac7f9095503ce56480f3959a03ce00080f385ea03ce56a80f38af203ce31180f38c4a03ce39280f3834203ce0798135851604d6111813585b204d60bc8135883a04d65158135895e04d611981358b2e04d61ec8135886a04d6040813583be04d656f8135854604d618181358782085a079c62301e71ff4079c63501e72b2c079cadf0869030602880c1861203067b780c1818203ce7af80f3826a03ce55980f3805e03ce56680f380a203ce21580f395aa03ce56180f3959203ce00080f38af203ce56b80f38e9e03ce0be80f38b6e03ce49280f3925203ce09880f3892e03ce1d580f3830203ce62b80f3884a03ce51480f3827a03ce64680f3828e03ce079814f8dd2053e112830e827b362409ecab3027b2b7c09ec377027b05f409eceff027b04f40a7c479029f2b2c0a7c4b9095d04f6514813d829e04f6112813d886212ba09acad7026b1d3c09ac429026b2b3409ac765095d030656680c184b6030618480c19ede030652e80c194e2030653780c19592030651580c19566030656f80c186ee030602880c19ebe030601780c19b12030669b80c1884a030621580c195aa030651480c18dfa030601c80c19b32030615880c1958603062bc80c1800203061d580c19a0a030672e80c1885a030677f80c19b9203062aa80c1818204d60798135861e04d625981358b7a04d623c8135844a04d64168135903e04d63b581358eea04d641481358f0a04d656581359b4604d637481359c0204d624b81358b6e04d620b81358e0204d62a181359d1604d62a48135871604d615681358aa604d66958135873604d618581358c8a04d66ca81358c8e04d629f81358a9a04d625a81358cda04d6741813c81e72974079cac901e72b0c079c57901e70004079c3ab01e70ec4079c79d01e70824079c68501e71d9425740c19b12030669b80c180a2030621280c19592030621580c195aa030651480c18dfa030601c80c19b32030615880c19b9203062aa80c194ba030651580c1956603067af80c1805e030656180c18af2030600080c198ae030668280c19cba030621680c18516030670080c18a92030607980c1987e030624b80c1891e03061c380c1830e03060be80c18d46030635880c18d3a030641480c19046030649280c188e603063a780c1991a030618780c18b86030609880c19a56030674580c18f3a030606880c1861603061b380c18be6030613180c19b2a030609a80c1818206e668781b98a8a06e619c81b99a4e06e62a981b98c7e06e60b881b9873606e66c881b98a8206e615d81b98a9a06e62a581b9896a06e642f82ae81e73624079cac901e72acc079cadf01e72b0c079c00101e703cc0dcc47903732b2c0dcc4b9095d04f672e813d95aa04f6745813d874e04f6265813d9e0604f62be813d81fa04f673f813d9cd204f6728813d9c8a04f6437813d90d204f62d381f681e70a2c079cab301e72b7c079c37701e72b24079c42b01e72b54079ca2901e72b0c079c57901e70004079c3ab01e7315c079ceff01e703cc09ec17d027b051c09ec13d037316dc0dccc8d037331c40dcc14f037308940dcc431095d053e215814f9cba053e69b814f884a053e37e814f8072053e6cc814f8562053e6e4814f8aaa053e700814f8a92053e682814f8ce2053e118814f88e6053e695814f8616053e6ca814f8a8a053e2a9814f8736053e322814f8f3a053e371814f8762053e52e814f9456053e56a814f883e053e0dc814f903e053e3b5814f8eea053e386814f8546053e1b3814f8d0a053e2f9814f99e2053e20b814f8cb2053e102814f8182053e67c814f88a6053e222814f8672053e687814f9d16053e10c814f803a053e01b814f84ba053e1b682e481e72b24079c79d01e70a2c079ce0101e72974079ca2b01e72acc079cadf01e70ddc079c42501e710ac079cad501e728a4079c6fd01e72b0c079c57901e70004079cc5701e7107c079cd3701e710b4079ceff01e71d3c079ce8b01e702ac079c5b701e703cc0a7c225029f10c425740f3959203ce51580f3885603ce56a80f3924a03ce09880f38e9e03ce74580f3956603ce56f80f383b603ce3ce80f38dc603ce1d880f3851603ce70080f39b9203ce52e80f386ee03ce21280f38dfa03ce2bc80f3800203ce1d580f39a0a03ce72e80f39a6e03ce77f80f3829e03ce64680f3837203ce40f80f38ed603ce3ba80f38e1a03ce15180f386ce03ce34280f38be603ce67880f3882e03ce32c80f3840a03ce06080f3890e03ce19c80f38fce03ce03480f3803603ce079825c837310c4257414f9592053e3ce814f8762053e0a781b98e7a06e61f481b98c3e06e624381b8836710940d9c651036711a40d9c4450d1d02ae56a80ab8af202ae68280ab8d6202ae34e80ab8c4202ae41480ab904602ae39280ab8b8602ae2f980ab834202ae05d80ab83ee02ae05581b3826a06ce09881b3863606ce00481b38ce206ce10c81b3865a06ce0d98cee84b72b3412dc25b0aeb10a42bac765095d096e6c4825b9a6e096e184825b884a096e564825b8856096e56a825b9452096e37e825b8072096e6cc825b8562096e6e4825b8aaa096e515825b8686096e561825b8af2096e000825b8756096e62b825b9a0a096e72e825b9ede096e2ba825b987e096e24b825b891e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66563801995ba006600c80938eda024e56480938612024e21680938856024e027809395aa024e09d80939586024e0bd851280332b7400ccac900330c2400cc42b00332b5400cc0c1003305ec00cca29003310b400cc4250033024c00cc0ab00332acc00ccadf00332b2400cc051003328ac00cc4350033040400cc01901df1e84077c82d01df144c2df40ab861202ae06080ab812602ae55980ab80a202ae7b780ab9ebe02ae01780ab959202ae56680ab80a202ae14580ab803202ae17a80ab9c0202ae58280ab885a02ae0bd80ab956602ae56f80ab83b602ae1bb80ab9b9202ae6c480ab884a02ae21580ab8e9e02ae56b80ab945202ae37e80ab9d1602ae68280ab883e02ae69b80ab9dfe02ae51580ab94ba02ae21a80ab959602ae6d080ab8ff202ae14480ab815202ae1d880ab8dc602ae05580ef8c5603be11280ef8e1a03be10280ef8afe03be24380ef826203be41280ef8e1203be33880ef991a03be00d80ef846203be01b81a681572b24055cacb015712b4055cacd01571dec055c7f9015711fc055cda101573724055cd05015719a4055cc8d015702ac077cc5901df17a4077c32d01df08c4077c28501df1a0c077c1a701df0874077c0fb01df0bec077c0d101df28dc09840ab959202ae56580ab895a02ae33480ab991a02ae41480ab9b9202ae01c80ab9b3202ae6d080ab8a8602ae2a980ab873602ae68280ab88fe02ae15680ab9a5602ae18580ab9b2a02ae29f80ab8a9a02ae25a80ab9cae02ae72e80ab89da02ae2aa80ab8a9202ae32280ab959a02ae3bd80ab8ff202ae56a80ab8af202ae05580ef8c6203be2e180ef89ca03be00a80ef8e4a03be07780f3833e04c2049c1030127024c079c0f302332b3408ccac902330c2408cc42b02332b5408cc0c1023305ec08cc74f02332b5c08cca29023310b408cc425023328ac08cc119026b040409acacb026b033409ac7a1026b1e7c09ac7f9026b1ff409ac223026b159409ac4af026b043c09ac9ef026b08cc09ac26d026b0e5c09ac26109c9040e049810381e6040e06081038612040e21681038856040e56a8103884a040e564810382f6040e51481039456040e08c81038202040e31c810282032b24080cacd02032b2c080c77b02031fe4080c2f502030a24080c3b102031b8c080cac102030214080c20902030bfc080c68502030f74080c62f0203292c080c15d02030874080ca370203040400a411995920466515811986860466566811982f6046621a811983060466257811995be046611981198eca04665218119872e046629c81198186046604381198742046619b83ee81272b34049c28b0127024c08cc7fd023318d408ccacb02332b7c21a409381e6024e060809382f6024e0498119819a046608c8135864e0f6a08cc09302330c2408cc42b02332b5408cc0c1023310b4081cacd02072b24081c17b02071d3c081cad7020728a4081c7a102071e7c081c5bf020716f4081c81d02070354081cacb02071bc4081c3150207157c081ca49020705242f940d5959a035621a80d5895e035656f80d5846603563e980d589760f5a049c30901270304049c17b012710ac049cad50127144c049c28b012703cc049cacd01272b24049c30901270304049ca290127024c06ac0d502072b2c081c28902071154081c7f907c1035656480d5945603561a180d5960a035614580d5959a03560bd80d5884a035621a80d58306035625780d595be035611980d583f603561cb80d58a72035611280d5818603562f080d5810e035625980d5874203563c2879681272b24049cf5f012728ac049c28b01273804049cb05012703cc049cc5901273724049cacd01273624049c05101270c24049c425012710ac049c0c1012705ec049c74f01272b5c049ca2901271bf4049ce8b012710b4049cd05012734dc049cf6f01273bfc049c1190127024c06ac72501ab065c06ac13101ab24b406ac0d502071afc081c13502072b2c081cda1020711fc081c28902071154081c7f902071dec081c3b102071b8c081c22502071dd4081c59502071194081cadf020700bc081c4f702070ddc081c2170207099c081c10306f104d61a1813582f604d60768135830604d62578135821e04d61198135872e030a049c11901272b24049ca2b01272b34049c2f50127024c09ac309026b10ac09acad5026b05ec09ac74f026b2b5c09aca29026b04f409acacb026b0a2409ac455026b1fe409ac5e5026b1dd409ac1e7026b17bc09ac7f1043903ce56680f3959203ce18480f3885603ce56a80f3818203ce0bd80f38e9e03ce56b80f3945203ce21680f3800203ce2bc80f3875603ce0798135826a051e14581478446051e16c8147828e053e415814f8c7a053e494814f829e05e6160817986aa05e61928179890e05e60408179898a13e20a7cac9029f00040a7c4b3029f15940a7c785029f27bc0a7c26d082d051e20e81479452175a09acacd026b04d40a3c7fd028f18d40a3cacb028f2b7c21a4135959204d65668135800204d617a8135861204d6215813595aa04d62bc813582f604d63a7813595ae04d65148135885a04d631881358e4a04d609a813d959a04f60bd813d8e9e04f656b813d959204f6515813d886a04f6257813d95be04f6119813d8eca04f6521813d8a7204f63e6813d833204f610e813d8606) (ReplayFast.packedGroup 6 0x14600c80519592014651480518182014621680518856014603280518f42014604280518f3e014655e805180520146061805183da014656a8051884a01465158051959a0146049805180a202560468095818e025605480958406025622884e880a3014404ac0c1012b10ac04acac9012b28a404ac425012b019404ac093012b006404acacd012b28ac04ac42d012b1e8404ac085012b1e7c04acabd012b00a404ac0c3012b07b404acad5012b0ffc04ac08d012b0254063ca49018f292c30e40958d5602563cf80958f4202560668095945602565148095957a025607a8095815202562f9809589d202560a88095840a025618a809581e202562de80958f1a02562b7809582b20256560809587c60256137849c81270064049cac901270304049c42d012710ac049c06501272af4049c0290127030c049c1ed01272b54049cacb011b1e7c046c7a1011b28a4046c0d5011b18e42de40658032019655e8065805201960608065884a0196215806595aa0196061806580ca0236049808d8c5a02360f6808d8516023616c808d812a0236564808d94560236566808d8966023605584ae80cb2b24032ca2900cb0304032c42500cb0234032c4f300cb0064032c42b00cb2af4032c02900cb030c032c1ed00cb10b4032ca2b00cb0194063cacd018f0a24063c77b018f1b8c063c0c701bb040406ec28b01bb0a0406ec71701bb179406ecacd01bb267c06ec99b01bb16c406ec1e701bb087406ec1510ab5031e1e58ac0811b0304046c42b011b2b24046c425011b0064046cad5011b024c046c0c3011b28ac046cacd011b0234063c4b3018f02ac257408d959a0236564808d945202361d8808d8f3a023604680c7874a031e18b84ae811b2b24046ca29011b2b2c046c019011b2b34046cabd011b0a2c046c3ff011b12bc046c0dd011b0c5c046c32502a9021656a8085811602160468085810a031e56b80c79582031e4a980c791aa031e2b780c79082031e34980c78b7a031e2a780c78b5e031e4f780c7824e1a42061c4af01871d9456640c18686182a059c4210b8102ae11980ab8f0a02ae3bd80ab84fe00ea049cac901270214049c48d0755019600c806580ca024e495809395aa024e215830880cb0064032c06501270894049c2230469019656480659452019600c80658d660196000806581260196215806595aa01962bc80658c7a01960278065884a019620f8065885a01960148065957a019603280ab83da02ae00c80ab8d6602ae56480ab957a02ae31680ab851602ae51480ab800202ae56a80ab8af202ae31e80ab875602ae02880ab85aa02ae04a80ab8b7a02ae2cc80ab801202ae36780ab84d602ae05580b389ce02ce56b80b393de02ce46a80b3849202ce54280b3958202ce0fa839081570d4c055c105096502561458095959202565158095945202561d880958f3a025610480958d0a0256040810080cb2b24032c42b00cb2b54032c3ab00cb1094032c42d00cb00a4032c065012b16f404ac7bf012b2b2c04ac0ed012b06ec04ac3711599019620e80658762019656680658ff201963ff80658eca0196565806583660196076806586e20196032824e81270d0c30540839586020e495875080532b24014cadd00530d0c014c01900532b0c014c6b300530004014c029010716dc041cac7010715e4041cad5010710ac26a402995ba00a649580298e92135200ccadd00330064014c02914e500f63b28300805300f4014c17b00530064014c3a900530fa4014c02901071244041c4d5068500a601e8029812a00a601480838032020e1d4808382f6020e3a7808395ae020e0498083897a020e00c808382f6020e3a7808395ae020e5008083835a020e56a80839592020e514808394fa020e23d8083958e020e3b680838db2020e04180ab8eae02ae09180ab8426087204ac019012b114404ac093012b00f404ac17b012b0ea404ac3e9012b0d7404ac74f012b06b404ac343012b29ec04ac511012b2b1c04ac4d5012b2b5c04acad5012b10b404ac581012b2b0404ac841012b1d1404ac56f012b064c04ac1a5012b080c04ac1ff012b02cc04ac0610ca1024e1488018807b2b2401ec019007b2b0c01ec03d0127013c049c4a90c1500f600c803d958600f6254803d875200f6148803d88a200f6171803d807a024e112809384460bc201ec051007b006401ec4a9007b0a4401ec3a9007b114401ec511007b2b1c01ec74d007b2b5401ecac9007b2b0c01ec001007b15e401ec3ab007b080c01ec1ff007b02cc01ec061007b19443054029958e00a6014803d803200f6228803d852200f6564803d8a2a00f628e803d844a00f60fd8acc80530254014cac700532b7c014c01900530ea4014c17b00530fbc014c3c900530fa4014c34900530d6c014c38100531d8c014c0c300531d3c014cad7005306b4014cad500531144014c29100530ec4014cac900531b8c014c51d00530804014c0930053055c014cac10053087c014c1dd005300f4014c02915c102565618095958e024e56f80938032024e22880938522024e1d480939592024e28a80938dc6024e28e80938402024e0498095958202561128095859a02560ee809585c6025604a80ab850602ae25380ab87d202ae06380ab8ba202ae24280ab887215ca049c45101270a44049cac901271454049c2dd0a39)) (q (ReplayFast.packedGroup 6 0x13c18440619592018656180618002018604b80618966018600c806182fa01860a6806180c209ee53e827b8c0209ee13d82e7892e0b9e56a82e78856182a13dc01904f72b1413dc73d15990536561814d80020536146814d8c5a0536566814d8faa053653e8600812f0ec404bc097029b2b340a6c76509b1025e56480978032025e56180978002025e0be80979076025e31680978452025e1c880978116025e2dc8a7c80c30d0c030cac700c32b0c030c17d00c32b24030c00100c316d4030c5b700c32b74030c45100c30b34030c45900c30064030c2fd00c315e4030cac100c32b54030c27b00c3081c030c14d00c310ac030c4b300c329f4030c2e500c316e4030c35700c31d34030c08b00c3128c030c77700c307fc030c83b00c3018404bc7b3012d0536000814d958a0536173814d845605360a683178b720c5e4af834c86032b3c180cab70c690bfe0be82ff831616da0a8c22302a10bd656282f5879e0bd61ea82f58bbe0bd634b867685e718e425941db83b62b7a172c7871599015631c805580aa12ca171c34f0e450b7639e85b685b7033416dc637021d0b5600c82d5958a0b5655d82d58c260b5635a872285a710d456f420f841e15820e5c00108f107161198422827b071409ec1cb0279079e72981e685932b34164c80f0fa5071e0e38ac481871754061428985122b220adc01902b72b140adc9570b45040e0a1815a81bb040c06e40c382ca030a160c43315850aee23e8adc825704ac56f403d8ffe00f2016c02d15810abe2178adc8547158c56741318d5204c2148c41d059103d607a8ace8127024c56740bf803202fa141c0190f8d09fe1ac8ace84ef11cc13bc46309d509be134826f8ffe0b5a0d1cacb03472b340d1c77b03472b0c0d1c825034718240d1c1a304df1394137c70f04df0654247426d857a0352135c26909ed00062ed800180022b12084c1091585099e0d585a084bb098c12ec43b0575096e39c864e84932b24124c5db05e908d63f58366845f1b74563422d881e08b61ea832a84531db4563421b9cba086e158821b8c76086e2a4821b88e6086e28d821b9b32086e2a1821b8aa6086e1cd821b8c8a086e695821b8616086e6ca821b8a7e086e2a6821b896a086e080821b84ca086e10e821b827a086e11680fe84272b0c109c019087d078656b81e193e60782104c091041301fc1f74203959a080e380820387ce080e0588384840331cc100c64b18e100b6174802d819e00b20fbc16903ef2b340fbc7ff03ef290c0614143870e050e118814399f2050e68781438992050e058814382862b320f6c54d1b91048672a81219c9a0486736812082b70ab40adc38702b708c40adccf902b7343c0adcd2d02b70a6c0adcd9902b7150c0adc29902b736540adc53f02b70af40adc39b02b705c40adcd9102b714d40adc2b302b71b840ad404d809a021a0f3ce6b03cf39a40f3c5e31c99077e0be840483bb29441b341db8a722b320e8c4c315b9071e56681c78186071e3a981c7929a085a061cacd01870454061c2a3018506ee0de821a818709cc061412b877a04aa0dcc17d0373062c31540ff95aa03fe72e80ff8f72204a07bc0f701ff05ac07fc16501ff17c407fc0f101ff03fc2ef40f781ee06e608685de836b0d3c1f641b3847a06ce155822e834b069456241ad82c61a2a0bbc2a502ef05dc54241a584e61a020cfc7ff033f2acc41d419388a21d320c4c32503131144252418782fa061e0c5862c82f703f40bdc67502f70b4c0bdc0bd02f73bfc0bdc2c502f71ae42674179958a05e64af880a80df257c0374175833e1c920acca290a6d055e5628157929a0e220aac6c302ab255c0aac95f02ab162456b415183160b62057c019015f2b14057c95f015f2b5c057c34f015d053e0c4814f82ea2b820a4c08b0409051e562814782ca051e0b481478b9e1d4a09ec277158d04d64ae8504815f0064057cac5015f05f437b403d883a00f204bc0af012f025c10c4133959a04ce1398133842e04ce525860e82631dd4098c57702632364098c59b0b65049e02f8c3c823f0fac08fc4810a5d04661a4811988da1272081cb4702070d04081c3c907dd03761f580dd87920372080ce57086d03d600c80f5958a03d6351856281e7209c56540bf8f8e02fe05f85a881df2b2451440ed958e03b63bb80ed81da03be56480ef958e03be36a80ef8dca0b6a076cac701db1ddc36940dd8682037657080dd878a0faa06ac549065d031e15a80c781f20fba061c7850b9503061ae80c191c61262056c34903f902a63fc8816812b007401b409382660bc2046cc57011b2b0c046c535011b14f4046cda3011b0a4c046c48b011b047c277401980322b72042ca3f010b27bc12f401980322b1a032c1b50c0d014602980ac80530744014c1c70ca100660148019844a006600c8051957a014611180518502014656680518eca12ba014cac900530144014c02900cb0064032cabd00cb0bcc032c76d00cb0d0c032c47d00cb2b54032c065010b10b4042c513027501961a184d480a32b24028ca2b00a328a4028c02900a30064028cabd00a30304028c42d00a310ac028c42500a32b54028c0c300a307b4028c06500a31e84028c79f00a30214028cacd00a30144046c62d011b20ec046c28b011b0234049cacb0127031c049c0a90127080c049c22909d1) (ReplayFast.packedGroup 6 0x2b24030c0fb00c320b4030c82b00c30544030c15900c329f4030ca6900c301840e4c519039305cc0c0c01903030c6c0c0cacd03031d4c0c0c27302c31e7c1b340bb868602ee11984d880c30d0c030c061017708cc26c40618636018607d806182a20186566806194d201860ac8061905a01863ba806188e2018619a806182c2018603080bb84222b2a030c31b00c30564030c15100c329a4030c0fb00c320b4030c33500c311c4030c16100c32b7c030cacd00c302ec030ca2b00c301840c0c0c7022705a406140bb863602ee00c80bb81f602ee19780bb95ba02ee21580bb95aa02ee14680bb94fa02ee1a180bb905a02ee3ba80bb8ed602ee41580bb885a02ee03080bb873e02ee1d180bb830602ee1ca80bb820a02ee56b80bb89b202ee10a80bb89a202ee11f80bb822602ee1fe80bb85b602ee39280bb8c7a02ee05d82f482bb07540aec1c90ca105660ac834280c3062c030415989b2056607d8159905a05660ac815d831601820acc23302b303ec0acc77702b308a40acc15102b311440acc28d02b3088c0acc10502b30cfc0acc51702b314840acc37f02b31c7c0accacb02b30be40acc51102b31d2c0acc7b702b31bec0accad502b305640aec3a315ad056618d8159959a0566514815982b20576181815d89a205760ae8181841e060626081818416173207dc32f01f70a3407dc34d01f70d0c07dc4d901f70d5407dc17d01f7041407dc0fb0303060413ec52504fb124c1f541818636060607d818195920606146818186aa06060be8181820a060641781818d4606061a1818189b206061198181865e060656f8181830209f61ec827d847e09f6138827d8f920bda0c0c32f030305440c0c343030313640c0c355030305f40c0c21303032b240c0c0fb03032b7c0c0c23303032b2c0c0c2f9030309f40c0c181145109f6367827d892603b207dc31b01f72b2407dc15101f72b7407dc28d01f70d5407dc17d01f7041407dc82f01f7084c07dc6a301f70d0c07dc34d01f7136407dc23301f709f407dc58b01f72b5407dcad701f7134407dc3fd01f708fc07dc35901f728a407dcadf01f72b2c07dcacd01f71dec07dc0fb05910d6618d8359851a0d660828359847e0d66565835984660d661c0835986fe0d6638f83598f6e0d6627b826086ab05441aac83b14e50d4e1918ad6869b0c6c1a6c151069b1aac1a6cabd10750536565814d866605320a8c82102a32b240a8c34d02a309a40a8c32f02a3054456e40978316025a0a8c28d02a30c3c0a8c15115850d36146834d88a20d36111834d84560d361d8834d8dba0d360ff834d8dc60d36560834d81120d3656b834d869a0d4e5618353851a0d4e1348340869b00641a6c31b069b257c15b434183160412108c4ad04231a34108433787020cde1ca8584865f182c1a1432d86360cb60b4832d82d60e0a195c01919150c6e00c8ac4862f10b418bc30f08190c162338ac681ab11cc06ac4cd01ab13b406acd9901ab155406ac54901ab098c06acd0f01ab34b406ac2d701ab365406ac54501ab154c06ac39b01ab191406ac53f01ab153406ac0d5060b12d4182c0b1060b0b2c182c13d060b217c182c3e7060b09742a5429d959e0a76114828084cf099c41b40fb8bd603ee07d829d89760a7216ec0cd05bb000408741f383e60b763db840085ab239416ac8d3079d0a2e16e840083032abc27840ed8eee03b60768181864e0b5200cc01903032b3c0c0c223030300640c0cacf03030a2c0c0c18106090c1e51886cc860b006416742ff8d060bfe3c9821685fb2b7c17ecab10d5d0bb656e82ed88560c22041c42b01072b1c041c08315a90b9e0c5815485b312e456e42d786160b5e14c82d79a6e0b5e3978d2684f72b1413dc95f04f7167c176424f85fe093e34f840083eb2b340fac77b03eb203c1b3409d9a1e0276688809d9a0e027623f80b081072b0c041c001010500ce5608033811200ce0fa80338066027601a809d813a200a0d9c225036708a416840b5807202d633880b5846202d606880b584c602d604780b59a5602d618580b59b3602d605a81b39a2206ce69381b382e206ce6cb81b38a8a06ce2a981b3873606ce27681b38aaa06ce2a481b389de06ce14981b39b2606ce2a081b38a9a06ce25a81b39cae06ce2ae81b3820206ce12e81b38366092e05a824b89de092e149824b8a66092e09c824b88fe368a0d7c5b7035f17e4200414d84960536182824e820b088c16c40b9851a0b5a04bcac7012f2b7404bc0970173018405cc2cd017305f405cc0b9020b0c24082cac9020b1b8c082cac1020b0ec4082cac3020b0004082c0ef020b0064082cac5020b10ac082c425020b2b54082c579020b16dc082c105029b257c0a6cad7029b114c0a6c7ed029b1e740a6c33d029b299c0a6c38f0d0904164948105924a04163a98acc81732b0c05ccac90173000405cc0ef0173006405ccac5017312cc05cc309017328ac05cc42d017310ac05cc30f01732b5405cc76b01731dd405cc497017315e405cc105017316dc05cc5bd0173110405cc33d0173049405cc0b9029b1edc0a6c94d029b08cc0a6cacb029b18040a6c4b9029b06bc0a6c31d029b190c0a6c1bf029b2b7c0a6c307029b07e40a6ca110439025e56180979592025e56e8097809e0c22030c34300c32b74030cac900c32b0c030c061012f))) (q (q (ReplayFast.packedGroup 6 0x264031c22b00c70814031c50900c7018c033c65109bd018e031806780ce03ca030cacd00c329cc030c15900c32b0c030c15100c300f4030cac900c31144030cac700c31b8c030cac100c302bc030c62d00c3018406bc63501af1ff406bc41d01af1d9406bc09901af035c091c6c302470e54091cad7024704ac091c08902470d3c091c17f02471274091c3f70299035e13e87a0815f2b1c057cacd015f29cc057c151015f2b24057c0d7015f18cc057c70d015f02bc091c123026f2b2c09bc57f026f1dec09bc429026f0dbc515412394e6048e0ac81239586048e56381239592048e0a8812381ae048e31981238eee048e026812395ae048e1ac8123807a048e22881238e9a048e56a8123815e048e38c81238e2e048e0be81238dc6048e5608123959a048e1fe81238482048e3e581238b22048e0e08123907a048e26b81238666048e0028123866e048e1b78123832a05d206bca7301af056406bc17d01af2b2406bcac701af1b8c06bcac101af2b3406bc41d01af1d9406bc7f901af1ffc06bc12b01af2b2c06bc1e915bd01a65618069842601a60008069828e01a61d2806985b2107a02acac900ab0154034c6dd158d0156114805580d2015656a805594e601560c9805595ae01561ca8055873e015606b80558eae015623d805583c20156564805582a2015611480558502015609b805585e201561aa8055869a01560be8055958e015636c8055945201560918055843a01562c780558dfe01560f8805582760156571805580aa076e0a581da832729cc0c9c151032708a40c9c04d05e101a601e806980d2064e55d819280d308a4034c15100d30bc4034c17d00d30d64034c42b00d3171c034c5070c1501360be804d86b2162a01ec04d007b00f4034c2c714e501360ac8a72807b2b3401ec223007b089401ec1fb007b2b7c01ec03d009b11a4026ca73009b088c026c225009b0bc4026c281009b0b34026c27f009b077c026c765009b0e04026c3e9009b2b2c026c04d00d31244034c43900d3129c26f404d95960136034804c814f120c053435186a20faa01ec50700790aee56482bb88820aee15d8ad4807b088c01ec225007b00f4236cadf08db07ec566403d8a0200f6539803d844600f6112803d850200f6566803d8ff200f601e846d959611b624184de88d30d64234cabd08a9119e18b860a88cb217c409446386ae044222ac22508ab088c17841d585b2075616481d480f700a403dcac700f705cc03dc07b08ab110456b418d95aa0636098818d91aa0636490818d865606360c6845486572b54195c5670657216c39241dd959a077616c81dc86372b3c18dc22905e1035619580d485170a2c18d42d585aa0c6a173c695063509ee173831a82ab055418d40b5865602d2125c32b04950276195809c8033006413d425d86560972124c2490635068e0d1831a845b0064116426b84d60c6a101c32b040503de00c80f6826304c418d41478032051a0bcc01902f106260c4831a80df01bc18d40c381860c6a22cc155063505de0bb831a834b00640d241578032055a081c31b02070cac08141438636050e1958142826704cc18d41f783ee0c6a100c2010635077e0ef831a811b0cac04641a78656069a22ac571063502c619580b084c70cac1314231865608c2186c32b061911263b8831a854b0a9418d444189a20c6a21fc0190a1d10ee224831a886f184c18d4433904a0c6a218c019100910be33b831a856f006415b402380460c6a194c32906350ed600c83b48573006415c442989ee0c6a20fc44106350d861b0831a88331bd418d440f8f2a0c6a206c7c3063510163af831a87ff00643a9405d80ba0c6a1f6c70706350f8e353831a82730cac09c437b86560dea14ac32b05290f86281831a87bb129418d43d58c6e0c6a139c27306350f3e20c831a87330e6418d43b987720c6a1e6c01907a90f2e00c83cc878f0f3c18d43ab878e0c6a1c1c38306350dbe00c836e86cb0d9418d43a98b260c6a1d2c0190c010cee19d831a874300642ef439f8b4a0c6a1cbc94d06350e564af831a8723255c18d438f8b3e0c6a1c4c6a106350e162f6831a86e31a6c18d436d8d4a0c6a1acc6ab06350d56354831a869b1a6418d433f8d460c6a19ecb6906350cbe2ea831a8623179c18d43038caa0c6a17bc64106350bd6332831a85b7198c18d42d98ca60c6a164c64906350a5e00c85ba84fb00642dc41af958606be2bc81ae835b0c6c0d6c019035b059c0d64135863604d600c8135826a09f6304875284230c6c108c17d0f5d044e18d8113959a044e56f81138076044e5218112841f00642ce420b8f120c6a05cc151017107561f2856a839305c40e4c297039334dc0e4c72f09dd067615a832282e701d40b9c029040905660ac8ac882df0c6c0b7c957062105661a1815982b205be184816f863605be56e816f945605be351816f82de05ce0008173958e05ce215817395aa05ce2bc81738c7a05ce2578173838e05ce5668173846605ce3048173833a05ce565817385b215620b7c16f02e70c240b9c31b02e71a8c0b9cadd02e705cc0e4c001039310ac0e4cad5039324940e3416f82de2b320e3c019038f2b340e3c753038f299c0e3416f95ba05be3b2833c80c3018440841598ece2b320a8c061158d03ee00c80fb880203ee0cb80fb8dd603ee0b785b880c3) (ReplayFast.packedGroup 6 0x9e564802780ce009e56580278082009e0238027807e009e024802783fa009e176802795aa009e2168027958e009e5148027895e009e11980278132009e013812582fa04961fe8125823a0496560812595ae0496182812582b604961cc8125869e04961128125824a070624e81c187a207061eb8acc813306f404cc45301332b5c04cc1890133290c566402788aa009e0ac80279586009e03380279596009e01280279592009e5638027895e009e11980279452009e2168027837a009e0208027808e009e01f80278092009e0fe802785da009e56a80278132009e01381c18096070656081c1888207060ad81c18732070656b81c1824a070617281c1869e070612981c1893a070620e81c187a207061ec862c8133056404cc06701332b2c04ccac3013306f404cc0410133011c04cc03f013302640e0c18b0383104c56641bd95be063656e818d80ce0636565843482b72b1c0adc56f0dd904761fe811d88822b1a085c387021708c4085ccf90217343c085cd2d02170a6c085c14302170a64085cd9b02173654085c545021705c4085cd9102171504085c2bd02170e6c085ce55021739b4085c265021702fc085c535021712d4085c6e108c903a623f8ac6817f0e1c05fc231017f33e405fc143017f343c05fcd2d017f07b405fc2990b55019e56e8067958e019e01e80679592019e0ac80679586019e0208067807e019e023806780ce02fe05f80e9959a03a63fc80e98ef603a60c380e982aa03a617180e9821603a604c80e987b603a656b80e981d204761db811d8a3e0472060c37701833bfc060cac301830514060cc5901830094060c2ed01832b54060c041018300fc060c04701830264060c40701833684060c361018315ec060c53501830a54060c0790183152c060c533018339d4060c2550183093438e40bf958602fe02580bf958202fe2028acc80cf2b1c033c15900cf2b0c033c067017f012c05fcac1017f1014566406795ba019e234806786b2019e56380679592019e176806795aa019e1108067837a019e1d880678dba019e37280678dc6019e5608067959a019e3fc80678ef6019e41d80678ed6019e38b80678e32019e03380bf95ae02fe22980bf8fda02fe05f80c185aa0306060815b82ba18ba05fc067017f2b5c05fcac7017f0d6405fc7f9017f20ec05fc775017f0bb405fc1c7017f070405fcac9017f056c05fc0bf031b0d0c0c6c1d5031b28ac0c6c2790b59019e563806786b2019e3fc80679076019e3b580678ffa019e56480678ef6019e1c8806785da019e2148067838e019e1d48067831a019e1b28066838f0d640e3c283038305640e0cac3038106f60ac81bd958606f61ac81bd837a070606681c187b607060c581c18ffa2b320dec2df159904de1d5875681cb0ac4072c4c901cb0a64072cd9501cb1514072c2bf01cb05c4072cd9101cb1504136402595ba009655d802581ca009656f8025804a04de09b81bd958e06f60548acc804b0564012cac9004b05f4012c359004b0704012c025037b1c8c0dec4930611039656480e585da039656a80e5956a03960ac80e5958603960de80e582fa03961ac80e58382039607281c7804a071e56581c7958e071e55a81c782b2071e1ed81c7819a071e3bb81c793aa071e07781c789ea071e39181c786ba071e1a781c789f6289a0e0c2ed03832b540e0c3fd0a1506f656381bd8eee06f60cf8acc80cb2b74032c42b00cb0d5c032c49b00cb2b7c032cacb00cb201c032c34b00cb0894032c74d00cb0624032c44d00cb0d0c032ca2900cb28ac032ca3f00cb19e4032c4dd00cb0c54032c23300c90656114872c81b3039c06c4193807a3dba0bac37715bd054e7798153877e3bc20a6c377029b161c56f4145987a05160748c3e828300f456e4137959610d2095c9f707b9048e39981238e6e0872079c32915a9035e3808aca818f13240e440ad8a6602b601b80ac817b105c22140af9b9602d2056c0b10ccd02660858099815a1c8a033ca2b00cf20ac033c821038d018e0a28140800f39ec003c0bd000f0b14003cf03000f0d1c003c259000f14ec003c557000f0a3c003c377000d01860758061866601862048061875a054a02ac1bd03f900f601e8a7a809b0904026c2a703f900f61a1803d959a00f601e804d82a20136564804d94e6013653e804d94d20136515804d82b20136561804d80c20136565804d80c60136259804d8f0a0136033804d82fa013602a804d886a0136184804d895e013656f804d8466013619a804d809a02662158099818e026656b8099958e026656a8099848202661fe844080cf18b4033c7d50749018e539806382a2018e03180678c6a019e21a8ade80c72b24031c32f00c70334031ca7300c70564031cac300c728ac031ca6900c705f4031c43500c71364031c10f00c72b7c031c23300c71d94031c24100c7031c19a406194d201865398061807a01860a880619592018616f80618ffa018616d84ac807b2b2401ec061007b00f4031c2f500c7018c033ca690959018e031806795be019e565843480c70184031c03d00c70bd4031cac900c71e7424440558ff201563ff80559596015656f8434807b018401ecacd007b29cc01ec055007b054401ec03d00c718b4031c63500c71ff4031c41d00c71d94031cacb00c72b7c031c08b00c70ec4031c45100c7)) (q (ReplayFast.packedGroup 6 0x12626680499a5a01266cc804981ca01260588049806e01260688049824e0042023cacf008f0894023c281008f2b74023c12f159901162348ace80830504567403f869e00fe2298110806311fc06b4027872e009e16c83a0804b3974012cd89004b0ac4012cdc9004b18ec012c549004b2b34012c3ed004b19c4012c231004b13ac012c4cd004b3664012c543004b154c012c39b004b1914012ccf9004b00dc012c09d004b34b4012c2d7004b3654012c53f004b1534012c4b5004b0404012c265004b395c012c0b1004b2b24012c0c7004b3644012c535004b152c012c85f004b394c012c15f004b03fc012c23d004b06dc012c533004b1b94012c293004b072c012cc5906f500360a0800d958e0036013800d85da003656a800d801a0096566800f9592003e0348a70801b009c006cab3001b2b7c006cadd001b2b1c006c041001b2b24006c025001b0bb4006cad5001b003c006c225001b2cdc006c00d00631b8c018c39900630c14018c34300631b64018ca71006310d4018c42d00631374018cacb00630264018c7b100630d3c018c1b9022100360068031804e00c656e8031956600c656f8031959610d2006c027001b2b74006cab3001b2b7c006c00d0063368421a400d85da003672e800d804a0036007800d84460036700800d804e00366c4800d9a0a0036024800d808a0036023800d807e0036008800d853e0036118800d88e6003656a800d95920036563800d844a0036006803195ae00c65148031872a00c601580319a6e00c626680319b3200c6158803181d200c667c80319a1e00c66968031861600c66ca80318a8a00c615f80318a9200c629f8031857a00c61cd80318c8a00c67458031828a00c67b780319ebe00c65598031896200c629d803195be00c61bb8031805e00c602080319dfe00c6016803198b200c607a8acc805b3414016c103005b042c016c285005b1ee4016c6cd0e4100ae56b802b8e5a00ae36e802b873e0782006c00f001b0894006cac1001b0224006c027001b2acc006cadf001b2b74006c025001b0d3c006c041001b1054006cac9001b0bb4006cad5001b28a4006c435001b2b2c006c02b001b0034016c3b1005b06a4016c4c7005b1b6c016c23909350036560800d80960036016800d8062003606c800c80571024015c4b7095d0036006802b805602ce1af8214801f009c007cab3001f2b7c007cadd001f2b1c007c00f016710d4059cacb01671014566409994de026656480998622026607780998dc602662b7809995ae0266098809982f202661c78099908202661a680999052026605985d8801f009c007cadd001f2acc007cadf001f0094007c041001f2b04007c04b001f0264007c453001f0d3c007c17f001f1054007c49d001f0dac007c4c7001f003c05ac031016b102405ac4b7095d026656b80999d1602661848099804e02666c480999a0a02660248099808a02660238099807e02660088099853e0266118809988e60266564809985da026656a809994520266012809995ba026621280998dfa026628d80999b32026669580999566026656f809986ee02667af80999ede026601780998082026677f80998562026672e8099959a02666e4809987da02662aa8099806e026613180999a1e026616b80999b2a02662a280998aa602660058099816a026670080998736026632280998182026607480998162026604c80e79b4210d2060c02701832b74060cab301832b7c060cacb086902d601380b595ba02d655980b595be02d605a80c1959610d205ac027016b20bc05acd89016b012405ac045016b011c05ac03f016b004405ac29f016b08c405ac473016b146c05acd99016b0ac405acdc9016b155405acd2b016b2b3405ac3ed016b00dc05ac263016b343c05ac2d7016b365405ac545016b154c05ac00b016b349c05acac7016b010405acac9016b0bb405ace5d016b2b5405ac0e9016b02c405ac1c9016b364405ac541016b153405ac257016b191405ac0b501830004060c579018328ac060c067079902d601380b5831602d656080b5809602d602480b5808a02d602380b5807e02d600880b59ede02d67af80b5956602d625880b58a7602d656f80b59b1202d61fe80b581ce030204ccd05013311cc04ccd2d0133362404ccac90133069c04cc2e1013334dc04cc2850329019e09a8067841618f2020cabd004f0bb4013cad5004f0124013c041004f00fc013c047004f0564013cac3004f019c013cacb004f07f4013cac9004f06f4013c02701333bfc04cc099016b0d6405ac11d016b062c05ac4131599009e0de8027804e02d635c80b595ba02d61c880b586b202d66c480b5959202d60ac80b5958602d603380b5959602d60c980b59ebe02d602080b5808e02d601f80b5809202d60fe80b5828a02d662c80b5804a02d67a080b585da02d656a80b5808a02d60c680b58aae02d629d80b5861202d621280b5958e02d668280b5945202d637e80b58e7202d612c80b5813202d608e80b5857202d60c580b5802202d670080b5863602d620980b59a6e02d66e580b5881a02d204ccadd0133009404ccac901330c2404cc4af013308cc04cca2901330264092c425024b0634092c469024b06f4092cad7024b0d3c092c49d024b19e4092c3d71599009e1848027831a009e012802782b2009e5618027837a) (ReplayFast.packedGroup 6 0x2acc008c19300233d7c008c02f002312c4008c53b0023087c008c22700232b7c008c37700232b1c008ceff00233624008c2b100230104008c00d00233804008c2250023004c008c2af00232b2c008cda1002311fc008c2ad0023004400bc043002f0f2400bc0dd002f1f6400bcad5002f397400bca29002f026400bc02b002f34dc00bc4cd002f366400bc543002f0afc00bc549002f0d0c00bc4dd002f12dc00bc017003708dc00dca5d0037006c012c41d004b1a1c012c05f004b10cc012c33f004b30f4012c7a3004b3164012c63f0215006e022801b959e006e563801b9566006e55d801b8962006e0c9801b9ebe006e29d801b95be006e009801b855e006e008801b9592006e234801b8792006e3ec801b844e006e006801b843e006e021801b81ba006e112801b85ce006e565801b95aa006e514801b8056006e69b801b8082006e77f801b86ee006e017801b9a0a006e6d0801b8132006e1a1801b89ba006e119801b94ba006e25b801b802e006e11b801b959a006e256801b8eca006e3bd801b84e6006e181801b884605b200bc4d3002f085400bc47f002f380400bc01b004900465678011808a004655d80119566004656f801188d2004659b801180260046008801788c6005e26e834280232b3c008c04500232aec008cd0500232b1c008cab300232b7c008c01300230abc008cacb002311fc008c2ad00233684008cac9002311a4008cb370023005c008c2e70023064c008cf5f002300bc008c4b1002314ec008c21f0023089c008c37700233bfc008cd8900230ac4008c04100233804008c22500232b54008ce5d002300fc008cc5900230174008c231002333e4008cd0f002334b4008c29b00233664008c54300230afc008c5490023011c008c34f00232b5c008ce8b00230264008ca2900230044016c02b005b34dc016c30b005b3654016c53f005b0af4016c39b005b1914016c035005b0bec0164047959e011e02280479576011e559804795be011e009804788d2011e59b804787d6011e2508047814e0d0a01fcacf007f011401fcab3007f2b7c01fc013007f0abc01fcacb007f089401fc33f007f0a8c5664013807e004e567801388d2004e02280139576004e1738013843e004e11380139ebe004e559801395be004e56380138082004e0068013885a004e24880138856004e1f580138792004e1e2801387e6004e0148013886a004e56780139a3a004e5648013844a004e56a8013860a004e10f8013844e004e00880138326004e01780138962004e29d801388d2004e56f80139596004e6d080138026011e56a8047959e011e56b80479d16011e72e80479c02011e6c480479a0a011e14f80478462011e23980478a36011e6cc80478562011e2a18047857e011e2a480479a56011e23f804799f2011e68780479a4e011e14c80479b2a011e29f8047857a011e1cd80478c8a011e0c98047805e011e25880478a76011e56f804786ee011e77f80479592011e07780478056011e69b8047806a011e17d8024806b0a7c01ac231006b33e401acd0f006b380401ac7bd006b1a0c01ac037006b02c438240139592004e112801395aa004e18280139582004e03a80139a0a004e1bb80139dfe004e0da80138f82004e0098035808e00d669b803583d600d636e803587ea00d2023ce01008f3684023cacb008f11fc012403f959e00fe022803f966e00fe559803f95be00fe563803f959200fe234803f844a00fe023803f868600fe21a803f959600fe01f8049885a01262158049860a2b5201fcabb007f0b9c01fcab3007f2b7c01fc4dd007f00fc024c4630093026456a4047808e012626a8342808f2b3c023c045008f2acc023cadf008f2b04023c04700930124025c4b900972b24025c21300971a1c025cc5700972b0c025cac7009703bc025cabb00973414025c19300973d7c025c02f0097087c025c227009711a4025c37700973bfc025cd8900973804025c04f00971244025c425009710ac025c11f009734dc025c06b00971bf4025cad500970f24025c3c500971034025cc3d0097003c025c011015d012656780498426012611280498c56012656580498ff22b32023cacf008f0114023cab3008f2b7c023c469008f0104023c0c5008f033c023c409008f1e2c023c4b7008f1244023c4dd068501161128045808a011e56f804783f62b32022cacf008b0894022c281008b10d4022cacb008b1fe4566404195ba0106020804580fe01160488045808a011e1f88047959e011e0ef80478412011e11280478522011e04980478c56011e2428047959a011e3b2852e80830894020c041008f0ef4023cadf008f07ec5664041808a0106023804194de01065388041809201061f58041864601063ec80418082012e1ae80f280932b3c024cadd00930894024c17d009318ac024c12f1599010656780418082012602380499576012655980499ede01267af8049805e012610f8049844e01261b080498ce2012611880499a0a01262398049958e012656480499b12012602280499dfe01260a980499c020126112804987d60126191804987de01261a8804985ce01263ec8049890a01261a480499d16012603c80498d0e012656a80499cba012622f80499cea012619f80499452012656580499b42012662c804988fe0126015804999f2012669b80499a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x14c026401f812a007e053801f82fa007e270801f82a2007e700801f9592007e6c4801f8166007e3de801f8ce2007e118801f867e007e62c801f8426007e379801f81a2007e131801f811e007e266801f9b32007e158801f815e007e696801f8616007e6ca801f8a8a007e15f801f8a92007e1ac801f9dfe007e008801f88a2007e745801f8d06007e0b3801f82d6007e19d801f82c6007e0a6801f800a007e693801f82e2007e6c8801f8a82007e15e801f8736007e01f801f816a007e159801f896a007e165801f90be007e2a5801f8556007e6e5801f85b2007e563801f9a0a007e125801f8182007e560801f850e007e160801f8042007e00f81fe81830e3c060c311074102d63de80b58ce202d611880b598b202d637980b581a202d204acac9012b029c04ac0c1012b039c04ac09501cb088c072c00101cb2b0c072c79f01cb10a4072c18b071902560608095814e025606c809581ce025656680959a0a025656380958166025674580958d0602560b3809582d6025619d80958f7a0256002809582c602561ff8095804e02560be8095871e02565608095812a039656180e598b2039637980e581a203961a180e59b12039651480e583a2039620480e58212039672e80e58446039656680e5949603966e480e59c0603963de80e58ce2039611880e582d603960b180e5829a03960b380e585a203961c680e58542039621980e595be03966d180e59562039677f80d4812b029c04ac0c1012b036404acacd012b292c04ac167012b058c04ac16b012b0cec04ac3ff012b05f404acadd012b0db404ac045012b2b7c04ac223012b0b6404ac1f5012b368c04acac7012b03bc04acd89012b3bfc04ac027012b0e3c04acd05012b372404ace03012b02cc04ace8b012b1a0c04ac7bd012b19c404ac231012b053404ac2ed012b0c2404ac0e5012b397404ac445012b035404ac0950ca103a600081ac81cf2b74073c34301cf0364073c16701cf05ac073c33b01cf2b34073c2d901cf292c073c17701cf0c94073c22301cf039c074cac301d30004074c1ad01d30e84074c17d01d30264074c08b01d30b44074c02301d30814074c26901d3183c074c15d09a9039e0b380e782d6039e19d80e7959a039e52580e785b2039e0c580e595ba039616780e585a2039601180e584d203961b380e58c1e03963cf80e5861203960ae80e582920e8206cc16701b305ac06cc33b01b3058c06ccac901b32b3406cc2d901b3292c06cc0d701b328a406cc51f01b30d0c06cc58d01b312bc06cc76701b31d6406cc47501b3060406cc36701b32b5406cc4ff01b320ac06cc79d0db1030656480c081af2b7406bcab3019f10d456f40c7957604aa060ce01018302cc060c7bd018319c4060c23101832b3c060c0c1018f012c063cc59018f2b0c063c6f3018f0344063c263018f023c063c4cd018f02bc063cd2d018f0c2c063cd9b018f13b4063cd89018f3654063c545018f0afc063c549018f28a4063ce8b018f1a0c063c16b018f058c063c14d018f2b34063cdc9018f292c063c553018f12b4063c39b018f368c063c03f018f14fc063c54d018f12d4063c0c7019f0b2c067c85f019f152c067c535019f3644067c171019f349c067c3e7019f04f4067cd050205031e56e80c7959e031e77f80c7886a031e1ac80c786022b7a062ca4b0865012e19f804a81830b6456640a7814e030616c8acc816b2b1c05acd0504b902be6828d0e814f02bc5644013873e004e0b3801382d6004e19d801382c6004e0538012815f0e7c057c167015f05ac057c33b015f0a5c057c3a1015f05f4057c0cd015f0004057cac3015f0f6c057c327015f01e4057c0af159901e611480788167059c059c16b01670cec059cd3701670e7c059cac9016702cc05ac229016b0adc05acac3016b024c05ac297016b0e8405ac17d016b033405acac7016b1b7405ac3db016b116c1fa4093837e024e05a80938fc2024e56e80939566024a05ac03d15b902ce69b80b3959202ce56680af959e02be05780b382ce02ce0b580b382c602ce00980b382fa1382057c39f015f059c057c16b015f058c057c28d015f07bc057cacd015f004c057ca01015f009c057c17d015f0a94057c79f015f0e3421440a7867a0e8204cc17d01330cfc167409395be10d2048c43f01231004048c71b15ad01fe565807f959a01fe023837c80f3116c09d40759a1e34b2030c23309b1017e38d824e80b3372402cc54b00b3217c02cc1e700b3395c02cc2cb00b3048402cc2ff036d013e565804f8ef6013e11a8536809700041e64049878e183a023cacd008f1dec023c4290f4d011656780458836011659a871080872b0c021c0610087062c1fe404181da2b1a01fc55d007f191401fc5e31ca900b61fa845a804b0da4012c059004b1f74565401b868a006e2fa83aa80270e7c0d2401195ba00465678011844a0046008801382fa004e31580138026006e3fc8acc80272b3c009c04500272acc009cadf00272b2c009c0130685005e1f68acc802712e426c4011959e004602280119566004656f801180260046565801189720046008801795aa005e215801789ba0d0a008cacf00230114008cac70023004400bc00f1599004e00880139586004e112801381ea2b32008cacf00232b24008c46900230114008cabb00230b9c008cd050023) (ReplayFast.packedGroup 6 0x114029c09500a72b7c029c26900a70c8c029caaf00a70774029c2b500a71e0c029c45300a70d3c029c22300a71274029cadf00a70d0c029c06100a728a426d404d872e0136564804d8026013656b804d800a01360d6804d819a0136000804d81ae0136567804d80420136022804d810e013656f804d873a01365588588804f2b1c013c6dd061d007e187830880270134009cacf0027007c009c39f002701e4009c02700270334009cacd0027055c009c01300a70a34029cacf00a72b0c029c17d00a70014029c34100a72b0c029c053021d009e00f8027873e009e0138acc80f301e4044c2d9159901e600f8079809a01e65678079873e01e60b3807982d601e619d8079852e01e61d0807982fa01e60668079867a01e605c8079868601e60878079847e1362026c167009b05ac026c33b009b007c026c39f009b0224026cac3009b2b24026c093009b0a5c026c3a1009b05f4026c0cd009b094403c402f805e2b2200fc01f1591010e55d809e803f013400fc043003f2b3c00fc01f014f00bc053c0c7014f2904053c2d315b900be7b7802f9e8200be1a1802f945200be56e802f9ebe00be21a802f805e029e26a80a78aae029e212825a813f2acc2e2404d80860136567804d807a2b72021cac90087010c026cacd009b0a34026c151009b059c026c16b009b0cec026c021009b088c167402182c600860b3802182fa00860c580208087088c021c043009b007c026c0d9009b3dbc026cac9009b039c026cacd009b3d7c026c04d013f155c04fc53b013f15a404fcacd013f3dbc04fcf41013f00bc04fc259013f3ce404fcf37013f2a4404fc429013f1e0c04fc3d11451013620d804d854201360be804d81d202e2021c043009b2b3c026c04d013f039404fcacf013f059c04fc16b013f0cec04fc8b5013f036c044c2b715910136021804d816a2b72021c043009b2b04026cacd009b013456440438086022606c80898112027e040809f814e2b32040c2a10103020404fc06f15bd0226021808981b20226044809f869e027e229809f9592027e566809f813e02ce05380b3854202ce13480b3858602ce56f80b3816603061fe80c1847e12ba059cacd0167292c059c167016705ac059c33b01670004059c08f01670db406740a79592029e0b380a782d6029e19d80a78172029e00080a7811e029e0be8094813f088c13340439592010e566804382ce010e0b580438676010e0028043813e010e02180a78002029e1b6808e8087010c56e409f800a027e04f80a78002029e0218adc813f059c04fc16b013f0cec04fc08f013f05f42c5401f814e007e060801f81d6007e150801f95be007e557801f81d6007e566801f9592007e026801f9582007e059801f803e027e227809f869e027e076809f851a027e111809f875e027e044809f8196027e04f883681db03ac076cacd01db007c076c0b301db03b4079c3a301e7004c079c4f9158503b60b380ed82d603b619d80ed814e03b607580ed959a03b616c80ed854203b656f80ed94a203b60b180ed81f203b62ee80ed803e03b645180ed816603b600280ed834a03b61d080ed82fa03b619e80ed819a03b656180ed80a6043a075c0b301d702d456e40c18166030606080eb959e03ae01e8adc8183029c060c2a1018309a4060c01f01832b24060c16b0183059c060c163018304cc060c429018304a4060cacd01832b7c060ca5101830cec060ca2901830604060c1d9018305f4060c96701830ad419140b3959a02ce05980c19592030600f80c1916a03060b380c182d6030600280c182c603060d280c1804e030602680c182fa030600080c195820302059c0a70167007c059c0b301d72b3c075c2a101d709a4075c08101d72b7c075c25f01d72b24067cacd019f0b64067c429019f059c067c16b019f0cec067c163019f0604067c79f019f05f4067c027019f228c067c5dd019f0ad419140b395ba02ce06b80b38782033a053c01f014f029c059c0b301d702e4075cacf01d7036c072c34301cb035c072c05701cb0f0456f40db916a036e0b380db82d6036e0b180db81b603960be80e5834a2b3206dcac901b7001406dc0c101b72b0406dc04d1599030656180c1858203061fe80c195e6030606d80c181d6030619980c18d8a030617480c186ea0d0a05cc0d901732b0c05cc18b012902ce05980b995ba02d601e8ace8167029c059c01f01670014059cadd01672b24059c04301672b04059c04d1599029e0538ac880270b6400940a782ce029e0b580a78676029e00080a7959a029e16c80a7811e029e02580a782fa025656780958776041200fc01f012b2b7c04acadd012b0254053c0a701670a84059c03d159d02be08c80af82e62b82053c0a7015f088c00840a7812a029e56e80a78172029e01e8ace811f058c047c16707fd014e11f840a809b059c026c16b009b0cec026c2d901810086561802180020ffa00fcadd003f025400fc01f00430a34010c03d159d007e04a801f9592007e00f8021959a00860b3802182d6008619d802182c600861ff80218002008656180218cae00860a88808803f025400fcac9003f059c00fc16b003f0cec00fc005003f05f400fc4e1003f0d6400fc213003f0cfc00fc01f0043347c010cd1d0043074c010c1c300432b34010c2d900430304010cac100430b04010c3fd0043)) (q (ReplayFast.packedGroup 6 0x18b4003c159000f2b0c003c187000f0194003c29d000f34dc003c281000f1dac003c355000f0d34003ce01000f3bfc003c395000f2b24003ca2b000f28a4003c193000f3414003ce8b000f3d04003cd89000f0ac4003c343000f3164003c63b000f1524003c029000f008c003c00700b72b2c02dc05500b7017402dc47f00b708c402dc2ad00b733e402dc07500b7343c02dc55300b734b402dc39b00b70c2c02dc03f00b7365402dc53f00b7153402dc4b500b7016c043c3f9010f217c043c54b010f14d4043cd91010f05c4043cd27010f050c043cd1f010f3474043c6fd010f026c043c1e5010f0574177405b9596016e564805b9de2016e779805b829a016e4bf805b865a016e3bf805b8112016e386805b89c6016e308842e800f3624003c2b1000f18ec003c549000f28ac003cf5f000f0d0c003c6f3000f1354003c387000f0bb4003c425000f08c4003cad5000f3974003c6fd000f00c4003c739000f13ac003c075000f02fc003c143000f154c003c257000f12d4003c171000f00fc003c101000f3644003c265000f14d4003c54b000f217c003ce53000f079c003c3f9000f3a14003cef1000f3bcc003c3a7000f25f4003c201000f0344003c0b1000f13bc003c293000f14cc003c23d000f016c003ce81000f05ec003c0fd000f1934003c007010f154419c402995ae00a6035802980c200a670080299b1200a615880298c7600a62a48029958e00a604280298c5a00a60ac8029958600a614e80299a6e00a614080298ed600a61aa8029869a00a677f8029959200a65158029945200a668280299d1600a61a1802998b200a601480878de6021e26a8087870e021e1768087884a021e11880878062021e275808780ea021e05f80878286021e2a9808784ae021e25a808782e2021e01f80879b22021e29a80878a96021e42f808787f2021e0a68087865e07da014c15900530d0c014c04100532b1c014cad7005300f4014cac9005328a4014c06b00530044014c08500532b0c014c18700530184014c29d005318b4014c065005300a4043ce01010f3624043c2b1010f18ec043c549010f34dc043c281010f1dac043c355010f0d34043ceff010f0e54043ca2b010f3414043ce8b010f3164043cacb010f0174043c47f010f08c4043c2ad010f33e4043c075010f343c043c553010f34b4043c39b010f0c2c043c03f010f3654043c53f010f1534043c4b5010f0154043c087012f022c04bc089012f053404bc3f9012f217c04bc54b012f14d404bcd91012f05c404bc143012f0d8c04bc025012f031456640899596022619680898e1a03da043c1ff010f0c940434055802201565648055958e01561a1805480cb2b1c032c3430575015624a806480530e54014cac300530144014c1ab00532bec014c08700530c94014c207005320dc014c349005300a402acacb063d00a6561802989aa00a6051802987fa00a60148054810f09d456640858ffe2b32030c061010b1ffc5664061812e01860ac80619586018601e8061959201865638061868601863ac806195aa0186220806187fa0186008806180a2018626c8061846601863058061884a01860518061872a01865158061945201860068061959a018628f80619486018613a80618a6e01860c4806180f601865008061802601862c6806181be01861228061847e018610b806188ea01862ac80618cf201864be806183760182035cad700d700f4035cac900d728ac035ca2900d72b1c035c34300d70214035c4d900d708cc035c06b010f2b34043c03b010f10d429b406b8ffe2b32020c0a700832b74020cac900830224020c15900832b0c020c09f008305f4020c34300832b1c020c777008315b4020cac100830104035cadf00d7182c035c4d900d70ff4035c49300d708cc035c06b010f0c5c043c271010f0f5c566404195ba01060ac80419586010604f804182fa010601e804182aa010621a8041959601060548041892601060438041808202ae4f5852a81530d0c30540a795ba029e1a180a795aa029e215860a813f027c053cacb014f2b1c053c0a91599027e56e809f886a027e56f809f958e027e3bb809f833e2b32049cadd01271d9426c4089958e02263bb8089886e02261a180898ece2b32043c343010f2b34043cadd010f1d9426c407d84e60f3201dcacd00772b7c01dc03b00fb290c03dc169018501360268aca80f30af41cd407588e601d626680759b3201d62a180758a8a01d66d180759b2a01d623f8075861601d667c807480a30d6c028c07d00a10186191806187d601861a4806195c20186014806180f60186011820680af2b7c02bc0570685014e17985be809b004c10b404595860116207804586da0116218804581060aa2008c2230021004e566801395ba004e1cb80139592004e009804595ae01160b1804582d60116026804580a601165678045804201160228061812a018656f806184d20186257806183ba01861198061815601860ce80a480a7292c029c16300a705ac029c43500a72b7c029c7ff00a7014c030c0bb05f9014e026805382d6014e0b180538026014e56b8053886a014e56f80538ffe014e0ac80539586014e25780538466014e0c38053833a1562026c0d7009b0134029c9a100a705f4029ca4b00a72b24029c01300a72b5c029c16b00a7058c029cacf00a7) (ReplayFast.packedGroup 6 0x10656480418022010600e804186f201061b58041820e010618c804195aa010651580418af202f201ec007007b2acc02b4015800e005655980159596015a006cacd001b3724006c007001b0044006cadd001b2af4006cb6f001b1d34006cad5001b0104006cc59001b2acc006cac9001b2b1c006c057001b3684006cd89001b08a4006cd37001b0fb4006c671001b08c4006cacb001b09dc006c4cd001b3664006c543001b11fc006c00f001b2b5c006ca29001b3a2c006c141001b3dbc006c043001b2b7c006c377001b3bfc006c76b001b1dd4006c82d001b3804006c553001b0e6c006c00d002b127c00ac425002b341400ac6fd06190036003800d957a00365b7800d807a00361ad800d905a0036700800d95ba0036559800d95920036563800d80660036008800d8e9a003656a800d80d2003602b800d9b4200366c4800d85620036114800d9a6e00361f6800d8ce20036118800d9596003613b800d899a00366cc800d8a8600362a3800d8a9200362a9800d8736003601f800d8082003662c800d8ef6003623f800d801e003656b800d9452003672e800d95be003608c800d9d1600360a0800d9ede0036021800d9ebe0036258800d8a7600361bb800d9dfe00363b5800d8eea003640f800d801a005623780159a0a005618680159a3e005668e801587ce00560e98015802a012e3dc804b95c2012e071804b987a042a020c00700832acc020cac900832b1c020c05700832b2c020c00f00832b5c020c82900830004020ca2b008315e4020c067009500f6003803d957a00f656e803d96de00f6559803d959200f6008803d80ae00f66d0803d959600f61f6803d8ce200f6118803d801e00f656b803d945200f6745803d828200f67b7803d808600f656f803d86ee00f677f803d805e00f6416803d9c0200f6114803d9a6e00f66c4803d893200f624e803d9a0a00f6212803d86d600f637e803d803a00f601b81a6801f001c007cb6f001f2b1c007cabd001f2acc007cadf001f2b74007c02f001f2b04007c229001f0044007c00d001f114c007c3b3001f14c4007c34f001f0464007cad5001f1274007cacd001f003c01ec46f007b131c01ec173007b053c01ec05101b900ce0038a70805f2b34017c007005f2b1c017c405005f035c56540078082001e003802f88a600be563802f82b200be561802f801a00be564802f945200be515802f95ba00be0178033869e00ce0088033814200ce2258033893200ce24e8033807a00ce0be80338ba600ce1f58033959a00ce02a8033959600ce3fc8033880a00ce560803380a200ce02d803395be00ce22e803388de00ce0da8033879200ce2638033830a00ce01980ae80b714b402dc67900b70f0c3f9405595ba015651580559452015602b8055886a015633c8055878601563ff87f2806708a4019c22f006700b4019403d959200f6514803d808200f6003803d869e00f656e803d802200f6225803d88a600f624e803d807a0156565805580ae015621a8055895e015633c8055846601561eb8acc807b010401ecac9007b2b7401ec02f007b004401ec007007b0d3c01ec453007b127401ec44b007b28ac01eca29007b056401ecac3007b2b3401ec7f9007b1ff401ec03d00ab061c02ac27b00ab004c02ac05700ab0fac02ac3cb00ab19e402aca3300ab290c293403d800e00f6564803d805e00f61a7803d958e00f60ac803d958600f63fc803d8ef600f6202803d8ffa00f60c3803d958200f627c803d87fa00f6257803d872600f6214803d84c21eb2017cac9005f28ac017cac7005f0564017cac3005f0d64017c391005f2b34017c02f007b2b2c01ec7f9007b1dec01ec405007b061c01ec429007b2b0401ec3cb007b0ff401ec1c5095d00be566802f959200be56e802f945600be1a1802f886a00be257802f812600be119803a80530fb4014c0d1005302c4014c4ef00530e1c014c23100530974014c2930053152c014c2550053204c014c24d005314cc014c1390053368c014c4050039001e56e8007800e00a656f8029886a00a65658029805200be3fc8acc8053001c014cadf005300f4014cac900532b5c014c43500532b1c014c34300531364014c23300532b34014c395005328a4014c51f0a6d001e56b80078686001e0ac80079586001e0428007830e001e0328007800e00a66d18029848e3682003cad7000f01ac003c061000f0214003c281000f0104003cac7000f0564003cac3000f061c003c03d000f2b24003ca2b000f28a4003cf5f000f064c003cf41000f001c014c02f00532b2c014c05500532b54014c02900b728fc02dca4100b70c5402dc05b010f0e0c043ca33010f0be4043c5fd010f160c043c58f010f0874043c1a1010f0964043c23b010f14ec043ca990aad00a6003802995ae00a6035802980c200a60428029808200a6563802982b200a601e8029805e00a65618029830e00a602a802995aa00a65648029945600a61ca8029850200a63168029869a00a63b5802986aa00a65148029868600a61ee802993de00a60148acc80b72b2c02dc3070bc900a65658029862a00a656480298a6e00a63bd80298afe00a61198029946200a6139802989ba00a636680298fee00a62168029870600a62de80298246078a003cdc9000f0104003cad7000f01ac003c061000f2b1c003c085000f))) (q (q (ReplayFast.packedGroup 6 0xa60f380299ca600a6090802982be00a63d18029847a00a610080ac802f002c00bcacb002f101400bcac1002f1dec00bc233002f203c00bc4e5002f290c00bc18b002f005400bc3fd002f186400bc01114550056566801595960056407807e80232b34008c80f0865003e56e800f9586003e1b6800f8106182a006c0071c05002e5678007800e002e55e800b800e002e005800d95662b7a005c00b001b0d0c006cadd001b12e426c400b8282002e564800b9452002e566800b800e002e564800b9596002e3bd800b802e002e7af800b9ede002e559800b8962002e29d800b95ba002e00a800b958e002e1f6800b8ce2002e118800b88fe002e67c800b84ee002e3fc800b9b42002e1a1800b9dfe002e007800b801a002e6c4800b8562002e008800b9b92002e214800b8c76002e012800b94ba002e256800b8866002e2bf800b8df6002e18a800b8662002e1f3800b8012002e69b800b8a36002e695800b8616002e6cc800b9b2a002e2a1800b8a7e002e2a9800b8a9a002e005802984ae00a601f8029805e00a61448029834600a63878029837200a66828029892a00a6687802995aa00a672e80299a4e00a63d1802982e200a672a80299b2200a673680298a6a00a613280298a9600a612a8029902600a642f80299c0200a641780298a1a00a603380298ca200a662c8028805f2b24017cadd005f0034017c0cd005f0004017c7a1005f2b0c017c1b908cd005e5648a2a802b2aec003400f800e003e5598174801b001c006c82d001b3804006cd89001b08a4006cd37001b0054006cac9001b005c006c05d001b08c4006c277001b1334006cd99001b0ac4006c03d001b3684006c543001b0afc006c549001b2b1c006c47f001b33e4006c385001b0034007c44d001f1114007c00f005f3a2c017cad7005f0504017cf6f005f010c017cabd005f2acc017cadf005f0ddc017ceff005f00bc019c81f00670d0c019c79f006728a4019c6fd00673414019cd2b0067343c019c30b00673654019c53f00670af4019c39b006700fc019cacd00670fb4019c033006b007401ac037006b00d4020c0b1008303c4020c70500830a1418a403380962b7200bc03d002f368400bc007002f2b1c00bc015002f11fc00bc00d002f113400bc00f002f3a2c00bcad7002f050400bcf6f002f010c00bcabd002f2acc00bcadf002f0ddc00bceff002f00cc00bc76b002f1dd400bc82d002f380400bc229002f34dc00bc829002f362400bc0ef002f1bf400bc039002f366400bc543002f005c020cc5900830174020c231008309dc020cd2b00830c2c020cd95008314fc020c2bd00830e6c020c04100a31ef4028c08f00a3372c028cd05061901060208051800e014641680519c0201466c480518452014669b805196de01460068051889a0146563805181de014637e8051807201466cc80518562014601e80519b4201462a18051857e01462a48051802a014600b805180ba0146118805184ee01466958051861601466ca80518a7e014615e80518736014601f805198b20146279805188fe014600780519d16014656b8051828201467b78051808601467af80519566014625880518a76014655e805195be01461bb80519dfe014656e8051805e01465648051802201465158051804a01466828051827e014606880518206014600e805187da0146142805186d601466e580518632086a020c007008320b4020ce0100833624020c229008334dc020c00d00831134020cac7008303bc020c6fd008300e4020cd9900830ac4020c03d00833684020c54300830afc020c54900830054020c05d008308c4020c277008334ac020c30b00833654020c53f00830af4020c39b008300fc020c47f008333e4020c00f00832b5c020c82900830f34020ce8b00830504020cf6f0083010c020cabd00832acc020cadf00830ddc020ceff00831dd4020cac9008302c4020c09d008328ac020cd050083069c020c7050083372c020ce77008301f4020c2f7008310842bf4017800e005e41680179c02005e6c480178452005e69b8017801a005e2268017958e005e07780178dfa005e01c80179b32005e1588017807a005e6d080178a86005e15f80178a92005e00a801780a2005e0208017853e005e118801784ee005e69580178616005e6ca80178a7e005e15e80178736005e01f8017802e015623f805599f2015604e805581620156007805595ae01564148055879a01567458055828201567b780558086015655e80559566015656f805586ee015677f80558eea015640f805595920156515805588ae01566828055834e015638280559b96015673b805585ee0156210879880a3005c028c00700a30034028c44d00a303bc028c6fd00a3003c028cad700a320a4028c03d00a33684028c01500a33a2c028c14100a33dbc028c04300a32af4028cab300a32b7c028c37700a33bfc028c03300a320b4028ce0100a308a4028cd3700a33624028c7bd00a3023c028c67100a3372c028c23100a334140d34017800e005e0068017889a005e22280179566005e56f801795ba005e0178017802e01463de8051806e014600e80518686012e328806c802f010400bc037002d0106007804195ae01060038041905201061e68041802a01065b78041801a010622680419566010656f804195ba01060178041958e) (ReplayFast.packedGroup 6 0x2b5c015ce8b00570c2c015c44100570204015cd9500570ff4015cf41005714fc015c5790057105c015c259005707b4015c725005712d4015c859005d009e013802b94862b32013ca29004f001c013c00b004f009c015c2690129009e0028027839e009e0e68476803f002c00fc34f003f088c00fc453003f044c00fc07b003f0fac00fc2b5003f180c00fc6ad003f19e424e401b8016006e003801b851a1b7a008c1670023058c008c01300230044565400f806e368a002c01b000b0014007c00f003f0bb456a400f958e003e1a1800f95ba003e305800f88b6003e013800f9586003e007801f887a2b0200dc00b00370d0c00dc0050037006c00fc17d003f007c015cac7005700ac016c2e7005b1da4016c6dd005b0384016ca2b005b00cc016c1b3005b0bb4016c4d9005b116c016cacd005b09a4016c233005b290c016c02d006b00d401ec273007b0b6401ec041007b00f4021c3c700870cd4021c51900870cac021c2b506a500f6005803d951e00f616d803d85ea00f6566803d948600f6563803d868600f626c803d846600f6176803d95aa00f6134803d88b600f60be803d945600f610b803d808200f61e3803d807a010e10580439586010e00b8043847e010e1fe80439582010e2088043816e056a01ac60f006b1cfc01a403d95aa00f61e7803d807a1722020c4fd0083282c10e403d800e00f656a803d879e00f608b803d958e00f61e3803d865600f62b3803d8b6200f61a2803d88d600f61b98460806b05841d0402d959a00b6521802d82fa00b6563802d85ce00b6515802d88e200b6301802d94de00b615a802d823600b6191802d87d600b656b802d887600b61cf802d836200b60a5802d86de00b60c7802d865600b6213804880571d040d9401f8016007e00d801f82fa007e515801f8066007e1a1801f87a6007e557801f8366007e566801f84d2007e521801f8e82007e238801f888e007e01c801f8336013200dca2b003700cc00dcadd00370d0c00dc01b003f2b0c00fc001003f10fc00fcad7003f2b1c00fc6dd003f00d400fc091003f0d3c00fc71b003f16dc00fc197003f085c00fc013003f0e5c00fca41003f2b2c00fc3a5003f07cc00fc7b3003f1edc00fc7bb003f0c7400fc5c1003f16f400fc225003f10b400fc44b003f137400fc321003f19e400fc5230c05006e563801b800a006e005801b8686006e26c801b8466006e22d801b8316006e515801b85ce006e3ac801b841e006e56a801b9582006e007801b8ed2006e3b7801b8366006e566801b84d2006e294801b9486006e00b801b8302006e009801b847e006e16e801b87fa006e13e801b874a006e2bc801b924a006e1e7801b8c7a006e2d8801b80c6006a007c00b001f001c007c343001f1d64007cad5001f062c007c2e7001f2b74007c4d9001f1434007c027001f0ff4007c00f003f2b2c00fc23f0129003e005800f8dba003e0c5800f8056003e01682e2800b002c002ca2b000b00cc002cadd000b0d0c002c391000b2ac4002c0f9000b2b1c002c6dd000b00f4002c043000b083c002c041000b2b04002c00f000b1d64002c4d9000b007c002cad5000b0f94002c18b000b0014022c3fd008b01cc022c02d080d010e0218045806601165158045807a01161a18045958e011636e804586e201163ac804589b2011622d804595aa01161198045808a012e565804b8806012e2df804b941a012e0fc804b841a012e505804b8ace04da022c00b008b001c022c17d008b03e4022cab1008b029404a40438016010e00380438066010e5158043807a010e1a18043958e010e36e804381f2010e5588043808601160be80458eb2011626c804588b6011656a804584660116022804b9596012e0528094808b100c022c053008b28fc022c0c91559010e0058043807a010e1a18043958e010e36e80439456010e07c80439562010e56e80438082010e00780438eb2010e22d80438176010e56a804387ca010e00980439482010e0c580439596010e55680438192014a01ecac7007b28ac01ec0f9007b2ac401ecadd007b0d0c01ec03d00870104021c00f00871d64021c4d900872b54021c3e50087004c021c017159901060058041958e01060b78041958601060008044807b002c01ec225007b28ac01ec343007b136401ec211007b08cc01ec529007b09a401d403994660042019c033007305f401cc0070073002c01ccacd0073290c01cc07b007309a404a403784863682019cac7006700cc01bc00b006f0cbc01bc16b006f059401bcadd006f09ec01bc43f006f116401bcac3006f2b5c01bc05f006b1b742594033865e00ce1d28033821a00ce11784b2805f0034017cda3005f0f9c017c3ed005f19c4017c231005f00c4017ccf9005f343c017cd27005f05c4017cd91005f14d4017cdc9005f152c017c85f005f01d4017c473005f34ac017c30b005f3654017c53f005f0af4017c39b005f395c017c2b1005f151c017c549005f00fc017cacb005f0b2c017c203005f0a14017c0d1005f0874017c24918b100a60068029807200a66cc80298a8600a62a98029873600a615680299a5600a618580299b2a00a629f80298a9a00a625a8029820200a615880298c7600a62a48029807e00a614f8029846200a667c80299a1e00a6693802982e200a66c880298a6a00a62a5802990be)) (q (ReplayFast.packedGroup 6 0x260b88009810200262a08009811a0026015800980e200260168009809a00261ca8009801600262ab80099ede002602a800995be002612480098b060026521800980de00267a0800984b2002602f80099cba00262bc80098046002620c8009882e00260048033803a00ce56f806c802705ac009c01300671a0c019c14d00672b2c019cda10067122c0314023803a008e56380239a0a008e1f68023805e008e038802388e6008e69580238616008e03f80238082008e07780238062008e67c80239a1e008e693802382e2008e04080238a82008e0168023872a008e00580238aae008e7b7802380aa008e56f80238492008e2c180239486008e03780239e82008e12c802380be008e72e802388ae002656580099b46002601d8009802e00263aa80099de60022003cac3000f007c003c389000f0e54003c00b000f2b1c003c579000f017c003cc57000f023c003c037000f1064003c007004709cc011c1a100471c94011c42d0611001e74580079a6e001e00e80078aae001e02080079ede001e02a800795be001e56380078492001e07780078b06001e521800780de001e7a0800784b2001e1ca800780be001e72e80079a0a001e1f68007805e001e1f080078066001e012800788ae001e06880079b46001e0038023802e008e3aa8023804600f6779803d9b9200f6307803d840a00f6035803d8e620e2a01bc01d006f2b7c01bca43006f000401bc621006f082c01bc925006f00cc01bc217006f01e401bc5cb006f1d5408a4033803a00ce56f80339486004200fcac7003f2b0c00fc579003f000400fc3cd003f082c2db400b958e002e0be800b8092002e005801f803e105a014cac700530004014c0270053023c014c02100530e74014c34f00530ba4014c45300530fa4014c057005308b4014c20b0091009e56380278042009e11b802795ae009e1ce8027869e009e029802787d2009e561802782fa009e00080278af2009e0d68027806e009e03380278116009e1cc80279582009e22983f680430074010c391004308dc010c34300431364010c2330043009c010cacb0043004c010c0290043007c010c17d00430084019c05b012500a600e8029958e00a656f8029948600a65588029812200a617e802981f200a61f2802980b600a60348029842200a6025804e804f08cc013c01d004f2b7c013c80f0125007e0b4801f82d6021a00ec051003b007c00ec343003b009c00ec01d0053010c014c047005306b4014cac70053017c014cad5005306bc039401d804e007600f801d8686007602d801d808a0076565801d810a0076563801d803a00a626c8029896600a60238029846600a60eb8029811200a601e80298e1e0a2a013c343004f0004013cac3004f011c013c01d158d007e563801f8686007e0be801d8b1a0076565801d89b20076010801d84660076013801e80133724004c033001300fc004c029001305c4004c37900130074004c08100130864004c53500130024030c54b00c3018403dc1e700f7048403dc7b900f71e8c03dc21d00f704b41f1405980b22b22007c00f1591009e0138ac8803f007c5644005800a2b2203ac07b159100e601c8ac88023004456440719b1201d201ac071006900a66c48028806701c4019400d9b12003201ec03d1591002e0058ac88127044c564406b9b1201aa031cd8900c502366c4808c81231124564408f88822b22044c3df1591021e1e58ac8810b1dec564404980922b22041ca2b159100060008ac8810336246c8407f9b12365203ecd891b3101e63c28ac880e7163456540719b120ac2036cacd00db0b24036c78f01a5017e1a1805f80e21352020c0411599015e0be805786da0fa2020c04100af015c02fc17d00bd015e53e80579592015e020805787aa015e0a38057811e015e176805780ae01b656a8059883e2b1a003c007059d00860038094801b003402c400b8042002a035c00d01a901a60b7800a80cf093c005406584de002a031c00d02050186006885e80bf001c270405d8e4e002a02dc2690015015e003865680ab3d7c29d405389f2002a028c2230015013e1dc800a809b088c005404b966a002a024c1910015011e0c5800a808b0a840054043800e0b42020c28d001500f60278acc802b0054564403b897e2b7201bc0fb0b6d00d60068035857e1522019c00d006718ec2a4402f8ce208c2016c00d00f100ae00682ea804f002c013c269004f011c1bf401f800e007e005801f9596007e561801f8316007e04a801f84d2007e1bf801f8e3e007e566801f8f6e007e202801f84d6007e560801f87fa007e211801f8626007e10b8a2a803708cc00dc34309b1005e5648017800e005e0058017812a005e13480178022005e03d8017842e005e07c8017856a005e0cc8017831e005e1f5801786ba005e1ab801795aa005e00b801b8b62116a00bc579002f2b0c007c007001f3d7c007c00b001f0034007c343001f1364007c233001f2b74007c45b001f182c007cd89001f10ac007c425001f2b54007cd05001f009c007cd37001f006c007c095001f3dbc007c269001f003c00bc529002f2b3400bca29002f28ac00bc03b002f155c00bc017003f290c00fc739003f00c400fc6fd003f3bfc00fc53b003f004c00fc6f3003f08fc00fc243003f01ec00fc01f00570ab4015cd2b00570534015c2170057) (q (ReplayFast.packedGroup 4 0x3e3aa800f9582003e0be800f803e003e1da800f95ae003e1a7800f88a601da006c01d001b001c006cac3001b2b7c006ca43001b2b2c006c015001b020c01c400b803a002e003800b9586002e026800b8012002e56f800b9486002e032800b8132002e03a8058800f011c0034009803a002656f800994a20042003c01d000f2b1c003cadf001d00160028007808e001e00e8007958e001e0078ade800b0074002cac7000b2b7c002cac3000b0924002c0ef000b0014003c01d000f155c003cac3000f0104003cf6f000f0154003cadf000f2b1c003c249000f03bc003c583000f009c003ca43000f01bc003cf41000f0964003c05f000f3974003cc57000f0084003ceff000f08dc003c3ed000f00bc003cd05000f11cc003cd37000f0134003c4cd000f01c4003c07d000f00d4003c029000f3a2c003c00700131134004c03100131bf4004c343001333e4004cd2b0013343c004c30b0013349c004c07f001305c4004c08100131504004c08d001300b4004c02b001300fc004c01300130094004c0d1001302c4004c00900171014005c0190017368c005c16900170534006400987da00260178009803a0026682800988e60026561800980820026563800981de002637e80099a560026185800980fe0026018800999f2002668780099a4e) (ReplayFast.packedGroup 3 0x159a0006000800395aa000e1a1875880030074000cadf0003001c000cac300030034000cac700030924000c00b0003012c000c05f000303bc000ca43000315e4000c0830003006c000c309000310b4000c00100072494001c04900071064001c04300071d54001c01700070174001c1a10007180c001c725000716c4001c3d100072b5c001c35d07f5000600e8001800e00065618001958e0006005800180120006041800195be00065218001812200060068001868600060c18001809600060008003800a000e10b80038006003e03c800f80ea003e10a800f8732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2120000000000000110000000000000100020002010000000510210000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2120000000000000110000000000000100020002010000000510210000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2120000000000000110000000000000100020002010000000510210000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 45, 52, 56, 58, 88, 97, 113, 128, 184, 188, 245, 248, 253] 0x2120000000000000110000000000000100020002010000000510210000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
