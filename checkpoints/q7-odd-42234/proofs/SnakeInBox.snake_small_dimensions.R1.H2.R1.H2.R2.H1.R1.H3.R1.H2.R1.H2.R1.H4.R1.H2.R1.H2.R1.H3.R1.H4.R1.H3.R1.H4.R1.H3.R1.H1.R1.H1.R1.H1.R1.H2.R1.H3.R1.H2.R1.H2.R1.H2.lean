import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2185203 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16711884985) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 3441021) (lf 2751766563) (lf 2751766563)) (lf 106115557187757) (lf 1540282755446358038)) (node (node (lf 1695879) (lf 9482761497348356702400) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 14630838362) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208974138999439392) (lf 69825498701855)) (node (node (lf 7895918115861830975622) (lf 3457321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 196819963920422)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (node (lf 3825655849) (lf 16913465468) (lf 3825655849) (lf 3825655849)) (lf 5436465223) (lf 62129856929839))) (node (node (node (lf 172037) (lf 141304224653533) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 1187973) (lf 3154452519) (lf 3154452519)) (lf 69823350956091) (lf 119311441666201)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 11275477032) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 140202833862863)) (node (node (lf 119309428007063) (lf 3473717) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (lf 128107668971721) (lf 1630363545496281162)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 14966972615) (lf 140203907735759))) (node (node (node (lf 1122313) (lf 141304358887615) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 14630821978) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 1558295504352788506)) (node (node (lf 1946329107) (lf 3391763) (lf 1946329107) (lf 1946329107)) (node (lf 12684992677) (lf 16107044881) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 1585320401457250336)) (node (node (lf 50031738740763) (lf 3162431) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825623077) (lf 119860189937736) (lf 3825623077) (lf 3825623077)) (lf 120410416455883) (lf 68727060930667)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 94902964506261946789871642) (lf 123709085573325) (lf 13577312605488510795824))) (node (node (node (lf 1417361) (lf 141304358904033) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 1187975) (lf 128105521225897) (lf 128105521225897)) (lf 7084410014100092207262) (lf 139103322218701)) (node (node (lf 47830836371475) (lf 3440925) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 128653061865496) (lf 11879702699) (lf 11879702699)) (lf 4899528771) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930775) (lf 131956025983066) (lf 34638441930775) (lf 34638441930775)) (lf 5436448837) (lf 139104396091627)) (node (node (lf 8265006124671624773776) (lf 3457393) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026797) (lf 679955) (lf 141303419117745)))) (node (node (node (node (lf 1204357) (lf 136904835801273) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 3359103) (lf 3020234789) (lf 3020234789)) (lf 139100906021021) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 69825364451407)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1477220814650114056) (lf 136905372803273)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 6375989323) (lf 69826572574799))) (node (node (node (lf 1220741) (lf 16980484285) (lf 1220741) (lf 1220741)) (node (lf 3691307043) (lf 11275378728) (lf 3691307043) (lf 3691307043)) (lf 69823350956079) (lf 136904298930329)) (node (node (lf 3422740499) (lf 3178765) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 12885426193) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 138550948364346) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 1630362445917274154)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (lf 864792845495894168) (lf 1712209) (lf 1144046262788374734))) (node (node (node (lf 79791760605864921497911300) (lf 140754603065534) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 15704563818) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372719) (lf 121510733373595)) (node (node (lf 204821) (lf 3227927) (lf 204821) (lf 204821)) (node (lf 1433647) (lf 16912449553) (lf 1433647) (lf 1433647)) (lf 5167947843) (lf 193520556703776)) (node (node (lf 10404369013426501156891) (lf 3375425) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3422855189) (lf 16644636744) (lf 3422855189) (lf 3422855189)) (lf 129207314784459) (lf 7315742797)) (node (node (lf 87046200935750735069642768) (lf 3359083) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11584825526706189451290) (lf 132506252353743) (lf 132507192107217))) (node (node (node (lf 1679493) (lf 141304224751841) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588483047582) (lf 1135030266232520860)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 139648178307096) (lf 11745452199) (lf 11745452199)) (lf 5302181955) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3490121) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 128657893703776) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13758980293) (lf 139104127639725)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 4094124061) (lf 6107586627) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335431) (lf 208915598770236) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 3473791) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135012671898730668) (lf 122060287959190)) (node (node (lf 401425) (lf 3326211) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 2031751) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 105784551419033653416149022)) (node (node (lf 10330428896601853558792) (lf 3457327) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 136355549880520)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 7449862223) (lf 7449960495))) (node (node (node (lf 73735) (lf 2089087) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 12483338298) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 1117012018962432152)) (node (node (lf 82814444134824463330082835) (lf 3293453) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 14362001425) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483379) (lf 119859653066816) (lf 483379) (lf 483379)) (lf 50032947060803) (lf 131407411765419)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 53331750395977) (lf 1144046262788145326))) (node (node (node (lf 7379454313395251101828) (lf 140203706269886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 2031749) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117023) (lf 122060556427418)) (node (node (lf 85772108734596) (lf 3424537) (lf 85772108734596) (lf 85772108734596)) (node (lf 7449485359) (lf 92369177608216) (lf 7449485359) (lf 7449485359)) (lf 598085) (lf 123710025212065)) (node (node (lf 102814874558611) (lf 3522881) (lf 102814874558611) (lf 102814874558611)) (node (lf 4093943829) (lf 123159664394326) (lf 4093943829) (lf 4093943829)) (lf 129207314768067) (lf 8389533805)) (node (node (lf 123705863954585) (lf 3506539) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 132506252353737) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 141304224555201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 35738356228145) (lf 53332690034775)) (node (node (lf 118207768879251) (lf 3457315) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 109962437656616) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 7315431461)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 14832771277) (lf 1135039063399415980)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 4362575917) (lf 22817685524) (lf 24830951474)))) (node (node (node (node (lf 1597603) (lf 208915598770236) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 123709622509769)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 17046757502) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 123710025195679)) (node (node (lf 101715631349911) (lf 3309873) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 1925227)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 16040730831) (lf 8523735087))) (node (node (node (lf 1122439) (lf 210015244501054) (lf 1122439) (lf 1122439)) (node (lf 819747502366670982) (lf 13422862408) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823216672799) (lf 52232909905947)) (node (node (lf 84672462880915) (lf 3244303) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218155) (lf 15033171985) (lf 15906218155) (lf 15906218155)) (lf 11880072519325024026691) (lf 9371950412022486253726)) (node (node (lf 50029859676187) (lf 3391803) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405347) (lf 16644571200) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 129758144315562)) (node (node (lf 35736342749209) (lf 3506533) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487979) (lf 101553310987325458780586000) (lf 62129856946225))) (node (node (node (lf 630813) (lf 141304359002305) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 17046741118) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 109961363914776) (lf 4228243495) (lf 4228243495)) (lf 109964384813188) (lf 141302345474265)) (node (node (lf 120407194820755) (lf 3490115) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387141673934684180) (lf 138552827412566) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1679437) (lf 68727060930605)) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 8855446076609906933904) (lf 132507057660081))) (node (node (node (lf 1433745) (lf 141303419248833) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 13422878792) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 53332690001999)) (node (node (lf 118208171532435) (lf 3309863) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622125) (lf 128654135607336) (lf 35737416622125) (lf 35737416622125)) (lf 927851487757353094) (lf 195720318058532)) (node (node (lf 12684861595) (lf 3178833) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 139653681234026) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 1957999)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 1761367) (lf 17249018073))))) (node (node (node (node (node (lf 548883) (lf 141303956185305) (lf 548883) (lf 548883)) (node (lf 3020202019) (lf 3473789) (lf 3020202019) (lf 3020202019)) (lf 106115557187741) (lf 1540278906820018198)) (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 15033171975) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421881) (lf 52232909938767)) (node (node (lf 7896026205551422750854) (lf 3506473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 24025546790)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (node (lf 3825655833) (lf 17047683198) (lf 3825655833) (lf 3825655833)) (lf 6376005711) (lf 8523751535))) (node (node (node (lf 303109) (lf 141304224653501) (lf 303109) (lf 303109)) (node (lf 3691323431) (lf 10200743941) (lf 3691323431) (lf 3691323431)) (lf 35738356211759) (lf 136903762043033)) (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 12214255633) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545776) (lf 140202833862815)) (node (node (lf 101715094446217) (lf 3506485) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 128655343566906) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 1630363545496281130)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 16040714439) (lf 140203907735727))) (node (node (node (lf 40134926082057) (lf 141304358756543) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 15033171973) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405487) (lf 12765570287405265141786)) (node (node (lf 172051) (lf 3522835) (lf 172051) (lf 172051)) (node (lf 15906218149) (lf 16107315312) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 193520556818464)) (node (node (lf 50031738707987) (lf 3277119) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825623061) (lf 123158724870216) (lf 3825623061) (lf 3825623061)) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455804051498) (lf 132505178595533) (lf 1657386792661942320))) (node (node (node (lf 1679505) (lf 141304358904001) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 10200743943) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751548590) (lf 139103322218653)) (node (node (lf 47832446984211) (lf 3490077) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 131951596797976) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 141302345375905)) (node (node (lf 981886983818403986) (lf 3408201) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772698647) (lf 16644784218) (lf 31339772698647) (lf 31339772698647)) (lf 7315529805) (lf 132507057873101)) (node (node (lf 8265006124671624741008) (lf 3482023) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026781) (lf 6107619411) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335429) (lf 1153058409375531192) (lf 1335429) (lf 1335429)) (node (lf 335909) (lf 3383707) (lf 335909) (lf 335909)) (lf 139101174472877) (lf 119311441649815)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 69825364451359)) (node (node (lf 31337759301653) (lf 3244331) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494582086001678942224) (lf 119858981978166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1477224663142154248) (lf 136905372803241)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (lf 4362543145) (lf 7449731147) (lf 69826572574767))) (node (node (node (lf 1351813) (lf 16980353213) (lf 1351813) (lf 1351813)) (node (lf 3691372583) (lf 12214255621) (lf 3691372583) (lf 3691372583)) (lf 69823350956063) (lf 136903761928345)) (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 12886089792) (lf 7315267629) (lf 7315267629)) (lf 9445602263833815416992) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3424567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 139650460008506) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 1630363545428901930)) (node (node (lf 12819095707) (lf 3473761) (lf 12819095707) (lf 12819095707)) (lf 1116998273120780456) (lf 53331750412361) (lf 1144046262788374702))) (node (node (node (lf 110512261243017) (lf 140754602934462) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145800) (lf 16107044869) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 237589) (lf 3277079) (lf 237589) (lf 237589)) (node (lf 3288719403) (lf 16912621692) (lf 3288719403) (lf 3288719403)) (lf 565315) (lf 123710025212121)) (node (node (lf 10404369013426501148690) (lf 3408193) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094107685) (lf 138551887888456) (lf 4094107685) (lf 4094107685)) (lf 120410416439491) (lf 7315742765)) (node (node (lf 87046201075363972919820304) (lf 3391851) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11584834533905444192282) (lf 123709085556937) (lf 132507192107185))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 12214255623) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371806279240076607646) (lf 1135028616763637916)) (node (node (lf 84023517546408279781031942) (lf 3359011) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 5839052867) (lf 9445746397716005126304)) (node (node (lf 4093878299) (lf 3539273) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 131956428636256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738507) (lf 139104396091597)) (node (node (lf 3422855203) (lf 3424627) (lf 3422855203) (lf 3422855203)) (lf 8389107771) (lf 6107586579) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597575) (lf 25502392380) (lf 1597575) (lf 1597575)) (node (lf 92370051022980) (lf 3506559) (lf 92370051022980) (lf 92370051022980)) (lf 1135012671898730652) (lf 118761685827734)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 16912449543) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 10330428900450345598984) (lf 3178801) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 16644489270) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 136355549880488)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (lf 11511056563710617518104) (lf 14027448523) (lf 69826438324303))) (node (node (node (lf 188423) (lf 69826438225983) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 12885426181) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 1117015867454455960)) (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 14362484822) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 8265145767599913156766)) (node (node (lf 7969822190145161560200) (lf 3178809) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (lf 58829979623499) (lf 130857723322570)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 62127843418185) (lf 1144045712696787118))) (node (node (node (lf 368657) (lf 141304359002361) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 16912449541) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 1237015) (lf 3473689) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 100065759117336) (lf 3154468903) (lf 3154468903)) (lf 630853) (lf 141302345490641)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387141674337452068) (lf 128657222615126) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 981897982156300482) (lf 7584194637)) (node (node (lf 123708011454623) (lf 3539307) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 8265082710607389065360) (lf 141303419347177))) (node (node (node (lf 385055) (lf 141303956250849) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 12885426183) (lf 32438747504683) (lf 32438747504683)) (lf 35738356228129) (lf 53332690034767)) (node (node (lf 100615985504407) (lf 3522851) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 23891640388)) (node (node (lf 10478020867438799962132) (lf 3260747) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104465954168998) (lf 131957099724906) (lf 104465954168998) (lf 104465954168998)) (lf 15906513101) (lf 1080994218401956012)) (node (node (lf 10699336765825203077155) (lf 3252619) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 4362575901) (lf 186922480205844) (lf 2072825)))) (node (node (node (node (lf 873787397950718084) (lf 17249050861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 1106053) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244535) (lf 136904298930391)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 10200743953) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728433) (lf 123710025162959)) (node (node (lf 119307817394327) (lf 3375413) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 61030211084363)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 13893198023) (lf 140203907735787))) (node (node (node (lf 1237127) (lf 1720444884026638398) (lf 1237127) (lf 1237127)) (node (lf 819750800968704134) (lf 14362001413) (lf 819750800968704134) (lf 819750800968704134)) (lf 96111964126363120197550110) (lf 1558297154224275530)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 15033573472) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 1843297)) (node (node (lf 32437539397651) (lf 3440955) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691405331) (lf 138551351017536) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 130857655943338)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115755) (lf 101553901283135817486237712) (lf 62129856716849))) (node (node (node (lf 630829) (lf 141304358969585) (lf 630829) (lf 630829)) (node (lf 101716168319113) (lf 139271) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 117657945423896) (lf 7449468967) (lf 7449468967)) (lf 112163408068740) (lf 123709890961569)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (node (lf 1387141674337337364) (lf 139652339056726) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5436448843) (lf 8389501005)) (node (node (lf 123708011454617) (lf 3375473) (lf 123708011454617) (lf 123708011454617)) (lf 104466155389082) (lf 712787) (lf 141303419314385))) (node (node (node (lf 1695889) (lf 9482770506747171569856) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 14362001415) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568160) (lf 69825498701911)) (node (node (lf 118209782145171) (lf 3375401) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 131952670539816) (lf 35737416622121) (lf 35737416622121)) (lf 963880284776317062) (lf 195720318058532)) (node (node (lf 14832345243) (lf 3211601) (lf 14832345243) (lf 14832345243)) (node (lf 104465886920854) (lf 16644964464) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 7584211051)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (lf 8389107757) (lf 52232641470535) (lf 17249018041))))) (node (node (node (node (node (lf 548899) (lf 141303956185273) (lf 548899) (lf 548899)) (node (lf 303139) (lf 3506557) (lf 303139) (lf 303139)) (lf 139101174472891) (lf 1540282755446259734)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 15033491552) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 69825364451415)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 105565330604086) (lf 62126769446957) (lf 62126769446957)) (lf 44535120437257) (lf 196819963920422)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558569) (lf 139654889193596) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 7584211023))) (node (node (node (lf 565253) (lf 141304224522429) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 10201636888) (lf 30239724199971) (lf 30239724199971)) (lf 35738356211743) (lf 136904298930377)) (node (node (lf 5570207763) (lf 3227913) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 12215001142) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545760) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3522869) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 131953878499386) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 13355938164705535279146)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 16040845519) (lf 140203773485263))) (node (node (node (lf 79790579942186610048679940) (lf 140203773386943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 15033475168) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 1946361877) (lf 3162391) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 2031633) (lf 15906349229) (lf 15906349229)) (lf 4899512387) (lf 1585320401457250336)) (node (node (lf 10404224882845128286226) (lf 3309887) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094058533) (lf 128656283091016) (lf 4094058533) (lf 4094058533)) (lf 120410282221763) (lf 62129722712109)) (node (node (lf 53330676293657) (lf 3506535) (lf 53330676293657) (lf 53330676293657)) (lf 11584834534455804051482) (lf 123709085573321) (lf 1657386792527724592))) (node (node (node (lf 1286277) (lf 141304358772929) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 10201653272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548574) (lf 1135030266232520908)) (node (node (lf 47832447049751) (lf 3178785) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 16644243480) (lf 12819243183) (lf 12819243183)) (lf 5302198343) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 138553095848026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 132507057873069)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 5839151171) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 1597573) (lf 1597573)) (node (lf 368677) (lf 3408255) (lf 368677) (lf 368677)) (lf 139101174472861) (lf 122609976533143)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 16107233392) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 84626873552489231146975240) (lf 3260715) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494649641645491191824) (lf 123157516910646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1477224663142137864) (lf 132506789159081)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (lf 4362543129) (lf 6375989319) (lf 8523735147))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 12214902838) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 1117015867454570696)) (node (node (lf 3422773267) (lf 3244301) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 13422362641) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3473719) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827363070096) (lf 109964048269376) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443753096) (lf 131407546245323)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (lf 1116998273120780440) (lf 62127843434569) (lf 1080995317913600174))) (node (node (node (lf 6198790635083801870468) (lf 1153061708313116862) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218129416) (lf 16107217008) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200686117047) (lf 122060556427466)) (node (node (lf 86321931657363) (lf 3375385) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 17046683665) (lf 3288719399) (lf 3288719399)) (lf 5167980613) (lf 123710025212113)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094107669) (lf 139651399532616) (lf 4094107669) (lf 4094107669)) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 123705863954589) (lf 3441003) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 132505178579145) (lf 141303419363561))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 12214919222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 1135030266232406172)) (node (node (lf 87421443301523) (lf 3391779) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 102265856147496) (lf 16040452267) (lf 16040452267)) (lf 5839118407) (lf 9445746397715736690848)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 16644833376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480331) (lf 139104396091565)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 5570600981) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335443) (lf 208915598770236) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 3539327) (lf 94569074278532) (lf 94569074278532)) (lf 1135011022429847708) (lf 999917878962077846)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 16912539772) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171361) (lf 123710025195727)) (node (node (lf 10330428900450345582600) (lf 3211569) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 138550679928886) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035271) (lf 131957033337000)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 14027448519) (lf 69826438324271))) (node (node (node (lf 319495) (lf 210015244632158) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 12885991488) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 1794139)) (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 14630469649) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3309881) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 128655746220096) (lf 417811) (lf 417811)) (lf 58829174300739) (lf 130857723322538)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 62128917192781) (lf 1974385))) (node (node (node (lf 630801) (lf 141304359002353) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 16912523388) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 30238247673875) (lf 3490073) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 102264782405656) (lf 4228243499) (lf 4228243499)) (lf 112713432342723) (lf 123710025113761)) (node (node (lf 120409073885339) (lf 3391811) (lf 120409073885339) (lf 120409073885339)) (node (lf 1387141674337452052) (lf 131955757547606) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1053955576194228418) (lf 7584194605)) (node (node (lf 106113677893785) (lf 3178861) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 8855378520966094717072) (lf 132507057856721))) (node (node (node (lf 9961593105864873607174) (lf 141303956250817) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026571307) (lf 12886007872) (lf 58827026571307) (lf 58827026571307)) (lf 35738356162593) (lf 69825498701915)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 119858042454056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 23891640356)) (node (node (lf 10805813403) (lf 3293515) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168982) (lf 16644915306) (lf 104465954168982) (lf 104465954168982)) (lf 14832738501) (lf 1135037413930401964)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 8389140541) (lf 186922480205844) (lf 2064632)))) (node (node (node (node (lf 1089541) (lf 17249050845) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 1187845) (lf 2751782947) (lf 2751782947)) (lf 35738356244527) (lf 123709622509721)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 140202833862871)) (node (node (lf 101715094462601) (lf 3391797) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 117660227125306) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 61030211084331)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 14966972619) (lf 132507192090831))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 14362386518) (lf 819750800901554310) (lf 819750800901554310)) (lf 96114251527134608856825886) (lf 1558297154224275482)) (node (node (lf 1677893651) (lf 3293455) (lf 1677893651) (lf 1677893651)) (node (lf 12685025453) (lf 15704342545) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 50029725442067) (lf 3522875) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959840803) (lf 139650862661696) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 1941613)) (node (node (lf 53330676293663) (lf 3359079) (lf 53330676293663) (lf 53330676293663)) (lf 34638576050203) (lf 101553901350691461298487312) (lf 1657386792662171728))) (node (node (node (lf 9887797121271134814212) (lf 141304358969569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 1187847) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 119856968712216) (lf 7449600047) (lf 7449600047)) (lf 112163609419908) (lf 123709890896033)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 8389500973)) (node (node (lf 7084274890716363292816) (lf 3408241) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 745555) (lf 141303419314353))) (node (node (node (lf 1302663) (lf 9482770506746634698944) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 14362402902) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779502624) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 3408169) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 16644374568) (lf 62125695688745) (lf 62125695688745)) (lf 963883583378350214) (lf 24025874502)) (node (node (lf 10805813397) (lf 3244369) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 69826572574827)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 52232641372183) (lf 16712016089))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956054201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020234789) (lf 3539325) (lf 3020234789) (lf 3020234789)) (lf 139100906021037) (lf 12617996332616565440534)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 109963377180726) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154308) (lf 196819963920422)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (lf 35737953558553) (lf 5302214727) (lf 7584210991))) (node (node (node (lf 1122437) (lf 16980484317) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 11274616837) (lf 3154436131) (lf 3154436131)) (lf 69823350956087) (lf 123709622395033)) (node (node (lf 1812127763) (lf 3293449) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 12482723857) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 140202699612375)) (node (node (lf 119309428072601) (lf 3359031) (lf 119309428072601) (lf 119309428072601)) (node (lf 8855234388183685070992) (lf 16644522042) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 8781650092566125297862) (lf 140203773485231))) (node (node (node (lf 79791760533807327459983364) (lf 140754603065566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145828) (lf 15704342533) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117051) (lf 122610379350171)) (node (node (lf 1946361877) (lf 3211543) (lf 1946361877) (lf 1946361877)) (node (lf 8707709976289488486564) (lf 2031761) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4899512387) (lf 1585320401457250336)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094058517) (lf 131954818023496) (lf 4094058517) (lf 4094058517)) (lf 129206375243971) (lf 8389501035)) (node (node (lf 87045020344130017658339344) (lf 3539303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455803985946) (lf 132505178595529) (lf 132507192107241))) (node (node (node (lf 1417349) (lf 141304224751857) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 11274616839) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751483038) (lf 1008927827197264028)) (node (node (lf 84022336846697872777953286) (lf 3211553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 138548666662936) (lf 16040468655) (lf 16040468655)) (lf 5839069255) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 3457353) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 139652607492186) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432139) (lf 139104127639757)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 4094124077) (lf 5839151123) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204359) (lf 25502392428) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3441023) (lf 95119098552483) (lf 95119098552483)) (lf 864795044787617948) (lf 122060287959238)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 2031623) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 10330428900450345598996) (lf 3309867) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91882494649641645356941328) (lf 128655075131446) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (lf 3825541145) (lf 7449731143) (lf 7449960527))) (node (node (node (lf 1105927) (lf 1153060608667254972) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 12482723845) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 1008925627905540248)) (node (node (lf 5570256915) (lf 3260685) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 13422960712) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3506487) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 450611) (lf 117660629778496) (lf 450611) (lf 450611)) (lf 1663051) (lf 130307900137643)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (lf 1116994424628641944) (lf 62128917192783) (lf 9372026984762365821102))) (node (node (node (lf 7379382255801213173892) (lf 1153061708313116862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 2031621) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117039) (lf 999920078253801626)) (node (node (lf 85771907383428) (lf 3408153) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228259887) (lf 17046839422) (lf 4228259887) (lf 4228259887)) (lf 5167980613) (lf 141302345490653)) (node (node (lf 120407194837147) (lf 3473729) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825508373) (lf 119861129461846) (lf 3825508373) (lf 3825508373)) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 106113677910169) (lf 3457387) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 132506252353741) (lf 132507192074449))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 12482723847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260913) (lf 1826911)) (node (node (lf 100615582834835) (lf 3424547) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 105564391079976) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 9445746396616225063072)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 1135039063399416012)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 22817685572) (lf 679987)))) (node (node (node (node (lf 1597587) (lf 208915598770236) (lf 1597587) (lf 1597587)) (node (lf 94569275629700) (lf 1105925) (lf 94569275629700) (lf 94569275629700)) (lf 1135012671898615964) (lf 122060220711062)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 17046683655) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728441) (lf 140202833862875)) (node (node (lf 88520954929301) (lf 3244337) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614601) (lf 136355079848104)) (node (node (lf 4228112411) (lf 3539287) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 14966989007) (lf 8523735119))) (node (node (node (lf 581639) (lf 210015244632126) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 13422362629) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216672815) (lf 52232909905995)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 14630920282) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 9371954918370892693662)) (node (node (lf 32437673631771) (lf 3359035) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959873587) (lf 131954281152576) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 62128917192777) (lf 62129856946257))) (node (node (node (lf 368669) (lf 141304359002337) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 17046683653) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 123709890977997)) (node (node (lf 47830433718291) (lf 3522841) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 105563317338136) (lf 7449468971) (lf 7449468971)) (lf 918844288368394372) (lf 123709890961617)) (node (node (lf 102815008776339) (lf 3424579) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387139474911428628) (lf 16644751446) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 1053962173398212802) (lf 68727060930637)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 8855446076609906966672) (lf 141303419347153))) (node (node (node (lf 1302673) (lf 141303956119745) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 13422362631) (lf 32438613270563) (lf 32438613270563)) (lf 96716463925156082222497824) (lf 53332690034719)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 23891312676)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (node (lf 101167352037526) (lf 138554169589866) (lf 101167352037526) (lf 101167352037526)) (lf 15906480325) (lf 1135039063399170220)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 22817570836) (lf 17249018089)))) (node (node (node (node (lf 73733) (lf 17249050813) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 1089553) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 136903762043081)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 11274616849) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 123710025162911)) (node (node (lf 119307280507017) (lf 3424565) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 59930564976683)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 16040714443) (lf 132507192090799))) (node (node (node (lf 1630343) (lf 141304358887647) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 1558297154224209946)) (node (node (lf 1677893651) (lf 3326223) (lf 1677893651) (lf 1677893651)) (node (lf 15906250925) (lf 15704662122) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 193520556818512)) (node (node (lf 50031738724379) (lf 3178813) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 117661166649416) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063703115) (lf 7584194667)) (node (node (lf 35736342732825) (lf 3408231) (lf 35736342732825) (lf 35736342732825)) (lf 32439015923739) (lf 114912858317001) (lf 1657386792662171696))) (node (node (node (lf 1286289) (lf 141304358969537) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 1105937) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833759) (lf 139103053766813)) (node (node (lf 30238650327059) (lf 3277083) (lf 30238650327059) (lf 30238650327059)) (node (lf 91277957943850287122169894) (lf 123155503644696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1630279) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930791) (lf 128657491050586) (lf 34638441930791) (lf 34638441930791)) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 8264866511433774596240) (lf 3441009) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362575931) (lf 680003) (lf 132506789224625))) (node (node (node (lf 1433735) (lf 9482770504547611443392) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 14630469639) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238511067168) (lf 69825498701903)) (node (node (lf 6715326495144419672198) (lf 3424553) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 138549740404776) (lf 62126769446959) (lf 62126769446959)) (lf 963883583311200390) (lf 24025874470)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (node (lf 4362543159) (lf 139654083887216) (lf 4362543159) (lf 4362543159)) (lf 5436465227) (lf 62129856929871)) (node (node (lf 2751766563) (lf 3416479) (lf 2751766563) (lf 2751766563)) (lf 95509714830349899919622172) (lf 1540282755446358086) (lf 16712016057))))))
set_option maxRecDepth 524288 in
private def p2185203 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36663c686fe9b2f1de437f4d95899e1bca6c9c0dd1b23106c1b34d8f84461c0a6c6c5df0bc22eb26c5c7491b13134c379411386ce044c6c3c927141623326c2c7471021360e11183689b030cdc3f84d7f8e7e1bca5e3c00711ea221e4fc8886911322242658bc69afb070c5dccbb900e935ee06e86029af30ab415384809aef339c2834d75865e0d9a6b9c72b0e46157c29d4d71818a0d52639c0c918e535be1ef847a9adb1fcc5634d6b915201726b4cd63155d359e2ed8d65819217c26b1c4d10de5221662386f2910722144414d61913e26346afc4e70bfd35763a3880e971b2e344c24d5b87ea204a6acc0c906a9355e2688d558de6354e5c689b49aa313443798d4f988a17ba6a6c27904fa18f431d813f028614e42998bac92db27dc4b64413897a15a426d4411882601ac2084c4f881a313a6a5c39506e535260ec86630dd1351e423884b08a22fe26a2c57900e2198c3ba4d439a862d0c30d8b3e9a87187c3128b509a8315d426d4d3f812e026c5598abb0c361bb269ec06100c6026c3ba87ec9a770e3c02181149a7319d45b145138c22144c30b4d37834606bc2534bc18cbe2f0269ac59f0b261faa4e4c81713f6227c4e489e70e4218dc3f8484f889e1e8c4274d338f42171c3f54d31889a212a697c3a11a5b076c0984d2b8c4e1bb2694c3230945349e3f682e70fc5349644a8d23934e1b0a690c23106ed259e4f189669a3f1a6c27a86149a3b10c465b4d1b8e8e291a68cc2d108fd345e21388369a2b08641bb4d13901e344661889fa9a1f1e6c5fb4d0d8cf63422685ca0b1361342621388389a0f19ec65b8d05984217fa681c9f5132134065e685fe99ff282c4c64cfd860e093267dcc0d136133e64db8cf7906e22645084cf580ea10ec679c8bb13b2250a678c4e70df9231646289f711c924fe2c1893e99df0c5c25048bf9346224e03a8893117d33b620c8cb699d70fac1e24ce999a220d2673c9bd14162582621c5db188533962f186710c79338e20c837499c331a44c38899136e331a655ccab0bed337e4c189ff134d30de012801f186d337644d89890bed336e5008cd98ea2203a66bc4bb09f133560ae83da99a70bb41e94905913a241247fc9f511fd334661889b0999f1e5c41a4ccd9986204a665ca09113e33264d886f6998f009401186f6998b1dac3f64c9d8ed63272661cb8b123d33065c58984997f1e0c37e4cbd8f061bfa65dc44106e932e622b83d4996f19ec41c4cb5906a32ce61889a4996324744674caf84320dea656c2ef011132ae4c286c9112e26a2654c9891026226c5024ca7978a2822652c91d129524fe2c2883487ff24fc1ff491d93fe2472651c6190c2132863498610993f258c4d9c9ff136532763b6807091ab26bc46a4c9b983e20da64cc783106d325e34e884a992b0f741ea4c938f1a1c1a648c9271416252246cc9f711b1323e0d98468991b20e42c88836991701d40a388b711b727e446d4c898ea21bd2643cc7f1235321620283d4990717fc2c7883499031e2441a4c7f913e282441c4c7d864612a263dc39d06e931e6504889f13b61efa63bc025004231ca63ac5c90fd131ce2ed85f298e30f94409490191322402637c7f118db246c50589e698d71a942a7865498d3009401085f698cf246c44f8a09106931964ff89fc98c722544fe881298c3247444a88fd0491315e1cc8c56982f00940108c1698bf2ea448d4c5d912a26fa62dc67510713166337861098af11341ba4c55913e282441b4c53873a0dda492c89d124931461d1832304d9313e2058070989b17cc625c89b1311312644a89b30ded311e2f98c45936e278c4c34c438be631061ab8c3f931230f64d789229877258c61cc9ff130530de2db87830a1a20dc6188960986b1bdc619cbd7124130c65058a08985f1a9c30b4c2d89ca1bf247bc9f311ed30ae1e18937913e24da614c895130617ca613c02300420d5a4b4c89b12d1309627685ff0b221bf2611c83d1843264460fc9f5141d25764f9895c983b227c4f387f08d07178c34184ed0bfd306e3098c1989be1bf260bc5dd0be5305646f890d93b22432609c33107d60d4a608c32f0702088c1ab8703181f246c606ca0b1379302e26886f6981317743f84c07859609fa5fcc5a317f1301614a873a98071cfc3914c018e8e1c825ffc747172e1c845fec9fb17f7282c4e44bf985e602225fbc85b108d2fd62b6865297e7091c4de8a0b11f52fc614283d697df1e845f6c855108d2fae07280e317252fa60648ade97cf0d9437f8be5925a2f8e4f189c297c305341ea4bdf88b61ac44284bdd82ba19425edc44507a92f663798bd7913226da5eac20b15ed2f4e06e836697a3088c1b24bcf819218042f88bcd978a26325e5c84507a92f2644a891d06a92f1e4438006978b227c4c04bc392362e8e44f8ba29757001c1068baa978319740384bbf88122e825dec7350e760b142b6807097770bbc0fd4bb9916e2ede02e8bb5911222aa5d9c77b0dfd220e44180069763154439c4baf81962eb60038bab80ba220c4fb88a89753282c4934ba7916a27dc4bc4ba5913e139c5d1c9bd0df92e863b4876700e12e7e2a78b9d8d5619325cdc431106d2e663a88b9787ea20425cac4f10a9613025c9c22904562e460038075110e27e445b4b8f916e01d25c6c80f1717225c5004b89897a1cca5c3c0f70c25) (ReplayFast.packedGroup 6 0x1196036806b0ee5118e232808308c53b5e50089a9102605bc3614ed588723b4e34788389da338bc5cd4ecf938620da766c7051937326c4e04ecb95ee2dac5b88b21060e108423c44978cc2198c038425b84ba096c2964489892e12241b9440f80da01bc2074ec98b6e1dec3a087bc9d8f112c07983749d8b2c8c1f28b349d8715cc2e94ec1870a0cdc748c41b06c927a64f487f09b03140c35f49e79416279c6c04c9f993e1422656c2231d221bf2604c03d195926264c48c09135e27ba75fc7a308b2212275ec3190f461faa6e4c5dd1b913aee1058eb989a23a62636cc0918da0d5275bc331065e2c0a5ecc4d117b2302275ac45f0d62212a759c20b1d5a342a758ca9101113abe0d7861694c336045308dd298bb139c3f88c5d0df922d64fb88b497b32f644f64ead98660d4a755c4bd0aa93aa637e8ea799f61bca752c7f114c217fa751c6711c993a864288847088e220274fc07501ce22ec4ec88ca9d3b10644284e9b86620d4a74cc5ef188a1bda74bc0d30c053a5622b837a9d2739b42ff4e9197ca0d92747c4d10a0e3a3661d85ee9d1707f437a4e89820e36fa6eac853108d37461f58dcb9402205a69fc3070f89227e44f86fc974b34fc365809b012a017c03187f3159619b45d28acf1b961b643fb887315863a1426f84e71ba1372e5d28acf0136026404b86ed0ffa18a43128a9d155e03242738dbf1302282c4de86fd197e1de46ea4ba58bb6026c04b885d0dda211c3128dcb0ef22abc5d289809d0f1d442688e81901e33042f7498593ea261273ecc450de5378e6d8880e936b27d44da4cf7939e108467b4d3f958e1fcc69f48d193ea23424e1c9c3142134fe69f8ac71566017c031861b0cd934fe3658ab3158e18440698d3f154a2b2c04d809700be018c33686ed10ba21dc5678aab084e36761978d5b06fe3a0269fcacb15662b1c3658e7d0d76186c69f8e2110ee2a7455587f707ea03241c68d5b140227d448f835b1bc607f46ce8aa09d0b1d4444f8cbe92cb27d44b24e838f1a381a740ca0112560d9a498c953126139fe50788369cfb017c031866c9cf7005c05b8db89ac71d446b14e798ef21cd273bc419106d39d605b83d49ce720744254e71838a1b22737c4df0c1d39b65f18992957f026c04c87790f1a1fa43b08abe931b1c2c4c64e6b8f0639a63f88835183f307c4f54e67997e37e441c4e658ef21cca731c41906e5398650887c31cbf278c4f0498d931a1bfa72ec4e71cb716dc2834c3d931230f41aa4e59884220da72bc73f0de939563c184e71a0a20d2729c0dd070e374c2138de906cd39461b38beb06c922e645c80749c9f139c726c5ff1326270e4f189c30df9392e3bc87e89c93216469849ad935e26b2723c741101d391600b815d1b71390e5fe87229c831d443794e3f873212a24fec3eb1025225644a89fd1ab538f667f89a4913f26f444f89fb101d38ee55f879b0fd138e60fc82989c6f22544fe880e9c6b30344fd4e339026082c718ca07124a0d4a717c7bd14132824716ca0b13b538ae68888129c53203c713cd111069389636188131c4731944d34e21812e025407b8e1f873e04c270ec77b0df9386e19783529c331efc3bc88489a17082c37a49279a16249a70bc867158d38563bc8834912f270444b8e13941e20d2708c7b10e65383e39e86f29c1b17bc705cc0d1301382606483569c0f088c37f4e058b6e1afa365cd6d0d95380e1978e0184461fc437f8c5d98ba27a26ffc4271a1237f61b28dfb941e24ae4fa892a9bf3283c6fbc9f5138137d610583531be730cc6054df19426312c2f74def81ee0e5c0984ded81ee04c2365c6cb00c6017c33686930cd51b2e03d80771bda1b2c35b4ded80c6017c6b6866d0d2e19aa6f5c3df078937a64ca89af125d379e6c0836513d227fc4944d25865e3072530c98f13fe27a24c6c2231541260e69289829137176c27384d10bfe2f342f746cb8d962b1c559809514c2025c44d8131153a176c337806300be1fcc336866b01921a5c6df8acf1302227c4c68a091ba62a941ba8419107137961ee881291372984559866f012e02541be8de5153a04ac1d383a501762a845558de31246226c4c48dbe9a0334046df4de586fa176c0648dbf1302262444f889b131a248c6e98aa507320e745558aa11bc71fcc56583f504160d6a67ec20b19f937862618ddf84161bda6eec4df0a49376e06e81c50c02360e4c6889f134a1b0a5e7c1c50d852986563866f01a62acc2ed8a61179e2a72530c097012a017c5108a6101de0e7c067813294c3034c55985db012e025403b8a61154a040c19780b302660df41d38aa11b0624bc6ecc89b132a18026ebcbcd0c0137563f58ac29ba703743004dd18a562aba6e7c98101ba227c4c686009b87370c1aa4dcd860e1efa6e5c625155e372626885ee9b8f176c2f74dc58ce21afa6e1ccff123537063be8834936f1de44234899913226dc6054dbf8bb617c26dec1bb0d8d22a602e853b12da22a26ddcd4d180536e62aa865498b7108462d4db79ac613446234951942a11ec44ec89d12a136d63c686fc9b671df46d64db1940236be44b89b50de936b633d88349b57176c2f88da99982205a6d3cb8b1b092f162ee8c090be62f144f34da5866e0d9a6d1c81717172e2c4da4da18b6e1ef26cfc5b70f89367604c8095073a09ba6cdc4e70e05)) (q (ReplayFast.packedGroup 6 0x20403e86b695331f343e98732952b06c40804a918362040a546c77b16d12a2604a8050950b2a14575838715a12a161c8838515a5018600a82e9052e01840074a8181f60dd253ec327057e0acc39a4a7987d61d445348a7599862042538c06d02bd29b63998a1b0eed08460fb821094d3082c6094a6586620e2c52fc20b06a5290620d838508f128862a884c094371ccc15c873a942f07141c8848084230ad41084a0b866e106c1c2822306ca27fe648847893f3082437a401b949a006a4f8ca3d13e127be51a89ee93db28b44f649eb94aa27aa4f1ca4513c5276652889d8935f29644d749a1949226824cfca39133d266e512899a933328a44cc4995946226524baca4112e927de2208c84811328840444973943e25ca01cc027007100be50c802e928f00744a349f580563c4a4f9c2e11ebd01460138050809b009c026404f804e013a023c08d008d011604680448093023402440478062011a022c0310089012601880488113286c044401380260222008c0110111003e007808880372a3400d49f194fa006a4f7ca75003527b6536801a93d72a5400d49e3950a006a4ecca91003526be54c801a93432a2400d499f94f2006a4cdca6500352666534801a932b29c400d49759502006a4b9ca5f003501fe03f801a80fb01f400d403f807e006a01ec03d003500e601c801a805f00bc00d4947942e006a040c081003500ee01d801a80bb251c02e4007928e001a03ac9a100e9223e4d0888e92df26844ba48a79342229a457c9d9115d22464ec8890911b2764446495993b225ca445c9f3111523264f988c8914b27cc452495793f225ba484c9f9121125064fb8940920f27dc48348ef93ea23ba475c9f511d5230e4fa88c2897327fc25c48e193fe2382058c9ff016125564ff899a927327fc49c48bd941622f24a9ca0b133123064a988c09167254c459493d92a624f246bc95311ad238e4d788e282e726bc0b94911935e267a479c9af13290b7e4f182de83e7278c0f947f193e21fc2478c9ef0fe123be4f587f091db27b43f844b992aa12e2475c9570971238e4ac84b885bf244416f41f391e207ca470c8ed03e5230e47781f2918323cc0f948bd91d607ca0b9c8e302e522ee47081728163230405848b3918602c203ac8bd00e922be45d807480bb22cc02e48ad915a0172448c8af00b9001e4488006911f223c003488d911a001a445c88b000d10f63c1843c9ecf1d446f14beb80662faa5c9c0351725351e01f8d469a7b026469e4f658ef633c278bc3a71e2d3c361d38f0c9ec70e5c763484f90c6213a6a4c8711a9103a601980e8861b0244186430b81220c2a187c091061d071e04781c68397023c0e541c9811e0722184c091061103ae01980ea81cf00cc073422d806a08b2277c03709dd16e604985b8808f007c0234045803e01122dec0930b7916ee04985ba8093007c0244f13856a3c4a7afc0991ebd3b0e04d8ec29c43188c7104cd7807e335a6a0c02d1a81176604d85d889ff00fc27f44fb807e13ea27ec03f09f913e601f84f889b300b426c4051807201422e9c09b0ba5175e04d85d68bab026c2ea40cf8052033a193c099064d0c9604c832486570264195432d81320cb20eec09703b9078e04b81e2809b00e4026404f8072013a603c29f180d077e04b81de97f300fc5fc40ff807603fa080c03b020108ee01e823a820700ec08140d180520342194c0990651085e015821683c3025c0f04239807a08e211ec03d047908de01e823689b700b426d44d7805a135a26ec02d09b908560158214842700ac109421180560842779c0971de53c560148f149d5715a47554413805a104a7b0c61b0c1d3d7e15983289ebb07141c6847a9eb7061c3368f5980de105a60fc7f1183e20f27abc04b02613d562a7864c9ea71bac37281db0c6127a64ff89e89ea3153c3994f4f83aa12aa7a6c5a50b2e1faa7a5c7e50b321fb27a4c54f0b4d3d1e1c18bd2939f278c4e74f458c32183a7a1c04b0265272e3978652923f0d4c45bc9f5123d22ae4ff89ca8e9f05d4252474d9e6a1e4c03a88b713f222ac407874f0e9a01727a0c1ad07a93cfe2e786ea9e7b1d8c3b280709e770a341e948b5916a01d279cc2b905313cde33785a90d8d3cd61fe88129e670b7416d83649e6310e4797c68110713cb606283fd06a922c602e89a111613cae3428f298bc617fa793c74110211b8637087ec93c31f942b987ea935727844f189aa9e4b069c2544f2398ca263a790c1d9094d221e4438006976b0c2402e8bb512293c7e14983d29e3b0f741e94f1b8f0636b278cc7ef1ba526464fa89910c013c5e387862b10153c5605a8177019d3c4e0fb82149e23012c0944f0f83f20f4a786c04b0c5604c2785c36903fa08641334f09809614b2783cd1110213c163bc88509e070ba41ed4cf384521bfa21ec7850f0e01d4679843c9e031c3c30f880a9dff19d477ec78d10692e9e2dd8ba700e93bee14a83d29df313cc3094ef787ba128a77ac6a710a13bae26f8eea9de706840ba81de9de306dc3634eef82ea0f52776c4c31dd716a42924ee98ea23b8a716c7bd137b38b44de4ee78e1e202a772c8790ba21faa771c7bf102231944ee4ee181a60de276fc3db07a605e45de477180ea22d4450476f8ede01bc3b849c193ea270437f4edd866e10c41e24edb973620dc76cc4211609) (ReplayFast.packedGroup 6 0x2d5c80d907500ae0f9c60e85df0bc2051c445907984ee0f2283ac8b512f22284836907918161afc02c80470b761eec1264dd796262b14527833120823fc41ab90751ad6030c0648b5709a6039c2ed8dd71b8d3fd65898ac5151e2b1c5288a4f066219bc33f867b16ae41d4490891b12462f5c49b8c4b11aa3fd45729079053a0f9c5e08651026a0f241528d0aa0f3032445c88c920da40640e085e101d6043a83ac33106ae406e064901a8b631e0c5bd41f3841641cc41c8837196e19bc33f8681158e294419885b1123624dc0f9829d07ce2f041e281350ca107ce2d8892117ae248c6258c0b1692246c49b8ba903e641a639e8d0a83e71de45628a8f149e0cc431a90690be2177c2f081f307d20f0c13882d70e6a22e45ba827d111507ce83682d705b607cc838506996ae2b1454780c301922b947e1862120d116c65ab8ac5151e293c19890411fe20d5c06180c915ca41d447e892912c63f0c58980f70c22185c31084df1692134428385b1176e2e3c83bc2d105b6091a83ac9b3202e3eba839c331141e28344da88b7201e3eba838c88d1116237c45c814705ae0f2a837c3dd026a0f12836c8b51ad6134c2fb50658fe6419459c44c98bbe13242f750658fe62bf419883df20ca41ae39e8eb2a0cb0cc421083df209618d43f98afd20be20dc3bc90650cf619fc340866f20d63a6c48d891d126e252c1e283c308f611e409a816705ae023c17b830706022dec5278a8f15ca2d5c83387e9116a2c4c6b5865501ee15642c985130ba541ae3f9820b15f9419e1988a8f158a419c48d8ba9126e0d9c7e180a70789419e198904106aa030c5478ac51f86419c4944fc386ce3ccc7e180e8a0d34004589506792720f1464583c2a0cb18d482f883920c7108459c5061927e1afa82fcb3920bb283c45b90410662309c50a889d141a24e421083df208a0f141e18e9b06aa07a40618147151e237482dd04d111538865528a9d1c422aca82cc783166d415e0a38c15050141561d2839915a5414e26885f6a0a308646cc504f8c3e14b2826c5df11dd412e0648f5d194a0d52824c28b0e69411e2ed8600a08b0f7c0de847aa087176c477504186620fa481fc0cb06a93e9650a889d141a24e450788b7066210841ef83c507860d5423c80a1028e0b2c7d2503d834e129a81dc013001e00f281cc8db12120a041e490378142051a81ac0430a1940ce3a985b50f79401e1058d0b0f32401a37dc20b0df5322e16b8c8a9f73167475543b7876e2db41db8fb8a06324f450a502f8f062daa1dbc3b7170a40b63f98b82a0570cc4806cd65118b30744c043b7918a0edc8064ff186623fc280bc5ed0ded0ede80b8b65170219d481588391ed2106421083b7162a2cec57383991fe540ae2ee901d86623ef280bd017203a19d480f50298f062e6a813c8d7138d40960ff82071b19408e4b388d298bf317c532502189be32fa80ed01d203f1fcc5b1501d9072108420c83b30fe63e2c59c83b720373fd457243b78bba0cc41c780c91aca26044c58953124a18f41db8354a0330e3c620c0c91882359280bc331141e1fcc80acb632027177447750118bbe1784441500f8dee17b41ab500d95fe1fcc57e500b81ee04b2804c5eb1115401e37b8b8f0aca2eda802c75f00ba275a801c5a11ec61ad2800c0f70c213ffe0e386c89ffb088410e8b909ff716a435f4ff98b621afa7f2cafd1fca2dea7fbc30708f13fd61cb8ff381ee0dd27f8c3e71fdf081c1a94fed99be17ba7f5c93b133a35341e14fe98f0632d47024fe7913a28526fdcf6908620e041118dfb1f3d3f96183838b08f13f8e21883669cd31e347344fe1941a20d27efc745176d3f7621a843317713f6e7de8cb69fb3222c48582809faf034c1ba4fd582862eb27e9c37d06a93f462db850a9f9b024c04786c6918b23147e68b6316da19c45ab4fcd9f823ee43388fb0956f2adc009800f002225d2462cfcd16ae2db45b188c515f93f3e48d8a6494170c1c5054fcd9f823ec47dc88c51f971fcc57f4fc992a62fec6a687229f8f1d2c4fc4fc588663a7a7e1c8c911713f063f98b589f7f3da47dec9e914193ee63f98b6e918b17741988fb5131e269c30086bf0d8633840c78fb907020e2c1c788c51f7718f4477899c918b063c09f8143038e23140734fb98126082c2ee833111de23c43f8899d1896249431e863b1b7e299474d813f0ab603241f381c71f6f22444744fb58bba3eba7d9c00712bd3ec63f98b649f5f0cc44f44fad89a617ba7d5c88b12e13ea647281c69f4f26144ce4c878842321c5324fa591b62e3a7d1c5dd0c0129961ef8a649f433e847d18b5d0d0a2d427d1c6750cf62d3a7d0cb7116b619c45b34f9f866e0d927cec6af0d62004a7cdc5970b4214aa7ccc2951dbd3e5e5278b6d151e2b145bd8ae50d861afc0e081bb1f2b16d42d78bb89f271d1c5874f91835a05827c7c1a703bd3e3617682f103f53e2e5898b271ed22e0a7c4c2951e7a1cd27c3cf3d0e653e16043859d0e76286c14b4f838b4216742604f81807e00ec3094f7f8b4213fa7bec0ff0c253db676c8f6c9ef710842188b049db320e47b48ed89ef31bcc7bbc74716f13dd67b48b111b822c3a7b9c77b0e413dc60d6815e9edf1d1c3794f6d963234245814f6b8ea21d1c5b94f69886220e27afcb011b1e2c5a789c0830f61324604186b6990b))) (q (q (ReplayFast.packedGroup 6 0x444cc50df8022276286ec62318b1436e50289ad0d8543665db9061171d435e19087eca1ab1e345ba50d38b561b1a868c0f7025d433e1cb9094a197143455650b78bce029c30048dd866207cc46e8acf160227f4500909f07020e2c1c78b1717062cf4574908b213b410c5ad509783221b0a46ec33103e6425c46e8abb15ee2db485b909d07020e2c1c78b0d16662b7c8458b510bb61a3c7de8838a13b432c41c909d141d432e19883eb03320f1484e893aa16f42dc3cc90c9106d42de5b68af715762ae4541863521960e041c5838f161a42dc59950cd866242ba865d0bd191a432650690c798ca27f285ec3eb115e237c85e89fc985730ac48d50bd866228044fd88b7126e40dc1e248dd86620fac4fe89fb126e30c41e283c3106e20e416b88dd2181426684d8b2e91bb27f44fd8c31107219fc340883707d60cc449b83c305ae0f1450289ad140222dc4c28c650c6a31a485088dd153e299c4578b8f11be051c06583590be207a484448dd930a428441c867f0d0219bc41b82d7196e22dc31a833111ba0e041c5838f21322a6c53190bca13338848508635213229ac55188af11be051c862c20b2187032c1ac5099a14218d484c909b156242f64578b8f11be42f284dc62320014266539908b14f523764c290a110721a04337883705ae32dc45b863506623a6c8208ff106aa40dc0ff80c911ba426484d862318b2184482680f714d6222a860c67f0d022bf485fc635217d40de1989041206e0d5285fc9fd140222dc4c2833107d631a45478ac5171e236c85090bd828e032c85dc3590be242a60ff9088a143178406185f0a12f07cc2188421212e428455d8af7161a2ccc854838f216f2b7c84590b6a1732f8c47650b796a242d62ed90b3866242c64fe90af91de2802856c0c9214e0d52855c709101542a684f8af6a14f249450389fc99071a3464150a38b1e17fa682c68d1a0a333a850c421086610c421a83eb13fa28044fd8a05130a22dc61889ad2142428c499ca67144e2a7c1989061116a2e3c4998393019235941ac90a5840a4222851ca67144e2a7c219843506623a6c8208355018630c4102820d212142864fe8a01116e26d419883eb04160d6480b88eea13f27f4500909d916e29a284dca7b1562424284cca9b14c6424284bcafd16da10842198431086a106440683b313fa28044fd8a051bee30c44d6909306fa0e3c5478ac516722c4c57290950b0b1b0c41a86bf036e161425284a9116a0af4472841502ca071a84ac4190cde19ec4198b5701ee0de430b821909be1c12849c9fd140a26b44fd8c31140222dc4c28433086a0cc41f58e9b20823fc4613835503fe030c5478ac521231324830c67f20c13f6e2688508876f19ec82341f383e60edc5b74ef18f1a2da24d1c38b07be1084198891b1246247449b8c311896252c1e283c3106e20e423d819905ae16440b388b5112623944d181c91ace1a421dbc7f316d907ce19883b703e62bfc5c28fdb15ce0e3c7788b3b08424212778c20b1de1423e6b290898bbe17844434ef181920cc41c7863517023bc41aa892311aa246c6188937124224045648a9321120f141e18cb7107220dc0cc82d716b219bc33f8b8f11b6423c69d810f1696034c30f8610a11f06640e081470bc24062846c0a701d542261c7841908622c541cc837306ea0864069810f036e12a417b82469de3082c1f383e907ba03241c78a5315922a4c19883571236248c6188c4b135a3bc441c88370d0219fc3cc906c9de3294c5648a93083210d42188433162a41b41cc867f127e3bc425244c9916a22e444584c91ad540b60fc82969fb72bfc5658331205a0df41c0838b162a2e0459d908b16b219ec2ed8fdb0bb60cc420c837501a641ca7e2c4351f8940b657f8331170240b459d842114ca41c648d891d186232dc41c8b590cde188c3088c5901ee2c52816caff041640b48388e9aa05b2e041d2833112362474618902d16b2176c8448cb6a05b0e945658623205a422c62c8b14a0e32e041d28acb066241c4844908d16b2188c8458b1513d231664948a0d06ce20e40698c58a11b407465b508b874a188c8435089883210c48168b1516b20dd433d80d31f5e263c30050718c6a2bfc5c083e9074a2b2c5298ac915260cc42ed85df0bc22d64311902d210e2c5483889b11236403a838cba9126e30c41b28839106e3cc410d867f20e1421e7b180f70c220dd41bb86a50892004411b502d883210c47f98b1483e70edc0f9902ca10b0f7c825507f8bb62d6a83dcb3d08362c5a7facc3d1b7d306e0a383c483e71fcc57e81f306fa1fcc1c0838b071e2ce483d8b1315ca082c7fa8839141e2b1c8428b5701ee3fcc60d844908961de483f50859072420e50790818662410a60dcdf7136a03dc60d8c0b1691306e3108c1a9feb2b1c337867b1fea2d5c224844b01ee185c3088bf90c422d2483e8a0f106e41fe1bb82370f1a00440fc8b750a9e1cea83ec9b5181541ee5728b13066210647fa837501a603dc5ab85db20e71804832c9e9131d406e26885f29feb19ec7f98b5683e71fcc83281f315f9375e0468091049907ce0f98419086a10c4219820b20e63fd4667820b20e63fd441a8ac5151e0cc431a88b5117223246eb89211236248c5eb8901189623544d6901b20eb176c60e501b926e2b145478b8f11b622e45898a4f0662) (ReplayFast.packedGroup 6 0x42162f285fe86070c0c3ac87bea0e300840118358a04b02443e14fb793fa388c35f4fa581263e526fdc38d210934561038fcb040e0cc40f987f315262b246fd8b3b08420f7c1c5908515ce321c33a86810cfe19ec5ac90711a2a188c8208b151f4a2e6c62c8939191537ee43a8b7d14a62b245499091141e261445b89651bee37ec337867b16b23edc5a585b7204a2b9c68a8b1507024432812c331071e03246b8903506ae13348128d649f6f21d45be861f2042183a6fdca13135a28345078fb715ce37ec7028b4a9bf70e94198862b21f637ec58a8e6709be27a42ed8b8716b143ee6fb841908622c5488790fb16b1443e07b8379043232f287dcd0321e33f5c82350e581a6411a85fc5db0bfd3ede50788b706620e3c7db509190ea2df485f909115ce34548148b14a12321d45be8c9901920e3c33d8b590cfe1a04337887516fa294c5648a93066210cc41990f521ca2d2c2db9090a1cb187c307820b09be433e1ab90c192422f8c65f50bf90ea3e2c5be50a992b613ba70fc0f70c46387a84ac5b70f85424685485b701920e3c4d489df0f860c0c36481c121222edc4b19094a15322dc4b29093212b133481a5093871e35c47f88bb6a107108441c4d158cde19ec84d8b58848b43ec326420783e6081c406887b08da2bf4122837d071e0e0458990f116da27f450289ad13f630c449b8a011bee22dc4c283eb0662345441c8837078a0f0c646868105ae42fa68acae5158a2a3c5278b6d066210d421990951f5241841ac85f1215243d2122cb6d15fa0fac198909321ca27f44fd893718620f141e1883710720b5c860420796da081c0f98afd170209141c0838b071e2c4c59c886f15ca2ce41988b7b0f06283c6fb8a0d1a2a2d5c2ed89e8a0bf032c6df4245840e2834198824516c641762ee89e8848b07cc103833115fa2e04507863520be420c8848ae50cf62d5c82e8ac5151e293c6fb910d1626433c1228d14a21b19fc34088b720823fc44958985066210c41b2821b043e4284264508395fa18d482f886f16f6283c6fb83311bf61e0c589910915ca34548418b569a2b0e5c07b8d150dfd442e2ed8faea213283c45b8fb78192082c1ab41c78d861afc0c781c70b6a3eda883c3df1eb944162d086b4a20716cc3a187bca20304fc31e50ff8086142287dc1ad0ca543e60e3908d915e23a283cc52f0e65419e11a83729fa31ef43e182ab06113e5e01b80311fa229da103c20716d934e621890011619322e1988355078a0f0c06181991915081e0f982071a7243e27c5c783106916c63c18a8a87cf242414042fb897e166c27c420783e60ecc1038f8b15fa0bec1c78b81162610c487f8b9a85f719ec33f86810c6a2e04589843107022e6c83383df0b61081e31a81f305f641e457e838f107210842198435106a0cc406490fb1702293c5478b3910de2dec3c490f511b63e5c1f382071fe2406448d85e1211224dc13b83c900ae051a7cbca8f149e0e3c06481051f2e42344d45079a0f22bf26b8c33107d235c283cc38f019243ec83c8837170243fe2d890858662421287dc093011e0234364811511a226a283cc42101920e3c33f83311702293c5478b3921ea21bc5bd9079211b261445b8d6521520d5a83cc67f0d0210cc54788b9119203241c7867b06ba41e41f481c1208222ec491908d11aa043a83cc66f0cfe293c5288ac7151e43d449d907913be20cc87d507986620a741f38207178240643289089026a41e287dca4f20662eda848c331187224748508ff106ae07fc84842fb95fa07cc17d90f9906a20e42108b810b632ce443785b085f707cc87d8837048b2b1433d866f06620bec45b896517022b945ab80f70c22185c31084df169243e41f480cb20820d641c582451672142c43785b716f543e617d88b714ca0bec33d8b5715ca19bc07b86110c422d2430b84df151e293c5c089852142259433f86810c6a0cc487c8b39134e21bc49c8b7b0f1616dc5c7850711b613340a38bb707ce0f1217dc67b0cde0cc449d82fb07d20f145728b57026a03dc32a86110c2e12fc2cd90fd8c4213e217dcae51352253449d867f0d0218d419890f907be0e2c23c83c505f62a3c5c788db028e40dc61f90a0a1f319ec5ab867f0d0219bc07b86110c422e045478b39169221bc5bd878b0b6e22d487c50cf9bee2ce48678ae4a1f719ec5728b5708323fcc1cb90629fff3e547ff50f991ca3ffa87bcae715ae21bc57150f5886a10cc5c74fe3866e3f8a879c3e521df071423d50ed971e1d6c5db48dd84121d7437a4585a0c222d486c88e50ac63ffa0f9c1f311ba16144fe8a0121ee2d9a2c2c8dd076607cc40690ed21de2bdc54f8a6715ea43ac4fe8419086a10cc2108a0113f628145778985186226b433a837d0bba35942c250efa1da23740f98381071e43bc87a8b0d16da43cc56f50f5a1d62c2c5b18add21e743cc87450ef91ba0cc40f990f521de2d7287ad0ed071e0e2c1c0837d11ba07cc219843508320ecc40690f113fa28044fd8a05186226b487a90f78662404a87aca7f156a2c2c5988add0b0a43ce337909b1f4143c619890ef16c543b646e833103e643b457a90ef93fa404c50050eda13e07ca7d4cfcd20c21b0c45a816d1f5143ae33a90e993fa439e6888838a1cb27f44fd8c311a7220e252dc53d12ee017452d8006a1c706540538146a1c3)) (q (ReplayFast.packedGroup 6 0xe3c06490cea06b21dc0ed83a50dd21bb440585710a2a16542ea50238a1e12ec26b42fd90ee11b4474820b1596294c52a8ac9152619bc198868f0d1a1a145b285db20460e3c57381db0dd21bb432d86570b5201c414e82fd22aa31bc86142fd971e43d417e50238bb621dc1988c6f0416294c5648a9306620d5c8ab80c9171e43d457381db22b60bf2474ca5315922a4c35d86290c3618945738b5916964204347868d141e45245c788af11d216cc7f3c9231896359a2d9c0c9071e410484981cb0b66133469d9023206922fe064901a8d2322fc3484c439fca310c3f98b7d1fce2cea843c6e90dde165c2ea4fe787163f9a621cfe5066207cc3f9820b210e18a430d862515ce2d646218b4aa10f44bc1988f8b141e28344da88b704162b2c4f486f70bb617742f68b5916ca0d5c1be838f07022b9c8438b149caf082c72b4c43871e03242688c42a2631774734512f8fe62df27f2cfe515f940666bf901599a237027f2cfe520c60cc4898493392663fda7f2cfe5225e2dec5c08a89066207cc80c8b4922a22d5c80a820b22662dd43be8c0b1bea26c45fd8c3118060ed441b5133866245445ab8ac714a219bc8998b630d1617743448c6f04162b145478a4f06620d5c8ab80c9171e43d457282fd03b618748adc5a90dd945663dc8246a2af0cc47f8904122ab2edc89c915397ae23b2899c65922661934375854903b2313c5d0882ea2a319bc2fc868516c619642ed8f530b5244cc5ba877d0e7e23b48a7ce5f0f7944ce899864ca29b00c401a914b84160922812c0932049452621991478f1620da8a0c4d11afd375e1058dd6a0fb076c1cb84a4a0332d241058f8b20fa283a80ac38f07022b946f78b128d97450404b809b0d961bba6f7c1db0c3a37ba7f2cfe5225e0cc40f983b3202a19bc5bd8b8120322d5c30c914316c6177430784df217232fa80cc66f0d0a2d8c32c820b0bb6451c3139018a28f082c37481db20334064572514598de0d5a8a1cd490cb244f432881d302be02dc6505141812e026c376513f806e00cc301510b8efa20da884c8b51142011a80ad12f16f62e0419881f322122b940ed86271f16283c506910b16ae405489ec6590d261ba289dc05d12fd430e19883e9218544e626987530df544261c783310f06442441a512f866207cc8979063226344d48988b7aa26f18748005135a0c62dec59c8fe788423fdc7f38838a267153c2a485d4a0c70e2c59c4fe596f6418c3c18837142a22747f25131a0c62a3c5628b391fca0f7c499c94d1296252445b893918623fc474d83c512660f0a7fbc3df1fed44be4388b809fcb2ce41ef8fe4a25b108441c8a0d1cc33194638424388f6090c23e42fd8f160bf4730512b8eae203a894c3ef1025449e4d48ed71ff235aa1f6c3ed224b1d644084e899a0626147449046a24728346328cd8a243388c4074e619cc220da88fca0f1bee32fa88ec391038a11fa88dc7550f7d446610e86fea1df12f42b484d69a73108487741f383e6081c5808d3907d62e0c888838b167a21d45bf8751222f20445009115936a342a889ce230d89444684f8b00a207436c4fe4d39840e2e143f98d38a11b22944564d39840e2e0a68ac5b50aca1ef213bc1c30d85081e19881f3040e09dc5418ab915ee34545b783eb1a7221d459984210716432441c8c8d106e1e6485689fd140227ec50388b7126e227482083c508f6066484681c89a7309dc0f982071a2a2dbc5b58d39217732641f58a0d18ca40da84cc8b706a934e60f9820704ee34545b58b6f15ee426433790bb15be27f45008d3921022d4269cc6231a7143ee06584cd1fb942ee1c78a78a13309dc10381f31a2a2dbc83889fb18623e2a838c3eb206f1d444084ecb886610d487a8fdd220640e268acaf715722a0c19883b310d6219c5998b6b08420f7c1c58ecb129a252c4a488b7127230c47f88e9b078a0f0c41c8933991a20dc0ff819905ae0f9e5c7877d07cd09de103833103e634541f58277153e299c4fe8a0113f628144c288b7126e30c44d6893321d60f141e18839196e323441b819905ae19bc5798b8f11b640dc3c18afb10ea2bbc6fd837f15a2426c5754933866210d4218843308422bac577887515f63e2c337867b15e6426c56880c912660d527ffcc65125109de68a820703e609dc87583eb066242b4874866f0d0219fc33d89fd140227ec632892b186220dc8388fa915362ac47ff862307023162838c033006a298c53d836d213629aa7d4c33113f624dc1e182d7078a280445b9071115e2e3c46f90cd0bc242240a381ff218509de1f58331086a10cc21082771ef628cc5548a7313fa28044fd8a05130a22dc61889ad0b622b5c83090f521763ea4337867b213116c61c78d5884ef10c443a85b10cde19ec8568fff04ee298c535909b14f53ffe54d8aa321362ac213bc4310cde19d433d910f06620fac4fe8a01116e41c44fd8937130a19fc21a90f511b643ec06180cb028e0f247ff8277211223ba7ffc33113fa0fac21a80cb0cfe10cc45788e9140222dc8388a05135a10847ff510f96222b8c84d8b54a1f741c485d50c599860d522d8d0ad13fa27ec61888350b6227f450289ad1f9a27ec618833107d6280445b90c521f544361058358a1f71084219843520c243e436150ad87d60cc41c790aca123280445b8d5893871e5c27289c3199d) (ReplayFast.packedGroup 6 0xcbc6858eb3044626c41fa8c0d17521bfc1b48365033610f28b5c3e5141545a60d086e6a2cf0b4c0f6827ea2cb37348b1c9b313b945868a98e56a2bf0d9c6338425116945760d381dca2af115c1e95155a2a61bca4f1cabb0022003c4f151518ca219540c3856b00e1453e19988ee975708145d54e63997a20dc10c8e62a2870fec3ae8810a2470ccc4f44e859d0a1d448a89122a26b00dc8a751238f06448c41a858d228600dc41b9135033e1d4481287bd116a224c4bc895f1aaa1634257856109de19ec2dc5143a2861d448a8ce3713b9453e5db9070a2871e0c3a887bd0a06355289ac7830ea20b641678cbd137a1efa899c3eb221b0d5461f85f0a197219464b50ad835203fa838c58d1993067c5c74c6786ce0b641b440bd817a0cd41aa4a5587ea0e3445b89b506b60d4c06280bd06661bd437b875b0eba131c5d64411809614a2028ca55101a10c420c82fd03e60ecc633841110f20144589820b215a2b94313861d03b60e5c5448b490952134415e8415030604a40699071199142b61f58331219541f60088013007541c65ab85db169233fc273860280a30bf40f983b314aa2034633841110f210c420c86cb162601448568a5480a30144572503583b604ca80dc689199d319e52a84210862106417e81f3215a2ce443c8b1320fa2b9252ac42108620bf419881f318ce1fcc58a8b3b14aa0f7481a86290c3618945738b59169603242d885db1246312c80d503590e60e64405870915122d2c10584d10dee37d44d8838f183a2b9c2ed8def16b129563f9887308622c542108b3b07322b2c5298a5515922a4c20c833120e2129425181b703b20c840388559019240d430d862516b22d2c8408d3b141e233c48e909321ea43ee3468ccea06b03241c7839910161c245a5820b1a7632c41ab4c6785fa07cc633903517020f74210843108320cc44368a51158e2c4c59c8c4f0cc2173c10590cb15ca189c30e839716922d5c7a9837509a219bc06990471892263a865c38f0b62246c60e85db1bea2d5c30c8b48a0d3024c04690caa06b2e04210843108320cc44368a51158e2c4c59c907d15ca0e3c064820b06ae24845eb903510da41a441750358db6129c190849698cf1084218841905fa0cc40f98a51158e2e0459c886d206a0f7462786610b9e1dac37286ef0cde12640ed87e915ca1de463385b0a06b21b45898a5120fa2b941c780c9206a19641058b6306ae43a62ee8c6e80a3076c1cb84a9057a10540c381830dde04cc2e88050a17b173c377503590da1b2c4178c9d03b240d285dc321094d41d62ee863ca0e32c5459d8ae710f241f282dc3210fd140d625387d90ddd3b2e349914285fb0bf41818afb1d9642ea805c1e905420a02765c3eb083210c42108aeb15de2bf41cc8afb06e608643a88811140237dc65e43e7a29e280a181c2fd03e60c0c76583e698ab31544fd4fc58ea23ea66d888108a6304fc0b943e78a622a2c5258ac107ce3ea43148ae3071e3f127d4cac114962a2c33783eb1f8a0e2c1c78b3715c640d430789fd16aa27ec347868d0d0a3ea27e2c3eb066227f450089fb116e24dc6188c1306aa0f0c1e28837191a07fc061819905ae416c45c45318a623b2e8388c27940226464da85b384163222298d0e907cf1064218842116222cdc1cc887706e6427c1c78ae303b612a425282e3057a0c9a181c2fd07d607cc2988b7b151e2b141f38303132216cc1c78ae50c3a2d5c347868d201641c24c8c3eb06621a144fe8b571402187445b85b115c916ce6138303958a2a3c52788330b6626441c78ae50c4e18745a48b570d1a27f45008a03130a397c1818dc721f636fa2d9c421086610d45628a8f149e1aec344868521ea22d45ab88e50c3218745a48ae5214e16ca4c8c833158a2a3c52783eb066227f45008a0313f622dc72f893718260d547f881ff0b62410457286270c3a2d245ab868d1d950f9e337899107ce0e3c1c08ae5162641d43428fc4a0eb0e04589838f15ca2b14547866f07d640045ab868f0d1a27f4805c9fb1f5330c47d4883687cf26445bd8ac5151e0fac198900b0d121a2c4fe8a0113f622dc49b8c3118263fc41e19149106e07fc1f3500b96f6309e5628a8f13fa27ec1f58331126e30c41e29149191a066485e4991984e0e3c57289fd13f610c4589866f066240044c84fc5a0022d5a613d0a707d627f44fd833106aa02ec2108b3908622c4c2d88ae503b63f2c4c8d07516ad14c617e81f3226a402c5bd90e9158a2a3c298838f15ca18745ab90c9214e176c21888350f12309c4fe80c314023f144c84531a14e0fac19885310b622d5c30e8ae4a0170bf40f98b7b201643a2821d04316ad402e20c843120160df41c78b1315ca0dd406980f716ae3e2c867ca0f1a06411a805c43107d60cc4853835501762c4c29885b116ae2b940ed8fca984f0fac198910c8a632a3c80585e3158a432441a8789182607fc7f8833107d60d5461390f52082030c7ee888713fa14c481cc9fb12a618ea805d0c9151e2b1441a87891b8210cc21a8c1303fe3fc419883eb06aa43d4820903913fa3f9649e8a069f970e5c80542fd9fca0bf47e54c4385fe11e2499c38d1ab10bf67f2833103e6310c17e87f315262b245be8b3b08420f7c1c5893291d3164c2ea42fd8cde0cc423687f316fa23a410582fd16b2183c26f903515ce)))) (q (q (q (ReplayFast.packedGroup 6 0x30c41aa8837191a486c04f8fc2a49b2254494524b85d21cd2924c2930e7539fe4958e7ea4870bcc2344a5fa47a1fcc52f5231852611641ed4a5fa47a490c52c885d0a06019c032800d001600244f5841714be140c51a8a2d00ca003400580090832106c4ca884b07aa1a5c7c84a5f8a0628d41fa923d001a002c0049227144a17e43149231074e2664516832f06fe00a40138a5f08f606dc095924781a6367252fc3f5129a22dc52f524187ea109c197837f141e2854120c8b7125622741a9836504824902922c68521ce356a921c503146a28b4213800d001600249138a25247a17e43149231074e26642ed832f06fe088c8b98364a4830fd423c523f85320f6291ec00d001600244ec523b865e0dfc21280e506cd40fe1f9903e89c71a3427185fe9adf0dfc20d8d6ea4730bb404487a5053148de51685f9065e140c51a837f001a002c00480d3020606a41b381af083648d61ea8994a46719bc42352318052009c004812f0266068c0815227801a002c004922713b148be265888aa0e3221c838522d882e0f52915c3f5244948a61fa8fe781923f9c1aa52278a0628d4004800b001a1fcc4f583f5145a0cbc1bf922581920d5445b92239402356a90ac7092429140e006800b00122944281920e9b9f17746b386851b9d37ce0648df2a39f003400580090e1246b28b8c61b0c2143760888d8706d1161611191708a07002c004800d14a2140c52c8a2d065e11b450f8a19003a473c4d889b913762f5c4d98c31189626b44928a03244626641c0820b06ae0d4c06580c907f628949108a3909a240d45228f311b8e203c2c289f1086e4372911c00d001600241d1921f2359473e0058009001a29442818a59239e28941d29221147213448e08a29243e390400d50358c5240d2910c3a5001a002c004862b235a42ae43a90aaa39f28b4528850314b23a1452691cf14520e8c90fc70b238d473e7428a4d01920e0c197802d004e003400580090416088c6858c1118160d5c3ae875b09be267c490891b124622dc3848be3175230744d685290dfe0d942ed8d430f2e473a90ec7931169486e21c8367033a20e290cc0a1028944961fd9124a42f10e406c8366a42b00b401385d10c3214b2909c675107218f420c813507a934a64378d28a41f1fcc4f55035874a40d261ec00d0016002430d86290c4a28f44cd8a3909a230f28fcc0dd019245ba81ac029004e40d28efc6292069140e516800d0016002428191df240e47e420c8447089e114404486af0d56483c4ba521191de372a907ca3d0bc60024005800d13d628c419b866f143e286400e8f8514920fac906c8ef1fd547e6004800b001a140c8fc8848a41712c429d520992620da2903c00d00160024902c7f313b1477e28191de8f8317743e0520389161ba284bc67d212d48060728600a3bf002c004800d23f2211a281ca2d001a002c004850323be27628fec15b23fa19528ffc15b0ca147f639883daa3f7139c6bd51df88a20034005800910be212c33786b10362069c51e91df234a266a8efc029004e0e9409447c1819244ca281ca2d0f821e8c22782f10f4e29248ef832f0ef20034004800b003628b42818a50a3bf47ec006800b001217742ed91dea3f700340058009109647e642f89d8a3ef111c8fac40507a547ce223884a8f8302243d28a49001608f400680090f42006c2cf85a50ef228b40328a5110be1f0442591f3088e057a3e0c85f1096111c51883370a071cfc013802b23e223bc4f491551452277c4df83a30dfa09ac387826514720bdc28187c0a3e7003400580090caa17744ba51f18ef638028f7c2e7064d411620f90449e5f10d479751ed8bba17c28f5c8591a8d05be23f816f08f147a642b8846a3cf15846e351e5a3c611ec0b68dbea3c705c46df51e18c4218428efc9f10d4e25d2799c2ff1e661efa8eec2f70b521f12474c1db0dd21bac31388e8a3b71a5c42551d9846611241bc51d78e5e0f5a8e7ca1f1432007441982dd1dae473c36151d5884e0d928e9c35723a31bc42fb51cf83222ee28e3c0270056471a8e6c6a117dd472e3518088a33746648cd81e0a393034c0db8128a38f0c8c1374e4b8f461e84044424b84463e7c494892d136624044b38be30de6092c28686ff0e7a0bdc2d48e4aa38b01940148027026604bc07a81e09be7082c6f98356a387019c013802b04d609bc1718328a383082c60551bf801a002c004870b1bbe2662868c029004e434253aca7506a929061838a40a37b23c44798d7a9b87176c0648dc31ba546ee10583071b5e253423c51b9826604bc0d181e09c7b176c6af8e3d1c0946de0e289831acd46d622391b390be212a8d8c70301b63ff28d7c751003546b6742801aa357003400580090e161c244cc8df5147146a606591a789a6132c5d651a58bb6468e6e98bcd1ac946860148027039e467e0798128a33b13e430b519b834a212a8ccc1a703c1465e33d8f6ca32b1d741fb8818a327083437a519180da01ac3ba518f8c0646367368702a317339c28551898e1214b28c3c4eb09da2e428c2c9bf0e05460e20d917306cd46068328602a2ff17746b24c298bb603246144c3d8bb6032461e85f2a2fb1744295517b897613fa8bcc5d10ddd45de5009175936a1bca8b9c9e9125145c64df86fea2a7454c685516f86ce2f265e48928a2db0f5415b83da887b) (ReplayFast.packedGroup 6 0x34c07b8219147a176c939c4e7231d49be8d0898f06fa2944034844d10be0dd406991c701ee49cc51e51c780d20df4226837306ea217c0058009001a01944cd838f145208cc8d982550952068c08081df01121abc7b085a3109946860058009001a0df45288069238e296493789ef089a217c1ba91a113360e3c514927f0362212a8d0c06906fa002c006800924de27bc226837310be468493f88492397002c8e5527f80d20df4005800d001249bc4f7844d06e6217c119884b10921694044526f98720df41c5838d1452289493791c310163c5c3118a39147a13446e3527d86e204a409781a524f718a40f051c7801600240068a51238e26641c5838f041627bc512920f136648846058a38a38f2944006800b001249bc8e3801b1d0a483a8e3c00b001200341be91c7146a1fcc6ad89eaa4f3153c3ce8732a4ef176c0168027001a002c00483b70c06291426f84e7133e189429451b386fa01a41ba80d3236628f493991c390b6470a8d9c06906fa0dcc11983750016002400680f701fa266c044838d0d5e46cc4f7527586fa01a41ba80d300160024006838b071e27bc512903501ee291451e83b714b2217c939d04724e319bc425526f801a002400589b30e161c3c00d8a3924db358c9074a4980d24684032800d0016002420c844d0882112452c815f011220e465b88370cea27c44ba8c6b0f1a2922935c069001a002c00484df09ce27c4934c0f70c3a184a933c64d24cb169439952638f4a1aac42852598322064c41c525785ca0ca2929c8510f9a212a928c39701ee32ea91bc0f70c3a328291ac2ef046d489e0e280c9021d472e17882369dc70c1c1fa8ee2a387217c8e151c598ca252a8cdc39703b61282766c0d3197538ce11b837a9a3301a41b9837b01ee0ec2548c863101128b60cf8cf490131134424480785b20b3423c4503867617844f444e38d92160c2dd409f8d42472a034c503146a28b45488a59084e01a404f8807142a227492c409f9c6628f404f8a45152229642818a35145a24ac10fca0f1a1901a67198a3d013e29145488a590cf6140c51a8a2d084e489c512832f06fe287c50c8029004e007410f8a510c5628e42ed8069125224bc4958c39123a23cc4d6894d141e479482384e31ff2498441d80d301ca2edc0948b8f036e3462034ca2d065e027c9138a250a0628d410f8a9114b201a4213837f00ca00a4013836701a604a40db81e10342201c50a889d2389201e281809f145a38cc51e8a35152229646868a44843f00340058009043e27621d5cc311a19087e7198a3d013e29145488a590cf6140c51a8a2d084e489c512832f06fe003400580090c560e9c51c89990bb62f4449788f31abd01a676681a5244e28940138029035e04a4041850300ce0034005800900d20c941d389d880d33b340d29227144a009c01481af025604a40c580850a0628d404f8e33147a28b45488a59084e291433d832f06fe287c50c800d0016007400483ab147220241d38807133201a42ed87791076283c50988b71256340c4d68fef207e0d942718ff9043e2ee2766c503013e38cc5489227144a01940148027001207840818469248604ac094808705ca0eac404880700d30eac0348a38901338cc04f862c8757489c512800d0016002431589d880d338cc04f9227144a01a428085d3075628a41d3862c8757140c51a8a2d152229642138e33147a00340058009047e0eac40487eb0036139c11187831d992a467198a3d013e29149138a250a0628d40148027001a002c0049257132a48f48cd9237125a24bc72f88f31522176c22d8103025604a431583a7100e28e44cc923524a6211a91ac00d001600243bc8e4b00360c1c84a4a918a06027c004800d0016495c4ca923d2336489c5128029004e49449318009001a002c92b89951c66140c54881a9246a212a931d237125e23cc281809f001200340059257132a48f48cd8e33147a489c5128029004e040c09581290c56201c51c884b0bb6494e3378d5ea46f140c04f8009001a002c92b8995247a466c0149227144a009c91b9251825220040955237a47a00247198a3d0a06019c0328103152206bc91b92511095466e033806503c206940d0925323354966516809f244e28941978503146a0dfc0328029004e0d9c069925902553fbe1f88feea4c30fc41a9925f854e11e292ec8c107e20a0a92dc0c3116549660db81e1034a06848e252579c6628f45288a2d065e00340058009241e176c85852558f36220291ac06700ca0034005800907aa105c42989d8a38b140c51a8a2d06fe0034005800908f635bc1ee92349c67489c5128503013e0024006800b145a0cbc51a837f14a2188c3f991c513d60e9c1fa8e331331494e1ea925190a6105a926c32f06fe460a923c29307b548e63068524a40f42340224a5f8b1a1bf204fc06700ca140c9038417013e2964004800d0016297c4f8869d244e289492692470a0628d45168067001a002c0048419083626541e9923910a1493630e8029004e074407a812aa48f28b42818a3506fe0024005800d240e27ac9138a2514be27c4923924ca49f21744ec524d87ea18740148027025606dc44ac47b112a252a04fc503146a0024005800d240e27ac1fa9227144a297c4f8861d145a0cbc1bf8a1f143200a40138427249a0d9c069812b036e11ec4a68949116e)) (q (ReplayFast.packedGroup 6 0x268c3c18a4d14a20e7c4cd81c50192022446789a7235634ec4cf861f0c223cdc8c449a39346019465786a5244e40d4006800b001200a4524806914620e7c4ec4caf80ce29640348029195e10641b7861709be3b3a657c069001640d45248caf010e08dc1bd80f7146132be81a8a49146201a400680f7200243f430b4a31801600240068069133228d44cd80c90112233c4df91ab129f32bc37f4089841626cc48e8d0b0dee0d6c1ab82b107e63c0a033c065134601a4006800b0012266481a8a351492019c22b86a71c32212c42887791c96472c00d837b01ee266c69c8a45129e28c41ee915705da02249318298929f00340058009129e397c6e68a510ea2214c4f54d39801a002c004924e93470194006800b0012268c4cc4a31801a002c0048999038a285c23d83070832293470c8e4b10a1268e5188a49206a28d4532891d14a20034004800b06620f7c6fa899f0c3e01a4014839f1336252c4908be30c6a287c50c8f0514b234e44d14f0580d21a9c307861109be0dbc4bacf050df90196006800b001226644ba8065146240d451a8a65066243a2868c3df1a330cc47594065801200340058975133240d451a806900ce019420c8457244e114c52c83250416346437a8bd714a2280c5cb920e9a33002c004800d005201a439e923d073e266c0648d19141a20e441b86750ef21e0c5228a4d10e631d268cc5dd192b30e42f840658012019470c8161001a002c4ba802900d232544918c4b14a20e7c8bf899a992b00340058009133200a45248069041634641cf899b019232541ad4f03943e00742b284cb24d635aa68cd035001634647818236a06b00a4034800d001600241cc89d89c3301a4005808301fa38ca6a7c0fd06f533763cd8848979b03241ad402b87fa03141ad4029805200340058009179a296401589d9001601a4226837310be08dc1788848805701a40148bcd14b211341ba802b0012294438791c31e2e3c0493d4bcd99ba00340058009179a46b2512ca25046d2f3666e802b005200340058009179a48844ec4bcd805600a4034800d001600244cd8d4f132a32ec06989d92156189430f8a45147a0edc5e68d669a9f3374015802914922944855861f06620fac7f38a3c99bb00340058009240a27aa015c00d0016002401589d8947311348654a2585e2492a435c5e3239100ae0158a3900522924512800b001200342688cdd133221ac6a791c099bb29140058009001a487c00d85b724da13440058009001a26e462589690a0e139c4f890d1133603242fb4a25801600240068a39206a266c26880c9144a33744dc4a25801a002400584d1237e49b400d402b9472294401484d10012002c006802b1332082c5248e9910d7002c004800d0fde176c6f989f121a22892015c069004e003400580090056487c137801b05ee21ac3f989eb0ea23a146b18a59136611344ee8e18a4eb1e3441b44c7898e1bda935ca19003a0cd4199888280530034005800900522762913c06908aa114c04451cf843209aa8e4c6850c0146ae034800d0016002406980f7244e266a74bc1c5021d398e11b8372987b22840224129a07e35aa04fc6270a4900a6006800b0012483c0948a45001600240068a351492027c52c802910e646b2014ca49146a04a4522809f14b2003400580090052267c31291cf101500a65248a350252291404f8a590016002400683f509a200a461e86290fde266c06485f314532614911402989a20fd4014802710163a1452691bf235626c44dc87ef19fe312c2f980c9144a4344097926b1d2e28f204fc00b001200341fa885d013e28c41988c3d101646ac00d8a79173228a450089b51ac64a0a04fc06908ae21241b9884b05e2027a094c00b001200340348a350052009c35d91c914b249dc51290d124ea18ac7318a3d147204a426880f30fe627ac1fa8dc7130a280481b89fd149a265442d8e4b238d49de8e48a59001600240068069146a292406481c524ee0dd4069810f119e30e4937920ea4f72a54425527780d2106422b8dfb146147260058009001a4724907527580ca00a401391b8a393002c004800d146a29246ad8a01140a261468189ad239227c4868899b24df48ac3f78d64a39300a4013867b1ace0edc36191c91449388e3618e231ab5338e0698ce2a38f115c42451b390aa212a8d0c5e30ce21802731c06900ca046c0f081a506e921ae006800b001221ac42f89eb1d0a2962524d1a1140227ec6818df71862294473191b324f640d452451b386fa49dc93a8a59145246cc387927f147129261be8a4924f5434686880689cc7002c004800d06fa46845008a5100d227ec6188df71a06266c1c7838d145227bc90f91c70036398c52c51a186fa01a4006800b001229448d089bf141a49bc52c927d13360e3c1c68a2913de487c00d8e638f06398a93ed26f14b2468450689bf131e29441be8069001a002c0049277083249ec81a8a45196e27c4868c62321a129265248a44a4f70df403480650052009c51a838b145249f4940527786fa01a41ba837301a603dc10c8a3d076e291481a8a35071628a493b8cbd0e162932937d1a1131e002c004800d06fa29449378a3507160e345148a2524f646cc93f92838e1e267a93dc06900ca00a4013845f25020dc4094927b025d4a06033802700560994135870b24ad49fe034837506e6) (ReplayFast.packedGroup 6 0x2a94565805f1ac22a82718cacb154a017c550873d1ac30e14105832f07ea38c45cb49c18ef2087e41b8a0f0446270202fcaa50136026402f8ac31ac21de4563870b0fd61f9c433873d1596109c10f8a01172d49ee137826d03ea08527cac6751a113c0e25f84f89ac32b1c5528427106e017c561870b154a109c507821f925622dc04c809506fe0cbc83e821904d209b40fe83a71c122a7202fcac7043e358454e83a70c46017a6b0c21f154a109c3658abb14ba022c03c8077143a01ec0e283871ac219bc3408675156e3c0c4a689a908f611fc15482ff0d920fcc7ca4f03954a0e1c3658abb020a2e9403b89651e0616dc268850709be185c07f80b70ca13c0e45b88d1130a1b2c55d823f1e0535861c386cb1576071421392a9141e284c50a892b135a227413b86c708fe16d42d792cf065e485a10fcaa50d962aec559867b0bb6358454e8dd31a06087a6b0cab30bb60e9c93d862b155e13446b089810bdd35863658abb0cf6358296ac32f06a94b4e0b083d4a597178c3428d5ea50700540af46cba5064b2c36552cd83361802365d2cd15561b2c43b8ac6a5a30fe440944cd899a17ba966cac7259a2b3c9418d6d1596026c04b8ba50c521b9c337805f073e0e9c5528aa12482342202fc097012a017c09981310166033a967ca5d0116287481dc2ff20751d663ac83050f7d4b36966885d158d4b3694186cb259718a456352c18c76203c95cc52f25714a0e56392c10d964a0c2ed8a9d0136025c5d286250dd62abc33792c9131e357a964cc391acd4b1e0fc83daa58b0e1c06483f5065e2f2495752c391fe0932960cd6d15962b1c42e8acf10e63a1456152bf8f1610dc41b52bd81b61a3c30050a38b22428a641ccff1862320a95dc799106d4a0e5599283158d4ae639e8732a56f032495acd5b252733048f65283a50621cc9498ac2a5670f9440852b187ee11e22c1c5830b221ef2957c42717a54ab62a8864ca5571ec439a52a9884e1e0c41d41bb83761b0a953c2ab08f14a961bd825706e93d7620c8f5ca54705741ec52a18e8e1bd294fc75b101d44ee89d85baa53b25ec2dd529b8ea23552740c7411d014a662ed8e4ea52f19ec44b529597ae280c5cc529390d221745658e85159d4a460ae8652a51f3b244ee928d98ca391a945c5b709a21ef48b186f2931b326c4c64e3b8136026439e87471c754a261c08eb2a50f26cc4c7528586620e3c75952838c361b2a940c337217149fe4f4892917a549f604c80950432088c55083a30e1609b293dc097012a01dc93bc133026202cc081526d8a5645ec296526b86461f92927c40d1741492e39f8720a47b2c0c5958e831645286650c8376a46b0a5439c4bbb8e5a0b0c5dd8edea36311643d38850a28f0b3c8a34ba3981a33fc5d185ff0c0a1e5c2f285e72361489e20181550311488619a8baca43f359c82a4dbb91de26744e68dbaa42b24445094f9182f23e42907c579030e01c2804c5e9201148160ba8160a3c7255431d90751072162c0cb80a102d20b7445788b911be222c0a2833d13d1472e4da86f6a3931d6c6ca494187d60fec21d89411ad5470e35891bf88a2212a8d5c44f109145465528011001e004c4f650ff90de0c8c3f64e9196762ca47488b14a1fb174443c86eea1d3032c13b8cdf1b7d256629e895911bd429e54e80110026003c4cd5085865e3a9283ec32f06fe0d9283bc5b5175540ee1828bb8a06b12bc8424009801245427ccc00920f93e26004903a9f0f00247c44f8180123e6203fc00900fd32160048c849e7b00247c3407d801201f201dc009007502060048080807b002401e4f3780123e0201fc009007d125e00484969dbf002476f4f0580123cf26a2c0091a8932760048c9c989f00246274bc180122f02038c00900e12ef60048bbc974300245d04bbf80122efa781ca5d143a3b3e06481c5146a045484788a30091392e0c3817b07ad10f61c0843c9c331a1441a4d3b82f2057a15ac2b5052d34e60be84a6999306040ef4caf8b063322623c68f085620ea5d5c67b0d7d296626984cb175527e616c9070841308244fc8a5114b12926301858d0c0127e637a89f9149129667fe8b8f048e0aac5db4a51844241dc37f419381b618040c9810e949b06dc3754209841229261008bac948b176c2f9820b146a132c1ab835b066a478c37a888b056222b251ec009007a00ec197833113da3a544ca4a35840a0ccc1ab4a31889a287e1ca8378943348d41ba49a38192002a044c625215501a6385880a8053429c609401d90aa2122006c1a90201002e2688c47238100260148069001a002c004801d073a2762033c3f1041a0d6a032c4e7004f178c33885fe803b0034005800913b2019451e800d0012002c0348029073e266c0648a49004e291481a8a35038a266404488cf021e035c06d85db137e263c612820b143e286400e91b71d3217f42658ffd0e05009e006800b0012266481a8a35005229240348a51073e266c0648026805b139c26890fe804f082c0168027001a002c00487f3100227ac1fa835b12422f5c6858c0b0ea2267c52685d1231101960148069149240d4032806714b2268c5228693246e0034004800b1336266451a83b10c36184430780c901a6137c04488cf137e044465f8043149a48544cf49a380ce2964034800d001600244cc9035146a00a4524802d004e))) (q (q (ReplayFast.packedGroup 6 0xcbc1988b1516520dec8ab83db01f63e4298ec5dd11da23c45eb8c4b263a4c4e6b28ae69b771fcc5be8b770e7e1dec8fc8b6f15922a4c529931325c60cbc9908b5925162d2c30f9325264e211c33786a703662d9498685dd08b236ec594532785e61eb2992c6af264713d43075321865e10642ed87f111da24c45eb8097263a2b9a98fc37f065e037406481c517a6361c087531388321cfc3bd844d08ae2cec59490d1251637ec57f8b4b261f3c5c57351f980be1fcc42e930116b2176c98784192626211c3bc82f323f22fe4986857d0f4a1e842cc8b7716fa1cfc98f8b15089a115c59d8b29066243448aa8aff098613445a586250e1e148a98fcac91526294c1978c9515ce18a437681db16760dfc98e89b1181a2ea437e84eb1ca14c7672b914115fe4c5e78b8b4a992b0cbc2ed80c907062f4c64a8928a3f3217498988470ef210643f9930116b2114422f81af034a116c59d92e316523adc1bf83df262e47e45734bc997922f4a98bc5db262e4c6e5a5931989ce382e26886fd1c16371a98bcf0d15fe4c566378a64a6271fcc9808b590bb62b24529866f0d4206cc98682c9089e117422c8b3b25c62ca475b837f249a0f7c3f889e901ca038c492898f1d360814988d1870bfd4c3e3f9930116b2176c42e8ac914a6212442587790cde1a8435192ef26164b8c197930d0f461e9c5be8b770e7e455447689e909962f8c4c786fd0dfe13b45f58600a61b017c0088013001e27aa985c05f0cde1fcc5ac85db06e60dec1ce88010ffe0e7c0268a951c9e005c5a584ff261314a4295856f09b54c0642e9301192d4c1e35787f32612400498353098fe6188c983cdfb15cd4c1639e87331ed54c0e172826ca603017c30d869d0c22211c30792ff835e2fe297ec85d108d4bee02f845f08ba30240088013001e3cdc7cc880106ed4be6357884b10a21fe42d1860ea5ef130c29452f5965e2d5457983f50ea20e2c75952f3809609ba978c04b04d94bbe1788f88a5db03f430852eba5d6184407e80f5160a476456952eb96122cbc1ba80f3255f476456d4f8980be3e22915c7470ea22d4c3cd8b54a377342c57a494187ea2502181c23f060537ce1c78df2a2671774899519788da465a17ec83105f9370e1c392ae8f570cbc6e147a98e96464a334c7a9010e1eaa332c66500da19a20e3cfcd038d25061fe894080a308fc0284a59871646ea181c8310605008e0118a58a30f00dc8c35133866244ca103c831040d3ff601a8ffc8f830cc43e04dc38706370a87cc08f21f143461c590d0a3b30e349154fef87163fba7c2c5a51f0932be0498caea05b0e548ec42b585d240b20fbc1f7056942b605b90aca5d314a42ca852ca5cf0e2c53c52e580be0044007801313dd003605b800ca5c72c543f98b129813017c6044f8980223e22970cb85076e2d6296fc8d713154b765008812a5b719e42ff52d988623e7a96bc0fb14314b3e1fa8e1b86fe386a6bec1bd1af94aa633a86be9c5b16dc3bd8e2d1ec949f622b837298c3010c6308e08a4df005c0af520987d629d28bdc0c907060d52520c3e51481445e33f8cce9c770fac4084da5884e41f26b6c32f1ad348244e34d3d8bb63a1a567cc190a492b2e14a8734958f0fd488b4ac393661bca557c23106e52aae00a80ce812b106c6d2405f955635b4565805f1aa6025202fc05f159e1d4471d8ac2887b1d4421e4aab80be2b3c5558853158d2aae04a8bd71406017c5678acb158e216c42f8ac317322aaa550c64b07a90b3e23d8481059e0c2a04dc79b10c602662238848812b35b404a8ac300be2b3c5658ac710b638ec04c87091ad1026602f8acf013602643f5879b1a7902566b68acb191207f43a88099012a355c557926f158e20048bd826f1a162a82937cd6d15961d446ab8aaf0de6130c644809b012a14b4563917b8e1e082c55050d38e1e14b27a3c32f06d13c0e268929a978f079c37a4ab3978e08b2552c44d1a95017e02f8ac6953b20dc16c86fe8d97130c3794097865e3d1a031cdf91075017e02f87f31595017e031805f15563a145618875012e0df41cc83a3074a2a945508a9d065e082c93e8e09181e1bfa04bc099012e12a4255807b88320f7403cce2b106d018e02f8aab013602643bc878300f22b0c56588750fd21fac39e87091aae2aba02fc07b15662b1c02f809b012a018c3c18ac30d962abc30f8709231238c62958abb8976136a365cac700be01e4565878315861de404d80991aae1cf43f487f70fcd01ee3658abb00f62a74710c67b236d385e89086c2974b040450c407b958e1b2c55d867b0bf2017c04d809500f61e0c561889b155e18ac3848abfa31245ec2954a5d85520c2a50ec67f21a527063408077885620e202fcac700be0d7403b498d842e07ea03bc6cb15761fcc03b8acb140227ec4c28c311b5a388443dc38d24dd01de3f98d5b1595017e552805f154201dc10f48678eaa35aa10fc427043d022e64d86fe80f31e0c5618867157d01de03b87831586385c55f4077954a017c5508385084e1b2c55d846d1062026c04c807900ee01ec5658e3125521d4456189c10fce1fa443d8803174a20143848aaf044626343cb87990116283c7ca8d0d1a122adc559866f0c9a3c0c307408b884e297404b8095011628744958df723aa0dac38183390676034c270813111162a7406c88b8a553) (ReplayFast.packedGroup 6 0x2d2c5738ff71302261c61c8cff17ae269c8d086c30d7e034c0db85a91e1a148c6f08afe9fef46dc57390e915922a4c6e390a10986008c29485230082012c2d48aff0d7e0c1c1c592c3135133f62ee8ac91526137c67e8b151fee2d6433890e91c9a17fc4c78d03136630e44d48dc721421afc01187b70de93fde2ee86112002034c7fb4cfd89be17745498a53065e0dfc90f8b7719fa214420c9307261619c433b8b590c22034c9268367165224a4496892b08b224745f1894d261a40fc37e9261264a1e1c7d28e8f16954c2e197930708320dfc2ee8ac91526294c9858b590c22034c9268367165224bc22c89ad261a38149928b4aa617177472685ff0f0a263c4cb8c391262371c728c4cb1ca14c1e2ee81af0c222d643388ea499fb137c2ee87790b461e9c37e930d137e271461c88f31aca2b9c67e867116b203d43084cfd99fa18442ff8b5899fb034c07a860716b110463f9885b16fa217c59d87f90ff61fdc5b7866f108620fc67e86af0d4e1ac49868b650bba10441ba861325c6137c197898315ce30744d28949123638145a5921f16ee2f0c5948a651ade2bfc0db8f0ca43f42e470e4983838a260c6b244118bba034c30684111fef2b9c6b292df1d2d10462ee8ff325c60cbc9268b2917862ddc3bd873f251647c48aa8b4b15fe130c2084cfd8cde1fcc5be8b3b16de2d6471e8b4b1fee034c0d89047131e264c4cb8d031872240446b89a91d2e2b9c90f8cfd24bb06dc361521f86fe0e2c58a8aff06e6012c1198f9b261933f690f80bb1e8604cc57f804119f9487e6df8b58a41b08cc1b94e9781920e3474b4ff78fe62df43378b3b15922a4c529837512d64b8a7c8c1e103c605f4025812e9787017c1498ede92d70dfc19785db210a1fc447689e91b7613b4275892517c6263c20d8423084a411c45c807501c62fac445890f0dfe08143bd925d06a51ee63f991f915922a4c3dc896b1092212c3bc85a50f4619bc98f930d16b206c40d381ad0bb6226c5a58bc31f221fc44788925189635946df8dc721422b9c05d80cb004618ac1a9837d02593e463f9930d035a06c41978331162a2ca4985837518db0e741ed81f9046d2f0e2ed83dd07aa2ca41ef8331167627a447884a5131e312c1d2921f1ba62b9a4b5c7f316de10644b592e3065e2f0c9988c6d1676113c986857d0f42211c3378f9098db4cc4197841915922a4c529837f07be2ca422c930d0f42211c33786af1b762d625e1c7f316de25ac971832f083231b45bb8ff7108e1de417987a1261a062c22881af16760dfc9068b590c22185c31184df15ce03245e18354a41b0dfc1978ac91526294c2ed8dbb0fe223c433c89251262312c70d903f06aa0d94102820d018608ac2644ff7865e106433781b31fee4c342be8f918d5e2d642ed87f1210a226c49884eb1f222d2a7fbc66f065e10645648a9314a63afc2278b2916760dfc6dd8b590d4e2d942ee920c9b77176c75287f109da13ac4988e5098db1fcc5b7896b25c6343c3cd81b31b764c3475f844f18da2cea6ddc66f0fe64cac2ce8b590e661cf444d932898db343c0d9866f0f360cbc236837f08c2021c17587350e7a3acc57f870b1d7a3b0c98e8f1716b22b9c35380c918da2d924b5c4190fe62b245498a5308be113422e8457261a2cec59487a107be4c1c198884716b219bc355859d0bb62d943f888ef127a3fac1e18b7704e21cea3dcc7f323f22dbc5be8dbb0f722c549878ff712d6113422b932e92d71fcc8fc8b6f16fa36ec3dc8b15261e3fdc1ee8d7712d6212442587790f4a4c2c986823703623c3c1ba8b2907324cb2987c39d261e2124425837306ea1e9498bc1b125dd4c3e6bb87f312d62d6420c845f089a115c9868b3b16521e944238dfb0cde2b9c71e93169fef1fcc8fc8b6f16fa36ec3dc8b1515fe4c3c20c844d08ae2cec594838b14ca32947fb530f8fe62bfc1058dbb23f22dbc5be87b9162a35dc4b5884910961de43d2930b261a086411b81b1035a1bfc0fc8375137e0f6c1be891d1d362ca26bbc45d22b125ae99592fb10921e9c98f47b98fe60cbc6bb8b59261e25ac57f82230702082c7598353124224045f182470f721bfa987d32b0fe64c3c98f930d2663114422d932f96760f7c594530f8f4e4c3c4248b29089e4cb61ef8b3a92d71fcc6bb8b5926564cb43d3930f10922ca4227896b16754cb63f9931f261a114422d8b3b12d62ca2995c6af26431e94423531f8fe6212c97c86b126194c3e22c91598f4e21224b5c37f083637ec57386231e2e2d2c26885b712d6137c30786130d4e034c5b285dd249925ae283896312c225ac4d98c0d113a1bcc37e87b908f135de8ac884b108e10643bc82f30f4a4c34228845b16762ca498f83df15ce282c57f8f171696139c26885b71aee1bf28acc5db065e19bc84284ed09d623b43378e3d1696176c5648a5317ae24045f1930f1ba6411c5738beb1e2e1bfc57f838104164564685530f9592294c4c78997187224c47c8841910921de43d387a50dfe4c340c590a117253e461978ac91526294c728809707024c3c57f4dbb8fe62df45bb877b0e7e36ec424884b0cde16943d682ed05e20b9c7c88b592616176c9718e4d2642139c994d31d16954c863f985db07ba0f4c59483df14c22cec57383a509454c7619787ab15ce3c5c9448afe9f23212c3538b65263a)) (q (ReplayFast.packedGroup 6 0x17c008800f0026265278dcbe314223c6a034c3a310ea01a29cec59b097e154a459c0190a9a0a6209dc05f0a9201c432d814f0ca103065db8887018204ec459539b81f60dea2b6c1a90ad94e660d781ab2732185a9c8c1b327214e6617d8654a72f05541ec53958d364c8a9c9c70d25e14e460d58650a71f0c8c7a6538d87ee0c1423c4f339ad622d41978f32a717076c3765389920e35aa90cc6410c76066490c53878f42211a9c2c70d0fd94e0e18a87e8a703212c9bfc6d1094d4df619084aaa6f7017c413905b092d4de602f87e50fc60c842e78497189e20ba9bbca01130a371a9bac1af01714dce39e85a90fc54dc633d889b0bb6283c5068a13130a340c63289ad1b8e36fc2ff880f10262eac269817109da1d7489d536f8fd61f942d4873d2243448435f4abf957e4db602f825f00994dae1d38f42a6d328345cd536788620cdc1b640ed81da01f29b2c7fd0fee1b929b1c39926c306c40d98374a6bf0acc192535d8466352a9adc80104d94d661388722a6af187c17d53559cb23444959535389a23aa29a8c431183d4d3e506883ca69b389c6ae534b8a5e3002150c61f0a2105ce6ae8a03139e300c60089fb12a6397c50089b5140a1d1c94d8d8b0dea1ef43df84cb03d20a842d782cb1f4a2e3c48489572112221c603853b0286030488083ef0d7a05ca9a4c5a118114d1e16083d2a68b1e347545343866e27a29a0c05f0aa215240aa815d00e22eec03f533f9aba27ec6188efca67b31c419b90aea6774acc6889082a6731e3410f533787320dca99ace6d0dfd34b61d28d2ca667017c38485d10c4a42ac37283a507460134998d1890a5612ec6a0532f89a24cb62738ea8a653176c6a853258e121894291531f93f6205a98ec33723614c162b58554a5ff0dfc6c852eb966e2cbc3a892578bb646c6857880e9d1f2c945768aa7160629bc21e4cd784162bb24baca6915d523ee1bf838b15d51cc632a864d02f6057a288c7f30c1e18442ab87f70a22378498388fb0b360bec25f852d0e6221440d78c0925f646ec17582e512ea03c40258f3703f6085c03782c31d1e15524bac05f0c1e12fc2cd86110aae1fec3fb87f323620134856801504ce194410a856b108301ac336473180be1fcc30786110aae14446f087f7260e23ec17d852d097e166c3fd885f01a6137c2fc84110ef221044ba808301fa03d40d487ad009a19442a487310cda0f6c0358329113e3c2c75b92eb13fa280466b8751166d3c2e3a88b2499af24ac45b83f506fe3c2c70d4975a3761e9c176855500da01bc2b584170ca20f4c2b6c0b702bd155e02f884b25fe211a288c4110c1e137c42f8cd71402155c28893050b4625d22abccd7140237dc308860f09be166c25f85570aa615b492b8e8ea6170e1c20d90f29d1f214439a81af05d646ea66bc80f0ea2356c59b49758c2210447b58e8f237603d439e80d319ad144620886110ff61fdc42f84df0fe6203c50089b51bee14443b78e8f12ea46ec2d193250e7627d44f9930a9cb7134472d530b9a161bcc381821904ce134457849759bee18440d78974a4af1de437e51bb80be003c7cc4e8f8f4e21443dcc2eb0e751446288841110be23ec4078a010fee137c3dc84f509e6175c26d852d00be104442f87b90c22034c4da8df719ae400407a80f100963e6440789fb0dfa1de442884592375335e6fb89850822217c98e86fd1c3a1de4428873308324bec59a8d9d161d144620888fb0fe6199430884df1d1e335c279851124ae06bc985525780be01b442f806f0c221fec0f091f92362005407d800f042a495a98ecb3710f62b8a92bc4110ff6217c98e845924ae3024132880f140227ec4da91bb9d6e30742ee91baa63b1044985c8510ef2227a8d8c05f1f323cdc8d880fea3f303c406781328a23144428b857aa3634bec8334cd78bb2335c2bd4e8fa64a165427b84d90af523ee02f86110fee217c20887f31bc24c1c32a864d035202dc0bd8f5b0cda057c2bc88fb1d1e14b427a84f3263e3e62747c85f09be10443dcc7b91ccb355c5a348fb80be3dac98292352362168c0098f368f731d447818b2d172e28046fb8e1d0dfa39945a244118fe6294c5498ac923f22dbc3dc885b0ff22df420888fb169613442db924d16b2183c26f850712c626cc61c8ac31d1e302c85085f70eaa1d4c67ec5df040a2eba47dc7f323f21ee442d841116de1fdc3fc885f16762df467e8b65260e3784291852d11f6166c25f84ff0c224ca432881a9016e4c3401c930b00da01bc0af841726394c2e0d4930d016e15543d38851261611643bb806b02bd4ca63fc86110fe6217c59d885b16de15ac336855500d61ddc98588410f4e1cc4725930d165203f407a83df06624b8c573837f0836412a985c8510e6a06bc175930c91f7137c59d8b6f0caa19347ad817b0cda15e498585a3264a1ccc5ac8b770ef61cfc70e8ea9137e132c61c88faa6174c2c30884f3035202dc986815f263f00e498ec459261f0a3c1e9530b89be2d6427f84ad11f626046068e1d0dfa39945bb48fb8bb601045648a9314a635946df8dc721422b9c065802300962bfc183838b049a23ec6068cff0e0617fc612867d1ff94c1e96186550c9a05ec2b8866ca587164c2b385d6a49b176c7fbc4e70b6e3a3a6f0c4130caa19340bd85750cd933f63f98cfd0c1e2d64338889b236e) (ReplayFast.packedGroup 6 0x52b60d981ab0c9d524e00a9492a957117c22e8010a953527ca53c1f3294b2caca51ce85164952860bb815ea93f07cc594549d83e62c9a6cdcb5b1b362d32a4dc33119d51bee7b58e3b0df62bb20bec12f026205f40675499964a2cdc5b58dfb15c5525e2ed8b54a7534ea457b53e1889a4f82a4ac5db1639514ea2980850826005400c84db00da524e0af8652a923104c3295483a9062e0a9d5cb4d16022de45c28b5b162e139c7b793ab1361523ea45948d941e20e2a45c9b529131bdc7b7948784162be2a41cb75170249d46688f6ea9034354a415453a8a60064a4094858e121362a40d4530032136c20984d900de1c34a405483999620daa40d2350ca619341e8866f0d5652044c6547f970651fc5c05481883208645c190d5274551fe41c8a0f28fb26d4a3dcf6f16e951e61118896a8d32d2ca348b7c9f17516c7c5547796e22d345bc8f7922c63b229a2cf6b16fe2dcc5aa9455268951d65498ac915fe2c54154c32f055151ce5c28b590cf62dbaa38cacd152e2c0421e8b16a8df2dfc5aa867b16d551a65c28b5916ee2dbc78d8f64a8af2dfc44b8b72a8ab139c5a35453a8aa514c00c84c309b6104c26c806f0ade143c387945728d151b65be8b8516b22ddc5b794638e7e1bcca2fccd11b65515e34a86a5246a194c1e882170cde10640fd82190fe6515c5c2889716ed515ea2b9463141a517c7c5946b9b8e2d6a740cb7b1d022dd2a34d2350cd2169aa33cb570cf62db2a32c31d058d516e66886f2a8ab514c00c84c309b6104c26c806d0a3a147c91a801508321934329866f0d4a1a541e69465101a20bc067887f092212342368441026643de87b9455136630e4639945aa8cb19bca2e9460a8c72dfc5608a4b16aa2dac9b88838a8c32df45c2901916ed517e4c0898718622f5c41c8f78a8bb4a6c5bd545b96aa35fc5a950f7a1ee2b8480c8ae8a8b32c1c5888b0f1d922c32a2bcf6b1c6d51564948b1315ca025c5ab54538d565146209864ca89f1024038544d82aa060c1ec544b97260d92a24c5790e65511e2ba84c0a88b01c42a48f3ca88706bc0d483daa8830bbc234543f835202dc081543d89ce176c283896911e11056036806f082950ee105838b049110be43c938a885b10b42178b8ea87308843c886fea86f1a7c34d93f580224fd285ec879217950d62b785750ddd50ce18b9431889212a267ecc0b214217dc67e85eea85f2f04205865f0cb227dc220815b0946129c1cb81dea85b1e743cf91baa857371c2f785dd169d50a626a85270ace1302a13c083010a1eb2695c5d11a55509619f888aa8470cfc60e542181f2185a903c1c3038a481aa0fc945087d3f5609f8fd4a83b1ac43578f88a8370324569541988be1a8c42854178e823b8aa0ace570e7e4592a09c1ad07b60ffc15b8298a8230fac71d940f9fca0f12a06c0f70c3a185464b884708be2fe2a05c0f7072e0de2a04c7a30039501e22e845f002550161198378a8030e6ca0054038d4247a2a00c45f01e60de29ffc5510e6544ce0648b1922662cea6a7c45f1a9d4ff61fa847aa7f711041ea53f9989e20ba9fbc2e50fd14fd60078013135d4fce2d281b305e600429f8d1bb06ed4fbe3f587e3057e0c929f6c55127414fae0bf81dca7d3004c007801113e14f9e45a88a100914f961f290f318c6252a15dc26d04d60aec19453e38f4a21429f0c881108d3e767ce8616a7bf115c428413b8d3204ea9eec79f06321f9a65accb50d894f6e2ed8ea4a7b30b8c193521d8f2a48729ebcebf10921e848dd53d58fba1f4c16353d38ca219340aa854900e1329623c8ca506a54f461cf839d00993cee2038f3aa79f215c64b515d8dde45743724fed89a23fb46e248978f1a225c6cc511d860e4472148c29100214f363ed86e8a7971eb442853c98806100403853c78812101c03853c58a662ee2789c0851e254a9e6c287471c85497e220837285630ac495342ad855a497a10dc3850672086c8ea53c385120f4a927c77d19f1017e02f924e9777017c5dd520f80be483a8f5c05f23d5002602f80089f33017c7cc508b80be422a7c3c05f1f0d3e0602f8f809e7b017c79e401180be0042007c05f001d004e02f80129f3b017c7ce449780be125a76fc05f1dbd3c1602f8f049a8b017c6a24c9d80be32726a3c05f1a8d313e02f8c4e9783017c5e0404d80be0132027c05f009d2fe602f8bf880e3017c0384bbd80be2ef25d0c05f17412efe02f8bbea7831fcc5be8ae716962cec57f862b00d14efe2ef85e117254ef602f83d307aa0a340aa8070a777017c42c8447109220bc1e983d510960bb42d283ff0c8e003c0b04ded873637b29dcc8ad026e22e29dbc2c104294ed61cd8ff2817b0e3405e50df80be004c86f4eb180be1aac3568eb0a763017c9d886b10d5e003a9d9c7471aad4ec602f86b10d5e00447ce89d8a75f2124977837aa75b2dfc2138b36a75730346c753a984462c322eac6e90dda15c42ea513b8d7e09dc89d53a780be2e8439a50e18c1e185c31080fe9e83017c00990e094a3167c2c7c655185e1934237c17b0ad90ffe0d98f4085530e04111820b0dee26c44dd8c0d1752241449286ff0e060d941b48a51048e0d4c1ab858f03360aa42378171116a0ffa9d2c017002a136c0378214a74720ec6fc86fe80c71e0c0318cbca7431ce439982ed052d446e182911aa73f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51b237dc66f083252ec38486faaa83120c2098d41002e54f6a568654a23b53046aa4103802e52b420c86550366210c42286a70d561a5c00994070cda0b942278103030a06043f4812b29823a04387953d16522df45ac85db223954f64078a011d6e26146e392f4aa7726cc632880f29cd52b60bd81ab02bd49065888afb24822cda4c6d47116fd120ea9d8483131a104ca5692910c9a54f439988450b4a004c26c808113b254fe38487b0aa7b0bcc5c4807e9eab3d54007553b89062634a9d5099a132283aa6ecb8329ba2e02a9dc413295a54dca9c8f850c9954e62099502aa6f0bcc39955359bf249d2a82cbdd2a0a1932a99c00f0b3a4a42a98cb77162a3a0c57f4cad870232b2a97c331282154b630b860f0c4642b2a8fcb752a3e2e0291ed23d15d954ae5938b8306062bf2901c48d24054eae30893ab0c1d54a65b58b69161a523457b5527964e0cc41e2552596520bf45c2552396aa5154303552196f22d345bf8b5b09ce176c3bd8e4caa3f2d245b6928f16f554765c18b7516922d5c93a84e71bf236d2a8dcb230e822c92a8ccb790e822dfaa8bcb2f165a3d9459b4deb866237aaa8acb2716ea2d5c19885db1f7a49d2a89c12b06de04caa88c1f31655543e0438460aa171e3441e55059d5612f40405477970a51dc5bf546396462c745909463164952fe5c28b5b169a3ddc99654918d4a51fe009800f1e6d4eae07d90f789ee00fa080c0b70201321650192b3167129663c68b768fbb0fd452c462d8a3615bc2e94483882652449d594a10fee524420993ab0c9a5284421866f101a51fca56898d0832130c3ee94bf08da110424188710922194c0ae8f15190a004c352943f21ee04b428e862c990b1364642851d1e6d52fe32694a1108619bca56887f0d2a54145c147dda922104c9d5864d2942210c337947f295a26343ee886d297e004c32986a507a20f340aa94d109aa1c34a7bc07104260b1aa68cb8316ea2d245ab878d253152fe20984d90a3a194c0ae94af9e6e3212a50d4bf105d4eaea3f9491131a106426194af29ee4eaca28866f29a25284a6254d1a95e53dca28866f082652b420c84c30882542c00986a50d2a5344a36550b8826136438795078ca605743ff803b1431523e4f591ad135d4eae4c6949128fe53dca5783b3082652b4a6b841909861c2438584d909ba004c037864d0d4a169433787f70fd20c942209475291e4eaaa7bd4af29ed5416009800f1342406400d54af882652b42618457173a4544009800f261a13644d087470de626c460690df0e121c3c00d8f41291b088c5d9547fa9220ecc20994ad0832130c04382f30886116417284530ca619341e6866f28fe20bc3f994cf29f619bca69886d0d6e5234069803319c2184c28e84dd0ab22b145c18b7516262ce41979275295e225c7348a0f0f5208a480888b70251533e589837f167152365c1948d125635d4589547fa9ae130c337947f299e53eaa63cb7916fe536c5ad8b4d136230347b2547f8cde1fa43fb947ea923104ca5694d70986531ca83950508ce5244538864d0cde1694a8587f32a1b1064a7d4483891a120c417550b90de532c242882eaa0b104ca569504aa0f104ca5684190986541ca4894d914e21934352869529061c243879509a94e51b2a83c4132a0b2e74a81c65314e3004c0078a7109b554065a68b8529ff3c0c5bf54fd866253ce27393daa99721bc3f454c7a98e1fcc04184130ca6531c32694cb29b219bc17282f329ae106426194f329f72e0c41c8a0f136a35fe5ba8d7f16f553e60bc856ca9e71fa4a76c70d10da5272a65c083089e210c937c82f081e05e493784daa98f104c329864d29da532aa50c70f298d02d605a94a0a997104c329864d29e6020ca6c866f0832130ca7b86fb8e1e532c41c8a0f141a26d463286fb29cd53de20c84c3290553ce04194d90832117435394ef0e1e53caa7acceb127a1fc2a79d4f316522ddc5be8b1515fe2d6419b85db23e153ce09a8f6b1d1e3adca0854f18de645545eb949514064acaa77c4c31d032e045ab85db1d0153b604194d905ca0bcca6b84c30fd21c24a7654e9816e53a485654ed8832210ca4154eb816e0404a74d4a102655316a6294dea9cf2ddc6bf8b7ca9cb3dac40854e3970a2cf47bb94db29c32e2c95954df969a2e147bb8d56a9bb3a145bd54db9ef22e12a6cc4d909ba005c53854d78a3615bc26e54d58ade1fa2a69c50f09761362a67d4cf0e1653445c28b7716fa20e439f945aa9a33dac94a945b10714a565bf8b3d252a3de2a67d475291e358658b8b01167a3ddc6b054cd841e0b1aa65d4b3089252e2a5ec2ef29270a3c0fd545388b2116c008498da926514c00c84c309b6104c26c806d00de147428f864d03660044604828f297a1c3c4c654c98cde531ea5c94c59072530e50789b50de653067b58b770e7e2df2a5ec1b30022114c22c8443051e30243378015297a033c0fd821704ba1c34a608103025e2e0c59c8b5716262b942ed832f1ca55306349865310fe0f3441754bf879a194aa5ed23529771064a4154b996022e145bc8b7f162e3de411189b1181a2ecaa5bc2f3296b0bac39a54938032136c209806d292552ce5808b8516562de459e8b7f060e1dec1f28ee8a96321e43f454af936230c441c8b82a23b1bcc8aa89bb066e22745828b0d15d644745695493a926) (ReplayFast.packedGroup 6 0x143c26d841300da194c2b6896b2b1e253e5c194fb174a20d4a318a0f086237dc4a7957a92d7057c33786ab0d4e52eca2e93a5101a25ac42c8317105e21241ee82f104ca0e8497195ad96ae1eac572496b949e2a3c56292e316ae2dec4b58b38aaf72c3c80c8b10a2d357046a0957b0d32135c328851d0a3645a2abdcce92b5a5704ae1957b0d2a46b420995c58e660bb439c55c39a821a5c5cf84d70c9a194428e851b0a921b9c0d08175297656c403855c1ab5a567c6f055bf8f062c447b48b24a35b003c9868011235a4fd2addc2872b7601faadec2970e69567e6a084db082601b4037959eab7708bc0fd55b996b231cc57355b7841e07eaadac0830f62564aad9c9fd164956c63d382870e6905660ac807cab5b33a4ad6545d82025172ad7cb8b1c7556b66a084c309b6136420994d300da1474329856d0c2635fa080c23306e60dec1cd8100ab3b2144ace864cab573a1458855a99d0a2cda668ccd12afd569e18b84a2ab3b167c75555958e1a1362a9ccb19084e2c0a00ec79b003933a66a0959d19d256543cf879d2a715656aca8ce8ab4b40c41e155a387d60f22ad0c2910e69567e3298f71002a4e82acec4130489564e0a781592b2601c2acdc21f22a156666fc8e58ab2f2cf45978dad166502d632680b50ca556562098732ab27412403e558d96b2357c5a5526f96a62da4a818cb6a4830dd41b9803b046a46ea674d241020633a46a0945109b2147428d84db082601b4329856d035a563443686930dde20bc93781db092a0dd45c18b27162610c4aa2559184162baaac6cd4128a2136428e84db0826194c03692410e1a143c33781032b1a2e0cac78a4f151e2b145938afd16262d5c75b8381086236eaac7c56d0c2556366a084130ca6136c0368f71002a06b42b686130d6e021c71940b5835a02d2674d2412af6130c5c1866f16ea2e047b7878d19d1562e5938b7517022c4c3a3945b1ed156262b68652ab0f10c45895585965210c458a557faafa10c4abf54db96f22e14a6d8b8b1ab9560e28e851b0dc956065948b77162a1e345cd557f9ede2c8aabecf930de555ee6a09450aaf3335c37b44d7a1de135c2ba864caaeb32dc93a8b68aad32ca42108b3aaa771e3472c5483964e2ce42109482aa072c8c2108b34a483040c9208d4124a6502420986ad0d56540a920c4d90a36040c920886324a63ac43d194c986361fa2a5dc00f02bd51767c491bb06f54906261923f97022dd43a38f6f17ae32145934ec5902635747624ba58f061e345b94483942626b49208e051659040e08195692a76517425d84bd00322e94241857509861374a6b87090e1e52ec334923f00d61fcc336957508a65322abac01329ef1a542d354c9a97253046aa94ad137e54c291fc419178201c40aa81870caa48fca6454bb8032116422394bb065619540bd83d1079a53daab9c70909ad48fe229923e974b040cab48ba52a7712f439c94b717120f4432a81b32a752e96241857509ba1474a6b8ba52ad212ec25e8103098651743fa95750cd255cc6bf95790886004c35285a6aaf32f04203846905d6183c32383d8aae7114cab98d7eaaeb55ac6bfd5431afd544e3798bd71366280c4ee87bf16fa35745b954bb88b21aac0094ba5aad212f4081848329762f045d293d5851a1ce25d2d4bb0206120c5e084070cbe19642ba84dd0e1a147c28e94d72ad212ec25e801928ba2e942218ccb00261694109865507a24f525d2d5792af655d42348019002e11540f080cf2a260ec45d2557b88a62e0c5ba8afd16264ce459c54bb820655a425e84bb29ae55e420c84c3297619541e88bb129054f569ea82c727ee1f442d38012a977040cab484bd0976535cabc84c3036652eca5b8b890f3a004aabcc45908b6004c35587a10b4d39065bf8e41170955de5a9867b16d151760d9945caaeb55cc23481af03661852ab9c4550c1e1a94ab8c011292155be353956b17f2211aab6cb59162a025c573556b8d4e183aab4cd410905559ea5b828d2acb1cd439c854f0f61558e1e88654aac306bc8dd555f8e821dec7714f85803254f47c281b30025557632287330b4a1ec2aadcdad163954361f5950caab327f4593553d802e1544a9e555796e22cf44c18ae8aaab196c038528f967e2d445a9928f16a9546e4fe951b101d554e2ed8b58aaa32c9c5ab85db1b8e0cc4462554f93f630c441b8b8288d70214235554d96ee2d2c5ac8f6516f9552e17988468917122c24686ecaa9307ec03f538b90ca4e2aaa3cb59162a3254573554596ae2c4c64a8ae4aa832bf45bd9417167154ee2d280128207040c24195410c8a54dc0d98d4100323e140094a0b87be282aa86c9fd1fca0f0a9fbc2f327ed11ae043846a94172ca458a8b3b16fa282c57f54ada98254eaa2ec08503563aac32a4463a8ba2e02081c4830aea130c20994d329ae350426e80170a3a147ca5681030caa1fccaa281b30cde2f04231801308ce1694a868ccb8642532a231c65917820bcc17295470e2619bc17282eb083255242318c4f058e07f45c18ccb1071552617781b3010e1adc17284190c260dbc13281fd29022e0aaa3c81d0fd155160d98bc10d4e1aac00982eb05ca20ac16381fd0fe61bdcaa1c9b918961bee6e38b568207120c2ba84dd0a3e14746a094d70826106426181032a8206cc37d801329061a543528709223a)) (q (ReplayFast.packedGroup 6 0xf4c14780110d4a1a54a60946d2b5a203a877cfb921dd4aae3859291134226bc4cc950709af51e44f642918a3625ac08184d728c22f74326865127a6056c1e782c105221fdc42542918ad255cc2a782910ad255cc2a7807f2555518628d87f3020625acb178aa109ae0f74261957b28c2006c4f587511b461bcaabdc10312d658bc20990ee9543521428d44d78a3625ac08187f309ae58a432644d789ae040c4b58efb09862a8435394612c1d2a8626b810312d63bec55090efa522523a26bc10312d63bec26b4cdd90b6337226bc51b12d61c2487792910e162664261820b0dee26c4618808100fe135c33782452ae601bc036957c8a37146c4b581032c425894aca85692af558be91a864b2c29589628d896b02063becb12557daafa511470a93f4ac4b146c4b581032c4a58a62b493bcaaf75654325961507b60a34149807103062764abd9532ab2b194c1e78738aaf706c405c54618d5a057491895328a375184aca957b0a3619bc261961b97062dd4b0d8afcac4f2de46d38b84aaf7146c4b5962702061934b11852f05120f4c203840117062dd45c08b390f1a2ffaa30c7130a3625acb138103098651443378fb9048a5184b14882f07a63c3c4fa94930d4a1a545c1887f1a9655ec5ba8b57065e58b62ed8e68ac5325ac08196270a3651447dc865302aa0054388824528c2033c20283cf07ba19bc287851f0a3a19a4389962903c258ac09586a50c260044856822f1e860974a49562b84620dcc12e81faac530054067866f0d2a1a4c008945d045e50fc17a826102fa077409554618cde130ca3095ad29ca0f741e9828f00221a9474055ad940227ec4da8c311ef256765d288348a37589c4b581031d56056cad6851b0e1a43bc5ce80110f460a3c117831905e9146ead6896b1d56056cb1381030e2e146cace86ab2c52502400856299d560554758828f07a6532420b806f09b553263d1886329915676081959cab5b25ac755815502b6589c00a81030e261c4428e851f0a1e55acace866f0d561a5c008828f07a60f74a7791f703c2033ca2e812ba87e04acad68b12ac4f25aca828fb92c4b4a444ec54d18cde1a94a6856238c9a19442b4815500e15886326856909b531e66e0877d18f1587e14481fa9cbb2e947134e438e82390c7934ce79cba339caa6561d909621243558f8d0f59586e105878d2396384a127c24f05e958661058afea75b4eb45884f5390f23d4ab0bc8ab0e45585614a83daac271d1c59a5611a9821bcc5eb89b314062774a728aff16fa2ddc59d877b1b99583e00d89eb13e21d4473e8dc69b4f369c7b7560b8f1a4dc46d65609802208d4a49547d96ea2e04a3e8a011b0956260ad86990c9d524ea498010aa3b2c4c59c84272a3955f63cd9444a8ef48d4040923d8e6657143d8496b92d61fcc91e4c91810e3242a34d47728d23a149a254d396fa2bfc59d8b15282f1e0c10f516ba2d62e12973cb0125ce2cf291ed4d312d61364384870f295225ac26c870f0e12136c03684131a82534c08184c3282e48f4b0794b3ac160bf4747523d873248f2a0bc96b09b21c3c384851d09b601b420994d71a82534c0818e112afa52cca0b9580aafb582491ed58906e93dd650089fb136a37dc618957d173648f2668ccd11ee9583e5958b8516fe2c5c3a883372bea41fc8aa560da5fe2bbab05ceb716522df457f8b152b0a088c3c18b9b070237f2a0bd16b05fa2bb45958b2516322c8c3c194169c2357149338e10a2d72cac5bf8b01167a45ac58b5609900a0e7c8ae54d3a9a61fcc4b55607968a523457854d3820625ac8ed84c309b61364a69806d00de1474384870f2ad6580442f884b1092105435691ef0946129c1d281deac03580457f8b592c0b082cb01c5db1d315806afb8a01130a371c94d8b54986b082c61a8a6498772c6c5908b2518762c72505ca0b1675476e42e91daabff30e46e355fd98e2344472c55fb8f063962760c2231d8157e66ad8b189cbb2d645be8b6f1cba2d2aafbc8132b970facae555f58d26193282cd08320b220d2ac0d5311bf256026cdcb2b16022c5c83f83370446366c476553b964254ec59955f38fbe12a2af8cdc716a5540e41c878d2a0557be7c491bb06f1565e3a087be9eeb3dd4acb8b22abdb0bf459255eb816e00ea4f2c96913c957a60f98b20a0f741ec5954d9b97c6366aaf3c42716315796a338b82abc756fc41a55979b822c92aadd5971cb2556c59052678a9e499aaf0c2872bbf0c4c163429185225522aeec29103f5576e01d803d143d49962a79264abb34b949cf908327e956d604295b50d521942aebd5d50d3256d432855d58a9e1a5432655498e6a4bbcaa487b09d57194432986ab1d550f061e0893712c1574e5718b1128aa35eaae8c7c305561ef2ae7cb5118e62b7a61dc5b709ce371c61d8506ab9b27f458e55cb87ea2c623a7c1790e9d572612a84a0ab8f357c58355c3846a0deaae0c3371d4934e60c18d38ab3f3f3455c558f8946129c1d08ef2a9f72cdc20d8b10a8c70cdc589496b9a8225ac04282451d56152426d4e538bb60cdc7294ce98bb6374a4b5cce912d502ce059803a99d33504209959f0c9925ae6a08ce90206130ca28866f12d61a5c34a86931d56194c9d2c71328ba45a65c194fb2af610c45919019164925ae8b48d4128a219bc674810309861c44389851d0a3e) (ReplayFast.packedGroup 6 0x136475586ad0d4e3dc469d806b02ea334438796011e3b217c25391ef10913346755960f1ee113666738a710cde0a4425e896b0256040c26c8f1d19a21c3ca544cd189861c5494a9501223a3344a62511da98252fc5be4f1d8cde12f400b869329ae3c7428e86531ee205d43fb86ee9e3b530426193cc89b319bc2618d231cc651b477b870f2a022e94ace9345255630ec26c94c5141a0ed44558c029def130ca844e638d4a1aa400947af8b4a1eba691c6950d32004a673cef7052212f43298155048a29c44b5812b0206130c6918e630d561a9c0098f1d0e1e44746734f1d89863c7438a519996962bfc6f98ae6a0a3545c59a4e639a463bdc14884bd0ca605541228a710cde25ac09581030986398c828870f23324a561ce920ca3335404a6094c5275a3a14a5f5051810e1adc8cc84bb002e130c8288f1d89aa01c4b0882851e39414626e8a8900de1ff43ff8613019e105c09983d301fe3e2e17483729cc712f412284c300261a94a34866f0032516c3ff8e629a473bdc14884bd0ca605541228a710cde25ac09581030986348c35586a710be2124009877905ce3e2c387958f07ba339c94785db1c9a139c6d38b449f17006494a4d239dee0a4425e865302aa0914538866f12d604ac08184c329725304828870f07460c5ca8092ab07ba12840db8f8b1a4552fe5bb8b4b2afa2dba691cb6b295a348aa5cc66f0986004c35294b928d31c3ca3454b98032516c1cc8e62a8b7130ca5c84c328a3530cace5295842645a426a87149def0a4425e82450d2a004c4b581030256476c329815514e23bdc94a53cdaa42516cace5295a3b619bc26194c32b3a4a545c24ef78cde130c43b93cd07460c5c77b92aaa79b19bc828c01920a14e961e982e1094541461099050a66f2d1457c8b5315c248fe2ed89a2a0a3130c38a92ab09aa0f748285169a7924146a6a807095430c6c2534a71852212f4538812b0e12005c5504f1b915207cc50789b52af12a8626e806d1ee2194a538c12b0fe604ac38484dd00de0a4425e82451e36194c0aa8a71020645a491f86a500261fdc5509050a47f1c2c35b80870fee51428b4ca7102561c2414884bd12d6091478d94df0e160064a6b83b30cde040c261887522d21a94009831b0ffe1fa43bc92ef06e651d441a948b141d45a6a6f83b30cde1adc043823722d24cdca3a5169a916283c41a94891372312c3c695f09e371aac9e1801294e304ac3f98291025629c425e86990e1253643294a7185221a6434a8013025621cc25e865302aa2a8408191db2b8a1a4c38587090cde130c53886d509ba01bc78d9051882e0f4a78dc8730636076c3f48779297e20d45078985291656e2538c87329ae1ff4377494f906a1e3478d412b852212f4095864c907f2f8c828451f872a57246a5429ba79a1b9a095c291097a006400b81030cde20fc91f8653048a25ac05a8f711a7601ac0ba882f0536536428e851f29da253c35586a710b21c4ca2e812b164e0f7c59c494f8986091432994d929da4e9443f84c30cde536428f851d0cd21c4ca818a710d4a253c8b4839529d54e9633786950d264e92a76c85529d953be2ed8b5680a32c9ca8a805115f948fe14884bd12d6586c353923f29dd58766e98adea47f586c34b86ab0c5a0a4425e8245002625ac41f84c3299248fab0dc291097a25ac33784c329a2040c148883f097a25ac32980171ee205d41228d3b0986562ca4194e2ac1f01b426e54e3a9c62caaac5c66f2bbe562c386949cabbf21e434a84a70636004aac5c717064612841ca958b1705540e18b84a104ae0bd2454d503106920fe14884bd0ca605543fa8245020622a4355801328121c4438984d500e2101c188882f107e093aabec77d251522a614884bd12d619bc26188a929a32e0c80acb7516f61cfc80a48a9852212f432987f512d6091433784ad020655f42ac84d50e2e08fc454840529a2004c16495df149e2a3c5628b7517062d2459c8b6d0f1a225c41a8a0f141a284c4da89ad18161ea413b8205115a23dc44585030459577e34981012a3a2e0a454c2912afa13542ac84bd12d61fd433784ad020618d4417886f10da0f4c1388a4f158a2dd45c18b4916722db43c689c3106a283c5068a13136a22ac4d687a90e5609dc45455ad966a2da474b8ae0aafb0a4425e896b0cde130c26e870d2c3555ee1fa8df4aae72e045ba9507a7662d2280acb7516f64054379550588025352a73c8391e3637049d654d5850a577aa42cb13084e2ce2a3cc23305e951862ed8d5e849f0a1412782c6a8a3004c1928fb895430b84550530f85660f4a877c28507a53ee62cb85a50fd13c6e59a8d09161d2a8614282ed29aa01c24b5c24524ce5714009451b96aa2c448d28ae28523514428d87f3052113665bc8b4516a62da45b98ba51e3633c2148c96b261e0a447dc824507ba146c08190ef15421aac00893c30fee587416084d90e1e085a9e1c85b1d7d2a86987829107ba19bc2618aa12557589c5d28835141e28344da8c6529ca539a877cfb92522130c4d089eb21de1a9c4f89479003653943a09176a1df3ee433792ab21dd4c3e148851b12d6040c3f9930f2a0a4f0cb11530f89863ee4948824528c21aac3539485261e0042a42c9a113d627c4a3c929b003551e6384885b133e21243a384e70ef23aa2a30cfb9048a19bc261948521de))) (q (q (ReplayFast.packedGroup 6 0x158c379544fa77a3ceca27565d92f216ea6efcf051bbd596679d8bc0aca31d8c0819650ac67174430c8ca101fa50b4b2c87650fa658cab2dc5bb0d915966307861109ea13cc07d95a10a1d595e11096558f321bfa82dc5d110f252b43b2905aa95b01c40ec94acaca70a3403856518ec6152432b857aac9f00dc01a87029cdf39bc381564d97824f4ab25c7610cb221b42e8882f28da1b940bf86270ca219340d08549189e0772958c5490af50c0618092b09c1f130c7078102ac93001410e84ef0e05591e269875b0de525160e186c88bf71624905443b8b1a00dc0cf8075117225144ae843b0bf613bc47684b507761caa2fdc58d0bf612dc277564590f2590e0ed8d2aac831014417563f8c4e58f60d0963b82ea0772b1cc5d10c321b92b1bc66f200158d619789e8ac674e0c37250078f2e401ab18c20b254158a66328d5c813f36646da821909be0dcc1bd83b1023a027ab13c0fb09e600fab12c5cf00e1588e3c68b22ac4316dc5a6561f8d321942b0dc52f0e4158464e78a10aa7722a472c953b0cf62cbab07c0ef007558065588a7b0d21577e2c1858d13be37dc6da5565944a577c11a95648a33185c28c8610abe3054c32845bd912625fc2de4e799276283c1e1883704e239e2aefc1f9144957261f58331078516f6284850b0ac216f2607cc0f06a9562e9e493faab034f24329872f07b155f641c88350f064eb2abccba5106d55de200955585720f4aa99cb9720a15216a428b82aa43055420b4f239e46356aa8bd53317b954563559386aa271e843f4550988aa114c0084c7f986231fc93a9576aa070f6c17a815b002153b6a5b81b321bd53ae2a884c10e66168c91e54dba46a0a540fd854f0e6a0bc43d84d139a2620daa6cc96f121d535e26f94d59bee093aa68c4f309815316328864d02aa151403854c389be3872a5fc37d06e552e60ae8bdd22da0f5432a9383030e15ac336547ba2da51eaa56d38328d9521e2008f0f2c3d520e372849d0dcd51ee00483d4a8db1bac29086e8a8d32e54040545b8bb6204c7918d5ea1bf003c86f5457a7064f4aa28d4b71e3d4f3621b88b4a707195caaa53458c3a10ba955d4b723dd4a5617d8616a3df1e7c5e1519d802646ec8ce4aa188862a82186c8b512260c32811c54b0025210603788409eeb222c4854c6187020cbc1118c609bbf416c0384a99a4462dda316c2c1082d0a4632a815d05120a1401f84f70255093e6da8b748257004c0ad8654820718b43f9812b052218b40818e73025615d4148824f2046137428e860f09865542127c413025615d426d82910c5a19545e094d72046040c20393d502b62a6438986690b4e004c188824e953304ac2ba829109ba147481184c30e1a183c54c42a9951e2b141548afc9533550c37dcddf15f918b614881030df618b48ed8de08c5b2a64095857509ba1bec387862d09b6006400b851d29ae104c14881030986378432a865b0ada057c0428083034248f411b86ed100a21dca6d83792b022e947ba8ec4953304ac2ba86fb0c5a136ca6b841320460a4408184c31bc2195432d815b00e24f5433485a700260a1433494c129b652b45d289bf0dfe086417a82f72a251bee095857509b6005c26e851d29ae104c14884c31bc2195432d8a990df6057c0d086ed10c2118a54cc12b0aea136c1488de10cb6104c32a801709ba1474a6b902309861bec0af860f010a068437691ef153248f28f7ce8129b621e4a4146fba3de04ac2ba84130522378432d807127aa1bea932c3f5167147be09585750522137428e90230c1d42ee7bd907a9ee342ec0384f1d95e6381c5844f1b90262e0277bcc970db255aa755c6dd094d2fc66ad8b3494e3527ca8895f71a22556a287c03f00761852109d3c9051a3bec109832127920b1a148c2910256191c2ba810314e22fc434986a70d4a1aa4755851d0a1e1c3c30991bb1dee1fcca544ef79dee2e245e04ef78cda061c1ea4eab8256392e2ba84dc9a772bec588822328ad348e9e483d697e30a443f98bf099cf176c4624bf197e2040c14891db14e204ac3238575098619b40358181030e13743878f1d07aa58025f8c2910fe62fc2668d4871d312fc65388291025615d40818bf11922136c26e866d00321c3c035955d0532392c77b4bf194e204ac322866f0986350469195c528a2536a538c291025615d4316c70909b9136658d8af1160e3b0459644bd96de2c848968b32852312f453886a70522130c33794d0852312f431681030256191c26c8bc1052229c47318b89062a196432f84bb0cde15d426184dd0a3a1c345f88f1b17052fc64378c4f094e128c7c781190c252e262038bf094e304ac26c8bc10c8e040c538462d8256136432c8bc105221aac35688550c5a004c3d1938294e3130c8b6955085530aa458944d98986118c095857509b219b40c38181097a0a443238103098629c435386a929b60f54ac5948294e312f437dc4c31702550ca3d44d989861a4c26c84bd1d01136609585750cb601c436886cd0d9e0a4469184bd0206130c18a87e90ef2136434b86990cde2e04a6d8835141a3194762881307ba577a26cc12b0aea196c0388647020645b225ec291025619142618b8924ca57143bc8e6300261ab43378b83106a283c4c286fa85233504095c291097a04ac3f9864d14e20a4425e896b0256005c08184c319ce) (ReplayFast.packedGroup 6 0x56beab18b27053a1c345a484d1151e293c38c863506620f7cac083c312960a0400095ae999719645e0865d0ec2332aad7c3df1bd611f40e18146ab0326cc4f490a50ded558e18f87610442101c89d554f826a37aa665cccb24f2174aa4ec331164150be59f867b168541c662783951a511f563ea90712b5e2e02824d33f16893cf63b2883510723da43bc8419162641241ca8a8113b2154479e4ddf906a20e48418f690ef2106459c8ddf1625142e049808d1562139c28550718e321f54028870d0c6a293c5478ac516922e0426889c327da263c506883510721de4a178b27086a59ac6ab89fd0eba28048388985019617da6efc39506461c348bb88790952128c0ec81d303b601c46ef804f0582172413282331f1150be20c8b811692355ca30873d16ae59e49ff53ed89a226cc6328c0b2c8e450c79a82051ad622b44b690110a7e27a419a888b09c212e299dc3490be545de2e796508fab01443868b490faa45da1f7c3ef0f5145de5ba93b3170141c66b58fdd116a1e64aa747d5970201443868b4909a21f5483891430eba45da838ca4f151e2b1459383312ab228044da898511de472460585e10bbe081444588ad0196414a3eacb8100a21c345a48ac5151e293c3378a9d16da4cec3e987d50eca41c4782533ba676515a54ec4d10cfe1a04b358d57153a1d745008cfd936a261467e4a9da2863cd46b588b50f324dd44df8a0d15394dd626889b3187233f299dc22100a21c345a484d1158a2a3c527829d063e44ec2008b391ab628044da8985239233f2942c5f70bde032c6c6513b851a4a8c14589d8a0e34e0c37581750ca13c6e93c8f1b0021416e319860e9e9300649f64f1b8f3e5682643c9fd16412ebe0af86508517083c14582c6945b0e840ed84aa8f8f2c6c6388b2c878f152491a42a9a9724dd400742218aa249e4955812a813f055432a405195fa014439e809f0ec22dd43c68221106a44545074221813e01443b68bc1193a1d8438b866f0442081e0aa8650813f2e04516809f164e2e0402887c70e7a1c5c3b28f050ec6081c0f98b2726762ce457e938303b243f43138ae507d64a12103c16515fa19bc5938b81158a2a3c5278501040e2db433d867f0d0259ac6a98fdd078d081e337905b2c662ce204fcb81145a01443da87651e0a1d8c38b8afd1702027c0b2873d158a2a3c5278501040e2db4407966b1aa628044fd8a05176e37dc61889ad12f6595c6678f1a840f2bf49c194570d2656041058b81167259a49329063175d027e0b2873d158a2a3c527866f28ae2db433f8681101e59ac6a98a01176e37dcb2b8b8e80a31c5c3fa8207013e088457e8b27190e2ce443781f300a2186476542218cde2c9c57e8221167221bc0f980510cb258e2110cb750f1a396450788b714c9027e1038b750f1a1fd40818afd0e2e0aa444b88350442088c5078a13162626d46fb89ad049e027c4378405105e2f04190942e813f362c5628a8f149e14043da8b39013e2db43d48d6d84ee1afc5db8581042725ecb36409f8ba2084c34c86952cde027a154c20716ea1fd457e87170cde0aa44378405105e2f0432c83212bca50bc28c8b1301a63a0c1c082231ad90aa6337820716ea1e343fa8afd158a2a3c52787171672087c589820b20c6084c5b695e50a32034c07b8ae501923a5c46788d3119a26cc48e8be318621bec7048a35049e50e493a84cb066a41c2109c65910da1744375882f0dca05fc313865102b60772103c7170fea040cb3082a910de313c417927917821964103821285531c5c3fa8f4915fa2ce41548c87164d0aa638b87f51e92040cb30880d0a021ed41d9913b293a2db4154944f0366114c93c90dea93b1a6434a967aa2771fd438b81032cc20ecc7a4880d0a021ed4b258b6d0552558ca2742a995fa2ce45628a4f162652141548223065e087c83e84d30f2e24a4497891d135a3fbc89d4f498cde592caf28f4902065984a4e886f189e20bc0f98bc10427084c593549d8cde592caf2810329a25274b3fd64d080e0a3495189d91df64124ab183d902b6490a516ca2d2b5f4cfc5ba4a2d97022dd43a38afd2cfe28b459395af1a1528b657e8b752d060eccb148b75158a2a3c4df8a0d049e50e493a858d14595a0e7419681ac5226fab3fcb8116ea59f63a38ac6a7ff3e049ff89d8aac7115422990df0a9e1e74ab18736acf74aac86f567982ba52e463583db0d520a4c0074f1b971e16ec92c86c4975f2e045628a8f149e2d5c2ed8f1b244622dc8e5914f11de0d6c2658335175d59de91a8efb0a924f22109d67104253c6eb238b8b1e3536f602e8bb712fe36f2b3ac7972ce713b437e4dbd971e16ec6de5649936a26b4b2f512984320dca1e3c3c70f32326cb2b43c7971e22e44ae83c69aa723741f7c75d1aa50f1e4848719176e059489483ef0cda28044fd86511bee24dc09a964905020f1ab38c443088a437a7a4c79d0b8e13d47a4566f88a6437ab36cb8f0b7606f4362566b8eb6354cb23566991ba2e2c8ca5633964e0f943378719158a2a3c5278635102657f450089fb0b221e644da892b2c8e3b04589963316ae1a3c2ed8b8f183a255c19f833d0a7e221c8c384cb11d553462a894d0ab030554ac05667a7924ef2b32c33f230d3d060078f40acc7160437e56618ec215242e6865d0af5597e36186bf24b222d44bc85bb09a6)) (q (ReplayFast.packedGroup 6 0x2c4c26f911f173505de3b38ba10cbe0754099813102ee48da05ac405189e10342a48653016a15b40975239842a099418b848f0f62513cade523798d6175c3298651082648e289ec57b0b7e48f2411c3a10096196443881db0c4e34bca36913d0d2a1a6493b943323751b4e02887110da62a3c5628b7b16722dd439f882316da48dc310946716ae4054ace85db141e284c73489b5135a0cd437a93f984ee008a91bc82300a22dec3698b750e7e2e94388871300965a4477e92750cde57948009484904701445bd86d316ea1cfc59c8ba50e221c4c025967b0cb2189cb488e591dfa49d4593866f0832521491b839b27f20f4c9e385cb2b2a208c081857b2d0614929fcc27113e627d46018265139a08646fb8d988da759ec0288713047e1c4438c8b7b16721b4c1ee84b7177e3f6225bc783151e293c5938421066239645078a0d116e37dc4778939197a32fc25b9527078602bc0f682d3111e23e4487822d2016386a7ecc103278e19742a483c725624a4428a84c113b11b4e0288b7b0f062ce45628a8f2cf61b4c43f83110e7a2e840b2865f13962c9c1988e59141e26d447786f527f21bca188c05116f61e0c59c8a8f149e1c64b3d8713020620bc5e0865f2d160a7418894eb164e0a2c21083df06623964b4489d9141a37dc477809d127232f465f84b7078607b41698fd88da701445bd87830e221c4c025967b0cb2189c369873d17421da4b4a8b271cb25a465078a11136a37dc72f9690ad2b05549e986950d32437c14983d88da759ec32c805116f61c44081882f2cfe53acaea95d721be514459383312d1226d46fb88ef197e2b3c2ed84df0da63d145ab5693ad122c924e5c15513964e5ab48c7bd0b522b3ab47cc312af92b3e3c18e0f159d5a363c186f5136226cc60689dd0dfa3bac3de43118ed227cc18893a70e72167c3d8568b97821da432e9567289d5a2621083df066239e2b43cb272d0b2e6c58956838a82151427f567f8b964ac2b15d62b0dcd59ee02894dcacdf3a145b5566d8c1e13cc1ca966195022abca47565b8b521ef2b28c9f504c9592e1609450abf72df459d95fb165158ce372962b8a2a183aad7d24314d9565632b85cb0dc9558e5aa8e8516b101460288b82aa3b1014221958f07a9508e6b590112846220aa62cd6b176e22d44bd81bd2cb5528614683d8a9031bdc6198e1aa7ff19bc34981d916ae129c2ed8419183d40f60d9903ca7f317840115177865e082c1c08e83214b01844df50718662307a82dd39702aa403e17583d49f1f0cc460e4ddf8a5e377a79ec52f0c9d2e263b09279171220bc32982452b2a571420694ba9bbf1c8460dcbfb13612e263b0854927f1278e3b6840b105d1f5600989e283cf4f2422184a680c326cc48e900f13d101460308b7500a21c345a484d10faa19bc77e8897141e26d44c28d8b18161bcc0f3874b158a2a3c52792848fab014438687d500c22e245a484d116ea2b145478a4f1836377c5078a0d136a362c379874b26e9377e593878d1cb249d45cd8b3908320d44589806d072a19442b683749837014438687d500c22e245a484d116ea2b145478a4f1836377c77e8897141e26d44c28d8b18161bcc0f3874b2509377e5a48b8909a22dd45628a8f149e5794328864d05f63cf4a40820d1bbd3cf620c8f3d290a21bc20283232b1d3cf69da905a98371f545ee806100a21c344368207193a1944417815b079e0f342028407278e53142e789d90dd61b94b1581dd0c3a54725c4cb7516922b145478a4f0cba2f0432c829d1bbe106479e8351164e306c32386a50d522e2486f4f3da8ce226c5ab4ddfa4ea283c50689b51b164dd260dc65d278e2f0418f86590832306ca42886f2b1e51ea60dd3b522da0f4c31986490522183a4eacefd168902968b38d7280c31f5440680510e1a1ed438c80a51692018460d8b271e7a377c5078a13135a26d42688c0b0de60abc5478a4f0662081447790110bb627545ab875f0d263fe45b64ddf98362c9c3b090831ed220e46ef8b39162610644378323072a4d844178fb909521adc7f9840d1f1d306e3b0810320e2306c2a492b125221f6c3e794a127fd306e3b093c7277a49e4a76406180a21c345a480a50faa42945938f3d00c2283c5068d03127251845ab86510c9a04d417d8c1b10de2ce42108dea80c34ab4593876121063da441a883916722c4c3bc841910de0c8c1ca8aaf09520dcc93c87350ca227640d080609e7b13445628a4f0e3220343da8bc10cbe196444d829d16da2d5c79e8a0f141a284c4c28ac3135a17dc7fc86c302da401279ed0831e7a2ce2852d5632c9941c65e0864527a9332e9e3882e814b1f543b0866f014a519c5ab865910da45dc2ed92ad105e0f746278b392cfe2c9c198842111de39e2052c7d50cde1d84028870d014a4ab4328864d0a920bec60d87cd2b263c6c4ec80b70c2d306e32685490ca24ab43b0882f189e05e430b967f0ad902963868b490cde13445478a4f0c6a19745e0865916da1a04ab18b27199602941a8c419084210c459c90711625029641b8a0f141a26d44c28df712721bdc2fb85ef0dfe02943f785df03ce22341a880cb11be306a665c66f17821c345a4865916da1a0433f829d09a22b145478a4f047e1ed43bc88330f3222bc03a8b8f11be243c48c830b19962ce4ad7893b136a261437b90a50bdd) (ReplayFast.packedGroup 6 0x26046188c0d183a20dc1278cbd06660cd44fc4ab380a21c44389823f2cf602d45bd809d0206081c5b68b750e7e2b9428087711671272e05e8fd890473bf428f8a0c8ee307141c68783158a2a3c064851f119e269c4df89dd141a3a5c08a86c3197a1efc830819d00920b343b8451f871a26cc61c891d15861bd46b290a1004612363f7903e840f2dd439f8783151e293c32c820710e220bc62784050b9615ec593852f0662492c4e689cf115626d4477904d1422277437a85e1229220d441b87bd040a221c657420795ca03243c18b39071a081c593833107be426472c4207967219645ba8783091a1a4c103825c891b2b94064865916ea1cfc5628a8f149e0c465ab85db259222141f984cb0622176c44b8c791cd21eac1668333066a2aca188c3f30bb60e345ba8783158a293c337868f0c9a14bc92589cd13a6261445b8df7229e22748f280bd049e489c65e425d8e7e57d434986190a5e1944925815b115607744ee965b0dcd02760288b7b016a2b94b3d8713047e208c5b6809d17421da432f825d00be059439e8783158a2a3c1888b272056177c2f08bab136230c441a866f255a2b145478a4f0cde19fc340864d0ca2153c0a7815321be276416481e517210c4606481650e7a2b145478a4f0c6a05549e993fb0cde2c4c1888b570bb622146e99237131d0c4663586532ce2475a12ec71916f62ce412e944f164d09765d0865f159d02761888103104601445bd87832cf61c4c04e848d164e519c02887132cf6208c0818311013a12345938b7b0f062b1454780b50e2253444e5825d00da059420695b50a3e19bc6ee88350bc2283c4da8bab8dea008c379448d9756154424649cb80a22dec3aa8753013a0c44236810310461e0c5628a4f016a59ec38885010e2608fc2fc94d1091a2c9c12e806d02ca1034ada805d1162147c4af891924ce19bc86f8ddd106a0b242ef8a0f14220c246fb8e5f197e1f0c2c084ee84bb59ec028825d1d16313a12ec0510e22040ca6887131c22499c2a495b500e2077c28f90df063a53b4af0825d094112365d585490919027605a8ae510460c44081805116f61e0cb3d87110e2619745e0865f1396447c627831d01a22c9c145946706622b1454794d11fc22764589809d07062e6c5078a0d116e01845618fd99ae2008a188c8230e3201445bd967b0e2608fc388887f16720c441ee8fd9096d272e05a8ae51046040c0288b7b0f0659ec38887130cba2f0432f80d11396313c18e911f05162c9c8e98b131fc2519ea338b5729af176c6ee4fe1a9a23f844ec51d3866203241c18b9b141e261445b91d29fc303ec28c86470171272e411871900a22decb3d8713047e21fc59c83112d160f7425b482380a22dec05a967b0e2608fc388882317421da4a6b8b57174205943b487670e7a19643c18ae5158a2a3c52785db25922ce4438840d295a272c3378fe0a59303242ed888509a61e0c964898f137e277495e8cbd0f7e0b341828d6b2cea22d2a6bc7190d261864b268d49164e2ce4a27c3df096d208eb3d865900a22dec3c180b50e261c44081967f10462d5c2ed94eb24ce575c86f94b7289e2c9c7d78ddd141a19bc5cd865102022c4a91cc957195d2efe3499632959f2efc4e5482382062b3c411522785b2461a246d267189e4ef4222848c9d975a4c59b4e8b8a92384228fd2670ca2146477990ad237652dc28f448d989e20bc9de9451091a3024ab380112a2e00e491c4acf90e259fc30c882f278e3b2a411c10329a259fc34986192bae1944b1d962a8da70a3495140b5acf60144388871300961b4c1d0882316f61e0c05a8b750e7e3a2c33795e50c42489c8009691162649d45cd8419164e1014a19864d0a5e4b0c92589cd136a37dc56754339782208418e84a29d171cfcace889718f2283c10c82f71d15489e913810300a22dec05a8b750e7e1e0c38987112cf61b4c411804b0c425a4477e866f0c9a14bc961924b0a4a535c4e6522780a22dec05a8b750e7e1c4c388967b0da6208c1d0804b0cba2f04627831d244e519cace8897141e0864745c9b51d160992913c1030e7e1e0c02586212d225a3477e81fd0cde0b1c132900102ef0ba40fc823c816b01445bd8783158a2a3c52787130e2259ec369882316da18d405a946716ae05dc39e87671742059432f81d50bb639346ee84eb09da2c9c0aa92272b1602ec5898885246e263c4df904717d632f291bc4d3065e176c6ee89b30dea0834011889101c602c446f83b70292340c0cb913b941e20ea0bbcb5700a21c4c388967b1046519c5bd87830096040c0bb85210bb637745938405223e4ac45d593bd0a9e59c288fc40517820c74a75913a82ef2d5ca338b7b0f0605dc2ed8e4d09be14949618bab1fc32c9c6eecfaf1fc12eae948923529d627620bbcb5728ce2dec3c18b6d0cba2f042ed8e4d09be14942d492c30bae2eac2cc89a70e6e3ebc1468b26816b014438987112cf61b4c41183a1009618840bb80510e2218845bd87132cf61b4c41183a10096040c88f80b5246e26c47088c0d2586377465f523780a21c4c388967b0da6208c081911f29a218845bd87830742012c70892672586152456795b517c6437c5089451296e2c9c7f99684a23f53443108b7b0f060e84025865d1782313c18e828b2276276459380f1025e04c478a81cf18d6003c2eb902d0a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x5a7e17f87871dd15a76a4b8f8ea1334264579569b9c122b5ab4cc59f0aa95a5e59b8b111d822beab4ad1e90cb2215c326859f264e212aa87c57f04f610ee21d83089b7329446dc4e7b810a543a6dcc5191b72188473d80fead2711744285691977e3bd2b45c45f10a1057e04280170a96057c32a505788f211ec165818d20ad305660a8146ad133594569568790b2211ab42c3df166d5a0e2d1859f09820202b3fc8651a6159ee30e80feacb721948df413ba70604ec3264a518b462942b19d51b2a9958ae05b8e7b0caa15ac32855e18a5e3dcaab5c4f52ad54f869f0885093cf0bcc228939f27d2279c8a855d7ab16212a5e3c84b05e62f1aadec54f14d9562e1798bbf0a322fe452891baa9db06940d78130a9ab203c4098f0b0ea20f9459b51af801e00448d754c5a92e4d0c58854498a9251226dcc5192ad615b42798db8a97706ac428546d889e11449865467863a1282a27cf0b101d50ce5948b59162a279e2ed89e6a847359c5ac53d7a46e21228c2c22313d2461294ac45d24a54a265f28d8ea44f116ca5c807c8fa706840ba94ba848715ac32a4201816a090c10087d31d62475e22c94089f67191c8b647d390aa212c22c845b244d080605a82430fa63ac47d98b7505921a9c34b866f170258a44d3898f0e8e2db45ab8ac5149e176c6ae889b208e17fc36191b114022d24054818f136a1c348c392a104022bf27d9d2ab1e0a055491847d3816a494c05a824308b2116c86f9515016a090c22c845b21be2e043e9927916ea1d1c6ae8d5714022d244da870d1a162bf2121c0b5048621547d991d72a2a3ac486f845124a53ece05a82431f66494ca048eb09f67090c05a8855246e2c4c20c8fe1299e39465ab85db164e0cdc4f489bf131e24a45628a8f149e55446128e5092d721544b54243816a090c4319295016a090c4318f5188a2113c913497b866e0fac94447cd9e0a49e2121cb81164e02d459c82430d2e21847d98b570bb6494c91b933d1625090e5b68b2717022ce41f28a8f149e1ed405a8813140227ec50289b5130a340c6fb89ad2c8e090c7f08b571b8e176c6df84d10996307461280a3067a0cdc4438b1312f648dc7a8424397022c9c59c83e516da204c50089b52c8e28144d68df71a0626144fd8a8f149e1ed43e682431dea2d5c6e385db1b7e13442658c1d184a028c19e888712f63d462dd92530cde1afa121c7cd0fa62e045938b3907ca2db44098a01136a591c503889d140a26b46fb892b158a2a3c52787b508324b245a4870d15fa3b0446e8b1308be117486f857d1ea22dd4a1c92a1298a070c12152c9902628044da964713f624dc4c284d11816355c2f785f70eba1fbc2ef83c5078605a40f49422a52b494c75892678f46212291ccec1162548de22f845d244f545486f51e588ba437a8ebc44f281146ae3d191aa8a17142c55651d388ae4f5c9d74fe18d4e3f8441685192a2a494c3d19560a23f2cfc84cc5db1f1d405658e8b1b292a357a7f0c6a7105a545492987a3177e4672657d515195d3f664db8cf09f671a5c64b882d177e55bca8a87a30c324672745c7a319ef11744244caf908e494c3d18bc788be4c325dfc6a7035e06ac32a851925292b3e0ec86ea95670e8425449f988b23e0403f496b8f36211a4a8c55112d520b6353884690471144356884c8ee303c401d45fd966631c459045218d4e188428780f10a3111965f18e5f0f0e1bfc16687be85b31d4c16c8d6a8623148409942d9946a0d5c808824f8de217ca0e3c1c7208d081e061802282071d4c94240b580a22e0a04ec18f03910146b3d80510e221404389823f016a2dec572809d16ea040c103824f05b211b45e342d980a21c4c38885012cf62dec05a8ae5013a040c103824f16ea2ce439f8ac5151e0b64411424f96da2dd439f8783151e293c11f8bc10ee20a7459c80c9159e19fc33d89f90bbe17841888a0f136a37dc37a824f040a3ecc277431197820ae415f8821105a20dc20c94332b1e0e541eb9686840f01445bd809d16ea1cfc3c18713047e18d4103846d0622405444b8efd18f2134c5078a0d14220b344da88ab1cbe1ea492587bd061215fc21dd20b12de2462188d67b040e21c405a8ae5019219640288b7b013a2dd439f8783151e1c4431a866f2bbe51b40db831116ae176c44284d3087627344ef8a0f2496300c3df87bd106e482c1659238887726d44688df711de1bd412783410bfa043a188c6590c322efa103c0b515ca0324b3d865900a20274081846516f62dd439f8783158a2a3c5278713047e1c4459c8207062109764a89274840f2ce4afa825d0a5e2c9c67b924a820701445bd809d16ea02d4572967b0e221404389823f0206081c5b68ab308da10ec5e3c73f151e293c16c88971dfa31e450782cd136a26143d48bc70612423c48a42d98e7e1e0c5478a4f0cde1934297924b139a273c45589b5130a37dc50889dd0dea32f441b87bd040a0b648478cae887711b45ba8a8f149e08fc32e8bc1189e0a7418e80c9159e19ec21d4acf8e7e225c77e8c79141e0b3418489b5130a244c5e390111ac910ee5ba873f0f062b14527867f0d0227e456786f513622f5c6188c0d17f620dc1278cbd277e0b6421d4acf8bbe2dd43c18a8f149e07f410282c7211209c44ad8c0309de53544e649f996ea1cfc3c18ac5151e293c44285f10996) (ReplayFast.packedGroup 6 0x13447b789b1181a3c746cc8399225110ee21d8e731b362bc45a28b1b0bb60cc43a391529d4f26c46854d9b8732139c2ed8cd19fae44a48c7443b9fc2366c21d908f2b0a33c44df89b309a255fa1dcc46f015e1c2494086bb0e1618d420c922b0afa33443bc83b916b62c745798b3f16b22d4c3a384d11ede45d44d8893b141e303441e96572c020664a4d43b9815e1c24385846f250248ac668877908324c6c05787090e163a9c5788b4516361d1c2ed963113622f5c5fd8c1d14061c8c1dc8816a45748ac59f8b5916a63ccc3a384d10de626c46068f1d0892112c9f452818c363284929c60f05f60802915c4191fc21124225939f261a00440078013133e268419885db09a21d1c8aa4fe18bf2366c21d8fe1211f2bc45a28b1b160e176c9408e829fc3326c678443b995e588c3c685db09ce2be421d8b0e99a311bc05787090b9233447f08b3f16b22d4c3a384d122ea27345a987471e664d4c26f934b0b4d3f8630d8ca10c1e166c1004f3396b61e345a94cd188de02bc3848cd11ce72ca45c28b4b14b239cc6784cd1815e10643848cd11d4e2d145a688372c522832753ccf1137e2f8c4d98a11106e13447bc4e738bb636e67d789be99a302bc38587090bb632bc26893b319a132be5a2878d1699274e32b85410c9911be057885b108e1e8c42584192a2a3f8438587091ce6274c657846f08be52aca03939f001e0f944cf802f12e6251c96449d38ef236e44e987ef1ca22c8c5948b1b0e8e3542739c45128da4fa4008800f0026267c4d087472651394619b8b15160e3e4c9974db98ef22cfc5ac8f1d2456134475349d38bb623b43f88be3126233c426c49498f4a4f82411c3370bb623b43f8915517c6134c26586fd0dfe33cc276822b17d603045c742a7908e0a9c425471397de437a237cd31252a494ca8a845f25c9118ea13882288770cdc8c242a794a24c9a100c64d08de19520f4c0dd07120da20acc331243d02be100871302b207a4231820116f607a45ba873f164e056423680af0ef21c4c11f8711016a18d442c8e492bae2c4c5ab83370bb63074477921f11da45544d889db139a13b423284d30dea1efc7b982a7087507a60ac80af016a1e943d390df08a207a4238c859109507a61008b81164e02bc05a87a50f4e437c0ac87790e2208045bd8751101e280c72f8a01136a32243de892b130a02d4228818b158a2a3c5278331040a07a4865851901ea2db406980fd15ca16bc5898383211e10b41b341e98ea2203c5008df714062b145278b572362119437e85e7230d056605a820102b218d45bd8b27167207a4b4a8b6d16ea1cfc0578779151e293c4a486510c9a04d4297859f1ee61eb44e689d311560b244da88b7127a277437a87bf0f7a0a9c6f5841f08e241047d249498c6a08045bd8b27167205640f4865f0cba02d4b4a80af284e1de43888949162636e4a67841b1ca12526198863504022dec5b68b750e7e1c445478a4f12922d5c8218d7f0bb6273426584d3243e23c47b98c0309da312c905827d21423eaa4a4cac5151e146406980f715ca147c290c8cf1d2d0566a3e87f5015e02d43d387a521be062c59c82010e262c9c5bd8ac5151e293c198941116ae05645e0829d0bb6410c47887f113d245544ef8e7311e6249449889bf09a62c4ca679041184a3cca0accb3907be0cc43d387a521be062c3bc8ac5151e293c328864d272205640a781a90a92079495280711626533c14e841b129214848c38ea90dfa132c26989bf1116247482088ac82b34ab40ac8650a8fb1fd405780b50f4e1e9486f8b3904021c4c5938331282251f43289391026a06a49528b132086106c49d8deaa8fb2ce405780b50f4e1e9486f87f5282208045bd8b57164e0f7c19887550e321de431a8e731626533c82185db13d2106c7fa893b129a26fc6f583c30a42032c679905692930bfc11584790dfe30344a44e738f4e1e9486f845f1ce5504605782010e222c9c05a958b0a3203d49e780fd15ca2db45898e43883637ea057c2010e2602d40578e432d0e118e5c0846d16ea2c9c11f86352c5227745bd8b750ef61cfc3df87bd1702118c72385611402280c4da89cf19123dcc60182a72a1d3cf619887f111da24f44e78deb1ee604d479e516f8be23a7606582069c8702d41008b2716f602bc59c8e9d16ea1cfc72186510c9a04d42978f7313a624f46f54e438c6a08045bd8b27015e2ce4b5081e996ea1cfc3bd8ac5151e293c5c092b307ca3ba4501947d1c865a7c1828e5f139e09f43de8f730ac212c42bf920b12ee01744498007083e04dc19a9410815f02d4057968703d1148607180c322dd07a605a96a3173e02bc3288b39164e08048f481e91626106c19b8135255a2db43888ac5151e533c1ef8dfb15ca5a94b4885190a425684069856d0e7a0d9c0b289291366247437986f5040e0d52b52d0432d1724ec1e25543aa862eaa0f4d68b03d15a8e05796a1816a506640e8846a81f12cca3188ee815f08045bd8b810ea22c9c05a8851015e2e7c32884b3026a06ac58991e521be113c59c40af90a22dec5c08751164e1c64a24880f08c656f45008a0313f612cc4da8937191211940578b3927c3113c22890de815f0f9405751e5866e0f94959841b281d12ce9f0941903d3479442840af951e293c589833708360f141e188ef03d2402c25980af1ee9)) (q (ReplayFast.packedGroup 6 0x33c2402c0af194a146430f80fb01fa183c27a84f30aae46ec287880508ba419a652c0af29c23dbc401884b1aee4cac22f919c942f5804280870f21022ca45498ac916fa2bfc5b78b592c322cec2ed833114ca0e2c18383df1242246c48e8ca512022f8c67f894b083e10741268c25142e4422840c70f2c461d448408aed158e2c62840c7510e1e38ec500908125eb0cc497a5623964a2bec59b802984160e2c0145601a7da4d2c98d87512a1e355c58d550f8ea238ec50089fb136a358c88f54ada95a3a14a719353169952b65bf8b47174a4d4a28ac0af0a2a1c3c01694ad2502543cb4894a51cf30fac19896af16aa2dfc73c8b46aa1f5a44a59d4c1298e2e94a2ad5631d0a2d1ca2a9352a95b02bc28a870f005a588c3fe8f6ea21f3a147cccf03169932b65a3910f2b6629f626880c9140226142fb4515805a02bc38a92e72a1e189443b8a7d1d6e3e647b084df0a2a1bb40ed9601263e2bfc5c28b152b0a5aa4656531fa96652927ccca7d1d6e543c057802d25ce21dc38a86252b2a52b414e8e0f294a5ac45bf949715f62c441c082230862379a53ec0af005a1c54a87862525ce0e6453e8f452646328427980fb01fa3e64224924094fb02bc016871525ce543c43b86252b2a52b414e8a7d1c1f2ca45298a9315922df457f8b8516b25864b5483310bb63ebc3f88c1d137e283449289b12cae59d486191391fba35ac41e868f116929f6057802d25ce0e64a8794a507d60cc4b58949711da4c7c5eb8e0f14f94c7ea60969d263d5ac61988e850ea22c0483f915294fb21dc38a86252b2a52b4a4b8afb0fe223bc4928a010b62205c571873d03b653ac37685c514f95abe7428751169a41fc2689154aa4b194432682fb2a593266a529327294a2dfc59b8421193152cea598b012b162c5a973d5ed2a4a529474292e6abdb57b45bf56ad96aa4ca45a34e65a9825404732911cad570bbc11e56a996fa1e0c5c256a796964c645ac56a590ee128ab51cb29170a2dbcb50cae7167655a46fd569196fa2d2c5c28b590f064c6264cd4a52bee28044fd8c31066223bca4b8c9920fd508ea118ae6ad1b15e43bb5623a7da0ee45bf8b4d1a7a2d6ab00cafb16222b8caf9c20b2baf0324608558b8ea225eaabfcb5b1fce2ba2888d4b3170a4444595553f970a5864b464a7d90ee29f418994b7095129f643b87152a7e29f48d6873503a60adc255550f805a52a2a71cba50ef62de2a70c0af1ede200c153518ba3161bf25dfcf6f1006212c1538847177e4cac179919c9ccb54047428e64a9ab13445a654c7969a1344a6354c5963a52ae9978b1a9dd30c14774548b964a2d54a4b945515c62c446bd94c5131d51f6b2d89e70026004400789b10036358c4cf53278ea23a145a69327167950be2a486570c990f9e1f3880ea7db2dbc5ac85db16fa3fdc5a5537790be212c42387a528d9161657d8b11298a16129a5cb551e062cfa993d4e11ac54c6e5a384d126ee535294ac85f1096211c22784510f4a003c00893e9002646bc994899ea4df217c4258847089e11443d2939e9f9f217c69843b99062558c7428b4728de226a016c0af0772343c0168709169a13445c28b2b0e162c0419883eb041637cc6fa960315d20e045ad909b162d00b601680af0e122d2c594870b1f9e4a045ac85db2c320cc494a4fcf805a02bc59483b91a1e1c2c0f94e73a4de5042016c0af0e120ee473992810e1600b47e7949520ab2c6c66b8eb89f9f1c2c384905515e22cb488f8fcea0ab1c2c1f59055237b2bcc597838b066237d282ac3eb1cf3176c27384d106623ebc9ed915511de26fc39e8cf1106639e2125c337237900b6057870925021c643858a890c6a092c5178aa7163a2bb4a4a8a6f1636139c68293ed12c6263c4df802d0c06363c56a80d320aa076c3148130849702bc38492810496447c4fd89fc849721cc385934b1d6e504498d8af31612092c56d531b8e1613442ed93272635504643987090e162a241d281db0c5204c43769277035e57ca9a5c70b24de4d2c5798adb06620faca03c38f1be94d2e38584d10bb64c6c1989327918a31ca98dcad10662082c94acc1d1362302a937c3990e121c2c54481db0c5204c4099829b01de196c067424b89a2092a929c1f5007939ce05783b91a1e1c2c3848e73245707cc7eb5129965a50bc8964d079fc20f942108d07211f28ec5588a7b2591341e2738d069fc3382c5974fd7963a2c6c7058b209ef3176c5794e73815e0ee4687870b0e1239cc7b7862303e628bc5538a6f16362c6466b8ad52bee29545004f6fa4a61842739c0af0772343c385870908da366e0f98a2f154e2bb45378b2119ae2c6c0c8cd532cd6134454e937518163a644e189a7137e28344da87ef0d86595c41c8ed71be6064487c446fa4de1e34aad43b9877211bc057870b293e02bc385846f07721c246cd81f31635366e057870b08de0ee49d981f31645092e02184310712092a6aac4d11b3635545a98b691c1719ec44d4d558e8e35526cdd46b188a3de21dcc0af077211bc38587092502366c5ac8b851696139c52c8e0a9b3739cc5a28b4d165a366c58d4e7389a239cc59a948b244539ce3a38e73165e2d6c58e8f3326a939ce2688f6f136230342738db529c5366e657874726a910ee2689488877311bc057870b0e124a041dc843b16b62cfc5ac8b531e66) (ReplayFast.packedGroup 6 0x37843268e210ef24ab409a854f0662568c27f82710a461f5c39a508f96562cf483f8fe186623a468578d5a9917321c3158c8b1c41339e59693b31669321e7eb8fe10fde321a25ec199097a0df41d18399074a4ddc6738611215a1942673c61f1d2112f60cc8ce7097a580276dc5db11da2f5c2688cf1287a1bcc3bc9372897b066425e8ce7805a21d4405861f0ca21934a9282fb0c2e03f42b6806d00d61d3c22491bb0a9e167c2c987750fc51f861c18dba897b00b40cc86510c9a21d440584bd0fc22ca45ac94230662339a3f0cef30fc22cac5ad907f15d20cc453ec8c51acd1f8609a88750f6a1f845178aa7163a19ec9b888391dfa20d420c8b230ef212a43a7832128891f8643a81f306620fac4fe832313f612a449b8419078912f643a862b211e12f4595907f169a17f6198931a897b3f5c09a81f306620fac4fe832313f634d449b83c51dba10647058f6328b9066653e88750c6a1f845b78a8315722c845b88b33097a17f41f284212bfa164450089fb0f3224dca4e83c511de06642ed86908fc329f443a802d0fc21fe43fd8f6f0c1e184499184f3040215ac2aa866d02ca06140c08ceb16522c64afb83f51402261445b887b15aa426c7a18b0319ae386a675c1f306623d0c6758b85177f2efc59e4ceba2523dec8798f7b06621c6431a95f72a1a28044fd827111de30c449b85e11e5e3b6c67581470ef21e6446f8735121a1cf48058e52a253184407d80fd0a1e49042338c091e36106418c82670e7a07f48798e53866257dc1f591b1140226d445b86f90bda0d623f0ca7d10ea21043da802d0ff21fec6f08e210fc2322a710ca2f154e2c745958b29292a2c6433d93712bee20d465b8a010f3210ac4c28d03229e428498847e190ea07cc19887e11fc13476a878d1d1ca51f8602591890a52171c3f084ff04de006410a4d9d95d2341e19891d899170cc4af64c879a0e44a25dfd1d915d129f699e87b514fa00b4405837d0c6a2efc30880d3040215ac3368165182a2dbc5418ab916422dc45998c87097a0fac21095fd140227ec2c888b7126e322a60ac37d0c6a30545948b192bee0fd45008985116e21ec56a909b074e3adc66b8352982b0df40f983a7073a30545c28b3d162e41ec6ce4bbfac02575c538d49f03e654445388bbf2bee28bc5538b1d14de1e5c3cc85011402281433d93712c9129f671085f90c3e188cb118b6f1a86321c53e8adeac47588c5948b1915aa57dcb19ccc110f5588eb1196a11709588e19895f714022614634960d23b2298c56c8a9b15d22a74896560d965a2b5c06490529c433884aeb960196de2d44a4e8c870bb642baaebd601163a2cac58c8fd70cf63c5caeb560186623f8478b95eda32e4abe5ac9473167646dc5735197abee280447785db255e2cba7f0d5ed1fc2423e5ac947311362d2a7f0d129211e10847f04e21a32e07cca888bbf163a2c843158e20abaf46dc56a533d805a4cf41be83a307320e9440093770c1e137c0f98cd715da2b54aeb8b02a67b11b4405945f0646465e8cb861f0c463a428cbc8410f6a07cc5178aa7163a2cac5948a6f1642335c576867b1fae354c0c893710c5659ac77e8dad21f62b5459187790f32359ca228c3902ca269c6de4c159ef63054879cae71bf62cea60acf7b1d6e57dc1f58a0113f622dc4778c31126e178493a8f2f106e0f0c1e28c130f32402c8208c149c43388456a4e53a67a2e1268ecd1d162a2d64a398ae71ca62cea68ecf7b232e34748968c710cf6281c56d889d070e43ca68ecb2f14662aa49b88d1ca32f28ac5518b09160a4dc48cb55eda0fe4c6c5a6508fa25213447f0908107ca176c847550f945e2a9c58e8b2b16522c0c58c94e1a6e2343299ecb3d162e41fc99e54c587ca4b22705cb17160e382c584549996e22bdc5b491771619517ea0b945f0cd9505e2bc9416a8bf061c0c084aaa82f15c43f653ed87d637d29bbceb703e6525466b8c4115a94cb6a39958ca637134484040af95f62c9459b8c5f2d2d00b605787f300594c569d69498a5fb505caf65295969a2cf45b88ae909a216dc06481c5195548ae6539052a2c3517c72b5081918a17ba748c1f315da2c6c66b8ad509a237cc3f78e9898772d34580907f1d752efe9159510942f2d349458b7094172d4c1db8b6893ff0e041c78ad2900b27fc83e4585a376003c0be4515840a415a016c02d015e14544028585142e1c3c28c861f01a6183c2ab885f177e282c5944bbf9d6e3a3cb1187511c7628044da892b1a1658345754a17977e02ba2c2c8051d6e145401680af142e1c3c2c28b2916fa2bfc5ac8b150bb60e041118c3b26ee2cec62f8e90987745845bb4585815e1c3c7478eb70b0a1d44387925715e625ec5844585964a42042c2885f136d285e28a80af005a285c5a58b5927da21744db9318942f1454057802d142e4bf43a8950f163a2c6c2688c3b252a4cb297ed31b16a94a563bc92fc942f00b428a80af100a3adc50b4da39b46358a6e8c5db178f23bc6e84a17a52a4d2c2ed88ef13d228044df9632900b1454057802d1f9e201450b91db10ba10644238ca50e1e1f745948aff16762f1c86887a529811f76840875122122bb43ee8b18a2134bd4866c5db0ea2433471d5081964a525c57d8b371b730cc498a4ca58ef25a9c3bc8ca50ea2543ca624ca5964a2d54a4b8b471b72))) (q (q (ReplayFast.packedGroup 6 0x53c450088b7139636ba4b0c96106fa092c2ed83eb1d6e23bc60e8a0112360d54064903715c525860ba8625049600b4405885d0bb63adc4778a011c761d445bf8b3715c64b14588442d89be16a4291424b82ea00b44398d8d06fa092c1cc933307460e949408eb7085a52543e3caed15aa268c58d442d885a2cfc9f68af2885b176c60e89e91ab226c448d8961131e26fc8799647198e25d4285913f184a3b6c216909315e1092e6c6817510e600b4125861b0c224a042e883b99e921bb4372818103460772125c1751b1a00b4125839d073e1f1ca4a8aed15aa268c58d862507722afa3e3cd8d04960e7c0ba837d10e600b472883b9157e1f1a728cd8d049605d4312839f06fa21cc01687c6849705d46c6837d005a092ca4a8b191606394431483a71e923adc576957b1635394658e8873005a2b547288b1b0c4a174455f86ed23b62fdca8a81a50f464e7a728c4d109ce35ec614898e849705d46c6802d1ca2092c59783e521da0e9c7a491bd167d43b65848337165e0f948768ada849721cc01685db04960e9c75b89e9125226fc7a48edb09b13d2643985d11a561b94092933084970df4439802d221e2afc1258f48957f21cc2e886ed0dca06049c181dd010a020c55f87ed0fd61d943d9510f90e6476c5fb87a308c20fac75b81a50dda17447f38f489ca305d46c68873005a18943148f491ca22cbc58483e5066e43b2728c8730c4a18a47a4837d1ca2092e1258f7b1d6e43ca728c37d10e6476c6878bf708321de472890f38bb627a449489bf17a63b6c5834d8d82ea21cc016880b0c4a186c314804f1b1a2b54a4a8b1b21e62c6437089a315d943ce439880b0c4a2c6c268861b163a18a456a8a2918e536360ba802d10e6202c30d8d8d0c52189402786bb0dc20fac1988d592172350c866d40715e542e606483eb0662176c60e898113f6246c6398e3b0de20d62370c32304da09bc0fa93b7042a12ac16186e09e932b4c19b8d589b1b36340ba424ba0fe2d345ad8ae9162e139c1254d8d805a21cc40586290c36189419887c71ab20e345978d1d1659356656c8adb1a3b176c85c8eda8f8f0cc43e34a719bee295438181fd239d0ee643991db1a1e2fdca8a845d08be0ee24f3c37f07062b5a3e3c3eb0f8e03241aa8921123622dc5f1911f1db6488c59747c795ae2b6456d92231bee3b6a0bac175082205d43e3885f109610647e78a7113ce0df41d183a51d1e3adc68e8cd9140222dc49589751f3e088c56883eb1ab1279e0ba87c71f9e217c75b8a7113ce3c2c93782a724ae2c724f3c1750f8e0fac4f389fb1025279e42f802d1016212c2278419108e3f3c49b949b026a19542cf8baf13cd1f1e3e3841102e929d675b83eb13fa3474500875111de29d42f6929a8f8f36340ba8a7105423dbc3118f49140256cc78187c69e9326d44c2960d10f62b8c6b18ad89cef42bc5cc4d8d94e200b4afb8a01130a26d46c687ef06622c9464483490be13636afb8a0111de52542ed92f5269612f48cb4c15866e45cc7604baf8c3e4e648ce4a7182ea2fdc3d187791a1e216ca8a884b08220ee40d581af08a2117c32a86511d6e14bc2b59699097e30bc7628a01140623bc4e785db18022d4a1dcc00f00261cc4b4c806d0ad62eba0bac175077232b46758a7116522e1459d9569182a4b9a538ccad25ce0e741d38eb7262a3a145df43b9805a05d46758a7110fa202c1dc8b29170a2cecab496a91bf642443118ae6877300b40ba8ceb14e221f440590f302ea33ac53892e7005a0ee2675cb6f2cde2dc2656c3a3295129c60ba94a9195a2ca45298a9315922e145be96a9066242446758ae7019229c458a83831736283c5068a11116e23bc0308e5f146a35c410690331b1929c60ba8b2921222df45c28ac91526294c538911d16964a2c6f093070e7a1d543a98e77255a193495896610a9e56d4224930c9cef21049ba8f49141a39dcb305091970a2d64a3994d6995b05d4a54802d294a0ee46758cad15d22dfc0648751221e0cc49048a7107062c5a656c175294a32b47428d1d9d6e2c4457195b307d60e0c8484ceb805a188c25e8f6e995b05d42fc94a906ba29c48878cac94e3187c308860f2cda03f427a84f3089246b21dcd4a507722dfc8668b5a87730ee425e94a52ac63a1433d8ae32b66440c7448a00897b18ac0258de1260e14b20bac4bd02ea29c45b78b2116660f94a4e81f321da0e9c56f4c159bf60e9c5734a7194e205d425e90f30c22034c60a4a7182ea12f43da8a7116de2ccc5a885db293a3a42538ca71073a0e9c68e4175897a05d45b78b2116660f94675949d21da2b7c84d8623161a18440699129a44643ee49592fea1db0e349124ceb82ea2dc425e8b3316de2c8455c8a8314862d442ed949d1f5e23bc5068a012ab643ec841880f25a246543cc868f21d9321e19b89e91252370a0ccc37f18b105d664384bd033205d45948b85167655a41988dfb15ce426c3118b1506fe316432889392a9d05d664384bd033200b4afb8a01136a2614879880b0c22183c3288de10c9a3dbc78a80b70ada06a425f859b0a1e01b40b281750aaa3c6c675873d0fae2c64685852d10f62bb40258ad4a1e7187c3119622990f12f46438b29170a2d64a398b3b211f176c645d01d2105321e25e81990f6a00b48478c8b101657dc64389fb186224dcaad846f0ca2) (ReplayFast.packedGroup 6 0x394071944a85b31d5416c4ecf871a3b3a8f1c02123c5291663b8a449b7b3f346de506d811e41b2060d08901811b8643c86e0a5e720c4a7342a982ba0aa27f6c5db1fd9412e1c6904a900b0dfc40252b1862e5472682c4ed1a094a56a088960861b0244186528188864e92937c1a929d104060418100a35b004c8d65207803e481a92dc08328251cbe3979340a46f21e49bd522590ca4e02907c87526651446980851097770a545dd51af802646ba150d3010541163e353858ea41721e49bc5209880a4eea902c32f25fd480e2f0925a971321bc5c449f98f4e27e28f4c6a32cb5473ea9e92aca37b1a74a0651738ba24c9285dc3b32175279e23689e68a2f1a4c28b49e390de278a894c69723d117ee2ae85faa23f1a74a1b48b3810e22ca88ec55d241544460d09204a21f0b1490750ed976e35ac5c788e31105417e506898f0cfa3cbc8238b8301ca39245894f5596da2d5c2ed90b317020cc45628a8f16f63ebc4c789a7137e28344768c2517ae3b6c5c195e5106a1e64b2f4edb90de54549f091b28fa721bc14e87a917822e245ba446f87424bca103c08f012212020afd0ed1db602bc0168b6d16ae2ce484e833107be11bc572905f02be081c0658ff482bf0df483194cf15fa012c887815f01de0dd41bb845f08ba30247aa87a52831057e4ec92ad0aa2197c5e0865504022e84067815f2b621f4c788510f955e08c422e82baa0db06f435e931092db19f4475c1bd0d85238e3c382270dfd081e38c863516f60f7c1988b570bb62b145478a4f040e030c1aa89211236248c48e8bd717c633fc625894b184a17cc82288eb0dea1d54471906c91d70834378846520d9081e1ef85db040e248448d8923123a2f5c5f18cff1896252c5d58c251f5a41143aa8d6b116a238e3c388070dfd081e1ef83310bb60d5474d820d040a081c47187532a85238e1ef8d6b176e25b444184eb11d6253482288e3138a1c0c37e880722131e145c748e391e6238c2ff86790a7d23ae2758d031bee23ac612853ea0bf02bc5ab85db16ea3e3c4c0905f0bb63e3c4c089b1214243ee5bd8ac5151e1cfc5d550ed815e43b459350f388521e6441d50ed815e3b6c7a4cf4912d642765ab8b39170657948474f49815e3d2459350938f2240c611586fe9fef19ec77e4f499db602bc59c80af16ae2dd42ed833113d228347a48b830f1a54ea7a4c0af1f2e533c7a44f9790aa48dc8d94f4986622d5c2ed8f8f12360f7c1aa8e9b207e030caa88ac5151e008a76dc0af164e02bc61bc331170227f48218a00815f1fcc05749658f064a2c3a9875509a220dc61b8a0f141a25948348f9726e93b2e2108e59206237aa760c61126ae185a747c61f0c22589c3074daf9b5e2dfa73ccb33166a368c5964e51a52a2dfa6e8cae91bf62cf26d7cb5b16e241fc7fb8b4c9b471cfc9454d9d8fda3d2c2e94d8d86aa3e3c48d414791b2051a6a1c847109654543d18bae994b2c347608af699332cf45c28d9d16552f26977826c957f03241c18bc894eb18ac9b549cb9252025a4bac6290dcd1f76375963b0c9d1b9e1d3880a88df0f7c198824b81920e347fa41f7ab8a07dc39c4175940227ec618846f213902be0168175015e092c7b0861b09be1b9c43b896110162b9c1cc83a301922c5457f961918211b9e28b8f6109be186c3088b29005a1b9c1dc92808dcf2cec5c28b7d2d52566465f43b990e617441dc880a849702bc5948175005a2d642ed824b10ee1f744ba8b4b0dce5a424bac87716524ccc312880b06fa0e641d194331c1e2bfc48d8ff08fbb21dc42387dd1f9e1de45a58eb718b9092e0578b590bb62ca40ba802d04962e144ba901d2bf525d65ac887309162d2c373c3311a39122e439862510163d2455f424b882202be0ba802d049602bc30d8517091621dc405837d07320e8c888448b82ea02bc1258f610c36184424586e68a2f186c30885171ec11b9ea52851790ba155a245c0af02ea4a0405781751ec213cc27a861b0c22034c125802d091621744ba909b139603ec07e850f235a490411a82e505d64b9c13695b70a2e4e0c373963b0ca125d64ba8e850ea22c5c59e92b3066e43ec5004975966e2c4419b9128891702bc0ba861b049600b4405930106fa272c9738f1714e902be0ba80af10ee092c016848b1e16529458e88470fba1de4a55496190ee18a41d2880a891705d40578877049600b42458399101618947e78974891705d40578877049600b44b08c9910160e9475b948b2d5e476c423844f09161664a3e4c998d7618a4a4587511d6e37441f58da31a8525860ba80af10ee092c016862510160df41d18eb70fba35643f8931f124a29a457d47dd90ee189440583a5074601348ed8d472cb6113c901848b0a5217140098d40815f092c0ba802d015e3c2ca528b1d163221744238779265e2c6c31287dd294a2174405837d1d1e3adc1fa8fe7074e2b52057c0af049605d44b0885d12eb39e4a594961849632646528846815f05d4312824b1b1a05d4125897512c205d4312824b005a202c1d39109015d364e19b83871b2525860ba8625049625846c6c7dd12eb21744ba8d59a92e3a1483f49cb873a4b9a4bac3eb066223bc50094e51c761cf43a88ecb16fd1f761258175005a202c1ce92e723b610643ee4961849625845aa8ab114f62cbc5848adb0ea20f9419b83871022)) (q (ReplayFast.packedGroup 6 0x4f6c75b839908923342266cb291f82528a262cb2b0c6a1fcc58c82c9154e28bc5378ba31636139ca3093db1a0a263c6818333066a30e450784cd10723bf42158893171e25dc443853f098a12e25d1cb292946189458c8b2905922a9c5178a6f10e6349c384873d10162e5c50089fb11de30c41998eb7066a20e41cf839d08562b545769187174535663f98d589c1f18948bc4d598662057c0ba86970d2a1a643378f3d10ee35645ac8b850bb623c460e89e911e626c45069461169618947e08b7d2d5220f4ac2839910161c3c8f18e0e9f8334e438490909ab31a6434a86970cde3f041988d5921613f0679e8d391f81424631285d100d23f5e026926c9a7321dc4b081db074a18a48cb870b151249dc099813101de46ec067831b089234e27e0c3eb06623f0438587091fae2b6c5799407167d3f5e19885db1d4a42e42738ad89f830fac19890b527d22b6c7e08b3f009e1b848664fc18c4a349c03490ab0e7a3f0457946e187461b840344f3d9e7a2d6c597912d16b13f061be8eb29ef331bc4994f3d8bb60cc479e88f1183a27a447989fb141a518471d95d90e7a3f046938f790ea22dfa693c8730e1217446934fc1965a420c5a644b7863212da761c87507460c8c7a686b703663c9270bcb531c424fa253ec7eb1d861f923f0d2e5214e4764986417582be19bc0ba87e114fa385c5ad8b550f0620d45068c652b9a3f0270bca7d0fc2385c7e9c7f31dc352945944e1794fa1f843f990b52d52424253ec85f0d5a1aac3f0866f14fa2c74592939f089e212417387a71dc20e9425481b70fe62c8c5908b290e82385a770c85f089e21243d38ad50fe62c8c5948741171b2e346b34a7d8d561ab442f866f14fa0e9477093e9089e212417384a9036e1fcc5a8910316b13b8685a84109c43113c8ac4a7d8d5a1aac33787f30662217c53e8b5116b24fa456d83eb089e03244fe9103109228040db82e7116e3f4c2544a7d8662217c2ed90b528da2b9c42492ef13d229844c78b15208e0e6477047e18cde1f8458e9495164229f45958e2115aa465c7eb4e219aca46944c08b03186233fc1cc8cb719c6411a53ec6ab0d5a42649cf47e18fe621d433783310fc229f48cb9325066242d47105197874a18ac8554a7d874a19bc35586ad2132003c8dd801327d2004401c85db02fa3a9431584e71e911f863f988750cde465c3f08a7d264b2d6c5a88b592b9a3edc0f989fb0b520c8c3858c311c2a1faa53ec3310bb64c9453e8adea64b176c19888750cde42d45648a9315ce4f6c7d787f1183a139c4c7892513022d2c97095b920be1c2406b80231c124d8c1c786b7271e2bfa98ccd6715d11f863f08b5b16b22c24ae68d111ed11f8619890b514a62b245498b8515ce56143f08b14a32f19bc35586ad21324fa4853919722a20e6422695eea32f176c5305099889e423e42d9266a0d700341ba4fe18c56012c3878f9b0d6e06c40d38f0c9ef3407482c4f558ef6368a7a4c00f002600444cf4e53871a2b4a0bac15f02ea394c3f98b289ca7057c0ba866f1ca61fcc79ecb3b16b2423c5c24e5382be05d42084e21a9e62d2a125c2bd0fd105d6337817504962c745908b1921d20fd45538a6f1e16204c50089b5130a275e8508baa849705d4337833125d642cca4b85db0bc22ac4ae68a7b16a228143a88e5329e226b49fc4175901a1ed40ba8b1d16422c647108b210cde46dc56a83f50d561ab442d939f0f462124172845d1d6e2c0c1bf889b16361c2478b87e520d62bb20bac66f02ea42d45ad912d165d05d60ba885b0f362124125841907d642cc2ed8ab12b9a28ec53d8b2f14024b2445b8b3f14ca3c5c7bc44b78e161f92125c331232d05d6198824b02ea3b12181c5e509d63a92125c85b06623b1450089fb116e23bc2ed8b53165e1d1c8cb8a651aae426478b8b3e82bf092c0af80af164e0cc45ab85db005a12dc43886591f1e26044eb864d0a5e3cf4a1788e906053cf65bd969516ea4bfc9258edb939e23b24ebc65910e2176c76d8b8911de34745c18b750c9a27345a4878d0a5e174439086eb0e7a20bc24c87ec896f0cc45ab85db17020fac60e89fb096e40dc5bd44b796ae176c60e898110f234745a496430607359c572424b82be275c32c80af164e2ce41ef833116ae176c0168f491e7a2dd41818b832252215c3bc87a70f4a4c6486f8b49096e092c57244b78c4e0744374430396f62c9c1ef8303096d3cf65bd8659164e1c6439f96951e7a10845c14f498cb20f7c19885db10da347460e8b491236174449986e50c4e2b924ebc0af167202bc4eb8b80998b107c6f549d7815e2c9c5ab85db1fc1057e0578b27005a3d240af47d38b9a33123afc80d16f62a3c5628a4f0fa63f745db805d107a275c3c687990ebe2e3c0708baa9e932db45ab85db158a293c8598b811f1e26c44c08f491f5e26fc9268f54a63f2e0caf293118f063772926cfad23c62edc82fc0cb0be13d562ed8a8f158a263c506905f184a3d545c751e38eaa464a7aad1490f0e2e0c37f8e4904562c4a7a4cb570bb642cc5c0833116f621bc68e8f5482bf02bc5ab85db164e42cc0578b57164e057c5a48b6d17023d249268b7a9e9302bc7a48b268f2b17748f1474d8f2a1d3255fc32f157d4b5e00a92d6a60f1aa4a485207811e481a92dc1b324b5480e19a9202a5ff1ed4a7152f586ce) (q (ReplayFast.packedGroup 6 0x36fc197834919122c42676c8412d19323622c87a717851f868dd86ad211d17966fb892b065e48ec47785e50bce461c44586fd0f0a22e23afc7e1191a28cc5549371196e425c0cd875f135131b61ba8c6d06f532362ed87e11a0a28cc5398aa926e232dc6d682dd172a33d2055c32f084e0dfc62a8f3106ce20dc64680ab1f8531fe41c883508321de47c04c55865e3a425caccb70cf6226c2ed8d05065e23bc60e8437135226c4b2f47e18cf6176c6ad8a0113f628144c28d03229e30c44d68c69214243cc35f906d0d85084e02887f30fc233b40438b950cde165c2d085a518aa084c5978b591ab628044fd8985186221ec68488391dfa2b6c584841916a60e7c1b98f8124f208dc39e8fe11aae2cfa109c7f30fc22e5467685970b4231542ce866f0afa1ed4028863504261f3493c81550e7a194c7ad83d5083222245b792af26522d2c384862b1fc2148cb0c84c32c052226873880e8427084c5b78b3b14a62a4c5648a5916ee43a42ed88351cd2283c5068333066a261468188ab1f5a17fc275888b12e222b429d874b0e41084e44483f504262da463f8efc8427356c44d89fb042630c48794c7f9a22361262ac66f16b641fc44d9557169a18ac3848fe10a462c042619604972b33b43f987e100a2378462a809f1efe31fc5978b5916a6356c7998747140227ec5ff8d57136a2614618852f167e342c43d92750caa2e545798adb083205747e389f098ff1fcc3f08ced00a2378404f8f7f18aa1ed463f8b6f1676294c5498ac928e62ddc2ed8efd1cd243a45078a1506660cd44c28d03113a3eb4ac692e10bfe1c242e380d309be13ac293852311164f4431588ad06ea2b9c1f88f5c9f9b0d2437a4c7f98fe22264448b3298ff176c6ad8fcd140227ec4c28c7f0bde10a4268821316853f3628087f300a237846ad8a0113f626146188d672aea106421494b904263f34a348adf1f8f0e9c5574f7f96b63dfc59e409f8a9e027c3e64f7f970a0fd47bb94df1ab636ac2e38a01019226d45748d0b0c562c04025918898ab33b404380850fe61f843da805108d251ec0aa87cd18aa41fc5c28b171eee35b619791b099db1f843f9805119da1adc64883ff035a06c40d98f5b07b645b4329841700da060c05c8f7e99db1fcc3f087b500a2423c85890b519da0b24229910328f651747e68b5916de2cec5298a9315922964a398b7715fe176c41a8a0f14264a6472689b5135a362c7e38d6c9f9b3f345978b532cfa2bca7e6cd5504262ccc5b4967d15ed084e2ed867b1a0a436c1998335042622265198aa92c162cd2109c67b0bb6356c5008a05130a340c4d68fad1b8e31dc89f8fcd1112084a86dcc1d1cd227ec5f84ceda61a003c7c491bb002600443ea93e906f6251c4b9937119d942d68478b5b27ea41fc59e8b8522060fd45bc8f77102636ac8d88a01069226d495050b180a21fcc84787e10f6a42c485a910318ab31545ac8b3b162a294c5498ac928e6109c1bf832f1b75315686d8b2f1612356c799842718a9436e2ed90db065e2c345158aa32c162c3a881d2ab0eca3c149e98f5b20b5436e60e89fb219b203c3a38bf0a16b4c34007801300224b943ea93e922a2251c4b994e0a1631fcc3f0805116b64fd459e8b85162e0fd4197837f1fea55fc05d909d03c229d45a694df212342446ab41e183c205fc82d509d967a2c5c1bf832f07ea2c046b08eb321231cf4955508f8106056c32886550ad63d6c420866d07b206141548f7f9efe155400c82989eff154414a807c8fc31fcc02893c310b61044a8a908f0cde1ab4007801300224fa401c8a3d0fc23dfc44d8f490e1218ac984508f90b64f0c4258d0f28a6116c007801327d228f44d085db0e8e46c27dfd5ab16293d4631492769e7b1f0c3a985b89bd30cdc7df4949909625244234d5990c63564a8a8eb127c2499a6acc8631ea2212a645c26f04d60b8c11e4c37941e1d7e68183b68df7374c6f48d92883f31c40e290da82bf1cf43f240c188ba423a028c15f02ea2c9c20f875f0d2e2e0c028833116ae176c5478ac5149e19bc7d79043183a1fc44c789bf141a28044d89461169230dc6458b7b0f0632f465f91e32cea20f410c84eb21ea10642188b131a960dec37d8afd01a6134c88c80c099a3492c6c5853a991721c434b8b830d321a5486f831b0ba23b943f68779193a20a49ff4c378d2e2e0c34c869521be176c3378b81186e4c445bd4c3787d6176c7d7898f28c22d2443c831b0ba21fb439e88168ebf05d40af841f0d2e2c9c5ab85db0cde2e0c6458b38883f05d45b68b2706622d5c2ed815f0cde107c61b8b831f5e23c460e93db131e283462589b1076e33443af931f16f51d7e2ed905f09da1ed47d6875e986f0cc45ab866f0d563ac49f08c3710b250245bd82c90bb62a3c5628a4f11e230747528c4b11e626c4276905f208e49345c780e501c22c4c87d8d7716e933468598b8097470e6ca02441f82ea2d5c5938b3902be42742ed90b317022e8c5bd866f1d620b2459383df06622d5c2ed8a8f158a293c82188f1183a3a9449d8c4b11e626c42769047249a2e3c20f81952a4d2e8e7588b3906622a3c5628a4f0cde1e8c42a93d71626533c20d8dba8dcf0e8c77344cd98425182262c70b0dcd05d60af81750d2e1a5434c866f1ab22c74a4a8b2b273e13143f9939f292a2c742668b1b09ce) (ReplayFast.packedGroup 6 0x465c006947b07b645b46488e389b5f176c028821308820e641ba80d306ba03846d48daf1c163ddc6a88b4d232e2ba400680c927f60f746d54e0b8bb60edc736898f18723eb26d7c21300a211041cc837501a60dcc10c8da90fe62e149708a59266936a6028821301c21ed43f983c70ba611b42ed8da915062dc45b78b0d15ee4ea4197820b070227a447688fd125226fc5eb8e0a9b53176c028821301c21fcc1e385d30766057c6d785db10ea1ed433d889b110a465c3848b950ef24dbc190944500da100c6d493bc8ba71fcc43a83230e160e8c761945f013e4f4c328806f00d61d94200815b25561fb42558f890ba64e4c0ef4e0bacae237412383652cea10e41864daf96022c5c1058381065e30ec620919715d136a620c936b196e00840648a9b26e12e566d68a0f130a23bc1979688910b382c53b8b4d155a28dc5ca415f8bb621d4a398da9232e2d2c99684d1131e51d494c89b306461c2c3bc815f0de50f1e109805108820e641b983752cce01b40378763078e5114512942d0e163b0c8fe446388324e8a070c21300a20ecc44280e110be111c4258463109219bc355877925de1eb49ab82c905da1fcca6085db1b5e2a0c55c8b6b16de2c34997843d065e2d0c57b89e91e2e263cb0e4dafa982217c223884b0cde11b420883d307ba176c40c8a01140a261468189ad20be359c89f90470bfe1b0c0c784ed21f136a658a91a515cd038644287f3298233ac070925726e6203c50089b51f99221610980510fe6221442f844710961d7c4fc86ad0cde4cc400991bb1d2a003c44d91a500723d2485383a50c5605f2442c2130fe601441d98ceb0bb6038473a8a57152e2b345bf8daf0ea236a44c68b17065e3f844424da996fe1d4410987f300a211041cc8cbb06e6599c069806f0a923e0c6d48b012aca342cb4689b10c9a33fc33790469ceb1fcc6758e7506ba11041cc8cbb2cce034c2ac8e6c910b2ba40648383234a359c4428ff50cf219f44c384d307fa0fec2328bb89ceb56ac7428ac11516292c5cad371172936a665d8441155e576c0778e7515d20f746d48d669cdb19ec1db898f1a0630e463289a9141e31dc409959f0d8636b465b925905ba2502070cceb042601445298b8528e62b245498b7d2d5238f45a58e6d1f7e469457380e115fe3f863878fe1097939b65c28441073232ec1b980d304324b847368cbca6e736fc4c089851862280440795190cf656729b5c67b1072329c6df5357873249f29a5cae1234a2c3a867d0cf1df948be4c288ef0bde0cec19c922ea6832e1452c93409a03176c680534196762e1457f821f16294cf60ae8469001e545c1ea910f24f14cce1ee8e2aa66327e400894531eb94c96a698b84a63f51240384bf58eee5a345fa4f838aa24c443bb968d0aee4ab41228f830d6d4c462a88e1129d65714aae8de0a5d70ba413352af9b9a2bc24decb3d170a2dfc5bc8b171602546497f948d137a3732950d3c310b6545435693e8a4cf27e49318f5d27d13a567c491bb1d2a454285ad3c310b6545474890b525c949361f98bb6a44f45b414c52219ab62e128bcc42305fe11fa8b7c5b722dd052646f8148a2df40ec3e1516589d61bf28accae32786216ca8a86ad214d446e2119186a1e705541ed46ad8d5a439e22d884aa1b70cbc4774f759eea09fa85ac6ad10950386709867b0bb6393427584ed136a26146818df723c644e4926905f076e595c88c88ad171e038444550b183821b0a4a2c9a913be1f0c85886810cfe251481d50b1941e277c4d486c7107611d43e15077936630e4926451f871a1efc17f851ea0db45946854fc7865e109c1bf92f484271fcc109451f838a032428f86c3119e3a5c08a819d27cd3f0e4c288d1116e3b3a392c5af0ef6176c5c78fa51212255c06590e920be22142fd89810e4a30348b38bb29eff116c7ae49f993f205749184f5d82b6585404186ad1c82489a748c45908b64b92720c551025527e63d3829313f21f862a8873a8ebf1aac931854f0f4a2e7432a88412d1a0f4439b421384261d7c5ac8b6f1676294c5498ac908225aa45be85db170a51cc8748e4d09d61f82668c5db1c9a13b44d489df141e41dc8798c47116a446c6b547e1906a283c4da8985229e23bc8f18fad24411d7e109805107661f84675875f19a134467138d5a8ebf3a143af956299a32a5c566907f167a2dfc1fa8751103228044da89851c8245bc64447e184261f8402886ab0c6a33446888b552696356c3a88a01130a445443d8af315b61c3c25e4cd18afa28cc53992eb166e0ccc19a832f0ea24a6c582880f0996115c9ef8a011406001c9f18779136a273c4bb8cd1166934462ed857d1ab6280450189b5130a340c8a789cf1b8e31a482f85f1214244fc265800712ee44746888e9108ae4f7c9f1877916e63dac3904e9187ea1d4481b8c891756281c1a7889d040d1f8610987e1165e2d549a58d5b0ea22804501929b222a26d44c28e5f09862bcc644887b0e1e07f456d862b00960e9c13791dd0a591f862ed821300a21f845398aa925d62cdc19a8751101e28044da898520be2eaa3f0cd1108ae0fd42ed8d5b1402281c4da89851a06453c477889d1b8e21ec634905f1b7e42847d6913f09960d0c1a4888b040e32244568ae311ba0e7c57d927d06ea08cc3f04d85865e42ba688c5db1ab628044da898511de))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c1e38d6f240a386c679837f0386029c1569056878f1e0c5358a2b078e2c1a5fac783145e29bc55383c71635235610987f325ce1fcc43e80e1042602bc35486a5073a3f848d68e6504660ddc07b804f06e60bac17282f3296e1cec13282c30c962fd215dcf8905750cb60f98b188427038410987f3065a187c7324483890634ea196c7f30426038419694c111aa4d0470b866f192226f2906d0ad22b3195498286509c2f385c6b048d584261fcc732850119d60cb443e80e1047e3c5c6e9866f11aa00dc8ac9179970a2c5c5dfc32f177d4566a608c9125e62cec5298ae7226b3f0c5074dd38c224c8cb158dd2865b084c3f9887d0cd203847328fe1065a19bc7facff51cdb2cf47368b7e9feb53045d28e2916ee2cec5be941515fd0cb630786111d1e13d407e950900220a3c11a83d3065a0bd27f0c39d1e013f3639f8f55255d3e0e0e28cb29efb1a9435486091f12314a46ac23f1e5a2cf45b88a57152e2dfc5748b7925fe3d5437e89bf138a30e448e88d51d9d3cb69798a0f1bee2e9437e4ec396e641b457c432d857a0cb273fc6a50d5255c273cc453241939d6a9a8db49cdb2c045bc92ff2829385e5d28e6d1c2e2bbc8bb8b349cdb2c3c5828b11282a2baa70bc4270c22034c6ba8ba51cfd382e5878b0d16223d545834daf9cf22cda6bac37f1ae932ce3638cb31df934860ae851f01f6114c05c83d503060342658ccb11d2d32ae5828b0d1d2e2b4a241ce052c0d0ac63078611097e096e8568654848b114c22a91ac8427084c158880d0766038412d861f048a385ca478483131a32ac33786a50d523244008873d1c1532ae12286112646374c07a91bb18ce33b4326872f0ca1319ea6d94510ba70b0410b448381c2187c2e98ced1cda1844991864d0ca203f439791ba84b7084c158880d01c2319c6908483291e200465586a50d520044705873d19da096ca849240995703846aa94db1956085c42095249aab33b4328864d02b6153c397919c99570a54ab292350e6a0dcc2a782f30f61120e07082b118ce3484109880d19d60eccb3c815d18d6200427c8d55131a32ac3378da92afa0fd42414cab81c2057463595250c2e50846d74c6784260ac440680e11c2e32ac633873d19da096c7288e6d8d4a1aa4b0482c3042d394630782fb0c99096e1d9898d04b6549270bc2b11a42038212dc66f1921084e158880d10fa0384109861f1e2e3c041ce8d21048a3cdc14a8dd30d4a1aa4008822f2b6e07ec70587770ae615dc12d4e0ba96e58ba6e9c6112646423c07f4245acf205746358dd30d5209140074dd382ba31ac3088bdd211e36be7ad8ced28a246ea6d4ce2b2af9084e158880d01c2084c0278d211b5236bc40087fd1ba6382c39e8ced2a4a19bc6488e509c170a5400a94db246a1cd4929854f0f6237f6173826c9ba759841188453057536be00a80e118ce33b46d795250d4a1aa427c8f7c9b5f0a541ce966104625424adb86a527a536a6a478cab2cf2057463588010ffa355464589f5276e4a8a6aac0fb08a611547c483769a4320342a8931119da4ab43298e6302aa0a4c39d82f319fb0f4c20bc2c5082d32aea47967902ba31ac27c860f0c261aa48dd8245852652dc95182c517e9084e158880d01c2188c1d3824504262f4c633873d19da54943378c911aae2d32648c80f2d1e27ea633c295246a1cd42a782fb0f620bccb17860e97a703dc69042458aa24c4467692ad0ca609147318f1503c204b43068a210aee1372109c213291d2e56311909b1fe6114c98342b181c20ac43f98ceb16762df49928aff2d5241b439e851f15ce03240e28b951696174e07093110ba60a54a6d92350e6a085c2a7964b0f61174e30f948f1d1e4c1c22996788a3f426c07b839f1fe61a94a848a188563038411f85d30fe633ac43e8b3b14a62e145648a9316fa2b9cb5480c9071a07145ca8b4b1f863c044a689a913be283c1ce90332afa4b8c340867f065e109c8bc8b8f0a3e412c158924c972b13442db8caa928b30241bb46ab807600f41bb45d3874e1fcc43e8b3b14a62e145648a9316fa3c04b548b4b19d60f1e26885b725161d4c3aa8cfd1289084e078815d0c2631ac27c40e180a2084c07083c710be111c950884b0fe61ab44248b550d562d6493392ef0f5a385c947935705ce391c5848a011bee523457983a31e2e05fe25484a302fe077a1e3c0e116a22d6c1098b950fe62d6453d8ab1147601441e38b531e661d1c6ae934d1aae280450189fb0d0219fc59f8985116e273c618919719221c8c41b8adb16120b5406483831aca2e3c51a9088878f03845a88b5b04262e543f98b590f6a29ec2368051078e2c2419785d315e6082c6a983810446018447e89bf141a091c37f96571e621e5c1864b9581c22d6c3f99562910b37f441b415fa18a204a070c21301c221d43da805102be111c84c951510961ab43378e95113646947a4919722b1057e6d4821301c21fcc02883b31aaa176c0af8a4315722dc45b48b6f161a1e343a3832f265e27a447687f1183a2d0c494898f139e24944c091971802573c56f855d070603746e9917b17a63cb4633860307f644d20afc5db02be221458b8f77065e354460e8b4d1302465c98c48858bb61ed433d889b110a465c5ca878d26953556028821301c236a464887f31b5e2dbc6aa8b42992311041cc837506e6) (ReplayFast.packedGroup 6 0x21ee5c2956916522cec58a8f6d07be0dfc6f48a0f141a28542f088b7127222748208e9b24c2147e6f5851507850cb63f980e1015602bc35486a510f6527c444851f0659222607b839f128921ee3f980e1015602bc35486a50cde0e7473f823306e622241bb80f719325a8c43d8ec49113106473f8e1719325a8c44494b69cff119caf74e1781ee25164a28ff2994b2c846528b329ba32cac83d8b3d14ae2a5c5668b4d298a2e12690cc992d463db4506883b98ca57da294c1f3273d147e0f98b9515a902ae10980e101561fcc28f85290cde1a943548a9d10764d04673cfff129d20ee35486a50cde3fbc41d4a9d9c2e2e1241dc71907661ed441d8dd119ce2c1457789ef065e082c1c08c7f00c2283241dcb3b11f62a72294c51f0fe6038441d861f0156084c881860f2682137c6b090cd140237dc2948b0515de2cd41118c928a5328044da8c5915d658c4587451f8fe6084c41d870901c2187c055851f009a412c848866f1cfe114c690909d09e614a429584c30b523e0c59e8b8516f20fd46d34f839f06433443dca0113f626146188efd15c221ec59a4f8396de2cec5bb8f8315cd42769848f370c1a570a848c7f30c3e3a3c991908f2a1258244fa9347042d412e6e98e7f2205403e80783d89fdf1544731879f2491339eb3c800f08320a4c41c933325452f4e6f0861129a21dc254eca5316762bfc5648b1528ea0cbc11184d323aa24a44d9891d1a1640fc7f79004907702ac1d9821301c21fcc5e980f9153a537c848862310752a761d980f9153a19bc35286a919ce385e84e93f499cf0ecc70b80f897a71fcc055821301c2147c2c2904b19ce1fcc2c28b9517a5412e3f980e1153a1a943548dd31cfe398c008800f10021aaa6e9c45323dd0b9e3f687e305ce0c925dfccaf15e2087c583483b815620ec87b8b9515a24ce4570483b960a2cb456b8aef0baf0cbc6f9458595ce466457f8b4b03c31fbc4d141918416064207ccb4b09a251d2055c21301c202ac07c85850fe63df45c28b171ba62efc35286a903c1161607c80e1042602ac3f98f7d224e45e207cc0e1042602ac30f8501047e03e43f98f7d1ba619bc35286a903c220ec2eb8a5315ce2cec5499135129d078630f83a70096161418c81e127263c3409982e901e251340674dd38fe6187c6e993230c1e18441d3908f09e603c48dd8f37063208bc9c945d78bae4cfc59a45d798b243da07cc0e104261c2c055861f0a0208fc3f98f7d224e20ec881866f0d4a1aa407c85d725ca47bc9558419111103e65738b3b162a03e4213832f052a3c6c8258f0507ba4e5a881d1032646184484791baa24f1fcc30f83a70096449c8819323211e1612893c04b0d4a1aa42c291ef063230249c94f7d8c3e0e7469d8f7d1cf24c8c07e91ba9df33cdc07f8ef88baf43dc6848a0d142631944d685d6a1ef2e5456940f994a62b9c59d8b1515260cbc2138fc3209626a41ee80f90cde2f3a07cc6110562143c07c9679267a0bac95140ab84261fcc0558b85169a355c39e94df01c22a7495592790d524fd241fd52d0ca9175e40786bf0d861cf42d481c527ba429a055c83f04261fcc07085d70156188c848c1291956339c62cc32f07ea109c1bf8c6318b132ae5838f931aad04a65298b3b162a2b245498a5916ee109c197837f110a316403089e9045226cc48e820d2022362c09440ab907603842fc8cab01563ffe5068c65219932ae5738b3b162a2d2c52c80c9084e48ac41b45d78e161fcc0708a9d0cde1a943548cab074e20ec70b85d69957385c65548898e7a222270bcdd1165a42449724dd19ab627ec6188d091072454420c91ee99572cec58a8b4b261a13448f7829306324aac6048f0504ce4e5c0fe83dd29012a768818e168baf2cec58a85d71a1102ae0558a3314e62aa45828b2d1e62355cb068a9d0eba261441c8ccf279a449a055c0ab172b58cc6ad40ab9536298c5698d5b1ffe02aa41fc0e11efa034c109839d1cf21fcc69d8e17172a08fc6e8883f141e28344688c6519553df669d839d18a6185c76083750462195422a8c0902ba43da69dc39d1cf234ec73f4e17813e423c8ce4cfb96962ddc6058cfb1b3132ae65590cd1d2e2b9a6e8cb6f16864ecc5b44d3b873a39e47be483f907e32ae6738b3a907f20fc5e98cab219a280446893b32b5932ae53b8a371f86488a5e9cad927662b8241fca5915ce2ddc41b8e970832234c41f8372972b0e745e98b948baf284c4d68a0d18ca175c36148d58c1e184415884f5241921f6307861105f6096a41dcb3316de2c3456f832f23b1175e0e28d5b15cd0ab629585290ade175a109c2ad11aa084c41d82ad11aa084c19681f315da4bf4581483b8fe645aa156c8d5042602bc33780e1055a187c5fa93151a7620ec50788d1125637dc655837d10fa3c02655ceb7197e137c30980d319560d9c7f195e69a772cac83d8dd116e132465908b3315be0f7c499483bab7e3b64a9c883a97eb3c5c43ec7f310f90ab63f98635042602bc33788d519d6399438c82ad16562dfc9938b84878f2dac5a1914116d10ab61568b19166e2cb47bd8964855b3adc1568b2529f65a145608a8b14962c445a38ed906fe13444e18a0f141a2854ac0892b113a41f48228807171d0ab675b878317ea3b645078a0d1422285445b892b1bee24e472f889d204a10843c183df1d96)) (q (ReplayFast.packedGroup 6 0xaa65298b2915922a4c5be8ae701920e0c6b8850305b22eaa0bfc61f111211241ba83730c1a08cc171804d055a1fdc0bf412b8fe6038400480af0d521a94055846d02560aa4a4f8d9b2a210aa643a83a300d20c8c385862314fa013c5e4423990ea0e64444812904273e249f8412b8fe6038400480af0d521a9433780ab195a46b4732812b08922a041b9924105d20bc43f0412b99d604ac10989fd2949084e4fd8a05186226b4af186bf2c422dfa095cb8516fa2d2cac2896482530c6c224817e81a30bc439d400981560384094849d0fe6084c004861f047219bc35286a9025621d48cb8709009a034477c8011051e110c18d83d32792100415489e081a31aa4352801702ba003c984900f0c1a0342095c3b3298204ac4c68e5d101d08e607080090c3e1fcc109849d02520ecc05588d50c1e18448cb80f509be13d4279962b23765304a478443051e0f4c1ee8401042e524c10c812b131a20445d28a011bee1c1a095cb8515fe2ddc8bb8b148013084c3f9849d02520ecc05580e11512002433786a50d5204ac43a80f909ae08e415880171cc6110c18d848305ea29f43fe87ff250212a49e48403079e077c2a280cf025e194c306944689071de4176848307a50ac627c84bd0561135e1d980f90022110c14783d307ba537c4098a0113f626d4618948909a2275225ec87502ba003c80784430636100c1ed82ed14fa1ff43ff8613095203c40ef448387ba537c196ce2b10690ac64d7899909ae2682095d5012b3a283c5088a131bee397c4d695292a62120ca2c40098fe6127409480ab01c254944208217001200540958445088608ec0fd83d10caa3b0417d80ff0c46183a095c0090032084c1d9849d02521fcc07c80ab01c25494236947b02aa54b433684df09f215642be812a83232c0458b8f5f0702082c19790a482575264a6f8cab065a06441fe83fb087210dc0958d5d1c6a36d2095ca47150e2af45dc40098fe6038409495251082084c055812b088a110c8ce82990012088481184f7107d00260ae8009254504ae109849d02520ecc3f980f901560ac443a80e12a4a2104a5c812b28f608840aa952d0cda137c27b80130636505c3ff928107ba0cb20c8d4df1cea291c5438abd15f206445a2432da9be204c6558a011bee1c0c6da822315f10ac63f982131cc9088601f803b0c2d084e3f9812901560384109861f097a465c11086a50d523fbc196854b1e6d08863089323056242b4110947b002a111407f44bd81c2084c30f87f3093a02ac25e86a50d520cb48d6844305262f0cb3392ef00de152410b8739292615dca6894ae897b187c307861109ea13cc1108295288646b42218c67178655dc154c2171f19088628780b32cf2110c15442138fe6127409480ab01c212f410986a50d523fbc19682210a97004422191ee844352bc3118220865b1aa435296790886003a110c999133e27b42eb899a84270384a928841065a084c00c8295013e085c27c81fb2a5a08ec004900e8427038410985490ec620fc110803e897b1fcc05580e10ae21fcc2a5421381c2084ca92449d81c202ac3f983a3025212f435286a9093a170c30f870f215619a48d68443062e1614305828f045e540a305cef902ba45b41ed821525d51616025846f04da27d40fa85848b870e8c732806906461c2c311804f04da09bc6048f8905d208bc2c2d3b707a5127607084bd0d521a9433780ab0fe60e8c09485850c3e1c3c78090ab235a110c18b829317860f4cb3383db0ef24bbc1ee849d0a923c541338a75247a07f4856873d0c26137c2e18819140226d47148c8916fd170e5c28b7d218221ea2c2c0e1097a1aa435280ab0fe60e8c2b8806906461c2c7f78623009e09b41378c092cf2494a2b8c6a90d4a19bc67591ad0c16110c5e185c32c5d12f607080ab0fe60e8c09484bd2a4a15c42c244bd81c202ac3f983a30252187c38793232156184425e90ad28f6111422191ac8ae3038405587f3074604a4a9285710a9702ac070854b1aaa0a5491a96770e6a153c22187b081a302e420180d090f72c541978b1515ce20ee1c18e088c1733ac8d68443052659e4a47855117621cec2e1c73d0ef2170c7148a1716fd170e5be928b16951616732857190ea0c8c385945e82570214041815b00fa04ac14c856b1a45152e0708de1025202aca928ced29d6523c196d67902ba11142218c6b2339084e33681550caa3b042a8803a825302ac22087f301c20e6465d80fd15020dcc7f981290d4a1834af792ef24820b8c1748bc307a60f6c9e4864b1de6130425484d510ea3992094c129015611043f9839901c23fcc65d80fd065a16141b9821328f63bcc10c8e6510ea12a4252831b07ba4f247c488130a82170c5008df71cde182c6cb85a6865b187c747932320ce0042109d66700de15249e98579246a2892094c0e101560e6465d80fd08822a041b98d3b1cf22abc7c495db0a9613dc32a864d02aa1fcc33685710aea15e42d38a210cd221d4191870b0fd902ae07080ab015e19bc3f9832d1a42188c094949f03e6544458c8c59160504a607080ab015e19bc3f9832d1a42188c35486a504260e9c41d887b1d8a04a243dca0113f624ac6188f6d2bb241ec59e94df128a2c5a094c129170920ee75b86350e3221ec690883b125228347b695d920f62cf458b8dd1128b0c6483e82192725) (ReplayFast.packedGroup 6 0x39fc73646cb80121fcc12285c50c4a1c3c365815d07a21ddca47859b04621934adb93828d97194432a8d410b36148a158c0090fe602ac15494c10cd20bd4a3d94b905621b7c7368ba50d961cbc3bbc5c50c4a53dc209864926ca148a365c7f31cda2e9436f94c10d961cbe26f8b8d101e0e7c50083731bee086438346cb8fe652e4a3d80ab29821cbc3248b8d101e0e7c5009241136a1b2c260472f974a5304326852f2b522ffc76146dfa9822e1452c8e6485630e74a2e8101155e13c4a4742a98fe600241588571093a0aa476282f30c5b1ddc1628a6d0c171cbc807449d8ae251eca5c8155277a127420b862d29b6523a2b8c06f0cae4f4a27dc04b097b0e9c0be42b180120bd431287f301560ac425e8419048a1714aea854f0cae4e0c53695670ef22fe439e84fb1cde2dfc73a8b3c89f71c3c291852b0986012c5c6929b16fd12f600487f301560bd4a3d81551e2a12f427d95d50a9e195c9c193bd082e4f5227dd1ad05262f0c1e992ef1bc10ac600487f301560bd431296a9056209142e295d50a9e195c9c18a6d2ace2fe439e8e650e1e148c29584c300963902158c7f32d52002405582f528f63c5425e8e650e7a55941bd82b106e512f6312870f073a517440583752baa1b7c53a800c85eb1fcc004969105ea19bc34a8699103246b43f083cf2982182a1e7c45317860a4c9778cd506f60dcc1cf8a9485eb1fccb4894b300121fccb488571079e13ec27e82f525590f3e7c683cf0f720aa476284dd05261ddc16182c5144252f495184bc879f52e470b83cf09ae3bec7c082f525de37427c6cf8d0f720aa476284dd05261ddc16182c514424a8cadd4f8da972385c1e784d7052a3e049c182f525de56da2b8c0090fe65a4405584d70cb64e0c14682f5048a15c4a5c84170c5a1274aa442f5a7060a3432d865705ea153c2b884170e713e0ea168f050e6d3d7e73f89bc9ebb540c1e983db057a54827a8d4c1295a3cde5c28a5926a62d2a67eccfd0e7a559ca6046d590ee189437389611fad079e2e586d52792079c82d80709e3b27d403894872a0a523c27891ac9337266cab187ab1e0f14445734cfd809a33f44c68b8daac62e342884cfd96fa51d4261953e84bf1c2478b825f06261fac3f682ed232233f24cfd243133e11a277cc7091e2e097c189879f0fd51ee632b85492b12490c3dc84689dbf4a444a89476855311a434c815b23fe0aa409d4ec5a96e559c23493830d324f4a402c3f5060e088c4024ec196b62cf458b8ae9157f0fd455f4e7fa9822e947378e649ceb41b45804e6f906e2834632881107ea56a2732cb7d167641b457f4239967608e4731c32f1f7939765ad8b3d170a2ba44f383f5065e3f9a371c6250e1e012c4ba83a724da1b8c93b44f18b8a13c481194f69c8339f4a114e2b965e2c146748ad69c2f1a640704de1a972021c24e807f1ba3524c6cdc21121e618b26cbd0a727d23d248a88f411ae30374064838300860cbc11190dc9aab355421d89b1181a33c478e419196b62d3427381909aab2c1c5a2917715e1350e94a8699107d1b86439870b0dc225d40274d3b96b22e145a58a59253134861ee8d179e0e20e2689cbbf129e32ac5074ced801a0f6a656caef166a45dc5824cab936a10ea64cccaf168a5a0437f4c67969a2cf458b8b0107ea0dfc1978df492cb259431486e4979301e41fa8a7c977f2efc5964bbb8cde1a5434c8bafa7d2226c7a44a7d965e4cbc5964a4796b24cbc5a54a25a14e3d049f4923f1e91285e19282b3057a0f4a4f8c5c91e961b949c1910f2aa927be7a0959b25c927ae161821493ab105c87749af8106021c17692ef07b60f4c13481550c59267e17287ea93372d6c58b87ab15d12596375963d0ca10c4e972930d27d24fd48a892c5214d079e18981e6928b21dc4b083a503b618a493b82638e2a098c254487b8746569a41fc3a503b63d4240ccb5b20fe2d345bf8d5f250e358a3f0c17f2afa558c50785db21b51ec61ce8c5318120dd2369c91b1c35182eace8a0f141a37dc63295328baf2e94a6094548b87176c5844585ad22195c9c193c90ae2111422191ad05eb1064ab395bd0e7a1de468982f48ae34e0c3698efb079d152e5ee92ad291e0a5400496912cce59dc76f8efb0ae61cf43bc83dd29060bd431485111b9622dc294c32f22f514467428ae289af2f7432695d527a60f3c0088bbb28a20b04a6d44bd93d627b44f889ef0bb6315224ec551255a4e0c88793d489073a149d643cfa91e1544956865709ba29b4510968309f90bd65ad932f16990b662ed8c5c85630e7c00642a9aace0a3488783d884732e9468b417f9f7e2c5a095c32f06fe057a070c0e102b652e4b0a807c81c3020c0428e408157056c22a916d2706587a004c0e100121a9c05791b50fe602ac095885b1a8655bc42540ab8d4e1fcc288817f0ff220b4425845908ae2fe40558bae82ff02145ef845b1eba509a095c085211d02ae2cf883e801303840558009015e19bc35286a90fe604ac30f817f10ea1c2411c80690a52527ca8881f3063657a45768b0322ee2c8c3cf936e82ff187c3f9866f195a46b40bf94a90e1e0c5ca5482a91d6e2cac5bf8b85162e0fac66c8a01136a22dc644917b03fa11bc57442a9a9523adcaf18fbf141e28344da8985116e37dc63282b116fa0aa465f804b09be0ab2158ccd92b65))) (q (q (ReplayFast.packedGroup 6 0x4fa455f90a6807b116c22c841928a63a4474a8013001e4c347a0880500350036004800d02ea1a4c057400d8fe6002400686930c363d8430880ab007a21dc03d9323241e56548dd8443013d01ee34986110156394417d865727064f2414883d30882110c43e919d03b61654376403d80120034349861b0c2200f403d8709077101ee00680090c361a4c01e93230c2202ac8dd807b1ec213cc3f980f90832510492182e5027623547af870f074e4bc209dc57128ae559c536806b082e182a07cc17f0d26184405591bb297212741108669051e3d741179341137a3164ad440ab82b606bca3d407b8fe63a3c7be80fd2a1258241088d9b07a500f600680090d263d8426f861b0c220ecc3f98e5105f6195c32d93830caa0a440ad803d10fa01ec1588f8301f2358405583f5195901ee32a815b1ea256bc24e403d801200343498f6105f619540ad861b1ca24e0c148865b09be18443f9909b03ba00f44398f830dda16a42e4919d00f2114c1e983dd00f602ae4098a01136a37dc21d8caf0df901ee5a58b8514b22bfc5738043231500f6004800d0d263d8417d865502b6186c7289383052218443f9803d048a2fe41b893ab143607ecadb94c103fa378c36f403d8fe61a4c7b082fb0caa056c30d8e5127060a4426f83d3093a0f74a608f37102a28044da803d08764454578403d873a01e427b9660801b1fcc004803d10ee003403d866f0d2a1a6405586251f8205fc8d681e70daa1ffc94083dd2792195c37781db133502ae055844327d245447a485db09ce4212055c3b30fe604ec3708d3901f228948f780aa827721dcb48817f103246b44a295630a221eac1ee83d310f60a4c055407b807a0034004887707661fcc03d86250dce483caca809f088a110c8d685c50dca1bb49c181db19f9027e9e4947b297208c41e9815b02aa19a43b78f1c80f700f400683b30fe6002403d8a8901f204ec6a180ab013e515c3b28231255611146cb40ab832202ac6aa42318ae2599a09dc3b3007a00343f9807b01f200240bf898d0bae161409d84450a9501ee01e800d0fe60024370817f065e01ec20c84450276531cab185db11de13c209dc58509ad01ee004803d0fe61b84b4883a328f6055403d93c900e20c74b52407b8ae252ca006c00910ee11041cc8cbb06e6003403d86950d3257ba03dc3990882002443b82a900f6076c313959527921292006c2e905c60f6c25481db001901ee1cc8441001221dca3d82a91e2a25840ed86291ce6098c099403d8fe6002411c8873007a1a5434c807b0276189438485d1101649b44cf8231075204947078fb3270508c6384899f1df2097a09dc07b001200f434c86950cde08e41d987f302762eec07c8a9d1a2647bc95584190e7a3c1468b83dd20b504ee03d8009007a1a6434a866f047221cc3f9870b0562013c1898319027608c44cf94412486173c13484b705861dd2118c3190e161fcc4d78235232212da09dd1ef25560a4c20c873d1e0a551c7608d21272d01ee004803d0d2a08e4439807b0c4a1c242e8880b27a249b203dc009007a1a5434c80790cde08e43f98bbb1ba6114c69d807b16b62d345bc94612c52263a03dc7f31a7641246558a0f106a01ec1cf80ab8f1a4cda03dc373043218b203cc3cf027500f611c83b30fe6002403d80ab007a01e407c8d61177e32b465584d107ea369c54c4079807a002411c80ab0fe601ec439870b0562013c11882f508323b04241865b27060c7c03c87790fca0b0c20b82b904d20f640ad944089070ac438588730ca2056cb1e846928821ba418c935a85eb0ac438588730fe651ec0ad81552c7a08d418985c912ca1bb49c18801063e09bc1618f4a846b0c644d787e513c227543ba4231a5c62d2c5ac832f1a3900f60048239015601ec118803d083208d461d8079195e32ac500878d17e101e65e480790e8e0fd459a42358fe608d201ec009047202ac01e8231010e285c24183750fe601ec11a82f528f5120e43987ff100227c217ac00d073e0dcc10c864a846b2d2c5ac961909a2580a055c709091500f63f9807b001202ac11882f508a652e4a3d823910e613f424182a92c7a003440086ed0dd20dec2e78649046a1374260803c890708c43f9807b001202ac17a8453073e419c50c837301a608642418b5b20fe49cc5a644838fe6120c325cc990c5b10ec4d88c0d0e061bfc2738f328907586467d42f580264c349728011001e3d04b3e89a084630024055823910e61c2c1e782b1091604ec2e482f502ba58f400686eb18a6195c9c1823109ba0c7cb4187ea85eb194432a9383063e34d2154d06b28f504ee8dd87b080f708e41d987f30012027c2b882a928ae0a343b293d517624aac39a841309fe1de48b9813b056203e463389ef02b6038403d83d8856321cc38589748277027c189815b01c204ec20c828d0eca551c1ec87351d820f743bc8078855300246e980ab002646ec7c484ff09b61ec41bb9173073e289211cc7f300120bd4154866f0d2a1a648d682b11fea0f3c0bf86e3065e08e472e43cf873a39e2158c6990fe61a548d683cf05260ac43dc8ec5248618b2158c3d307b60554323864b082e3b7a154c7f305520ac40bf832f047241fc5bf8b3d1cee2e1211cc17f2ac6176c11c88ef090613c6507957885630aa433482f50fe6002405582b10832114c12284f10d96) (ReplayFast.packedGroup 6 0x31c4503889d13f624dc500892b07ca0bcc24e8b57108e10645628a8f149e020c5898337078a4c2c09a8ae50ca203fc8e78d41005a48e457e92c9169218840258bd30a5a1f5c78d40ff8caa11645938b39010619a4617860f005a48e408f812105ea2bf2078c84b10a21e8c440403b8c1621ec07f8b270c1613745ab8b6d0106021c59c803b2d2611743d392ef27361cc43ba84bf185e034c07b8ae506620f7c6588932807713745ab843b0c16020c01d80f1100a4382078c03b0c1620645b684dd16ae03fc59c8b2716260cdc20d802d09be03c430880d304024b0c209852d0082207c57e804b15ca07141c38112903f2c4c944923881e300ec07f8b6d09ba2d5c59c8b271626106c40f403b8c1613745ab80ff08761e9c77a91cf108e020c0438f6f09f218cc61780f1118a00ea21dc0ff1672182c40c84dd16ae2db45938b751626106c5bd8083010e3d545a4828f0876184440fc6210e4b37ec572428f802e227a07fc60b08b2212c42882ed01fe207c8ab40ff8c1613743928b3916ae20645b68b13299e0cbc07f898711a6248481f8b1316f627e45ba877b010e05d45628a8f149e020c39f8f55282a2d24767889f21c22b948ac807f09be188409a828f1c3a3aa430883dd138e034c70d9203004503fe30584dd0e4a2d5c40c8b6d1cbe2f8c07f4775810e10ec3ba807e918b206cad048058f4e214442382eb100a52da15dce5b165903fe22c8ef50ef2021c30589f902ea020c37e84df185e183c87080ff1c1636bc388811f0242381c15d8af91f9a2bea44fc4f321c11376164860b0c6a17e426e805113f2116444f867c902b2e045ba85db158a2a3c52784831aba495c500833b0672340c917887d1172461c96d467d97022dd45b68ac5151e17e45bd88151d02391c3a086790cfa280c44989cf12ee44747b9489f8f46214243ec67d240113762fc84dd00a121ee227847089bb182c40c84dd16721c9622c847089bb17e402882c90c6a27e422c8b6d16ea00065bd877b158a2a3c52783b30bb61cfc000867d0cf22e3c83b89dd20661ef43df830520761c9482f8c4b13a100065bd877b0766176c72684dd1872417c00048198f462fb21f0c3e1176d20169d388212be1182e006860b1d611a9e0198e9e8c171a9c30589f900a1182e006860b089e1a9c3378051100a356440acb7517022d5c5bd8e4718ca1372402c859089e10141e982ed1091182e00686a700a2201428086a70c161ed4164866f23ae2a3c5628b7516da2d5c59c8b810bb635745008a05130a340c4d68fad217e1afc4b684ed174d201635380510c161a9c33791d716ae2d245c0926528b51f865308ae48c1700343538b7516da2ce4028845907662dec3bd866f0d4e2d5c87485db059218d4726800109bb1dec2ed8e4d09d613b45628a4f131e26fc82384dd176500065bd873f0ef62b1452789b3115643ec3d48d8b000201744588977121e09fc393860b0de51f7666484a68f732db45938b8116722b94aac91c5220d1ec633486548f57116c4284777809609a23bac45d2b851d966eb8a9e8e5f0c64a3c46e38ea2227a36fce350e051b2e042854f0e61127624e8850875b0eb413346698b3612fc8ac465b87423d5a325c72117fa5392316c7411406273c7b9460b8b0e44722b0c5610d7d175e5328afc8b0b113c3d3884c8ae30e0458945559efe437a2a5d2ad0c9a19442a4814f1e0a564a28bcef5108e114444044fda55a194427c81a9185d13ee10c870287db0fb48e2938c89e3509ca5d44898912455a26ec0d304322fac1bd8b12851f0044147945307a5135e22e8ba2896f2dd45bd873f16922d5c5ba8b6d1c5a2dea24ec847089e2202245ce3b1641120e5ba8747170110ee100855522b201b42b64417838611ea195c32f07ea0caa1dcc3f502550ea61fa8b97065e0dfc8624371884a461c8c7432ba18a2e5a15dc2bb25de37f2189c4650bc90bd673d846118124c0a15cc15b0553116c1214291925635d2131cbc11eb5090e041824284bf0acc14c42459676109c58a4243a44e0f6a11cc125009908d65718afb13462d1a118c96110ee189429586e7009908864da86f9069223ba108c32f1189079e14687650e6905d60ae817517b906460368f5882eb090c72240f98efa1cfc057c7212c2220da04fc0130022088203dcb4d1602268c574400d8012003428b885d0d2e476c05791b508b2116c3f98411007a42d4a8a8d0f07ea514c74a8013001e01ec4d0832f06fe0ac43a38eb31e8100f600684110fe6002434b80af0766476c42e884708ae11648da8517013e189401e85c50f4a167c37286ed0ede19549c1815d07a250fc1e6963d09f60cac16381fd015629cc5548aef160a10f459b40ab87ea03e201ec45b08b246ec007803d09f601ea04fc00d08221fcc004869710ba211c3bc80af23b6115c20c91b50a2e02ac04f87a50b3e166431494c10ede193432a86ed14fa195c9c1815d07a20f340db83f509ba5a0c5cb8a07113a4ff423e88fb05ee533209dc9df140237347238af881f353047d440ab88b611647a494530026003c98693e900361d44997409f88ae1a5c423877908b601ec3d2859f0b3253043b787dd14fa291c9c183f5172e280450388b7113a02ac32a841907a20f3404f40ab93ce394a04fc47905ee0b1c0fe8e1b28360d6a03dc45b08b210647488e95261a)) (q (ReplayFast.packedGroup 6 0x19649c8410188ae4f7c2cf85a31dee57d2052c90b12e2029201dc0010d2e00ec0a9810100a1054eaa58c96820300ec000869708b2212a01dc08300021a5c430886510ae00ec5ba8b8116f62ce43a080e1026a040459392b323ca280c58989cf08ba5a4c178939b1ee614bc39841018076000442b8b8110c22dec5ba874108b2391c77a8a0114061de46fb89cf0e4214bcafa94c31ded038600086970ca21ec436c860e8163000434b8c2f2cf6183a01dc05100021a5c01d969305da1de422e885710ca21841ed810116ea55045c0403b96ea00044308b7b10ae2e045898e4714020cbc8214003839e2aca000c00d0002182c05880e10076000c0a990df02ea30bc0d78ef50f362dec07e8b2716260cdc07a8ae517021d4494d91b10bda0fac1c1815e82a71e940a9417584c600ec86f800101c2117c77a879b02e9098e01d90df01c22db40588b8100062c9c000860b162605d46ac879b0a962ce43a28f8518e213e45038791113a4c2c572417589be02c45c080010c16145c3bc86e316f503860588b81000600043058b7501c2294477a841902ea30bc2c7852f04c62dec6ac881501ee1ee2131c62d1c8d05d600080e116ea02c45c084f52a0d03865ba80010076182c86f82b91dea1de43d687b51ab22ce40588b6d1702000c5938c71140a26b450189cf07ca062c5628a8f0002182c9d992a718022d2413d852f0f22193432a8ae51082053c0e280710d9215642bf8ba68163000c5938b6d0002182c058896b16f6038493187a50a9e4cac6358b9f08325a1c2c7813510422ce426f84f50e6e0f7c1988b4904e20f0472d40e18162000c5b680010076182c86f80e108be3bd43bc80fd185e137c7248b39164e05d43c88ae51a9e0dd410c837d07be03241988c0f0e0105d622f84fc81c3437c5938b1301c230bc07a81af15ca11c47218b3881c32c4c59391eb1672106c26f90df12d62dec07087790dfa27144b48e5b16921e4439240e1a1be19f477a40b180062c9c5b680010c1602c45288ef5108e106442c8b39102a038461780f70e49038652887aa8163000401d860b21be0ae421d40038076182c001845727be212c3bc80b1170203845ba84b70f422dec4408e470e8228045018df7139e1c8c1388669091102c622b884b27be19e43eb84c88007000c000803b016215543d2854f18d6498c3af8c0502aa05741e8881913b102c60018b810002182c5ba8483016235640ba808509ba355c5a4828f21c2005413144dd89ea55ca058c0031702357450189cf000200ec3058b7b1d423c0c3bc8b49180214bc32a815b02ba437c2d190e080072db4000803b0c1602c433c8b7516f61cfc26e8c2f0c1e000c86f8f5516921884402400381a6000c59c845b17be056c35680f50ef219543288ae50a5e20941eb8e9704e2233c455872689bb2dec33c8b7509ba3d5427a8b4882a731ac5cf86cb02a619b240ccf051761098e01d860b01022f74420829904c64a8a40aca511cf63bd2402d0e1215a2f7432a881d0b3e20b23d5c59b0f56211a3ebc59f0f57207432644fd89fa212a3c8c0f523c113f640e84fc85772ccc15d8b36857306bc0d587b1185d027e007809e82eb000401d860b02ea0ae404f443b88763bd2000c00100a11dd605d8f108e8b214492a884a8e871e1c818467d908e20749c84001800200ec30586790cfa155233cc67921be116c8fe87aa8cfb1e942a78b9d0caa21040aa931e81c30d7422b926301c23a52336d4490cd919e63d288470a9e2e74b268821051a1cda000c0510cf2000431a84471ab22e045ba8b5716f619f43a08e4708ca280a389c46f03ea08f233cc0010c16014433c8b1327be115c42588810f4212da33cc00116da2d5c33c898f022618d45ba8b810bb62a3c52788151aba1e445008a03130a48bc4e78dc712e2447460044b78076182c25b90de8cf32e04b148b748cd3086437f44b782b6116ca3d42b98572056c00c91588003182c0008051000721648f940018006014430593df1f2e1de459c863516f6115c5ba8b5716da2a3c52784b70002140439f941505fe119457e87bf130e234c49089df1d9e37dc5728bb30736086493e44c9a7be115c21dd1b30f59000e01d860b00a2000c5bd80b190aa1ab43894003a99e01445ab8b1316ea02c4494898f137e27745ba8b6d0bb621f4305803b0f6a13742be8b39158a2a3c527832f0006262c492903f0ef612748498fa5171e1ef43a18bb6800715f4001414987e211e2001c5db20be0cbc43e877b08761dec97a8365000600148b2822b099237dc4ef849c816330e43bd8b3916ae2b1452780b11326265c5f189311c3a424c679923b2142461a058cb570bb630e45b6905f00a20ecc31a887d065e26cc3da85db158a293c87d91e31b16038c0618891029202c226ec7ad0f56437a089c4ed0225127618287450f7d10ee8128c770bb621f42118b8f02421d0c7ef4121a04a31dc3df87bd23ce40ea089c679217d03fe903850c81e313445a4403b801a020c043860b09ba2d5c01d8b8101e2113c6ac884b10a22dec3d392ef05da2dd4a8f8e470e82280c4e78f730a5e03fc244939b0e6103fe6ac8b7b089e21443d38b750e82391c50189cf1ee614bc3bc8a011bee03fc60c858e81ff020c3bc808702ea306487040f18076182c078845d167200ec5b68b810c1613740788459164e) (ReplayFast.packedGroup 6 0x45440008ab71f12004c008800f0072143c7a085011ae2429c41f87d50ce22eba355c2130026004400787091e92000455b85dd09a228f484042139f12004c008800f0072084c287c70b18a1084e9fa800d156e084c28793e90d0a2eba287c2131e920044009800f001a2adc2ee8f41007246ec4d190a7074a188c0be4213a7ea003455b80110026003c0059151007e00e441291970d6a429c6e793e90c3e143a005c0130022003c00583990d55002e0088013001e2104109839d105a429c064803f0072219c9f4800d0016209430f86b50c1d002e55b85dd1e82002c7a44867908220b485392e527ea003455b86850bb603240088013001e00fc01c8d0109ce3d2441289830fa92096312882490834b9441690a7071a004c008800f0002216c8e98ab7132a1f04208482d80260044007839f0d552096384917c904701ac14693a6830f061c335482193ea27cc13247958f2a20d240fcf0316c9077637286ed030207723c7c5370f1e1c8240cc8770c4a1b9a40ac00116162cc45b08b5f0f362a42402cab500022b323ebcc650bba204c1a389e88f7319ec3388b1700022c2a3d8c783252e33c21f1c71300021c021f0c3e307c11eae5c2867516c91d663ac8d0c8ebf30c47ca4759941e24ac6818f191b851d162ed8b508e6341fc00084708e4f41ec85d95388e4b3e4c58a47139eee2e12380cb650e8e2d7a371c4d116951b662e782e68d9742ec7cf46b78d3e45c2359d2df02291ab65c296a910691a5e1198aa4852334242138291141d19f63a988668cf301945b3466d9c3e12447f94669930a00348bf8b668c5b13842728b9084930cbc4d889bb175224144928f47049204241ab460b895e13ba2f6d00106ee0dd434f869b1811163e48e89e922460d6c19a855591060fcc6b545178ce2226c5a3870f0c56012c28b8b1111362d1c2f1832f210a42042a5c4df25ed145e33883a70a961fcc1ba8b7d01a6145a2a5c39f0ce21aec3f98b7d1136145c5a380d31e2e18ac78681a509223e4228bc5e3208e263c61c8c6513d247b415ac3471025034615a80d089fb06c4264426d84da09ac18e821489e30e84025871304d913767428b6089931acc00086b6896f07547a144b396f62ecc5ba40b5800202d2244c5f108e317742ed8b4e87ef021c041831704da302425042f5aac62d6a120c5990b4a1bb20bac32505c20b941e94153870a088c5f98e06823f17745b34101930e30e44b389a70a1a481c36440e1801a0e7458b832f074e2ba41d18b3d16ce17743f98b8507ea3de2058c7f31709027e1fa84271ab6488c1208a06807711b4afb402d871a48a2000c00d00021a5c01d802d0f4a44a44e9884710c256f2016c02d00021a5c01d809f16ae2524423884b16721e9c3cd90df08b6117c0ba8b271626047c5c0402d8002215c0a98b2717022194430803b0d2e00b425980e102021de486f818b16ae2ce41f28b7b158a293c3a8969f190a20445eb8be31402322437e904303d65992016c00110ae2e040a98b2710ca2ce401d8b13066e00b486f82f50162398406980f5125236441e8c38715c90bd6000885702a60142153c9851b7d047e0c583e516f61de47748b7b158a2a3c5278751104500b6000885702a62c9c589833710ca2ce45c0886116f600ec34b80830f4e214473089291296290457e802d00a202c40698d9106fa0e1c17a8ae50096047c7b74153807627e42aa409f80021a5c64b8153013e06bc0d58ca1185e195430c82fa82eb05d4000425b8b8a3c22080c0010d2e038405880fd013d03863d396928163000434b8ca1185e186436c92ad09f100ee058803b01c254545bd40e1807602c404280010d2e1ed40708c97108e0a9cab7859f0b4610ec12d40e196ea00ec05887b501c22e043a0877b0afa2a3c52780010d2e18d45ab81012cfe10ec59c8b2708e24acc19f833d099104065898b570bb62dd43da80e117021d04080931d164d040605880010d2e04048f98b388203293c5ba87b501c22e045ab847106720cec1d98a8f096e1ed40708b7517020ecc5ab8ac5151e293c1fb40e180021a5cb4a40b180762dd4000886110ca215c5bd8b3917021d0424480b102022c9c95983d114061b644e795e12be902c624480e116ea000442b8b8110c22dec432803b010a1a5c40a815d0162137c94689bf1c3912265278b75007600044308b7b10ae2e045ab84710ef61d042be8a8f0c6a13745008a03136a37dc4e78f730e4607c42788b27067e1222278cb75007600044308b7b10ca2ce442b8b8116ae11c43a0877b09ba280c4e7872303e228047b989b50afa18d41d98e5f0de611943ac911d29b209fa26ec00110ae2e045ba88611c8e2dea264ca01140626d46fb89cf09123dca25bc7410ef6280c4e787231cbe28046fb916521261d647ba44898de645947d5911c87ef3c9c89592d107ee35ac483888309d61dec3a08e1d137e37dc45589df0e46301cacb44718bb61d048d842b98b5234fa01dc03b00021a5c86f847109120ae464b44898076437c23886ad00a111c601d90df00021a5c430847109e20382238cb750002215c5c0886116f61d044328b3900761a5c5ab85db08e22c9c9598a010f5a503a238c03b21be116c00088610d2e4f2a12dcc2f0c3a096a21dc45710950f4600086972ad63dba080c0010d2e04021e0c5b90f79098e31386e482eb)))) (q (q (q (ReplayFast.packedGroup 6 0x6c40084ab78f3a1e7c008458f8716082c4d9891d1a161bdc03383570aca132c3f7858e8f7b06940d1837a8f0b1e14b3187bc8e0b021438249278702249a1d6c70d0759249e1978d0b124e2f42559c3371bcd2a9639a859f0e712a767318d08953306cc0084a6587ea2f32530c395197529462299246948f00347d04a418c56012c387817d1e1a005c7c8808509fe0ab251ec4cb09a600946fb85dd197a1e0c65f88ef2c9e20d40f78a0d142225544558e5f20ea18ec81280ad0b0e222c48589710a7a1cfc63c8c031a9a301a518c5dd16c22d947818b40944b2d1c7428b4a903f207c5b04a21936a2614477896da676302a234cdc9168d06ae1ec83d3035611a24acc7831c3115fe4b686bf028a15fc4ac4a1b965e2c148d28ad693af26cc61c89d6942f2d448d18ade93f3116c22c801093e72b4c19788f093e316dc73849ef865e40324f6c6751c5120ee197883a81df21ccace800d107220d463f84190ef20dd45e180ef01e6004403e854d14da01b40c892d293cf4a4c40749e1852a0f624ecd039101d275643c8ace93a711442278010890f121c9f549bd836249da040c445002101fe0d98eae80fb01f4040807f002126be9e48445094d26861d286231015266e3a880b09333188c07b8613200618424cbc68516c926564388c4f094925d65c0832d170525ce5b08b5515c62dac5be8671038a388a3bbc5d11d790eb63bb83ac92d70acc1934965963a0cdc58449498bba46c24a3cb3d00022cc24a2c95313f524b6025900101ee37b40d38f9092071ac4357801091f700cc01a8f4714d5235641a82dd1071234e1d08c7c918b16dc1f3489f80221a8499048918bba1a14727488190ee202a420cb4715c63c5c57d480395362a7c5628f1715591ff6499852916091f5622f80108e2b2cc45328af48e0b021c23446fb89a22b62355d21316fd12f62db8fec86e336fc5a7436b8096434a19ccc3112a6484a194ccdf1b910ae68a08b0e84272c6c59f8ad90df62c1a0ffc85f1c424cac0dfd1c30015054e66787970b1a1c12062c333066a222c7fe9655117100fe220837a80730afc194402f922606fc167402d8a921d9c32e8b891c21006e87c86c28027177462040118016437a007c3230e1a3b92005c2b9007e4b9401787d500260044007800b0c52429c51e801a801700fc0098011001e002c4cc80130022003c01c91bb005a12f4853402d802600440078a3d25ca006e10993e90fe600b4986400b84264fa40008ab70bc600fc9728011001e004c0058e951b722652005c011001e004c005801b04264fa401f92e5060e000455b85e3005e1f5442e8973128e0e1411180c501c6039419c907d0832108c424884b0ef219bc1b4918703fe054a1b4ce930e090ce6111892d120209261058246818b088c01f92e5070a004400780130016006c10993e9060e000455b85e3005e1f5442e8973128e031447986030c0219bc3438249125a24ac72f894d1096211c20c877908fe1f0c0db915a84930da41b5833b0672446a062c223070a240c497824706d20dac0f5833b08460dc201fc02f0faa031415c82130022003c009800b003600e48dd803f10323d0462b820b22a220fc1c08223214e09246448410807f004c008800f007e084c9f48001156e178c005803923763e247a4871509ce34bc51890a722a235ec4c784d1185100fe43b82130022004c007803f0072258440583a32612289215cc00b0fe646b2062c7fd005e1f54312862923763e2415c86ab01890ae69fa821327d20044009800f005e1f542ed86251e92002c00d800d156e1a1472a40c58426004c008800f00723e246cb83a304d900be10993e9005e000455b867110823d2435d800b0022004c007803f007246ec15c82ad0c56031485392e5234a315c4f642b984264fa40178001156e19c42f188411e921aec26491bb0026004400782b90c56200c85380c525ca47cc4ca8c5714c2454215cc8411e920ae4017800b0822004c008800f003600fc01c91af10f70f9c776929a857300bc4208f4904261aec2648011001e004c005801b007e00e43bc8dd5261a211c42f92e5018a0ab438791af1e82203c94d8a030986397c15c8524818b00bc000821327d22adc33885e310823d243158983214d00be008800f0026002c00d93f50f06084c9f493f50cf620d450780c51bee00ba062c2130bb64fa2017c21327d2459433d8011001e004c005801b12e6251c01791bb1f1220d46828a0f141a28444da8d031cbe180437f8beb13da40cc89191e31f5e27a44ca80a918a60dec1bb88831e8211041be839f1ad6082c972858f018a429a109c2130c3e3d24420c0110026003c005801b001a2adc2ee87f31d0e4c323acc98522fd1aae1cc844d06f1084e008947e80172104005915127d20044009800f007e00e43558f49104a084c97287d50bb6220431590a70eb24fd4000887b156d22060088013001e00fc01c86ab1e921c2498448418d563d2438480110026003c01f803910811d6633d875890f719c46ed48679af60cbc832482d8bba37c47ca46ab89a2002c8a8800d156e177419790808427002c8a880110026003c01f80390426000455b86ab065e20b49f485dd10824c6c7a448418c3e4c22416c21300022adc00591510022004c007803f007220b47a48825232e1f548538671234920b62fc82130016) (ReplayFast.packedGroup 6 0x90a03ec15100f9055e0ab807c81f703ec03e40cd819a01f2067c15d00f9005e00b80ce82c3005c0b04015802a058a6e8c01502c136ce22f8c08870f13d4310861486570e1c064832a9a3f2e14b548245106d25ce01e89728d5b1eac3564bff807a2b8a497c47116ca2c54ab68ae716b224bc06e86851bb12fd60ec9086848b09145c2400b9206439c0054bb990be3884423884b0f4a1144005497392e62cda540d5c70c02357c06e8ad8913f35dc22f889e94eb21744a8845b08b2227a4a8c85d109621243d38ace923f2a04557807c91bb184430b861909f111a68078010861b186468f40b7888247d44fb84052502128c252874f12d60acc0388cbb155e02dc03e829922221d9cb2c8950825717e435d8671061a51ba01ec12b168e11a43148b6b0c462d5401e8b610ce2226a234c7f3007a2d842ee812b168e11a458886ab865e4c6a234c6ab059e2cdc01e8b6116fa04ac514846882fb03dc1cf8a8925ae05f2355cb7d007a2d840958b470d56237448f8b55133217b607b83a50bd9289607b85ec923f2dfc27386851e5634043eb898e91bb2c441978b7f007a2d842ee812b1449210685788128d572cdc5bf803d16c22df42ee812b1ab628046818c5516220e7c355841906ea3fcc0698b550d0a548a355cb7d166e2dfc01e8b610bba356c62a8b1113f630c492288392c6e2d52186c00116c104ae6e880ef020a04ac3558b1082a7088c47e8929137e2834123921b2cae054c18646ab865e14045608a4b0fe62df42ee89e911de46c447e8a0d133a28043ad875d10263cd4ad983dd115a2294023851715f6210440c885f0d562daa28bc2230702452a095c0ef02560b3e1d2885f089a0dcc42588491ec61694977412b825618ac07783a50fe62df431a8b7f059e145ca538cbb01a62dac5aa83b717ea263a28bc62b01de04ac1678b5516fe2bec1d287f316fa2b045458a4b10ee076c28b94a508822ffc1b984a908024f6228bc6850bc6082c1988faf17fa1fc460e89bf122224944d896572cea18f486188dd2c8e05045dc42cf874a1fcc07b8cbb0bda52a2095c0ef1e2e206442f8b6b0cda145a077c62b166e44bc4068dd5074e3c5c0958b11007a0fd45b08db30bba204c5b58a0113f621744778c3116fe0cc4a5280ef0cde1a148008b54825744bc01e8b611baa08fc59b8a8b14960fd4197837f1ab604ac5b98a01140e02ec106820511de227453a9009036e245c1674385870a0cbc48f4dd595f644bc59b8ac11516292c1fa838b041659a401e8dd516c1375e93e845710ba212c42486a30d424bba6eac5dd102628045b988b7229e472c19a8dd3a3520d6a6e8c03d16c12eb631e863b02d212c45d64c838cf6371c4c08c39130a30c44d38a01107223547fc8813212e250248fc20b123d006e33d8981187226146188c83134e3b5c76a88d500351b4e197820b183a1b4a666c32f22a52fd65b08b7d18721f5c2444b73999a0d4a48fd22307ea247a336cdd116fe1aec1d3800d16c219d42ee8dd30e1e2fd4780804b0cda2c441978e6913d237a44788b73141a2c944888c7f24264edc6454dd3801a2d842ee86230d7611a44c08c4b183a2ff41978b2516224ed45c3900108aa44126e8c7f316fa2b8c5bf800d16c245fc2ee8981130a42cc6188953140252946f292129b87436c5884db38d7624b428bc51716a916ce3878b7f0b662c026cecef116e108564f5821500de36723dccb0d0f722c22317c0690dc218ba664c4ab0946069466442b985722c1a6d7c45b00211eb622b843b10921694a1387ad275e0bb48ab83db081202dc0b042ef865e36ba11dc2ef0475289698d8a249b5f2bbc8f88b349b4f1a744234d9b865e365e1c5809e984f309c5cc4cc195d22cf49108cc11ac936461978c409a432d9c5748d21162d35c64d18af69ac310c48754d5d9aca1bec2f742b786420adc81e4d3f95ce34fc5a54d59ab522cea6aac1a50ba9350e7838ae89a7f268c57f4d3b8d5e4e1a69ccd6515ad27c65be8b3b15ce2dbc4f88b4a9a6b2b5c8998b309a5f1e943d380109a430cbc0094c6195ba2d045858c6115e9337e66f89f0931326248bf4d17963e45fc56a47afa83a1eba29bc53727892ff619888f0917f22fc5684a9586ea0dcc5fe8a949a271984627437982360de2686cec70021342620d8ab299fb177456e49e380de01ac33389e299f712640e78ab7299533565958b3d1b722c02656cb1d165e36e45794cab96362bc46dc8b2c99432bac56989a3160d32661908d9c990b021404187b298fb47346358e8b0fa902e605c807c98d7502456791b298cf21240d9884698a7004426487a317ed314656b8aef13462cb261bcd51163530be1988b2a92df10c4a8545fb9d6e23ba04cc85f013116262c4827f121e25bc03a868b0bf530a60ed8879095504a6041812898330c6c22784a887af31944aa88130c7a0f7409a83d6981f1d1c57c4c05971a2122600c3db03f20ba411b4bff89424c3c9ec837297e72fcc24b4bfd802a08da5f9c40b26f92f7e18d9430977734c48f48bba97bb302c58d4bd383b62f3631386ee8aab28d4033855506b5274648889d0979327dc5894bbf90e220ba5ddc6a100212ec69958d771d6a00425d7cc371b652e9e90a863c973f06cc2644b9d864a1f9a567c6a1159d2e362d284c8864f129425582e5064d2b3e3518010957f)) (q (ReplayFast.packedGroup 6 0x20c443a870b07460c8c728926b0fda06dc3bc85a91969390640684831ed6390472a88190dc139064068483001a1c047b591971c82360a72acc0f101a120c00687010bba3dac43a873d186e01344d18d830e1217446938625241e1f8c7cd87b29ca73dac40684830cde394c389800d0e0219d42ee8de7241e360c3708e41181e268c61b4e539ed62034241866f10ea47cc01d80010e0217747298de7241e360c26885ef130a28044fe4e53901a3dac241866f10ea47cc667803a9ca30c8c9358e0b05e612a2727c879064639162e893849c87172470b4e4189a2465c1d285dd05622a248ef80bb0bea261c5eb9488837f426469d81be9c770cbc63785288ebf1d7c4fd4e3590c23afc716cacf108d38a63fd83749c3f178c79185fe9c2f218ca894e11901a333c2414e0b8fca3d2c3d94ccf901a382c667909f181d382e4068e110e26385c66b8e1f2c26382c711c00d0e01387e4068e110e263dac385873d064621d43f685a9001a1c0433a8fb69c23203400087010bba42ca705ce111c160e3461b4e178d7637b47b5870b07d61cf4196912d0ef2584c43a926a9c17382c708cf6b101a188c6f884c50e4a216c6b087129c171f0461b4dfd81921aca6f8c2b1098a216c35a4def873232ea6f6c67b1bcf1d1c5b44d458c4e43f266bc74716a5333e6a28ccf19ae5304607848307021c948cb8d83151235f46f0c00d08e23aea6c1c747168935f66f7908b059e26626a2ccd7199e530457f961907021c94241919715122d2c3718c0b13722f5c6258d451bde422c20889989a8b554c2f9834311d9345e224844b0021335e66b8aff07162cea66bcc0f0e8e0e2c59a4ccf999e30dc1c78c0e999f2bfc640c38f15cd30de3a38ae0909b2b3c4264c2d985a06a46e84c2dabd606a40b04bbb885e53245674b9f863e4e12592c6bf0d86158c6be4a5f999e1e5c52f4b2380762c9a581c61d16052c8610286f6963f1e5c6164b1d90c61e6c42488470e6616744e940778d1601da007c829001d1a5e432869717752c6e4d98c6513d22c6664483451021234e0ed887911a52c0e1cb8a2495db274c481884a91030e644404ad58b3a2e7a553c68d190129be311817c945328a46b347c781a6181a317c89f12a103be3388d8300c9036e27385e312c6263c301868301b616f201dc03b0c5e03ba108c6750bba25645078985147a17ba01dc62f1606084401d800d163e2a9c53785dd0fe62ca43e386e129492a9e108800d163e2b543f98b292bee1d645004a6f87321fcc0448ee08c5f003458f821115aa0d742ee8eb720190846006803b163e177466b862f16321fcc108462f8c5e188c581839f16062894077462f8076003466b8b19163e177458e87f30c5e084662a8b288077003458f85dd154e29bc58d841104222b5401d885d26023c5c58e8aed0c5e10f41978b2511de465c50095f8807703bc19788ef1402336401d8b25232e2c62108c211163a4c044f780ee842318bc1088d669637003458f8b1b082217747858c369637003458f87f31652216c58d84d10bba35442f7873d0e8e26045918cff12a6343c3cd866f109218ec80a852f2a6e2c8266bcb1f0bba2cac6a28b1b09a2345c58e86230fe62ca4a52806919ae3a626a2d1971fa5345e342889a97ef08146f091228b23076c1cb84a8803b31f43cd8761003a52dc633846085a3164416888b497bb13443aa8305158627746cf4b218d5e1ac49cf400f86461744386800f0fda1d843b68c9d1a8a27540ec85a5207a129c1798010945f10ac76949418f1610a441b462f81de2c0c3f9862f10ba250451780c1159e212c5fb845f0f424e7a517cb1916522c946138d3d15da2c6c1ce86251dcd250642e83991776113467b82f106e518be2fc94950fe62ca40778b0312822b546b389851402356ca278b190732022431787c692831fcc59485f9292a03bc581839f0c52250458c8d5b140226d47e988730562202c66b870917b92506a52919705624152077cb031bce2c9c0778a0f141a2614632803b1632250458e8d671b8e2b542688b1b232e513a4a0ca2f0d6a003468b40ef9bce2c9c5818941000228bc58e80ef0a47217c7e7844d10924d8c5c640ef96422c7c3388aa714de2c646ad91b721d24ad45008a0515aa030c4da89851a0626b46e38dc9217e1afc26180231636137c2d48c8901de1c243158522945f0004517844d25f62c643578d5b1402261484d8d16945f4be4517837510021fec30886b1275d28be00080f701fa345c9cf898501822804a2749419bce2c9c5908b03145e2a9c5958ded163a1ad456a80c9001a2c7c68b867513ce30e44c2883911aa1d6c4d38a01102606ec4a046b5873e188c07b8ff3001a184c80085a103661ad26f6cb2b145e2a9c53785db0cf632dc20c8ded15aa0e7c1ba80d3076e263c6818c3918ca448c8508dc722863b5c8d34ded8cf62e546b38b1913020e6467f90f083771a040dd47d798721f5c8f64de796521fcc5934abf9d162a441ca844d1a621e8455f83749bcb0e6c310892c9bc70cd406183569bc31fbc0304ddb90ae227c6bb8dd9959e212a6eacfe52b9136a645b89328d671acc2f840ab901a02aa648d64f21d92eb60108bac8c971c643254a65906236a23d6c0010f591b2e7429370805b0004016435186ba1b2a121d49d1921058e3f9835082bb0e34532415182ae) (ReplayFast.packedGroup 6 0xf4c01d40ab842602ac42e81090dce00043f9884b23d2351c17980110b8a0904372938b03b2013433585750a4902ae280930104261de4084885d1062141c17987310a1229d422b845b082200441f185c50f4207740828f17007a18bc05582ef160902ae1f18b991dc602ac09d8a0315d6200c5138a67040a0c4a317cb2f1dc62bca301d5cb2421142601d84112b964b74198883126021cc4477450790ba212a26cc2f32ac1084e42e850b0a12141c98084111092211c3378acf089e084c227800100760fac418873111de2ff460e899d140223cc48d84d90e2a18ec40b852f0e7a54dc1f144d987d621743878f171c562e643fe877717fd084e01d83eb10621cc4084885d11de27a450089290426180c5978b09195a2e6471d8bff098a2b6a109c4d9165a084c5cc82b10079180e01d8e4117f9141e42e85068a13217428585091d6d142e424884708b22b3a284c281066200ea283c84719ee2b3a1f6d40318ce33dc008437f844635a4703432b889e11440088acf10ba4e1a140c85d08ae375c21d8849192e0e7c3518acf0d420bb466b416d86fe0fb455989e911de30741158229129624ec500891b1ade0f0c5cb835502da0a043ab938882130cac01d88310c361cc4312862902122cfc56d836d819205f62688c4d17f904263f9817d0212117422f8011159e2174317844d0656186c312857d007620c43988001270e53042838963131e26fc1b6954d20a214246af8b468a134acc50089fb136a261463b850b0de6134453b8b41168a1dec7e445079f5e00ea1b6d4c1131e26fc828954d07ca20c43988001227e2fc45a38a37155a2d045a2969f0d0e38743bd92a7236222e4275827d2849042630d832b007605f420c88310e62189431480010d7604241b68c390a0e1344a154507a6862c1a1b6c7f30f6a20c439880011252258c4c789bf150219bc6878c0f06da2b6404b8b0686db44fc54084e70c060b6c2858c25033a22e42de88a506da1d1c58a436d89ce0cdc8c28d7b0089042630d86290c4a20c4398832b007625444c98109066e27a4195803b0002217430d86290c4a20c439889511326042419b8a810cde05f420c892912c626fc2858c251fb228dc5a08ad90d0e0374478918106da312c2758b93017e47b2084cb0715a61344273860313e6258c4df85070a1233c408487b71b6d27ce75b89e8932718944c789931366259c5f189f3160e13442738cf10a0e1edc37949f3931e0cac01d88310c361cc49a149519622254419b906486570cac0be84570832186c31487f32a8d0cae0be845b08b2004442e8acf108e1e8453a84571062186c39886250c520cac4df89c518ca23cc4a889f31c8e2d4a4f9cc6512a2391c6074951aba62d52195c17d08b61164008885d159e211c3d08457083218a430d832b16aa2b8c64a8b108657189430d817d088e116c22c801110ba2b3c42387a114ea414422b862912a22b6c5a98b090e820caa4a8c17d08b2217456788470ef233c4312817d08ae10643148ad9192a2c1a0bec61b0c4a18a442e895102fa333c4248abd1096509c56786a105da335c425866f10621cc4540898f187223cc6b389f299af33b49d74ccf82fa2544418861b0e621894314803b08220cc45f8900d15b130de57a87c115a1303e5a28ae123f62c3a3a3c4d10e8e39f4a154bf187c64ca20bec9511062186c3988625167e05f42084abd90ba4f0c6ec417d82fa3542538cdd513f928265048e188e9b28045078f310e99282e3d087259b5e212a389caf1158e2cb21f1ce112c262034241800d0e02177462a880d0906003438085dd1c22584c607871314e230dc3a38abd07c6360c3158f6b0e121c941cf8bf1101628044fd88731a0623bc6188de70d6a282c19a89c1222e19d446a86a6981f203424183e31b0629c461b862b1ed61c2470896130002216c38084c510161774607839f07ea1b4c3924a71901a120c00687011c224adcb09482d8d3e4bb216dc70305b61bf21f1c80d090605f6406800d0e0205f41f185dd101a1c94708961307ea38ec61b400b90b64f0c69d800a87c71344708961307ea0f8c66b8623101a05f4392800d0e023daca40820b181e0ac42628de710b620b4389417d94e205f2543c06d0b9e15d48ae4a71901a003438083e319ae3844b09862314e105f61f18cd70a023dac5438df102f92a1e406800d0e023844b098a71a56e30da1f1c80d1c462034538872509ce178c1f18c0f1b1e58d44df43e387c6379c2f1880d14e21c942738f6b0562219c61b43e3901a139c70896131c3e19ec33883e294e3139c7089613101a29c46f38a870e2637b40068e1f0e012a1e667803b09ce3844b098f6b101a000442d84570e0249c470f4a718e8e2af45438de1073a3dac38584e70a023844b098d1b056230dc0278a71244537862fc8de1181d390647994609c232034241800d0e0217747b58e410e2638446f38e511ca742cc01d4e5190ea4f0c56791f29c2320342418e410e26003438085dd1ca63dac43a86bb1c2200ec04c93c3088e47cc3d081bf18a6335c27e81ad18da1c948d2832f186e3a948cb84e71b0539064068483001a1c042ee8e531ed61cf44188e411bce39446078e550e123aec6c14e55901a120c00687011ca63dac43a873d1caa1de43f185a925521f5c4d34e558bba20d41968a0f130a23bc1a391ec9ca3))) (q (q (ReplayFast.packedGroup 6 0x49659781251c551c9eb2b87990852326a33cc2f50d0a17ee7428b648b6718f43a8880f13f630c441a883911aa1e240cb8b8f12ae4a6c2ae84cb0a7910b6675842d1d0a1eaa216cb610cea2daa0f0cbff16c22c446e78b548327371c26186bf085a42fa03dcb0100f60784058800d04162b3452b8a970a5a2cf47b38b7f0326465c1be83991a41064e54b8a57159a2dc4006852d167a047c5b3820b232e42ac574861f071e3104064917f1d322d6c7d083351a0226044c3898b130a134c2658ed709da303467f8bd71202235c0c982088a5b082c1c583f51ab62b1c5b98a010eba0cd419988b71ba6472a26dc06516e111a6006867880cb1fcc5c28b5b001a2d9c03287d7131d07865808b4d001a047c75d40db83c237ca04fcc9f0ded01ee04f8c3b001a047c06d809f1602535403d820b0dee26c4172839f14490b966928b1681b70b9404f8b4d0d762c0430d862916b62ba40068b6709ce010c5668a971ace260461c8c0d05b6036a172c0b1013e3e62140c0f50d6d07a60e989ae813f027c439886910ee0a0204fc09f0e1207a43f9828083d3027c3848b7f0c4a1fcc5c285b303d21d445eb83991406003440b83dd07d60b9401d81d9197630b49fd41e9962e2dfc5808b852b1611a204fc625013e25844408ae9009a2c5c58081e907661fcc234882509be57ca234c98d170907a6058880d03d203448b541e980762c5c58081e912f6562c39e8b7f1a4e447c90741e9962e0e041118c2f007607a4494891d14d1084e39a87390b3e154a092c6851661027e04f85a901a202ac092821287cf1d441f342e796ca2cc457a87511dc508e650487c284271fcc6a180c9050235641098b7d14a62a4c5648aff2d520c1c3e1858f13b9084e1fa8e8515f6082c4098cc302b9048e1e9811d88aa114c008409f8c4a027c08e8579024a0134091412581a200f4312880b073e02ac3f9932504260ecc7429470823b189440586ef047214b42bb8216813f1894405811d013e1bb411c8122813f0474312880b042e013409286ef27a21fcc06880ab0c4a202c1be932505ce1a5434d817f065e0a0404f95a885cf084c00681870cd60ffc0bd8468842f1894091ce310a590476312880b01a202ac08e852d009a4f44092803d0dde1bb4330866f04264c941d9947114ca0fd46ac411d80da189440580d1015615d42b494350dca457409281d10cde3e6c1cf852b0022137cae28f2d0e81034638488730ba2034408e806f0aee0b9a08ec0d109b6189438488731016047470781251576209208ec0d10c4a1c24439880b09b60e7c2e887f30156350425d800d104a061c08e81250c261bb42fd808704824fba068c70910e61744312880b09b6462409286ef0e4e45cc37685a1023a048c1cf87f3015600349ce81870cd601ac0bd82e7042e46442fd84f30d3e02e4008899f2c2a0344aee45fb8cde11c435c808307fe4fbc66a87790bf51c9e037857905cd17ee39385fb2275136e2e888730e12189402688250a5a12ec54384da813f027c6cb8af2813f109c04f924515e91d063f98787140237dc5bc8b7f0ffa2d6c7b287b70f0e28044da8b7916fe2d343a088191cae2c023a0cb4d05021e1c5008b850cd22ba43db862516f22dfc3a08df70572012c70e84df10f51ff63db8b790f0e28044da800d023e1ff430d8b8516fe1d0472b8b0101c228946b68b168ffb19a457447b796f22dfc5c287871406397c5b887b71d922d323dbc7b716022dc43c38a05135a28044c2800d16ce047c8bf8ae90c561eec5ad946b1b8a130c2d4836a8f771ad486d8b168f6f2de45bf8787140226d472b47878f0e02c2172c4ab094a0c9c172806f00d619ac37486ef223e06cc2e286b88f0f2de47238b7e8eaf42fcaff898e83d32d6c0f48b168e2b30e44c289a71402203c4f84349819236da15cc75725fe10443ab92ff00021dec5af82b90bba394a15cc7790eae4bfc04c871501562a340008d5b140226d43bd878715c20fd45af880d057217741d387b7168a18aca6088ef0dea0cbc1a48b0f1b5624b45a947b79e061d5a3c3cb351ab60e345028a07135a22743bc83f5038a4ff424084190f7621443bbc66f0d891d5e5d2877917fe2dfc3f98b7d0eee1d5c5ca8b368eef2e945bf87790fe62df45ff8b11065e0e0c3bb91d9166d1dde0008b6117fe02643e0803a8eaf217c4044747945e308495e473b885606e49fe4715966e1dec59a438781ee3fcc50c82952a120e1c9f9859d0e7518be3cf87348c071df492545098ce219ec4a3450792b237e465e445f908e212422c890286272b3c39242ef96c245fc5ff42b987ea0ae43a0955f1e4e2a7c5338af5140226d44c28c890de63a748f642b9984e2be2140cb85167a2dfc6138b00842700ec17e916a82131e1c88440ab842610440848acf108a1e9c3d182ed07c604ec6e5883126021cc405589b511de0cc4197803b05020ae46e1410990624c0439884110156084c3bc810910ba212c17982ef062600443d2824107c606dcb56832b14fa47cc698803b1d6e2f1a195c4191732280450391b1136a22749fe834119110c4e0428d5485df084c17987a11a1e0cac00883e308be116c75b86028157084c0558acf0f4e0bb43d188450cde4c0400088310fe6104439894c10276204450089fb11de254c198832f00760a041ed8b0b026a41d209dc3dd07d6) (ReplayFast.packedGroup 6 0x5ec33a823916260cbc60f841908620f54593423993ee3d8c593902b15c9066e3f9876110de02d40b88b1d170620bc297819b203e4e742ee8239092e01c45b6817b0cea18ec4ce891111de2ff41978bc9164d08e643787610fe602d40b8882f0642278c05885d12962129c55b8419036601fc2258d2b2a89066e4378761016a05c44178bc10cbe1f3414382a50c8a0c840088d37104a144c02840b58fe62d244378761033620bc11c80b50cba2f0432c8c9884731fcc3b0886f1692066c417901f0bba08e4197833116262c9c9fd92ab088205ec77d84db185a38ca152c86f0fe602d486b8bc084734c6c5a4419b8fe610145938c4f0472407c2ee85fc82e3313c3b087f30b9a05c457e870d21fd05c63f9819b02e22e0a0cdc761163905c610585010fe6313c11c901f0bba101459383310ab20f7438c817116ae307448d8353033615c211cc65d1711066e62785cd0fe61014593833107ba1d842d8835915ca02ec3108cfb1f9505c602987f3164e082c1988a4f0f6a20342fc85db2086014460e8faf1276407c4d8891b131e26fc34281710dea430c2d883592cae59d480280c3054a411c1e1819b0d4d05c602982230d0a177419783810416333447889e9183a312c479891111fa24a448d8ce90a2e091c96c835306ae011c15581710ac9081e386926a820311c4b1a968881df265c5ac409392ee14f2048c6e103e9023e5188d5c811b19b45b5405593ea27ac39a401f80a6007c846804880a72b14029800d1569014e02a80531562023c049808d157211a43628759135102360298ab1158a02ac5668685011a189444d8aac811b2b140558acd01de2b140468a9f0e160242077cac501562b342bc8ac9011a2a7c0778aa3073a202c439874e81df01540298ab1158a02ac6e78acc80ab2b140468a9f1536003455a8055159a03bc55c82b1012103be0298ab1158a2a6c0068ab500aa2b34342808d153e023c0498dc501de26a455689851a061c3c315804b1b8e152c85f405595362b140068ab5011a2a7c1d380531562023c04980ab157211a46e280ef13522ab44018d0310be216c02a40919582014c0488ab080ab43945204053958a08e40468a9f158a014c1ce8aa3065e0e9c54d837d0cd22aa41fa82071b522532029c055157219a45548ac5001a2ad4080805315590406562800d156a015455c81010cd22aa404780930fe62b241fa8d5b06d6281456689ad10b61ddc150405582022b14055886910e6015456641018cd22aa4562808d153e3c04556800d156a014c55c80ab0c362b34405870b0fe601565608e851591014e268805300aa023404981011b9119a6562808d153e0e8c3348acd100a217c7808aad09a2177474690688cd32b140468a9f0af22b24334861b00d21d3e7428ac08cd315e4564808d153e2b147428ac10e1601a443a89a10c3e013c0fa45798fe62b12287c2f109e113ee0e886ee8627218471a8ebf0f420c4a271c32309c5003e0078e4e89c70e849c9407d80fa01c226dc395016e101469444698ce219ec402436b811e024c33a911310250b962e788791832114456780110dd615e470b408d958a023411cc7f3159102463c18091012608e2103c3f5040d02360468ac10122024c10587511912458c3e2408d811a023c1728aa9001a2ad42ee8ebb155a465c54d838f1bf90b9611f838b07ea081c4a688ff0ec90a9e3a78c2c842b451c184411f96ca3cac5ac40e189c61b0a058c1d30dba2adca58407b863a01c2032c0b100f6019440c8b3d0fe62e141fa8625042a204c500866915d2012c5018e5f136a2dfc38780e10ea21bcc64484c303fa0dac8ee826e81632d34032800d023e02c45ad861b042a2dfc15387f3170a1d446b1834913622ba451282e4854f2d3403d83a715d2266c1a4421580ca01ec43988d68163003408f8b4d29aa019403d84e701620ac43858ae9009e08546398e99130207f460684fb04d502c65a68b7f1a7a02c210ac07b074e0e745748867162d01963f9806516fe0854153800d023e2e1466c87bb14010a9e0328b7f152e2b345ad87f3170a33647b3929b14023a74153421595d201945bf800d16ce45fc3f9898519b62e12032c21500f61fcc034800d023e330410a807b001a047c3f98069167a2e146ad8a010f7628144d68a01130a085403d800d16ce2dc45ad946b1b8a130c2d4836b00ca2d3210ac2150c3e18ac3f98731198208543158ae90c3e1cc45b88d651302312c67f807b07461cc45ad800d17fa2d9c1728b2b1d9a468210ac2150c46136a10ac7f3009e11a45c28b4d00f653fc0fac3a310ea0c8c385850f04de07d410a4469967a2564311846914021fcc910446996b62d345b88d0308d12566006811f0fe6330226dc4db1699254630e94ee928f1a7c008492d90f21642480cab70e69113e4328e21089d161634e88650b0a2402227c865089e47a43d280109203219499591e9002123ae5478a4f1721113e4248847089e2b3a42ec86110b9235e38580e11015228e4248c570f4a13f243dc9ff15d60e0c568485da3d22adc7108e2c908b01bc035866a8acb228445188d9176e157c2b292190be920960ad8bda8b5f16bc33986be901319dc475458d89de161c2c6863a8ffb0cf460e41039872040c56147b79a2e466a3c3c01904250b06160818300e10a1e3cf8735050e51123a0c62b0325)) (q (ReplayFast.packedGroup 6 0x407c43a8b310e162d942fd8b5d14d62b743158d5b140228144c28d03135a0ea45a78fa103250ea65988de518b22c2a1b8d01f16ca17ec5358add0ea23a146ab80651682217c5988b97140226d44c28c890de622341d483711bca2c2a2fdc7f314d62b741588b61015617ec0324a6b8fe62d9453b8a6b07ba0fac01d8a7b14020e8c5b2880f13fe1cf43a88b610e160c8c43a926b0946111455b4a7b8fe62d9453583fd14ee0e8c06489b5130a359c85085f720a62d3c0118b411e02206442f887519120232535c7f316ca29dc0648a6b07062c2c4098a01130a359c8298b4f16823f8440c885f10ea0194742808c94d71fcc5b280c914d64b7253bc0c916620e341fa922314d7261445b85f10fde0d5225fc4bf14d5282e01d93c31416211a53ac4571092169406091d3036206b46364a698876343c5344a7390922b5439948a383fe02ac22688a294d713dc91e4a699aee211c520884a94cf021c04184c885bf07bc0f882de91ef152c47b822c94cb313c5df4a63989e519252bcbdf002114de13d82790a6d25764ae854a94ab021404184f9003208f2520ca410f4a1172522c22317a2475420c8cdd00c91f563ea853c94833c4c2334a31810e1e845ce43e187c20f12095c12b16a928be26480112a96212a3eac9570ac9117622e87d4944f06f44474a198f06577c41a8a0f141a37dc45586fd0b0e3dca504c087072a345c67749ff87c6203a4f9c32f2b21118e1bb83750432118a26bc0f709ae4ec209ec95f12b6478c102805d027a16ca4f8c2971839278e5b68b572bca19c40008b6293af440429b45718ae22bf20a3c1c3037a051c25d49a1935a064a049c05d0125266e6af8b408293223c0a449978bb2237a20bc3f3082d264e2b584ba91d7151c25d4679a8a206aa081c2f50d0a19e45b0405380a623aa018c0530062040a4c6c03100a62c92296c053006214b20b6c05302d90426018805302111d3601880530e9914de02980310a6d0b46029803105a1054e018815292f700c40298cf492d700c40298bac803700c400d496980a6320a2c4c03100a616221f0c05307c119f6029867c92b300c402989d68aab014c01885548b1f00c4029858e8c5b00c4029862c8f2b00c40298794818b014c01880c4928f00c402991a6920b014c83b41218062048247dc05325e91a9e02986a691af00c4029916e9173014c64848b580a62ed2458c053200922be018805319a122b60298fc68bcb00c402985e4913f00c47e14893806248ba447c03100a640ea446c05300623a72445c05300622eaa443c0311d9d220e0188dbc8d23014c01886908b7b014c01885bc90d3014c018928490cf00c40298fd490a700c4029921c909f014c01893b8909b014c0188dba8d97014c365417380a600c40b9482580a64efa40ec0312011201601880531489008e01880530045082602980310411200e018805314a91f36029803122bd1eee0299186887b00c4029843c8eef00c48444765806240423a7c0530062401a36fc03100a643d2336c05300623f72334c03100a64362322c03121f1181e0188fa48bfb00c444740078062001a2ecc031111916ce01888868af3014c0188fea8aeb00c4445456b8062220a2b2c03100a62e3a2a5c03100a622e22a3c053006222d228bc03100a6224a284c03100a622ba03ac03100a601d2279c05311610176029805c89b7014c45644bd80a62eda25dc0531ad511a60298ffc889700c40298d4c875f014c5f5436b80a62e4a1accb330a122cba1abc2b1232e0342170cb4b15e22cb46cd8b06857f074443986290262202c3e781b10dd90ade3f493f706490aae3cd8d77113e2132152cb2716722bf460a8b12852f518c593428797062c9c6f48b12825b073c07a812c806b218c69d803484730b844b5420188863c7a0cdc053006217743a889d9101e27ec61889531b8216ca0b8c4ab057e0c9a05ac8650d3a1ba2058c69b128d00de0ed8d44806b213c00840339092211ca5b890280632a3c05a803314f600d4018964f137e271c4d98905006e299c058914d28760e3c53989a114c500deb2789c7126227144b48a8f016a00cc53d8031006e05c47808fdb14ed05c61be839d11f5055e34d9136816b2a3c0ab8a9702e202d4545417182ae2a5c0198a7b0fe621d44398a9314e61fe45ca8c5914c61ad45354157806a00dc429885b15262a2c36f8cd88067055c53f85e3006a00cc01b8a8f02e2463430341718d0a19c403280ab1505055e0068a8e816b3a1405a40b181622a2c5338d0b0ea202d63f98a9281631c243858a772382299a028c45b07aa0f4c0168efb02ae05345d0873307fe212c42b88530f361de4146807103520004041808516f62d8c5b6881d00a212ec26a8f9d169212f45ab40518bba2db42bd84c10bb2144c26f8ea316ad00b614a828d02ae05342a38070802b1d843f9886f016a05c44178b1d17060144036806f005a15ac3308575203e1ccc39c95c516da17743bc879d156e19d400a82952ce20f5409a815720ea1304279899d09be2d5c6818026802b2c9c14b8331002a307c11c958680a321bc3b080b502e220bc0cd87330e722adc0588bc1054a209415b80510402144a058c86f0ec21fcc05a817103361ccc55b87790e722c745c1882f203e0a1c19089e3056e02c425584a71c9e34ac22583ae850f177424b807116da) (q (ReplayFast.packedGroup 6 0xcae33780091772291a0b6ce85025500260048fa106b20cac1c2816d10b6309c09543b792121592095c12b16d50cae11f800900c205b47d0885b06b220344b9875117320fd45008a0313f65a7c4da8df71cbe1bcc6448cc70b0608141958b510cee152c2b2881d076e436c47b8702876f12bc2d9833518390cae6fb85e30d0e179447788f7066a1eec38141738186032c4c9416d82da19bc0b9843d1a1e291a173c03b06620b9a0b9c00d02da19bc7d0817306e200ea0b9c66f02da3e840b983b31d6e0b9e38c847107c646c20b9d38708ba212a0b6c359101a19bc1db817300760f940b6871905721144000806112e6192c42582e70c6e0f9c35e832a870b2bdc1c28af288a305b438c82b906b205cc01d83b726aa01920b6ca47087a11441c28a3b02560d640b9803b07ca0edc3378001109629a403084190f722594a97863902d911460b9803b076e19bc5a8845100ca0004425884700c21e9c52085e30f720cdc857848a88a305cc01d83b706b240bc9aa4173876e00343378fa100c226dc42588470876116c3dc8a2f0f4a10f40b98b510bc635b20b9c06102560e1433b8a3b02e510f65b4838516a50ede1db875116d50ede3a8812a870b19ec3388065000201821b8c84b108e116c3d08a2e85cf2da40008b5d0cde211ca4e83e30ef2272215fc84b108e1e844e942b786c61c0a001c45100050ad64f2850c849713e42d18732848f0e8425b41a1847a05dc317417996b233645aa41759192152a04fc1a1035204c2044c95d09dd01867d8804300c217ec0ff8b4f00522d841b88af5011200ec53c90b907022b741678b0a8113018402185fb1772217c0148b6106e22bd41d988a3087a2c2a030c02905722d7c5b08043101a0dc457a8e5705ce26c45eb8bfb1406300ca8d8f2704e2111c09d402986e22bd43f98b6500c22cc41c2837115ea0184598838b04161fcc5b2804310b61e6c42480290076115c585832f259e246c5d48a4480c31fcc5b2804310b61ed4236806115ba02245a7809f16be205404d879b0076212486384191395027e1b88af500c22b741c7820b0fe62d94021885b2c6226c44dd8c0d124a304c01d8a0b013229d43bc8e0716150226021885b037d0186021885b037e465c5a084d106e22bd41059603169d010e021803b06e22bd480f8b6500c200a45984061808600ec030901f16ca0fac198837115ea082c2368b6101b62d7403282bf16160e640448b411bea302c1c789b115ba307431485ed08e101863da83b68087036c5ae837115ea407c5b2848900c205d459882b5184e2d844398ac70e7a010c22a8453156e00442e4824b056d010e0ba8b31203e2d941b88af5184e2d84563873d056a01840c88489008601c4146916d177a1e1c616879f1c65010e80f8b6500ca05d4598848906e22bd406d8b5d184e2d845638061056a1c9c3ad875d01a22d041c5820b147e05940bc84bd2c2a294411b8373073e2b740218803129a1cec2b284e509a2027a100c17914a105d603083dd06e22bd4105901f16ca05d47e28b6082eb018420193c901b62d7443b846d07ba122480f8b6500ca0dc457a87b502ea080424982471f0e0afc18d823724be2c2a15fc20b065e0e041a98eb3123a1d740a9424786e202245448b4110ee2bd455b87d1057e202c56e861b08e2268a100c7630b9e21dc1b88af5041652c43f68ab70e12074c71f84a9074a31820bad3c90ec611142218485156e07a2030c37115ea05d458582010e7a018420c892680c3407c5b28175056a0edc06d8b5d10e612241008f0503b20182100d01f16ca05d415a848909ba080412344dda03e2d940ba82b501b62d741db887309122adc22281d300c301842534247876e407c5b28175056a036c5ae887303d2018617b837115ea05d45858381065e082c111824700c223f20f4d4b10b92173c0f4801082eb036c5ae83b710e60dc457a8489203e2d941538b31158e1cf40ba845508a62adc00885c903ce0ada0bac8731df60f4c1ea828d052605d411b837b03522adc63a8010854f0e6465d8441054e4fea1dbd01f076d122680f870116be2d941b88af52c622f5c5018489172e2cc2244d01f16ca0dc457a9631136230340328e831b322c2c10c839924bd0e163808ac6856b2cc41b88af5070a2c2a06dd01f0d76036c5b2806516160dc457a832f04160e046cd8b7307f60ad43da806102a50ad65b2837115ea07cc21e8b6081b71aec032837115ea0ad43f98b650d6a2b7406d8a7716820e6430f90ab09b90ede5b284dd00c90ad60328b4f0d7611c41b887f316ca07cc01d85fb073232ec06983b7131e30e463289e9056a12222fdc37115ea28fc2968b308753261468189a086e3207c59883a900ca29ac56e83711e2e2d04268901f16ca21a45a78471285626044c28cff140227f401d85fb23e521a65358add06e23c5c5a084d1203e2d9431184c525362d8240fca6b15ba0dc478b8b41203e2d9440f8623098a3c0c5b0481fa03e2d941fa83a900ca29ac56e83711e2e2d042688b4f08e250ac4c0898519fe280481b89fd16c2282c2fdc66f13350ea65358add06e23c5c5a084d10bf62d7480f8b65147e207c2628623169e11c4a15896913020eac00d437186e22d8443a8b31203e2d9451f83a91682355c3ae875b09a2356c50089b5130a302c102886887530dc45b0885b00ca) (ReplayFast.packedGroup 6 0x3154586839f0d6a216c405412b80521c240048745037e2dc442d812b0c56465c78b880b16662bdc1cf83f50da62c32095c85b16a21d1456f8a171ace2c34625812b17fa00ea0dfc009005207d48cb81bf16661de468841f58e8a00245a88adf142e359c5868981130a33fc60e8a01208e52746ad80d31bde2cca0dfc83116a200340308745001200a45219197166644b41fa92451ab62a74196803b083210ac2148a01161a36743cb914f11de0e7c7c0854b066a0dd4b0784ad0ae900a600681bf06e200a45a180610bba0eec4cc86ab161906fe0df8371168607fc1c241bf87762da401483710c4607d443a806915ee2a246be8b0d037e45dc03241f59bce2da41b88b6b05720f1c4d88bd717f6280c60182712cde2dc440b83eb0276111c01d4029868207d4006802883eb0dc41a085dd03e90f9e04c885f073210ec92f8cbb0b4a4c5a1a0c34116d507d60278adf168607d46b8437196660dc45f4800d07534ad4030438794ea10ea1b8c37116d60e1c1d483bb870a2d0a1d4c85b0c461314537800b007632948638928870f041403283870c460ea435a8b0c87533164599438796662d440048745001a0fd403092b5248a1f5c19680c30856109c214898f21461a9c435438596a2002444d437196662e6450089b51ac62d0a1a0cb43001a01842ee8e8685cf337c6e4424595b233f498d40438fe6010a0dcc33105ce3962088c8bf15e1041e1b38d87022103be19f83bb0b6620f43458564818b17741a440918aea242a021c09101de1c2406283570ba2189457380c9008601a4440823115fe586458a84df1821010e06280ef012221cc312870910160d5c57385d10822003402185dd170a2cec068839d162a09141978e3b125e27a41ef8929165235d4069830d0c221adc3378011133e307c8f78a58818b06e45ac800d08222dbc3d580430bba02440778709170a0d0457f96191d32132c062919716762a7408f8107162a4b8465b839f19c503165298ae72626032480689811a02303467f84ed257a03121a0c23f03722d64006841116de1eac02185dd012203bc38487b50a022e1408f810725c232dc0698341162a2a7467493c08683106463d41b9801a10445b787ab008617740778091170a187c1a080691676260c54e81b915cd0d0657f800d08222dbc3d580430bba03bc0488b85293e0d04477900d1cd2283c5738b771072465c122839f070d0d06105800d08222dbc3d580430bba2e1452983411302261c6188c0d12a62f5c88b88390c7a1bdc0cb84cb01890d062089313065e06e635a8b1481df03bc58a832f082206e45b7800d0d5a010c173d013141d03be077841103722dbc00680430d5a1ad42ee8ca7262506e604880ef0c3e2df42088b85001a010c2ee81b9047e206459d82e706ba0e74512882d15ce03241c6832906622ca49ca8078865327a460e89bf141a246c52f8cbd128201dc51a88f685cf02440dc88190822003402185dd162a0cbc7de8d1e8373104400680430bba2bfc0dc8b15065e5aa470041b986ba0244208961916fa2bfc077800d0086177435d861f0a022e1452996a905fa0b7c4d991230dee478c89c84cb02e6163c59d88770bda32040dc42df937e27745068a5f2cae20d441b868b12f6151c6e6830712f23cf20dcc4110086177448e8faf06b62ca41ee82a681df00340774107942626b4507809105be1b0c3158e8915cd03be2088b8516b22df40488043020e03bc40c81b8823f263c6818c39141e371c2f884cb0f2903be0838411170a03bc0218b5916fa2bfc08f8ae701920e3cb5482e7162a0e6423180d310d6263c4d98c39123a44e440242e7871e0374197837085bf283c1d48a12823f047c2088b7d170a010c2838b58837308445b7411f8432041c1d2841115fe2e1407795532d52088c58a837324be1064838803a820f2d64083841100862e14b548e18820f2d642088b85141e340c08f84ed16b210440218a0f130a06e4aa98b8501de042c4da8a53020e0b7c25e410796b210440218a0f130a06e4aa98b8501de042c4da810705bf478c5be41b989a6371a085ca0d12aa283c4c285f102d218f2083cb590822010c5c28a0f1a0621ac0698a15113a284459d80ef2aa62df4529810715ce06e454e8b14820f26143a380d7111e15943c5842911de0b7c4a385f30216041c23f41b988220e7c5c296a908c502461f38091073e06e454482e70c4603dc7f98b8720020ddca76934885cf00345a58411170a2d64077889a83730f9c048839f082200340218b4b170a06e4b5482e7112218a45128b588373024400683e7169610441588b6f0f56226c35a8b588123104400680430bba0f9c3718b4b170a294c573804f1a7e268c06485f31302261c4c58c0d17ae22741c28c0b02fa0ccc19a81fd041a0d141a08b290652086465e87030dfe2df42708799012216cc3168b3b122a06e4215830b08ed0ca61ce837304ca497c20c82f708f22cea173cb7d06520b9a1f3cb150822003402185dd0d562d2a1c2c411001a2f14021437f927e151cb2e4371ad520dfa1acc16f00bb16e402e897e865706cc60442e796de1eac702416d937e277437e8cf30f0a16cc854412b815629d41b84009801219bc173816d00ca217c8f9803b065610f40958e4713f61cc47c742e785ce20c452342e780ca0004004866f065610f443a837105cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e06d880d0032023c2918009000201842ee802912e605141fa811f0ea20d148d841458bba204c7128a0113f628144da89851bee254c4d68c690bde428482f863b0c7a16bc2b084b1031a478c45c413b811e00640948019000201842ee84571ca504a642593611809036e047801910b6036c2268399157e0b3c0948a951095036e00c80db0076216c00080610bba203409d870910160df41cf839d186e36e469a413b8032572c42d800100c217746548d5d1b921314655411f9ece2cda060c99115a1023e08f8019000201842ee880d011e1fe430f8bb11aba0f8c4c08c1d066200ec1f380db0e29023e00c8001101a05140608fcf0c1e137c2ab885b0542023c4c3898512ce28046ad82ba8183054c00c814501fa000440686af1206183422e80c106e608cc17492ef009a04ec67b87f710260ab45008985011d054e00c8145000220343fd87ff07324f441b78bb110960f8c35789030c1a03041568715011d051630886af0d62117471493ae823f00641cf862301ee40047f983770d5e36ca06dc85b070d00660a280190052019406d800d00c219d40a9811f0cea17746ad83f513f60cb4618895311aa01dc31d863d0b16159446d80a12569047e032800d00c219d42ee835d02be26044d28d391b921ad45968b2f0c561c2408f819282bf19d461889531072235488b863d032e25ea0a9c03b001a01842ee835d08da21d415383dd10260cb44fd8c3112a620e446a863b0c7a065c2c5897a81b700a44fe89fb01b63e3a0a2c029028a036e2ee80da828b00a40a98a01130a35945ff815f00760fac4fd895300ca20340a291491e5e00342168061106a420c88087890c8a38920afc0290032054c4fd895314022614032880d028a0d741d9800d00c20bbc2ee86750c7618f4297815f003620e441a88d5032e1de43c48a6d12f611b40c8415f80ca0034909806082a701940a2881313fa0f7401d800d00c2177466c82ef1f4e484a0a2ca0f141a2614632800d19b20bba080c0c915b1028605081690289006600c802900ca003403085dd0cea04045158b0700b2355c4c089851dae270c3ad875d1862254c25e883911aa18f40cb856482031774731802900ca19d42ee88350ef204044c0898512a6280431d880f257227fa080c065005219d441a87790bba040409c899d14024b0209cc5dd21b504066e48cae80b33724583401b8572389c4ff40198052019400680610cea040409c80191db244b45978a330d950066014801b0f6a019400680610cea17742808019140227ec5028c3112a626b441a883911aa18ec31e858b032e159447788db015a051402c816706fe1b1200cc1390032006c00680610bba204c3da808d00c904e600680290032006c384806500c219d443a919703e600ec09c883510721de420c936f06420c6c0af881307ba054a0afc67511aa17745008a05130a26b4b448c1720c23cc4449854a82a7203c39e87e30b9a171c0388be1002104e63eb8a0c82570e241058d9082030064080861f0052006400d87b500ca003403086750bba140409c846d21560df40958a2b15d65a245698d53130230e44c2966b1862269c76b906111aa220a095c32f13d246c4806875d15a2082c0a9410180361ed4032800d00c2465c080802114660ee451541018bba02344098a0111de0cbc575852d160902361fa83fb160a2bbc1978381041627a40a9401b80ca0034030801b00d33a1401e401b901a05fc19785dd201a350a00cc0690052019400680610cea1774387880d003211b4046817f2ac60cbc6e7801b0a2218ac08f89e9134e064a046c0690052019400680610cea1c3c1918875232e4dbc3bc8835141e28344c28100803301a4014806502be003403086750e1e04ac31583a70096339c2ee808d003231fc14a9309141a13fc38283d6811b322c9db89eb13ea19e2034c02900ca057c00680610cea177430f808d141e28344c28c6512aa45fc6ad880f13fe204c31d873d07ba14bc91a81f500d2436c58241f58e1e20342888d59074e012c13694510479023630f802900ca057c00680610cea20d40fa8c7f03fe1e0c04641ff80ca19d430f81f5106a1de4387806902720e9c0258055191504e62ee813915ae27bc58241f5ab3a01a44a7415f8052019401d90c7141a057c0fa867501b7003406d41f58c3e01940fa80691ed907d6af1806482bf00a403289fd140226148638a0d134e263c38780091ed2170cb448741161104e66ad875f21ed04ae03280290012286c6ad8b9521ee27ec1d58ada805304ac406800d19d601842ee8029161a04ac5b587511ad900a6030812b16d61d44014813903ea28045cc881716660fac0af41f5936a22dc6858af71fc20a8442f8de512060f3c12141398bba04ac5b5875114862d4400481bf1ace2b7c1678b3317320fd48d8929b163628044fd969f06660cd426589bf13ba26d44a9857511161e1431e81390a9506fe3a88981130e261460e8bd714022c620afc3e7007504ae014812b0c3e003403085dd037e2b7c0af8b0d065e38ec60e83f512362ccc41d88750dce2f520afc0290256003403085dd037e2fa456f87b5148607d443a8b3307ea0e346ad815f1402281c1998335130a22dc44e85f502ba019c265820b004600be2b5802e83eb00a409587090c3e290c7f0880b15ee0e642968b32837f1c2430f91971666) (ReplayFast.packedGroup 6 0xac5008985116e414c2fa8b470de21b840ae8b2c80571d4400680610bba006400488131ab600ac2688b2d0dc22d1a015c02f0dc200ac596402f968e00ae74c8345263500a600d800b001a01842ee801900121bec2fa89851402356c4078ad70ea21b84571401b801a01842ee80190202134400d880f0442280200dc01902021344064800b001a01842ee80090ea22b8c3708ad71442488a005c019001202ac032800d00c217740058a012286203c3a8823510e600a443d801a801726d44c288b700160444105802f01920e3c2fa8a3506b6378c01583fb128d00be1058c0b15b100a603085dd003227f46ad881300760f741538c5080373cd4650832f11de307447687f1141e26c44c08be31262486c0888cc70e9e381a00cc0090c4a02ac03280190076006c1ab88730e12202c863898f005203441ce8f7b005e00340308125248a341c56d402f8012006c014800d005e0182014c7090ba20d5c40c920f017a013434d869f00f2413a00dc0190076002405580650036206417e401b801202ac00c803b00ca0bf400c803b0662002400d880d01561894ae580651026280445b8c651ab224cc288808f074e28940bf401b901a002405580190036019401d90c7141a00340819058803700240558019103200ec17e806480330024406800d0032043400d88190072015440c887700b200a202ac0090156018403281e119b622dc0cd868515b62bcc584820b107500e6004880d01560064086806900c9006e406800901560064086800d00c2177403280c10e1e04ac66c8a0113f626146188953028a0e9c02581032afa006c63f863b079e14bc70a80550e6600e41374145801202ac40682f5001202ac0328d670a2104ae5aa803d15c628a459b40c1801202ac032880d00320434742803d166e356c5008985116e03046b3815d04162bca060c0c117fd0436006862506ae174443980bd021a1b9437681dd108a58f40c081a524590436312835710e61c24405810d001a02ac35c83ff034e06440c38e0e821b174404281dd1e9a4db47cd40bd8e12174490782310b421b5200cc00d00c20024312801906ae17444398709272a00bc373920f009a1a7c8c48079842e00442bb8d26805f002443980ab00f21894384880b06fa0d5c3da85dd0a02019435d80d1047e00bc5828a3315ae0cbc0648e3b183a27a41fd83fd1302246c46689290bea5a6c90b84d3004612f400f80d511ce072c086402f8bba356c1fa8a01140e31944c288b7113a023c0058ad3229e03240ae80bd0bea019c01184cb005d01e6312870910e6202c7f0839901a1006640680090c4a02ac0328019103235646ad8c65272a023c0bf882d00f1023e19784270331006640680090156019400c8d591d0a292c2968afa8033002400680610bba2034055806510ee006402c817f1d0a04aa02cc39908820a9c1ba8373080630b4b0a8a51046d00660048877001a01842ee80ab003200a61cc8441054e0dd41b98401080630b41ed82e91c7100661f1880d1ada05fa005c025004217d2004c0190002018404780090016051442f85dd00520164387861f02be0cbc19a8b111ece06fc94d81fd2d12008c1d3804b02ca322c55591b882bf006400080610bba40348d8875117fd0516005808f00320004030814500b3177402c8a0119b22c443558b4680b317744c288ef065e01620a2c0090016006400080610bba0a843378903216600ec22f8c8d08b20bb44ff83db13f604d409dc95320e900a60478019000201842ee8029162204ae01e8afb02562b8a014c7511ece27cc8d8400b8012023c00c800b0051026675f8d3b12061c92005c00b1d6d00a600c800100c217744778a01001600ec1f5881710b61cf41f1879b0065001e2ee8cd91e061d447b38a01140631948d8929b03d637dc72f84650676132c26980070b661e140b689770aca1dec33b853d13b100260478019000201842ee8029101a002404c87b50276177466c8a0113f628144c28d0312a626b463485f11b8e42848d0863d0d8640d40c788ef21660284199899682772c246c28178813302640478019000201842ee803d027605145848b2f065e30748cb89811b922cfa0a2c13b013200f40478009003200a444d885b000201842ee81451e2e465c5778b051466036a0a2c85b000201842ee8b07146e2cb406d8af10e160c8c00182bf1e9a314a06dc38101b504ee0478019000201842ee813b0052002400c800100c217746ad83f50752387c50089fb140a38944c28953135a06f46e3863b0c7a37146c085610b0e16ec859897911b2028209dcc551611047e5008ed7224a071a04cc11f011e002400c800100c2177401480c922fe26044c28c0d19fe254c500863d1ab638ac42f813b10f61f04670803b013247cc3bc8b8d031605146748d01022642dc575815389d611a437f414593de2c2209dc0190002018408f917f130233fc004808f130a28046ad8e2b0746217c2ee81bf201a146c75b8323057e02642238f251719047e04780090032000403085dd15a60cbc08f82450e1e27a4477898f140233646ad851b1c56216c19183a31a660afc4e98f250991047e56d808f00120064014800100c217745698a2315a221ec06dc32f0606421410589e911da1fc460e908109da23f44c789bf17ae24944c084d310fa378c82f8208811f023c3fc813b1002)) (q (ReplayFast.packedGroup 6 0x23bc3fe898f037a0cfc7948fa301ce13ac2ec88ca852f00245c08b57052e178c8d8423d8012063c39e80330002018411e8b81101e27ec15585dd13e10aae004818f164e1cf404d846d003a0c048688de515f908f60048033170200240008061003a026c39e818f054a08f478281650f6a203c5008a05140e26144d6889d149e2c9c57283e5038a11f436186c90bba355c4048fad0ce603840fa897905f2151a152c00916d908f6004841900661cf45c0879b10a219bc71b89a70012026c5e78ae4839300245b68b81164e4f94572418f831e00042ee8060831f00240198b810e7a3c143cd91b10392063c1978b128403240c4218f1e831f4f7c0c7820112050726004803317021cf400e809b000246c4030880f13f6254c4f1863d015a0c0c50289ad140226d41d98f0502ca1c640048b5716da278c11e86f281370024019879b0002018459c8b81152200d45ab85e303921cf404d8009052e46c20e4c1c90012026c59c41c980122ce40008061006a2d5c2f1879b1522007414b88f1122241e418140338ec2215400e879b17da00cc539401d8f3621844248009083221743cd88611b4e0aac0008061065a27e400e81c90ba22c4c14b8b5716722c9c2f189e9054a24a46c98ae50e1a012c313926c8393369c38c80090002018419d81050d760d141a58a4f052e2d5c5a48b39164e2e042f183e515660afc4f48c1d11de08ac11480e501c6252c4d8893b23920f0c1e2813f06ae239425d81c9053e11da1abc9070ad6402c263434b80122c4a1a2c009299d0cee19d834180122c4c1e88b38867700241a0833b16250d0600485e316ad0cee004829716ae49fc572433780122c4c5ab87e1164d0cb63cd88610d42211a0bcc18902f10c0e004800100c22d5c2f189e30c750c06004803516721e6c000806116922db45d8885517020c049ef8b2707ca204c2ee8a01130a03c42f7430180122ec442a8b8106ba00d459c8831149e19bc48184d705922bf493288131c4a0e2c6318a01038606f44a589a7116e3fe435f85ab0a8e142425d89431fe210fc18042fd80120cc442a879b15222e0459c91d915c90aae43082aa85eb00243fa42ef801237dc25942eb80122e020aec15d0e690b8614984530e5d0b3e3d18010857f0cdc8c142bb860608ec4f488f1109a42040728363137e2444269874317661f5431d4129889a04a442582b906e60bc448142b9908e33dc48142b189ce178c75242ad80020182153c1c3144d0a8639185370e410a6e26f918a850319fc4e14245941e1d346d64243876e09fa11ec4b10aba15fa11dc5e320e508d6198814111de5a2a118c1bd085611ea110c52f098615ea032c0651705085e29c85331325084ea2887390e6a06ac2cf812284130c7c16341ffa06612ea0fdc3dd278e12042ac81c3097507d625e929c83c31afc2ff8581131905fe3dd833502fd001611681ed000a35ca0e8c4f50021072e006853a838f09dc44541bf9a5e1cca0d9c3350ae901860308b62834f21bc2028447034e46ca0d8c40510b2111c8f981a790922e340d68bca833721640ccd32b1c422bb20cbc28f0ee1064e21b92ba8323214c5cd403590c600d48d58902806b218c8df8034831f455c9ef82931205061e2e8861903b906062a38c3d0b7905fe2f389e882f3594c10941678f921f2c43c876b193a313c33181d9094e1bac17981b30b4a00420afc8791e7e299206acfe3242e03541b5415d805a1cca0a2c879028a313c33085cf0ed61bac24c87e8828b21e403e8145193a1f6479041458b9e21e49058a650fbe3aaa03ec879246e20bc4ea8c9c805b0a4c146802d0022150c459807c80f721c462789950946076403d408188860202095c5cb17a5049637a834b102104460589136821b0c8c6144103884a1592080c8571bb61eb2079c913061503468d98bef08b901a622b87a1171a13f40d6806881830bfc05a40bd8526004205ac075283d010e3c18a0f142226d447f8df71cbe1bdc1268cbf0f86130c0208eea8013002402140ab89a6132c4d9858f23c605ca047cc051a610236477857880f3317c91c4069a4b64b1c1bd40598456108c1b240558c3a076c05a403d9c9e234c318403b80ea2462017c5330c7500ae1d08f4e80531fcc86a401b8ba248dc87e4019864628b200bc43124fd00362ba8970801701bc36c400980120064005801b151200a400b802f10e61ed4314880d01560194006806100560e7c4058039007a00ec55b80870b92015478281d70266061437740558e6a4d7c3f4403b80721ae4008803b03ae1e7c78294b71f161cd201ec3e313fe1c4c50084d122e900ee099829b0dda21140c29624807307440798130805f21cc314896103b60e94098802f007253b40d884a90fbe10ba01cc3a503b621cc52b883e805f18a40ed83a50262477c43980850b9220fc21786ef0b3a1684725818509822aacb074017801200a443987b50032006c544800b01560194140800d00c200bc07b802b074a477c00b80110b921a6c9a2401783b603dc18d8c290952174c0c1823b05d607ec00b8770805f0034030800900160a0401487b50032006c544862901560194308869b111234b4015c5dd101a0b84268808d14424b72014c00b007a00240558e8500c9006e004800b0156019415880688017002c0068061003600a44f3800d00c2177400c80090ea2) (ReplayFast.packedGroup 6 0x23aa04cc2ad0bba05e417e847110aa1d2c3a48ce102a61de43d187a10146004407086b1073e00d404c91b3069606bc5918eb7083227a484087f111de4c6c4df84cb127a267437e8cf30b1a219c1f0895a82a7215491982a5055a177442a874b0e92338439e815301c20e7c01a845f1092319c591846109064fdc4d38ffa82a70a9415685dd10aa1d2c3a48ce10e7a17e4424884718ce299c00885970fc6226c073870d0392036c0f0834b0906115c59140a3855a05e4238874b0e9217e41ad8ce10ef21e8c3d080110316028c4c789bf075e3ca4063868302a60722051c2ad0bc605e46708c3912aa27a42418dbf0bde41d459180a312d604d40f282a8875f11c415682a50bf20d6c4c78f2909d6178c30080d30d0626fc3d187a100221de467086ff04320ebc1a5845d143e50040d789830125078615685f906b6263c79484eb0d060a9406389bf0bc61d2c67080db28720d2c0f08779171a1bfc0c5846883c3269c4c782ad0bc617e41ad82a519c22a440f081ae8907255424185390c75121627584cb0ead120e4aa89e920ea0cf443340bf817e0eb223ec4f50c2d11c60bc873f02710efe45589550fde1ca41df864088cf13bc4ad895f0b66238c28b439f90aa0e7c06844638bba210222dc029183d11661988d8c879b1efc2b187c2878f0e9c00841d787ea00442e486eb03ae3274417843b06ea0f34233430f8c4e012c29285cb0b8a20849e38122815719ec1e34025804a02aa10ac215061d0576565815c834f00d40d344518c6a19aa221c6350ccd10fe31a8dd082c318d40b0443d8c6a154a030c65300c110ee3288060819f033c030442f8cbe0182216c64900c1053e0a78060884b191c030415582aa01820adc15b00c1107e2a280608823197403044038d520182200c69900c10fee34a806087f31a4c03043f58cb201821f6c65700c10f9e2a7806087cb1a9403043db8a8201821ebc55100c10f462a48060879f111c5308c0106f50f1e3c188ae87771df4a0a410b8bba042a047c44d011d0ee60368bf4876f0e5c686402f8bba00ba0b9c06f14c500860108172876321c45f943ad804a251a12dc62704b50eae224935c834f0c4c0d34101862604021d4c2f10f5d003e438800e874f18649ca402d852a00b21d2c85707d90e8e42a8c7c834b0694243432ba76a0cac1bb439f9d16240a1cec64d00c10e66327806087231954030438ba26e02c4119837781ee0e6c1bb4389974a04e40bc8efd2c22300a1c3c139054a4254073429180ca1e0c67082871c0a177c3bb891512b613bc2c08fd0814f3adc1a28b23054a06bc1a58ed907be0a446ff8a0d142a24e444e823d0786105c23c80a7053e07b482b43858272019497184311ccd0e061ef95a486e343247b440098012435203cc00900f100f6004803c86df00242b8435b8012278a1abc00913e1014e0048052867700244a8428780120a1a196c00912e90c0e00483ac8603002425940f1801203c217ec00909050be6004904285c30024a4242ab80123d4a14bc0091afd09ce00494dc847b0024a93422780125512101c0092a550806004906283c700241d841c980122bf20d7c0091671063e004887e82f300245ba413980122dea073c009169103860048b5681370024319409380122b9203fc0090e2100ce0048716804f40b40f9401d938223542a3400180121c643da88310002018400e8033013601fc3988139149e2db45c08b5713c6009c44d80e701c2130c0bc8dc6804f00244188731000201843da8a4f16da2e045ab89e301c2039c44d8b490e1a05e4a1584cb004e26a44d38d0318ca2554341919501260c0a013c0090d7e2f3c2d48ae50fae012c4c7852709be009a0bcc9811872261467f89a714021a0c35f919503e904e60048a4f170214b457e40e787f2070c71240e18eb638dc4ec89a70ab61afa063cfa30bc602a485b8fba80ff002403f8033003a026c00080610f6a2e040738bb101c22c9c17e80c70601039e004846d24ca204c50081391625038603f879b27be0b8448140c7801214045b68b2718e228144d68a01130a27ec527846d0bba27c46f28ae510123eb42f791ed038a2f3c26580c7017e0384364867312f207d42a3856b04e60cf41018227117902ce000806112060804149923107ba1cdc09a88130a5e251431f407f8f3601fc0598bc30066026c004846d05d657dc50088b70bae2c9a059c07f01ce52da03fc0090f36240c428807f016600440d781790a321c5a0bcc79b00fe039c04d846d000205e49ce806f0ace2e720bcc79b01ce1cca059c00901ce026c236879b09ea166c2ca87170e6e1f9c1598a3080ff1e6c4818851016601fc4fc80e7013611b43cd873303ce063a03fc79b1206214404d846d00fe1e6c4288033003a026c0bc8616831f164c51841798832063a059c0090f36240c4288419108e039c019801d013611b43ed871701662b2c0bc8519031f03dc0048afd15ca0e440e441799206214403fc07f08c102ce00487171206214420c846d00021464307807f0c42078c00886650b4e153407d95eb016611840048a850a9a150c5b68b8115ca071444a83dd02f1039e0c78033003a026c11e80e7054a00245c08b2715ca278c20f40e780120004030801d0066026c39e818f047a0a5c1ae8105149e2db45c08b2716ae278c40783e50bc638dc7128a0113f6))) (q (q (ReplayFast.packedGroup 6 0x1874069809307060d9a04bc28f013211c443c8eb716460d2c0bc873d02d6025c15683f500ca20bc53283dd081a06442ed80e107f20e7421d841f07b615b446e41918fe224f41e18edd0e3a04d460f866f0875025e0b585dd012d05ae20c843118d6019204bc8ef141e1fc449e874b0e92338439e809707960f0c0b5814107ba12ec158819100c90ac643c882f092e0c8472189d32449025e3f8893111da2f8c39e871d0562019401a80e119e2025c07380930ba2189c5dd42b191de283c38e8b9a84bf24ec507825e851f0bf459181af07be0d141a5841b1d6e02640bc828f07ea1d243a582430562081413e8c2b1c35090e591835508b2246c2ed893701c208f41fc824285632c8c1ef841b19c2032c01084bb209a177c46c893b057e438c11e428f964606bc1ef83450696106c75b817919c2177482e8357046a11644778ab3137e246c065893b045608a470d83c3055e1c743a4802109761bf4274854684bf0f141e18141027e1c7413d84bb107a1a242a34243826a10ea118d06f087507ce42c8e49089a0ae41d4940a83c30d6c07382b101c1065e070835b2c5905ee16a8242829710bc0a5413ba00218443c8819680d321540688069238d043e1988b2281fb1fbc33a8ba71069029609d898081330a9439e82fd08e2026403280fd164602943f7810f10de1014089832f069627dc220813502f60f4c0ba839701263bcc6b284a713020acc4a98071082219d483a417588820f4c92f928109463c3c12f410f814a1fbc07e8179013201943a58749054a33840d7810f066649d45078a0d142a26146fb88ab113a17c41a3834301960084118847908f613cc25d8853121e301c3958535096a028c4038c9282971044038410f80ca05e40d787ef054a33841998335085610a408780a30a8e142425d88df20be032c1f98c39130a22ec4d3814b0cea09da087c7930cfe20d45078a0d130a22ac82f84f30976243c2b5827f0a6a1caa052c2fd01fa2c8c0bc809900ca11c43a58749054a338439e8009043a0a3c2f085db01c2029420c81e1035e0b84213842908560fa404981c503e60e3406488cf141a043c88b817501d50fa607b93b51fe60dec0e4837d0432082c85286fe83c321bc202811323ea0f54217841113ea056c212807122d2521c1908011019e128c25384f703be046430b40a5851e176c070873d02f20bf404c806501fa2c8c10e8471014a0d2c0f0886f080a044c92889f7088210bc2088ef31ee10786052834b051e177c2f081790132019407e8009043a1d2c6709275141e28344c288b71bee22ac0f081c922321bfc37e8575121625c48b3872b0b0e35ca0f0c1af051e176c070809900ca00241f48de503c2039a1f4c1790e961d24670816301250296147809900ca002407e81790e960a94052867f107a283c5068df711564e8c03285df0bc200240bc8ce1045215d448591670e56161c6da438190de0c8c9588e0a814b177c2f0821d0e960a9467083810d0220f450688ab07d208a42ba80a487d30a9434093a28703338441295351b310a3e04c806505fa03f40bc84710e961cf44778a0f24ea0194152817916460024734867f0d020d6c33789e9137e23bc4e6821d08320a3c0d784290aca24241c0827f03da36621c0c56512ae1cac6b984b51b690a3e0bc8065043a21bc202811323ea0f54217841113ea40340ad807122d2024c190828924a2382cac780cf051e00ca154d177069508761528675226107ce61c891d02c703241c6903f1c1228d425d86f10eca17ca089c86f2c8103f60bc809908e20bf43a587490e7a0cc4089835b054a019433f86810cde05e4004816310de0874507927508620d2c07e81f2843b05e4032800902c622dc6fb88ef209a17840e082c92cae07241918e0b0e1a424c37e80e70696137c0f0809b0c1d0706670856500a612f410290c282c706bc72c842107be283c50688ef209a24e42f083c304f609f4029414788060f940084137869610c41d981af07023db2089c17908e2026419880650012044c1a5896f141a140c49c8a0f209a37dc45b8431183e28543a5874919c245dc0e481470eca008425d83e91dba14a41e18137012609ec9d186fd043218b407384e30551051e13e820504522302089c2fd19c205e43a5809900ca1d242388331001210cc0a381c117fa1fc47c788ed183e312c479892513622f8c20c811302c603f40e4820b0dee1bfc8618219075a502c6f1838f0125044e1528ce101c2044c82f866c83833384152874b08661d242ef85db01c2058c01087770eca256c25d81c1039203f441e8a0f130a22dc8e890c28383176c07085df0416430c490891b12462f5c5f18c31135a302c37f86fd107a086427784190b02502c36081c10125058e13e820502c6072410e91191182271a0b1c27d10de0c8c07e883d141e2834461893911560864395852f08c103f61ca832310de10640b184a900da4ed41ba80fd03bd11861ca83cb078604d41ee806106ee33220a3cce102f20a94032800908660ecc0d788a903e6377421083df1d96283c5068a130bc2177c6fd814705f224e44d680931bca0f0c073827b04fa28742ba884e886717744778c1f133a10cc21a89d70c750f261e483c3027e19b21f0c3c90e3e190a1d7ceb726a10aa61a5834525a9078667880e10dfe08641bb4153903a136a051c1c3037a) (ReplayFast.packedGroup 6 0xaf4386832480fb025c04c82fd0746013c3d9801100ca002439e803f10da05e43a58749105e00f40d780e701e2051403e80830b9e103c3f1845504c209541b94083857a0f749e38071030e06a40e6818301260944129919e80fb1cf404c803d05fa00fc436882f01e2051407380970746013c3d9801100ca00240bc83dd0e961d240d78e0b0fd2173c9e38b23030e06a4198809304ae0964088803901c20cec62e404f812e026417e83a300ca002439e803f10da20bc01e8179023203c40a2831904661cf408c80e710da020c1d18065105e0f743a58749035e013c0d493c7081204742e792a500fa0dcc337839b2532457430480e083532c8c198818701260ddc16c80e0830f2c8c198842119c224cc064838d116e097c121404f8466039c43683dd0fda1f942e782f3278e2c8c1988d1d01c24ed4049804f126609a449081fd1131051643681af039200cc00593c7186a2c8a08cc86d0ba24fdc0a28e450fd20bc408c414590da17449fb831905c604662e8886d06f60dcc0f18119179901f637586e527d6049c1bc403f8e7a026404b803f05fa05e40c381a900ca0fd401e81af092e1984004807d0d0a0384436814503d22c8c2ee80e702ae0db404941e981ce0fd42ee8661092e21b42e493c71c96055c04989a31d7207240fe831f04121fa4144859f0b46185c26080fa80fb177414e857d19c201f40178b23278e0cd419981e9107a1064214842b07aa014c0bd81350a721cac4e8907483d3177414e8ce1141a255431d810b042d00be2ee8421107a28344aa802f0905061e0bc81a900ca002404c82fd07ea125c14e886d007e00f40d7873d0cde3ee415982bd0e92061c506883d083210840e9c3d31645061e2ee8ce112aa120c83a8b23026a0f620a8c11101250516042830d01ee061a01fc099007e1b34367866f007a06bc0bc8ce10e7a05441fc869d0162177403282fd092e0a7418a87e90ef201f43a4814516461084241934e8353025c04c83a305f900fe01f815181c2176c01e81af012e02640bc82fd07460fd424b80650d0a01f4087814582f21d2c3a4803d035e025c670811d080e45b41e9813505120a1419a833320ea00444ce81510352261445b84ad06ea00841be824f0aa901f6477899d0c7a18ec09a871b183e1064210916d164500fe01e809701321cf417e83a300ca002424b886d007e20b464286d70c321f8c3f4831f006500fe89b83f50bba21b40d78011030e039c98d8eb903fa07ac01f80f11c1900fe0738497062a0b241d180650cc20fd4436835d0dfa1bfc58f84df0c1e1b5c3f487ed05da00cc163823f07ba4f1c47b8b23085608d201ec03d0e7a026443c803f105e0bf201fc03d0436026443c809705fa0fd424b86630bba0c840a281d303b61b6c36e809300fa07a4251837d072a0724064820b228a0cc459189f723ea10fc0b08285046e57ac01f41e983a60e8c3bc8065083211045fc8b230bba0cc460f86850c1e03820a2c09905fa125c19083f50bba025c01e8879094e12ac2208397164640ac049403d81320a3c04b803d0436026443c873d05fa1014627815f1646173c0e981db034a125424c86e5012605143f686190192039c019804f155e05f49db85dd04ca07a4977403d8436026443c873d007a172415882ab0dd60bf4b2281a50932313c3e981452b06167c2bd42b181320a3e68982fc807b03842ed803d1646101417e403d812e345c10d80990e7a0cc47c7891b05fa0f7443c8c4f0b9e198437586e503b600f404985b10391086e04c809702f2338439e82fd07461d243a58065051e03842ed82b107ba1014591833117fa1fc44778911127a086c15c80111ec64d84049837d0192116215cc66f0afa0fec1e4825f077a0f82158c879105e125c36886cd246e0c842d28d17094d0a3e43c83f901621774224831b04364dfc417421b88920c6c4968093019221e41ee8405189e2c8c2e7821b297e1162112d29901c1086e18d82f10fd107a62cf839c8357056c200843a813b17241fd86ea812f02740d5809701321cf417e847107ea044a04ec17903560ab404b834b01321cf40d782e1068a0cbc17e847107ea1cfc3a4874b10da20bc1ee93c70b9e027481f891b175230741b385db01a603841fc861108761bac19d963c813b0cbc35d8ce1097612f4473891503d21d9447789e9183a2534494891b06ca02741b341e9865e0ab403282051c36246c48e8ba9183a252c1b2821b0bb60894070830b07f2293423b41ab88e207a40d7809707c60bac2ee81790696026435d8ce10f6a0c4c03282e1068a1d243a5832f13d23074494894b123636946ba903f097a239c48a81ab07ba0276294809d056106ae189834b035e177419789e9125223c44888c1d123626c41a2806510da0ecc670873d105e125c0d5828f03920ae472281fd1816039a15ccce1069606bc1a285dd065e27a44948c1d123623c4488828f0392369410c8981060603c42f7428f8e921d2c197903f097623642ee820b043645146f1828e83570acc18a81aa85631b4c23b82cd061507a604b83e305d617741a580990e7a1014438882f08e2125c33081a7065e0c840328c1d1302246c0f481db01260324127883a83d30cbc4f489291542129c4d7801103d210645fc8fb90ef2307c0b5868501c10a3e10b9218812f025c17e41918706024a0b5c60f0c2e)) (q (ReplayFast.packedGroup 6 0x37dc17c86212986149209fc52f054a0f442ee8bfd122218ec33a835b0336019209ec34506de064410a8031016616a496185bf027e073c00895c5068a08541b78191006202cc280813d069504fe01885bf068a0dbc0c8821501664b0c2d4850106960df409f813d82f204e43bd803f105e10145918ed100ca0ab44e9813d109621242fc9427099104fe417840500de01b402581f70e724e840bb8aab062209aa059c8710572344c5e985cb189d00ee14693d5010210b46914031831a019405980e702720d140188871054a16dc3c18ce106960dbc11f834508da075c09f89a9141e381401d883683af277c09fcdf7130a1e0c8508fe900ff1a0416540419a2a17da018c18d00ca02cc073834b065e08540c8836f068a0df401883dd189e102c2028b230862010468981390f06039c03f85670b8204fc07084e70bb6487c91e8178827f076c30e85d50cde02c41fc83170bba12a4a9b845a80ff076c37581d70cde187441e84cd01c101062ac81390f06338415285b720523b445078a0d142200fc6fb89391cbe3b74ae88135027e10441e880608063063403281390f0633841a58041164640a45078a0d136a37dc07891e319e600c2020c13901ce0d141b78191042a02cc15c82a50b6e0634032878306fa01fc0788f5502f20aac0408aa502ee0a544fa826704da0bdc02082b5070d0aae09c80e7054a16dc25284a3036e0bdc36489ab070d063615680e70bba1aac1a540b384e60bac09c8215068a0b142238751031a113c17580e702720a9415588c50ef2117c428866f0165063617581390ea209cc1628345088e0ab40738ce106de08fc236817907de04944df89dd059a0a942db8cd91ece23146cf929b13f608143bc87810efe0c24267895310a2244c48b88b50cde151c40e82bd031a18f2166c44721963d9407042cb99e61bfc37e822b0c5904fe0a0813f028612f426d810919e615d427086fc858b2c8c17583eb04e60ab41a5832f08c50b0e3c18138857b444c79a425584aa1cca15cc871145a20bc18e8496851f1bfc1af883683cf1ccc0f3825587a201c20aec15b156e0572129c1e3040d0856129834506de064410a824f05d61cf412a4259886e10e43344255901e28044da89850bee0d3c37c425386fa0dbc0c88215068a0c8c12980f0849f0c8c64e886f049d094e025870d24f60b0c137419183220d2a10ac215051e019412a80e702721cf41b7834504b2094c15287832515094e0ed861d04a6062212cc28f04e5094e3b48258842b0d14147806506de0d2c12a80e104e6039c09c873d04a60ae410a8ed5141e37dc3c1825519e2039a15cc5ad0f1238bc55342538e7a1e2c95f8a0d142222ac72f8da10f7e0a9417b82cb10e2300c516805f02f108561a2828f00ca11b41b7823f06960384139832f02721cf42a3891304a6176c47688ef17ae397c50786f50f8a083410a4253868a0954073834b065e04e439e836f0b6e0a940ed887104a6096419d82b381e24552155c2eb01ce04e4152835b0b6e4482147c2ad04aa039c1a5832f0e7a2f6212ac73d0696140412a82ad055605e414785f9027b04e43bd832f19c2177482e8c1d11e21fc48aa921f137e26c448884d3099616341808cf30dea256c1b1813d240616ca147c255055a0df41a2836f051e0a941a5832f01c20d6c2f188ef183a27a44d48981131e497415682b18bc6411c2f880d30ee90aae1be834506de095414782ad06960cbc09c8ce1055621645d0805f03aa12942ee841913a6066c2be80e106b60aea155c25506961cf419782eb12920ab2147c04b03b62194313825303121614015968d026109561b7804b068a0df412a8627031209cc015c1db10e22e8402f802b104e352418b80b1026106260ed81890edd095603281390e7a0d2c12a8179174a0a242ee873d001b140467085db0bc2177c50c816d136622ac37986f50c060814006911c85130cbc4f48c1d11da45544ee8a0d1362273c3df8dc117361bd43d487230c06451c102858884ab0d141b7834b00ca09cc09c837d1742017c144842f04a90a26152832f050b1774130c6751cd509560ea804b019a09843108255026649bc134c60d08750986070835b04bf176c143412593663194092418990e2094c3b9857303ad03360aa89e1031203341eb806084b3125c43881d7077215cc038425781ea0956310865a84a70c741628a2c849f1034015424390c60c8c9358f4b059d08de0aa843a84670f9c1fd839c80771a0433f88330f8657448a3803b0429086e1e8839c841321e4627840d080a327468985cf08d64fdc54c815e826304c44de86e8813f03d40e794ed013e100c0da41eba3f2196a0f4c6210cb603d402583f709e2004418e92e909ea01c42b7852a826718840998f1500c2104c961852483c7138c38683230a1d075e43884970ddd07362f885f70bba130c1568525204201920d4c467197d061e0aa8060807f00fc2384183a78e0f520abc3f5073905162ee839c824f47b41fa409788ba4f3a042c61901cd01f6067843a809f44dc41693eb0dd100fe01f803d012e026439e82fd074621b441780650012013c043808507f6169434d808300f902162e48087010a0e8c032886d0dd61b949f5811b024e055c31381d700fb038444880e6809f1cf404c803d05fa21b401f882f009e025c1d187b300fa020e2e887e90fc6) (ReplayFast.packedGroup 6 0xfe427c816a80e7039c59190c7137e2c7c49484190bf20cbc670810500fe022c49d88ef017201cc3cc82ca817317a42fc81050172062ca5a801081730dac2a59367119203a2045cb23218e26fc58f892919c208f4ae4814104e20b2c39b8799087a152c25688c906d603a49b3407f8bd6050ca7a406f8c3a234c0868323156e1e7426c869f088a04b430a9345082a0b0452a87cf04cd015e1be834506de064410a800700aa01b400a82eb0e320194073832319c20d2c152806f0502033402b807f011602e47988565097a450c3ae820d1b6102e610a80ed068a001c00a82eb00aa06445078a0d130a431c5918acb0ee2033c05c80bb01e217da076c3d70e65022e21b87990456022a03fcf3513f630c40c98f3513f630c47988a01136a059414085651816242438c900b03ce2c8c2188a7080af0a04175832f19c219d46b0807f00ae0ff479a832d140227ec3cc88ef186217ac2f48f3100a615941b58205117a2424141407f8cea0334140807f1402283c8a18f3111aa23aa03fc0cd136a01fc3ae919280ff0cbc4778d6109e6136c03f890f103a1e6414182050452230a066d29f17164722043c4f309b612f4487856505063cc45078a0d11de207411488e080ff19d44f68835141e37dc3ad88ef19e6054a037c015054a0bac3bc8ab70f3a00c40e780f51646020425083dd00de06d40ad8675065901be337832c80db019402a834b001201b45918031000e08540c8836f068a0bac03781db05720824469406f96460a94003834502f20194004803d01ce0d2c1978ce101e2455437985e1136230c4606807f12dd01b60bc80650012001c1a2803d00aa039c1b7832306960cbc10a819106fa01b4175886f080a0ae425584a326a6020410e84df07ca183c08d861680db01940048007068a00f41a58125137e2834147405586de0d140038323042a06441a5870d03c6138c10384f108de05dc11796ab10c621bc03282eb276e1cd400481d30063431c9b44007869633840c8836f068a0df409c803100da0bac0438065055a0154152806f0bf2001a04fc1cf04ad01be036837d068a0dbc0c88031010e019402a82a5055a0bac09c8ce1020a11b4070835b00de47b41a688131c4a31940db898f056101be4c08c39130a33fc4d3811e80ab0ab402581db0c4e21947a18055026249dc0c284510d46172c9c540558c4e076c7a1806f00a9021e036883104e501be0c2818c80db06441b78031009604e41a5832f042a0d141be880d01660a940368c4f010e20bc42c806500de027c07680e10bb608440eb8287019a01c4a33828d154a0202076c09f027207ac310804b01da0754123865b02663c5413440ed8c42012c038818d063a12440cd828b022e1ce409783d70ee1027e152804b0cde19d41ad839d0876188404f83e71e2a04ec008824728a24a0a037c345042a01b46278087105e21640328031069605e401f8ba500de04e42ee800c810f01b41a2836f03220854018834b065e0df4076808700c903b605982ad088607540c28f431e22188406980e106b608ea043c34500da0dbc0c88215006202cc025813906960cbc1be813d085e01c418e816d0c4206340cd81b702e6083c043866f0275021e1b7806d085e01c410a834506fa0644018804b063a05b40cd817303fa04e43c18621013e02cc1528087106a32d450785a9136a26146fb90170399021e10a8345106203b41438087154a00420b6c34506de01b42178071063a20c40c88215006202cc025813906fa03841ad85db01da0a1c0cd803b954a00ea043c42f00e2021c01d413d850a0a92076c34b065e05e47de8dc080df04e41a58179007e2e94144406d82da0d1409e885900ca0dbc0c88215006202cc152804b02720d2c197878300da19bc33a835b0c420e74961856907a214940bc803f09be003490f406d82da0d1409e885900ca06441b78031009604e41a5832f042a0df403781eb03d201b426184d50ad21474070901903ae176c0bc92770cb60a1c91a80ec83d7177473541e990b20cbc03680e10bb639a40bc83d12279075e1a2885906de0df4248849f033647d412f406d90b201b405982a5101a012c09c823f08da17e40c68491093e066c8fa8b231ed210c41c28a111426018c72f89ad045608a4148419b82ee594208bcf15022e0f543098b2309be0e120c6c621009607aa037c18d068a04f442c806502721e0c037806d06de064410a80310166012c1a5832f06fa49ec247849b093e07a407085db1c9a065c14384df02f20f5477d9429019d06361a2813d10b20194037806d06de0644018804b02720d2c197837d24f639ac24d849f0bc607a4070413d827a05b620885dd068a0dbc0c88215006202cc09c834b065e33840b6818d033603841ad823b210a0d8427682ba831b0d141b78191042a00c405982a502720d2c197826100c905b620885dd0ab201b41a5832f042a0d140bc803f0ef623bc60e89cd1ee604fc904821d00c904fe29c803f0e4626042ee8b2304fa09e401085f0827b0d1410a882f080a01bc036836f032200c4025837d027a130c2b4813f03ee1ce49d08177155609ac132851d09323d0a09fc0310a0204e41a5832f19c205e401f877b22aa1bcc2f085df0bb626cc0b6413d842a04f42bd852f068a20bc2028b2306de064401880b3009604e41a5832f027e05e401f8f73139a)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0bc806502722e94591842101f206e4096409180ca00fc0028141027206bc048837d071a046c1a2409182f2338411f813d141e283450889b505de04bc5fb84650de60cbc19a822d0996024209ec179143206bc670823f174a17e435d88371b822504170842b084e19bc348854b226e1774049813d019226fc1948301066623da0a0c13900eb06bc0bc83bb0391001635d80b9007e140467081af02f2019409c8ba501c20eec50c85db000a283c5068a11136a04f472f8d8b12fa0f02002c1790bb604e45d282891432338470c8c471282159403a854b12ae23e409e89bf060223dc002914f139904f64d989e90de6132c08b413392f204ca05cc13900ca039c0d78ce1017203c409e8141083210ac210842916463cec03e87830bba4c6c19983350c5a1bf44df89b3187225b20a0c13d01e204e403280e7035e02e43c1814507ea0fe421d81351d962c8c0a080ce828b1e0c2ee88371442283a067c3f5024a01f41fc843b00da0f5c203828d02b6004406783d305e656820a0c7830e7a33e4379413d81e204e403280e701c2176c3c18cf1137e26cc61c896d13d1048633e812080bb01743e141338cfa04ca09dc5dd1f5904ce2dc888f0f8904c65d0825480fb0fe41fa815707a20f5c9e3807100fa05544f040b9817205e2097c8ab20ba3dcc096c52f024902e605c8139035e00fc0328b2301e2108492786f2823739e40a840b980ca2e9409c8179007e06bc08d83b301e21bcc4d889b317f62774301849d0a5e04942ee86f3136627744d88bfb1862455419980b8824b0fe40ab411fa57a024a05ccdc122161df42c1819f0171046e0788296822f0ccc0d9410d82823312081c3df06620a9467080e106b6178c4f488f111da252c4df891117ae4114081910123c6181c08687530cfa12f42a381092ce50436478891113d227744df91550f0a1f14447855d0c75040e20e8c4281eb028c36440ef8e862f9402c40ed8d861afc2d785b5014503363a98d9481771414379406187a2057403040b982f6300a04ec2e91e7102462fe88f88117067c96640898846040a043c719007e014c043827d2c2e26fa043d11900a501fe2ee8719007e338447688ef139e2674225872280e70d2c1d78b2280df006c436803712de015e3379638805f108441e802f141a09e4b0b401b892e1db414e886d003617445cf81c900ae043c3c68719007e33841d98333066a342c4d88c0d17f6595c6da87210e4609fc25a809080af006c24b876d10da17445cf81c907ea177438c803f22a5006e07383f50bba1c6401f8d5080331c6401f801b01ce00641fa804d8bba354200cc0e70032024c38c803f009a1fbc1a4404d81ce1e3438c803f006e03c45ec932f0de603844d883f917f6586c0a240378e3200fc159401b8032024c38c803f0ba200dc0268c9d02ce07644ea801b0cde186407085db1cd21c6401f80190126013464e81d902ce006c30c840d001e07243c6810f1a16015c4d883d317f64d62026c00f039221b44178113071e0f7468c8b22806f0064007804d03921744436878d10621c6401f8ce107ea125c68992370cc60a74190876d190a177401b86db00de1ecc16482f305da0b1c0fe86f5136230c46068bfb183a36d488c87210e461e3c25a80ef23ea2c8a037c5dd0f1a1c6401f8ce10afa168c29284c31a821bcc8aa84ad02c226c46188c0d17f6595c74191190e460d2c07789f7164500de2ee85d10e3200fc67084a708324fdc00882410c32038402b8685164620f460f833f067a28340858217077d0066436878d00e6313c00c81c900de039c03f803680df21b40398c4f003207240ed878d00fe20bc03787d90b921edc154407f83b60fd41d885dd072e380c1a5406f8dd601bc377407383b621b43b585cf0cc242f40af8bd30226187433780e7164653f4070406f8cde1874112406d87ce0e7202bc4190882089a018c03f02f201940048efd0dfe36d452f87210e461a0416984b50111001e02a806d06b60a9402b82ad00ca0dbc1a28007064608540c8834b06fa01bc025870d03c6138c27882530fce08bc43785a90b9a0bac01881a1001100c641a803114262c8c4d693c90d8e06dc1fb406f81ce0154036835b00ae0ab403280e1069601cc00484e71c26340c6fb806f0c0901ce0368057055a0d14003801505d6039c02a835b054a01940708ce10696139c0668073135228045078ed72286096465b40739a0637dc15b860480db0d14003837d06de064408681db00ae0ab4469820905d601b49e48b23218e26fc4c78963042a393c07386bb00ca015407087b5020a0d2c11f84e70e060b6c1b18b1f03021a3c302406f86c61c1a036c87907da105404e808080af0dbc1a28007064608540c8837d00ae0bac437825300da076c08688d3189e0b94104406d80aa0d2c19781e080af0d2c197805501c2178c4778a0f1402015c1a2836f03220854003800300ca0c8c670837d00da012c3868e4f09e209bc93d82a5059207f414e82451e6a4a7c88b808680db03842f1832f13d2263c96580e680af0154070834506de064410a834b065e001c00180650d0a0dc2001c32310c6000c121870d03c2390c4e988d280ab0d14003803500aa0dbc1a2800706460d2c197821503220df4032806d002a0bac02b810d11a60f7420c806f2962173c2e493c91646431c494807301da) (ReplayFast.packedGroup 6 0x4548138030803705e401f8139054a03841ad8ff7112e0e2463c9019141a284c0f68305135a0a94070835b0bb62ebc13b89e901520eb2005c2e1106d0016002886d006e06bc032801b0ec2002c591833107be00bc01985dd1b721fc40e48925071624cc049403387ea013c09283f9105e186417d843b29f2185a017cb2307be0cc4210876110da038417c85db1276283c7d78db90786263c0e4827100aa01bc03e400b800a019400d8761006e4aac019802f10da20bc9e385cf017202c489b800b0dd64fac0d287bd03464a941ba82510fd900ce002801b0ec20462017c0e10ec24aac02e81af10da20bc1ee93c70b9e00bc0418779156e062c019862709f500ce2ee80931ef2024c064838d01c21a1467083350666019c41e84290f763402017c6851136039a012c20d1161006e0328179000a006c01f81af006e21b40128b23001200cc017866f0d0a0384b1c804d01cd00be0bc803f19c200ba019c1790012006c01f833107be00cc09283f90a5e44dc39080931b522732019c3310842038417c85db1276273460f8deb0e4219bc09a852f07310096032800502f2006c01f80370012009401980b901ce03149a9809309be49a2019c5dd02f2006c01f886d01c24cbc07385d1006620bc9e38039141a386201cc8ab02360884390403381c21a1464e882902ca00cc4c78a0d10d620f4069841906f60f4c0fc809c806700fc070932f01ce1a142ee817919c226cc455905d2246046c68587230f1e0cd426184cb075a072413882750b661c3409183d30aca096c20c8c2301f10096436804300ae00cc01c80e7105e173c005932f01c20fe401293eb0dd5046e4d98c3913d24cec37c404f87ea0fe4027882e8233125c4158111851a084a067c765097502e630c882d10da17441d3801108a602e43778119193a20a477740b9892e20ac87740958bba417a048c73d193a1bd43798165004500ce1fa886d00ae332a005c0330015010e1fa886d00ae20bc9e385cf0072010c1fd81190021015e01c83f5193a20a40aa900f012210ea01bc00500ca0b8401b834b065e001c3b08719035e21b402b8b2307be01e40e480950bba2ff447787f11a120afc71d823511e624ec5078925045608f41e180551d36050c074900b121a232a04acb2306960cbc3b0809505f224ec1e1807d04e201be200890080af0cbc3b08ce110da017495585dd11de1fc44f48c1d141e2494498898f136226045e883670392034c02a80e10162328c30880e701e218745ec86f70276024c157816280ab1a14965883d01ce1de42e8870d0fc500de0bc834b00ca06bc002800900aa2c8c75b803701c202542ee905d141a01ba01bceb71646006c1a5886d0bb6321c0398037012619bc2e8826280ab0194002801b06960b84436832f00aa038404a85dd006e015c60f4055869601948bb81c9065e0b842ed8037183e1a1402a409590da0fd41fc8125087658e417d811b0c2e1874856407d8ec221b41fa882f04622c8a02ec76110da0fd40308cca80ab001438685d110da0fd401c899f00860fec00883190fa61fac9e38cd280871b94375963f087500e61fa81aa804b4ed42298110800b00e40028025035e0e34100809307160722012c00500aa00e2002c13900ca06bc05c80050072186404a8783004a2c8c72c8a0f141a37dc65f84df1f6a046a012c13919c2140435d83b300fa177401288ef1cd630744ef8a0f0d121a2c4d8891b128240fc02e40258f060d7435d833300860b7c012820b1891010e19a83330bba0d7467086bb03920e2c04980c9008632f44df8be31872284403b901b1282033c0294043866617743c18121141e28345088a15136a26146fb89551cbe22748f18cbf023a17d402188f70d1628f2090c0772036250447b4095827201940d780b9007218641a5812116463adc8148a0f125637dc4778095197e177406984df07f21852090c34b05c204e40328005007201f42ee811f1cc620da08fc78300c9047634485870c75046e1fc860e819f132c2fa407d80fa1da406740d788fe297423d405d8a8e04b402d8132807300e4032404385fe201c1f9805c807300e40d780e11646176c161901d1cb100e600280b90a021aec67081af027203842ed82c30072283c5068a11142a26d44958df71cbe227437e8cbd22ca59d426f8219115a0d2c08d811d01ae448c17c8067066a189c2d988f5045a0c1c1058042823706bc1be838d0402024c0e4804b061e208426184130de61cf439c40d7835e04e438c85010d76035a07cc0e10bb6047a06bcce11bee0384b3a811d22ca24ac4568cbd136a478c2ed912302360be421583350b6623d4116830701f1019e0708685141e340c45b8985012621ac08580c918e6035c03383ac823b10a417f816f0f7e1d5402e40398bb604e40d78ce1000a02e4090837d071a0d1410080930392189c0258039027a15f4346967509da047400889c5174623cc3e3413d8172001470c837d068a0fd409e89bf0dfa32f426f8219061e104c0ab818707f62e8491e413d988e386438c8941023504866708719024101761e6805c825b15942a384bd0cfa3622090cc471c32176c4a08aa70a8e152c08d89bf13ba459408b8c1d1302246c81f8120823715944ab854b0bb626cc89189e902fe045c26584b90de6157c29f40f98f860f341ac409187f60042002c091000a)) (q (ReplayFast.packedGroup 6 0x40cc10c888f1a9e1efc697803e809f0a9415685af10123384070835b020646dc87491a11b8a2c8c04980d30b6a115c1ba837b111e0e6c10c82490391008e00282ad035e006c1528139009a177467089b3187224748f18095027642842f784db12b2008c26581170e7a00fc1a983dd07be2c8c65c915700a200b40df404d8bba33841a58007065e03bc0188037134e20242d78547009a12ec0968c45027501368f18c33003900de197905c8063032c1f9910c805f134475d85b717ba03fa00dc005055a06bc00d8101074a376c5918779007e05e401280051bb600fc1d183a5284e0ab42ee88570d3a46f404b80930b320d2404281dc804b0cc42ee8ce105f2307449d89cd1302043404a82a08037001415685dd035e33841a58007065e009438c8001003604e459180ef183a23bc20d83df1362246c49d83551d360f0c81f80c32016222c483867c804b00141568179007e0d2c19780070bba06bc670905d183a23c447689291302246c48889cf00b2025409d878f003a12ec25e87cd0a8e02240ca80df033a0d943218229042d007610683f11c35006e42b8c8d0a162b3c8738d2e80170ffc2644005800a006c00581af0bba01941528ce10f6a00bc00e8b23203a316a00ec675076600745068a13006e009200ec3b30bba19d403b88d5107200944a589a720c21b0c35f801d08ea0dfc02d813b13020ce423981fa804b30e48508024805f19d46e48981130e30e46188bd7134e235483086c31ff2028c1068c0a804b30e42ee85ef0996448c4cb802e8017002c38c801b0f6a00144068ce1035e0a94032804f009a2c8c21083311bf6024c02a80310402072441c8a0f14260be44da89ad1bca039c0788ff904ee1bdc01286f28063013459183df0662019421087191072283c5068a15130a22dc4778939113a00c493083530bc2147a02ac005054a01940d7801b0016013c0268b23084237ec04983310cde0d6c33f868101ee400430b862101ce03c417d8391026a4c6c7658deb0bbe17843cc893b00a626d4590404f80ca06bc005871905c20d2c003832f00aa013c59183df107204dc5078a0d142a22dc49c889d1c3640fc9308edd0a061452027c01b00161d84027800b00361d840ae805d030652dc647405586960cbc00382e100ca001415281af19c2002c00d87b50cde19fc340805700ba2c8c03c83df00aa24ec4a68a0f078611e472c82d7053e0b44079405d8ec205749e394a10071015e337804280ab24ac477882506a101363b0815d009a013e2088060809b29449e383d507b21154146801100e20f9c21781868073010c21d842f00e100de4d68808805f177461c802e80170014152800b00ca006c04c81af0f6a177433a817919c2002477f8e691aa203f45078a0d1426042c0568985115626b47d685ef0f1e1c8c40486bf099607d40f8827500a5002e032800902f2001404c82a5035e00dc3f785df0bb617840cb800b06ba00e4049804d0cde3bf45078a13136a26b40e3403999c207141c680c9009e00e477e8cb3141e28344da898511a222dc2c781150176221a01cc67f0d0200e2027c38d038a10a493a825d141e0fcc4da888a807303241c6850900a6232c51a80eb1961002e2f085db0fde019400282a5035e338400d87b505c20d2c005821f141e2854495889d007204140038d7520fa01641148777118e245407481bd01ad00e61a587ef035e33840498341038a221402c80d704521ddc48a403780ca00240bc800501320a940d780330bf200e41ae80370126013433783e51dfa283c4da832b1a160722026c0f72002185c31084df26a6039a01bcce10192013c01b8efd141e28344c288d1116e046c2c7804c809f03244f48c1d119e26c44c0891b1a1617cc026c4d1110d00de340867f0cde0e340e28333009a10a493a80af04ba283c29783f3130a00dc1ce404d86660cd42a580531192132c075811b0a4100e6032834b1cc6002a01bc42f082217bc2f88071053a02fa019c2a519c203841ad8197219e3fdc68280a9141e28344c28d0311563eb485f87230e4213ac0f881ca805f25542f880a120e9006e0198139000a0a94670801b0e32019401c802f0bba20d47358a0f141a284407e80ad136a26146fb8a3d12aa397c65e8cbf0bea18ec81991e303de04740b484b514b500be01c8037006604e400282a5035e006c38c8065005e2c8c10184211cb237ec0538a13012626b46f28e0501cd00be00d8005031e00bc02793c7009a10bc0c3872d105d013e3b383d100860f9491e4039806604e400282a5035e006c032866f0cea19fc34080391646010c026842f046d01369e3801b1742044403840438822086a01cc4211cb20cc41ef8a0f141a284447789b5116e37dc49c8e5f0bbe17848f18cbd078640cc16981c0806f00cc09c8005054a06bc670806501c20d6c2ed8e4d09d643a405589b5130a478c7d684db022e39aa019c11f027100c6246905e805f208c098842f0812055421d900f028d006e0bc800500ca2e9401f8139054a06bc6708da31432006c2fc802f141e28345088a13136a37dc4558e5f0de6362c70e8bb30e463dcc3df849d0c160a9c4ad890912ae12f48b3911d01960fcc298402f800a01940d7801b0bf204e40bc82a5174a368c073803f1432338400589411382151c45083bb00ea01246f28093038a227c1c680c9139a) (ReplayFast.packedGroup 6 0x134029804b0eda0004191870d10de1f4c6278501006e052c02b80490125015e1ca83ab0956051c779843a8093001c024834a80970004191870d10de1f4c62782071c1620bc64282f30fb9012611f82a502f227bc2f08009000200f4670804916460e043b68c9d0122052c6ef81868093177c2f0832f019210c45f382290eca2284024810701b20dac33f896f141e26d445b9041111500de006804d00a6011404980371312012c087405380020c8c386886f0fa6313c3b0820721fe2adc69b903d0a25013600680010082039c078803d01261bcc06489b91896414a022c045004d00d601a8000804f009c0324047800210140ba4045801a010400cc001003205e2020c00d0073005400040378696024c1978988801b0004006803710e200e41ca838b075602dc0498b2301920104073817d0bba0fd400980230021010630c8046807304e4006802700ca1e0c01b834b004a0cbc2ee89e911e223b44df8c4b17ae32fc67991e309be00e407380f1019a138401085f280733d141d3866f005e01ca01bc00d02f200fc0008871027201041ca80b716460cc401c80e70c3200da020c00d004e01940bc8ba5007e04e4670800706960cbc0978929137e1d0c65f8cbd19e6137c01c80e70c3200ac04992170082177400288ef22aa38ec4e684cb05461e3c7b980d50b1205ec60f404187f23d1201cd14117b226c40928bfb2bc1009e00082ad00a228e4865803f000e0d2c20c89d3003e0cbc5ec892901ce0d9c069830c801b04e4000800d10b206640bc877b055a015c1a5832f007e177400288ef183a455413889cd09a63dcc8fb813e801b04e4032801b174a05e41528da301ce00fc2fc8ce10002003401d809300962c8c198900d0bc2177c03389b11302269448d804d1115003609c806500362e940bc82a51b46039c01f834b065e0a1400682888037009c152803900ca0004101840524a200b400d8093130245fa01cc0270392082c0328139000e0d2c1978223214a32f2013c13900ca000402d878306ba08fc152846d00ba00b459180410072041401d80f70726039c01389350b6e051c4538617008a0a6a01cc05b054a0194000805d005a2c8c1988139072a17e4670809300c2403428085e10bbe019c4d88981134a246c026888b0cfa1cf43b281e5040a0eac37b8147098600e448f80fb08fa345a026c0c9218642c42fb81bb040a19fc378805322921194508404180ca016c152800100ba00b459181390f063384020803b01ee039c013928b0502051c3a98755009a248450890410cda20da020c05b054a019402e802d16460cc409c87830bf2338404980c900c2140480685e10bbe019c4d8898113b6246c8f18041208228d406740679862303488b8f2f03510186152806500b6000402e81390f06039c04d928b0e7a0eac0a3860f05f612fc125405d82721e0c00086750bba0a146ee80fd164604d44fb405b800e0d2c09c80650f060cbc1528ce1050a002c5918431205222145078a11045226d445b88ef1cbe478c820876503fd016634b8057800221641ca812880a3113c000404f800211048fa403b81ee00ec04f902d03a1013607b8be32042185a01dc621170d00b6000844113ee3cec8fa8293005a00ea025c001072a101422089f71de647d45049467155e0a6201dc15b02aa00445d080710e661694021400b80021014005401b8bba0ce2005c03b00365144025814707fe2e3400588230261012e036843b02b6004201cc3d7097e1302005c001080a01ac0aa818700720f9c005401b8076000440d8ba12562006c0c383e7002100ee000842f08222e84038828d007500ae00083a1009602cc0158188808f20b41e34037806e00041ca887100621b94330807b2646345a01bc001075602c2018c001072a17142e58d1700f500be000887101023cec8fa8497005d00760008871080a110405b91f5105e0e5411c801c805f006c05e4025800221c41fa812507f2008c21d83d107ae23a485688dc80470fd4119401d9e422e82009c0130001006e0008405088a20bc1ea814d1741004e2008043087629940a78ba0800b3b6c391400180360a940d78005055a004c3da8001013205e40118929134e0094003801c804b006c15281af000a0ab401189a71012263c009800102f202642ee8ce106ba0e7c070835b00d246dc34180c723422c8c353833107be009416e808c803b17746a88ce106960cbc02c88ed0fe200c484089cf124a134c3c7801d03ea03d2011c0050026000400d82ad003e0e7c034810f20b9007e01b834a80270014156801b054a17740d78139009a0154009837d04020e340e48093003e258c4c789a7137e008c6f280e70b6e00bc3644023854a16bc40480550bba3384070835b1abe121487486c301ce06dc158898717ae478c06388b8803f001400982ad0bba30e42f8834313d1004e00282ad035e006c1528139009a0d742ee8831004623f44a5898f134e26fc4ee88090b5e013c00981c3082e0fcc018848106620302009c2a502720ab42d781af101201546708051111e007c00984db097a024c452810911ae0e1c0238de50392082c12640558ea6134c73e813a803f478c10683f11d59004e2ee81c50192004c17386b31af2082c00f4051855a16bc1ae8ce110620cc4591805127be19bc48186bf059216d405a814901d9014667087790dfe))) (q (q (ReplayFast.packedGroup 5 0x3e3c7534005800607240008005055a2164724820b001600fc37a89b11372312c00680e103e645fc049400d889a21242d282ad0bf2178c04784fd1f1e06b41e78b22801700047248859089a21242d28831000607246bb8199076e1cc40d8809316460e3c1988c40800b019400181c90272080c0278271000a038400d8ba502f2395c60d8c02800b01941528003039204e4002916102f10016001820300ca0a9409c82110059000e00680050002000c007800b002e00e403281a71d6e00f45ec80e6801b0014001800b07460192001c00d01c200140058021002e178c006800100ca0d6c1a581a7065e0cdc12780028043002c006800500020c8c1ca8065000221bc068844d1e4a023a00bc00b055a0192005c00b001a03842ed8005000200540bc803d10621e34997801901ce0d6c38680730702093c014400b80020e5400680e10bb6001400a8179007a0c8c437878d265e0064073835b0e1a1f4c6278d29083211040878c1e800b000400b800500b20192002c1390f06003407085db001600fc0bc8033001a038409c8783001600fc99780e702f2176c0008017072a0d7411f8871006202dc591802107ea2f4c1988faf02b200144c789bf09da09f413d80f911ee0c02010c00d01c21a14198807e8017003407085db02721e0c01082a506b608440058ddd1645008600680e10bb604e43c18001002e0e5443880b716463ebc4df8a0d0dfe08646a584191a2e20f43428022802f00340708017007e05e40158065003f0d2c1978007055a178c09c877b19c2000400f921f11da1fc40029155125226fc27684eb17ae249413884d319e623ec3d4802106aa0ed48fb8b22805704e400b81790ef600fc00680e10bb600ac019c2a5042200ca015c00d01c2005c01f813902f21dec99780e7005605e401f800d00530d2c0038034802f0d2c00680e119c204e4000801700ca0ab402881b10bc60d6c5918eb700aa5704242835713d208ec27689b1130226fc07280e323c6025445c40179062003407081390bb6005c152835b0422002c1434017801a00dc1a5800700560cbc07085db012603740148023005e005c591403781c204e4073803700ca0144152835b1c7900de2ed84e700021e0c3d8932f1c9a2244152873d0cde0fd40218a648057189c015403581c2024c06e832f0192176c4f487f124fe00144c78925011610c45248a3506aa0a8c0bd40298d0a08ea006c00d006a01940208037000200a4006886f049e00ec022803d02f20124152403b8076094a024cce101ce03c49a986f309ca26c46188c0d1b3208641bb834b065e30744128681087220f201bc00d006a01940068035008a) (ReplayFast.packedGroup 4 0x5e472b89b1001a019401380e10e62007c7c787ad1645003609c8003039205e472b89b117f600fc0028ba50c06300c2978271001a176c2ee812501c1003600181c91cae26c46668f8f0696013c591400b80020054002800b055a0032005c03f000a1774005800d80320192005c003039200141d18ccd069500263c18e00800b0a9400181c9000a0d2c670800100120ab442c85dd00160664070835b01b5002e002834b0006072401f8ccc8013000c0e480050696338400080650012005400d813901c20d6c2ed82c30446018c65e8369086e10e44df84ed120a1592004c065000a0d2c00181c922ee05e2002c001000a21bc00181c9002a00f40048065073e3924070800d1d4d00260028001054a003c33a800b00122c8c4fb9251026a024c052917e801319d40008015007a000c0e4833102f2002468589b1186230345fd8c1d107a595c3c785eb0bd210d4043400b801e00140008015054a21bc070800b164627dc09a8047072e339404987591339002e00780e10bc600140058000801f00140008015007a0a9400181c9001e2c8c198817919c2002468589b1186230345fd8c1d0dfa446437f87210bc2177c3bb858708d21b7c340883c801f00044378405088227dc023815502b60e5c64e81df0226129c190814a8017000c0e48015007a)) (q (ReplayFast.packedGroup 3 0xb8c1b94015800a008c0178b230662000c0e4820b0029003e002800d001617740078b23005e005c24b8827051a2a9200bc05100ca000c0e48139003a0d2c1978008801f002c006800f000a0cc4001805100ca17740e4820b0272006c0498019002d006e0648e09187e049a00cc001104e344c438800303b60e5c25584a504722a9468b40159882024a007c001000a00340078ba103b2017c438800300161da4193873d0662014403285dd039204e400a801780120d2a00ac33104160e5c0498e0912422f5c685400f866200142ee8001000607241058871105e0f746378352801b002c00181c9027200040028871007e) (q (ReplayFast.packedGroup 2 0x17c0b8400f80022c0c00c887114ca04ac01b4009801a002c002800f00220d2c00485db004a0382004c005004600bc591833100a2019400181c9001204e2008c005004600bc591833107ea004c00880010006072410588711a2e005c04980151c12176c49080e117ae049437a83d10e7a299200bc3970b22) (ReplayFast.packedGroup 0 0x17a8001000a21c4001800b03920034004837d000e0e3c04981db001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2185203 : (runProg 6 (evenMask 217) (s2185203,get4 s2185203 0) p2185203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h44 h46 h50 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2185203 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 Z3094 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z849 50),Z3876,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1509,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3316,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3962,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1613 u64 64),Z2392⟩,⟨⟨Z522,Z3512,Z522,Z522⟩,⟨Z1174,Z4047,Z1174,Z1174⟩,Z1799,(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u26 Z1377 26),(R Z4165 u60 60),(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u7 Z1965 7),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3198,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z905 51),Z3902,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1538,Z2258⟩,⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3982,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2416⟩,⟨⟨Z563,Z3568,Z563,Z563⟩,⟨Z1204,Z4082,Z1204,Z1204⟩,Z1842,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u71 Z2002 71),Z2840⟩⟩,⟨⟨⟨Z141,Z3246,Z141,Z141⟩,⟨Z952,Z3922,Z952,Z952⟩,Z1561,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u42 Z428 42),Z3403,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1100 70),Z4007,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z596,Z3606,Z596,Z596⟩,⟨(R u26 Z1271 26),Z4104,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1880,Z2755⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,Z1449,Z2039,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3298,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3942,Z995,Z995⟩,Z1581,Z2369⟩,⟨⟨Z487,Z3454,Z487,Z487⟩,⟨(R u71 Z1139 71),Z4027,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 Z1749 51),Z2479⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1328,Z4136,Z1328,Z1328⟩,(R u6 Z1918 6),Z2781⟩,⟨⟨Z789,Z3829,Z789,Z789⟩,Z1483,(R u57 (R u42 Z2074 42) 57),Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z858 50),Z3880,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1517,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,Z1617,Z2396⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,⟨Z1184,Z4067,Z1184,Z1184⟩,(R (R Z1823 u44 44) u52 52),Z2690⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,Z1383,(R u7 Z1973 7),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3202 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z913 51),Z3906,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1543,Z2268⟩,⟨⟨(R u1 Z382 1),Z3372,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z3989,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,Z2421⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨Z1213,Z4088,Z1213,Z1213⟩,Z1849,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1422 u90 90),Z2011,(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z164,(R (R Z3259 u123 123) u125 125),Z164,Z164⟩,⟨(R Z975 u52 52),Z3930,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1565,Z2311⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3425,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1110,Z4011,Z1110,Z1110⟩,(R u42 Z1698 42),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3614,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u26 Z1277 26),(R Z4110 u60 60),(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1886,(R u50 Z2759 50)⟩,⟨⟨Z761,Z3801,Z761,Z761⟩,(R Z1453 u61 61),Z2045,Z2888⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3302,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,Z1585,(R Z2378 u106 106)⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨(R u71 Z1148 71),Z4031,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u51 Z1758 51),Z2484⟩,⟨⟨(R u6 Z638 6),Z3658,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4142,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1938 70),Z2788⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1487 26),(R u57 Z2081 57),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u90 90),Z3884,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1529 u90 90),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3327,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,(R Z3974 u60 60),Z1043,Z1043⟩,Z1623,Z2404⟩,⟨⟨(R Z551 u44 44),Z3540,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,Z1829,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u7 Z1978 7),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3912,Z926,Z926⟩,Z1547,(R Z2273 u106 106)⟩,⟨⟨Z391,Z3378,Z391,Z391⟩,⟨(R u6 Z1077 6),Z3995,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),Z2427⟩,⟨⟨Z578,Z3579,Z578,Z578⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4093,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1857,Z2742⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1427 u90 90),Z2022,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z190,(R (R Z3263 u123 123) u125 125),Z190,Z190⟩,⟨Z982,(R Z3934 u60 60),Z982,Z982⟩,Z1570,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3434,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1120 7),Z4015,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u50 (R u42 Z1707 42) 50),Z2465⟩,⟨⟨Z612,Z3619,Z612,Z612⟩,⟨(R u26 Z1286 26),Z4124,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1895,(R u50 Z2764 50)⟩,⟨⟨Z772,Z3808,Z772,Z772⟩,Z1468,Z2054,Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3306,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,Z1592,Z2383⟩,⟨⟨Z504,Z3483,Z504,Z504⟩,⟨(R u71 Z1155 71),Z4036,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R u50 Z2560 50)⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,(R u70 Z1946 70),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u26 Z1492 26),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3897,Z898,Z898⟩,Z1534,Z2254⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3978,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,Z2412⟩,⟨⟨Z559,Z3550,Z559,Z559⟩,⟨Z1196,Z4077,Z1196,Z1196⟩,Z1833,Z2700⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,(R u71 Z1994 71),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u115 115),Z3916,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1553,Z2289⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3385,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1093 70),Z3999,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1661 u49 49),Z2434⟩,⟨⟨Z584,Z3591,Z584,Z584⟩,⟨(R u57 Z1231 57),(R Z4099 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z745,Z3782,Z745,Z745⟩,Z1433,Z2033,Z2863⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3294,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3938,Z987,Z987⟩,Z1575,Z2358⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨(R u7 Z1127 7),Z4020,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1743 u106 106) u114 114),Z2473⟩,⟨⟨Z619,Z3629,Z619,Z619⟩,⟨(R (R u26 Z1294 26) u58 58),Z4130,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1905,Z2768⟩,⟨⟨Z781,Z3823,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),Z2062,Z2901⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3310,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3956,Z1013,Z1013⟩,(R Z1609 u64 64),Z2387⟩,⟨⟨Z513,Z3505,Z513,Z513⟩,⟨Z1165,Z4043,Z1165,Z1165⟩,(R Z1795 u115 115),(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3689,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1373 u123 123),Z4161,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2806⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,Z2170,(R u122 Z3090 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3095,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z852 50),Z3877,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1510,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3963,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1614,Z2393⟩,⟨⟨Z526,Z3514,Z526,Z526⟩,⟨Z1176,Z4063,Z1176,Z1176⟩,Z1800,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1378 26),(R Z4166 u60 60),(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u7 Z1967 7),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3199,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z907 51),Z3903,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1539,Z2259⟩,⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z3985,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1635,Z2418⟩,⟨⟨Z567,Z3569,Z567,Z567⟩,⟨Z1207,Z4085,Z1207,Z1207⟩,Z1846,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,(R u71 Z2003 71),Z2841⟩⟩,⟨⟨⟨Z161,Z3247,Z161,Z161⟩,⟨Z962,Z3923,Z962,Z962⟩,Z1562,(R Z2302 u61 61)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3410,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1102 70),Z4008,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z599,Z3610,Z599,Z599⟩,⟨(R u26 Z1272 26),Z4105,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1881,Z2756⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,(R Z1450 u61 61),Z2040,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3299,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3943,Z996,Z996⟩,Z1582,Z2371⟩,⟨⟨Z490,Z3456,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4028,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2481⟩,⟨⟨(R Z631 u69 69),Z3653,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1330,(R Z4137 u60 60),Z1330,Z1330⟩,(R u6 Z1921 6),Z2782⟩,⟨⟨Z790,Z3830,Z790,Z790⟩,Z1484,(R u57 Z2076 57),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3103 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 (R u26 Z860 26) 50),Z3881,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1522,Z2205⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1619,Z2398⟩,⟨⟨Z530,Z3521,Z530,Z530⟩,⟨Z1186,Z4068,Z1186,Z1186⟩,(R (R Z1824 u44 44) u52 52),Z2691⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,(R u26 Z1386 26),(R u7 Z1974 7),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3203 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z916 51),Z3909,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1544,Z2269⟩,⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3990,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1639,Z2422⟩,⟨⟨Z575,Z3575,Z575,Z575⟩,⟨Z1214,Z4089,Z1214,Z1214⟩,Z1850,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3761,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1423 u90 90),Z2016,(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z187,(R (R Z3260 u123 123) u125 125),Z187,Z187⟩,⟨(R Z976 u52 52),Z3931,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1566,Z2317⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3427,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u7 Z1113 7),Z4012,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u50 (R u42 Z1701 42) 50),Z2462⟩,⟨⟨(R Z606 u5 5),Z3615,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u26 Z1280 26),Z4111,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z1889,(R u50 Z2760 50)⟩,⟨⟨Z763,Z3803,Z763,Z763⟩,(R Z1454 u61 61),Z2048,Z2889⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3949,Z1001,Z1001⟩,Z1586,(R Z2380 u106 106)⟩,⟨⟨Z500,Z3477,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1760 51),Z2485⟩,⟨⟨(R u6 Z641 6),Z3660,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),Z4143,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1940 70),Z2793⟩,⟨⟨(R u1 Z800 1),Z3837,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1488 26),(R u57 Z2083 57),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z3885,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R Z1530 u90 90),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3975,Z1045,Z1045⟩,Z1624,Z2409⟩,⟨⟨(R Z552 u44 44),Z3545,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1191,(R Z4074 u60 60),Z1191,Z1191⟩,Z1830,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1400 u60 60),(R u71 Z1988 71),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z3913,Z929,Z929⟩,Z1549,(R Z2275 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3996,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),Z2430⟩,⟨⟨Z579,Z3581,Z579,Z579⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4094,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1860,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2023,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3291,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z3935,Z983,Z983⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z474,Z3436,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4017,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u50 (R u42 Z1710 42) 50),Z2469⟩,⟨⟨Z613,Z3620,Z613,Z613⟩,⟨(R (R u26 Z1291 26) u58 58),Z4127,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R Z1900 u69 69),(R u50 Z2765 50)⟩,⟨⟨Z775,Z3809,Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),Z2059,Z2896⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3307,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1006,Z3953,Z1006,Z1006⟩,Z1593,Z2384⟩,⟨⟨Z506,Z3486,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z656 u46 46),Z3666,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4158,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1947 70),(R Z2802 u114 114)⟩,⟨⟨(R Z814 u49 49),Z3854,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u26 Z1493 26),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3195 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3898,Z900,Z900⟩,Z1535,Z2255⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3979,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1628,Z2413⟩,⟨⟨Z560,Z3563,Z560,Z560⟩,⟨Z1198,Z4078,Z1198,Z1198⟩,Z1837,Z2703⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,(R u71 Z1997 71),Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u115 115),Z3919,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1555,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z421,Z3386,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4000,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z586,Z3593,Z586,Z586⟩,⟨(R u57 Z1232 57),Z4100,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,Z1439,Z2034,Z2869⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3295,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z991,Z3939,Z991,Z991⟩,Z1576,Z2359⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨(R u7 Z1129 7),Z4022,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1744 u106 106) u114 114),Z2474⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,⟨(R (R u26 Z1295 26) u58 58),Z4131,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u6 Z1909 6),(R u50 Z2770 50)⟩,⟨⟨Z784,Z3826,Z784,Z784⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u42 Z2067 42) 57),Z2902⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3313,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3959,Z1019,Z1019⟩,(R Z1610 u64 64),Z2388⟩,⟨⟨Z516,Z3508,Z516,Z516⟩,⟨Z1168,Z4044,Z1168,Z1168⟩,(R Z1796 u115 115),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3690,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4162 u60 60),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,(R u51 Z2807 51)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u26 Z1499 26),Z2181,(R u122 Z3091 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3096,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 (R u26 Z854 26) 50),Z3878,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1511,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3964,Z1032,Z1032⟩,Z1615,Z2394⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨Z1178,Z4064,Z1178,Z1178⟩,Z1812,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1380,Z4167,Z1380,Z1380⟩,(R u7 Z1968 7),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3200,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z3904,Z909,Z909⟩,Z1540,Z2266⟩,⟨⟨(R u1 Z377 1),Z3353,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3986,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1636,Z2419⟩,⟨⟨Z570,Z3570,Z570,Z570⟩,⟨Z1210,Z4086,Z1210,Z1210⟩,Z1847,(R Z2723 u49 49)⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R u71 Z2004 71),Z2846⟩⟩,⟨⟨⟨Z162,Z3257,Z162,Z162⟩,⟨Z965,Z3924,Z965,Z965⟩,Z1563,Z2304⟩,⟨⟨(R u26 Z433 26),Z3422,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1103 70),(R Z4009 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1695 42),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3611,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u26 Z1274 26),Z4108,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1883,Z2757⟩,⟨⟨Z758,Z3791,Z758,Z758⟩,(R Z1451 u61 61),Z2042,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3300,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z3944,Z998,Z998⟩,Z1583,(R Z2376 u106 106)⟩,⟨⟨Z493,Z3469,Z493,Z493⟩,⟨(R u71 Z1144 71),(R Z4029 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 Z1752 51),Z2482⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4138,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),Z2783⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,Z1485,(R u57 Z2078 57),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 (R u26 Z863 26) 50),Z3882,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1523,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3972,Z1039,Z1039⟩,Z1620,Z2399⟩,⟨⟨Z548,Z3522,Z548,Z548⟩,⟨Z1187,Z4069,Z1187,Z1187⟩,(R (R Z1825 u44 44) u52 52),Z2692⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1387 26),(R u7 Z1976 7),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3910,Z919,Z919⟩,Z1545,(R Z2270 u106 106)⟩,⟨⟨(R u1 Z385 1),Z3375,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z3991,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,Z2424⟩,⟨⟨Z576,Z3577,Z576,Z576⟩,⟨Z1215,Z4090,Z1215,Z1215⟩,Z1851,Z2729⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1424 u90 90),Z2017,(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z188,(R Z3261 u125 125),Z188,Z188⟩,⟨(R Z977 u52 52),Z3932,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1567,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z448,Z3432,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4013,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u42 Z1704 42),Z2463⟩,⟨⟨Z609,Z3616,Z609,Z609⟩,⟨(R u26 Z1281 26),Z4112,(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1890,Z2761⟩,⟨⟨Z769,Z3805,Z769,Z769⟩,Z1457,Z2049,Z2890⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3950,Z1002,Z1002⟩,Z1587,(R Z2381 u106 106)⟩,⟨⟨Z501,Z3479,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4034,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1763 51),Z2486⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),(R Z4144 u60 60),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1941 70),Z2794⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R u42 Z2126 42),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z896 u90 90) u114 114),Z3886,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R Z1532 u90 90),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3976,Z1048,Z1048⟩,Z1625,Z2410⟩,⟨⟨(R Z553 u44 44),Z3546,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,Z4075,Z1193,Z1193⟩,Z1831,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,(R u71 Z1991 71),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3914,Z935,Z935⟩,Z1550,Z2276⟩,⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3997,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),Z2432⟩,⟨⟨Z580,Z3586,Z580,Z580⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4097,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1864,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,Z1430,Z2025,Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3292,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z3936,Z984,Z984⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z477,Z3437,Z477,Z477⟩,⟨(R u7 Z1124 7),Z4018,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1720,Z2470⟩,⟨⟨Z616,Z3623,Z616,Z616⟩,⟨(R (R u26 Z1292 26) u58 58),Z4128,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R Z1901 u69 69),(R u50 Z2766 50)⟩,⟨⟨Z777,Z3810,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),Z2060,Z2897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3308,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1008,Z3954,Z1008,Z1008⟩,Z1595,Z2385⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨Z1158,Z4039,Z1158,Z1158⟩,Z1777,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3668,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4159 u60 60),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1949 70),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1494 26),(R (R (R u42 Z2142 42) u46 46) u58 58),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 Z3196 122),Z35,Z35⟩,⟨(R u51 Z902 51),Z3900,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1536,Z2256⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1629,Z2414⟩,⟨⟨Z561,Z3564,Z561,Z561⟩,⟨Z1200,Z4080,Z1200,Z1200⟩,Z1839,Z2704⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,(R u71 Z1999 71),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z3920,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1558,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u26 Z424 26),Z3388,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1097 70),Z4005,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨Z587,Z3596,Z587,Z587⟩,⟨(R u57 Z1234 57),Z4101,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2753⟩,⟨⟨Z749,Z3784,Z749,Z749⟩,Z1442,Z2035,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3296,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3940,Z992,Z992⟩,Z1578,Z2363⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨(R u7 Z1130 7),Z4023,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1745 u106 106) u114 114),Z2476⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,⟨Z1322,Z4132,Z1322,Z1322⟩,(R u6 Z1912 6),(R u50 Z2771 50)⟩,⟨⟨Z786,Z3827,Z786,Z786⟩,Z1481,(R u57 (R u42 Z2070 42) 57),Z2903⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3314,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3960,Z1022,Z1022⟩,(R Z1611 u64 64),Z2389⟩,⟨⟨Z519,Z3509,Z519,Z519⟩,⟨Z1170,(R Z4045 u60 60),Z1170,Z1170⟩,(R Z1797 u115 115),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3691,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4163,Z1375,Z1375⟩,Z1958,Z2808⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,(R u26 Z1500 26),Z2188,(R u122 Z3092 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z856 26),Z3879,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1516,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,Z1616,Z2395⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨Z1181,Z4065,Z1181,Z1181⟩,(R (R Z1820 u44 44) u52 52),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1381,(R u7 Z1971 7),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3201 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z911 51),Z3905,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1541,Z2267⟩,⟨⟨(R u1 Z379 1),Z3357,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3987,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,Z2420⟩,⟨⟨Z572,Z3572,Z572,Z572⟩,⟨Z1212,(R Z4087 u60 60),Z1212,Z1212⟩,Z1848,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,Z2005,Z2847⟩⟩,⟨⟨⟨Z163,(R (R Z3258 u123 123) u125 125),Z163,Z163⟩,⟨(R Z973 u52 52),Z3929,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1564,Z2306⟩,⟨⟨(R u42 Z434 42),Z3424,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1105,(R Z4010 u60 60),Z1105,Z1105⟩,(R u50 Z1696 50),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u26 Z1275 26),Z4109,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1884,(R u50 Z2758 50)⟩,⟨⟨Z760,Z3792,Z760,Z760⟩,(R Z1452 u61 61),Z2043,Z2886⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3301,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z3945,Z999,Z999⟩,Z1584,(R Z2377 u106 106)⟩,⟨⟨Z495,Z3470,Z495,Z495⟩,⟨(R u71 Z1146 71),Z4030,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u51 Z1754 51),Z2483⟩,⟨⟨(R u6 Z635 6),Z3656,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4139,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1935 70),Z2787⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1486 26),(R u57 Z2080 57),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3883,Z872,Z872⟩,(R Z1528 u90 90),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,(R Z3973 u60 60),Z1041,Z1041⟩,Z1622,Z2401⟩,⟨⟨(R Z550 u44 44),Z3524,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1189,Z4072,Z1189,Z1189⟩,Z1828,Z2693⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1389 26),(R u7 Z1977 7),(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z88,(R Z3208 u125 125),Z88,Z88⟩,⟨Z925,Z3911,Z925,Z925⟩,Z1546,(R Z2271 u106 106)⟩,⟨⟨(R u1 Z386 1),Z3376,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z3992,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),Z2425⟩,⟨⟨Z577,Z3578,Z577,Z577⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4092,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1852,Z2736⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u90 90),Z2019,Z2856⟩⟩,⟨⟨⟨Z189,(R Z3262 u123 123),Z189,Z189⟩,⟨Z981,(R Z3933 u60 60),Z981,Z981⟩,Z1569,(R Z2324 u105 105)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3433,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z4014,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u50 Z1705 50),Z2464⟩,⟨⟨Z610,Z3617,Z610,Z610⟩,⟨(R u26 Z1283 26),Z4123,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1892,Z2762⟩,⟨⟨Z771,Z3806,Z771,Z771⟩,Z1462,Z2051,Z2891⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3951,Z1003,Z1003⟩,Z1589,Z2382⟩,⟨⟨Z503,Z3481,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4035,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2487⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z4145,Z1354,Z1354⟩,(R u70 Z1944 70),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z3896,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R Z1533 u90 90),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3977,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1626,Z2411⟩,⟨⟨Z554,Z3547,Z554,Z554⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,Z1832,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u7 Z700 7),Z3724,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R u71 Z1993 71),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z947 u115 115),Z3915,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1552,Z2287⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3998,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),Z2433⟩,⟨⟨Z583,Z3589,Z583,Z583⟩,⟨(R u57 Z1229 57),Z4098,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,(R Z2750 u125 125)⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,Z1431,Z2028,Z2862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3293,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3937,Z986,Z986⟩,Z1573,Z2357⟩,⟨⟨Z478,Z3439,Z478,Z478⟩,⟨(R u7 Z1126 7),Z4019,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u114 114),Z2472⟩,⟨⟨Z618,Z3625,Z618,Z618⟩,⟨(R (R u26 Z1293 26) u58 58),(R Z4129 u60 60),(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R Z1904 u69 69),Z2767⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,(R Z1478 u125 125),Z2061,Z2899⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3309,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z3955,Z1009,Z1009⟩,Z1608,Z2386⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1783,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4160,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1950 70),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3197 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3901,Z903,Z903⟩,Z1537,Z2257⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3981,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,Z2415⟩,⟨⟨Z562,Z3566,Z562,Z562⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,Z1841,Z2710⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,(R u71 Z2000 71),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3921,Z951,Z951⟩,Z1560,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u42 Z425 42),Z3390,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1099 70),Z4006,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z590,Z3598,Z590,Z590⟩,⟨(R u57 Z1235 57),Z4103,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1876 u5 5),(R u50 Z2754 50)⟩,⟨⟨Z751,Z3786,Z751,Z751⟩,Z1445,Z2038,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3297,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z3941,Z994,Z994⟩,Z1579,Z2365⟩,⟨⟨Z486,Z3446,Z486,Z486⟩,⟨Z1132,Z4024,Z1132,Z1132⟩,Z1746,Z2477⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1327,Z4135,Z1327,Z1327⟩,(R u6 Z1915 6),Z2777⟩,⟨⟨Z787,Z3828,Z787,Z787⟩,(R u26 Z1482 26),(R u57 (R u42 Z2072 42) 57),Z2904⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3315,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3961,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1612 u64 64),Z2390⟩,⟨⟨Z521,Z3510,Z521,Z521⟩,⟨Z1172,Z4046,Z1172,Z1172⟩,(R Z1798 u115 115),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u26 Z1376 26),Z4164,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u7 Z1962 7),Z2809⟩,⟨⟨(R u26 Z847 26),Z3875,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1505,(R (R Z2191 u44 44) u59 59),(R u122 Z3093 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2185203 ok2185203)
