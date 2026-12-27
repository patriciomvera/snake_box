import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2442831 : Store4 := (node (node (node (node (node (lf 286739) (lf 12684992677) (lf 5436465229) (lf 62129789829200)) (node (lf 117110136316053) (lf 34088618967062) (lf 423388948615282714) (lf 17114718399)) (node (lf 14832378013) (lf 140200551866543) (lf 1144036915530088654) (lf 3162439)) (node (lf 1026919682362613922) (lf 128106595147973) (lf 9150666052579048063144) (lf 126456320278586))) (node (node (lf 368669) (lf 16040468655) (lf 5704933443) (lf 9445818463007429755056)) (node (lf 117658348617879) (lf 136901614182553) (lf 8389369947) (lf 3326211)) (node (lf 12819112095) (lf 13624729795) (lf 13060754226330580041762) (lf 3342701)) (node (lf 1384489) (lf 1486230763086635074) (lf 62129722662957) (lf 117661166649416))) (node (node (lf 1543675923) (lf 97318457409704) (lf 121510599237781) (lf 16712016089)) (node (lf 32437539397651) (lf 855787295844155546) (lf 121510733455517) (lf 3326223)) (node (lf 2885984291) (lf 125908377182403) (lf 127558718357668) (lf 136349643374616)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 139104396091621) (lf 125358687682646))) (node (node (lf 46731190509587) (lf 252230719546621972) (lf 999917878962077846) (lf 140754468700348)) (node (lf 1286173) (lf 139100906021021) (lf 8523604055) (lf 3309861)) (node (lf 55528894308389) (lf 56630687948871) (lf 136905372803303) (lf 102266661453876)) (node (lf 3020251173) (lf 7449747535) (lf 13503521126143398363182) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 1433647) (lf 62127843418185) (lf 141303419363561)) (node (lf 954862087519248530) (lf 3825639465) (lf 122610379350219) (lf 141304359002361)) (node (lf 8117414157133615939732) (lf 139650796044446) (lf 6376104017) (lf 3195211)) (node (lf 56627600613411) (lf 114912455598217) (lf 9150666052578913616040) (lf 139650460008506))) (node (node (lf 1417373) (lf 12819226791) (lf 5839151123) (lf 6577340466)) (node (lf 18143619751945) (lf 1531963) (lf 51133398294557) (lf 3227913)) (node (lf 14966579355) (lf 46734412128323) (lf 55531981545509) (lf 3252619)) (node (lf 252227970163589128) (lf 13758980291) (lf 68726792429613) (lf 136352864600136))) (node (node (lf 1812127763) (lf 3959857203) (lf 990910679573102740) (lf 141303956054201)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 139103053717661) (lf 3277077)) (node (lf 3615787041520735256611) (lf 125908377247941) (lf 61029808365639) (lf 102265856147496)) (node (lf 1342097980676988962) (lf 13758980293) (lf 139104396091565) (lf 138552827412566))) (node (node (lf 46732801155093) (lf 103916265447573) (lf 119311441666201) (lf 69826438225983)) (node (lf 6241361947) (lf 1135011022429913260) (lf 52232909938767) (lf 3244331)) (node (lf 95119098552483) (lf 118210990497987) (lf 128108608430249) (lf 117659824472116)) (node (lf 4094042157) (lf 6375989319) (lf 16175194319) (lf 136355548954736)))) (node (node (node (lf 1122313) (lf 4228243499) (lf 132505178595529) (lf 141303419347121)) (node (lf 47830836387863) (lf 8120639529) (lf 122060556427466) (lf 141304291852528)) (node (lf 6375612447) (lf 5033730115) (lf 51683221176352) (lf 3342673)) (node (lf 6912532515) (lf 128107668971721) (lf 15973843146) (lf 1785946))) (node (node (lf 385055) (lf 62125695688745) (lf 51132995624981) (lf 2089191)) (node (lf 119307280490633) (lf 270248416591036442) (lf 8389369941) (lf 3260685)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 55531914428452) (lf 98966247473176)) (node (lf 128104984289447) (lf 14698537163) (lf 16980517101) (lf 119860995244116))) (node (node (lf 3025491222364862709779) (lf 417827) (lf 1761367) (lf 8389492828)) (node (lf 120407060603027) (lf 68723570860061) (lf 1135028616763637916) (lf 3195163)) (node (lf 93469629776035) (lf 1026937276964839618) (lf 60480052314150) (lf 117659019165736)) (node (lf 11611234467) (lf 14832771277) (lf 1957999) (lf 136354072559706))) (node (node (lf 86321931657363) (lf 101167217803412) (lf 136903761928345) (lf 69826371108926)) (node (lf 4093878293) (lf 1564735) (lf 69825364451359) (lf 3309873)) (node (lf 125905692565667) (lf 1035945575462789314) (lf 136904835899593) (lf 136351522422836)) (node (lf 7315365933) (lf 16040730831) (lf 17114718439) (lf 139654620758136)))) (node (node (node (lf 110512261243017) (lf 7449600047) (lf 131955422773448) (lf 9445818464107210014896)) (node (lf 10256777031044749778962) (lf 66524279119897) (lf 122060489179290) (lf 3195139)) (node (lf 6375596055) (lf 6644392003) (lf 6778806339) (lf 3178861)) (node (lf 127004935774371) (lf 8560262138234951729288) (lf 15973564586) (lf 2031736))) (node (node (lf 1695903) (lf 97318524526761) (lf 50583239802900) (lf 2039929)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 68725718556749) (lf 3211535)) (node (lf 10805821592) (lf 117111478853827) (lf 128108474179749) (lf 117657945423896)) (node (lf 128105521160357) (lf 5167996997) (lf 15906676941) (lf 136353669906516))) (node (node (lf 84672462880915) (lf 29140480991253) (lf 51682885648406) (lf 141304224653533)) (node (lf 120409073901723) (lf 103916399665325) (lf 6376087631) (lf 3211553)) (node (lf 55528357404707) (lf 47834058006599) (lf 132506789404901) (lf 131952670539816)) (node (lf 12550791339) (lf 15906611405) (lf 69826572574799) (lf 131956697071716))) (node (node (lf 117108525670547) (lf 4228276263) (lf 1117012018828214424) (lf 17249067199)) (node (lf 12684861595) (lf 69823216705583) (lf 140202699612375) (lf 3178821)) (node (lf 125906229469349) (lf 44535120453701) (lf 136905372803241) (lf 109963645616186)) (node (lf 15906218155) (lf 16040714439) (lf 17114718383) (lf 15906218155))))) (node (node (node (node (lf 548883) (lf 15906218149) (lf 5436465225) (lf 62129789829168)) (node (lf 117110136348821) (lf 30789681332246) (lf 423388948615217178) (lf 17114587327)) (node (lf 12684861589) (lf 140200551866527) (lf 1004422578034032798) (lf 3211591)) (node (lf 1026919682631049378) (lf 128107668906183) (lf 8855486620552901755048) (lf 131953878499386))) (node (node (lf 630813) (lf 11745452199) (lf 5704933395) (lf 811091)) (node (lf 117658348609682) (lf 136351858458792) (lf 6241869853) (lf 3350935)) (node (lf 14966595743) (lf 111063963566275) (lf 1876069) (lf 3162479)) (node (lf 2066251531580122365960) (lf 1486237360290627659) (lf 68727060930637) (lf 125357748158536))) (node (node (lf 1812111379) (lf 131953275027628) (lf 119311307415701) (lf 16712016057)) (node (lf 50031738724379) (lf 103366643761306) (lf 139103053766861) (lf 3178773)) (node (lf 6644080675) (lf 117111747322053) (lf 129757741613220) (lf 138548666662936)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 132507057823949) (lf 126458199326806))) (node (node (lf 46732801122323) (lf 270245118056103956) (lf 119311441764553) (lf 139104060407996)) (node (lf 2214830107) (lf 139100905971885) (lf 6376054815) (lf 3211559)) (node (lf 55528894341157) (lf 12027664488512367419458) (lf 132506789404873) (lf 1474612)) (node (lf 4094009387) (lf 5302214727) (lf 13503584177088541343790) (lf 136354877866086)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 7583965261) (lf 141303419347177)) (node (lf 1237015) (lf 3825639449) (lf 122610379350171) (lf 141304359002353)) (node (lf 1302559) (lf 139650795946142) (lf 6376103969) (lf 3244363)) (node (lf 56628003282983) (lf 128107668906181) (lf 16040960203) (lf 1638472))) (node (node (lf 1679517) (lf 16040452263) (lf 6107586627) (lf 2089209)) (node (lf 252219172996694036) (lf 33539064487963) (lf 68725718605901) (lf 3178765)) (node (lf 12819095703) (lf 55531042021443) (lf 59930162274341) (lf 3187075)) (node (lf 252227970163572744) (lf 14698520779) (lf 13429734148748914294828) (lf 138551887888456))) (node (node (lf 3422740499) (lf 3557187619) (lf 120960776315028) (lf 1153058409375531192)) (node (lf 102815008792731) (lf 33539064504349) (lf 1135028616763703500) (lf 3162391)) (node (lf 11208532131) (lf 954875284611965122) (lf 60480052543558) (lf 1376296)) (node (lf 1342104577880981547) (lf 14832738507) (lf 139104127590605) (lf 139652339056726))) (node (node (lf 46732801187861) (lf 103915996881045) (lf 136903762026697) (lf 8523726942)) (node (lf 2214830101) (lf 1135011022429913244) (lf 69825364451415) (lf 3309867)) (node (lf 99517145063587) (lf 127007083520195) (lf 136905372803301) (lf 125356405981236)) (node (lf 7315267629) (lf 7449731143) (lf 16175194287) (lf 138554572243056)))) (node (node (node (lf 40134926082057) (lf 7449468971) (lf 132505178579145) (lf 141303419314385)) (node (lf 5838675991) (lf 8120639513) (lf 122060556427418) (lf 141304157634800)) (node (lf 4228112411) (lf 6644342851) (lf 6308888608) (lf 3318163)) (node (lf 6912598055) (lf 8560262142083443769540) (lf 15973843114) (lf 1867876))) (node (node (lf 647199) (lf 1369121227842879528) (lf 46734814781461) (lf 2089175)) (node (lf 119309428007061) (lf 279255615845777434) (lf 6241820701) (lf 3293453)) (node (lf 2214830105) (lf 55531042086981) (lf 59380406452260) (lf 102264782405656)) (node (lf 101716168335497) (lf 14698504387) (lf 16175177933) (lf 125358553464916))) (node (node (lf 10134659219) (lf 1482805) (lf 47834326425623) (lf 8389492796)) (node (lf 120409073885339) (lf 68723570810925) (lf 1135028616360984732) (lf 3244315)) (node (lf 1351717) (lf 1026937276964864197) (lf 16040927463) (lf 119858042454056)) (node (lf 12550774955) (lf 15906513101) (lf 69826572574823) (lf 138553095848026))) (node (node (lf 99516071190675) (lf 103366241058964) (lf 1117012018962530504) (lf 69826371108926)) (node (lf 6241361941) (lf 4228341807) (lf 69825364418639) (lf 3178813)) (node (lf 125906229436579) (lf 1035945575865450695) (lf 136904835899561) (lf 138550545711156)) (node (lf 11879686315) (lf 14966972619) (lf 16040911055) (lf 139654889193596)))) (node (node (node (lf 11275534473) (lf 11879702699) (lf 131955422757064) (lf 8892402629997261095088)) (node (lf 87421443301523) (lf 101716973658265) (lf 1810525) (lf 3219847)) (node (lf 6375858207) (lf 3615931174303144902723) (lf 6778806307) (lf 3195245)) (node (lf 126455112851618) (lf 8560262142083443769480) (lf 1941613) (lf 2064508))) (node (node (lf 1695919) (lf 132503030849709) (lf 46734747664404) (lf 17249018089)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 68725718556701) (lf 3244303)) (node (lf 10805805208) (lf 125907571876035) (lf 130307497435301) (lf 125354526933016)) (node (lf 128105521160329) (lf 7315497035) (lf 15906676909) (lf 138552693194836))) (node (node (lf 1220629) (lf 33538661720085) (lf 47834259308566) (lf 141304224522429)) (node (lf 120409073868947) (lf 103916399665309) (lf 8523604059) (lf 3277089)) (node (lf 55528894275619) (lf 56630151028807) (lf 136904835916005) (lf 136350717116456)) (node (lf 12550758563) (lf 8707854109071898132676) (lf 69826572574767) (lf 136354743648356))) (node (node (lf 117110136283283) (lf 4228276247) (lf 1794139) (lf 141304358887647)) (node (lf 14832345243) (lf 69823216705567) (lf 122610245099679) (lf 3195205)) (node (lf 125906229502117) (lf 43985364631620) (lf 132506789159081) (lf 116560715481146)) (node (lf 11879686309) (lf 16040845519) (lf 9372026984762097385646) (lf 11879686309))))) (node (node (node (node (lf 548899) (lf 15906349229) (lf 7583965263) (lf 62129789599792)) (node (lf 810733705035423890) (lf 34088216215574) (lf 414381199000682522) (lf 140203773386943)) (node (lf 14832345237) (lf 105015844126878) (lf 1144036915530088606) (lf 3227975)) (node (lf 1368103) (lf 119311039013061) (lf 9150634525732254580904) (lf 136351925076026))) (node (node (lf 630829) (lf 12819226795) (lf 6107619411) (lf 811059)) (node (lf 1253401) (lf 136351858458776) (lf 51133398294605) (lf 3178761)) (node (lf 10671579287) (lf 1613893) (lf 59930162520133) (lf 3285391)) (node (lf 252227970163589156) (lf 113813212455107) (lf 68727060930605) (lf 126457259802696))) (node (node (lf 3422724115) (lf 131953275027624) (lf 121510330671253) (lf 141303956185305)) (node (lf 50031738707987) (lf 104466155389082) (lf 139103053766813) (lf 3195157)) (node (lf 2886000675) (lf 125907840344261) (lf 1062977070777794724) (lf 139648178307096)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 132507057823917) (lf 131955757547606))) (node (node (lf 29139004497941) (lf 270246767524872212) (lf 136903762043093) (lf 1153060608667254972)) (node (lf 1946378261) (lf 139100905971869) (lf 8523604047) (lf 3162411)) (node (lf 10773132750418941878306) (lf 12027736546106405347394) (lf 132506789404841) (lf 109963242962996)) (node (lf 7315234859) (lf 6375989323) (lf 16175194343) (lf 138553901154406)))) (node (node (node (lf 1597603) (lf 4228259887) (lf 7583965257) (lf 132507057856721)) (node (lf 1677910035) (lf 8120639541) (lf 121510733373595) (lf 141304224751857)) (node (lf 2214846487) (lf 1144019321196232862) (lf 6308986960) (lf 3342667)) (node (lf 6912548903) (lf 119310502109321) (lf 15906463915) (lf 1736788))) (node (node (lf 1679533) (lf 16040583343) (lf 6107586579) (lf 2040039)) (node (lf 119307280507017) (lf 279256166205636650) (lf 68725718605853) (lf 3195149)) (node (lf 14966579351) (lf 46734412161093) (lf 59380406698052) (lf 3219847)) (node (lf 92919941079177) (lf 120410416439491) (lf 13429788193594314162220) (lf 139651399532616))) (node (node (lf 5570224147) (lf 3557187603) (lf 118761551593620) (lf 2072701)) (node (lf 120407194837147) (lf 68723570860085) (lf 995415378645057692) (lf 3227927)) (node (lf 11476967587) (lf 1026932878649893058) (lf 60480052543526) (lf 109962437656616)) (node (lf 11745468587) (lf 15906480331) (lf 139104127590573) (lf 126458467762266))) (node (node (lf 10182836931263069331474) (lf 103366442524836) (lf 119311307448473) (lf 8523726910)) (node (lf 4093911069) (lf 1135011022429847708) (lf 52232909938719) (lf 3178801)) (node (lf 125905424130211) (lf 127007486189767) (lf 132506789388489) (lf 126455917625396)) (node (lf 4094009381) (lf 7449862223) (lf 132507192058063) (lf 139654083887216)))) (node (node (node (lf 145138219417609) (lf 4228243495) (lf 114912791199944) (lf 141303419314353)) (node (lf 5838659603) (lf 31339638497305) (lf 999920078253801626) (lf 3162371)) (node (lf 6375596059) (lf 5033746499) (lf 6174670880) (lf 3195235)) (node (lf 10847144907794660253730) (lf 7969930299079227113608) (lf 130857723052202) (lf 1884262))) (node (node (lf 148439304618014) (lf 1369155862660497452) (lf 51132995510293) (lf 1892567)) (node (lf 119309428007049) (lf 105016045559979) (lf 8389369933) (lf 3326221)) (node (lf 1297054836638056472) (lf 11953868503918762827842) (lf 130307766132933) (lf 1245208)) (node (lf 128105521160359) (lf 981897982156300482) (lf 16175177901) (lf 126458065109076))) (node (node (lf 10403094675) (lf 33538661834789) (lf 52232641372183) (lf 8389361724)) (node (lf 102815008776339) (lf 68723570810909) (lf 1826911) (lf 3277083)) (node (lf 29139809902627) (lf 1630279) (lf 16040911047) (lf 125355600674856)) (node (lf 102816082649251) (lf 14832738501) (lf 62129856897103) (lf 139652607492186))) (node (node (lf 117108257235091) (lf 846777897163456660) (lf 1117012018962530456) (lf 17249067247)) (node (lf 6241624093) (lf 4228341791) (lf 69825364418591) (lf 3277117)) (node (lf 99517413531813) (lf 1035945575865442498) (lf 128108474212521) (lf 139650057355316)) (node (lf 11611234469) (lf 16040714443) (lf 16040911023) (lf 11611234469)))) (node (node (node (lf 13423018121) (lf 11879702695) (lf 5839167571) (lf 9445818464107209818288)) (node (lf 118207768879251) (lf 136901614280873) (lf 6241869909) (lf 3227907)) (node (lf 10805829787) (lf 13356277955) (lf 6913024067) (lf 3244397)) (node (lf 126455515512999) (lf 8560262142083443753096) (lf 68727060930661) (lf 2080894))) (node (node (lf 13825851550) (lf 132503030849705) (lf 50583239688212) (lf 17249018073)) (node (lf 7969822190145161560200) (lf 104466222637226) (lf 121510733455565) (lf 3260687)) (node (lf 1335331) (lf 117111747289283) (lf 129757943210180) (lf 126454038577176)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 16980484301) (lf 139652204838996))) (node (node (lf 29138736029715) (lf 270246767524986916) (lf 51682885550102) (lf 140754468831452)) (node (lf 837756402579759250) (lf 139100906021045) (lf 6376087583) (lf 3178789)) (node (lf 29140078370853) (lf 56630687899719) (lf 128108608659657) (lf 138549740404776)) (node (lf 837765199746654370) (lf 5436465223) (lf 69826438291535) (lf 138553766936676))) (node (node (lf 99516339658901) (lf 4228177943) (lf 51133398278171) (lf 141304358756543)) (node (lf 10805813397) (lf 8523341871) (lf 140202699612367) (lf 3227973)) (node (lf 810742502202319010) (lf 43985364631560) (lf 136904835670185) (lf 117660227125306)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 1974385) (lf 12685025453))))) (node (node (node (node (lf 141841429446674) (lf 8707709976289488486564) (lf 5436448841) (lf 62129655382064)) (node (lf 954848893111279762) (lf 1515577) (lf 423388398255423514) (lf 1153061708313116862)) (node (lf 14832607389) (lf 139650796044462) (lf 1144036915261587614) (lf 3342663)) (node (lf 2751782947) (lf 128107132035269) (lf 9150666052579047833768) (lf 138550948364346))) (node (node (lf 147339658756124) (lf 16040452267) (lf 5839151171) (lf 679987)) (node (lf 18143619768341) (lf 136351858360472) (lf 68725718605909) (lf 3211529)) (node (lf 12819095707) (lf 46734143692867) (lf 59930162520101) (lf 3309935)) (node (lf 252224121671548936) (lf 13893214411) (lf 68726792429645) (lf 131954818023496))) (node (node (lf 5570207763) (lf 434227) (lf 120960776315076) (lf 141303956185273)) (node (lf 10404224882845128286226) (lf 1548349) (lf 139103053717709) (lf 3227925)) (node (lf 6644129827) (lf 125908377215173) (lf 1892455) (lf 98967321215016)) (node (lf 1400875) (lf 14027432139) (lf 139104396091597) (lf 136353804124246))) (node (node (lf 46731190542357) (lf 103916265447589) (lf 119311441764505) (lf 2089087)) (node (lf 4093878299) (lf 851282596235411612) (lf 8523603999) (lf 3195179)) (node (lf 10773348923201055662114) (lf 12027736550504854511682) (lf 136904835915977) (lf 116560312827956)) (node (lf 3288703013) (lf 7449731147) (lf 17114734831) (lf 139653412798566)))) (node (node (node (lf 13020446866) (lf 7449485359) (lf 12396716465226540220488) (lf 132507057856689)) (node (lf 2080579607) (lf 3825541145) (lf 122610245001371) (lf 141304291885304)) (node (lf 4228128799) (lf 4765294659) (lf 6308986912) (lf 3178833)) (node (lf 56628003266595) (lf 128106595131529) (lf 16040681643) (lf 1753174))) (node (node (lf 13691617436) (lf 8781505959783715651750) (lf 1744981) (lf 2040023)) (node (lf 119309428007063) (lf 279256166205636634) (lf 6241820749) (lf 3244301)) (node (lf 14966841503) (lf 55530505183301) (lf 59380406698020) (lf 92369177608216)) (node (lf 128104447402149) (lf 13893198019) (lf 16175177957) (lf 117661971955796))) (node (node (lf 5570256915) (lf 483379) (lf 120960574849172) (lf 68726792364093)) (node (lf 102814874558611) (lf 68723570860077) (lf 1135028616763703452) (lf 3162395)) (node (lf 11476983971) (lf 1026937276696404162) (lf 56631426072614) (lf 116559507521576)) (node (lf 102815948431523) (lf 14027432133) (lf 9298240007367613317292) (lf 131956025983066))) (node (node (lf 10182981046451145187346) (lf 103366442524820) (lf 136903762026649) (lf 8523595838)) (node (lf 6241394717) (lf 1135011022027194524) (lf 69825364451407) (lf 3211569)) (node (lf 99517413499043) (lf 1035941177416278210) (lf 132506789388457) (lf 131953475846196)) (node (lf 7315234853) (lf 14027448523) (lf 140203907735727) (lf 138555109113976)))) (node (node (node (lf 145140366901257) (lf 7449468967) (lf 131955422773452) (lf 9445818464107210014928)) (node (lf 5838725143) (lf 66524279119913) (lf 120960977551514) (lf 3187075)) (node (lf 4228112407) (lf 6644359235) (lf 6913040483) (lf 3309923)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 15839346858) (lf 1966192))) (node (node (lf 1433759) (lf 1369155862660481064) (lf 50583239802948) (lf 139654621610198)) (node (lf 6789122479188201341064) (lf 105016045559963) (lf 8389369885) (lf 3162383)) (node (lf 10805821596) (lf 11953940561512800755778) (lf 130307766132901) (lf 116558433779736)) (node (lf 97318121808009) (lf 1679437) (lf 16980484325) (lf 131955623329876))) (node (node (lf 10403111059) (lf 33538661834773) (lf 51682885648454) (lf 68726725247036)) (node (lf 120407194820755) (lf 11658617006051033448476) (lf 6376087639) (lf 3178785)) (node (lf 55528088969251) (lf 47833655337027) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 11745452195) (lf 15906480325) (lf 62129856897071) (lf 126459138850916))) (node (node (lf 99516339626131) (lf 3825623063) (lf 1117012018962432152) (lf 17249067231)) (node (lf 10537361557) (lf 8523341883) (lf 122610245099727) (lf 3350935)) (node (lf 125905692598437) (lf 1646665) (lf 136905372803273) (lf 1523770)) (node (lf 12684992683) (lf 14966972615) (lf 17114718415) (lf 12684992683)))) (node (node (node (lf 13423149193) (lf 12819243183) (lf 6107603027) (lf 9445818464106941382832)) (node (lf 118208171532435) (lf 136901614280857) (lf 6241869901) (lf 3260675)) (node (lf 10805829783) (lf 13624713411) (lf 6913024035) (lf 3309933)) (node (lf 126455515504802) (lf 1663051) (lf 62129722662989) (lf 116561655005256))) (node (node (lf 1204243) (lf 132503030833321) (lf 121510599237829) (lf 17249018041)) (node (lf 1269787) (lf 104466222637210) (lf 139103053766869) (lf 3293455)) (node (lf 2617548835) (lf 125907840311491) (lf 129757943210148) (lf 131951596797976)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 16980484269) (lf 119861129461846))) (node (node (lf 46730922074131) (lf 270246767524986900) (lf 14967054551) (lf 140754468831420)) (node (lf 981871590655615122) (lf 139100906021037) (lf 6376054863) (lf 3227941)) (node (lf 55528357437477) (lf 56630687883331) (lf 128108608659625) (lf 139649252048936)) (node (lf 1417261) (lf 6376005711) (lf 69826438291503) (lf 139653278580836))) (node (node (lf 117108525703317) (lf 34088618967078) (lf 423388948615282762) (lf 17114718431)) (node (lf 12684894365) (lf 8523341855) (lf 140202699612319) (lf 3342661)) (node (lf 1026915284316102818) (lf 43985364615176) (lf 9150666052579048063176) (lf 125356808634426)) (node (lf 15906250925) (lf 1712209) (lf 62129856946257) (lf 15906250925))))))
set_option maxRecDepth 524288 in
private def p2442831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26761fd85fb0a0b00dc28345018a0a00e4280499b8c12182c2c8499989421efa4cbc99509a2111a4cac44d020a111a392c4bd0e49264e0f985928e37002438d499191ea19442ce876a88a7145c0c686290a9e114c141498f8b221c242e7472d8b261cae2a186f7829a1bda394c16110911c9624484c10e1200ba38dc07b0e2f09c4137820102fd1c561a0871387660c8a384c59103f2166237bc1f502f91b9e0af88428487086c12140278dee009a003c6f7000d00d638980348d5f1c94357469f8e4a1a7a34ec7250d3911c639484708dbf1ca436f46cd8e521b32363c7290d8d1aa639486a88a431cb429046e58e5a1c6a365c72d0e111b1639686e68d7f1cb436246bd8e561b9235ac72b0d95148638a85208d631c5c29040358d7e00d2357c6bd0069009e35a80268d431abc013469f8d62009a003c6a1000d1a7634f800688e31a7400342a1854211c24adc1f512b5090e0f98242931b041c269802d05dd262e1d88490931313dc248498789c219c24c2c3b10b21260e1d885f30b2126061d883fc92ff0a2c415497d85fa19b24bdc58d092d25e62dc8591079214f24bbc129057d25d621287ae92e716cc2da802e92e3201c32f496f83a60af235bc6b7006925261ae894892db12dc4b5c2d50ca925a610c821704fd259e17f896589ce19ba4b1c0f304bd1ace01387130d652586275842508ad257e311852c8f6312843d8495d864a0dea377c24701260a2c14146998d32001a356c233004e1ab437746fd8e521bf237dc2c70579192e39686fa88e315f4238864a92b705340c14959894219424abc5d3117d25560c8851f0a99202620788090069254e0ed82bc92a3054c12e494f8c5e1eba4a4c9490a9525361638652929710943d849498c46116a4a3c3450a79222e16282bd01f2205a2e2c5c511151c063958700928b14bc29985190669250e25f86611283124c248820501f20c2641c802e860f0c2401b8306927f0d7422e493d81261172490c4b71242195249dc2ff09ea19ba49cc4c9098e00ba49bc27104da040c04349358a2e22a2499c16d0a7d187e11e85ef0c3d24c60fe82e688cb1194225492f81f2125a35bc72b0d6d1c8e3958722925b092412e492b86620dea494c5a10a5d249e2e888be924b145c47c49238c4e10e2490c0ed0a1d247e2e88592923b0bc4336491b82c2098248cc247084a245e28b8628922b126c4784913884a135c22b491186ba243e206837a921b109426b88ae921715b4443490989b619aa483c35d110509f613e85508d771aec01a490586ba116a481c42509ae2092480c42508b123fe17b866e91fb166c47dc49b0ca123e62ce852c91ef109441248f5859a195233fc67f0b2123ce0c6828291e3167432848ef8a2e22d2476c5fb0b2123ae123825c918f0d5446348e980f609ca473c2a301020a9a472c1611085238e2cd852c91c30d8c382c7050069237e2e9866a91bb01a413048db8a2e23660c6854c91af103428648d586aa115a469c0b3015e0162468c41d115d233e1638654919b107422c48cb883a2092464c41d086d231e2e8854a918b107421c48c38d16197a460c68b0cb922fe270866a917b103430348bb8936113a45cc32f0a5922de2138694916b06342a748b38842108c40646998e5a1a6240ac815006922c6206860080cb019412f46ab888209ca34bc6ab004d1a5634b8694915f0d7422b48ad80d210e2455c06904bd22a6198852c914f00d42f086bf0e261c9a175c31f07920d42174c2eb00520ba2452c6610cbe132443a48a387a60f3c29e48a190720ed244fc3d5069522761ea83509037131440d489b8b3614f244cc4d70a1d21ae17b886a912f0804017487782f215bc2d7853e8d830f7c43b46a3806a1a8c3604895859a0aba449c40d0a25224621284d70901223e313843a911b0b74331488b8b8600ba444c5dd0cd5221e1a3853c90eb171c43a48858ba6220e28b854a9103145c2a7487f8a2e174c2a6487d845200f243dc3550a9521e6272851310ef0f8433548758b9200ba439c343088d1b3e39586ce90e304bc185486f8cde0fb433646d18e5a1b42436c59d108521ae270866e90d3115c1f5866a90cf09ac2a14865869200ba431c4f707621262430c5cd005d217e26a866e90bb091c130485b89b619ba42cc3b30931215e170866290ab174c336485389421952428c5170a61213e2db865e909b0d8422b83ed0a951c1635d86b98e521c1234dc0350d361ae2274c42509d20d8422b469b8d361b9c0e4484b893611fa424c249059a0972423c3d5005d211619885309087145c2974839879620e2420c5410a7e0f5c2e2802e907f150429f83d7069520f60ed859890770f3424b4839879a197241bc097012a1ffa41ac697012e1adc01a483382a6150a418c107057d20be15f812f092520b606d84929057024c1404829866210da413c18d04fd2096049845890470f642c848218cea197a40fc063087120762a1853d0ae605f2405c00702c6202a40dc4c3005d20661708806902f164c2cc8205079a00ba40ac6b91027009c356c69b0d591a5634a800690230ecc2cb480f80d62036003880b804e1a5439586aa90131adc395870e900f16fc2de802e900b0ec4401c4fd0921200617b866c8fff06440c987fd800e00d434c872d0d711fee35c80348ff30c7c2c847f7810211323fac28d0ec5) (q (ReplayFast.packedGroup 6 0x23417b8a248da30bdc4ef46b1821a0a0234dc4a30d3503be20688d701de144a34dc0c30901023604688fe8a4304a424b4367826a1abc36d429587821432109c39f0b2104f607b8055010902363cc8a130e96136c04689ff05ee19b409e879083c7004c1be836706fd04f626a8249097e124c05f82b3055e0b1c331821309aa12fc248849309ca139c3fd86c503920ecc403813d034703440074155831a26ea0a2c8070cc5023604689eb0cde0bec17c81450ea627ec3a74145828a1e344fa8a150fa212cc2578154828b1e3433782f905f6068c4e187d0811b02340a288fe82bb16dc331415580d20a5433782f905f609244ff826102c2055436c86b3111227dc35841458936092426a81450e9e124c05f84e509ce0bdc33682b3055e078c1098a010ff505160a2815d0f19051627284e709aa126c12481450f720a5c4ff8493017e0bdc40089bb12d20acc0c3869a811b23fc12484e709ca1384046875b0e9e26fc17b8801103e27344dd896900d222b43fd8261027e288a046c4e509ce11ec1248521052a05743dc89ff05ee20040328281137625a404681870ff61b4436280c914a9057623d879909ca139c36c82f902b9148627084e509ce09240a287b9052e0bdc40089cd050226ec4b4800100060104026818d0ff6098431481610a41051623d879905ee051250ac66f05f20bec3cc8a1f0db1019612482cb00c9057603482950492057413046d980d20a5412489ff04c2055403341a38cde0be417d89ff142a068a0a2c2970db2051250ac297142929560e482b294a70b3c32981e5055908c62ed823094a30bec17c87fa949f16a437349d581160a1c12789d4948f291c3ba4a4d80f20422525c66f05f20bec32a86510a1a287c16783bf1029291e3b888ff0e8e13843b489bf05ee26ec0c68a4694930f1c20a4a478c6a1db2522c62f13791ec625887b09487040405e4a41894223d251fc11b09be1fea51ec2110391289633784e509ce25b416688f50ca612d4124892d055a19b40f78a2493bf11ec12482cd11ea25b4157866f096a139c4ef49e3896a278a0f0c14103c2072251dc0410852116251cc8130ff6139450f86c1096a272c2894a37875610522a2c3470a8928d61a38446809310a4024845893bf09244ef825f0d3e010c519c6d5019121a6279886894630fac22b4a1f89ca287a517c76f0ba61db2516c4e10c5e1da2515c6610cbe173440d43298d6e1fec5008a23087210dc199832b0d2e018434c40678d6e1fec5008067144610e2033c06700be1a5c19486989453146c28c8698944f13844664a238842108c34c4879829e077236cc9df142a05540ae8a2305f60be433481a28daf080440d4217883a1f2a0d1c6d9026a21e20a2c24904c201a403189df142a19b433784e709ca083c51086b70ff61a9436b86ed0d2e1b4450081350192145415984070816051400b82350345083e10782170349289610988148d6318a421d83130d61057633784e509ce19b450a8155049228940ae815502c209242578a0113ee1acc3fd86290bbe084c3588313055a096c21d4a25903e28942108437062618a2512c69d08e21b5435d80c904260aca511ca150cd619b427384e505f2288635b86bb0ff61a5c500832908e2207e211881e865310841948436939b0a044b489cd01311b6636b86d90d6e280450fc6c10a1928762e9879493df1e4c4f7856b0ba61e5a50dc62f0f8128662628806942f07442c94a1584920b2c035825e9427138412488010cd21f243ae87ef052e09fc0c686350fc928462dd8542941f167c506c40b0c01282e0b08532941323fc270862f0f91281e3f589f90fc9250e3f585d30fc9250633089410cb924be25f865d0b6e12fc330865d040a250c4978103005e20e424b8055133d24be10284bf0896113c23583d7069a00bc18f892e940b147c3fe44a5894a271a501c5b70a85280625984af102527fe14b89df8492277a4fec2610867188c219853093f727d44e149f98ba620024fbc15502ba22ca4fac49d083e22b24f9c42108461a524f8c4af13c527be3c9855b0f2920a620f849d105127b6216847093d7136c3c849e98b5a009c3904367861e0d9a4f3c42b0c5127960c581890ff9278e203850c93c3150429e820302f9228e451841493bf0b240ae825c914316dc45089dd92721972450c5cd0cbe08040fb85430b26165c1a083f51141276e20e845693b3127421c49d7893a235a4eac2f7050108c6118860493a70bec17c88148df310943144379814e143a062c0c51019001e19b80070dfd0c5e18b83dd087210dc0318379077a1be24e8c24f0c51273e124862893832704063470188e21b4a071c10d0092038c06343e38a2e146c1f146f9866e1be438086950a3e0d924e6c6cd0d75272e09a869f0db50f8e1f18365000e1c1a4e4c4af138f0ccc21b49c58db204d24e1c41f093a143428786c10d5e1b6c09a80e30901270636887fa90f3143c43c84af102926fe148828d0e8d26f64de84db09c21efa4dec7cb09ae1f524ddc24f04fd26e60e68594936f12843e849b583b6222a4d9c40b080a20524d8c3850716186a4d7c29305221cba4d6c5c5005e0d242a149ab844e08ac0a849a992e616424d3c03b07e6166438481dc87ef0fdc1f98322934b04b405049a387ee0dd24d0c8ff0eed267e09480dc91df1f7c3af88ef0fcd) (ReplayFast.packedGroup 6 0x3ec1ea84d2978b107459d4bc3843e070a5e0c22b00792efe2ce85e70f890c5e311831696b706841f1408d84a60232267c0f7005d132e265802b099d0f8e3338a2c874b0e945ad431986320f8a4d3c3fb134d2ef6315879c828f07940a34879844621e2593c14d164d2eee03a8058977305f42a14bb789aa23fa5dac347089d2ece17b89ba9763136c250850c975f0a3412f4bad80ba09825c0ca8317012eae0048084975313944444ba781022e9614d8270974705340bf487b90f60e525d0c1db0b252e7e0408272973b11b422548e58b3a23925cdc6b706c22aaa5ccc24705052e5e28d813f0a5d2e562ef866d042a2e1a5c9c16303d209725c8c4050bb218025c7c4e110492e3628b852c92ff091c4bf4b8b801602124afc95f086d2e261e283bf0a292e1e28b854c970b168434b4b838b6219725c0c5db0c092dfe2cd883294b7296c12f4b7d801203725bdc66f16f3045c22c4b7789761952196c4b9065a10da5bac7ff0a9d2dce292833696e3176c4be4091812213d422c4a3187da28c25b7c17304e5226e192889a94c3129c53043df87be0fb430048ab87661242447c299115601a44474b6d81b60b0a5b5c2cd04bd2da62d3865096cf01d423b4b6581b6125a338c2fd0bb619c25b1c3250a79028e05d80bd00a6028a5b0c08108952d7e1cd8aad07392d761ba83210b212d6e2dc833f0b220fe41914b5985ba0af25abc105113e002c0434b5583b6165a5a7c27104da040c5a74b5384da2d4616c82db005d2d3e102802e86cb1384335845707d60d925a6c1d90bf2164a5a5c1d9057a08b42c94a83841a2a0a5a4c6510caa168c1688696968f0afc162810703ee00ba5a2c29d053e006a5a1c3d9020e00ba4f6c42b13d9202626d8909086e0ccc1988a910cde287c2868113043220224e0c2df0cbd121e243847f022603a44e04b418cc219741708874967f201c1728660967b113c29d82729173169c45c49e393c61434287840301da2052561cac309252cee123891696731f0c0aa877c966f0e2c44f4a13861e284a59ac10701f60b02599c3d706992cc6275866a965f283c34b4b2d87920ed2595c0f901b92ca62e88800964f07d40ee4b2583ea09ca591c0fb01bd23ae14688ea964304144f2c26f04e60a740bf480d820a09ba405c3330656202a0abc517101a055c59089e488b7116c1f4845882af210c373815693cb27943fd81a503d6204a590c18b041e1532406c15f02af055c4064b1f82b6092c1304b1d8bea2b5258dc42509d6116258cc6a500292c5e275866e962b109426b8458962710743144b11883a116a587c491161b0fec2c84111821e04443374b0b849a18a2584c51507be103a583c4a70ca92c1620f84a708712c0e16382be9603119c2264aff8dbe059a57ec3e90a952bee0ec859895f308b41854af783b20c041624af5812e0a02279c4f306b2115a08fc11f01451bbe0c686ee95e712c43284af194461fea08cc2ff050204643374a0b8b4e282c577c3c10ca12bb602180c694e30b4c5384aeb85fe023c1404ae989b619bc573c48105e202fc15f4ae589721942571c51f0c512b8604b84588deb1a7c37a82d695bf13fc248496585f6259256ec29911552b6e2ec84e50cd52b66166865295af0bf44b4866c95ab07642c94ad3897e113a568c4d51341149629286508a5314a421d45258c52149421b4acf82c214ba566c12f02520b0236ec9f30dba0592565c5190a361a521b7c03906dd04de05e80b9023e04da564c5b10b212b1e199832b10192b16258865495870fcc24b4ac1824e0c1255fc4e113412af62dd85b9005d2aee0c6851d050602542384ab9810209ba55bc2c704e51ff61af83610ff92ad617182e5005d211e32f865d05c60b9442348978cbe197429f8107112d2ace49784bf0cc2197416f82e107ae00ba558c0d3092d2abe25888c8955b0c741ba4aab89be24f2554c16110a12a9e15f82c503ee0bba552c2bf03ee0b12551c1790a7d2a86312825c9017056c4054a9f85a616a43294a9d8a36092c3144a9b8a2e174c2a585d30cd60fa454e866d1536046c28b859d0d461c1c29683e9061e13841b14a9d8ba616744584a9b842a21fa54cc3e902361fea54bc281042a0a0a54ac34314b12a4e27788889523107c2404a8f80a602120a1c14302cd2a362ce860093f71acc4fd4a8b87020c741a64a8195021fea544c35d0f3d2a1e0b081a6950b0be4541c5db0cd921862e58860950328a43144a778d4a005a52fc35d148f152c3118456945b291c52f8775145a29da53fca7314f61a5c53ec4b50b46194253dc4b714f30b4432a4a7794be23fc3ba4a759242278c34b4a73859e29c62d2865294df0b3c3294a6d8a3e06242a64a6b888e29a618f83c90699291e52f8a4694cf124c532c13d089d298e28681110a29102e20583c30c01298620f843694bf02343ce435786ae284a52ec34714b1296e02d844e94b3118c2234a578a2e1f9a52ac4670895290610681a8839312fc2254147828e0722512c53f0a8615c41a54a15868e1132509c42708ad27fe359816113f71c7c2d5408d811a23fc27089f78c5e1e3a4fac40d0c0927ae2c886590921277e31a87c88db3136c4d046d18f2e174c31687948a431484248408d811a1b643ad82890da127362d7853c938707dc2c946d18eb61b4452087d0915b1a6452846d9937e))) (q (ReplayFast.packedGroup 6 0x74c674c5e70b25091663d8b37061a227444f83810aba15b41228ce899df324c0e985930b2e33b61d885fa99d3324c6718ce90762165c675c2bb093133a6649863708c204ac01e4ce78d2228aa342c691108d0ade40d82df1455091663d889d113e15b42ba8539061a0f5418082450d0a339c40d82b703a6081a673c3030602134c0698499076200f2672ca2d0ddf1d243b087810efa1bbc3994cad995a1f2a671c4890b220fec2fd4b37887e2cda186c30d060d337e45f877c99bb118431b430d98f61a14315830c8d0b1224342859097a71e1447a8770861b31ec6488bd30619333e0fb8272861b18cc186853918f60f5444f855d0aea337c24d82f1064a1e346678cdc99c30a444134cdf8cf233045fa84d29923002c1d98c9099bb232459c4ccd9982134a663c7bb11921f22660c105020e09ca65dc77b190210da65ac151001d30e63bd87bd011a1d9a186cc7b1872122465a812f19760c3434287249977227400689a7007930e661c8c7b19763304222833919ba337c6038ccd007200dc0958127198e3342661c7db0fc6145c6614cc7998e285a66fc5770ac618da66ecc7b1976330419c8bd3888a2f4a66cccd919b717dc01e4cd9930200f25e9cc070d022f4a66bc79b19ab1ddc32a8cd3859a1d8a5e9ca1717ee324c2468bd319a301640074ccf937e1e6265dc3d5197530e63198c7b187204bc2448cb5061930e663d83d5151630e41c5846102563336649830c98730f541a98a69098210fc665422d845a30e265dca6919760d32665c46117961262661c7db0fde23e43f44cc1913a0bac65dc00b1923126407d812701b931ee63d8cbb1922324c660834117da330c1f9800e998f154c2fd4cc19922324c65d8c7b198e04bc1f98cc10676003a660ccc7025e324c6598cc099932d441394c9199222fb465d8cc719260fcc63d8cc90672003a664ca69092e0aec2cb4cc7997631ec662c8ab198720b40074cbd83a61a042c94c91997631ec1758c9116ca124465e8cc18b2232fe1fd803c997b08b43fc800e99772fb4649830d17da1a0c649898b931600f265bccb3196e0d2a65cc491092629a464e8c84996f00b45fc4cb5845a16421f9c03d07e62d92056c0ad037932ce1e4831f069532c63c085d30f0532be3c287f1011a1dc259ccb390ea132b63be808d0ed132ae516878899531a3c30e857e97ab2f543b04ca7851a1dd2652cca10c3a19143474ca3853609ba650c387079e105264fc7f50f31327602a8c8c993700ac01682ec98f731ec5f68c93007907560ea815099330c04181803c992f19bc3368c6f0ba631c264ac7850ef62b743994c93845a08942c94c91825e049c24a4c8f991628b43c4877f0f022a6c3c14c8d81ee0372645ca2d0f0d32260b5815098f731ec643c03b00720c12642c38b08952256124889499071edc20e87c499031df420e877a98ff194463ec4b10f6531ee4c583f316a931e629887dc984f0a746134c77853a09b263ac7f309c21f22639c4e10f8131c627087c298df1fb427087c498db1f841ae87a698d706740a84c6989c21f1a633c03b00720c2a632c6910cb9318e13682730536021a630c65118bf12c43c64c5d85c200ba62dc0d302060b0a62cc4fb0079315e01783ab135131562c985b312e62fbe5a88bee98a70bcc17a87fa98a3167429745c985c6172432f4c4f897e16dc32e4c4d8c3a185c10d81f30ade0902625c60111360dea624c467018a020422583d512722ad40ba82748d4f1a9c00a4b0188ce2d82062c0811601030e06180c4988f0bac1cb4c458d16171a621c0d9007931062318bf0987f1b3c0634c3d889a26540424c3b8766164261cc21f0c3930de36f86a0986b0ecc5fc4c3382f62d3c2a14485894e1212618c6150c16081a4ecc41f13b130be249849101a630b61d5802e92df0b7c4b748a585261cd22e3c8a50b8e30ae32f865d098e2ad25ebc49d17ad30a60b68540984f05ac1364c258cc219742e3c5c71569308e2ec84ef0cd5075e0eb803c98430b0c09380de983f198c60ec2e118370b7c0174c198cc21974170886096831a2c5a088a505be24e260bc59d12b12d063458b4091cf09b44738272982b17a4609c5eb0079304603a8b9c981f07c437a4b2385860af40938b22981b108421187fe98171f4c58b87f2981316c42ca4c07898212f401741838402060a602c20304e5300e27e84ff007930060bc8aa30a820f5c5a74bff840a080c13a4bfd900e164a15bc2e105be0adc017881b075612524bbc12f12ed100e1ad840306f92fee25e849697f3165c2c8822703b92fde340859097eb130c2628bf3956a25c259fcb3f0cb92fc61a38a350a7a15044ca83d90183080c0174061819a124a028c8130d32018406080509013242424e841f0ba620225e5c12517952fb60978bec97df034c1614bed824e124a204c18d03220592197c409065e0dea576c01908e90456242847f022a2bb25f5c07900b12fa60c28b8697cf10744e84be5813e003a5f1c12b00b12f861f78a488e63024c3984bdf85ee093c1424bdd8136003a5edc1f304810f9e337866b08fe08641f388a697b3093c3b04bd789ae1432472c7830efe1d24472878097ab1dfc0b0874897a704ac1824bd18932124407d80dc979f00a42694bcd8f0616743bf4bcb80ae0372487c331121d2f261f783c7082d2f1e17584990922) (q (ReplayFast.packedGroup 6 0x21e627f8adf09260f242f38d10854700f406882439a0e00ba056c1291a2e0d1c29c8245054618c4319867f0b0e20143498d25007a17e4683838f0b261a1c43c844b0486123c23b88d3015a0162151cd17100a328409485390bce164c15184930cee3132151c5e7194a068c69889ac816f0a8c05b4d3b86ba22d269ac7b50f5e22bc3cf4d17864a18cc64a4d01994a068c69a4c958f361e34557878e958b0b1c562878c94af17e401e467f8cfe12424cfccb311f3089c01e467b992a1d820b2cc3702c90c3621d80f3086d04a60948803061a19743488129100619ec29082eb14d20e2c0e4865d075613fc33a8d008e6302543fe467b8252200c186824511f215fc1c5899f0cc60d0c0e4865d19720b1c55a805b193a040c34882e7158613e433d81fd03ee329408f87310ee2327c12f4731801e304401e822f030a229412f82830e621da2029c053001d267e40182eb133e124247cc1291006260c68b8cb90c6a18c42834717854e1c5a2c4c0dd03ae0fec24a438f844e0eac6528593039a342a113c591044e165a1c3c8010efd04a618683250b1204a41c784d5070e295c47c8d399a66174c47f87829a6723fc3c04a578cd623e63ef8a5711f134b60e68d33001d0e1e1868589025215fc1c78381070e26044cf84ff1a5a34de6038489007a17e44dc4d2d861a1624094857f07160e041c38981071e13fc4cf8343089634b469acd31005d34ce0cb81509a63341c01e4baf975e1daa696c0791a4b00f42fc8ca5001d267e44e835105d600ac016899e871f0c342c48129071e15fc5e38343071615a424d8445180e34b4692879a9a5f05a40a84d2d82ea34ae13982c703ee164c2e8865519b31e1c40087f28beb00dc2fd8d108ad312441d8844b1972340401b85fa871f0c342c481290afe2f1c1a1838707020e3c19286330bea126c2228c071a0e336408585690ba234ac69287dd0f921f943b985170a622e1c0a9815b030a064c2a587fd007e003c0e881509a5705d4694c2731a4f0b1c32a879a8ad3042c0ef8593142e34440fb81f503e6067c007805904e606f401f808b0136047c14385691a4a1e1c3ee87eb0f921f943b98743171a2a5c0ad80650b3e1ff434b8aab0d6d3496691899111e21dfa691c78311ea1dba683c5f9039a164a63cc0d7001d15a62b48c790fba145c3f245698ad21dfc4c887d88ad314c429985170ad12c962ce8ad88beb124c248858902520c342bf838b178e0d0c2258d01099e01542e8858f001e05a40a881850362081c16385f50fba2e1c3f245f58ca61e4c5c385698b3a1f82094c5691306345c534834d19fa16445fd85f5025200f22c4c30d064a160468b8589088a301c31885811a46154c2c981f71649162618685890b020e2c68b8343064a18c4691844b00f6020c2a98d069a47322c5168bcd0efe2f542994d17930622741a882eb005a165c29081d717f1340e54d879699eb09bc0dc8272861b0c344018cf51a060e2c18688031706198c3048d170686072455a81031a430b9c0fb8bfc9a3728b43bb4d0f83ea164a67accf50af600ac01683c919fa267e24b899f00122fe2682c2cd0561337622580bd0762343c652c1d70b250c361868325194a0f5444e8445180e0d3467a83870ac6346c01b8cdd1a4212342c78d051a46003c02c871701360a9a691c16f18d5348668e800f01ae126468fc12d00b134760e8859699bb1a3c66e4d1b8d1e305466ec9930c3932961868cdd19ea15ec015802d07920d3c67e8497017a14844cf8009182a16540ee844b007608f46524d11819a035c6834cdd861a340c2b183810716344429082eb0896337468cc4fb0c6d337624980f717963372688cc151a060e2c68b8343089602f41d88d109a2f0bac2c84d15945a19ac3c44d138f3a22fc3c74d05945a3412688c59303ae343e6858d0d839a00f2685c02f1a1301e40074d0799fe00ba05ec491017a125a681ca690b0a17942c8430d861a1e6c1ea86310bce22746038cf5088a0c942c981f503ee09cc3cc89bf1a0634163bf8bd510a21e02681c7930e961ca43b1430d861a15ec1c3838b0bce16442c983ab05d6112c680867717b7187410d8bda9a03124c267805519ff285c0074bd9993a09ca38dc7c90fca22bc3d5411f848e2f6205ec129193902e605e871b023e02e267eca69069a0f542484cf3957e1f2263dc2a704dd28960b08772900712fc44e430d8c6229a41a68585079e0f544018adf092200f42f7823d0cee1872122c30d197e09141868c7b07aa33ec67985390ab62894603862b19dd33ce63d83d5048a33ec1868a8b06a20d3460383870ace33bc180830319e533ee2b58577069909161868cbf048933e624c80fb09a532fe18f859719261fe415d8499025e32fa67bc28d0ed532f60e9859686df1ef446487ca848b0c3463d83d5048a301c65e836f19ea33dc2af8cee99ef31ec1228cbd07aa0dbc67a830d069a15a46778c0691f31f7c3f688f90fe533d62b7857b06990dbe1b78c7b048a301c1868cf7068e33d42c34cf798f60c341228c0706de160467ac1d30aa6164a1b7cc7b048a12fc67b8559068e32f459b868f19f218dc67a836f061533e601d8ca1045933de63d83d5069a158c1c38a8b197a091425f8b370d1e08b431b8cf5861604ac0978460997b31ec122830d197a301a679c03d130313f42fb898099e3) (ReplayFast.packedGroup 6 0x122e2458aa5180d0dbe62c89ab09121fe458682270ba22f6401e84ff1936135424d83250cd60dba650c99b0cbd326e62c89ab0912089c586803d09fe204460381d319b131664d5848b07aa09145a3805697cf1e1c3e48be70f752f6627b8c5896572cac5ec4c1b8cc60cf460d4b9981262e6264ac78f0f1a232e4658734935726ac18f88f898730a443a548f98a42262447c4aa782062a9a4d5c057048a26ac64a8057048a254c4d58057048a30e264acc130792322e609848f15520b140e981d9005e040c0078d1f07e530e661c8ac498d3200c61cc48f057d304e24b82b90b2d2cde27f80db15ee0fca4d5c057185e074c24980d909220ec412282bd105a080400789b5135600f20eacca103a92c3e16f8662958b2d9400741af835e08ba512ca250eb90e061c087b69553076c162445f88be12424cfc273016609b24c1c4b111e1075601e81d51356087430e48e5972a20520eac1d5007922762f38c569007164411385fa8ab72d941c5cb55001d0d3e3bf874915521e0202bc34f0176200c2ad8056869f015c3168057069e02ec1c5857719f629a444e450580761412469c24f133d0e2e02b834f01760e2c534834d113b0f5432080bd08950e2e02b857d11a602ec6478057069e0e2c22285698ad2301a2fac7e50fba1fac3ae85898ba6236a2b4c6430bea0804137456795361dfa1c5c34f0686015c1c5844b010600bc03d80bb11a615a4317800f133a285a1a7c0bb11a6015c1a785770afa159c647805701760d3c2be8351113a0bac0168c9b11ca05fc0a685968177015c05d85890c76313a2adc63b0cb902ee02b85710ae6156c2b5853911a6162405d84450bea18bc377ccab195a28b43bc87490f021e0c1ae818d0ba615422fac64304e1048e46c87468177260c2c4834900ae15c42b9855b0ad6234c31780bb08de339205dc989089617d4249801f0c861d8c2838123025a02ec377808d0f39267e147882a9307015c2ad856b11a6260c476c227131223b24c1c05711a614e42b5855b0b120d241d886410c5e190c225826d010617d4176849303ee26742c9458980ae15c42ad856b11a6227c2c448e5817a09ca469c62b00ad1a164728760870312c43f5412989621f92056c27304da0a7c04340578252015c05684bf113e15742ba856d070212fc24d83250d0a32ac4c18c39145a1d243c085d3086e188c46c438180ae02b41928633097e126c46940ad815a04a41c080570aba227c29c855f0936267c2af849b0c6a2b1446788e6870302b402b81290a720e042b6856f113e111424d899f093634a21c0c0ad07021f8c3f887e90ba623ce4008784870302b402b849b025214e41c0889f088a301c6958cd687032cdc1ea849b0a720c941c083470aea234c6668c8b11e6135465848f388c2022c08f89bf1a462c3c3a488f30f012c3e47a877513f21db24cfccd51915234e3c688c90f1d02b602b8129015a111424d85390f36233c1398cd4815b0f5429c832509a618cc24d8cbb198e23d466088d280af267c0948559015a319402b43e387c61dda4cfc129015a015c32e899f0ade1a424d6ca1d0cd5267e32e8663133e161c4cd83c9156a346a4cfc56d0d21260e3c1808d0edd18163c384b10ef508e663487f0842f085c3de4057815a04a429c805704720d244c489831826164c6528605092626242838c130b26117c66e4983825208e41a480ad00ae15642b7856d0a72260c6888d190925260e01b819d0a4217442c789830926135427d8cf29307035c65a4605834634344d6438f989a164a11cc12900ae15b46598cb70b22165c2f4852103ad015e05681290a72181402b855d0abe260c4cf88e71a35015e0568605025214e402b85870b120d244c48b0f04720e3c2834bc180fe112a1c7cd2508be00f4225822700f20e3c017858f0442081a11ccb0f0926349401e80d104712c3e6a0863693130ec4587405782520d1c1928c9500ae0ec44c44057815a04a41a28325068e15d464a8d410c0a14e402b84d5178232c66558a2d196234525e0c26d04e60a9c03e8073005e00f40e68bc080af0d146a08381071614e4249846100ae3492586c3b11619287650e87968beb17d464e4239805e073411c8206933f32cc290899e99e719ac3f387cb14be1eb22c4ccb3069632dc2c88597044e00ac0048589007217ea302c0ad193618142a9859303ee00bc07c849319b313546a24ac599e61fca302cc9b015a04a429c8523158a161c1a581a105d2326c16386371a82350c03d844b08be124c4c580f904120bb40ef81f70b26174466c86530caa0f1425b86b30de21c7c2d586051a8b26843ce46058a1208cc3024d4396562b0c6924ac582520d1c562879a9a8300e42fa84fb092534965e081d7001d2f062c98bc1196902b6056865d0cee349269fc2ad02260322692c0ad0cc61974249849101f20f2401781f70cea2ff268bc01d054a06f256fc7c3104a1cf251ec60503d6180243cc2b1147a0aba0d8c0cd005d02b605684ff025221e431880370a720c9456f84930792033406b8d11005e003c2e8858f03be18cc0a88c6b030a06d40d88575040e0d2c16382e904e202046928d171a7b1fac3f287c912221eaa692c7a90fc634943e34d17914a345c3bc87810efa34961ae85509a2f29ec3298655078a204c4dd878f0f2a1e2c1798a3f14bd234e3b48aaf0ecd)))) (q (q (ReplayFast.packedGroup 6 0x16002818906c6153a48fc3330b4e14b2479c44f08da04f236bc02d18650106020879c87c701ec227438b91e6247a020c535008216dc2a186d7166a14d402085b70a861b5c1c583e2923f05ec40d815c87c7339c1f188f3840216dc0b98ab507562fe2470c81b0cc50e2e02085b707151b5e02085350b820e2c36b854302f605cc40d8bf902ba0eac55a46d7808214d42e0854318d2197436b8a2a808301043ce47f78d6e29fa3afc4bb09721a5a0e3c3b307f222ac24c80fb157901060e387e300821fa42e98cb111e51d5e23687f6838f1d7c65880410a6a25241bb8575038e238229bc5370b722d3a0e3ca07100234e41f686690ba2093c52981c70b362af42dd865101c22f3c48f85d30bb61d5c3da82910972046440a491f8eb233843f041c7849e0fe42a185930b22247c0bd8173038e0eac16382b3001e00bc05f807700b2275413749af8a3a152a470c7810f061d2465a85d311b2189447049498ebe32c402085350b0e05e450885430b362af45e78949143a20024a4c78715e61dea470c7810e92174c46c818d16e20464335851d0506154422a83e911c1250e56c8b7f10911d7e0208cb10ebe047c17b866d145e250c1668ad90b36247a13ec35d04fa25224a8c4cf089d1d7e65887768e83322c6038a64808332c429a856f0b5e01043c4875f0e82150c0bd817317f20eac1d9802f001e034403b805901161fc43f3824f031a0a4414147418fe61e242b785af0a6a1dd412482cd0a861fc43af8775052e2542020c5af0ade32c429a80410a8605ec0b98bf907560ecc01789af0eb61e1400780d100ee016404587e30c6e093c0c6809d0e820a3c14149af8a6a01042d7854302f632c40b9856d0ade18dc0a98bf907660eac0178cf3001e093c17b80d100ee0164045809d135e0a025e7c083179d33ce3bc87810e92003c65a80d100ee063402c8637013a069c0098732808332c42d780410fde1dc43c28249059a0bdc48fc2ad0cda071c48f4041996216bc2b78535008129061668249055920ce28f8aba8e5b062c52040418e5a01043c0472d8e5a2002020c11f137e1d243b0818d104e0a0c17e80410e5b174439640418cd6153453685511532147434c80411066098265ac2910e9114d629a808899630e2c2dd8cb10b36337465a879c99bb126c665c6510f35331e24b8cbb8b1a0b0a65ac9ad09aa30ba658c5af071532b603e82a69917301c249455b8f5612c43cf43f387e620b21c5c0570716150c37682b718d20fe4545881b02ba0b8401783ab0ab52a2e1008cef15160572634c56f0c121bdc2c942b7856e197259ac17710363192376c88d02f6206a2accb51057d0e2e376838b161a1564649812f007915665868803076612241d58c8b18d10e2e02b86ed0a860fe42ac838b195a0eac1d881db02e2164c617802f0bf6324c59a455981b62f2c416849919de324c1d583b1005e156401e4cad80ae328600783f987660c8c2c883f9100531665aa81db02a20ec42c9822b0bf52f3e603844e9797036c4168aa5057e126460381070796134a56ac0570a8502ee37b80bb02f91bb63768d1908f226ae1b7803c933f034c16d82be8ddb11e41b7856f00ae00f406c86ed0a8605ec0b984930932301c1d583b3168e134c007855982561562376c36f08f200f42a180d90dee165c37683ab185e1bdc376802f0ff3041c16146ed84020b0a2acc10500b114e620e890488f317ac56a436f876217a42c843538936301c32a850f03be316218ec2d30ca90916223844f010211da0eac6b70dda08d20e7c02d179d02ee10082c080af022431680890c62015a05bc03d01b2126202bc089016e015c2a987f8816f26ac05b84bf103602ec1758cbc817726ac05b881b05be02242ac8ce6816f022405b80570c6a32ea05bc9ab048a02dc6038cb1016e32b44d540b7817626ac12280b7180e0d0402b8cb1135602dc1a08cad00ad02de044855d198d02260e7808913560f541a8831d103602dc0e7808905d626ac1ea835106de0c7424c84c50016075406e80391006073c04482eb13560f541a8831d103620440fb8ca0863b073c04480bb86de2f1a044c0890c5626ac66e81cf03aa02ec1b78089098a0c7c24c83d506a6002c65a411d81f61262044c0891356337440d81d5017602de3fc881103ee2082044c63713560f5429c81d501760c7c19d8cdd001613141b7849901ba00e408e8bcb063a073c6658479133e022405b856f1005339617b879c816f007c05b499f956a267a66ec1d501760c7c0e7836f13560f5467c41d5935609140ea896f1035331e1b789ab07aa32cc67c41d593560f5412281d5005e034c5a341d59356073c1ea8bce839f073c31581d4996f05d41384cb581ba00e440141d5839e18bc66341cf93560f541228cb5039e15fc19c81d4839f073c65b8cd98bce1fe2656ccbd180d07560ea8c06839f26ac12281cf196a15fc19c8cac999b065c6974a8b996232f20e7c9ab180e130421f836f07aa331c0e78a8b196e0c7c65e8cca83ab015c5a3848d1979073e4d584bf180e0dbc1ea82450a7215bc1a08057199a126406d80d9001e073c0a8819d0d1e00ec0ea4ccd891a2d1a663ccb719771fe42e88d12996f26ac1228cac996b26ac1228341195b015c6568c070b2e32c62468aa4995b074c60343538ad615dc1a94c9b83ee165a62cc10f13c5) (q (ReplayFast.packedGroup 6 0x215c00e866b0cde17441788cb500490cce2ad8332918f064c5c348b3887a10dc03588b290af16d461d46dd83a63172156c857093108b62d48a6e803b1354002857b008200742cd85b512e608b436e8c7f0fb908b600e89730b6a166c11684d5008200142bd81a1055a1b766038c8b092203dc186ca69089d0ab607082ad17d2194456c8604855b0ab446386530ca20b3c27284e7096212d447287b4803b00745bf4061840e003a00ec01d00ae08b426a80050af606842fe87f900c21f943d587bb0f0e145c4228be903de0ab412982b38492056c38e862913e60f1438c85ac855b1eec3d587e50a2e21145f481ef06621e1c2fe847b09ca139c15689c9061a27a2156c62708461b7409f8141170e19a42ef82b3055a1abc0738a328ff3301c645849107562542030c22d003a30d426a80610ff2126c30288cf001e081c08584e514f612c425a87b50ece2e5435b8b29953e1a5a3fcc6550ca207c43fc4061803a08b426a800516520184467c49309220344616406189aa317c61a8655058e003c4678061040f0dbc1034935861a1aca463c7790ef618143c08935118e1952594c005045a007461a84d509362ca432a82c718c60eac01781b9820a06e46604c638932015467a41b9837209ba61ac00d18692ca624d8655000a0b1c007816b1982233e0b58c62918f169c3bc877b066210f40788c0e840f00f42f58ca4803b01043c9801d0f3506f61d98323118e26a200ec4d5045a2ca402b80050af6233c249801d037a015422741bd915608fc00782e919f50076248823f005a005c0ba82450ba2163c22780c5040e09a400e8cf90379233e1168b2903be001424d88cf0ff3195432885a709ca139c3fc88f505a223943b647f98ec21fe43c048cf893605d446788e9093608fc01480571a1a0ecc19189a906aa17444418794965308b426a879b039e22ac002823f005a01042bd8b290926124406b83b1182a32a2594cd0d0c0a003c5948a169a1b233c0078cfb82d207441034cf9830a32165c387948e3b1f943d587bb0ee6145c1988845086e056c211842108e227cc4af871d0d4a10f42d68069190933ce1d98708845b135402080050af608b42cd85b50df62fbc673cbe90fb92fbe2cd8651093630ba5f4c7e50f5624d43dd422d808208b43c9425b87562d52116c0050af6096c3ca84d50df6074c5f484d50df630ec11f81d3005a331c00780db17962db424c820107621a3c20a822d17c601d40cf8d168ff325b4472425b800a15ec26a825b185e135466387f903b607645f784d30756214424c4bef820a034c24c83b1001e2f8e5e58be300791fe63fc8bef09a51fe606987f8998f0ecc1b78479016d32d60158c56901b20340174ca9882a32a2658c43317df0eac2cb443397de00ba12dc1cf187622ac4168cb10f4a1ed43f281290eda0cc421b8655087a096c2194cb183a6003c5f4ca171a5e17445f44c8d88f200f2642c015077e0dfa62ec20716da05a40074c3b85b208fc0e98175040d29e65a88cc6949f26d461d800e90c7036c5e58863058a13ec0ec803c8a23044428849498bba0d842a54005800a1e6242bcb5510a3036c00746fb980e30ba0afc8ff0efd001602087930082161400284bb02be12fc2d880570cc606ac2278103005e0b7c68d46e78ec22b3c3a446b9980e2f3c0418c8482bf1e5402085fd0b0a001425d815f0e960ddc35c866b0bba177c3b1879b12da282c54f87108d73222433782f10f3600945778a4f02ae1dda285c49b180e19540e986fa82bf057c3ca44bb8b660eac2098343097a0f6a0afc15f0e9510d613c862882bf062c020858506ee17f43cd8a4f15de1ae200bc49311560f8c2278d11191900163ca80170082161400287930b62015c20783770bfa057c3a785170cd622242ef8333093612bc25981ab0e2228b40ef874910ae00ba0afc5b100ae1e3420783770cd6177c0af440f8b620eac20984c307b5057e44485170b6217f4199849b095e12cc0d587110dce057c0f88851086a26fc13287628667143c28681110d6e1c3c2078333077e14b2107c3ab08260f6a0f5c02112de31720d5cab50cc5001600b80410b0a0ddc2fe80050f661f7463e892115e6195433588890a1a07c42ef83bf0e21001600b80410b0a0ddc2fe80050e9e1d744908aef15e62e5444485a90e21001600b80410b0a0ddc2fe80050f762bbc4908a4f0316222438841899112274c337415794f6274a002c017008216141bb800481570154139405f93a612ec53c40058a2e19ac2ee866f12921e6c5778005065100965a88021857e0af40698b0a802f01042c28b7f0f2a1d2c148878d0316145c1bb818900420094373815f03d621440d5832b09ca139c0ab86b708461a9400b805f0872142c314804b01550836107866d041a08540d246b989ca139c3fd86b710261c3c25b840f0caa03b428a418986ee062c28b84e109ca139c0c486b90d7530ce2e888d88317062c2ef8b869617074c0174aef8b4e2bbc5c640058a2e247c527816114ca14c440986970d420cac381800513e62c2c2384b7f80821e4a5bbc81b185d25f62ef897c96d30eac1ed4b3587861942532c2d516ed1ae635c8004940f12d45b44711804e204c38887fb081e144e088851291c70c94471808893ab07d45d14949919a09ec589432995e612c44908a4b181e19520c4c4e70651) (ReplayFast.packedGroup 6 0x1cf400287e1008215fc2d6867b1432166c5c880670f6a024433584d518e2124c23182ca812316b40b280050cf601042bf83770d8a11a450c876d0e7a1f842cd8b9100ce1ed440380e10bb60a54311851901221f0c231844b02061d92048c36501221c1214ac76d172214bc471852d02c629642278c71027a124c5618507021626cc14a881480cf16fc14c87e100d22c7c43d8781185e1354123867115d62b7446e81ed00cd0b2e09e844a82cb010400285810afe0ddc2d686c50cf6166c0d0880701c2059416585d310862e34300840b110a058c2028027061e1bfc38383350e3e0d8a165c005008215fc2c081a10b5a1b14234867b0b36201c07081650a2e2864297815b11c62e34165844f14b204f40818c6f0f8a124c561849714262524283858d159a1e0c4e78c97085222b2165c2cb10321d920b2c5170ede28bc2978603141e21fc0f38b9702c919ee33d879490f70a641248965150a019456d8add11ba07b451042cb8ede1cfc3db8783053201a41248629003a097c210842302b6058c165847110161a84257843c8cf700142d6867b18c90fc65e4841707e21642431c76105321cca3d2c1d316d919ee00286c50b5a12fc34887a10f2e174c234865f023e0b1c400867a8f43130c60e865e829f088c0a7819e8e3f210c4058095144d1c7623684468e23130c32e44698b5a1e843d287110b3620643ca8041000a15fc2c080190e3e0e442344711800a1a44388865d0b5911a62e980190e3a20042348cde8f4b00143cb47a18e2216b400287658d22198238fc5d30c020ffc38ec5170ba6238c43d47118b5a001440d871105be28743724711800a16b434884c512e11b9640087768dbb034c4bd84328d8b16b400286910d5f2fd459f46658e121bea2d6c5ad0f39195e63a88de8bbf076c0a845ad800a01042adc7930f2a340c3cd40ff81fa03fc137450b8f6e2a6c3dd445f8f8a2a6c3e443ed8c3a29242ca435388da2d8212dc5b304b50cce0bf814d19610cb62588656800b00143ce432992e6081a177c1d30585089611282be856707dc40b415f897e2e0a054c9730bd626e200ec9fd0c510016054801d02be00120f5c81b091232f20afc9a102be16c402b866f05e207ac1d583db0c2619720c4cc1d0cc9057e40d84890cd61744384400581520074002815f134102a6020801d000a1e4c26a80a9027f16c402b84bf0926124433188ab0cba113c1d58609099e344416f8c9c815315ec2d88057027e31c42bd8189015106f627087a08153145c26a85b10c9a17f424880a90f160eac336854b170e241c0d5878d042a1da44228a9902c61afc37281bc831315ec0c4413f89aa16c409f84bf09261244223844f0756119c0d5813c827f04fc3ca423f9a2200f209fc5170f1602a4336854b170e046c10a878d07d20cc442288a9027e07bc3fd8a23140210da054c78b0a2e19342fe83ed0bbe139c3c68845115207bc35786a30ff628043648721015106f650080a883131e2c28b849b031219b42a58b87023608541f4878d0662211421b813f15e106261f685df09ce206c0ef849b0c9a17f435786a30ff61b24390878d0153145c1988845115210dc21e85ad0846288c01184071712056c1bf80a900d9057e2d88cc716ee0b7c11f86dc82af2db400741298b5214bc0f68652811311dc223405f936a293c00785b512e60ecc6038ab0803b01043c9805f003a268202fc55b00be007404487e50a2e238c094866b0cde174417889b5001e036c5e58863154a0afc2828c0707e604b45f582ee82530ecc0de80d30982125a044c55b0252017c00e8041000a15ec33782f10a1602240af87950cd6174433782f10a1626d410c85171112055c54f8a750d6e045c49f878e82af0bc40ab876901b62d9449f8aa50756022c5f5802e82bf19ac2e8866f05e2142c4da8863001e0ecc4558afb17b1055e007835307662ac40de4089811229a4558897282530074002857b0f5604a42bd87790f4a08b4444866f14f6055c25a8a4a825300142bd87ab0f4a017c00e85fd02521d945778a9f12da222433585df0e2104a62bd8857180e04a42d983ab00ae091422f84468253301c0128433005e0aec5e78a790111017e00e8041000a15ec0d085fd02520cb4194815f065a145c02f87ab0f762fa43c38773108a07bc159405f8312222402f877b0ece09241668aef11ea08b43378a5113a61b1407980e904c6056c43c405f8a2e2224198884515de22a433785a9119e017c3b041898ef21e7c3b28aef045a29940c4432d8f4a1f5c3da87e50eda2a7c532866b0cde086419686970e4617841f583e112550cb645c862306590ca62bd83290f461f743d9866b0cde174417889b511a21f04431800f07661c242c8859903b22f645f743298af606842fe851706521eac3dd8be90ee60cc4422816302b61c741e285ad0e321c7c4f989348653145c2bd85fd172a2224199878d15de145c1988845115207bc467832886670ccc3cf48cf94ca056c34b89f30c52096612c843a8253007402080050af617f42ad81290fca1f743d587bb17d21e1c28b8889108a07bc3378a510dca27c42d641298ab6007402080050af6254446787a50f6a1e04116866b0cde086417d812913c619524a8c2530af61e8c3d989f10651233e2ad8253003a2224577866f119e1dec1168156919f2bbc194455b800a))) (q (ReplayFast.packedGroup 6 0x14d4002860b0a861824319856d0b26164463481f5029a0ecc44e800f03462f3c03b805901161e2c3c787950a721e3233fc0610a6a19fc002468396720a443a8467f8bce16bc3324605937e3354302894309621d9a338c493089e049c64e46659926122e2c98b270a850c06601847912e6034c57b405f980617bc180805f09162cda08ec3b10c2604744024615876219920c4c5b10311184e4b9836e8c1f179c343406180c21e62213c24f0c52109c21488370ffe138c49f458598661a1a229c63300090d463eb87b311a21f0204ec4290d310186002806106a225cc0698af70b6a16c404e8453180630bc24c898d1975114e030897306a2034c00285e70b6a130437d8805092e13fc59b83b3007a0fb618089b5001d0d4603085b10b36027415942bb857606043cd42bb8efe1e0428b86e685671e6c107c7770303334c329413f997202ae1a8849280c301840c0815f0156001404e8061030204fc0d784ff09fa08fc2f380570566081c1748101001e083c307889c8567161420a861d047a00f20d7c5e70e4904fe0028181047e179c030809d027e1a1c6498bf70576164a0c0c06100ae027400285e70d16184c05582e90302161415984fd09fe19f410383ed02022da401e800f035e00bc03c844e835f185422981cd035d0fb627f84fd1a6d0ace055861300c2015c00285e7056622ac2498b6907d9103e24d8cd483030014345809d01560ba403080570bce15ec20784fd09fe081c0c08725020200f425d800f08a600bc307c0d100f21124084846d0271114e0e68c30881f018425d80ab00ae00142f382b31156124c1f6cd1106a3327422742b3800a1a2c04e82750157018400280ab180e0d420f5c1eb09fa105211fc02b056507ae2f3868717ee0dbc51b4061800a01840c4c23f081d018600285e700c207ac0c4857b013a114c27e84ff007a08f430e83ed082a0734015889c88a7179c3438bf70b26324c1d582bb876609d415d406183d606242bd809d000a1a2c3c584530cee0182306c7e511a21eea080c3b311f101862f3863306de16443c783ab076604042498d1105460182080c3b30756126c24684d3020a0404306808b00b204c4030460d99aa1f9429c87ba88a719e400241eb800a179c229868b0c1a1a1c0f588c08c1b08fc3418b7688a7027400285e708a6183434384fd09fe3232306c301060626aa229c5e719e219e4229859303b2300c6174453931a0af40ec8c030bce26d466381cf9796003a0c4c09d000a073c0c4840f903623020c4c09d031200144df86330f1e047c3cd8cd718fa1e5428b8b1308a61d3a13ac49b19ad062604e81cf0b0a015c00282750d16103c40d818884eb02740e7800504ea0d4644e80d306de11e443d4275800a26342f3836f0b2232641e58020839f00140e7823f8052179c5fe81f71185073e00281cf047e083e2f3802d0cfe0dbc2c98d0707660aec107803c847f00140e780ab05d2179c50b8181005a30c40e685e70cee0dbc455823f092502ae6788004813b001404e80ab12e616d431984c1010616b435c844b14d2161424b80f906a211da055c09d00ae02ac13a85ad80522f3a13ac00504ea0ace016889c84eb00bc2f382b302ea285c2c88273076606e603d800e815702742c284bb015606d635c802e8157001404e85e71386164c0fa88e6813b001433885e7015618cc2d985b512e61834307859b013a15ec0dc827519ce194c16385ad001a0dc44c0816b04e62d3c05e80f7036a163445645ad99ea01dc40580bc86a301f465142758e3e25ca0dcc2db004a1a0c0dc8c2e813b001433880ab0c6616cc2da89730c1a166c2c285ad0eca027400683510f36194c1638275003611d4454427580fa09cc0a98274915b124c27f8683045e00f213ac79b199631f44218794813b18cc0bf809d003611d445683b3017a125c07c8274915b0d44454c395100a0dd204ec07d013a0ecc24b80f904e51d963388cdc813b01f400780d100b2124c045809d09aa22a22d6c5b30b6a25cc16d843317462d3c6568272841f13fc34340ab8b5a00142f38765015600ac0148c35041e15ec459845d801e01dc0d1800f0926016426a84f901161e3c466845d15121ed2107c0050bce164c3b280ab005230d45d188ad041e00241538936841f083c00748ad815600a400285e70eca30d401585ad115a22ce10384ff1a22124a456c07d0346003c24984d509f2016404588a98f1e23343c6420f80ee1c5a055c5ad000a083c44e85e7142e05d41b785930b22341c0fb80aa841f00142f380570b5a1614107802f142e0dbc2c985911a0e07dc0fa80ab8766003c055887b807a13fc24942bb8d060aec24947658b5a00142f38765005600a4069802508662bdc181859103b60fcc405c3b3001d1d96002889d10ae16b402b8585041e00bc00285e703a631522d6c0050b5a19c634586ae8b5b001433885850b5a1c7e08381b88d8b02740074275854e09d233dc475072919c62bd8005039e179c2d68105020e164c5d182728b5b073c44e42bb9a220aec182446980fe2e72105c5d7170e082c301430f8b3e0c3c34b406580ca1a5a187cb1f04c227cc295843a8597175c2ff8a630ff50016002879c852b018c40541658b3e22ca020c0bd089d001602080050f25024640384c510321982002c0050f31019e20e89ce800b1b140b2876d08d2) (q (ReplayFast.packedGroup 6 0x19c3178c968147019c31580670c5e019c0de85730ae2028c0aa86ee837b019c31781550146019c0de857d0c56323a0dec66502aa06f43f587dd0f561fcc3e4835d110906f6051815508de06f43ef81c7070d06f60de859d15362b643ba41bd837a1fb2144c2890e510a3e3f585d30fe5071e3ec85d30fbd03fe1ec85ce8147019c315806701fe055431780a281ff019c31581c701fe019c14e857d02aa0a3c5348cfd00ae124419e85cf088a2ffa147c0670afa18bc14e81550b5a0a3c1f8800f02d6309c3208447097a301c5a78d2d1a3a33b417643f187c601ec65b8c06851f1c4c0da8372838f019c31580ff02aa160c03381c700ae0d0c2e782030c862d3a0e3c15506a2019c2c1846b0eae111c226801b097a301c03d8643038e09b45a781f707e20fe42cb839507620dd20e3c20302de328207fc66500ce18bc14781550147019c2b98571003e14d43218641038e1b5c29b854302e62fe41d883ab091600bc01b800f01fe01dc06880a301420162245c5fb09150a3e1a8828e88df11bc3c4428f851e0554033862b0fd6195c3f9428f851e019c2b3862b0fbd159e0aa828f00ce18ac3f689830f790a3e0aa828f08df159c3c1428f851e31cc47f428f8cce2a6c0decc6f11fd0556033862b02aa1f9c3178c711a650556033862b0aee15e42b581550f5a18bc3e5835d11dd0556033815514121e1a0c5cabf0ef902e6040829f08de02e20aac067031618bc31585790ad605543bf87550f8228b4147873b05ee234a0aac0670aee18bc0aa81bd0ef1055628b80670af205543be835d116a1d220aac067031618ac2bc8a2d051e21ac3a881550e710a3e040846f0ad22d820c5c0670aee0a3c1a8818b0ce31df43bd86710ef1062e2bb818b037b06f447f418b8a2e15e445c8a7b045a25940c5886b0ea1062e28b818b116a0d6c40a43518c5e019a147c0670ad615dc3d1828f18e60d42147c06708a2286a0aac2f7051e0552338c4e111a1199631580668c1b12fc4a046058b961c42301c289109116165e987ee8aff22ac63c8492852b01ac14a406780ce1e62229c9150fdd10664338662875b2184331854304020b9a0ddc4bf015506d601c800b075a037424c4067836a018403385810b6e14d42a1838b0dee165c1d581bb07230574249820101f200ba0ddc1b500c2019c2c080050b6e14d42a1838b0dee164c40d82011041019e0da80670a6a16dc1c88543103605e40ae82e701f2124a033c005037606d403386751281019e00281bb036a019c33a86ae80cf06d425f806700090c9e3b585170ed906ee00281b5064e01842bf81bb000a06d41938067823e18cc033877f0f021dec301877c80cf1e4c3ca878d0ec61e3c28b8066837718cc0dd84931156201424883ab0356201c2c680cd01a2003c01e840f832e32220ddc6af000a206c26186590cb605d402b8a17081e00e420b8b5d0e26003c139826d00e606ec33d440f9a0e0e0e307803c864f12fc249813f1156124406683ab100e344211fc5f7130906d611f83270aea0e0c00285f90bee17440da87e50f0e00f43ae810b14da18cc33a86810f9216141278291031a209c55d855105e60d8435d41b5836a08fc1938575070600142fc85f70a6a00f43328543164e20442cb83ab0c0a05cc0bd800f005e035c03b849300b2041c04d8c7a836b08fc1938575070600142fc85f70ba218cc0da87c90fca1e1c01e875d0216093c0c6829111b20a0c4dd8623012a0bcc30641b5800a08fc29a83830bee17e4193803d0cca150c59385970756103c0bd81b4881f335424d8a3511e6124a193c23f0a6a01842c3841903420e0c22983270a6a00142fb85f900c2161c22983730e2600f4332854302f205b400780d7081e124a332c59b157a162c32880cd0936125220cc7f9072305dc5084383847e14d403084190b0e0e0c1c884190eba0a443f2818d0f0e093c3dd8453104e1f2417a82f3083a0a0c04a86290c1b147428f86990ffa28fc22b43838d720e0c055441987220014030823f0a6a06842ba86710832114c1b98665064f1eac3f287c906ba1fac20687bb1622025c04980951a7a0df43068327002a137c3ff86a50a9e147c34a46658d72124c33f80aa872308fc29a800500c20e4434986870cca166c630467180760ec430785990b2207742dc800d08362604319837087230014030823f0a6a1a4c34386b90ce10e0e35c8a3509260e441c1867e8d7313046038abd1a1e284233fc0cd157a1c545b48d108c1f0ec43844603883a245a11fc79b00c208fc62f860a847f0014030860f047e17e401e85d100c216043c9860b093622ac249849101ae03341d5858f001e00bc67c8d2e847f0014030860f047e1a1c3c9867f024e124c24d86028cff00f409f88fd1925183e01c813f097a17dc1d8898e85db205c0fb82ec8c171e4c301c6510b3a1e5a22ec5a10a5e079c301438f81e210e2180cc8313a10ade1d58822847f018434941eb81362eea030c061000a07ac11f8301056d08fe2e0823e856f001403081eb0bce16bc5a68cc70b260dbc0ed803d039f0c0c0e7423f8d160ada0f5c00500c215b422e85e70b5e08fc0f5838e88bb001430780610ada15bc29a860b0c1213e427f84fd0b26164465283b3091219fc01e81cd113a1174395467f848a1caa307c0050cfe1ae430746e782f6301c12246b980c2) (ReplayFast.packedGroup 6 0x3fa22fc4fd0bee1852219cc87060a21f45e143f980ea11321fbca690b310fce1d98bd0836b126424880fb03690e6e3e0897f0e750e660b0874c86df074c2da8592856b06f43a4429d8c5a0092134c45f0f85096e43d8794844b1504101853c84431fb42ce87de837b0894161417f8c42185c110824082ab131443a40ff87360e641e78416804b18bc012409181221e8205bc7df038e22fa012c78f0c7211bc2c480ff016e18ac01240b783b60fdc62a85e9007a0364161825b16a100962c480ff02aa009431c846f07ee0a7405b80db06de05fc01c809b07f201dc15a863f04d2190c3d282bf048206f45f642b587ee0dbc01c80db01360fe403b805b16a600b41d58c5716ca174424d88c50f6a1ecc46d874e853b18e4237858901fe0fdc0aa829d10ae02dc06d836f0072026c15a83f918ee2d4c02d85b30756304c24d88c50f190dbe06d830b007a0fcc15f86a506dd0ad606d803901360fe41358b6d12ee0ad21fcc0db00b226943a4409b80e6026c02c40b78c7211bc2c480ff07ee003c05b841d0f190fde2f581d918a902de1d9858901fe18e423783f70072148405b84d512ee2d441ea88d50e250fde01e830b133e184a07fc62b01fd0a7e0e7803c84d3036c5a88269075601644d2849882ff27540bf820116d903fe012863908de162414f81db01fe31640a883f7033a08a4115888a87ef18e42378c7705b20b6c3528817133a30ba199c50b0f6903fe31c846f0b12009414f83f703b605ac0b783330866166c07f83cd107a267424a80d915f2254c16386530bea1fca1fbc1db00120b745ac8c270586034c40380ad19de0cca14fc63908de16242de86af07f209b4139829f010e0b0c15f81d303b20c2c1fb8039001e2fb42fd8077056e00ba1fccb5105b20eac1fb800f01b60fe424c8b0d10051abe31c846f0d5e05fc4ea8203040233bc15e46af8c7211bc14e817507ee003c06d83f919620ad45868507100625dc1d58b5087f3173c07f883a856b036c6178bcb09320ad41d5880c87ef0ecc1fc85cf01fe0f5c455852107ee141a1fcc3b311da0fe41138ce3178d16f616e86af0b7a18fc13645bd8b7a05fc1018cef12dd16f60ba881b111a16f436e40258c5600922e1c5c3128d1cf60b985de855b00a40bd8840804b18e423785890dda0ab42b58665117216bc23c853f02e605ec39e802516a200bc65f830b12ee003c03b87488e7b0eac19f83d515890ab62c4863908de0ab4467878d083a234c3f38b8f0e79234e3cb89570f39233e14f889c855b16e41d58227100623b467183a5055922765a88b5304de05ec03e802e8ddb16dc37686058a86015c29f45898f1e18e4237889d119e16243c6879b0c56148c3ce89ef10cd16262e885890b6e18142c885931966074c0ed881c919f22fc5de46058b6e18142b8867b0a7a0d145458c1d11c123061af89ae917315ac4e646058d1228ac3028c1c916f168c50648b38266143a3d0c7a10cb9073e18181ce915b3264454c1cf114300f41f6c3ed01b62bda0e7c0d9155200dc27f81cf076602da1f6c5f903b20fb41d98598913b1d8c3c7878d0f262f143ca489b8cde19ac17885d11369117e22f87c08e63025c398450b8a161ef2442c51713a121ee6818792843b206c249419f838a070410e819e90cf10742588651113610da424c0d1021120fe2db867b105b2c9c2c94745904a1d122c4c68d0ad61622413c3d3082d01ae03584b30871202e4e4880b10262804411c06b0871202e2d0816310851fe65398b488547035c151477985363122242c41f09091d9662788a0861f168418740519446014236ec6dd005d1d2606d8be2854708fc151473984a62d6a0c7c51f031d047627e811c88d3130423440a9805202a21f6c5f907d91cae59b882c8e530924682471f992222aa38ac4bf088d1c461298c9e8ddf11145ab46d7863e2cb2352c205168519fe40986970ff6063c34a440b88160cda33dc5b70a7d11be2378798831f175c0c7854c8ce3232424d8390874717543fd431b8636115c26f83a28ccb16bc1b74657808621e22b3c5b70a7a159c29f46458eee339464b46418b6e0e2c29f45c982f614fa2c4c6050b82225a2c1c429116d15f62d78b63155d15a60b9883e8acf32cc29bc227164e165a090c109024204e229ac4b119a911be315846e8a17142c3d9446f8c5e0fc63ce835186a2062a043c05501ee021a1a8c86b0f1d028e1ec80a2837b25cc26980a387a21882033c067014606f449784bf0c8a112c249844701ee201c02b43018f261d2c0c68a86837b019c31580a300ce06f4317856b0ae615c4377863b1456181455a41bd80ce18bc0de8067060215f42bc8535023e11bc3f087b70fb2145c29b4301837a019c180857706a20fc42b3435186a21f82180c3010f29159e51687808a6f2c4c3e24351837a019c18085770f061f643b78c830a2e273a180c1bd195628b433841bd8146019c0de857d06a20c0429ac7810fce21ac3e141bd80ce028c0aa81bd0f021f9c17b8351192e1f9a180c30108df11bc3ef8c7311bd11be23787cb0f5a1ef4245c35d121d11be2e989f90efa241c3bc430182aa1e0c3ec851702aa0c020dec067014605541a881bd07e30fc43c4877f0b121d221f8c79d0f1e287417b8986837b1e0c3ec85170601055634685c910363092051c66501461e043f382f702aa))))) (q (q (q (ReplayFast.packedGroup 6 0x310c007863102de07440338375142231ac0a88397030a06cc5a780170ba2100e6428792872300dc1f680dc865f02f4197801486f71dfc17ac73b0f8209d60998a7e817b02f460185f90e4902f63a684f9002a18c403c83530b5a0f8c22780bd07660eac5e48275005e013427f84fd002a18ac08e803d0567003c0e68ccc813b0bd4099407998061d3422780bd07560ecc1c884ff09fa17e404e82b300f20dec01742b3801e0acc65243bd8aea30a204ec4f90c621d34227805b002a111c23684d50c5602721d6c11f0fea1d8c3bb8b6b0f350e4627c80150c5612fc38a8ad308da0e4405e83ab0c620eb42d6880703550eb61de83ad020605721dec05b09aa02763cc87950fea1e4c3bb8763163e1e3c39a893d06c225fc412835f013a314a1c8c67701210df62ae8224865f1c74533432382e6150a190c6930d0d0bce55382be84eb0c844d1420b87820ef428641fb84161f920ddc36b064504762c0801b072d02262368448802b06ec2f3863101120bcc03380150b5e199445185930a7e186c10d8b26802b18ac00a8089037606243f785e705e618c4033811d06b607ec24d8bd2823b02240dd85e705e618c403382750982301c25e8973023a162401e427581120bcc13a41bb8c56005417987850c62022403381bb065e0df42608c07097e2af43f7853f02a605ec0bb87710c061d6a1bec8ab0922124c1d580cd01ae00bc55e86af001d0cbe3158015065e126c25f8612865f18c431580150fc61f6c0dd87a90c661f1c19785d1120d0cbe04488ab0c56124c06b800f09220eac066802f03a2049c3438bfd0d2506ee0dd88050bee183c60341bb837618ac00a87a90fd2103431887e3007a18cc3e3835d065e1304603837b957a341a197c08905e618ac00a87a912ba02aa0ddc6310c5600543ed87e905e6022403381bb08a609d2179c089055b1bec1f6845f101a0a7a105c7e10eda1e0459287d6802b0224318862b002a179c030820b03f60bcc2d78665139a0ab44bc8cd91a02322a0fdc03906b6130460384bd12e6285c20a861b03e607f40fd881111d2003a0daca1700760ec40da800f0b2a01ec5938cce841700542f386310c560184105832f01120bcc01c835b0982301c25e8973082a1b742c9435b9156124424983ab019a25cc688432f8b5e1994451853f0b26186c593823d0ded0bce00a811d002a082c04482750982301c4b98d3084eb22ac67e80aa841702242f3818186de1bea026c17b1421005631981810c56022430a863100ce0e4413a8015007a042c3d2804d0f1504ce0498293152e2e6a026c133009a0c943738540809b148c10587c50f0631b40268a7b06f6142420386550ca20b3c4fd420b8416103453f837b06ba0d6c35b85d705e61804341859b1545082e488877c826704cc3e2878318da1f644408517049e109c0c681910c52100c5558583163104ce099840d14fe0cbc3e0859d0c02082c2ea86b6865f10341ae837b064a091424d88d709be1adc2eb81930aa104ce129877d0bea2f343bf835d09be22f4105884311021aec0f386df0811005631580890302185431880670c8209d41c887e5007a1eac3e487eb021610341ae841b1a7a0df42e885d50bae0c9435d86b7048a1aa424d8c070d7214540ef87dd0a2e0cbc45a869702660052320c4bf0c8222ac67e824488371eac3e487eb06ba241c2068c4b0fb90c1656c88f50b36126c2c888ab09260eac6884275811218c440283b1036a12f41b8841b13010606319878b0c62022430a82750f2a0c142e8806710361ddc0c08cd50b36126c455849109260eac06680d7005e003c3578793120e2efa40dc61510361e6a182c39119b609d630a881b0c561a4c1c880890d0e0c1409382750925206e318808900ce12fc3068493115612440dd83ab0ceb033440386751a21185604486fb101a18542fb88ac8c2b18ac04486fb101a1a4c34386151931203625f85bf161d0f7e32887e4872318ac2fc8089006e0fb431880670c660e440dd82090d261e543c586871926166c406881b0f2e0f7c3bb878f14fe138c35b481b8bea1e3c3cb8a5f127e29fc2ea8834901b18c401b808907da019c0dd879a872318ac318808907da019c2fc803703761a4c3438c930567166c15941bb897e06ec4558cfd06920e4433d45f58efa17d43c145bd94d20d342ca83cf0b791e9631887948f43166c1f0c795171a1e4a044c7a109fa02242f386310c5601843d285fb09f213fc12288a107c11e962608c07097a12244b984150b2a1b760f9861a87c30dcc389879b041e166c10383e1001d16f610d861a87c316f4227408989aa1e2c044849b11ae1e5a044c4f90c5602241f082448beb0d7420688d70936257412240898dba13543a6878b0f42022424d85f511ae348a3d0c4f907c318c43ca878b09aa0c941f040898c5613e4044863109f213f41b9871309fe1b743a680410756295c227879b00ea01fc107802f0b3633fa3a6c4ff09fa228236ec4bf0cee313c32e8661100e03e4081849714d22b4a1f0c78f009b0d7449f8357115e0dec523804d012e188c1f08b748d5f05c429f458984761622321c29b180118e63ee8773159e1d72309c7e90fb623c43f745fb8d16057a144c7db0fde1d6c3c282890ee117d63f588d70f5516f65b384468b13105430d42d999920b640fa82c28a17110402c40ff955a) (q (ReplayFast.packedGroup 6 0x1661078638807306fc4ad822e802f005400b83470686019405e8631010a01ec04e81ff00ce037408e81230072035c0d884930136016424d843f013e03fc0ba801a824700f44c585f7036a301a08ec015002e0d1c1a18065010a02f404e813f01bb04742e7409d801212fc2bf809c810b005400b8347017a18c40328343067203742e88085001e06c40e8816f02a206142014085802e019405e8123010a00f206ec01700ca02f4091801506720d0c06e80850c6200f40e7800f036218cc033802903a205bc40b826d04e605446358443036603fa091c01506720d0c06e8085068e00dc1f685f9001e32942e7820504062cac13984450925037600a862b097e06ac55a8353100e003c041827304de05ac15340bd80ca005400b834309f213f427f80bd00f600f42fc80dd1822269402c848f01a200bc4dc811d840a080c47440dd980e122419389b8813b01ec00a84bf03562ad460881391092201a032c633013a18ac00b811d0c620c9400a834701ba01940ff8cc300ce0d0c09985d10bee00f408580d70362124c0ef849b087e03fc09180190835048e09181fa8267027406e8017023a0194099816913160e0c60341698c56005c1928015068e0474318806503fe330c06b849309360c82099c015068611a4608802f002a0d0c1a3860f131e00f424681ea813b18ac00b8325002a0d1c06e811d0c6201940ff8cc30686047c09981fb02d204fc2cd8b8d013904fe1518d07191504ce00a8017068e0d0c06e803b082e18c40ff846d02661e4a06ec11d00ca002400a8017068e0c9431584bf092615fc3958c11027e015431881c9071a0372099c32503f6145c471813300322d7a099cb8d0a62060c51281610b3a1dba08ec017064a00541a3811d0c6204ca04ec7d90ed61cec3ee87c10736027453f41838eba16743ac41698f061e1c492877e82671e5c1f087930b3a1e6a08ec4fd00ca13fc01e83ed0012005c00a862b097e30443188799023e0d1c25f83250fea0f842cd866300ae0b1c06e8763071a097c02d81c881bb0a943cc87f507c2166c33182c70306067c3b1811d069d019605e8065010b117c19740658c56005400b8347017a18c41a18339064a03740eb81cf001e06c40148cc30266021431980648267005400b833903ae003c06e81cf017a18c43158633051101961a181b103be019c0858347064a07ec11285d1053e061403281330382126c0b4838d0895070608f8685031a1d4439782750eb105a60b481c0853f047c5c383e306f61f620e0c2a5038106c60d88c8a8513019c1a38343064a11b423480ff005e006414481fb044a174414f805b173a126c091c4090a2e048c298816117aa28944c88758853f047c159829f0ed50ace4df811f0a2e048c298825f17aa0b345124225942e166c5c6876b0efe0c143ee41d7802a005c1a3863106720c94007803d03ae17e43d0859281bb005400b80bd06860ce425f860d092619d406e411d925a1e4c0b0874a81bb02f425f8493002e18c400a8343068e0c9406e80f902390376017880d01b902f600a80170c6213fc27e8a57017904763c98795023a198a05ec339068e0c9405e411d8b362e3205ec00f0f423292050cb8d0f29005e00a862b017a005c24d8c07097a12fc31880a10eae0acc005807b089a118c17a8067044a0c9c0ba811d0bee06d208ec41706ea04720bac1751a4e23a2193c6a518090bd61f6845f0e910ace319801501421d5c05e80170c6212fc25e8c07093618ac1938067065e089420b82b3007a042c1c885d105ea0e4c22083de85eb0d5417a87db11061f8a1efc2250e260e5c08e800f02ea074413881b302a10bd61f983df0a9619443128517179a0bd43ec43df8fae1f842ce83de87e71f7444187e48723301c2608cf3001e0dd40b781d10726205c35542b3806e0fcc1ba82b302390c9e25f81ff87da07fa050c0bd002e028431884bf180e07fc03382250c660fe431580bd002e18c400a8327072212fc05081ff180e077c24d85d10bee00f4085842687f318ac05e8017002a0c9c1c884bf014207fc24d858506430fe4178832087f3047c1fc8d2313221d843be897f0e650fe63e487430ee60a64415439188da0fe2193c0bd002e18c4603839100ce089400b80bd064e30f400a846307220cbc3158631014212fc60381df093600f408584070ba2109e2c2841b83f604ce08f80651a4619544c887610efa1ccc3bf813305aa2cba032c11f0fd61f743c387c90e861dcc0998a0f05320192204c7d90efe26443ee44078c56005c24d84bf017a0e441978631097a105c603801519e60dd4007811d03a205a40a881850b0a0f8c69189910ec21df4399886317310f8e3e487430ee60a645cc4391817a005c05084bf03fd0c9e05e8017014218c425f84bd180e0054315846d089a07fc0338bf1065e18cc193432f80720ec45e8432780ce016c20b8b5f072600641aa837507661c242e88289023e07ec2a58883064e0a7e3bf87dd059a2eba0ffc45f053d028631884bd180e005401d803707da17e420b80670d720cbc0ff800b0c661c240508375091a142c1c941ff807600dc1f6832f00ce17e400a862b07e630f40078463194a0dd410181ff023a065c15281be865f019c00a846d089a0e4c03a83f30c660dd200bc0bd002a2014455849109260eac5e4832f0b5a0f8c52c802f0722) (ReplayFast.packedGroup 6 0x136c20f89d70f1614341ff843708720c9402d826f168a191c324839c83870b7442741c1841610da0dac6270c4623643348ce0822f0634148854d0c4a0a0c13f81170a3a1544536827d012602543fe869514ee1cb20d9ca1f06ce143a0d7c4a10639064e2748425115e0d7448284ed0325067e01481d317f9065e2f2836e8327025441b85510a9e175c502418981062cf20c1c3d504e6330422284cc82471a94083854307aa0c7c64d802e808b107c5838651086e07c407883c30d2e1a7c01386c90dfe1c840c1804500da095c0918628808b000c0228b728307107c21b83c3066216aa0bac0030086121454883e5074105a64cc87c882b3085c00380d6827f0b0c15e812715f1035e09f80d70f5d05566728776827f035c4a541398b3e2e12099c4a3116504b63d887d3093a1eea091cacb0b5504763528c2a821f04b406e410986d60cec1cb40ff8752164206ec503000e141a002c0070009035e20f841d0f7d034613487ca81830a641268bac817b0d1c4ca40ad8b5a020c0158ab3156a192413740a98ae211ac5f8409f84de2d4c04180c0813b2af42a1817b02e62fe41e5802e8123043c35840678b6a264c30c40658abe2a8a030c5a315c901662b68414800f18ac0034021998202b2003c633000d00563dd87b711e21eca003c021000e11ba008ca730ebe1fe2003c011002a001c01080590f1e1e34318806710ce1e6a008c015004218c400840518bae231a008c78f0f2a1e3420e8793110a1dda003c0590042001c2fb83b1190e0272003c78f00b2008400a80070be2019c00885b70cf6159c29e8325068a19c43c640118312001c2f8802100ca174420e80170eee093c3cb87950f26027c4aa88c1170e064c41b851713921fec22e8050800f0084003805900221c7c032863100ce0dd441f801500b206240108067000e2b0424c82f10f2e1e543c987770916093c3c58ce100c21d2a008c015004201640c48631013a001c1d9806706ea1e3441f879505d62f243cb879309161e2c1cb80a900c200443fa83010ec5008602c80210d0202441d88ceb0b31024664c8021812217dc11f88050d4a0adc0104091915201640488b770cf225ba053c6a10d2e11c40538095152d02d606482b0815705e414d826c813f0d8404f40a78d6e1a5404a845a813f137c4ed409b953a0cda003c62b000d0216319878e800f18cc003878e80c30bac5e4809b15da0e4a003c631002a001c02c83ed00ce01843c680850afa1e6a042c01500b2001c31883ed0f1a018403380a710ce1074291845104121fac00b808509be1fec5f384df0a3a147c34c80950a722c442a4809e814f219c3f2406187da001c032879b083a12c43c98777049e149201cc84102ee00ba00bc4e315c1001e02c863107da019c05a863100b2005c3cb84510c62019420e83ed08de016400b8067041200dc01d847b0bf21e543bb87930a2e122c4e4824f109a1e2c030825301520bc4670874b000e138c351870d00720a0414380ab114900e62718517083a115404a854f014e1ffa003c0390966001a030c24f083a1d8c3fa880b0ff6314c57a40178bde018400b40b5806e00ec2fc85b712f2341c61a8d01043902ae00c84328153005404e8bc905d60ecc1d58375156a026c1c98475016202d413740a786560c6a04fc4e30d461fec37f840b1192142451e8a00802f1a2c00b821f0c3205544a0409d93d61a1a04dcbc9188d005e2f7868b0d0d001e20e88d7086e284c10588c5119a276c4128a3b0a1e025c1b080eb06ce005c0c7800680b301646014017812a0d841af80970ffe107428b89c9002e175c5c3405f8962248446289db119a143428783dd00bd02163f280850f0d00e64ed835f083a2134466801700710216127841d0c52147c4ed873111990166032863100b101e62db8ad50cf5016600a84d507da13e4104807900b21e3c3ca841d119a093c04a809715c61ff202cc4d509f2016203ccc810f021df422b8459012a025c3fe851f04a22c4a032c0150f19017e08680a706cd01664ed878e8073209404b80950ff61afc325806d0876082c19b401786be025c04a867f0ffa16840ac852e802b017c60380170bce13044b98a1719e600542fd803900b2003c1768593164e23a201cc05f002e126c01c85fb055a335a02fc805002a00e400b85e706b600f202cc0390559005600a801709760164260809a80b3005402c80170072124c45585e70c620fb41a38325006e327425d844b00be03440078793040e166c050405987da00dc05580399806005c02c80390c56005400b80650976179c2fd83530cee027404185ad08960e1430b861f0b360a9c137894d0f35017e4b9802f047626c201cc017180600e402ccc07091202a201cc017002a18ac03284bb0bce00e404e8469002e179c00a84bb0c56019401c809d0bf6017c174807906720d1c27f8139054a0214318800f040e166c3c987950a2e016430f823d032e0e240e1409d92e600bc11d8618807300e43158798807313fc00a801700f20ce404f81390bf6017c174809d0cfa0d1c31580650bce02f43188038817b005400b84bb0135027e60884690652003a04ec4bb0c2208ec103802f001e11a409c808480bf017c00b4079802e06bc03c409b92e6090a01cc2a505d20eb402d8109091e166411382230b3600e415d408581a22932032c56300c1))) (q (ReplayFast.packedGroup 6 0x15e0f78c37028500ae3ce81c700560b3412485230caa2b641e2896d0bfa015a015c2cd0caa2b641e2896d038e17f4124802b00af27ec17b8a5280570b34429879115b20b3432a849b0b36071c14e8249055204041b0826300b6113c232844b00ae11ac1a68a69044e33f4015802d069e2fec29083fb16fa07741fb436195b20b3432a849b153e0f144b6824902b61acc3758879017e2edc24941c7838e2c943cb420f806203220e3c62d059a199c32a849b15b2166c14e82490552214c0e3808d0ae618bc1078361089e0d241a083370a7e2674282882c838f199c3eb81c705520e1a145c28b061d0a7614e836880df0a2c03743698c9a04b447a436180b6098c0a986048287149c0a1406b903e10dc0358ac686bf2c7401e425784ae248a1aec40509b21432193c463018a29642268995003606e40178369064d0d6e3628cd0866f0cdc302434f8a42037424840058aba0012091c5b7109e073c501865d024615d444f416582ca257a1a2c00d063d0cde0b68177005e068c645432f964e00ec36b43298cf616dc29b853d0dae0d1419d803b164e0c7a193c3d107290c86225844700fe201c60d431f8b26165c1fa83b48637024c58d43138f2212843cd428f851e1f9203bc07719a109f613e80d9105d0bce09e82f283ff135c27081fe861f01bc000865685cb0b94171c93905c60c3a172c31310c2020c1728b3c86270c6c18984188637113c189c34903550c3e49c817b04e624e40bd84c910c211142a1430589ae0de458a430189b2127c200850c85eb00b42e58bb885d7175c1d14045894e01120fec29b03f90aae17586168097135c250865503e2109422c82690a1e18a4240810d00961a5c1558c3e85db12b44b542eb87fe2ec2174c4f516f50aee2b184110c2d0ade44485dd15f90ad62af800482330a34123811885670b544b18654855b145c314886d04aa194a0a5c14b02f90476114811d167d00760ad801d15390a9625c8b3511910a8e57788e48543139c088850e808b0114582401d8c46189c00e429f957a0872144c40d0fd509d63128832844f17ac2de40df800e23b2067c5e51351003e067800e81ab0354007407180e2003a03ac075001d01ce039800e80ab0154007403f807e003a005c00b01bd083e3e787d50f9a255c3df418980b62c12097c79d143a19b206dc275000e1e7409780db0b762af42cd820f0ca62bcc163877b180e0622107c5af0f2e0bdc54288ff10de089a097c0070b6e036c097828901b6166c10742898f0e1fcc47f863518e904be2db85af01b6166c097879b000e0a243c487810ba6180433585090ca10a260038ad90eea1db446f84e5150a089a097c7eb0f062b643b740db84ea036c55e859b0ca6034c163859b160604bc47d827d958606f401e42758b6e1e6a06dcabd01a6036c11281070925036e55e80d310b216ec2db8cc501b6003c35281050569036e66283b1093203ec06d802f074a003a0e4c41d10d101ee0828939097e01ec0fa81c88487114426b824318dd017e0f5805e84db25a435d426981da03d42874243800e1f3a11fc03701ad08f611482df10322772114c661099225c2019c031006617820fec081026d05fe081820104d60b9a0afcc19127217344e040ad8452067204dc5f714ad002605680090ac21a3404d815f0b8e1ed2056c09b0d1a171c0af80090aee15e405687b30f3e1d3c28b8d3b129d057e00485770f16057c3c88829015a1e4a04dc62f001215dc3c580ad0f261e3c00485610f2a00242bc815f06ba145c45a875312321d1a004c5b10d1a197432f81fd005a131c1e8861701362ef4315800902aa1744346865d0c5e130c4de867281371a34083817f01360b9a0fec68d0cba197c083802f183a07f434686190ba218ac0aa862f02be26f43398bbc82bf18b4346815f004902b62e0856b0d1a02b20c1c56d0b8501e62db8a0300f2060a03ec07d148508ee0068568838704bc06e41838306198a04ec1c30b6e2cfc4278847020e027203bc077001d08be2e685c8840f01a414c85a1045e10ec4478627040d08be0348299163e14ac060826501ea2b1a093c5930b320f341da409b8c5e0a74265800901361d8a06bc2c3057a049c185409b8f1a0a743c8878f048e0aa414e849b045e132c34480d7137a196c32c80091192207c03583250f3a2a4423f80bf073e0ee465e8225103a2c6c3c980970662026a117c23b045e18bc11e88cb0f1d08f611d822f0c5e0a84316878f0f1623443ca423b853a08bc31780d704760a843168d3484771ebc4128736813718a45488313018e1b4c37e809b08e108be315829d1489089e27387f6844b076c16142238a3a279a10fc3470779087629f853d02f6219210bc65118161f22104c3c70b21081e07a830e840b1ee425387d08407001c3df41ff8f3a07ee003879083f315d43214041980e01020f5c66b043219ba0efc575110d073e2db80ad8cba14f41ea8896801302b40044021888e112c1eb84ce80130b7433080090042053625f829c80130b7433081c3001225c40148b2080430b7432f866107b2070c59181f9127200bc0108105029a27920e4c2dd039102b605681df0f2107266108b58815b0b74344879d0d1a1e5c0e784bf111a07240568806839312fc44681c90106201a0efc6890f3a136c344879d0d1a075e368866a839f0a743c68791093a) (q (ReplayFast.packedGroup 6 0x3dc5da401b8936130410b40058aba221c2d7855d17e211b42358347110e001414f8083089e1a9463d400d868e1574443810903760fbc41340058aba2fc4236801b068e0df42a0814b13c21bdc006855d17e211ac1a38887000a06cc2ab836d024d06ce2f988270aaa0e5a0d8c44708960d0c68541a9854206ca0d3c65301062ada0cec9210a1a194432a8a4b077e303a09dc2f3089604ec226419b82ee151209dc3d509a203ec41840ad83360674056822b136903961d08114818f276c18b8bd68087010c07280c681fb03f409d418194762b2a031c063101d05f62638939097e07441a240dd852e246a03ec57b08260e7200cc019053601f40fe40d18f921f043e280d1182e080a01dc5d90ff500de01d803701b905c626a8495137905b638281e282af009c37f410182020e820a7c6591782201a0a6c2430f89040636587fa81e7020414d817904e1037e0bc85750a89036e29b854281732f9466840938f8e08e426b80070fa100463128291022e09d4136400980121e6c0088791012602944fb862b0c5e26f405c879c812727dc008873501262c543c840b98942109400b81b280130024315862f002226f40eb879c8153089c3e1402b834e06a40f381d4804b074c010cb4b01ad0046317862d004a004423580b90c561e740108009005500863168025002202a4315879d0ab618b4317862b004a0044054879d0f1e010447f8777124e0082015c6450c5a009401581e0817312f4439404183fe1e3a008c0110c5e18b401280db0c0a0104603810113120d3c1d5802f0172020c0b980f30346043c64540b98c5e18b4012801101b601046038989069e0eac080860502da00bc315817d1a361bec06981c31551010600880db0c0a18ac0bb817b03ea05c4100881102ae346a008c62f0c5a00943158011008217a41b980df005a16d420a814d069e32f42cb8d1d0eee14dc0a781f703e6060400f8a2d017209cc3778713037106062bc86210c7e06fa0a6c011008230542e8862b0f3a163c0a680d9123a0b120a6c0410ba218ac372879c81bf00440208c150c5a0094315879d180e14841d5858f03ba00bc0d88c5b15a10106008862f0c5a009401080df180e05341a784910b2201040e389a6829b004406f8c570c5a0094603862b0f3a00843bb82f714d207742d6807f10be1d0206fc5b50e12164c5f081f30c3a18ec30d40218c5a00940c0836f0e4a315c069849704fa040c0ee4011802218b4315855b0f3900463168025001212fc008863d0e2a29a406f84970b7e0082015c2e1029a00aa0f0c80d005d0776227844b08d629a20e3c00d166505b619b817702da043c247802f1a1233420d9c1eb124206ca0a3c00d17f1050e2318a148283233404a81c90cde07ac13d8a8081e7068c66840cb86060af415f80cb01aa201c410859081ab076c0e980d501960ea401740e98972271a05ec46301790326171844f06922ad413940b5801e00ba037c8390b21017619c844680af19ec02b822f0b6e14f429b8329079232cc49c81aa80af1bb41c5404f950608ca023cb090a1d001606d8005110d00ae069827c802308f44974001838e1e740008011059a2b6432a81ef078a12dc17b8a41028227fc56c82cd0caa0f1400881ef0d42092402b81dd0c52004456c81ef059a19541e286b30dd61a7c36a824910f2013c064803102260782008c249059a098c0008ad90caa0f1407980110a4627ec166892d051a00ac1248a53038e0bdc3f8401184920b34131865501e624b40088431008e01bc166865515b20f140e382490d861b24367869f153e079452987df05620bec23e80c88023092416682630caa03cc56c83c5125a00ac3148011053201743ed8acb1651004612482cd04c624b40158253002233dc3ed4011859a19540798ad9078a092454f8a9d0d3e1acc36a86c90dd60c3c43c84a7041d000601582cd04922b6432a8a71078a0004217801108f612b405a892d04c61a7c35986c90dd60c3c14c89b6816b004416681c714e2195456c83c5095a1acc375821108fa1b8412482530c5202d40a14011838e094c00880b5834228b2008c011028e2b642ce82cd0caa29c407440118552094c01581c715b2166c2ce82cd0caa000421783c514e209243e887db195e0ad429f8153125a098c079869f0d661b24375828a800300ac00081c70f72004435e86cf14ca1fc410282cd0caa2b64124873904be098c2188063041e18a405a82ae800308140e38ad90b3a29c41668655028e00043de873901d3097c07487290422050457f86e884bf2b642ce82cd0caa0f1453882490d3e1acc02b86d50dc21bac31481670422013c14e4001828e2b642ce82cd0caa0f14538824914ca004435986cf0d7a1b84108820f04be0a5c0b38001053b050469f420f94ca0b3432a8ad9049210c403186290192044c1074147859a071c32a8ad9078a29c41248253125a098c14c80f30d3e1acc36a86c90dd60c3c21880630c52083c65380b585f20bec0a380b4841f290444a820f028d0816166802b038e195456c83c514e2092423d8b07095a08143de869f0d661a8436486eb0e720774496826305320c3a0eec2cd0caa12b456c83c50492077414e41e183c22902108c2cd04920abc394821103c10a7602b8628844f145c3e041dd88fa27b40a08728838f001c166864d06261952015c62b0055) (ReplayFast.packedGroup 6 0x104143836b012e0d443ce878f120207ea04bc36d00e20da43bc8041050e0dac00c80a505ca1e4c3ce878f0f161ddc0fd8c45012e025413b80b5084a1e5c514869b138a224a1b6c07106d21de4143835106d70b7455c43699872084a1b2c11b16f106ee19c81ba86c70a3413343618502165a04cc7ff0d762f7c3668098869f0a142c8434d80021dda1a2c281100506660cc85de8077176c01d433796e2259c01d866a864317cc19042d186621642011c2d100450cd62c8836f06630a04017432f81b2305411c41e9881a22c430385db11e212dc25a86ad03d2194a196c95903f506a626d84a103510ca61408266864f17445fe43238ba6152c31488df0842107421183e909ce063a190c28d0b210b6606982cc84d3109459881eb05d20d945188704846709a40f886a0845715d411540fb858a0b2a062c0c50682119c0628b6107aa0b6466080fb02e608ca18fc26f04e605e411743179832197c14b8c1c86270d0429e430f858a3342181c2c505990bee231834714b20c8c4ca82e3064e00b416c419d89b60672145c291051600f217cc46d10e5063e1b187030e0e1a640c786a285eb14f42a185750ded0bce04a8698846f2f7401e41938a3a064a008c0970021031e26b80c6809f013c11b405f89c2017a11ccba104710b6623d84d0801711ec00542d788f60ed2167c47b0a010b3624b87908597124c3c842c590a21e420d1c1a30f210aee2448790856b12f43c842b189821e42157c4c50f210a9e2468790853b123c3c840cd819a1e42069c0d30f21036606c8790853312fc3c8429789861e42148c4fb0f210a361d88790851713dc3c8428587661e42140c3ab0f21031e24e80c681ab0a3406a4175894e05d209dc683027500e62b7803881930b8c064427d805a0b6213dc5ed057509d62638a9484e316ec2e4426d800e1e72135c8d7112612dc25a8a7103d6044451c426789221e42131c4990f2108ce36282328013002464f425180121c5a122c0090489090e00488e6845f0024153421380121e620f2c0090d21075e00487e883730024347416980121fba0acc00908ed04ee00487c6826f00243dc40bb801218da049c0090b0d01be00487da80631e04440877e803f012c4ac4007801200c4003801f0fde01bc2cd8009136e1942037c031003e18cc2f38213012500c62d888c30d162e0c01881e50bce041c69040318b621a2c2f3865f00de2ad200fc01f000e17f43c9879b062600c431887950012145c00387910cce1c4412386550ca20b5416985a70d2e1a84314872313da06444aa888107d625a42f14031803e1e4c01880070f220aa43cd83130c6601044ac892101761952096c5a7009502ee2d38c0e806317f400f87a50f26145c3bb80070f22199c12786290f26145c3bb824f016a1144189879b085610b4127865505a20b3c4ac85a70d2e204c35a87230d2a06444aa888107d6178c629803112d20a141498098816b1be43c74071801222943cc401f84a2090c0ec85e70b5e164400f8303007a0fbc33c8c4c803f0024128812d0486179c2d78ba10b2202d43198071139a150c2b6856f003e02ec15f826716a20b6c13583cb026e075c239407184a204b40f282430bce16bc5d08591016a18cc003879119b20f240dc82bf00e20b1c668808b02761954117413b84a2079431980070f222c540b4412d84a2079431985e70b5e16441cf80070f22199c09d8159025a083e020847e8277002412185e70b5e09445d08591016a079431980071216082423b8679041e0afc09d83c916a1097e486878e84a3179c2d785910486001c128856d0a7e0cbc4e642518bce16bc2c886330c622f841cf8243189a1a2c02080070f22094423f84250f1d0946003879102d21094250871a8127002400387910f8e109404987ef136e11fa121c5af19d108e62c980b50b2108ce0388cd0845f2c543e4422b88da2fc2113ca1f114d087e3c789030e69085e286840d0f15084624e878c841f111c4cb83d907961642105c3fd0079027e5a8809e80bb24e402e41c38386112a064c44f01920d2429d81aa83af26d444585af0362075c2c842098b5e164c48582078b222f8462641bf8ffa09340df420592f215bc17a420388da28520ffc6230a5107f60408ca283e7082c19a41ef8cc6079e15e81d3127107962f3868b0b62230c60e82e1107226a20f1c24d08e100ce27380330cd507560ad858303a907864b387fa83bb15342a8851d06c505961988517081a21145c6816102c6056c0b2837f040e280435341d7816a0afa076c2d30b4a0cb2023c5d50595008e0f886f30e1e1c6416b802301e203b42d5843d0662011a0eac0170ca2194c25b81ed014d071e54f81610d2e03045658c5083632d441a4854304d6113a02ec05d0361066e2ba819a83870c8403a41bf885218a20dccb0b063d03561238ad6816b07640e980d5007a0e9c1d780b483670f4c10441ad8102194c1638ca28297145c15b82a2803311b400c8352824f2e5c128827e821303c437a40f78d3a1b6a00dc51f08e1003604b828102362332002c55d110e166c6208005043e16dc55e800d1a122ed407b82f10c62006a07bc00d0aba221c0028abd0b7216dc620859b0c6203da006c55d110e16bc1a381bb0b16003207bc0f7043e34245da801b168e0552006c0050aba0d1c2a0836b001a06b42ab40f781f6)))) (q (q (ReplayFast.packedGroup 6 0x145c13f89cf12ca2ea4606405380160014006800900ea1e343c987630f2a091c02982fd05fe145c5d4801d15e218a2029c5b10cda19bc2e884d5069e2e8407d82af0669002e002800d00ea17f42a3805302aa18d4005405380ea16c42f2859105020d3c1978b1d17420cd460e82bf10e20abc07d400d80ea001400680530f1a05543c987770f2a145c127897d0cde18a427284e109ce10842118c0d01320a4c5d940538b620cbc16e888d05860abc14b8b0a801b01d42d885e506422b241a7859305022ad40d582af05760a9c006833503a207d40e6830704e600f4039805301fa04c204ac4af0381010e20f843900862a42044cc0d086901ee14b832880eb084c0f2879d000a01ec2db809d109e197408380890ba21d8c48480750eee0b9c0468201024502262db865d109e041c2c9859103ee0c2203dc08903ca1e74002878d0f2e1e4c50e8795101201ec3b1816510fe145c3368279064502260f2879d000a022404e81cf0aba157c51680950ba2242403a8776812b16dc2c985910dee32cc50140898c6a1e74002878d0f2601043c7807f883a24ec0a0407b967e0abc14b8bf280eb306418b82af10c1017620f84a91045002e08f80090dca21bc3c6800b0f1d015614083da8053107c252400d900e0b42005c00d12d2229a002c2130052002c004876300aa0d1c2db8a0303be0bd40a9874b0b2617440028795022e21743c7805b0285015602a81fb0f1601743ca890d0109017631880558f3a015436c80550eee1e740058763001202341248029053201742e0856f0cc60b1c12e81530cf5017601481e50ec90156014815f03ca17043ce800b00ea242442d85d105e226d40f78c1d06920812018c24b03c500a63c980310016015401481fb023e1e5428b86330169015601486330f1e1e4c01480310016015402e81fb162a109422b81fb084a0ddc03d86290a2e2b7c04a846d0632212c044407b848e1d8a02ec00b00aa00a45a0876303f6053426b84dd09b21f041bb81fb0c621f0c0548247044618a4216818f06850156005802916821d8c0fd87930f1e1e2c0208797084a2c541ab889301de2a74086878f043e029404a80f7026900c631880298f3a00a436c803100522b42018c05d00f60a6452c833908c6112c01482750c6a0b2c64e8055099e033409281d1023a11845fe817f06aa17440a88185100200c203dc02906a100d614281ba80531e7403a805d006a09d460e84630016216c17881e700f600a201ac03500e9000e0018315090d00d6005885b121208643b187930f1e10944b08365153a21a401a8727047a07942fe85e10a2e06fa03dc46d05f2112c60e807f023901d614c823d03ca16c433180f9183901763ce805d00f61b6202ec00b00f601d414c805d09aa032203dc79d042608f40f285b100f601d404b846709b608f433585d1174219bc0e182f10cb6079a04bc00b047a07942d885fd00f6193404b866f0cd6226c17885d103de0b1c60e865b076e03fc01f80090ec61e4c39a8133048e23ac52d8163064a1a5c4f48acb0a59025e26d807b80ea002c14c805d05220a2c14c823d03b2079413b85b10502307a02ec05d0596099c233813d061901d63ce807b00ea094203dc29900ea02fc0058b830b62198c163809705ce24c40fb820100f6113c223805b02b202c405988170c1207145168bd50ec200241324075817e01d414c8939019e1eb43e5890d032e1f9a067c29912720b7c42d82f103cd01d605f800b0b62198c60e82e101f20b3c08187ad0f9605f448684250fce17940678ba101fe1d145348075089d040e07c885b12120bc42e889b501fe040c225844f02b229a41e783f7019e076415c837119a20ff411b4103936a01d40ac80fd027a2e2c5478447026229a41e783f7019e07641b8820a81f30a0419782cc817f1e740f280bf053224e4264822903ee0c9c48440bf817e0794114865d100e040c07c844f14d205c46a240c982aa19ba05fc1e50479025e08180f90123113c53482cc811308f417c814f183d01ee534859680bb29ac1334029889604f4014810305be2eac02e4029828a0894014805c8017025c0058ab5098e02fc044807b188a2c040fd80a5076e0b743bb878f0f161e5c02084251226103434d8893049e02441ac8367139625a451e40bf80f60b5c0fd407b80160b741b6800b156a0b740aa84c70502099c26a866f0f39002e005807b010211b413980c902ba126c49c816f089a0ce431981fb01171e3c58a808b19a202fc44840c980f607f404080c904e6275411f828706d60a62171c73312061df203dc15d053201ec16bc633043d01ee03d815d828a020c331859b02ba113c192827302a614cc3c9423f85e22d640aa419f884a216c2758ae6823b04740f28660823b21d433140a18196026c0cf400b801618cc1b4400b814224e408e84c709920a640f282e301020db44b781d304fa08fc633800b05ae09da171c0a100f704740f282e3053201ec1b6c15506d7216c3ce43698142311424d87970082085a1a1c7ff110105f626b84db0f950286143817d160209140ae86630b360a1c58081fb064a18c405082e58f461f0448687d6850f198c08e85b103c909460aa885a81130204044417d828a020c225863302b101ee2d8817d023a196c49c8857048601ec1284277982a3022044c3430111025e03883690ef2) (q (ReplayFast.packedGroup 6 0x10345c080510ca222f425a86ac80771d8c0118079005206842ce88f1096a12dc53886b310261bc402786070a120cda014c0790006008c3b18015011a29c401d87550efe25b456d80350f46103411880510ca212d4014881480a3166c2d18056806b00d402881eb0cde226c17882c5057e0b1c32a8653096a166c02bc815021600c201dc763004601e45388015085e1674503865305aa1a8440986fd00ae01ac0f488b1038e00ec273826a80af005421783770c6a0182014c40d09ce144a001c0230ec6000c1768a710066204c25084db1212256401d85ff0a21000e00280230ec61f744848c2309b6176c01481a100061eac46b88930946127c08886b70272015a001c0050a8e0ddc31a87c910d6000a014c00509b617f42a38a2d0eba01bc3d588d70512224c251811106ce00a40b6406f800a151c1bb89df0007216c26d84250006244a019c5a309561942014c4eb06ae10945988b17153a0d9458d82f30075008e014879300461e5a018c32106bd008e002803300461d8c00a856500f206e403785e500ba166c31a878b140e00c43c7405d80ba185a037c6350002062c037859b12e6194c15882d901a60b1c65d406f806a179413d833504722e8415882cb1a12043c66840338f261e5c00287630a8e06e403c806f0ca2194c25a84b705a61d2c34b8161041a2b3c3918acb0066030451c406f8b3617942c9859100ce158c5f08bda80cf164c033861904360902035c399128900c6329865101ea2a7c34b86a109c20d5c01881d50a5e060413040618ca6194407a8a9f00c21d440b08a0b02ae2512030c6530ca203d454f80610a6614b40ad82550c46146450382e9014d018607a83c10d42138437e8a1303e5008e011802984da1fb2011c005004600a43cb8565037225642cd85e5055501765f08590809b1f14021c42509d62cc443482e903d6229a011c0050ec603542a384db11fe277c42d84db084a244c01188690007000c13440298ec600a43ef8043000a25643ee4043800a1f742cd87d90bca16441cf82ed0a8e128426d8909035e216c24181eb13f6044c18088a680531e740148959000a00a43b1875d144a18e429986230c4a0c9406e805b0a8e005426d811911760f9a014c76300f2151c3a580d50b520bb42d386b30de208d4350881302c206944758119030e193c3fd89ed09de0f9a00ec8f10b3a194c07a8b7103d212d44b38029003a07b432589448053204c37a86e3049e0bdc5d98ad7024e0652011c425162e2cc417484f30432229a00ac005002a01bc0b4802303ae16745798136803b1fec01d86c1151900560028023005200743dd833303f6128400a401d800a008c014801d0fba31f43b587d90fae03b4532881f0caa018412b86a1008e07ec0214047883e0132021c0050fb21f743288813008e1c0c3ef80b70542215456d8815042a2a0c4fa81dc803b008c00e80090085007601180890052002400287eb003a07ec03d4029800a00a43dd87b30ece008c3db88f1096a128425b81fb0f7a2a7c56d881301aa0782014c02300521dac00287dd18fa1f645328a7100c2017431887de80bb2b6c1508b71102900a600480290046010e02180888053002400280230fd6022400e81fb00fd007600e841f093a276402e802906ba207c21b806b052a0cac4948aa108e20b24369870b01c90226002877313061dba03dc005051e1fcc3f28b870cda0fcc335851702360fa4044402380121e343c98023008601e6002879a80872a7c03c804300f501e6312862700f1010e311851b008501fe31a80050fe631d403f87c8808714640748042804700143b98af3000a1dcc25880070eea287c32a876b0b520a842fe805f0ed218d43b68b9505461adc0114079803a18a454f8a6500f102560698973065d021628b82b702320a8a03dc01d153e299448f869713e618a403cc24d158e096429840758f1e107415281c905d2204c06a87fa80c7099c14280fa80af103412388b10c0e25a45c986ac80a70a2c01e40518c6a31ca01fc73b12061f0201ec3630596036401e40178ede2cec3f0400b883e25d2002c005007e002c3b1878d002e07ec2918085048e031c589404d8446006c314404380c607fc130403f801618cc00581fb0086107c00b85b7007e127421b832501b60e7c107403f801607ec021841f002e16dc12982a905ba22345a680a1019601e424d809b007a05cc21c8591075e0e9c01f805b073e00bc18f80e1014a01b436186cf0229005e3c9800b0c66010c005800703f61e5c4ec804d06ba107c10f80410f1e014c052850f002e1e54075805106cd014e318800a809b010c005849d03f5010e002878c801b127426d841f05420f9c04a843708fe07ac54983110201002e3ce800d001601d42fe80050f1a08443b1841f09b6207c12388ff054218a402183e70a3e1474380400d8f3a002c002800d0f1a08443bb841f05ba2ba2006c00b19ca216a005c00500ea002c03d800d0b621ddc516856f1266159c33d853d030605dc19d80390346014c26a88ff0f3900362d8809d00ae15b44cd8281196606ac026800c80f701d42d8807b00ea16c419780970132324c4384099983a0b040e9800d0cc5025e2d8832f183a0bbc029400b8016084a03dc29701f1014e03d82cb001b0abc017400b8f3a001400680090016014c0aa811f0f1a1e4c3b187770f2a) (ReplayFast.packedGroup 6 0x5e00280190096005c00e807d012601fc25089590caa166c1638313017a022a00bc0050096007400482a9094201ec4ac8891002e195426b842501ce1b540f8847f07761a7a025c1fb0175006603f8005003a002405f80570136006405880670b36023402f804b05020ad402a833d06050016002804f00c3128400482a912b21e3432a841f03e210e421b80f10786028a027c009009e018405680a7003a07ec3ce8005135a1354031849b0caa19440f8878d003a195400482a9143a1d2c3ca8797116e06d41c780a280c30014027800900c202ac03480c101720b1c04e86530b36150c659833f16aa01ca002c04f003a02fc03f807d000a295404982b1093619442cd80b4809f18cc00e825b0f390076003804e8007000c00e4001863e0002002c0050001032e207800081932e7c00040c790ee0002055c0ab000103160fe8000818706c400040c183f2000205fc0f3000102f65b780008173227400040198032000205bc29f000101ce0398000816b0874000406580ca0002059c5590001027e04f800081632e9c00040a984fa0002053c73d0001028e00186f48143215c000409d974a000204dcca3000102666648000812f090c000408f97fe0002046cb510001022655c800081072d4c00040818106000203fc081000101de137800080db000c036407585b60002037c17b000101a60bc800080cf05ac00040618536000202bc1ad0001010602b809508f20104010828b0b1e098a027c0790f3a013c05281a880b30004040846d06a6113415882b5067200bc664816f058a09f2028c79d009f00240278001012a0142027c009012a013c16181bd057e0bc4438830b0cda098c09585d1050a1634024833480a3076c1128b510b660d82027c00100120b1c5a886550b66126c07c404d80de1e72025c00107a20f3c122404980ee0002020c5910b26019c140828d00b2313201fc0010abe05e40d3829e807716740304039809a1fb200dc9590b3a00fa004c0090c620fc431a80098072002400d803b00a100e600481fb003600e431984a10e6a1e3c3c68305118900e601c800903f612840248797042e18cc020404980d2000400481fb0942006c01c895910a6166c0f880df05f60b8c53d80330b460d744098049084a135c4898891009611fc56f83150a3e030a024cc53027500ce0a687c511ee1cfa00dc079000200e4004807500d2006c0498795006608ec630859b04e22fe429e83c9009d00ce00081fb000a097c3c5401b807201a400481fb00fa1e5463087970942214c01986330f1e0104448801f0466012428e801a80fb00040408202808b01143db40698072002403481fa80eb000401c800903f601a40bc80f318c2166c2a1832514c21e32034c4a10c15017e172805f00d2305c3f04069921a01ea02fcc170f4d00e6003800980f200240aa812e80131e74004803900ae3184372859b0ba2017c103859280bf002401c80570dca1744630859b0ada019c0008877001100e63ce815500ae002401c866c809f32cc0a3834a8023000c008402b831a00aa023c003160e04245824009801201e2008c4a1033900263ca87930eee1e74116804e8007094c000c2130ec601e40008797001201d43ce863100050026000879703f601fc3ce40038426002403e876303f6000403c87950f2e091c01982b314e21a8400180470f19000e03e863300fa1d8c03c80010f2e00243ca8a71048e0acc0fd82230066000c291878f084a01a4008878b0e96017c115873480fb01e4000879d0ec61e5c53889ad12da139c5b8807c80eb29c41768b71023201d203fcb71023229c44b6807d95b61fec53e881280eb308c01988148023063408b86290baa0044141406983261be202fc24700bd00ee0fd89030c6600ea02fc6b30d42204c370805f02ce0304238405f83222554141808f05d5011e253881f008d016e15a8349050206cc1ed400180120002027ca7b12ca052a000c0070002084a006c05f0f1d00063ce8001001a01e431a876312da1e34258831d00e90006136807900fe003431a807d0ec600040c5400f8942136c33581eb0542089a006c79d001e013c3c6807900fe148c57987630962195416381f114ca017c3c785fd001a27ec04a83bf07860894286843d09aa016c03482630e6a0a141ad404f8ec6013c29a8078809f013c000877a801f1e740078a2d0eee01fc03ec057041217442f5866b0cda135426d82f1007a00a404a8b4680bb0ac4017400f801e02ea01cc5d10411003e3b1807900fe015c1a6808900fa0d241a0856f0b5e017401c8933182a003c68480b8811315bc4e6407d8ade0d1c2318a5d017a17140cd8545005e01f40db80a2810b0ac415a802e80ff000c1094005800a031203dc00501a101be002855a80d700141994061800a0e0202bc005037101460028742809f00143dd403b800a1f2201ac00509a5008e00285ce802f2c5444c80e31121000e3c980050006008c0fd80170fca128447880070fc1005e002879b000600d4011876303f60bb428b81290002281c35086b30dd6005c31389ed02b606444aa827f029208640e54035800e008e00187950f3a1d8c00280230f3500a615a85b301f1008e28b8129048e0acc0424017802e1674156401589e20bfc33740038c621e740118763002a000c03c8029034200ec0008a7112da1dfc56d80350f46))) (q (ReplayFast.packedGroup 5 0xaf40698b0a800f02ec0038003000a00240078b07058e0624000400f8b5e11e406380950082014c145826307960232005c02d00de020a003c0bb000616bc06385fd000a00243ce87950e961cd43c6890b00761e2c5498013002a25f4015400380f2000c31880068007002c001800f003e1ecc60b87b6801f003c00280070006002c008822f002e194424d80050036002400282cb007a099c0438b1d0502023c0114017801e00140058003045e001c004859b002e2c7406c80310caa0b1c06b8977044a074c031807704c60414198400f802200740048007001e000c00280110032194424d80630037135464a40198012001c007800b0006005c06c80310caa0b1c4bb82bf00c6098c0958281050a012401a400f80ce0662001c003000e18d400580070a8e001400d803880070024003800f0006194c1638009000a08bc04b89d5027e00842cc8281013d000e00381a1001610bc2a3879d000a01c43c980030f2d003e2cd8017163a036400782b505620234012802e801f00f41668871050202ca005c0370016001c2fe8547001e09b2005c009001600a2008c635000f0014003801103f618cc00d8032800f001c008c04d006e17f40048011008a00a400c80090942194432a878f058e067c3ef8517025900a60148095011a010c1614045801200ec25080110012194432a859b058e2d2c06b804393aa025a01dc029012a02340de82c300a6074c02e4011807607ec00f80110f1900ee01d801100d62bcc12d82208077004401bc06100a1007e2538651083e129c00482a90caa10dc0f883c3008d004600f8011065a02ea00fc633002219442508653058e126c0048053037a076409f859901960a740314011802216743c94011802207ec00387e10fb2169c28b8633003e1f12013c00500e10076002879d0e6a0c6c3c740198f86010c3f34011803200443ce40198f2e002e0048005014200a404a808d005e0afc04082b10241001603c800512b2006400280370016128400e80a5004d0016002863503f61e7400c800d801a1e3201bc635000900c601d8c7c803300644ac801d00320014318879d12122ec42ff8796803301fc0048019006e113c01883490a76026201bc2b505620264037802e806301fc225844f01860d0404480bd015e0c3a00cc019001201640fd807f000a18d401880d9002e194c32882c70936032422789d514d2035c01b8266806302a404280908033001400480c5058e023402b86550936128400b828101b20b3200bc59b0061001600e80a5000a005c00c84a100162564013c0450caa168c2d2878d014a10e407880270d421c34363817500d900660fd80050175) (q (ReplayFast.packedGroup 2 0x4319800103f6001410f400180f2009c3ce8003000e000431a801c800318d40068009000a003c117800b002201d4040800080232af405b802f0aa6016a007c03f0b360192003c79d001e001c26d89ac801f001c0018009135a1354008800f05e204ba008c2810b720d145aa8263074a0b12007c08d057e) (ReplayFast.packedGroup 0 0x426))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442831 : (runProg 6 (evenMask 217) (s2442831,get4 s2442831 0) p2442831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2442831 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1100 70),(R u48 Z2013 48),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z463,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R Z2299 u61 61) u173 173),(R u123 Z3255 123)⟩,⟨(R u70 Z674 70),Z1575,(R Z2429 u112 112),Z3642⟩,⟨(R Z895 u66 66),Z1828,Z2695,Z4084⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1146 71),(R u57 Z2072 57),Z2911⟩,⟨(R (R Z525 u67 67) u91 91),Z1421,(R u48 Z2332 48),Z3327⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),(R Z2511 u53 53),Z3817⟩,⟨Z951,(R (R Z1875 u5 5) u53 53),Z2766,Z4103⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1210 u72 72) u96 96),Z2156,(R u123 Z3086 123)⟩,⟨Z586,(R Z1478 u125 125),Z2362,Z3390⟩,⟨(R u1 Z798 1),Z1727,(R (R Z2591 u113 113) u122 122),Z4029⟩,⟨Z1001,(R u6 Z1923 6),Z2790,Z4125⟩⟩,⟨⟨Z428,(R (R Z1293 u58 58) u154 154),(R Z2218 u105 105),(R (R Z3207 u122 122) u125 125)⟩,⟨Z633,Z1517,(R u48 Z2388 48),Z3495⟩,⟨Z860,Z1763,Z2678,Z4049⟩,⟨(R u6 Z1063 6),(R u7 Z1968 7),(R Z2829 u53 53),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1110,Z2023,Z2890⟩,⟨(R Z472 u66 66),(R u27 Z1377 27),Z2304,Z3291⟩,⟨Z682,(R (R Z1583 u91 91) u96 96),(R u48 Z2437 48),Z3663⟩,⟨Z902,Z1838,Z2699,Z4089⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1153 71),(R u57 Z2080 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z538,Z1428,Z2336,Z3353⟩,⟨(R u71 Z727 71),Z1698,Z2551,Z3854⟩,⟨(R (R Z976 u52 52) u148 148),(R u117 Z1884 117),Z2771,Z4110⟩⟩,⟨⟨(R u1 Z379 1),(R u57 Z1223 57),(R Z2165 u105 105),Z3097⟩,⟨(R Z602 u5 5),Z1486,Z2374,Z3417⟩,⟨(R Z814 u145 145),Z1736,Z2606,Z4034⟩,⟨(R (R Z1027 u5 5) u53 53),(R u70 Z1938 70),Z2794,Z4130⟩⟩,⟨⟨Z437,Z1307,Z2258,Z3231⟩,⟨(R u6 Z642 6),(R Z1529 u96 96),Z2393,Z3521⟩,⟨Z872,Z1774,Z2683,Z4053⟩,⟨(R u6 Z1071 6),(R u7 Z1976 7),(R u117 Z2835 117),Z4162⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1124 7),Z2043,Z2900⟩,⟨Z481,(R u27 Z1384 27),(R (R Z2323 u105 105) u125 125),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u7 Z695 7),(R u1 Z1647 1),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3696⟩,⟨(R u27 Z913 27),Z1842,(R (R u117 (R Z2747 u113 113) 117) u125 125),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z295 7),Z1170,Z2124,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z568,(R (R Z1453 u61 61) u157 157),(R u48 Z2341 48),Z3376⟩,⟨Z735,Z1707,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4016⟩,⟨Z984,(R u117 Z1892 117),(R u117 Z2781 117),Z4114⟩⟩,⟨⟨(R Z391 u137 137),(R u57 (R u27 Z1231 27) 57),Z2170,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z613,Z1491,(R Z2379 u112 112),Z3443⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1744 u66 66),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4038⟩,⟨(R u117 Z1037 117),(R u70 Z1946 70),Z2806,Z4137⟩⟩,⟨⟨Z448,(R (R Z1319 u89 89) u122 122),Z2269,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u6 Z650 6),Z1534,Z2398,Z3550⟩,⟨Z878,(R Z1796 u67 67),Z2687,Z4060⟩,⟨(R u6 Z1077 6),(R u71 Z1994 71),(R u117 Z2843 117),Z4166⟩⟩⟩,⟨⟨⟨Z187,(R u7 Z1130 7),(R (R Z2062 u72 72) u112 112),Z2907⟩,⟨(R Z496 u3 3),Z1391,(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨(R u7 Z704 7),(R u1 Z1659 1),(R u57 Z2496 57),Z3810⟩,⟨Z928,Z1849,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z312 71),Z1190,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052⟩,⟨Z577,Z1462,Z2346,Z3384⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1721,Z2583,Z4022⟩,⟨Z992,(R u6 Z1912 6),(R u117 Z2785 117),Z4120⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1277,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3198⟩,⟨Z622,Z1512,(R u48 Z2384 48),Z3470⟩,⟨Z852,Z1751,Z2674,Z4044⟩,⟨(R u117 Z1045 117),(R u70 Z1951 70),Z2814,Z4149⟩⟩,⟨⟨Z454,(R u27 Z1333 27),(R Z2275 u112 112),(R u123 Z3244 123)⟩,⟨(R u70 Z667 70),Z1549,Z2420,Z3632⟩,⟨Z886,Z1800,Z2691,Z4078⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),(R u117 Z2847 117),(R u70 Z1093 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1102 70),(R u48 Z2016 48),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z466,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R Z2300 u61 61) u173 173),(R u123 Z3256 123)⟩,⟨(R u70 Z676 70),Z1576,(R Z2430 u112 112),Z3644⟩,⟨(R Z896 u66 66),Z1833,Z2696,Z4086⟩⟩,⟨⟨(R u6 Z262 6),(R u71 Z1148 71),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨(R (R Z526 u67 67) u91 91),(R (R Z1423 u91 91) u96 96),(R u48 Z2333 48),Z3328⟩,⟨(R u71 Z721 71),(R (R Z1687 u105 105) u113 113),Z2541,Z3818⟩,⟨(R Z972 u148 148),(R (R Z1876 u5 5) u53 53),Z2767,Z4106⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1213 u72 72) u96 96),Z2158,(R u123 Z3087 123)⟩,⟨Z590,(R (R Z1479 u89 89) u125 125),Z2363,Z3412⟩,⟨(R u1 Z802 1),Z1730,(R (R Z2592 u113 113) u122 122),Z4030⟩,⟨Z1002,(R u6 Z1924 6),Z2791,Z4126⟩⟩,⟨⟨Z431,(R (R Z1294 u58 58) u154 154),Z2251,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z635 6),Z1525,(R u48 Z2389 48),Z3500⟩,⟨Z863,(R Z1768 u3 3),Z2679,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u6 Z1065 6),(R u7 Z1971 7),(R Z2830 u53 53),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1116 7),(R u48 Z2025 48),Z2896⟩,⟨Z474,(R u27 Z1378 27),Z2306,Z3292⟩,⟨Z686,(R (R Z1585 u91 91) u96 96),(R u48 Z2439 48),Z3665⟩,⟨Z905,Z1839,(R u117 Z2729 117),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1155 71),(R u57 Z2081 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R (R Z550 u44 44) u140 140),Z1434,Z2337,Z3372⟩,⟨(R u71 Z729 71),Z1701,Z2560,Z3866⟩,⟨(R (R Z977 u52 52) u148 148),(R u117 Z1886 117),(R Z2776 u53 53),Z4111⟩⟩,⟨⟨(R u1 Z382 1),(R u57 Z1225 57),(R (R Z2166 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨Z609,Z1487,(R Z2376 u112 112),Z3422⟩,⟨(R u65 Z821 65),(R Z1741 u66 66),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R Z1028 u5 5) u53 53),(R u70 Z1940 70),Z2796,Z4131⟩⟩,⟨⟨Z440,Z1312,Z2263,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z644 6),(R Z1530 u96 96),Z2394,Z3524⟩,⟨Z873,Z1775,Z2684,Z4056⟩,⟨(R u6 Z1073 6),(R u7 Z1977 7),(R u117 Z2836 117),Z4163⟩⟩⟩,⟨⟨⟨Z161,(R u7 Z1126 7),Z2049,Z2902⟩,⟨(R u27 Z484 27),(R u27 Z1385 27),(R (R Z2325 u105 105) u125 125),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u7 Z700 7),(R u1 Z1650 1),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3756⟩,⟨(R u27 Z916 27),Z1846,(R (R u117 (R Z2748 u113 113) 117) u125 125),(R (R Z4095 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1184 u8 8) u32 32),Z2126,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z569,(R (R Z1454 u61 61) u157 157),(R u48 Z2342 48),Z3378⟩,⟨(R u48 Z752 48),Z1710,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4018⟩,⟨Z985,(R u117 Z1895 117),(R u117 Z2782 117),Z4116⟩⟩,⟨⟨(R u65 Z396 65),Z1269,Z2185,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z616,Z1499,(R Z2381 u112 112),Z3445⟩,⟨Z845,(R Z1745 u66 66),(R u123 Z2625 123),Z4039⟩,⟨(R u117 Z1039 117),(R u70 Z1947 70),Z2811,Z4138⟩⟩,⟨⟨Z450,(R (R Z1320 u89 89) u122 122),(R Z2270 u112 112),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u6 Z651 6),(R u27 Z1545 27),Z2399,Z3598⟩,⟨Z880,(R Z1797 u67 67),Z2688,Z4061⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),(R u117 Z2844 117),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u71 Z1139 71),(R (R Z2063 u72 72) u112 112),Z2908⟩,⟨Z501,Z1415,Z2329,Z3320⟩,⟨(R u7 Z706 7),(R Z1661 u161 161),(R u57 Z2497 57),Z3811⟩,⟨(R (R Z948 u67 67) u91 91),Z1850,Z2753,(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z313 71),Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 Z3083 123)⟩,⟨Z578,Z1468,Z2348,Z3385⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1722,Z2586,Z4025⟩,⟨Z997,(R u6 Z1915 6),(R u117 Z2786 117),Z4121⟩⟩,⟨⟨Z421,Z1286,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3200⟩,⟨Z625,Z1513,(R u48 Z2385 48),Z3472⟩,⟨Z854,Z1752,Z2675,Z4045⟩,⟨(R u117 Z1048 117),Z1952,Z2815,Z4150⟩⟩,⟨⟨Z457,(R u27 Z1334 27),Z2276,Z3245⟩,⟨(R u70 Z668 70),Z1550,Z2421,Z3633⟩,⟨Z889,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2692,Z4079⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),Z2857,(R u70 Z1095 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1103 70),(R u48 Z2019 48),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z468 u66 66),(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R Z2301 u61 61) u173 173),Z3257⟩,⟨(R u70 Z677 70),(R (R Z1581 u91 91) u96 96),(R Z2431 u112 112),Z3645⟩,⟨Z898,Z1836,Z2697,Z4087⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1150 71),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z527,(R (R Z1424 u91 91) u96 96),Z2334,Z3351⟩,⟨(R u71 Z723 71),Z1693,Z2547,Z3823⟩,⟨(R (R Z973 u52 52) u148 148),Z1879,Z2768,Z4107⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1214 u72 72) u96 96),Z2161,Z3095⟩,⟨Z599,(R (R Z1480 u89 89) u125 125),Z2365,Z3413⟩,⟨(R u1 Z804 1),Z1731,(R Z2593 u122 122),Z4031⟩,⟨Z1003,(R u6 Z1925 6),Z2792,Z4128⟩⟩,⟨⟨Z433,(R (R Z1295 u58 58) u154 154),Z2252,(R Z3210 u122 122)⟩,⟨(R u6 Z638 6),Z1526,(R u48 Z2390 48),Z3517⟩,⟨(R Z866 u2 2),(R Z1769 u3 3),Z2680,Z4051⟩,⟨(R u6 Z1067 6),(R u7 Z1973 7),(R u117 Z2833 117),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1118 7),(R u48 Z2028 48),Z2897⟩,⟨(R u27 Z477 27),(R u27 Z1379 27),Z2311,Z3301⟩,⟨(R u7 Z691 7),(R Z1586 u91 91),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3670⟩,⟨(R u27 Z907 27),Z1840,(R u117 Z2736 117),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1156 71),(R u57 Z2083 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨Z562,(R (R Z1450 u61 61) u157 157),Z2339,Z3373⟩,⟨(R u71 Z730 71),Z1704,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨Z980,Z1889,(R Z2777 u53 53),Z4112⟩⟩,⟨⟨(R u1 Z383 1),(R u57 Z1226 57),(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨Z610,Z1488,(R Z2377 u112 112),Z3425⟩,⟨(R u65 Z824 65),(R Z1742 u66 66),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4036⟩,⟨(R u117 Z1034 117),(R u70 Z1941 70),Z2797,Z4134⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1317 u89 89) u122 122),Z2264,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z647 6),(R Z1531 u96 96),Z2395,Z3545⟩,⟨Z875,Z1778,Z2685,Z4057⟩,⟨(R u6 Z1074 6),(R u7 Z1978 7),Z2838,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u7 Z1127 7),(R (R Z2059 u72 72) u112 112),Z2903⟩,⟨(R u27 Z490 27),Z1389,(R Z2326 u125 125),Z3317⟩,⟨(R u7 Z701 7),(R u1 Z1653 1),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3767⟩,⟨(R Z921 u3 3),Z1847,(R (R u117 Z2750 117) u125 125),(R (R Z4096 u32 32) u96 96)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1187 u8 8) u32 32),Z2135,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z573,Z1456,(R u48 Z2343 48),Z3380⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1715 u2 2),Z2579,(R (R Z4019 u32 32) u96 96)⟩,⟨Z986,(R Z1900 u69 69),(R u117 Z2783 117),Z4117⟩⟩,⟨⟨(R u65 Z399 65),Z1274,Z2188,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z618,Z1500,Z2382,Z3446⟩,⟨Z847,Z1746,(R u123 Z2637 123),Z4041⟩,⟨Z1041,(R u70 Z1949 70),Z2812,Z4139⟩⟩,⟨⟨Z451,(R Z1321 u122 122),(R Z2272 u112 112),(R u123 Z3242 123)⟩,⟨(R u6 Z653 6),(R u27 Z1546 27),Z2401,Z3602⟩,⟨Z882,(R Z1798 u67 67),Z2689,Z4062⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),(R u117 Z2845 117),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1142 71),(R u57 Z2067 57),Z2909⟩,⟨Z504,Z1416,(R u48 Z2330 48),Z3321⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),(R u57 Z2502 57),Z3813⟩,⟨(R (R Z949 u67 67) u91 91),Z1851,Z2764,(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1196,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 Z3084 123)⟩,⟨Z579,(R (R Z1476 u89 89) u125 125),Z2360,Z3386⟩,⟨Z792,Z1724,(R (R Z2588 u113 113) u122 122),Z4026⟩,⟨Z998,(R u6 Z1918 6),(R u117 Z2787 117),Z4122⟩⟩,⟨⟨Z424,(R (R Z1291 u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z627 u69 69),Z1514,(R u48 Z2386 48),Z3488⟩,⟨Z856,Z1754,Z2676,Z4046⟩,⟨(R Z1051 u69 69),(R u7 Z1965 7),Z2823,Z4151⟩⟩,⟨⟨Z459,(R u27 Z1339 27),Z2283,Z3247⟩,⟨(R u70 Z670 70),(R u27 Z1552 27),Z2422,Z3635⟩,⟨(R Z892 u66 66),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2693,Z4080⟩,⟨(R u70 Z1097 70),Z2005,Z2859,(R u70 Z1097 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1105,(R u48 Z2022 48),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z469 u66 66),Z1375,(R (R Z2302 u61 61) u173 173),(R Z3261 u125 125)⟩,⟨(R u70 Z679 70),(R (R Z1582 u91 91) u96 96),(R Z2433 u112 112),Z3651⟩,⟨(R u27 Z900 27),Z1837,Z2698,Z4088⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1152 71),(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨Z528,(R (R Z1426 u91 91) u96 96),Z2335,Z3352⟩,⟨(R u71 Z726 71),Z1695,Z2548,Z3824⟩,⟨(R (R Z975 u52 52) u148 148),(R u117 Z1881 117),Z2770,Z4109⟩⟩,⟨⟨(R u1 Z377 1),(R u57 (R u27 Z1220 27) 57),(R (R Z2164 u105 105) u122 122),Z3096⟩,⟨(R Z601 u5 5),Z1481,Z2372,Z3415⟩,⟨(R u1 Z811 1),Z1733,Z2594,Z4032⟩,⟨Z1004,(R u70 Z1935 70),Z2793,Z4129⟩⟩,⟨⟨Z434,Z1306,Z2253,Z3211⟩,⟨(R u6 Z641 6),(R Z1528 u96 96),(R u48 Z2392 48),Z3519⟩,⟨(R Z868 u2 2),(R Z1772 u3 3),Z2681,Z4052⟩,⟨(R u6 Z1069 6),(R u7 Z1974 7),(R u117 Z2834 117),Z4157⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1120 7),(R Z2034 u8 8),Z2898⟩,⟨(R u27 Z480 27),(R u27 Z1383 27),Z2317,(R (R Z3313 u96 96) u112 112)⟩,⟨(R u7 Z694 7),(R u1 Z1644 1),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3689⟩,⟨Z911,Z1841,(R u117 Z2742 117),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1158,Z2117,(R u123 (R u121 Z3028 121) 123)⟩,⟨Z563,(R (R Z1451 u61 61) u157 157),(R u48 Z2340 48),Z3375⟩,⟨(R u71 Z732 71),Z1705,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4015⟩,⟨Z981,(R u117 Z1890 117),(R u117 Z2780 117),Z4113⟩⟩,⟨⟨(R u1 Z386 1),(R u57 (R u27 Z1229 27) 57),(R (R Z2168 u105 105) u122 122),Z3178⟩,⟨Z612,Z1490,(R Z2378 u112 112),Z3441⟩,⟨(R u65 Z830 65),(R Z1743 u66 66),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4037⟩,⟨Z1035,(R u70 Z1944 70),Z2805,Z4136⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1318 u89 89) u122 122),Z2265,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z648 6),(R Z1533 u96 96),Z2396,Z3546⟩,⟨Z876,(R Z1795 u67 67),Z2686,Z4059⟩,⟨(R u6 Z1076 6),(R u71 Z1988 71),Z2841,Z4165⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u7 Z1129 7),(R (R Z2061 u72 72) u112 112),Z2906⟩,⟨(R u27 Z493 27),Z1390,(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨(R u7 Z703 7),(R u1 Z1656 1),(R u57 Z2490 57),Z3773⟩,⟨Z925,Z1848,(R (R u117 (R Z2751 u113 113) 117) u125 125),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1189 u8 8) u32 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u123 (R Z3050 u91 91) 123)⟩,⟨Z574,Z1457,(R u48 Z2345 48),Z3382⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1716 u2 2),Z2580,Z4021⟩,⟨Z989,Z1905,(R u117 Z2784 117),Z4119⟩⟩,⟨⟨(R u65 Z405 65),Z1275,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z619,(R Z1502 u32 32),(R u48 Z2383 48),Z3469⟩,⟨Z849,Z1748,(R Z2643 u113 113),Z4042⟩,⟨(R u117 Z1043 117),(R u70 Z1950 70),Z2813,Z4147⟩⟩,⟨⟨Z453,(R u27 Z1325 27),(R Z2274 u112 112),(R u123 Z3243 123)⟩,⟨(R u70 Z664 70),(R u27 Z1547 27),Z2419,Z3613⟩,⟨Z884,Z1799,Z2690,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R u117 Z2846 117),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u71 Z1144 71),(R u57 Z2070 57),Z2910⟩,⟨Z513,Z1417,(R u48 Z2331 48),Z3323⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),(R u57 Z2503 57),Z3816⟩,⟨(R (R Z950 u67 67) u91 91),Z1852,Z2765,Z4102⟩⟩,⟨⟨Z368,Z1202,Z2154,(R u123 Z3085 123)⟩,⟨Z580,(R (R Z1477 u89 89) u125 125),Z2361,Z3388⟩,⟨(R u1 Z795 1),Z1725,(R (R Z2589 u113 113) u122 122),Z4028⟩,⟨Z999,(R u6 Z1921 6),(R u117 Z2788 117),Z4123⟩⟩,⟨⟨Z425,(R (R Z1292 u58 58) u154 154),(R u123 Z2202 123),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z628 u69 69),Z1516,(R u48 Z2387 48),Z3491⟩,⟨Z858,Z1760,Z2677,Z4047⟩,⟨Z1057,(R u7 Z1967 7),Z2824,Z4152⟩⟩,⟨⟨Z460,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R Z2297 u61 61) u173 173),(R u123 Z3254 123)⟩,⟨(R u70 Z673 70),(R u27 Z1553 27),Z2424,Z3641⟩,⟨(R Z894 u66 66),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2694,Z4083⟩,⟨(R u70 Z1099 70),Z2011,Z2862,(R u70 Z1099 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442831 ok2442831)
