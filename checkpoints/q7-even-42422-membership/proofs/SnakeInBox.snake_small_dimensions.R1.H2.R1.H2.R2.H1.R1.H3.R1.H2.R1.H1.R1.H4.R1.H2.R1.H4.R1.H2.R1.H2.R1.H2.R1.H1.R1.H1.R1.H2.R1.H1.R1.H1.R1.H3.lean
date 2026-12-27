import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s700462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69825498701915) (lf 57349) (lf 57349)) (node (lf 963870386419851398) (lf 2072701) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015240155303) (lf 3277151) (lf 105015240155303) (lf 105015240155303)) (lf 1646665)) (node (node (lf 40133852274697) (lf 7852564517) (lf 40133852274697) (lf 40133852274697)) (node (lf 120956816359564) (lf 1157564759124213952) (lf 120956816359564) (lf 120956816359564)) (node (lf 16443187381) (lf 3244411) (lf 16443187381) (lf 16443187381)) (lf 121509793849541)) (node (node (lf 42334217674757) (lf 59930564993069) (lf 42334217674757) (lf 42334217674757)) (node (lf 99517413499013) (lf 3522847) (lf 99517413499013) (lf 99517413499013)) (lf 12550758555) (lf 123709085524113)) (node (node (lf 6420178585566483398790) (lf 140753663295664) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 58827026571307) (lf 3375425) (lf 58827026571307) (lf 58827026571307)) (lf 4362575929) (lf 5973385289))) (node (node (node (lf 78582687194285503361908741) (lf 105785658228184424664186910) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307280507017) (lf 141304224768245) (lf 119307280507017) (lf 119307280507017)) (node (lf 8781505959783715618958) (lf 3342691) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119310502125705)) (node (node (lf 110511187370117) (lf 6912794663) (lf 110511187370117) (lf 110511187370117)) (node (lf 105014031999119) (lf 3449251) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416639127) (lf 3539327) (lf 12416639127) (lf 12416639127)) (lf 61029271330887)) (node (node (lf 112711552868493) (lf 62129856897103) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540203047) (lf 3309863) (lf 56628540203047) (lf 56628540203047)) (lf 33538661785629) (lf 5973385285)) (node (node (lf 114910844559501) (lf 138554908508340) (lf 114910844559501) (lf 114910844559501)) (node (lf 129204361715851) (lf 3260743) (lf 129204361715851) (lf 129204361715851)) (lf 55531042054213) (lf 1008925627905638552))) (node (node (node (lf 4764803079) (lf 6510338141) (lf 4764803079) (lf 4764803079)) (node (lf 50031738707979) (lf 69826975096895) (lf 50031738707979) (lf 50031738707979)) (node (lf 132504104607917) (lf 3285391) (lf 132504104607917) (lf 132504104607917)) (lf 50032947060747)) (node (node (lf 2885804043) (lf 62129454227497) (lf 2885804043) (lf 2885804043)) (node (lf 4362330129) (lf 3178765) (lf 4362330129) (lf 4362330129)) (lf 35737953542169) (lf 131405532717255)) (node (node (lf 25839664226311) (lf 140203907735783) (lf 25839664226311) (lf 25839664226311)) (node (lf 1035923583082487942) (lf 3457325) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823350956063) (lf 14295802005)) (node (node (lf 10182981059645553180693) (lf 7986913369) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 59927477723149) (lf 3391821) (lf 59927477723149) (lf 59927477723149)) (lf 125908377247941) (lf 53332555816989))) (node (node (node (lf 13356032135) (lf 1153045214430691536) (lf 13356032135) (lf 13356032135)) (node (lf 1946329101) (lf 9445881521099733975230) (lf 1946329101) (lf 1946329101)) (node (lf 1532085) (lf 3228023) (lf 1532085) (lf 1532085)) (lf 1679437)) (node (node (lf 7453250302387237781643) (lf 8255266891) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140078370853) (lf 3326229) (lf 29140078370853) (lf 29140078370853)) (lf 106115288604825) (lf 123709085573325)) (node (node (lf 87420906365067) (lf 9372022478413690945710) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716168335525) (lf 3522869) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117047) (lf 14564384919)) (node (node (lf 30238247673863) (lf 69827377979499) (lf 30238247673863) (lf 30238247673863)) (node (lf 1433647) (lf 3342675) (lf 1433647) (lf 1433647)) (lf 56630151012359) (lf 139103322218709)))) (node (node (node (node (lf 1106053) (lf 53332690001951) (lf 1106053) (lf 1106053)) (node (lf 48929945346057) (lf 68727732019293) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015105904807) (lf 3375457) (lf 105015105904807) (lf 105015105904807)) (lf 48933166964745)) (node (node (lf 79791760533807327459983364) (lf 16443547813) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (node (lf 1098979476296204436) (lf 3375485) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 121509793800333)) (node (node (lf 81000834017453136196747268) (lf 68727060930637) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026919682631073957) (lf 3293473) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738222026797) (lf 8265082710607389065360)) (node (node (lf 1140973581) (lf 8389566517) (lf 1140973581) (lf 1140973581)) (node (lf 32438747488267) (lf 3506497) (lf 32438747488267) (lf 32438747488267)) (lf 141300197744817) (lf 53332287234073))) (node (node (node (lf 13221568645) (lf 123710025162911) (lf 13221568645) (lf 13221568645)) (node (lf 119309428007061) (lf 140754468946140) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318524526737) (lf 3539301) (lf 97318524526737) (lf 97318524526737)) (lf 119311039013001)) (node (node (lf 110512261177481) (lf 16040911015) (lf 110512261177481) (lf 110512261177481)) (node (lf 855771350710796430) (lf 3547567) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16577454263) (lf 1294366) (lf 16577454263) (lf 16577454263)) (lf 12322920488879339946054)) (node (node (lf 112711552966797) (lf 62129856700463) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912192706764806) (lf 3424553) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 95507501207548606221221916) (lf 7852499029)) (node (node (lf 7674638247921714299016) (lf 8523800663) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1053944578930204810) (lf 3408201) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 46734412128261) (lf 8255152219))) (node (node (node (lf 2617434119) (lf 123710025212113) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 14093884496544902398014) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 132503030800529) (lf 3457393) (lf 132503030800529) (lf 132503030800529)) (lf 58829174300683)) (node (node (lf 5033517067) (lf 7584161865) (lf 5033517067) (lf 5033517067)) (node (lf 4362313753) (lf 3244303) (lf 4362313753) (lf 4362313753)) (lf 3825639449) (lf 131405532717199)) (node (node (lf 43433863553039) (lf 140203907735727) (lf 43433863553039) (lf 43433863553039)) (node (lf 22542605918217) (lf 3408175) (lf 22542605918217) (lf 22542605918217)) (lf 34638307647519) (lf 6376071255)) (node (node (lf 99516339658901) (lf 7986683961) (lf 99516339658901) (lf 99516339658901)) (node (lf 11068532865973856059404) (lf 3539277) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 954875284611965060) (lf 53332555767885))) (node (node (node (lf 22541129293831) (lf 194620672491620) (lf 22541129293831) (lf 22541129293831)) (node (lf 6241624093) (lf 141304359002353) (lf 6241624093) (lf 6241624093)) (node (lf 4094107701) (lf 3342711) (lf 4094107701) (lf 4094107701)) (lf 59929625469003)) (node (node (lf 42332338626571) (lf 16846282987) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528894308389) (lf 3277079) (lf 55528894308389) (lf 55528894308389)) (lf 1531963) (lf 132505178595529)) (node (node (lf 96216999387271) (lf 1657386792662171752) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716168335497) (lf 3211577) (lf 101716168335497) (lf 101716168335497)) (lf 105015911243935) (lf 16577650887)) (node (node (lf 10256777031044749778950) (lf 69827243630683) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 61027123585067) (lf 3490135) (lf 61027123585067) (lf 61027123585067)) (lf 12027736550504854511622) (lf 139103322218653)))) (node (node (node (node (lf 1089541) (lf 69825364451407) (lf 1089541) (lf 1089541)) (node (lf 3825410057) (lf 68727329366077) (lf 3825410057) (lf 3825410057)) (node (lf 131404458746027) (lf 3490145) (lf 131404458746027) (lf 131404458746027)) (lf 57729259970569)) (node (node (lf 110510650499207) (lf 7449944167) (lf 110510650499207) (lf 110510650499207)) (node (lf 52231030431767) (lf 3260675) (lf 52231030431767) (lf 52231030431767)) (node (lf 7986421815) (lf 3473789) (lf 7986421815) (lf 7986421815)) (lf 990906280989769868)) (node (node (lf 95118293049483) (lf 68726792429613) (lf 95118293049483) (lf 95118293049483)) (node (lf 1368103) (lf 3227941) (lf 1368103) (lf 1368103)) (lf 68723570860077) (lf 8855446076609772716176)) (node (node (lf 79724190736521) (lf 68727329300533) (lf 79724190736521) (lf 79724190736521)) (node (lf 10994736881380184383498) (lf 3195205) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140750441922744) (lf 123709622509769))) (node (node (node (lf 11074183301) (lf 140202699579599) (lf 11074183301) (lf 11074183301)) (node (lf 7969822186296669536392) (lf 69827243729007) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849705) (lf 3506535) (lf 132503030849705) (lf 132503030849705)) (lf 972888033719779464)) (node (node (lf 7379454313395251101828) (lf 7584161895) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 999903581552427150) (lf 3457287) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1515577) (lf 1572928) (lf 1515577) (lf 1515577)) (lf 12322920488879339913230)) (node (node (lf 7527046286980976582794) (lf 69826438291535) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005338443943) (lf 3195179) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 14832836821)) (node (node (lf 1220629) (lf 7986667575) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 3539273) (lf 24741897609229) (lf 24741897609229)) (lf 11953940565910847266820) (lf 6376087579))) (node (node (node (lf 10134560903) (lf 123709890961617) (lf 10134560903) (lf 10134560903)) (node (lf 102814874558603) (lf 141304358887647) (lf 102814874558603) (lf 102814874558603)) (node (lf 8855234388183685070992) (lf 3178869) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12175328519691929477130)) (node (node (lf 11476770955) (lf 108807456308923179341512744) (lf 11476770955) (lf 11476770955)) (node (lf 6510092317) (lf 3408145) (lf 6510092317) (lf 6510092317)) (lf 3825541145) (lf 131406606491791)) (node (node (lf 25840603750407) (lf 131407411798191) (lf 25840603750407) (lf 25840603750407)) (node (lf 31338833158153) (lf 3522863) (lf 31338833158153) (lf 31338833158153)) (lf 96111964126363120197550110) (lf 7986733143)) (node (node (lf 117110136316053) (lf 7047159865) (lf 117110136316053) (lf 117110136316053)) (node (lf 95119232770189) (lf 3457359) (lf 95119232770189) (lf 95119232770189)) (lf 1630279) (lf 53332555702301))) (node (node (node (lf 40134925950983) (lf 15705358564) (lf 40134925950983) (lf 40134925950983)) (node (lf 86322065875085) (lf 141304358904001) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074917) (lf 3449251) (lf 4094074917) (lf 4094074917)) (lf 51132458639373)) (node (node (lf 15944059559941) (lf 16846250155) (lf 15944059559941) (lf 15944059559941)) (node (lf 10773348927599102173188) (lf 3244315) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4228341803) (lf 132505178595473)) (node (node (lf 113811198713999) (lf 141303419363537) (lf 113811198713999) (lf 113811198713999)) (node (lf 828759099802173604) (lf 3178813) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551833775) (lf 1777753)) (node (node (lf 87421443301511) (lf 140204713140459) (lf 87421443301511) (lf 87421443301511)) (node (lf 61027123585039) (lf 3342681) (lf 61027123585039) (lf 61027123585039)) (lf 127008023060679) (lf 139103053652125)))) (node (node (node (node (lf 4630618117) (lf 52232641437727) (lf 4630618117) (lf 4630618117)) (node (lf 84122774184073) (lf 14020088513050675347516) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010555477762724118670) (lf 3195235) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12101532535098123534344)) (node (node (lf 84122371432581) (lf 7449927751) (lf 84122371432581) (lf 84122371432581)) (node (lf 122606218076311) (lf 3326211) (lf 122606218076311) (lf 122606218076311)) (node (lf 7986405415) (lf 3408255) (lf 7986405415) (lf 7986405415)) (lf 52232104534087)) (node (node (lf 95117487743109) (lf 69826572574827) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239321546759) (lf 3162407) (lf 30239321546759) (lf 30239321546759)) (lf 68723839311925) (lf 185823505596500)) (node (node (lf 114908697059465) (lf 139104664330421) (lf 114908697059465) (lf 114908697059465)) (node (lf 129204361732267) (lf 3342661) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 123709622493337))) (node (node (node (lf 1105927) (lf 1144037465621446862) (lf 1105927) (lf 1105927)) (node (lf 32437673631771) (lf 69827243663423) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766697) (lf 3391851) (lf 106114751766697) (lf 106114751766697)) (lf 50033081294923)) (node (node (lf 1138699) (lf 7047274537) (lf 1138699) (lf 1138699)) (node (lf 6509813789) (lf 3293449) (lf 6509813789) (lf 6509813789)) (node (lf 31339772715033) (lf 1835104) (lf 31339772715033) (lf 31339772715033)) (lf 131406606508239)) (node (node (lf 17043571204107) (lf 110621361574202983892762670) (lf 17043571204107) (lf 17043571204107)) (node (lf 127005875364007) (lf 3326251) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 14832804037)) (node (node (lf 29139004465157) (lf 140204310192311) (lf 29139004465157) (lf 29139004465157)) (node (lf 59926403964941) (lf 3260747) (lf 59926403964941) (lf 59926403964941)) (lf 112713432342661) (lf 104576584825608357357895706))) (node (node (node (lf 11208351879) (lf 1013431976714764496) (lf 11208351879) (lf 11208351879)) (node (lf 102265185853578) (lf 140204578824383) (lf 102265185853578) (lf 102265185853578)) (node (lf 483381) (lf 3309941) (lf 483381) (lf 483381)) (lf 129206375243915)) (node (node (lf 13624270987) (lf 7315742795) (lf 13624270987) (lf 13624270987)) (node (lf 6510092305) (lf 3522833) (lf 6510092305) (lf 6510092305)) (lf 101717107875993) (lf 8781650092566125297806)) (node (node (lf 81604190059559036492267526) (lf 140203773255855) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 10920940888539839889416) (lf 3277107) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691405471) (lf 103367511432038939215052822)) (node (node (lf 117110136283269) (lf 13872483031964266987576) (lf 117110136283269) (lf 117110136283269)) (node (lf 792728653582860428) (lf 3195219) (lf 792728653582860428) (lf 792728653582860428)) (lf 56630687899719) (lf 68725718556701))) (node (node (node (lf 22541666164741) (lf 7047258181) (lf 22541666164741) (lf 22541666164741)) (node (lf 86321998758028) (lf 141304224555201) (lf 86321998758028) (lf 86321998758028)) (node (lf 7852171285) (lf 3162491) (lf 7852171285) (lf 7852171285)) (lf 12249124496039062568972)) (node (node (lf 42333143965709) (lf 62129722712141) (lf 42333143965709) (lf 42333143965709)) (node (lf 125905692598437) (lf 3391773) (lf 125905692598437) (lf 125905692598437)) (lf 94905178124558541550600218) (lf 132506252353741)) (node (node (lf 96217938911367) (lf 140753663541456) (lf 96217938911367) (lf 96217938911367)) (node (lf 828759099802157192) (lf 3326269) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371806279240076607646) (lf 48934106505241)) (node (node (lf 118209782161559) (lf 139654890217706) (lf 118209782161559) (lf 118209782161559)) (node (lf 11142328850567594852366) (lf 3490139) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 118211393151111) (lf 1135030266232406172))))) (node (node (node (node (node (lf 90117) (lf 53332690034719) (lf 90117) (lf 90117)) (node (lf 1253401) (lf 68727732084845) (lf 1253401) (lf 1253401)) (node (lf 105015240155279) (lf 3293535) (lf 105015240155279) (lf 105015240155279)) (lf 48933166964805)) (node (node (lf 40134926016521) (lf 6778560549) (lf 40134926016521) (lf 40134926016521)) (node (lf 1302559) (lf 1157564758318907584) (lf 1302559) (lf 1302559)) (node (lf 12148056213) (lf 3277179) (lf 12148056213) (lf 12148056213)) (lf 112713566560397)) (node (node (lf 42334217805837) (lf 68727060930661) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 3211553) (lf 125906229502117) (lf 125906229502117)) (lf 16845856939) (lf 132505178546321)) (node (node (lf 7600842263877932630150) (lf 2007157) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32438613270539) (lf 3408193) (lf 32438613270539) (lf 32438613270539)) (lf 1441187619047702584) (lf 48933972287513))) (node (node (node (lf 9463472261) (lf 105785658223678075989245982) (lf 9463472261) (lf 9463472261)) (node (lf 119309428007063) (lf 141304224768221) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781505959233624260750) (lf 3391845) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311039013061)) (node (node (lf 110512261111941) (lf 108203214782563847118569510) (lf 110512261111941) (lf 110512261111941)) (node (lf 122606218043535) (lf 3482023) (lf 122606218043535) (lf 122606218043535)) (node (lf 16577405111) (lf 1179664) (lf 16577405111) (lf 16577405111)) (lf 52232104501263)) (node (node (lf 95118293049477) (lf 62129856897071) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003266567) (lf 3326247) (lf 56628003266567) (lf 56628003266567)) (lf 68723570810925) (lf 7852466261)) (node (node (lf 114910844559497) (lf 134705476960436) (lf 114910844559497) (lf 114910844559497)) (node (lf 837765199746654346) (lf 3293511) (lf 837765199746654346) (lf 837765199746654346)) (lf 46734143692805) (lf 977398781112287384))) (node (node (node (lf 1543626759) (lf 6510338137) (lf 1543626759) (lf 1543626759)) (node (lf 10404224882845128286218) (lf 69826438225983) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 132503030833297) (lf 3375473) (lf 132503030833297) (lf 132503030833297)) (lf 58829040082955)) (node (node (lf 5033287691) (lf 7047258185) (lf 5033287691) (lf 5033287691)) (node (lf 6509813777) (lf 3244301) (lf 6509813777) (lf 6509813777)) (lf 4362543157) (lf 113813078204559)) (node (node (lf 43431850270727) (lf 132507192058063) (lf 43431850270727) (lf 43431850270727)) (node (lf 1035927981128999046) (lf 3506477) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 34638576082975) (lf 16443416725)) (node (node (lf 10182981059645284720644) (lf 7986913337) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11068316684945203691532) (lf 3440973) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 117111747289221) (lf 68725718605901))) (node (node (node (lf 7305658333200028598407) (lf 843877) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093878293) (lf 9445881521099197104318) (lf 4093878293) (lf 4093878293)) (node (lf 1532087) (lf 3252619) (lf 1532087) (lf 1532087)) (lf 51132458688581)) (node (node (lf 1155085) (lf 8255266859) (lf 1155085) (lf 1155085)) (node (lf 24741763391493) (lf 3162391) (lf 24741763391493) (lf 24741763391493)) (lf 864792845495992488) (lf 132505178595533)) (node (node (lf 96216999387275) (lf 1974385) (lf 96216999387275) (lf 96216999387275)) (node (lf 92919941079177) (lf 3359031) (lf 92919941079177) (lf 92919941079177)) (lf 106115691307167) (lf 14967038151)) (node (node (lf 47832447049751) (lf 69827377979483) (lf 47832447049751) (lf 47832447049751)) (node (lf 34637770743847) (lf 3391829) (lf 34637770743847) (lf 34637770743847)) (lf 56630687883271) (lf 123709890928797)))) (node (node (node (node (lf 1138821) (lf 69825498701903) (lf 1138821) (lf 1138821)) (node (lf 48932092846103) (lf 68727732019261) (lf 48932092846103) (lf 48932092846103)) (node (lf 96218744414351) (lf 3408225) (lf 96218744414351) (lf 96218744414351)) (lf 57729259986953)) (node (node (lf 79791760605869319544422404) (lf 15369543845) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696870927) (lf 3195139) (lf 34636696870927) (lf 34636696870927)) (node (lf 1499191) (lf 3391869) (lf 1499191) (lf 1499191)) (lf 990906280989769924)) (node (node (lf 86321394720907) (lf 68727060930605) (lf 86321394720907) (lf 86321394720907)) (node (lf 1026915284316102788) (lf 3326241) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738222026781) (lf 8855378520966094717072)) (node (node (lf 1140973577) (lf 7852564565) (lf 1140973577) (lf 1140973577)) (node (lf 58827831894059) (lf 3522881) (lf 58827831894059) (lf 58827831894059)) (lf 141300197695665) (lf 6510288921))) (node (node (node (lf 10000375941) (lf 140202833862863) (lf 10000375941) (lf 10000375941)) (node (lf 828746454143238280) (lf 139105000128732) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849709) (lf 3359079) (lf 132503030849709) (lf 132503030849709)) (lf 972891882211819716)) (node (node (lf 110512261243017) (lf 16577781959) (lf 110512261243017) (lf 110512261243017)) (node (lf 999886538786652302) (lf 3358983) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12282290327) (lf 1376296) (lf 12282290327) (lf 12282290327)) (lf 12322848423038629232654)) (node (node (lf 6346382602072256233604) (lf 69826438324303) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144912193109417990) (lf 3457321) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 95509714830349899919687708) (lf 7852433477)) (node (node (lf 936845489248256140) (lf 8523800631) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1053944579064422538) (lf 3424585) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 55530505150469) (lf 6241869851))) (node (node (node (lf 4765048839) (lf 141302345490653) (lf 4765048839) (lf 4765048839)) (node (lf 10404369013426501148682) (lf 14093884496544365527102) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 132504104607889) (lf 3482023) (lf 132504104607889) (lf 132504104607889)) (lf 58829979607051)) (node (node (lf 80396297311661228071944203) (lf 7584161833) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6509797401) (lf 3260687) (lf 6509797401) (lf 6509797401)) (lf 35737953443865) (lf 131406606491847)) (node (node (lf 25840603750411) (lf 132507191861423) (lf 25840603750411) (lf 25840603750411)) (node (lf 31338833174537) (lf 3440943) (lf 31338833174537) (lf 31338833174537)) (lf 69823216672815) (lf 5973401671)) (node (node (lf 117108525703317) (lf 7852597337) (lf 117108525703317) (lf 117108525703317)) (node (lf 90673421238057828838834188) (lf 3359055) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1026932878649892996) (lf 68725987057749))) (node (node (node (lf 40133315338247) (lf 1892581) (lf 40133315338247) (lf 40133315338247)) (node (lf 33537050976269) (lf 141304359002337) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639461) (lf 3375481) (lf 3825639461) (lf 3825639461)) (lf 51132458688525)) (node (node (lf 24740957888523) (lf 16040943819) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528088969221) (lf 3293463) (lf 55528088969221) (lf 55528088969221)) (lf 4228358203) (lf 114912858284177)) (node (node (lf 113809185431687) (lf 202317723713644) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318121808009) (lf 3391803) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866543) (lf 14430036119)) (node (node (lf 10256777044239291973655) (lf 69827243630651) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 61026049810447) (lf 3178841) (lf 61026049810447) (lf 61026049810447)) (lf 118211393167559) (lf 139103053717709)))) (node (node (node (node (lf 2483101701) (lf 52232909873183) (lf 2483101701) (lf 2483101701)) (node (lf 5972893705) (lf 68727329235005) (lf 5972893705) (lf 5972893705)) (node (lf 131403384971407) (lf 3514795) (lf 131403384971407) (lf 131403384971407)) (lf 12101532535098123534404)) (node (node (lf 92919001325703) (lf 7047274567) (lf 92919001325703) (lf 92919001325703)) (node (lf 86441664369572064459407374) (lf 3285391) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309031) (lf 3539325) (lf 4228309031) (lf 4228309031)) (lf 990904631520952460)) (node (node (lf 112710479093899) (lf 59930162339885) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239724216359) (lf 3260709) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860061) (lf 712789)) (node (node (lf 97316511015053) (lf 13724936101521842143284) (lf 97316511015053) (lf 97316511015053)) (node (lf 10994736881380318601226) (lf 3227973) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 140750441922736) (lf 123709622509721))) (node (node (node (lf 13221666949) (lf 122609976598687) (lf 13221666949) (lf 13221666949)) (node (lf 972878684850667656) (lf 69827243728991) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106114751783057) (lf 3539303) (lf 106114751783057) (lf 106114751783057)) (lf 972891882211819656)) (node (node (lf 7379454317793297612932) (lf 62129454243913) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2080612377) (lf 3178761) (lf 2080612377) (lf 2080612377)) (node (lf 35737953558569) (lf 1638472) (lf 35737953558569) (lf 35737953558569)) (lf 100949364644899552838074382)) (node (node (lf 7527046286980775231620) (lf 69826438291503) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100616656707719) (lf 3244331) (lf 100616656707719) (lf 100616656707719)) (lf 35738356244511) (lf 14564368581)) (node (node (lf 15944596496389) (lf 69826975162455) (lf 15944596496389) (lf 15944596496389)) (node (lf 59926403964965) (lf 3162443) (lf 59926403964965) (lf 59926403964965)) (lf 11953940565911115702276) (lf 8255135819))) (node (node (node (lf 11208302727) (lf 141302345474265) (lf 11208302727) (lf 11208302727)) (node (lf 102815008776331) (lf 141304358887615) (lf 102815008776331) (lf 102815008776331)) (node (lf 8855301943827497320592) (lf 3195253) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175328519692063694858)) (node (node (lf 13624254603) (lf 1925227) (lf 13624254603) (lf 13624254603)) (node (lf 4362280977) (lf 3440913) (lf 4362280977) (lf 4362280977)) (lf 94298575369917379513745432) (lf 8781650092566125297862)) (node (node (lf 43432789794823) (lf 140203773452495) (lf 43432789794823) (lf 43432789794823)) (node (lf 57728185999369) (lf 3162419) (lf 57728185999369) (lf 57728185999369)) (lf 96114251527134608856891422) (lf 6376054807)) (node (node (lf 99516339626117) (lf 1693418338862825560) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390243469) (lf 3490127) (lf 97318390243469) (lf 97318390243469)) (lf 47834058006599) (lf 68725987057693))) (node (node (node (lf 13745036271621) (lf 1876069) (lf 13745036271621) (lf 13745036271621)) (node (lf 121506572230805) (lf 141304358772929) (lf 121506572230805) (lf 121506572230805)) (node (lf 7852236853) (lf 3473785) (lf 7852236853) (lf 7852236853)) (lf 59928551661581)) (node (node (lf 24740152582149) (lf 15772246187) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348927599370608644) (lf 3277083) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8254906427) (lf 123709085556937)) (node (node (lf 96217938911371) (lf 141303419363505) (lf 96217938911371) (lf 96217938911371)) (node (lf 792726454291169416) (lf 3244349) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551833759) (lf 53332287348809)) (node (node (lf 100615985504407) (lf 140204713140411) (lf 100615985504407) (lf 100615985504407)) (node (lf 11142112669538808283150) (lf 3359067) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 118210990497927) (lf 1135030266232471756)))) (node (node (node (node (lf 2483200005) (lf 69825364418591) (lf 2483200005) (lf 2483200005)) (node (lf 101715094462613) (lf 14020088513050675216444) (lf 101715094462613) (lf 101715094462613)) (node (lf 8781505959783715651750) (lf 3228003) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532535098123517960)) (node (node (lf 92918464454789) (lf 7449927719) (lf 92918464454789) (lf 92918464454789)) (node (lf 105014032031887) (lf 3350935) (lf 105014032031887) (lf 105014032031887)) (node (lf 93696104730989123407757334) (lf 3441023) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 43435743043599)) (node (node (lf 112709673787525) (lf 62129856929871) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540153895) (lf 3211559) (lf 56628540153895) (lf 56628540153895)) (lf 35738221912093) (lf 1761493)) (node (node (lf 114910844559503) (lf 134705544077493) (lf 114910844559503) (lf 114910844559503)) (node (lf 102815948431499) (lf 3162439) (lf 102815948431499) (lf 102815948431499)) (lf 46734412161093) (lf 119311307448473))) (node (node (node (lf 1006706695) (lf 1144037465621381278) (lf 1006706695) (lf 1006706695)) (node (lf 50029859676187) (lf 69827243532351) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318390276241) (lf 3457387) (lf 97318390276241) (lf 97318390276241)) (lf 58829174317131)) (node (node (lf 1006739467) (lf 57731273269289) (lf 1006739467) (lf 1006739467)) (node (lf 2080579601) (lf 3326217) (lf 2080579601) (lf 2080579601)) (node (lf 3825655849) (lf 1966192) (lf 3825655849) (lf 3825655849)) (lf 122609573945487)) (node (node (lf 25839664226315) (lf 140203907735787) (lf 25839664226315) (lf 25839664226315)) (node (lf 127005338427527) (lf 3375405) (lf 127005338427527) (lf 127005338427527)) (lf 69823350956087) (lf 16443482325)) (node (node (lf 46732801122309) (lf 139654554501334) (lf 46732801122309) (lf 46732801122309)) (node (lf 33538124849165) (lf 3293515) (lf 33538124849165) (lf 33538124849165)) (lf 125908377215173) (lf 1810525))) (node (node (node (lf 13355835527) (lf 1153045214564942040) (lf 13355835527) (lf 13355835527)) (node (lf 1286173) (lf 140204578693311) (lf 1286173) (lf 1286173)) (node (lf 483383) (lf 3342709) (lf 483383) (lf 483383)) (lf 128656686547147)) (node (node (lf 11476885643) (lf 7315742763) (lf 11476885643) (lf 11476885643)) (node (lf 10625756948515482959888) (lf 3178773) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 106115288703145) (lf 8781650092566125265038)) (node (node (lf 81605370651179753903570950) (lf 9372026984762366017742) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 89464347826474012186542088) (lf 3309875) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117051) (lf 14967054551)) (node (node (lf 954862087250813060) (lf 1693418338057388088) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 96768634470540) (lf 3227987) (lf 96768634470540) (lf 96768634470540)) (lf 47833655336967) (lf 68725718491165))) (node (node (node (lf 40133852209157) (lf 7047258149) (lf 40133852209157) (lf 40133852209157)) (node (lf 990878240020267148) (lf 141303419248833) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 93091568025198314593222676) (lf 3187075) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12249124504285601153036)) (node (node (lf 42334217707533) (lf 62129722712109) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517145063557) (lf 3490077) (lf 99517145063557) (lf 99517145063557)) (lf 12819325099) (lf 123709085556881)) (node (node (lf 113810124955783) (lf 140753663541424) (lf 113810124955783) (lf 113810124955783)) (node (lf 1400875) (lf 3211583) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 5973401625)) (node (node (lf 100615985488007) (lf 139654890217658) (lf 100615985488007) (lf 100615985488007)) (node (lf 11142328850567594819598) (lf 3244381) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 127007486173319) (lf 1135028616360984732))))) (node (node (node (node (node (lf 90119) (lf 53332690001999) (lf 90119) (lf 90119)) (node (lf 3825410071) (lf 68727732084829) (lf 3825410071) (lf 3825410071)) (node (lf 131404458762415) (lf 3318163) (lf 131404458762415) (lf 131404458762415)) (lf 57729259987013)) (node (node (lf 40134926082057) (lf 107598678076773038304034852) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228112399) (lf 1157563658807279808) (lf 4228112399) (lf 4228112399)) (node (lf 16443154597) (lf 3309947) (lf 16443154597) (lf 16443154597)) (lf 121509793849485)) (node (node (lf 80999653353768227677749252) (lf 62129722662989) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 3244321) (lf 125905692565637) (lf 125905692565637)) (lf 16845856923) (lf 132506252353681)) (node (node (lf 7600842271574514024582) (lf 8389566565) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 58827831877675) (lf 3440961) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 5973385241))) (node (node (node (lf 10000343173) (lf 123710025162959) (lf 10000343173) (lf 10000343173)) (node (lf 101715094446217) (lf 140754468946164) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526761) (lf 3424613) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217)) (node (node (lf 92919001391241) (lf 16577847527) (lf 92919001391241) (lf 92919001391241)) (node (lf 122608365592727) (lf 3514795) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819292327) (lf 1245208) (lf 12819292327) (lf 12819292327)) (lf 61028197523471)) (node (node (lf 112710479093893) (lf 69826572574799) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540137479) (lf 3375401) (lf 56628540137479) (lf 56628540137479)) (lf 68723570810909) (lf 5973385237)) (node (node (lf 792713258540826760) (lf 2023543) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1053944579064430763) (lf 3342663) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715013) (lf 6376104027))) (node (node (node (lf 2617368583) (lf 6510321753) (lf 2617368583) (lf 2617368583)) (node (lf 10404368998033204142090) (lf 14093884496544902529118) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106114751733905) (lf 3408241) (lf 106114751733905) (lf 106114751733905)) (lf 58829979639883)) (node (node (lf 2885902347) (lf 7047258153) (lf 2885902347) (lf 2885902347)) (node (lf 6510092319) (lf 3293453) (lf 6510092319) (lf 6510092319)) (lf 31339638497305) (lf 131406606491851)) (node (node (lf 25840603766799) (lf 132507192058031) (lf 25840603766799) (lf 25840603766799)) (node (lf 1035927981531652230) (lf 3522861) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216705583) (lf 9003002018649834291348)) (node (node (lf 10182981059645553156100) (lf 7986815065) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11068532865973856059428) (lf 3457357) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 125907840311429) (lf 51133398229021))) (node (node (node (lf 1122313) (lf 876645) (lf 1122313) (lf 1122313)) (node (lf 4093878285) (lf 9445881518900173848766) (lf 4093878285) (lf 4093878285)) (node (lf 12483739828) (lf 3277175) (lf 12483739828) (lf 12483739828)) (lf 59928551710789)) (node (node (lf 15944059559947) (lf 7181262891) (lf 15944059559947) (lf 15944059559947)) (node (lf 55528357437477) (lf 3211543) (lf 55528357437477) (lf 55528357437477)) (lf 864792845495992472) (lf 114912858316945)) (node (node (lf 113809185431691) (lf 1657386792662171752) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716705222823) (lf 3424567) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 16577716439)) (node (node (lf 47832446984199) (lf 69827377979451) (lf 47832446984199) (lf 47832446984199)) (node (lf 25841409253391) (lf 3359063) (lf 25841409253391) (lf 25841409253391)) (lf 12027664488512367419398) (lf 139103322218701)))) (node (node (node (node (lf 1138823) (lf 53332689936415) (lf 1138823) (lf 1138823)) (node (lf 31337759285257) (lf 68727731888189) (lf 31337759285257) (lf 31337759285257)) (node (lf 131403384971431) (lf 3440993) (lf 131403384971431) (lf 131403384971431)) (lf 57730333745221)) (node (node (lf 84122371432583) (lf 134155788124324) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882915343) (lf 3219847) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228325431) (lf 3416479) (lf 4228325431) (lf 4228325431)) (lf 8117504253868195217548)) (node (node (lf 95117487743115) (lf 62129722466349) (lf 95117487743115) (lf 95117487743115)) (node (lf 1026919682362613892) (lf 3178789) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 68723839311931) (lf 8855446076609906966672)) (node (node (lf 1140957193) (lf 7852564533) (lf 1140957193) (lf 1140957193)) (node (lf 58827026554891) (lf 3547567) (lf 58827026554891) (lf 58827026554891)) (lf 106115624272048) (lf 5973286937))) (node (node (node (lf 11074117765) (lf 123710025097375) (lf 11074117765) (lf 11074117765)) (node (lf 972861642219094152) (lf 140754468896988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106114751783081) (lf 3424615) (lf 106114751783081) (lf 106114751783081)) (lf 7969930299079227113608)) (node (node (lf 6198790635083801870468) (lf 15503777959) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 999903581552459926) (lf 3383707) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16577388695) (lf 1409068) (lf 16577388695) (lf 16577388695)) (lf 12322920480632667160590)) (node (node (lf 7526974222789667537028) (lf 69826438324271) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617059377319) (lf 3506473) (lf 100617059377319) (lf 100617059377319)) (lf 95509714816837451367415836) (lf 5704818709)) (node (node (lf 936845489248256136) (lf 7986798679) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1417261) (lf 3457353) (lf 1417261) (lf 1417261)) (lf 55531042021381) (lf 6376087627))) (node (node (node (lf 79187223900077411688054791) (lf 141302345490649) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 87421711769739) (lf 14093884494345342271550) (lf 87421711769739) (lf 87421711769739)) (node (lf 7084346957107568115856) (lf 3506545) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782538)) (node (node (lf 9597722763) (lf 62129453998121) (lf 9597722763) (lf 9597722763)) (node (lf 4362313745) (lf 3293455) (lf 4362313745) (lf 4362313745)) (lf 4362543145) (lf 122609439662223)) (node (node (lf 43432789794827) (lf 140203773485263) (lf 43432789794827) (lf 43432789794827)) (node (lf 57728185999399) (lf 3457327) (lf 57728185999399) (lf 57728185999399)) (lf 69823216672799) (lf 7986683991)) (node (node (lf 99516071190661) (lf 7852597305) (lf 99516071190661) (lf 99516071190661)) (node (lf 11068532865973856010252) (lf 3408207) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1026937276696404100) (lf 53332555767837))) (node (node (node (lf 22541666164743) (lf 1925349) (lf 22541666164743) (lf 22541666164743)) (node (lf 51131384569877) (lf 141304359002305) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825639445) (lf 3408249) (lf 3825639445) (lf 3825639445)) (lf 59928551710733)) (node (node (lf 42333143932939) (lf 16040943787) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528894341157) (lf 3326231) (lf 55528894341157) (lf 55528894341157)) (lf 4094124075) (lf 132506252353743)) (node (node (lf 96217938927759) (lf 202317723713640) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716168319113) (lf 3473723) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866527) (lf 16577650839)) (node (node (lf 10256777044238889312262) (lf 13946297033705294348346) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34637770711055) (lf 3211609) (lf 34637770711055) (lf 34637770711055)) (lf 127007486189767) (lf 121510330736797)))) (node (node (node (node (lf 4630585349) (lf 69825364451359) (lf 4630585349) (lf 4630585349)) (node (lf 5973155865) (lf 68726792364093) (lf 5973155865) (lf 5973155865)) (node (lf 131404458746023) (lf 3539297) (lf 131404458746023) (lf 131404458746023)) (lf 12101460469257547055112)) (node (node (lf 110511187370119) (lf 7047274535) (lf 110511187370119) (lf 110511187370119)) (node (lf 87421577519247) (lf 3293443) (lf 87421577519247) (lf 87421577519247)) (node (lf 7986470967) (lf 3359103) (lf 7986470967) (lf 7986470967)) (lf 990906280989720716)) (node (node (lf 112711552835723) (lf 68726792233005) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841275035655) (lf 3309861) (lf 25841275035655) (lf 25841275035655)) (lf 35738221977645) (lf 745557)) (node (node (lf 114908697059469) (lf 139104664461525) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816082665643) (lf 3260741) (lf 102816082665643) (lf 102816082665643)) (lf 1153027620231119024) (lf 119311441666201))) (node (node (node (lf 13221798021) (lf 140202699579551) (lf 13221798021) (lf 13221798021)) (node (lf 972878684850651272) (lf 69827243728959) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 132504104607919) (lf 3178857) (lf 132504104607919) (lf 132504104607919)) (lf 972891882211803272)) (node (node (lf 7379454317793767399558) (lf 62129454243881) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2080612369) (lf 3211529) (lf 2080612369) (lf 2080612369)) (node (lf 35737953558553) (lf 1671244) (lf 35737953558553) (lf 35737953558553)) (lf 131405666967751)) (node (node (lf 7527046286980976582788) (lf 61029808201775) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005875314855) (lf 3260715) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956091) (lf 16443449557)) (node (node (lf 46731190542357) (lf 13798732086115580952630) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124898317) (lf 3195211) (lf 33538124898317) (lf 33538124898317)) (lf 117111747322053) (lf 6107521051))) (node (node (node (lf 13355786375) (lf 141302345474257) (lf 13355786375) (lf 13355786375)) (node (lf 86871888846986) (lf 140204578889967) (lf 86871888846986) (lf 86871888846986)) (node (lf 8855301943827497287824) (lf 3228021) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206509478091)) (node (node (lf 10403045515) (lf 7449976939) (lf 10403045515) (lf 10403045515)) (node (lf 6509764625) (lf 3457297) (lf 6509764625) (lf 6509764625)) (lf 106115288719529) (lf 8191291231262545068174)) (node (node (lf 43433863536647) (lf 140203773452463) (lf 43433863536647) (lf 43433863536647)) (node (lf 10920724715757726105608) (lf 3195187) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 96114251522628260181950494) (lf 7986667591)) (node (node (lf 117108525670533) (lf 1693418338862825528) (lf 117108525670533) (lf 117108525670533)) (node (lf 792728653582860428) (lf 3539279) (lf 792728653582860428) (lf 792728653582860428)) (lf 56630151028807) (lf 68725718556749))) (node (node (node (lf 22541129293829) (lf 7315726437) (lf 22541129293829) (lf 22541129293829)) (node (lf 121506572230797) (lf 141304224686305) (lf 121506572230797) (lf 121506572230797)) (node (lf 3557072917) (lf 3506553) (lf 3557072917) (lf 3557072917)) (lf 12249124504285601153092)) (node (node (lf 42332338626565) (lf 1126030764498567338) (lf 42332338626565) (lf 42332338626565)) (node (lf 99517413531813) (lf 3293467) (lf 99517413531813) (lf 99517413531813)) (lf 3959775259) (lf 132505178579145)) (node (node (lf 113810124955787) (lf 132507191877809) (lf 113810124955787) (lf 113810124955787)) (node (lf 828755251310133384) (lf 3277117) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551768223) (lf 6510288983)) (node (node (lf 118208171548823) (lf 139105067163835) (lf 118208171548823) (lf 118208171548823)) (node (lf 11142328850567594852390) (lf 3391835) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 127007083520135) (lf 1008927826794610844)))) (node (node (node (node (lf 4630683653) (lf 69825364353055) (lf 4630683653) (lf 4630683653)) (node (lf 119307280507029) (lf 14020088513050138345532) (lf 119307280507029) (lf 119307280507029)) (node (lf 8781442908838841073806) (lf 3260771) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 110514274869385)) (node (node (lf 110510650499205) (lf 7986798663) (lf 110510650499205) (lf 110510650499205)) (node (lf 122606218076303) (lf 3416479) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819308727) (lf 3473791) (lf 12819308727) (lf 12819308727)) (lf 52232104534031)) (node (node (lf 95118293082253) (lf 62129856929839) (lf 95118293082253) (lf 95118293082253)) (node (lf 56627600613383) (lf 3227943) (lf 56627600613383) (lf 56627600613383)) (lf 68723839311917) (lf 1753300)) (node (node (lf 97316510998665) (lf 138554908639444) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816082649227) (lf 3211591) (lf 102816082649227) (lf 102816082649227)) (lf 55530505183301) (lf 123709622395033))) (node (node (node (lf 1543577607) (lf 1144036915261587614) (lf 1543577607) (lf 1543577607)) (node (lf 50029859659787) (lf 69826975227999) (lf 50029859659787) (lf 50029859659787)) (node (lf 132503030833321) (lf 3506539) (lf 132503030833321) (lf 132503030833321)) (lf 43435877294091)) (node (node (lf 2885787659) (lf 7584161893) (lf 2885787659) (lf 2885787659)) (node (lf 4362330137) (lf 3391755) (lf 4362330137) (lf 4362330137)) (node (lf 3825655833) (lf 2064508) (lf 3825655833) (lf 3825655833)) (lf 131405666967695)) (node (node (lf 43431850270731) (lf 132507192090831) (lf 43431850270731) (lf 43431850270731)) (node (lf 819750800968704134) (lf 3391789) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356146207) (lf 14832803989)) (node (node (lf 10182836931263069331460) (lf 135805122822326) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 59927477723173) (lf 3342667) (lf 59927477723173) (lf 59927477723173)) (lf 117111478853765) (lf 53332555817037))) (node (node (node (lf 11208417415) (lf 1153045214564942032) (lf 11208417415) (lf 11208417415)) (node (lf 4093878299) (lf 9445881521099734106334) (lf 4093878299) (lf 4093878299)) (node (lf 168229171806260) (lf 3162487) (lf 168229171806260) (lf 168229171806260)) (lf 128656552321162)) (node (node (lf 13624369291) (lf 8255299691) (lf 13624369291) (lf 13624369291)) (node (lf 10625756967207314882584) (lf 3277077) (lf 10625756967207314882584) (lf 10625756967207314882584)) (lf 106115288703129) (lf 8781650092016033906830)) (node (node (lf 81605370723237347941498886) (lf 9372026984762366017710) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 10920940896786378440712) (lf 3326259) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 106115691372719) (lf 14564384967)) (node (node (lf 954862087519248516) (lf 1693417238545760312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 95119165653132) (lf 3277139) (lf 95119165653132) (lf 95119165653132)) (lf 56629748359175) (lf 105181121531399715726983196))) (node (node (node (lf 40134925950981) (lf 7852630117) (lf 40134925950981) (lf 40134925950981)) (node (lf 120956816408724) (lf 1157564759124345056) (lf 120956816408724) (lf 120956816408724)) (node (lf 12416622757) (lf 3195259) (lf 12416622757) (lf 12416622757)) (lf 100344827939107644646129676)) (node (node (lf 24740957888517) (lf 68726792478797) (lf 24740957888517) (lf 24740957888517)) (node (lf 125906229469349) (lf 3522845) (lf 125906229469349) (lf 125906229469349)) (lf 12819325083) (lf 132505178579089)) (node (node (lf 113811198697607) (lf 132507124760752) (lf 113811198697607) (lf 113811198697607)) (node (lf 32438747504683) (lf 3244351) (lf 32438747504683) (lf 32438747504683)) (lf 4362592317) (lf 53332287332425)) (node (node (lf 118208171532423) (lf 138555311341754) (lf 118208171532423) (lf 118208171532423)) (node (lf 91277957943849737030778894) (lf 3211615) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1035945575462789254) (lf 1826911))))) (node (node (node (node (node (lf 141837671120900) (lf 69825498701911) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759301641) (lf 68727732084797) (lf 31337759301641) (lf 31337759301641)) (node (lf 131403519221903) (lf 3342687) (lf 131403519221903) (lf 131403519221903)) (lf 40136939708425)) (node (node (lf 79790579942186610048679940) (lf 16443547845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6375596047) (lf 3162371) (lf 6375596047) (lf 6375596047)) (node (lf 16443154581) (lf 3342715) (lf 16443154581) (lf 16443154581)) (lf 121510062301325)) (node (node (lf 81000833945388945089052676) (lf 62129722662957) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 810742502202318980) (lf 3277089) (lf 810742502202318980) (lf 810742502202318980)) (lf 1126004372998013082) (lf 8855446076609906966728)) (node (node (lf 1187857) (lf 8389566549) (lf 1187857) (lf 1187857)) (node (lf 58826892337163) (lf 3473729) (lf 58826892337163) (lf 58826892337163)) (lf 141300197744825) (lf 6510288969))) (node (node (node (lf 11074084997) (lf 140202833862871) (lf 11074084997) (lf 11074084997)) (node (lf 119307280490633) (lf 1153060609606975708) (lf 119307280490633) (lf 119307280490633)) (node (lf 106114751783085) (lf 3506533) (lf 106114751783085) (lf 106114751783085)) (lf 119310502109321)) (node (node (lf 110511187435657) (lf 16040911047) (lf 110511187435657) (lf 110511187435657)) (node (lf 122608365592719) (lf 3522821) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819292311) (lf 1277980) (lf 12819292311) (lf 12819292311)) (lf 61029271330831)) (node (node (lf 112711552835717) (lf 69826572574767) (lf 112711552835717) (lf 112711552835717)) (node (lf 10846928735012546469894) (lf 3408169) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 68723570745373) (lf 6241820741)) (node (node (lf 936828446616682632) (lf 8523800679) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1053937981860438154) (lf 3375433) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 55531042086981) (lf 6241869899))) (node (node (node (lf 4764852231) (lf 1585320401457348696) (lf 4764852231) (lf 4764852231)) (node (lf 10404369013426501156891) (lf 14093884496544902529086) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 132504104607913) (lf 3441009) (lf 132504104607913) (lf 132504104607913)) (lf 50033081278475)) (node (node (lf 5033385995) (lf 57731139051561) (lf 5033385995) (lf 5033385995)) (node (lf 1946361873) (lf 3211535) (lf 1946361873) (lf 1946361873)) (lf 3825639465) (lf 122609439694991)) (node (node (lf 43432789811215) (lf 140203907735759) (lf 43432789811215) (lf 43432789811215)) (node (lf 1384489) (lf 3359023) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 1761367)) (node (node (lf 86321931657349) (lf 7986815033) (lf 86321931657349) (lf 86321931657349)) (node (lf 11068532857727317475340) (lf 3490125) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1026937276964864197) (lf 68725718605853))) (node (node (node (lf 13745036271623) (lf 876647) (lf 13745036271623) (lf 13745036271623)) (node (lf 6241361933) (lf 9408965512754617893054) (lf 6241361933) (lf 6241361933)) (node (lf 1482805) (lf 3309943) (lf 1482805) (lf 1482805)) (lf 42336231399437)) (node (node (lf 24740152582155) (lf 109412288176133265261412394) (lf 24740152582155) (lf 24740152582155)) (node (lf 29139809902597) (lf 3227927) (lf 29139809902597) (lf 29139809902597)) (lf 833265998702641304) (lf 123709085573321)) (node (node (lf 87420906365063) (lf 1657386792662171752) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318121824393) (lf 3473719) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117023) (lf 14967038103)) (node (node (lf 10256632915856673923078) (lf 68727732002907) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34637770743823) (lf 3424599) (lf 34637770743823) (lf 34637770743823)) (lf 12027736550504451858438) (lf 123709890863261)))) (node (node (node (node (lf 9262121092) (lf 69825498701855) (lf 9262121092) (lf 9262121092)) (node (lf 48929945329673) (lf 68727329366109) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015105904783) (lf 3473761) (lf 105015105904783) (lf 105015105904783)) (lf 48933166948361)) (node (node (lf 92918464454791) (lf 1892455) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696838159) (lf 3227907) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825655847) (lf 3441021) (lf 3825655847) (lf 3825655847)) (lf 936861435992506508)) (node (node (lf 112709673787531) (lf 68726792429645) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682631049348) (lf 3195173) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 33539064438813) (lf 8855446076609906933904)) (node (node (lf 1224988445433233416) (lf 68727329300565) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994520702001000833034) (lf 3178821) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1153027620231119024) (lf 103971162662587912732344344))) (node (node (node (lf 13221601413) (lf 140202833862815) (lf 13221601413) (lf 13221601413)) (node (lf 972878684850667668) (lf 2089087) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97318524493969) (lf 3457383) (lf 97318524493969) (lf 97318524493969)) (lf 936859236700815496)) (node (node (lf 7379382255801213173892) (lf 1108016365720617126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 999903581552459918) (lf 3424519) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9076653869361651826838) (lf 1425454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12322920488879339945998)) (node (node (lf 7527046280383705464964) (lf 61030076637231) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218610196615) (lf 3522857) (lf 96218610196615) (lf 96218610196615)) (lf 1564735) (lf 102762974726248130400518164)) (node (node (lf 936845489248239752) (lf 7986798647) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33538124898341) (lf 3490121) (lf 33538124898341) (lf 33538124898341)) (lf 11953868503918762827780) (lf 8255168603))) (node (node (node (lf 9597689991) (lf 141302345490641) (lf 9597689991) (lf 9597689991)) (node (lf 102815008792731) (lf 141304358985951) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320616) (lf 3539313) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12175328513094859710474)) (node (node (lf 10403029131) (lf 7047028777) (lf 10403029131) (lf 10403029131)) (node (lf 6509797393) (lf 3375377) (lf 6509797393) (lf 6509797393)) (lf 4362543129) (lf 131405532684431)) (node (node (lf 43433863536651) (lf 140203773485231) (lf 43433863536651) (lf 43433863536651)) (node (lf 57727112241161) (lf 3506479) (lf 57727112241161) (lf 57727112241161)) (lf 69823216607263) (lf 6376054855)) (node (node (lf 117108257235077) (lf 7852466233) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318390292621) (lf 3440975) (lf 97318390292621) (lf 97318390292621)) (lf 1026937276964839556) (lf 68725987057741))) (node (node (node (lf 40133852209159) (lf 1925351) (lf 40133852209159) (lf 40133852209159)) (node (lf 85837127663780156267462668) (lf 141304358904033) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7852204085) (lf 3424633) (lf 7852204085) (lf 7852204085)) (lf 59929625468997)) (node (node (lf 42334217674763) (lf 16846250187) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528357404677) (lf 3522841) (lf 55528357404677) (lf 55528357404677)) (lf 8254890043) (lf 123709085573265)) (node (node (lf 113810124972175) (lf 202317723697256) (lf 113810124972175) (lf 113810124972175)) (node (lf 6789194545579406164104) (lf 3522875) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015642808479) (lf 9076798002144061472918)) (node (node (lf 10256777044239291965446) (lf 13946306040904549089338) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 61026049777679) (lf 3277145) (lf 61026049777679) (lf 61026049777679)) (lf 113812943986823) (lf 139103053717661)))) (node (node (node (node (lf 2483134469) (lf 69825364418639) (lf 2483134469) (lf 2483134469)) (node (lf 84628054252196339615170568) (lf 14020088513050675347548) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 131403384938639) (lf 3162467) (lf 131403384938639) (lf 131403384938639)) (lf 12101532526851584983048)) (node (node (lf 110512261111943) (lf 7986864231) (lf 110512261111943) (lf 110512261111943)) (node (lf 105014032031895) (lf 3318163) (lf 105014032031895) (lf 105014032031895)) (node (lf 3691307031) (lf 3383707) (lf 3691307031) (lf 3691307031)) (lf 1695823)) (node (node (lf 86321394720901) (lf 1957999) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628003282983) (lf 3326245) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977629) (lf 745559)) (node (node (lf 97316511015049) (lf 139104664461493) (lf 97316511015049) (lf 97316511015049)) (node (lf 96218878664843) (lf 3293509) (lf 96218878664843) (lf 96218878664843)) (lf 140750441873584) (lf 123709622493385))) (node (node (node (lf 7231862348606289805445) (lf 140202699514015) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1269787) (lf 69827243663455) (lf 1269787) (lf 1269787)) (node (lf 132503030849681) (lf 3359083) (lf 132503030849681) (lf 132503030849681)) (lf 1663051)) (node (node (lf 7379454317793767399556) (lf 7047274569) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4362330141) (lf 3260681) (lf 4362330141) (lf 4362330141)) (node (lf 4362543159) (lf 1687630) (lf 4362543159) (lf 4362543159)) (lf 114912858267791)) (node (node (lf 1171471) (lf 69826438094895) (lf 1171471) (lf 1171471)) (node (lf 100617059360903) (lf 3309867) (lf 100617059360903) (lf 100617059360903)) (lf 35738356211759) (lf 14564368533)) (node (node (lf 46732801155093) (lf 140204310323415) (lf 46732801155093) (lf 46732801155093)) (node (lf 59927477723179) (lf 3244363) (lf 59927477723179) (lf 59927477723179)) (lf 125907840344261) (lf 8255135771))) (node (node (node (lf 10134610055) (lf 141302345441489) (lf 10134610055) (lf 10134610055)) (node (lf 102265051635850) (lf 140204578824415) (lf 102265051635850) (lf 102265051635850)) (node (lf 450613) (lf 3277173) (lf 450613) (lf 450613)) (lf 113813212455051)) (node (node (lf 11476787339) (lf 8255283307) (lf 11476787339) (lf 11476787339)) (node (lf 6510092313) (lf 3490065) (lf 6510092313) (lf 6510092313)) (lf 106115288719513) (lf 8781587041621250719886)) (node (node (lf 43433863667727) (lf 131407143362735) (lf 43433863667727) (lf 43433863667727)) (node (lf 10920940896786378440740) (lf 3227955) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 106115691405487) (lf 5839052823)) (node (node (lf 117110136348821) (lf 1693418338862694456) (lf 117110136348821) (lf 117110136348821)) (node (lf 96768634470564) (lf 3162451) (lf 96768634470564) (lf 96768634470564)) (lf 43435608825863) (lf 51132995575837))) (node (node (node (lf 40133315338245) (lf 7852597349) (lf 40133315338245) (lf 40133315338245)) (node (lf 121506572181645) (lf 141304224686273) (lf 121506572181645) (lf 121506572181645)) (node (lf 7852171301) (lf 3539321) (lf 7852171301) (lf 7852171301)) (lf 12249052438445024641036)) (node (node (lf 24740957921293) (lf 68727060930667) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119098552453) (lf 3326235) (lf 95119098552453) (lf 95119098552453)) (lf 8254873643) (lf 114912724066449)) (node (node (lf 113811198697611) (lf 141303419117745) (lf 113811198697611) (lf 113811198697611)) (node (lf 828759099802173576) (lf 3309885) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371810785588751548590) (lf 5973401673)) (node (node (lf 118207768879239) (lf 140204578791611) (lf 118207768879239) (lf 118207768879239)) (node (lf 11142328842320922066958) (lf 3473755) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 127008023109831) (lf 1135030266232471708)))) (node (node (node (node (lf 4630814725) (lf 105784551419033653416149022) (lf 4630814725) (lf 4630814725)) (node (lf 101715094462601) (lf 14020088509751603462204) (lf 101715094462601) (lf 101715094462601)) (node (lf 8781505959783715651726) (lf 3309923) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 114912455614601)) (node (node (lf 92919001325701) (lf 7986798631) (lf 92919001325701) (lf 92919001325701)) (node (lf 122608365592731) (lf 3424517) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416639143) (lf 3506559) (lf 12416639143) (lf 12416639143)) (lf 61028197556239)) (node (node (lf 112710479126669) (lf 69826572574823) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239724199943) (lf 3260711) (lf 30239724199943) (lf 30239724199943)) (lf 68723839311901) (lf 1744981)) (node (node (lf 114908697043081) (lf 138554908639412) (lf 114908697043081) (lf 114908697043081)) (node (lf 129205167055019) (lf 3227975) (lf 129205167055019) (lf 129205167055019)) (lf 42336097181701) (lf 1008925627905638600))) (node (node (node (lf 2617319431) (lf 1843297) (lf 2617319431) (lf 2617319431)) (node (lf 50031738740763) (lf 69826975227967) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766673) (lf 3244399) (lf 106114751766673) (lf 106114751766673)) (lf 58829979623499)) (node (node (lf 5033271307) (lf 62129454227529) (lf 5033271307) (lf 5033271307)) (node (lf 6509813785) (lf 3522827) (lf 6509813785) (lf 6509813785)) (node (lf 35737953542185) (lf 2080894) (lf 35737953542185) (lf 35737953542185)) (lf 122609439695047)) (node (node (lf 17043571204103) (lf 132507192090799) (lf 17043571204103) (lf 17043571204103)) (node (lf 1035927981531660455) (lf 3440941) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956079) (lf 16443416773)) (node (node (lf 10182981046451145187332) (lf 7986913385) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 59926403915789) (lf 3375437) (lf 59926403915789) (lf 59926403915789)) (lf 125907571875973) (lf 68725987057755))) (node (node (node (lf 13355901063) (lf 1153045214564909264) (lf 13355901063) (lf 13355901063)) (node (lf 33537051025421) (lf 9445881521099734106302) (lf 33537051025421) (lf 33537051025421)) (node (lf 1499317) (lf 3211639) (lf 1499317) (lf 1499317)) (lf 128656686538890)) (node (node (lf 13624500363) (lf 7449960523) (lf 13624500363) (lf 13624500363)) (node (lf 1351717) (lf 3293461) (lf 1351717) (lf 1351717)) (lf 101716973658265) (lf 114912858317001)) (node (node (lf 81605370723245044522893318) (lf 8855513644349823500462) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920940896786378424328) (lf 3424565) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115691372703) (lf 16577667287)) (node (node (lf 1237015) (lf 2056315) (lf 1237015) (lf 1237015)) (node (lf 96768634421388) (lf 3293523) (lf 96768634421388) (lf 96768634421388)) (lf 56630687948871) (lf 123709890928845))) (node (node (node (lf 22541666230281) (lf 7852564549) (lf 22541666230281) (lf 22541666230281)) (node (lf 120956816408716) (lf 1157564759124345024) (lf 120956816408716) (lf 120956816408716)) (node (lf 12416622741) (lf 3219847) (lf 12416622741) (lf 12416622741)) (lf 12249124504285601103884)) (node (node (lf 42333143932933) (lf 68726792478765) (lf 42333143932933) (lf 42333143932933)) (node (lf 125905424130181) (lf 3490079) (lf 125905424130181) (lf 125905424130181)) (lf 16845889723) (lf 132506252353737)) (node (node (lf 113811198828687) (lf 1153054011731607728) (lf 113811198828687) (lf 113811198828687)) (node (lf 25841543503883) (lf 3350935) (lf 25841543503883) (lf 25841543503883)) (lf 4362592313) (lf 6510288981)) (node (node (lf 963870386017198214) (lf 139654822969530) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 97318524510351) (lf 3244383) (lf 97318524510351) (lf 97318524510351)) (lf 1035945575865442438) (lf 53332690034767))))))
set_option maxRecDepth 524288 in
private def p700462 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c143768ca3107a216c53d82c1196138ee1178ca49c7320b442c4e378c7218ec6f5c71910d237ac5ee4e358b32198c3a28983143d298e4178a629c6724a44b44e3194c632fa717c0e301f638b61ef8cac9c57245448782f29c53228444a86189c4f245429183cc9c4b0c4c2a583fa9c470df42a283f89c43204431c86ae99ef0dfc1fc4ae383de264c67b8ae29c3f32ac70ec5970b2615646764e1b983a264c5498c569c3330744344c1b983621a270bc82d196d38562e986b09c2713742324e118ab2093c1564e0f8c7218f468945958abe1652706c311115d382e117802503960744058800d009e381a704c5590b21381e12b84650abe0aa2702c1ab035e05846b24e038fd61c72700c1a512ee069a6ffc4cf196137f604a80a1001d2b7e54b8ade9bf717a40038b9d18fe2a2a6fcc71f0e392d765ae871915362f825accb5908b937de003815f151631fc563493f887a24fa6cbc4311b2d334e34a86910052334a532ca65197d2a46548845c9beb094c2834db382c236ca6f9c951195d2c065548b009533001c54d8a9892a7254c65f4df1951a2e726f7c8a910e115be2b784649bdb11744348b591bd7310460e4de99b82041a6decdbd168d379e5518bac9bcb15d441b82b09523001c5488b58883f107c65744ad895a07fa6dbc24d04f509866db81b101c60a041308ca69bc724a44b64de1814a377e2178dd694bf297c65f4c1f8dca376a54aca95180a307a66eccdd196934266848caa9bbb312c5e84ddb82de069a6eccadf180a31626ebc16d0349363e50d8d8f143d37566388baa9ba7038c6e8c281194d0cb62128421083e0cb41ca84649b7f16cc0038dbf171d36de65c8cb105b236da371c6e3196d37264058a4c927f251449f887105f237241b84dcf9a9a2e026bfcd7f0385373637186550d1d372e22e8a9b16b9372620683d88e4b1c943ba8bd797ae070a6e3cc091b8b325c5e54dc380820d626e0c007158236fe63d8a869b7b325c5c04dbb924a25b26d5cdab011a06ba6dbccb1099e36da1ccc399195d36e636a8cb69b6f328c65281b1196212c4266822b1956029411a87310ec21c7269ac08d1a6935666d88d589b6b249c4b54db382ce003a6b2c08f1ac936c6398871c94c3298453188a519b536be1fd896b1b5b2d1c64b8c429b5706ac0d781611a6936a6219844b088a32bc65d8cab124e369e465896699bb337465b4da5930232ea4bcc97919752bd66028af49b471bfc6594da18ee21e3442f87011965367e09b8157035610dc6574d9d955a2b3a6c2c2491b0a1c626cdccab065a32ba4a3c917128e1abc65b4d99862a0fca547ca8f000d365e4a4897a9b2b156c2b084649b2729dc4c04d918c36185444985e89b1f235c4f74d8d927a250c4384af795362bda6c5cb710a5936266318bda9b0f2f2c64b8ba69ad325046b44d8597b6318c5784c7998f631e26c1cac1020d36066098b888e071c0c6594b5396a611726bfcadd1afb2a440034aff954a2bfa6bdc831128e1b4a5ebc71915b631ec5eb4d79845a128411a4d77928a24fc4384d75815632aa6b9cc7f17f935c651788389adf1db43b282ac9adb303c56acc4b15a92e2e5548b8a9657312c5954a8995122f5c38c4d6b931211726b4c93b10e1359e64b8b469acb026c0074d6395e235866318b569abf1c6c3f94c49989631226aeccb7128e32ea6adc2ad055e059c0ff4d59845e08d402882009823304c6084d579892312c5c34d55904e298453288e913f9354e627835d165f2aa45974d51943a292c6a7cc891a9b325c64a4d4b8f2608ba6a4cc8d1915351e04e8cb29a8b25bc6a1c8471a8331246258c0e9a7f277c69eca61197d34ee3fe880b055e05bc65b4d398e6234de3ad871c9a6b0264007422b89621334698822a9a672e0c2c14d31814a32aa697c53b0b0534b6466896e9a5714bc2a08ca902da0ac2694c5b90c69349e251849d14c1349638e8d1d0fc632f428f8ca69a47046408d8cad121a32d2690c82b12b205c437786da9a3f0f546564d11922e2494688841e836b15ac0da4d1d8fc21c7268dc82b12b2298a687c51b1a1e0bcc5a98d1998f62c3268bc22b194934564a789f114bd06d62b88464836706cc0da8cee9a27167c2cd8cef800e33bc38c4d1182e232da687c5170a161172686c16902c6003a685c43d13013426224898092ab253c4aa88709a0f26144ee4b4198962d022fac6350c6616dc2dc88710bea003a682ca1f13ba322c6468c6c9a0700dc00745658aca32ba680cc8d178133fe4ee89d7116226d24bfc97f197533f61bd83c899f7307c4344cf986fa0fe2671c7d319c633845eb8cf798f6314267ac87d11020f32679c007152e2a52678cce3000e33be5ee8a9198822a4252eca5d197d33b626a84db08c933ae49f8cae95f3323457c4ce991922772673c8cb13b917c631986350b6a16dc38e85f10b7217cc438800f0cb20382672c7910f2e1c72671c7c10f9a1c62670c7291325337e086839707b1337632a869099b712b40fa89bc99b31d0c24389a299af23243c389d2866332ac1988cae99ab1b7c2dc86d319a7195c007437586ea32aa668c8c90f0e184a667c5eb0b761c72666ccab195a0be41ef4ccb8dee16dc34a4cc981b2197a1ffc3dd07be0ffc1d54cc78da61b6c06c865c998b24344b74cc393ba274c24889b49983186c30980410bd1) (ReplayFast.packedGroup 6 0x2a4c05b812900462eac2e5871f1ce639dc4168a2d197a32dc3a0873310e610ac4bd886d10d6216c417896107c209f414f8a97155b164c6584a97905a2a4c5168cbd0e66216c4178cbf0ffa02dc09480231756172c38f8e731cee1d04439842b12f6245c4458599196a32cc055800f00a200e4071823707ae0dec5568e511cc2019471f822f195612c44678aa3152e1c62556cca300ca2c8a215cca3025232d465980e300ca11042158cb1195e052442d827d031e1ff411b8acf155a0b04654882f197e24dc5e54bab95262a8667286ff10c12a4e5378cbf14ea32f453d8cb1015602dc011800f00aa014401c8129196a038c7398e77194620b438f80651cca1e640e580951c7e09f47208745196632ac11b85990b96233c435886d10e6222c32e8e7b196e2a8c5e88a931cd6398438c4a9390e6233c73b8ca314f632c413e82371c8229bc65f8a75197a1c7c38d8bdd1526307473a8c95109e25dc71e82b11cbe0f5c29783e106f63674731818f0d3a1a8c30b8ba917562a745508bc1170a19e433b8a150b05398e5688ad3153a2a845e08bab0c2e175434c886911fa19e26cecbdd1526307473a8e4d152e32846b5c18f15b32aa456c4c9594de32fc53a8cbd12fa39b42158caf02922c8a5e8ca6f197e233c65b8aa314f632c453a8cbd122e25cc4b8896107ae39b41f0837b1cc21c6454b8b23979636740c74aa38ba61ddc4d486171cb6276a54bc8cf17ba2f7c5498a97183a2d6c6b58e4d192a326464e8aad153a2a8c5d38c3917a22c8c30b4d6b8a7614d46b58e629cf71bb436b89731296397a732ca7b196239cc73b8e7b19452c8e34d8e64816f39cc73b8ca31cfa02dc65281cb050102de7398e77016e1bfc10180b516460db473f4e85974e185273fc43d07bd2c8e05b86ff1ce639dc10180b5015610f413f897b087a24fc1ed88ed164502de05b843d1cfe2602741c0a3012e003a740c45f08c6127419683aa883b10746574e7f9ce639dc6518e7d850229ec65881cb1cf70b4c6524dff94f637fa72ac6d50db623ac32e40b79ce639dc0558e790502072c0ea8741016a02dc0074423884632ba5e5cbcb17e61ac42ea85d31ca939e66728799016939de08e8e769ce702ac027800f004a008c14040ab822202ac13f43d9930a287a057c8eb12f902ae0888251015611940eb82808157044406e8e7901aa39dc06d800d0016117c1ec80af19ca39cc05580ad087a0db41ea40af801a002c05784d901610f6608880dd07b239e637c869087b3117c08880d51cee036c006800b1cf2339473980ab015a10f41ed40ab8dfe339406e80d501b60444005882d039602ac43087450b76187418686d712e60f6273cc00d001620b405780b10f32072c117843d0e8a12ac2e582f906e139de3828443035539ce1268111105a1c6c73b8a6f107a39e43a28e7310b139e6006800b039639e442c4e77801a002c4168e770e8a072c4308e798dfe1c140574e7782222184739c00d00161bfc38285cb01620be47394e75925624c44344e738016003406d80b1087a0f6270cca931c31373e6e78582816f015431540b5816e002405a482d905a1d0c1404e718e322b94737cc7f17b1395671b86af1caa24ac6f54a9590d22a540034dcf9b9e3932736c7fd10b139ae40888170e3138d63328e34905b20b4011811d0e6a3942734c78d1186186a733c4850619397e43683d7164714041d54a9b95362c8a729c45d03de2d5463f8ae49c9b292c52689e113c6391e4d489a71bd536062e98e36968f0e5420c482d80460444007804f00a6014408e8ca3025232d407187430e6a019404980951966391424084b11956003c01c874313061c7c13e82371b0229ec53a8a6f1962138c65e899f197e233c245849d10e6391c15887fd105a32dc5a3818f029232bc21584210832245c1bd8e529b031d0c13e800f007236046548259058213f465884410b25360639a88610dda32dc42d87fd0e8609f411b8481096232ac4c1871f049e20bc14f8465197e122c26b8cb11c9a10ac6578149031e2d1e56b8d81168d3936232848b195639344cf830d14520f5c47889fe9c9b233c65f8cb713061c7c435886d10e639344448cbd12f60f5c48b896106f60f84729ce631ca618f472f4e63919e3974730871917b22f745468a93163630747318aad179630dc7328e37134e17544ea8e5b0c2d399635485d510d2278447e88e69cc72c94635835d13aa227c1954e618c721f0c72a867717e6325c5df4e5f9cba394c31c8d129cbb174c3bb89dd0c32396e6f38c729ca7394c72a8e59027a344c2e987770d5227745e58c9718d539663578e57831e36745e54e5593c61f0c3dc4e5397e62fd45568a9d18d62f344ee86030d5139466518ca505a60aec6588ca914f6110470e88610dfe02da726c99514ea28b25a3c8cf159e2b4c5568aa1168e2f2c64a8b2918de0d741af89dd13aa227c3bb8e4d0b0614fc29a8a3f06562c6c5468a8b16aa2f6460c845d0e320ba41738869000e191409e86ae9c9b15f42388e4d029224dc1fc86af09da0ebc06488e51c9f11741c88b5718c62cca726ccaf06562c6c5468b5508ba14242778cad1496245c49284211c9710ac65d4e498656117458d8c7f16a9391e1608ca89c8b08bc11a80511c87008c0074e41896213342678cab194a08d471fc093013e003a71eca2f1952)) (q (ReplayFast.packedGroup 6 0x32e43708cb6822b32d408a8cac821f32d40878ca2823732d408d8ca28def32cc65186f719691bee65a8cb90df6328a37accbb19661bd465a46f9996a32ec37c8cb88dfb32ec65186fd19691fc63f88ca68d0b1a1465a47e199721f8465e47ef997a1fbc65347e9994e32f43f48cb89a3b32f468e8cb890a3214465c47ed996a1fb465347eb996a1fac65e47df996a1f7c65c484b909632e242ac85519711a1e3438cb48fcb32d465c87e519791fd612d8661107e1fd23fbc83f1402096c3fb47e7996a329c3f38cb88fe7280441f86610fe51fe6500825b107e19843fc4831997e20c465b4825996e209465c4827997e209c65c4835997e20d46544849909232e241dc697107e28bc141883a9ae320fc34b8d70906732a44198cb6906f32dc65f883719510a8e1518ca8905f32e465f882f1951337e65c8e17195120a66548829197121864308cb890b3216465c485f90be32e2540ccaf1946337c656497d92fa32ea4bdc97b19751fee500825b0cc21fea53fca010af628bc4b18a7e92a32804517857b107e2a0221accaf196210d465d442d885a32c2219ccb1194610cc6574447996232ec2238caa889732ec651844b196120e64a8895710e10a0641c82b0823b328c08e8cac845b072423087ef133209f41408745019e16f46fe800f04b207c41164eaf981a3ab66388c6e9d57242c48687f1997a1fc465a42ad855a08cc15880d51bf910b6655842d195d3aa63cc87930e393a9e041807f19661e763ce8ca49d4b27cc11785909d471b9c3ce8ea190be21844128d1c9d3f11d40e14e9d8292388a72bce570d610f56297855f0ac61194657848307f20dec1ea4e6f9352269c2f387191cde2e7274dc4df039208d274cc987130a391a74bca751a3a217274ac317062a2a5236ac6570da92d464b38a9d189e3894554caa916a11a26344811b021e003c04885f30c593a4e32a86d49d2317ac36a4e8f845a3292746cc4d1d17304c56b4c8b9cfe27544e984c90f0a2d7254ec967188a2a746458e89943a287c743c9e513c639fe4c3898916b9390e0668e429cfb1f7c38e4e7b8de6339442f42a99b5601741544e79858e0b241598ca3196232a422280a91c3b06bc08d8db303592d765ae845c9c27329400682bb195205cc6d5c2a9055e1d9c0ff4d7588ca13ec2c64b479b5a0fe2550c04f0dff035c007459386ee0dc4013830e87bf0f241e6837d07020b841728dec845f135c70940b5855232a2055c3db0a0209e204ec0ab0fc61cc439e8ca7013a1bfc38286ed10aa328c6d580b7016a35d41ef8027001e0144029804f045e11f4732886b10da25ec5508bcb09ae25842328557168d0f7e04e86ff0e0a36ac05a80b701561f8c6538ca310aa1cf439885931c8a0f7a2c9c2cd1962135c26e84650b2613ec1eb4e0782e6094c2b482ae9b7b0bd42444dab81561f8c04e8705194e328c42a843d1c0d26065a38cae854f165c676855b0b25027605587e3194e35d404e80a5196229ec70e8dbd1cf2329204ecd75013a02ac3f18ca70e62260473c8dab19460b346588a7b054e397a6d5cd35021a36aa73ccd7501561f8c65387310e3632a415a82b7194632c469a8a7b021a217c5e581ab02ca20f24c0cca501561f8c65382c9196229ec4c04aef95522bba4c0cd751301317663d8c5c9ce720545eecbdd0e3139ae5d78a1c9ccb11f418642ab855632a2731c2ad1951397e53d885e9aeb02ac3f18ca70882110c732409d81561f8c653809d194635d44c08441154135d653d8aa1859a32c234acd751949027605587e3194e110c048809d014e003c652810d03220acc654419182c206aa055c1910d2a1c1422180ab03550f6648783d881571a545508a7b196202ac653810d1a6a39aa34acaa114f632c40558e5f194d06465508a7b196202ac6538e630df2397c02781910d2a1a4401480d9001d398e5508a7b196202ac6538e731cc60b34651870505920adc6528e759b5632a2739c023019a06440964a8d951a2a2c5aa800705ce1172735c2c91949399672f8cb09cc7110c72fc2cd1945029616482cd194a029465144a9895222ba728ca1d1c7b2f146258c90975f27844f18dea954b2a945d74d6388ba358c1254aa18156329c550843d1c7a1e646528dbd85920acc6de4e3d8156329c550843d10c21c147038ca29c1714fc525459589aa1652703c2b5059a36f66548e1d196135ce38c88211ae62f626cec5d5116e18626c3c90f1647167433f4aa195422c8c05a87050886260268cc6b11b0e1862685c5d50ba6307471b8bcd1a0219ea64acd01175130763578d810d611a56090869497a3346462e4b2381561e64430885b0e0a2c8a210c2a3054a10825e5c59709ba36542c94bab8c7a18e42e98cee9647328c65382b5059a32a41538cb0944f289c65e42a7816e1e642208593054e0a942ac8e0709ba382a54bc69519692a4e453862a950f1084657482d950e001a2e5cdbd07f110ae005800d016502de005800d016102ae7398e77152602ac3768d0b1cf22182055ce731cee328c05b882d152602ac21582710e8a1e6473c8ca50b960aec65445cb887a39dc6518e1d05a632c22b7ccaf0ad215ba215ce731cee02dc011827d03961cdc72840ab996e2eac4168a93145a32f405b8129004639cc73b80ab0e3e1d0439985cb10e6222c2158a9704fa096428083d6952f) (ReplayFast.packedGroup 6 0x329c0858ca2822732d40898ca68d6f1adc65b497592ea32ea375ccb319461bac65b46e7997232dc3738cb28c3f187c65946b98d7232da35dc6bb196d1b7e65a8cb30dbe32da379ccb519721bcc6594701997232cc3808ca292ef32e46d18cba8dd332ec65986e9196d1b8e65d86e319691bb665d8cb90dda32da382ccbb19721c1465146ef997232dc3778ca28e0732ec3818ca28de332ec65186f1196d258e4bb8cba8e1b20fc0c386610d2e258c3864a4f949e32fa426c84d1971213e4278cb890af215c65c497192e232ea511ca231979214e4298cb894a3294465f4a6b997e32e45358cbc94db32c465f8a6d197929a665d8cbf14d232f253bccbb197a29dc6584a71997632fc5388cb094df32ec65f8a6f197129d665d8cb914ea32f253cccb1197a29e465c4a7b996232e453d8cba94e732c465c8a73197d267e500899e937728bc4dd499d940226723d1c60104061e8a187ca0112c615ec41f8a84860f0d1c1d6830684b70eb41874135875a096c0c38661026904b612d8661030e04b2686ccaf1a1a328a098c25b075a19840c3813092bf348c651495b8d2e258c517895a8bfb18042fe45ff8d2e17fa1f0c3e112c61a5c4af495d87c2258c517895c92ab32fc4aa8cae86130d1c1d683088daf1b5c65b441b883632ba2faccb30bea32d2663c661198e32da4feca0113f927e65008a2f13f1332634b8cc892c30f8434b8a2f12c127fe51789fe94cf299c65f4d1b997e32bc65b8d1b1971095e12d825684ab0a0c12d82549a2b32bc65e8d15197d09f613e8ca684f309e4653427b84f6329a13fc27f194d0e7e1cf8cae87530eb41d443a587c20eb41d24399873232b2209c413195d10462088cae872f32b41cb8cae873b0e7465743a1874232ba1cdc39b19590e8e1f083ad07450e9e1f083ad074d0eae1f083aa945728ac65e4a25944a32f220bc417195d105620a8cae8817102c657440d881a32ba204c409195d0d861b08caa86c70d8c655436986d232aa197ccaf065e32aa1a1c34706850cee19d8cae88031004657434587c20d1219cc339195d0cd619a8caa86670ccc6554337866e32ba1a0c3e1068e0d021b3c36719550d961b28caa8af30f841418a2f0af10cfe1a383e1067d0cf61f0834706790806141820083ff080c0ff41b5997e06d465749a194022682272c2030af61392273c3470406139a271c3470af6138a1caccaf072a32b22b0ccb10ac232fa14fc29f195116162c28cb08ad732fc2b58cae881f103c657455b9962156c65f4403880632ba2abccaf0aae32c22aeccb10aba32ba152c2a51951294e5298cbe85430a84654429b853632a22c4c5891961161e2c38cb08aef0f842bd8a2f0aed15d665f8ca90aea32ba2b6ccbf0ada32a22b4cca90ad232ba2b3ccb11952159c65f45659962159465f4563996232a42b18cae8abf32c42af8ca88ab332c42ac8ca88da71b4c65b46db8db632da36ec6dd196d348665c8cbf194632bc6908cb68b8b171465a45b7996a16dc6594cd5996a32dc66a8cb28b83170465a45b5996a16d465945c38b8632d22e3c6010cc2171a2dec5bd196516e665a85b9196516ee2dd8cb28b7f16fc65945c98cc218042e446258c4a32ca53eca01107e28bc4b18a7c9507258c41f8a2f0af62a0a688cca31a2232ba1bcc379195508d611a8ca4846308c46524233846632922c6c58d196118c63188cb28c5f18bc65946358c6a32ca319c633196518ae3158cb287ff0ffc65643d787ae32b21eec3dd195928b65168cbc945328a465e43db87b632b22cbc597196116462c88cb08b1f163c65840b3840618041a380b28e171a5c4b186010cc2061c3854707907e1a5c33089630c021c1a387c83f030e1a5c4b186010e1d1c2641f81870cc2180434b87088e2320fc4b186010cc2061c388461d8c3a32ca04bccb3012e32aa054ccb3194602a4655419f833e328a0ccc19919450db61b68caa814332cc0508ca4844b0894652422184423292053ccb31946029c6524d479a8e328a04ccca301323292051ccb3014632aa04fccab013e32920cec19d19450dae1b58caa8d2b1a54659409b9956026c651408f9946023c65541a38346328a056c3470406061c056445187c2258c0c38347075a1142227c3470af60f841d68963089d0c361a3830c86170d1c1d6830a8d031a0465a46838d0632d232cc65919691976330865c8cbf1a5c32f465b8d2e198432d4657996a195c65b40b1830e18041a380b082670eb412d8661026504ae12d83ad030e04aa097c3ad0cc2061c097418187c20a0c0c3818083070f8434b8187030506960d28ca2855f0abc65442b1856232a20d3c1a7194506b60d68ca28db31b6465b45cf8cc2173a0eec25b03b9076e10181da8b9b18042e641fd83fa32a20facca903ea32921e7c3cf19590f4e1e98cac824732b40918ca6823b04746534121996a328c0908cac887732b4655843b194510966578cad084a32aa220ccad1962110465d443f9962328c21f8cac884f32b46588427195d049e6568127196904666518119195910a66568ca3085232ba41ec697145e0a0c41e418587c21a5c141818488a70f844b1857b030e0eb4229444d87c215ec1a38187075a113222ac3e1068e061c4b1857b08a906ae0d58ca2835306a465141af835e328a092ccb5024a329a372ccb519461b9465b46e1996a))) (q (q (ReplayFast.packedGroup 6 0x32c472f8cb89c8b32cc7418caa9c7f32ac6598e79196902960528caa9c7339b465c4e11994e32c47088ca89c3f32e46538cad194639dc65d4e1d996e3a446594d8d996e363465d4661996e198472a4d69997e35a465d4dab9c8a3292055ccad0156329a101c2031b5632a2154c203055232a22b7c56f195136f66558dbd195937d66fa8ca89303260465642a7996232fc1538caa9c2f32b47408caa94c732a465c8a63197d35d66ba8cb0884332a42108cae9c0f32bc7038ca8832332a40c88ca28b2b32c465485951955384e6588e1f195137f66598dfd1949164e65782031c250eb61d68593195538266588e09195138166548cb51c3a328a117cca5045e32c2701cca51c7e32aa5e5ccb1197e2f2c6524e01997232a471c8cb6952732d47498cb68c032a4c659442b996a39f465c4187868e1804101842a816f0d1c3008187016d02be0578cba9ab332d465c8e7b19650a0e65282831ab124fe6568caf197624fc655432d995a32bc1968caa9bcb32dc65f8caf1bca32a2669ccb719a632d26b2cca31aca32aa69acca31a6a32926dbcca91b6e329a2bdcca3195638146544261907e15ec1304a61997e32945308ca89b9b32dc65d8dcd196937ce6528e75194512b610184ac9bc332946578cab194637846544d97997632bc65f8d971955376e6518ca91bb632da6efccab195e328c6ef8ca89baf328c6578dd71951307e65a8cb71946307c6544da9996236a46514db3996a380c65e4da3997638046514d9f994636cc6544d259a4a32e26bdccbb197e35ec65b4d959976367c6514d29996a34a46594d559962365465f4a01997e28046aa8cb89adf35bc6544da19946368465c4947997e251c65d4d799af232926c9ccbb197a364c6584d4b994a352c65c4d5b9946080c6ad8ca89a4f349c65f4d2b995e34ac6514d3b994634ec6544d5f907e19845008d5e845732941158ca292a7254c65b4957996e255c65749419976250465f4945997625146574d5d9be632da4a6ccb7129a32fa4a7ccaf129e32fa675cceb197524f665b893d197524ee65f893b197527de4fb8cbe93eb27d465e4a5794ae32fa52cca59197d27c665e89f1197d09ce1398ca683a7074c65341d783ae329a0eac1d5194d295652a8cbe936f26dc65f424f994e093c6544995932a32f24cbc997197928865108cbc852b0a546544299853232a214bc2971951106620c8cae937326e465f41fb83f632a24ccc999197927ee5008a2f13f509661418258839f073c65241c7994a071c65341cb994a072c65341c9994e072465241d183a232920e6c1cd194907e60fc8ca499b7329466d8ca883e332940f88ca88433086465241f3994a07cc65444d99956136465246cf8d9e32da365c6cb196d1ad635a8cb68bdb32cc2f68cb68bef17dc65b4959996e32bc4ac8cbe94b7296c65f49f3997e27cc65e4573997e15cc6544571997e15c465744d79962135c65244e1994a32c42708caa89bb329426e8cb089bf329426f8caa843f087c652421b84363292111c223194917c665985f119690c161828cac85f332b417c8caa85ff0bfc6554303860632b217ec2fd19550c061808cac8c5b18b4659437186e232aa1b9c37319550dbe1b78caa85eb32ac17a8cac85ef32b417b8caa86ef0ddc65542fb85f632aa26dccab09b632c226accb109aa32aa676ccab19da32c2698cca51a62328a684ccbb1a12328a347c68f19691a4e3498cb48be717cc65941f783ee32922fdc5fb196d024665980911945025665980951949024e652809319550236652808d194509461288ca684a7094c654424d994e09346544407880e32ba361c6c3196d0a7614e8ca88d9b1b3465b46d18da232da0b1ccaf02c6328a0b4ccaf02d2328a0b5ccb702d6328a0b2ccb702ca328a35ec6bd196d05f665b817d195d05de6578177196d05866518161195105ce6578173195105e665781791951059e6518167195105ee65b817b195105d66548175196d05b66548caf02da328a3f1ccb90fc6329a3cdccb30f3632923cccca50f3232e2415ccb9197e20ac65b45eb996e17ac6594655996e195465a46c18d8232da35fc6bf196d1b163628cb68d8f1b1c65b46c98d9232da667ccb7199e32ca2f7ccb30bde32da2fcc5f9196d05c665b8caf02e2328a4a1ccb7128632ea691cd5d197d252e65b8cbb129632ba0bfccb7195e05fc654416f996e328c0b78ca8929332fc65789491975066e0cd8ca2880b10146574197832e328a217ccaf195610bc6514443995a328c2218cba887332b46588439195533966568e4b195d10c66578cbb086232aa224ccbb19561124651497392e632ea21bccaf197610dc65144459962328c2228caa887b32b465d843d1955162e2c58cb08d231a4465a468b8d1632d2346c68d1969332e6598ca3199632d242dc85b1971217642e8cb8845308a46524227844e32923ceccb30f3a32e210ec21d1949188e3118cb28f2b32943ca8cb28f2732e43c98ca48f2332e43c88cb2950b32cc6728cb88c5318a465946278c4e32ca310c62119651e5e65c879719651e86101883f0f411e7e41f86010f3d04a66538cb5025232b208fcca7196a047c6514195832a328a1e8c3d1195904466568111194d0436656810d194509de13b8ca684eb09d465341a18342328a138c271194d045e65381171945064e0c98ca28217) (ReplayFast.packedGroup 6 0x18642ea85d319513e4e1af8b3d967a32345934f9189720d725a9cc7b16a520b663d882c9f1f159c5324f8d8b6a18aa7c5c6531b131c646c48bb69f130e043294efd87f60e0477e4f879c7607747c2c233004a38ea7c1c1750db13e062ac8f809ac311746b08b729f03157c2324f7d8c563df43194f7f8cf619fc71b82e510f321e41af4f7d8052173a7bdc27f04fa00ac5174d7585b235d27bcc4b106ed2ca66388b289eef18cc31a88a7111621c27bac69111e6037c32f4f73911617325a6cc4b16993dbe16f8d1e9edb195447a4f43826e0fbc36c87fd14953af65348ebc9e67093c13e4d758f763ccc53b8a2d1aea0f5c1ed802d068e3d0c1eb87bb14ee28b41ed802d068e33b453b85969aeb1eec7998a77145228b46ba8f55001603441a38e2c9e671eec3e787d31e520f6c7168d751e4e3db41d5886d11e61a4c01a8f329edb002c06f80db0d221a4c13d86f511161d042e64f439aea1eec1ed8f2914ee28a427f8aac9e531f3c3e981289aeb35d43dd88ed1e861f3c3e981291e5225c434880df1e4e0eaa794cd7511da3d0c3e787d302521eec79484fb15593d0e3dd8a771b2628b45148f550016034406f8f6d1c5a1f4417c8f429aeb3dbc7b987bb0f9e1f4c7a481291c5a0bd46ba4f739ede1f3c3e98f7182520f6a7b7ca7712f53db67aa80db022209fa7b5c399065e0e542088ced06e20bd417c84651e4a21c27b4c6a91ecf198c30a4f65890a222412d4f618aae3d827b1c65d0dad3d862ae84649ebf15945434f5d883a2a1c27d83a89eb7035413f4f5982223d5e06b83da9eab23c428183aa9ea70e641ed4f519ea20bdc7a5800e9ea338b47a7c1110246003a7a6c39507a233b41b74f4b82223ce27a4c1231e693d1e2e786309e8b095c05a4e43809e390a7a1c6930dea3d0639f85cc9e7f33b42ae858e9c2f08cc68b873703b912a61978d7710e212a4027805b06ee128c45744a9883a385c25483d106e13cf62328f3b8aba163279cc39707b53cde0938f3585ee38b21a3c889068d3cce18684831ba139c673881ec895338b41ed82f505ee0be41ca8399072e119400788711b360ddc5508055095133366668d769e63291450289d69e5f155c2c64f2b8e822a5a794cf2b075535d617c8f291aea25f437a8f2b075623cc34985cd1e5b1d046e84f2b81b609fa6bac4631ae93ca66768f278a0209fa550c41b15422a1a792c8a506ee3c8e02884ae9e4311744f68b5718c6320278fc1470d5d3c763708f1b921225aa78cc57508453c5e45483429a23249c6884f15921e21fc50f4f13929625f2788c5ef0dad3c3e36580629e1b18bc31987330b9d3c2e69186da9e13278c50e4f07906e1b62782c085119a0d7c4b68f03965231c46234f018caa17ee2fd88709dff323459e4efd86fe3a5277dc7710f0e18d2765c2d905a20b1476581ae9de30b6416882d7058a02347784ef983ea398a77bc24d04f13bd60fa82ac9de7277c5154ef19d8237ca777c1c91dc13bb618883fa9dd704940074ee98b321a2a773caa919412b5e56b83cd18262d0a772c7870f161a52771cdd1019e09f2770c24d04f908b63cd822c9dbf01741a249d9934a260c4ec4edd80521722768ccb910b5171e2e38ed105820b4c16684df0fd2072413e8dd1049a32e46d54edb9972218276ccceb12f53ace17a8eb29d63363449e8eb09daf014c1a24ed58fde1c72769c6e91b493b4616c85c69d63265c65b45c78b8e3ac46844ecf890212141b84ecd8ffa20746cf82b09d633ac469882d714e93ac67588eaa9d9706b408b8d9e9d871ff4405880f02de1b62758c5c71a1229d47588ec29d931d6c6634ec78ee21e1c3194ec38b8e3b0c4be4ec58ffa202c36d4ec39d86171c22f88a9068a01640d64ec38b8e25f420b81ac9d83042c08b800e9d670e641eb45c78e0a0b442e34e0b926e382a2e3c7051d66171c0858117001e3aac02e82d71d7f137c657c1c91a2d171e3818eb30dfa171c23f8cae8b8f0694230827901aa0964755845f1bbe06946cf816705f6074c01b83451ba221ac3f785c69d7b35a44bd4ebb8e6e374275cc7bb1ba13ade12682ae9d6b0bd47164eb38e0a3ac616b8d309d570dcc23e83769d5304646864ea794ea3692752c9ff14553a8e17a83789d431c0c4be4e9b9c8a0de274bc7031b493a4e6bb897c9d2304640868d0d001e3a0e04881ac9d03269c5264e7d8de225f273dc88d10e130be6258c2f114539e64a4897a995319fc2cd8ca89c37386c4344e7791ce31146468c38978b312c5e24c6f98de31c464d4e7590aa06b2736c2570551399e08c8d65001e0cbc1b94e65916e276a72fc9a7148932f607181a4996f27fc5124cb3836212225aacc7f16aa1172657c48306f132a633f867b0b3a38da653ca691b2d32966c68978945f121c3a181da907f038c07d80f70fe209fa41ccaad0b2e155c6764697996e20e46574281945e1a5c41f8281195108b66598ca7194a08b465e4cbf9d56329a156ccb3194a0ab46544cb9994a3aa465c4cbb9d4e32e2658ccb1197e32f47528ca4996b329465e8cb319723a8c65b4cad996e32f47508cb887ab32a465683d5196132ae6538ca51d3632aa651ccbb19723a5c65e46d5996a1b5465b4689994632d43448cb2868f0d1c7334e55868e399204eccbb195a027465c4dff997637fc65c4d77997635dc6574e4b9976)) (q (ReplayFast.packedGroup 6 0x2e340654021971a008257ecb8d15f91ee660987b88eb3304c3ac4bc798262f1a5e9cc1317a52bee6098afa97eb312c5fa404d989601325f3cc7117cd2f6e6388bda96cb31c45b24abd98e22af2557cc71155d2a9e6388aa6951731c454548e7991a239a442cc8d11092db66468b6c8e5f32343974b57991a2d5a555cc8d15552fce64b8bf297cb325c5f24b67992e2d9a5b1cc9716c52ac664b8ab0953f325c54f48e79872239a5fbcc3d11cd2fd661d88e697e730dc47348a39862228a5f4cc3311452f9e61688a297cb30ac4514885984622125f1cc2711092f86614888497b730944424869984221a25eccc1910d12dbe60b88688f732fe43dc4b6d97ea1ee25b5cbf70f712d9e5f987b88eb32fa43ac4b6597ce1d625b1cbe50eb11cbe5f1872e8e332f8438c4b6197b61c625afcbd90e3113e65b784f896af2dac27c4abf96da13e224dcb6709352af65b2849a95632d8c24d447b96c211ea557cb5f08f511765ab845c81972afc0654aab957a032a026cab100992a9e557804c953f2aac0264021954e0082545ca9f0041001e5458006a09b33b42cb50319be6043469a900687ab15641ea4f4387da3d0a254c00d0951408e487904c9e4b24448114e619022398219ac3351e493a7649b8e9c9e3b3c743764e67885e399a314c62920613e960618fa4a017402c8034fd7887e3f5a7d0c75f1f4132f607d8cbc9a77203c69d4eb3884a3aca344c6870d1136560a38d949e7f118c79f50bd99ca3d2a695c53f1a5542ee4058e388e4b1e2c3924da18f163682115c4cf0455343e2388d0e99cf1334673508594f24212840c6e1210141e63739078a17329b45e550b794da0a9a41cc42d1071402621d90089fe710ec7f950b5884e3f22859c439054d32d653c8cb4a16310e470950af823e307a6f2c17f1bc93bc62188da49a1329a46844ecb821636da6c9c4411b252a062148a809d3f3bc4765401b80363a7a256c76d095942b62b1841ea15737cc0878d34a1533324346509d89ae157c84e50a7849e429641a8ef89f1f1ff44058f8ea1472ebc52250a182f2003a775c1131dd5427e0e5871ca13b07cc257509b8a0a09fa84cc7ed0e39425e73f89dca12b158c0bf8a86a127374413f81c7049a003a1d6c4e1075a42460e48dd0a11f05d4007508d8e621fda845ca05149142264c489d6a10f1c740ea8dd0a10b32e4656508386260d72840cedb08561e4c412885e9f3f209c4db8f9ea0ff2edc3284f998f363e6283ec5b50e3941ee4f98a26a0f32a147d8507785c60f1a83ac7370e3941ce18a8d7c9f53143c7d4507185c20d7a837c9a9149941b63dd8846a0d7096c1b95069893a09fc6e884fd08fe1192833c7470e3941962708596a0c716c44f78c79171d41863ae862e966331fc598505f9c8e276a82ecba90c35416e3b8878710bd41663168e8f0396173a82bca850c59415612c827ca0a72a1443050518ee21e2c430504f80f20b8c7c9504d8b3a0f6471e867ea097175c30c50498cfe325430d504790be1f8c822c8270e39410e13c87ef03b5383e33d8e0f0cfd41062cd861aa07f165c7fe8aaca07b26ac4ed503ba06e046c0878d0d207334d40d65037835e06ac0b18d34a06b0b7c01b503388561a32818c0911a8e189c007810f0d1940be4d285d10edd40b642e886120571d6c41e50299be2169c7374ae798c62b9a5d9cc7b1765409e65c8fb0a04b024c1978376a047261417288c5079a221459f8c71184940861c089e1125a292c77383f8a03f16e43174df190d2179c6f88c18986b179c1948ba3180a2c82468c89310d2234460b8c7b1869407618b83131bd9406e2e8862e972b31045ca50199c4a0f7a7d2c147027e3e943295017801200340978dd0a02b285c4e18a489c1b269470650138eb61e82808c987175d403e7218278a01b277c50e5007835a401c0d7500b8122351c6cf800f021a06aa7ebc11d035e06ac0b68d9f004e009468f8fd70a0209e2804c57b1fe6401e08c8d9e9fef400c69a81ad1fee06ba802c119001d400e086816503552f7e5ef8718a003262450f4fff90561b6a7fec49d09ce11842bc4ffb9a2619fa7fcc10d1fef04640b5800e9feb19ec31e863b15293fce0d681ab021a35927f8c597045e15645564fef8c5e18cc3998fed8f2a1c727f5cf810b193fa62c685590abe11940e484891c761cd44ce4fe78882158c2c6822f1fcb0e541ed4fe3838e09e27f0c395045d3f262cb8fc9045d3f7e4c385b09fbb13841bb42839abe0a0a7edc9ef142d3f6666f817b0db53f5e68f8279049a0eaa7eac8071a253f4e1278cec9fa323146834fcf8cf619fc31d863d0b3a167c54a4879910621e27e6c6531f97278450b4fc98aae2ab27e3c6ed129625fa7e2cbc9168b2e345a24fc385ca231c7c94fc18d1a09ec7dfc0330b993ef618b835c9f7706bc0d680cd026600240c24fb9809e06127c9cf9307993bf677e83f89f6f218442f8fb58fc63ece414871c9f63218442f87e31f5f209438e4fad8e5a00740e24fab8a223ea61be83c89c4f0b847134b5b96b611727d3c62b0c6a01542ff4fa595322ef26b6c1491016063c6b688469f47072471d4fa18eb63e7e52e8a6509fe27f27cec7351a6d3e6e3178e430d193e6637a8f8c9f2f09fc13e802b03b53e561898a909a17342c3584bc1804604ca5d6cc0b181e32346258bc1175a) (q (ReplayFast.packedGroup 6 0x463428e8582a31b2e147568b811ace44bc29f86fd1d06450c0d58ea70af604dc6cf816f1fa200448c5c9371df945661bc82f71b3d371e74186fd22b238146e3816d0ac606ac087812121ee014c0288a87083202d4675917f8a020ea26e3c6fd1d0642ac8978dc722bf0b2c08f4dc79c0a42ac3c4857b0356061c09b816f21b6202c49b868f152e18dc3dd86af1b8e211a855d0ab1c0944ce3df8f089eb7195c6c685b70d1d3a0e37e917f22fa457c37e8f5b1d0644ca8c4c9311d0144ce37e915f23063d6e8998f5aa30f432c0d64f5b8dfa457c8bf82b71eb5442606c91089eb71f9c86c81af035602447ad8184a30b27945254e83823643dc6868e8291af391c47188d6a30706bc0d591819a8e3432895d12b046545fe8b4917e9897312c6c6517fa2be1bf40d782bf014d323664690caa2ef27b40f68aed190d457e8af86fd22ee45f653d8da4a2f7209421590d2a2f321743428db8a2ef457c37e82b7057a047c3f381af035634d406c8690a2eb1f1c7845173811a06b2732cbdf1c8e399467d517193ba3a644ed516f86fe03ac1e4516d930e1f6450f516b932616cc5cb8c58a2bf457c8b4c2b9023d235e46b83c8a2bf1bf48af81aaa2cf30c40d7515fa25e1bf48af82bf035e40dc8ae809901b21a3c34887390b9a4596436886b12c225f28b1c009001606128b0c033152d457e37e8165057e457669a81aea2b735f43e587bf17b9456637e8e9ea2af0b8c1e6506b9d5641aa8aac9831a09454e2e1871c9c1b0d7470689daa2a32b84634514f905e21728a6c5e91746319a8a5c029004e1a3c881d1031a3d45262998539228f372c63489b4a2730c4c89c514582de3c1a897c6fd225e29bc6d2512f8dfa3a7c8975143899e13346988e04a283147428d87f0a27f1e2c0538efaa27b0e041e2513b91ba287289cc317136944de4a4897ca26b06bc0d581631ac944ce15b811ea2630b8c1af512f8dfa44b65388da4a2573a3c26e81dca25310ac41391278f26217a892cb9516b1448e485896aa24329cc153511f94e63b6a88ec71b0e6620f442c511b97762cda88cc5571301397e679911719f6278c72f511795322ef432851159832178454751138ee218b2888cedb10ba2184413910f8e661e8a886c0810f1a441a885c8cb1b7512be02c8057095d3c8e0298f22a21318cc00785f30e39441e464861aa1b7013c86d51058832107c454895aa20723cc32f51018bd638743ad862ca1ff248c48e8cfaa1fb27cc51450fb8f9a1f0438c4c7b8dbe17bc63d412b8012003409550f98012003409586e502d6023c0d650f78236043c00750f592d20f7c879cb45189d43c64a9894d10e143be1e383c501d6143c54850ed80ca06ba875c3fb06ba2ca45a550cf920e0b9486750cb82d605940074d419a8225b261fccf3153233ec4f48718927324e460c8c3e9e7f1cac2d94cd58dc21a4432b90cb1e7e391466a8f7298831b7c36986db0cae391462050e98fd6325a873c8bf11663862872c8fb21c724744b550e19ba209fc0e4825108c90eb61b8888b0759437e4308fed10bd43760b581650d1e436e014800ea1b306ac0d7816b02ca435e6a3800ea1ab06ac0d781651ac9434e41286c50e3a1ccc34550d192062614867c96717b6311a865c69121961a4466e8657150a17d26f7c37906ee222c6f750cd801e21c43b088a900c5432e36286c111d62a5c66985b70b6a189c02888710e3a22943b750c985be00c41af84b10469415e82b90c919aa1b4c2f5842b0d221a2c066802f001d335686486c3150a335431650c980b6432282bc8250d8e415a864ca850c65431e464896e8d071a0c2f785eb20ae034c0078a851a51415e215907d0d151a0e36b868320ad43163bd90c39352276a860cbdf17ba33ec1758d7ca17f1a4436c8fed904a10aa7cfc42b0e3a170c54b4f739e7e1b6c36c85ef0bd6195c007842b1ed716e454b4f3f904a10ac733c71d192f16d454b4c8d8b721a3c54b86c318ff1fdc398862c98fb314c31a4c7b8dae1a0c629862c98e30454093800e98c700d47b94c618e662a5a62ac05906ed310636186c7188233543174c538f363fb2620c0590bde3104625c5b70c5d310632a88710c6618bc45785b5187b1d7c38e4c3b8b6a1e6c3164c398d1e1a442da87f6986f16cc619c9b518ba2e3a618c0271c5930b66b2800f119a351a118c6db00aa17e402f82311857074438e4c29872a309e676858c984b195c611c6910db21b5c3b19098867738b41178e55038e02aa19cc33b0672003c1808464895310f42544c21884e3daa60dc86f1f3d30160868e6696ff10b479f4b7996fe2de2585cb7f16152aee5bf8aba95c32dfc5704b1796fe2c5a59ccb7f16712bb65bf8aec97bf30145ef4c03980a300a5ddcc0517752e8e6028ba2972f30145cb4b09980a2c22566cc0515992b166028ac49573301455c4aeb980a2baa5dccc4117712e866208ba0962731045894acb98822b2a55bcc41156d2cd66208b34963f310458f4c1998c6306a5b0cc6316c11176631845c951f318c5474c1798c63182609cc6318a92e7e6318b9e9727318c5c94b1198c62c4258ecc6316392f6663f8bd896bf31fc5af400798fe001a5fccc7f18f92ed663f8c52973731fc5da4b9198fe2e42587cc7f161d2dbe63d8b6e971b31ec5cd4b1998f62c6227ccb8d09f111ee5c6847a8197) (ReplayFast.packedGroup 6 0x30246a48aa915b237746a6818f0d62039c07985d723d624dc4059021237e0fe2901c4e10f7648042c6515b8ba6175c8ad5201a1223e028ffca71155947e6270858ca37f0ed48df518f83220b640c882d5231d47b64d58b5aa31f06448c782cf1dd60b0c8f1c56303e247b28c7c23101c61b8c3c381910292463c4678083031e2b3c5698ad51ace37547568c0f0c32174c16191cb919e05243c391d31fe229c48dac80b126e3a744238e250f7e471c73f8dcb2363131c4ee518f83220b0c8c74cf18d620fdc2e9837f19e1463e0c882cf23610e961c08e188463064416a8231236a0e948e591e3119e463c3c38fe7032205246ba80831fe229c44058937108e38b460a83db05be2cbc554837b06be0fe425891eb8a5e1632118c19105aa06448e591e3236a463c1678ff11c5a47e42c38f81060607241808d8d04f23744126829f0536426400786db0eba08c28f1d1cb03220b3c09451cba36a06448c782d5059e47ac8e591d98ac6478c8ec817902e63f8c00751fb99d625f28ecc0b503ea48028e5d1eb236a463c0c882d51fe229c48e983a50106233c3c391d90292202c49b8def1a32039c07985d30bae2a648e38847181e37746f386af0c3618dc8e551d9a3d6463c8da819105aa474c1678ff1074a020c3c391d90312039c07991ff23f347e48fd81f5052a480684c827ea3f705d40bd800f038e47ec86d85c31a2e47bc708822ea3f71a3c36391faa3ff29c4467852f0b0e3e0423381c91ba209e43dd9099053e0a5c14d87471c761d7436d89171b1a21cc77e8b49169635245948dd523be0c548758359097647f61dd83bf1d1147668f591b5231e064416a82cf1fe2474c1d28083119e1e1c8ec91f9026e063c5698dd50c3616643478a970d8e42640fa91fb9c2247828fcd1f521321c748fbcf2d152d47d60fa88330561479e6c691e702f61b240ba868f23e7171400751e7a3ce17042e291ef055e0ac412691f183e2003a8f7c8330e39479e3478a970d8a42640fa82b0a3b329c416782d50106233c3c3852f0b0e3e040e48dd104f21eec84c829f052e0a6c3a38e3b0eba1b6c48b8d8d10e647740c78acf15a62b546b38dd5181e0fec77e8619108e012c8ec51dd9f02119c29780830f0e050409d91dd181e479c6f391dea3d7064416782d5236a463c77581f123d6158c8f6c17923c947ae07191b5231e064416a8ff114e20e9404188cf0f0e47ac0a4880b126e46460c78e5915a62b5431b8dd5181e186c4238599232147ae0c882d5231e0b3c77581f1236a3fc453891d3074a05ec8f285871f0232bc0e4805523d21b5c36d8685053e09f28f4cf8108ce14bc07180830f0e245c6c6887323d2063c5678ad31ace37547118e2507f20fec5ac83811c5238628f4cf8108ce14bc1678eeb0072038c04188cf0f0e04ec8ee8c0f1bce186c8f3882d23be2e3c38985b2a3cf1e1c4678c0f1bce186c6048d4d0b46393440391d9900247628f2c0b523c7093c8f0c22f0b19477646787870a5e3e042338dbf108e201c40091dd19e62a6438c898723be2ea46f38d4918e6274c4d38a3319f623fc50b51df800e2e7467988cf0c32186c8ce85e918ee31ac4d388a1165e3534523835d13ca12ec5ad51dd919e0b8c8ec8ba917623bfc597835f06b212ec18b91db87ca0f0c1e3851111fe37b28ecc2e3119e186430d85a317ba2e842f48867134e22841ac8b251656359c63983f51cca274c1be84bb1cfd36fe467878710821f2c7268c991942326c77f8b2f1baa186c8ec82e31b7d47661ac83e523af0f0c50a83c6a3ab07c405a51d394ee3fc28e8ca711fe10e968da918f03220e9416a91cf859e138409491cd9d6a3faa8e5c5990d1d47264c4912d93ca27846f65095836209e21d2d1b5231e064416a83a509c246ea1d6c94b21290e968c791b5225a064416a82cf236213843c383a5101624dc0a4897d2386380c04f83ad0f761fb44238c0f1bba1abc31b868f0b9a1966436886b12c10eb62708691152e19641d688a912c1471e3e587bf0e31470e1bc837711522584475868f0d221ce46314def9cb2063c31b8ad50d22303c83643a59bde380c0498175049a195c0708cd3184623b484c83a5106607d47084def89c225f48e1893d1bde1b2434751b189c23bac0f880931a2e08cc62a873723621d6c3cf51c58e6e1e7a8d8c4e1012607c48d88d16a38713844be837906ee363444582ff05fa1a3c3628657001e07c419982b10ab211928e0ca771c2546fe5478bb7101624dc35786511cbe244489951bd87020fda8ddc5630b1946e653882a6a36f21fc79f51b585b206428d9cb9517b946c613882aaa35f0cbc0bc8a86a35b201c4008b5ca357093c23251a9856213f415551a784e6345a8d2c8ef2347336451551a18b32186a8cfcb5916260bc28cec007105a2e745c785e910c6269c79f89d2a337001c58d51999fa2277467d8b971e7d465e0e48464a32b33344be51938ba637aa8c8c7bb0d15463e1618190a31b195c36c4e838eaa26d20c8c6fd1d0606448a548d79496235c526514b9c0a02446a390f71b3e06aa625c5ef1895371e2b18aac83231bf46e3819122f944be3f38a9683231bf474190ab032244bc0b681ab0592047a8a1c1ef06562c7c57441918dfa3a0c7028121032206ac6cf914b02dd44be897853f0dfa3a0c8a190ab0f1a371c164811f1d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x415c37c918b0fce04a494d8f7507b547ee3ce85b52509462e1188a7b059a064282bc2310df2064482b918b14de4ad48fd82b505761f9c88f51fb832208c437c9057231629bc95a882f2562217416387e6a0af08c437c819120ae4ad48fd82bb1f9147ee0c882310df2415c95a8dc6a0af06441188a7b059a0b4c37c82c10fce4aac8fd8e930fce415c65c9284a0af170482b52b585820b3416992b399723eda8c5c2310df2462c6d252b199724a42957d081058e0aec3f392ad99be2172940ceff1691462e11886f9231625f28e1cb8b0b05462e8c58231032229ec16687e705a60b0494086f9255a196495788eb12c222a48e180d3024a380c83551c384621be4940819114f60b0416682d30fce462c9568659255e18dc0a4891714ea147429f91c30962137c26c858308ca2e041278dc504f61abc11490baa38706441188a7b05820b34169918b255a1be494087e72386024c84952af8d221a2c0178eeb0b9a07c4049873303963a3a956c2310fce4aae37c929aa31708c40c88a7b059a1f9c53a851d0a7e0b4c16092810df2020c46784cd0b062e045c28d6716520d7c17182e5253605248c552a9953207846e552a793b6277451e8987130a4972683c8c31a0d4a960078e0305fe0de2951c137028a337c36c52a1870223fc4f088e6a53f130c25b89c7225a291a949c2ab056213f4949529d86e60de424f8344a53732e470052998d1a1b4c2e18faea52f23fc94ac9e114394a4e15586d504ad4a4653d86f91c962184414842aa50308c437c819125020b0416682d30fce1e74947d2850b6a072c31a928d812a37f47758db6a5174624434528993521e3a943c9e30f562872942cfb310b14a0e4f08a4aa337466c1945057952e1a2c069865e8d07415c3418f72a50308c437c917ca4ff0ad415d87e724fb1e74430527b80ca32ec03f88610fce10ac3ef8d590ece49e63b1912b0b7218b293bcd59105210ac829527581722a62939c17f1e0d3fa64118b6117fd08c60c88fe904621bd46d282d914e1491e0798a909fd308c437a8fe903220b6416782d5058625f437a8d770b6e491a938c41f00b2106a937c00b001a02b2936c4dd03921222935c0d31bf9491e9238c7ca4d3019480d526793c62912922ce4713a93fa692281911fd208c437a82d91b25499615582b109fa095a922cfe904621bd44be924511da06441678f70a4c712c44ed5245a48a08c437a897d1b4a06444b088a712a20b0c16a82cf248e3fba839c54516af27945ab4fdd8d2a3f726e6cb2f182931fe32a86f51b9a1a2c0948c710bde1b5c7218c7e9407280c29183b516b241cc1fb524f898e0d445ac83c306fe35f2501c8470eea1dfc7129249249e3a245018efca4c3153c526525f935626a46e591c683c7386492e81e316b1497670c8baf16b226ac524525b9dfa3b9c726525986be0d7492bc2e51d29495675689d2a4a726246f6525196a62b6c0e14a03946a278c501871913aa131c6e5524f948a270450d524d85c60b84548524b92660fac67d83c305c633ca924c9851222287a91cc137028a47bc36d4fe9832208c437a8da51fd20b6453b4fe984621bd46d2895112fa245c0c89239248a202c0a482cf05860b549238c530c6a18cc69485b70ba2229c18586b112c237144758c091fd2492483686909fd33bac0f8805b1fd2161c8f252498ee23b1c77d8d29114e16dc185896111d61a4484c876303ea38441178fe8a48f37f4089824d04f207241128feaa48b08c437a897d032248d616a82cf2469490e111821f0c6948d66c685b70dea312c7758f5b0d1e37f491a524187020fd28edc35f06aa22e418991daa47f22e45d74c4b8dea0254625523d89c20de41bb858d115212944b0834510da002402e8ebf04b548ee2f5871ca47308c437a8da512a225f40c882d50d2a13841bb88a905860b3c2c68f810abe32bc0f88344a46f20cc70e52358d8218ba919c137028e15bc20f432d8ade0cb2918c37b07b548be7759092a45b17542eb8cfb05ca0d7c1ac848f065548ae57b8bbca45315bc0b9841ea44f0abc05a922583ea35c2911c8731aed48860e48278a43f380c90ec00f038e08d290dc5d7153d486684c9092a42f3624328423183220b64118521587a20dca8e7c56f0831463e1af8fe785be38b26e0c56d0ae61192118d18f032208c404080830586473a6bac2f506dd08c68c782310dc61e1c0c882c305aa0b3c7f8812914e23f9c40589371aea05244238c15181e2b646ee8de70d621abc2eb8dc1119e186c0c78019017e04226e0ceb509c23faa254ceb51e9638b47a483db05f2003c1cc839509521192084cdc102113a0e4ed8e830c31484e8cd832aa4230d7c907cb2915a5483658b8b98a41712c42c6518f83220b648c752098baa184a903ca9b0655476611a8d170ec208028c7c191059e463a8dfcb971641463e8c7819105860b548df91d8a40b071c901c58d04f2093c11751cb838e37428dfc2310dc6064416182d51fe229c440591d3231e1e1c0a48937237e233c0418d190ba6175c8e58c15181a2aa456c8ead1d3a38940c780e701e633cc5ad91b1931246c28e5c08302920b0c16a91d30f0e211c8e391cb031e039c0798a98a3970b541618acf15a6359c75691caa37f13848df80650b1a3e040e48ebf052e09e28dfc4e1126e052440587872406211c6058c15181e) (ReplayFast.packedGroup 6 0x16441618566a10712ec8415305a60a1642986c2b1055e2984067930b8a0a095a984c14901c6020c0c78ad31d5a2b3c6a6893710160b3c3f88a29145a277c4c18787119e277452584b1260f14bc2c84e499f0211940f982808463312c0dc86f5059e1fc47758113012a28a472489f10461392662582cf0fe206e45168eeb1d620b0c04a81f10dea25e472486590b6a33644d184dd1a2d3ac61618eb0a60b43f411753039512176c4164eb18dc606e48f48c4b0dc606440dc82cf1dd607c40bd93030b2238247c08eb112f1312e16a8c4aa3d3348c4bc4c4b8322111c6258441037247a4161808301c605240c78ad5181e2b4c7568dd516522b3c6b38787119e367430c85d3236a159c2c884b1045e0d741af89db09d20c4c1709146a36b05248da5303845e161412780b4a55747bc15551e9858606442238c4b03721b8c4bc8d8d1a4611041678eeb03e205ec8f4926ba3ea0ac484c86c523de1704345508b9f0216427cdc8350e39312e16182d5059e3bac62586f5012a07c40dc897925fa426484585671ad224ec63d85b700b633247cd508ba5fa426404a907d1c9318bc34588a711d62582625c17b189508067478d79040131ee05a827118a63a3a625c095189631ea4cfc0cd03051a9677f8a0e8373038c0c8897312c606e421a843119ca10dc955908b14de29d4266851d24d6020c46782c1059a0b4c65c87e71dd6044c94281f1217600e40bc871f03963a3c71d8053133e1664352818f15a62b545948dd5170e0d7c1ae86170b060b842ea853b0a6a3922980cb1f06551a9628e8f25119e020c266813d2602160c6e78b850d4a375430b53018a5e14ec29a8423249a0dec1af8b3d0785267e34587450cbe1204436899ea4d7422c0c881b9086e10d44b182c1059a0b4c3f3926aa5ff27844958a4aa4d71e748fd863524d61a2a97ec0950f2a17cc31952fb98a64be67478281039215ba955c1b9032210dc21a82c10372422c0c8843725f21f9c21a82d325554be60c88437059a10d2861c77721854bce4c3878113b93a9618384611d494ba616c8434a11706440dc8f75886a0b6421b43a385be22320dcc1910372048422082cd025106e60c8896301c60e8c53d8a6f14ea14fc28e8f75126e4ba4224819d023e046c87b84cd0072160c5c18b81170a3bfc6b38a0f211638941fd83f91c460c5c1bf924d2032244477e8e1916b226240dc8aaea117038c28e853f099a160c5c18eff141e2e145948b81007224dc0a792f3119e422c17182e519e63a5467d92f58baa4bd297bc7fd102221643b889dd130e417a979c15705924bca97ac9a717c94bce0f8879d25824bae8fd8634a5d324dc28e853f01c6052422682cd0fce3bac974902105a6024c97592f30b062e045c28b871b8a35347568ad50d621abc7058a4d031e182430587b31d322772979c2c103e212c4978ccb904654bbe2e989a90d622934976cbd3193d4bae3ce8635058247ea974c2cd0fce42ec973c2d319714b8e4d38cfaa59f4b3c5ad4f75874629ec0c8896312e64b8c0c9811f21ee3dd4972c2c919720adc700505f9a0e417a971c3a314f606444b182cd05a64b741608cdea5c3393496fc93319f54b763f392db9972216296bc68525350e8e0c883a323233e64225508b87860f941ab4fef83e23a3a1d1c3a3029206444b180e31fde1e1c16c8a71088e202c49b8083119e46427f7c2d9074606444b18a710b120b3c775908b05aa3fba969c8c525430b94442525f85021d6c158508b8be6017c02d82c305010e8e1d182d91f330b4408f4f6d80be0ac26dfcebf1b81283e1c088ff07910e8e0c8896312e6038c53b8a710b16111c225858925a23bac08980391f32020c3c382c3119e05ec16a81f1056202d43fe91ef04e2093c38f8d17074627ec02a80531eda1b5c31b92d70f7e36fc0c78ad1159e2b4c77f8d4d1baa3ab430c908b0a8a152c8eb8a0f0a46284c6e589d31352471a507c8cf141e274c4d38e4712220f7a507ca0f1cfe17641ef51d7925a4a82845d0212116269472388af10e621c2845d08b13a536fe04192d7119e04ec6df85450a960fb41f3924d06b22c9c77f91d69b7f233c3c392d31b7e148c2888a13141a497c92ac9d3249731bc5244dbf919e1e1c6df8873130a24441728871079a22bc59f89a524a936fe4678dbf12660fbc9258cfb167e33cc59482e306b14b5e46787870106211c60a8c0f165e2b646f3818f0c3604ec96b85450a960fb49268358a5af30246a68c15165e302c6a48eff119e4b4c96d85230a224b5c25d924d16b62d641ac8cf3062e169470c52dba492492c7264f998322112c1618f989fdf02547f752d9930e1cba7ccd2d11dd617bc0c8844b12c625cc0bd86db23de0b547cc52d7981630546048c0d1dfe2cbc6a68ead1fa2476c72682e312662a5296ac2e507994b4e432892d0702278447f8e4d17ea3272968c191059e112a967c37f19e54b361ac88b91c3108c662985f4832308c437c81911b494b2e417912910b94b263ce86950c654b1e5878b1aa58b1c740e58dd0a5872d4c18c882ca5831f7c4298e8f046611fc0ee52bf904a4af604e871c951b2a3458d4f758856212c2fc86da832308c453d819105823dd2767cecf13414aee2da92b9950a4a1295bc5b50c69462e003838916a93dd61188a7b1eea0b4c0c8505793c2236c50e4f758462)) (q (ReplayFast.packedGroup 6 0x38ec13c875d046e0a6c6dc863723ba01344238c0b182a35245548ad907f238940c783b507723a22026c083119e1e1c400804d09f243ac0c7831301ce03cc8ef404d8106233c25d804d25a203cc0c751dd83124772808c9d72022291a9a6c9dd06be260c1d152358dc63bd491a8978a3e72eec67d45fba3e61c742e185c10bf6003a9a5cda326933a3c9a3c1c71b3d4a8646392a0a68b077c7474c39838e3a3a612c165184908ee4f1823b16d9308e0b286571872308a63fc5ed0bde003c2dc8c7f10e20c143fb873b11194d0e32b868f26831ce438e533b8f1637f47634ef59dea25440c8896302564cec16282d705a21fc49a08d35034e059c849534182560034849533fa67e34d40d391531b3d4cfe84f8ecaa67b019460f533b85b23bd28f9c5f70bf247cc4385339849a09fa99bcd9f03e20aaa99ac5eb2196024436d875b0c654cce16887f0a64f34a46cf52d38f16029c7634ef58322258c095844b0b123bd454b869125a60b0c16a82cf21263744004800d0396173438e886d0cbe48e2969c1910256258c77a8691152e112c2da85b9059e09fc06e800f0e3a0b5497e5239a3de05ec8fec1fd05613bd60c88589086a112c223858b14ee11044b1897302561eec77a87870586233c04182d5059e42643f68747146e211c6058c15181e30346a48b2f15b2379c75686190c3617442cc868f0c6e28f40c780e701e64c9c25d834d233a417618a91fd06b128f60a49238946f42640fa87470106233c3c387fd1016200473182b1046e0934139813702f638ec007875d00221b4c31b804d09f2063c073932718e6276c8b88a41147a4cca27ccad115a6475c7569170809b020c46784c709764b440c780e7009a1c6454c8dcb0a8a0df45ab8b491b310136467898720ba13e42a28a411b962d545ad89d315ca33cc6368c7303d60c548eb9335009913e682e8987119e477c499892d147a28dc70c89d316b231dc1be851109f1477e99991dea0bb261c46789110b424b4c82e51df919e3bf45a48b4b16ae37546e5861923be4cd62ee8868a66721948eb8b491df94b465688ad323ae3754756861b16ae372c5ac8e7f0e32274c2d089a71c312d5e2a2837d0a222d5a77ac1910b1210d422584470b1629dc220896302564b441618ef4a65b27944f18b5ca37b278c52450a3930a244496941818bd61b6c36980d903021a04027862e9deb42643a387bb1dea1ff4419875b0ec61d9c49b862b0c66166403282d51c7637f40d880b921460d3450188b9118a2716996877f138a272c5d78a45193235248de532d908e302c6048d4925b235345d78a45137e46f650b83c114353b9e49b8e9d1dce4612501c0f3029224dc8de8c1518ee324c65091851406152c18990ea94074cbc5928d67140546162a29184a37b052449b8b2f15520d7c1ae8e9d1c4a4cb21a6c149126e131c25d932b15524ccc74e88b9118a0d345ac91bd1c314cae25d8c151942211c3bf89c926561514526533381e6052449b8b2f15523a745ac8d7d062a0d64998c3b107ed428e0a489371bde063c3bf8acf15a6359c6a68b291d3a3894995932f117223144e290a2a65f0d7c1ae932d862a4932995c4c71392372c52289e30e313bd684c82d50f2a3bd2994c987142d4c9e5959259125a0e044f088ff17e91de62e987790c314c8e8298d59104e10aa984c5d51cad4b2e4d389ab06554ad645d86189f3b0df480e42319c3231920dcc07719e5064e76d885d10c2209c3d1412b832608c437c81b9032204ac225811f1dd30b2415b92ca82573e740c982310df206e4984897904621be40dc92b5129205240c8891704621be40dc80e3088e04ac46780831dd63ba416391289f3b08c437c81b91f3a25e2990ccf3190a33ec4f7931d930a28627cec193261208c437c81b91ad225042db8d59104e2a147d34193837208c437c81930fca28b442e8f9d10c1434e3f290529c1b1f9465690d310b9064e11886f90372064c4bc46d196523ab4706419384621be40dc80e30322245c368844b088610dc0c98449023e146c29f84cd22f6160c5c18b851dfe3ab4507931d1ab2416c46792f31a0e417c4088dcea63b146c29f84cd0b062e0c77f8b811a9a1ff45268e8113560f7c4888dcf0e3e0adc7d946d1a63a1b4499093270257064448b82310df206e40718441088e10d40958083119e05243f38ee9831e21744308ad30ffa1dc46ea8e590c3618dc7745321846206e437c927f24ed1b4698e82310df206e48bd817b0da2217415a87e6a63b245c6388eeb0a4e4c749909323264f08c437c81b925694c8e0718191088e10d404188cf0292063c5688acf15a63bfc6b38b291d5a283c74e8e252646395c2ea9019122238645ac932585c2131c1af53238322111c46782310df206e43fe881d1022205c82d92b11cfe13444ee53219dd608c437c81b9056a49da98fc141027635f298ec2310df206e4957517ba1be45ec8bcd0df10ba45e43ae842aa637209470e531983fa018a8c8c7bb145908c60c88231232133f667e8422a62f3ab498ac98313b908c60c8823125d14c4e50d89d5134e2eba988c9dd13ae22dc4da530f84e2345a984cd230dc64c22118c2d904614c260dc897884630b541184eb1906a2992625c6f512f235a44a085b70c5e18d43ae85fe8463312c0c8844703723ac41189309059e1fc451489f3045e) (ReplayFast.packedGroup 6 0x1340958a7105aa251a611c37f07e5251e4a382c3059e37bc2b38c229bdf20d49624c239bde38c24a3c2d505860b3c611493b8322251c22582d70322251c2258443089206040268d23127635a44ba8973025641847e08a970b8a0b14846d33f106a42327e0c7bb21323f0428e8787119e13341628847106a07d460a8c0d17163ab42c189db0a5e26947318d3d049e27f27e0c7ed21321ff44068fc10d1e1714846cd9f211741740d34fc18cbe002c7e050618322251c168844a9f831ff44068d9f034e34d406e871d1eeb07d4155494785b20b544a34c8d83e2398a4a3c1810322111c0418441009a2524691814912ea25cc48b812b0f0e233c16782c318461a4454b86370b32186c5d88ba71bce2b646e28c73031e1ab44a380f301ce174c2ea85d70ffe35f46328bdd1897261c6614c238ace426441a81f51c22280a0c0c19103023dd24a0c49d09c51bd60fa85ae8303250461186f5025632340c0897918961a4454b85b9058a367c6d18091001e037413f4c4b92820b146254f0b926a3862625cc8d2132250461186f5030225e409582d71895337683086349897029c62981f5269506064a081911846060437a804d025625cc6b4893b0b6e1a3c32f800d18960b5c0534c8d85a2250263fcd9f014e069a620cbdd00ce01cc6be4c2385b22502457c24d1bfa3a3a3fbc1f51cc648846e0444d99563704731418192821bd40268d23030225e4534804d1a461bd40958c23089a2a5c2da85b90e3a4cd4007444d809a11341628836889b013437a8191089a42642f58d7b1e161a040cb862e889b04ac37a804d1a46308c0c8844d1e1617bc3fb800f0e62351c694444d832e32320c0c04d1a461bd44bc8a69009a348c37a812b03021a4454b8cdd0cae16d42dc85b70bf61c740078871106226dc45780591e15060602686f502560604418871d0b6a1cc419ec68f0d7e18aa0c0c04d1a461bd40958fc10302391462085eb0bde4264007908d1a51060609586f5009a348c7e089410322113463f90990fda06042f58d7b1e161a0432a817b0c5e18ac00780270ebe422c43888af067a118c2b9909593fa299a845c88d134211841ff4c7f809a348c37a8c7f0da61a043fb87310c553f0632b934303023e0a52fce310eca297a4a0cfc10322112c223804d14e21bd409589791ad224ec4a085b70d1e197c664800b001a037462580ad18a618ac7d3876b0ec60b0c1554fc1809a29c437a91e8809b06440268f749eb7055477ac31507f524466cf9153215116be0cb9348869b0b941ab404d83220d34225853f08921bf4221804d126e202c77a812b0b5e1e1c16282d705a224443f88691152e4cfc38d8f5b034e332447589789eb702642e688871459244646784cd0a3a160c5c28ead1fa24bcc6e745af83220d3422486fd0886112c026812b0b5e0b1416b82d1014e1fc40d38a970b72367a2d7c4cd0a7e24dc405851d0b062e0c5c08b851ace35345948ead1c1646148c48a4d13c627844d58e990b5e23146e7886905ae372c05382e1155e069c0dd81371df916be52689a913ba1dfc5ee8e4d172a2444172888506be00542d7434d85b20d32773c50916b50d361a68ef502560b0c16a82cf0fe242445148f811bdf426c501c22f0b21271684d89fe869b01340c889c505b21e1c0a48937101611042238083119e34642e9834d031e2b3c5698ad51ace3ab460791b4869b233c3c38149126e202c0418d190ba6039c079915b069a280a4e2c6f5009a3bd4095819105b2110422382cf138a2a5c34885b50b7216dc185899d05860b54936897911d6258445288a9213a1194652c24f04fd271637a8ef5138a25e2501c80b031a039c50149c58322013409586f505b2110416790990fda111c77a86590586267416a8c5325fa271465288a70c023b1c99d85b9049a0c2c13c926d044a422a652c65912c20d0447688e911d61a3c2dc830b001e49b41268f811ade427451ecdf508c927160a482cf101624dc16a8c530f7642643a382c31dce211c60a8c0f181a2cbc5548ddd1d5a389435786b10c6e174434786330b3201946fe8def017209341a6932f1fa222e484a89c48dc7174435844f9a15e34d432b824d1b6e072c7e043b9983e195c69a404d877204ac37186910c6e3bd427c804d147a064422584430a3a14fc22484cd119e1e1c2c18b83170a475c756917125e63f447ad44f98dc604ac54b8a2d110e3292026c6e31dea25e416c83b902561b8c3488a971b1a170438e86570b8a003c44588870b6e1b24161804d03fa1f4c16a84f924d5435e172835ea0bb07d469a88ff849a0aaa1dcc3b90322112c29f93330322112422584cd088645042c18b851d5a3bd451e88cf0f0e276c4d590c3170635243dd86e324924bcc74488ff20be3d6e4008dcf1d8b245c4bc4a3d8dc625e4371812b1b1a3d6c2db868f0d8218bc51bc09121ad0ee61dc82cf0fe113e69368f8087730b6491a87870f761b8c09581910882111c16188cf01060b5416790990fda1d1c41981f51c2208bc02683b9108e302c60a8c0f181a35245978ad91bce3ab430d86190b3217443478a3d0c6e063c8eb80e701e649648ce84bb20b90ee6161909903ea28dc7c081c91c7609e43ae829b1d8901363718191088e04ac22082d505860b3c41981f51c2208bc3a380830f0e245c6c691e710e614bc7c084670392))) (q (q (ReplayFast.packedGroup 6 0xf8c1aa52cd90da0ab495d81f102ea003c6fe85bf0c692ac6436887301f61fe43dd81370276050495d87fd23de1c7c2dd873b0e7a18d44468e3b01420b7c18381df08ce01944e8c91515620fbc1f583c7167e2d0c5948c1106aa0d644e888469563245496088470eea2ac41f683e7078e2cfc5a28b2926560d52558c9152582211c3ba8e4d0df2326465089e31dfe35245978ab1142d4b066058c091dfe35341e383e71c994aee15786d9049a1972958c34907ed3dde0268a7712e624f46c682c305aa3dda8edc5990c691e8639887a09eef1fe48888f7723b605ec0ba8f4f1c5a0c1400751db98a63ba415782ab1f0207c40e490119e9e09e27bbd1db202203ec88887f910e61eec6298ee9255e063c03286350c663ddc44386cf24da3e0415752af922a245c5688acf1dfe34046b38e271f5619fc7128dcb0b3218ac36782af0a5e0fec1fc8317070221a294bc4bb06262af64d58abca52324545688acf15aa3bfc6808d491ace303c7138fab0cfe38944238b5b100e2f7c73f85a9142e28ec77e5011a222245c80891db89c21a541bc8c531eed44468f786cb18a616ec3155011826e1fe46298ee905560abc0ef852f0b0e3e040e48279046a36ac0698db90ba2187460f8065026e0abc7c084670a5e0aac0ef8141027603ec48a88730f76365437c871513c61fcc726873b1932328464f888d1dfe35245978c1105be285c4238ab1939e476a37ccab10df21dfc25d83131356393455e8c9a983f1dd460f4ee984ea09cc1279203045e0a5c71d4d95900e20040a0813b026e03ec15582af03be14bc7c084671ad3210c5584c1f9352201c3ac8c9f14992ac637c84bb062626ac24d8ab1157a2cac6358c9b210622e480846f9922a06442888b5b16b249346798bdf0b5219fc5e48b45165e0f1c1c083e5259906467448c93168a0f347d5924c82570b7c1ee404d9b2a013437c8c1f1dd2064409591108323064460f804d0df23ba40958a9710ba218481687331f6506460c88d69009a1be460f8ee91db6112c42e82bd19bd3ba660f81911ad211246ca844b086e110c02686f90f761f943f39141252e3ba446784cd0a7e24dc2c18b83170a3524756924925e6373c3fe9290a52f01343f381911ad2112c37c8c1f08562094948c2c9246b32e442f4c1f832235a42248d95119e112c26684370886013437c812b14de29d429f851d0b062e0c5c28ead25e6307c3488a970c6e16648eb90a3246a24dc97b8dcea46b06446b48437009a29d4537844b0886147422484cd0a7e160c37c812b183e2a5c2cc8b851baa36544679235010a1e3430d5235809a1be409586910cae34d465c88590d8e368a60fc1911ad211246ca88cf009a29d422584cd0886147421b8a6f0a7e160c5c28ead25e6430c5c18d4917161eec9249313183e24dc6e7881117ba4a5c49b88cf1d3238642ea831717d1307e02681911ad2112c42587e712e61be460f86d9223b0adc0b74c1f809a1f9c0c88d6908960b240c88d69086e013453a8a6f0896110c28e8449099a14fc2c18b830c6e475c32b8d490f7649243f38b851d5a2e046b38d95119e04ac69a8c1f1b46447409b90cb1c3200444998efc9b2b013437c8d95246a414a935cf730f2e218291acd95032235a4225804d0fce44263ef82b71ee73ecc6ac4d95832235a42258449099a10dc221804d0df204ac4b98a6f14ea14fc28e858317062e046b38dc51a9a44243f38691152e18dc95d85990b72475c8518f73126e365440e8f5b149a462435989a91be144260c88d69089648d416491089ee7432c7b95109809a1be40958a970b7216d434880a70f3a44246d15235832235a4225804d0df20b24429842b014e3ac43b58632a223444454b51df941e3eac1e4837f2641423e7db885d0f2e3eca6b4d1df009a1be4095908f152e35a416982c119723cb494251e98ee242ea8f3c057001d477e1668d68a3bb22744ed51b588ce11928a9ccb910b22094796871ca24f3d541ee511da5e6430c11d8bdca11f35a402682cd0fcd423641491269bdf37bc17950619b723f060bd908e8807398c20182aa9d63214c3f38d29258137be5758b149ad3013437c8a7b1bde35a488f82bb229d35a66f7804d14f61be40958d691d622a5c430885d223a34da758cdef009a29ec37c812b252221746308fb284771f1c40a823a9bdf01343f382b5009a1f9c16392b09ad3013453d86f9255d24ee2ba8eb08dfb159c75846f5834e071c865418186ba0d7c18b82e519f50136026812b03220604534893b08961bf44bc8d6905a21bd24a3c53706260fea49dc2d9009a0604534812b059e1fc416a90911aaa4c1237ac7f1145a221c54b43b9906a1bd484541818302013409581911276251c2258443086e1bf422483b905a20b1416b8def152e423400490929bdf0b4426688cf0f0e14743dd90990e8e07d441a908b026e367c2d780110ebe37bc7e08847181630546078c0d1a922e2c6f38ead2492160c4ee89db0a6214dc4c48b5316aa2e3c62f85b3241226d27e0c2d1099a233c3c3851d0ffe1c645ef8a8915c2319c5c781bf1f82160c5c18b81170a35246b38dd5249216cc77e86a10c253f06266851d0a6214dc73f8dcb26220b8423d8c769bdf261c9798c6d18ee35245c58a1b0b06277c2978a6687731bf40c8844b009a04ac16282d7077245124a3c2d91276) (ReplayFast.packedGroup 6 0x365410180b51a7608bc111821f073a06940078117023600bc4af87d10c623ba64b787871a853ace60888469b2b036c8bf4c29893e003402e8053016a069428083a908ca095c4788c28947b158c5568a6d0b1a05b46de8419215a127c45483430012003402e8053016a0ac40d281ad0d724414140925f11d21c6c51e846504ae30a62408c28947b118412784e722550c168f28427060a42b448b8563147a1064465896d189e2cbc188858d09620d5c16f83d6860b109c2b1839523c23ba4182886b0ac6109c1ca8a3d23c247942c68aad14f2365472a8e2d05960472736c0c31531365608c8c3103490c162b18427072a47841cc839723ca21c46ca8a87060a38b47598f771cda0472759c4270ac6127c2c64305872e0e54181830508ca0cdc0074d95873221c41cb8395147a47942138563122e36542328eb31c5a0b7c182800f03f64874465896d189e2cbc2c69333896208bc03f835ea43b06ac55682b114da256c35c4eb38b1a2ab411784a114f202d416a82570239365643883031c5a1634556822f14f20b2c16a811c985309d45154a3da3ca109c2b18c291b2a109c2b18419215a366c198832f001e3d3443888e91d6628f27a6c2f907ad365621382f707ae158c17b920500463d346cd921d00560e541cc840d08ca21c44cb8d949e9b109c7a68418a40b109c71651e582f205cc00791e524094876198842706e5481617b84271c5a0f5c011840b1e993a6e4648e9aa3cb05b421385631eee05b40b98179001e109c2b1846308c216345568a7909ce0b3c7a792049eef4784774c2d51b7b29e45564d95865a33b46de46bfa3de314c39c873d0c6a18ac35f86cd0b1a087c8f247f985aa0cec0268a771abe49a43fc8d95086a3ddc9998d710586158c90e8ee91dad4cce3c387bb1016211c6068ead1816340448a80fb0cfe19ec2ce859b0c7618e4723932b058646ea995c4b109c2233c4ed4f779eee365616c8d94a577380c8d34d9585aa013453b87f91b2a110419d8d5f24d21e1c3dd92bb1016052449b8847181e37746f386af0d6218e431e85d30bae344c96684e105864876774921ca59b233c041861aa5773654220833b12fa013453b87f90882357c934893d1b1a0b0c774921d0b0e08bc76b91ef13f21cec39c873d0a0e22341e882789daf398c646821b2021365653b833b0f0e01343dd891501f63b5c16a8d949daf202c0a48937108e302c60a8c0f1a022b646ee867f031e181c3584d95809a29dc3fc87bb05860cec6af92691dae4b342c584470b12233c6ca82731c760a5414c81f10db64aec43785fca59b0cec76b897c9b2b03ec48a8787010641242ce859b1b2a24cc4968cfb1c324a444238c0b182a3bfc5978fab1c4e420c5ac52919002201c5ef4ed7809a29dc3fc87bb0586357c934891712e636344a18ee910e63654270858d1f02157c17e8cab1dae0dc26cac0fb122a1e1c46780832092167c6ca88471816305477f8d01165e2b647d58e270cf6420c0c78b59018605046be4d9581f60b0c3fe88011b2a4a440c752698e621e7a19dc2d9067548f62068372a44f07d461c50a18efe33ba19dc33b009a10d453b8d5f21421e84789843512fa25149a08fa6a14329dc19d8f77009a1fe46af843512fa25146bb82c318a6158c7748fa7244e16fc82cc17321413dde21a8f1286770b6419d48ff82ea23fa19dc04d14ee3ddc1619059088225f432c82d50675416616a923c86771fe46298ee9243a161c270833b244e3d3c0918e4303e2016c82c523d809a29dc3fc8f77058649a496684470d2a48f44be5269901601343dd8149126e29dc48a80fb24d2211c3b887f90b16161c4be8ee9244e19649908279038e072c11285cf0c694c86066899f001204ba966c80b0f76052449b891501f649a4423877f0ee20b0c3fc8d5f259a4cac92d8873213e4b3407d880b046a4c8403280a1244e395c1858f810ba249b439d8f7ca6571dc43fc8d5f0a5e489c84f932184f203346d5525b9c9a496c65080751ad549a66058c15181e340456c8ddd0cfe063c358859924d13dde16a82c31eee064497bc44112f94b460f88062a43b16347c081c904f204446d55211965631ca757c07505c648440c74ab19656126a4fdc8471d5e3f4247ac9fb16b51afe2c382a51c750646558804d01f629dc48a87f91eee1eec4be858b088e16240c8921d0ffa47bc62987390e7a4b3431a862b04f201946fe85ed0d7e03440c780b910e22b445698ad511ea3bfc6a48b29181e277c7d58847142e273c4e592c1a1064cba90ec7f918a64b341578c8d02ea37f490e4f439466285a4fdcb970b61064607d89150ff21eec09b813b0282314c96680b5055e077c3fe91ef0e3e1ce439e86350c5609e40328dfd0bda1afc068887111ea234c4ef89fb09d206444c288c505ca285c6498c89165e35347a18358832324540c8893307de0fac67d8cf305c627441e384c7167e2ca41aa4191922a4b04423877525a2152c92681910a462742968ce4d1932326c77f92971c4e49344e852c198124b046a6924d13562912966c273049a37f411a4ab1809a03ec53b89150ff23ddc3dd887312fa162c223858918a62ac496687fd23de1c7c2dd873b0c6a223403280a105be0c1c0c7846715a22b3c5698ad515b23bfc6a68b29181e3eac1e3884707021dd4968893307d24972968d32b1c9a)) (q (ReplayFast.packedGroup 6 0x4e0e94281f508554e062a0853f02d94dfe1e683c5143a03bc27b8a90a6fb10a46eb5005821a40129bdc1f1052a003c08c81a4a6f305b46eb80b5021a04648f8537784fe4cde7608117266d4b3e1be92cea6eb047413f5373943a2d04648536f83ee07e49b75371901e20346914d7b94ba23bc6bd536f8392071c9b6c465001e13a405c8a90a6d71eec65f8d44a6d334d40b0811f26d237040e48db7213220d482e5369849a0abc05a8835043242646db53678f4a1c9c38c53658df629ac0c99322a3fb20d48fe511b91ca194c88d8392a6c71ef438c53619dc236aa651c6ed19454d7e4648cc4a6bb04e46be535b921a25aa68aca691a294d661428582a6af249c492817e927723b46ca455186f6034406f83c9121a1a4a182c5630866163a0eccb21245907562b185511276075482c82b083ab15444af8433060a075407b81d90ac629e42c884b1085a232c3fe882f10523ecc66f8925221634746278c4315b22cbc6a682c7045e1e642748d5900ca4d46747930b8e8628b26acc18f06be0d74022813d249a124c4d58a4c927715444af8433060a075407b81d90ac629e42c884b1085a232c008893b105e3ecc66f892522161c7c6278c43188e2b645978d4d1d5a0b1c11781cf0f3213a474780650142063c1af835d2186011409e82e5249a0c6c24989ab187e291a49dc011001615444af8433060a075407b81d90ac629e42c884b1085a232c1588e63026e05fc2038237127636ec6228c4f188e0b1c57c8d0115b23ab4117818f09d201940348cbb0106216c7478d590f7634740d8890d04de19ec33f87470a4218f431c8cf315322d6c38c89ab0e56275249dd30b14c515464af8433060a07540ec856314f21644216855112760b1c9a7c1f50446347442d493b8012128407b84b114f2232c41788291f66337c68e81ff039e36ec11784dd0446087c6278c4709d2218456c8b2f1d5a24ec041870b031e0d7c1ae85c3008a04f4926874513564cce4c189d49277002c37985bd02621d1401b8995061115464af8433060a07540ec856314f21644258842d119624ec3fe882f19be0a644928dbb189e310c5978d4d058e08bc0f884e9001e0e7428389df148a292c4d5855116f62df45aa8b1d05c20d7c1ab8069259524ee0ec856314f216440ea895f085a10cc49d8e07058e08ba49dc4a1001e05e40f882af09ce118412b41d583b2158c53c859112be10b43f4934f03aa12842738481145907560ec87e90ac6257c216843314f216449a781d51ba2038c9a8824d049e01fc25888cb060a24ec007803902f20ac44178fb319be442c38f8c4f188e2b645978ead031e4ccc1ae813d05c20b8c9ab493b83b21fa42b1895f085a10cc53c8591269e07546e880e326a2093c03f84b111960c140088125127620bc7d98cdf22161c7c6278c4715b22cbc756818f26660d74022813d05c24d5e1728cf31642316496593539326275249dc2b110b621740bf870b150907569a8824f0fd211fc27384a309424d4c0ea8fb30e3a0ac4203893b145227fc9aac86d19b228b29a9ca2f14594d463f48f7b14594d3e2b1822f0807093c9a5827c83b3257c219856305aa07642c8822f059e093c9a5827d04f21fbc38e81f5016a100c0bc81731c861d6c61c800ea697071c10d905901694d260b9800e83b3257c21982cf03b11d96629823483b3257c2c58a6d060a10cc21682d52692232c2b181d90fde32fc38e896f03ea313c56c876504e638ec68b875b00ca4a3615889bb826e063a3b2c1f5080602d43ad817902e63e1400741d98ac61d944dd81d904fa00ac0e5812f02e60abc05a8ea58ece1c720ecc24f049a09c40978023005a345c0fa81f30e3a076423249bb8eca158c0898eeb024a05e40f882b1016a093c1388d171b564a34029875b0f3e1cd44dd909d08ca1224185886d1d4926ee4dd88a510de365421147658ac61d9413f53498ac6038c07b80fb107e1fc43b2c24f21263744848817903e2072c23282b10e3a0cdc3b2909ca67f260c516533b82fe0ac2460c907118225ba99ac91911f625aa90eccdf055d394e3858cdf10b5125e24b80491ca5480e3b2876d056147962318461001a05cc1ce92291e2e10628bfca8f1591444e39d89a2a0d71dac0ff41d9933207642444f7780ce01cc6794c2988323c5c856495f92be158c2c684211b7a0b541178a3d859e093a4afc5631b7a10844af82d523c1257e2b18a3d055e02d43b3858d094210844af8aad14da36f423084e7043635c48f782cf0fde09f251ec563155a257c5368305084236f409b817f02f205cc405910b124a003c16a8c4f188631347bb8ad91b8a304435885d1059e093c0e392031dd609f441f8e43005e1c343dd818f108e020c889495f8ac616342108dbd05aa1382210c5631b7a0c140b6858d155a29b44af8ced084202d4158850104a610648568d65065e06940d6800f023600bc35c828124be1c1c3b18630884313542708ced0ac61084165824e884305b41578203055210840048051083223b40d686b912b621ac835495f8ac62ab4536858d02da36f41828a3d12be2a1c4768d95055e02d42508c29075247840068202985312842b1816d150e23b4230839d09ce40e469a81f104461ae40d2800f12b6046c01788a70e0e18c24afca3d0ac62ab4465830514da16340b68dbd093e30a41a1886f115a) (q (ReplayFast.packedGroup 6 0x26cc134826721ea241c67d53ab899a12c4940936d0b220ae42b3539982de432c0b59219839a47628eac007158e33cc6278aa923aa2d6c24683fb0572056a8eacc4515f2119c236846923aa0ae40b751d5834e038c87b826f046e0ae47c091d481d74eac9b68083099a12c490c8597087e10cc9cd9281010a0d4c1a5835100e201f403284bb0f0e131c967930d01d64c1e4b68c4f15524c1c1fa530d920e4e6446040eb923a248c49392cf21fe38646798b5901d6143c1e18b431822211c15c87fd02de159c9868ddaa76b040c4868969188a311c77f8d01078e0f3433f837f070214842ce860719e64b3c9da8cfaa7574db404184cd0962165c21f843327364a041a9834b06a201c403e8929275624343e88103271638cc2908c45188e3bfc68083c71f9e4b3c2ea93b589222f9a9d5d3ab0a5e133404184b10b2e10cc9cd892906a60d2c9da81371b594ed626684b12432165c041939b00fa01c41a88353250210fc9b693ad010a01940d3811b21ee043c9da82b903e14ed62588d1704661cdc0ee8461090e28b46d9875b04ae0ae41554e1788be129c70b53ab899a12c42c8538b921a4e2a9b6c083099a12c490c859708664e6c0428353069601949b6811f034e04dc9d5892912da313c554930707f54eae08f90cb038e08d468b8761213237429b6c083099a12c490c8597087e10cc9cd9281010a0d4c1a5835100e201f4032890d0b224eac9b687cf1a5a31146238eff1a02352423793af091612449da80e3078e19fc1bf83810b3a181c6798cfb21fe2f9a9d5c52f125238cc6278aa907f604dc0ab81a71f024e9676081f1195d4db626684b1010a020c9cd92190b2e10fc21985910a5e2434940835100e201f4032936d1a2e32bc0e38d551f02432c493880f034e34b40718c4518863bfc6a683cd078e29342348491259d4db6253936d02163b040f881f71daa427c13e84fd04b14db60d38ddb00ae432c0e391d8a433020c26684b1243210cc2cb5219a75612c404184cd010a4e949b6939b25020d4c1a5806524321b9448685910b2e129c0d0819b276a4edc6aa8f8108ca203c27e84fb1a5a09fc13c8c450f763b549b581c71a0207dc307800f0cea4ee631b80e0a76f072484882350ec23b529dac52f121a4a040428083099a0d2c1a8807100fa12c43e78d2d188a313c6218eff1a922aa46a6846f275e124414189271c4a29341fa93b38182203c0038ac702b50a0e2b38d5503920a0c84853afa59e0f141e3851101de2a42237c46f08d2287a90cd36d0e0e24a408f939f189e2aa42c8852f07f6055c0fa81f124314eae04184cd010a4e949cd928106a60d2c038807d27561b949d79394a763159c2c853af89624db49cf8929189e310c5548d4d057216442978567275e12446e453af87ea0fec967815708ce07cc7048464a75b1f4c485852712de31146218c4d1dfe35246e28d4d18220f341e28a1f143a03ac23788e309ee33cc6428b3716b60e4c2468491125237244f787ff0f66211c30486a8a75712c404184cd26da040c9cd890d06a60d44038807d0b2e10cc9d483cd078e148425d92cea7533bfc622896ea74b4e6c9408085010613341a9834b00e201f403284b11a2e08cc3b88597086610fc9d28590a74f19fc64a8612a74b14bc9cf8c4f188631345548d4d18224e8c0e48d551f02249c40783fb07ea211c52580c102ae0df41c087a919e61b9464287cf13d94e8e9cf93a108ce14bc6278c431552353415c8567124e0fec1fa80c1259e001c2488ac7149a202c0ad53a185723e029cfc96f12da243449486e49b5b0fec6d6896ca737020c26684b127394a06258928127354e762258596a737021403292f0a503021465c9280a73343cc8775397a59e055c49483f6a72b10cc7e453918faa33ba9b6c43f0b2d4a060428083099a0d4c1a8807100fa019425882352502071c0e681cf26da165c219844b087e4e3437786fb125224340818969188a3bfc1e683c70a4216449678d5527223e029c6cea510bd4db60428083099a01942588235250200ac0e781c703be0d4c1a5835100e201f453d8a7914e612ec2639389271a43b437786fb103a36ec48487db188a310c6808d49271e383c1328e88a503021403284b1046a01c403e928103ea30ac25d84c726d94a0625d84c725014e4649386ef0df6055c4868e251b5a25a29c5c1031c6643cc1e65281810a020c2668065096208d41a9834b06a201c403e938b08c2117c0e481d109061c743a381f70ece003c05c8cf316b64a0453d8a7914e64e34289858d272215e442c8a810dde1bec485892527271f6c54e539180fa01c40418a7314f229ec9c6806510aa4e4406690eca503217c2cb87050dde1bec219843f02ae4b3c494890d07ee4a04877539194f629cc73a938d886610fc96789270a9e242c9c990eea717021404184cd00ca12c411a81df06a60d2c1a8807100fa4e2c0e5936f0e394e2e258823503ba1c6c38f873d271a4e2c9c8870514f621829c8d39110b220f486581a7035a038c219843f259e249c2a7852707864e4e94083f4a7231bbc37d881d124a1f6c484896d188a310c6a48d4d271e4cb450b89c314894e3e3bb85d313522d8a9c5ca7327154e3653c886110b61bbc41e938b9aaa16429b6c1f303e24db212ac00f04aa07c29c4c1f50e394e1e3ed890912de19ec9c2cbc71899) (ReplayFast.packedGroup 6 0x40a42c3852f009a112c4338b6314ee1f3c4488847181a3ab46048d4d0696122c22b845b1356293415f88d10e061bc449b855708ca07240f184bb1a6240948ec41e39a9a292452688dd13ae341c4c3925d03c64e3a814c2bf20514e5e2cd92d8a6e3278447e9370a6ff4c1c43489e126e318ec4958bf48dff06bc0d5804f004e1bfa9b6c1ad03560244760520ba1b23b04048816b035947264968e4ca053112c026886706962d8c4b08a770f9e22444238c0b1a9216342588c0d1d5a340460888d10e061bc4814822f09c24cac27488cf135226ac97989dd1c6e2ebc4c48dcb08ba21a49838b73125619ec74b8bf7076a14a2814d20b1a0d23463e78847181235346078de71bba302c680903f026e3b6481481af206e019469880a7126e233c468859d0c3540a609b87cf01c63b0408e803902d224547e7854f126e19ec33f8dc90d6218e431d89a9205140fe0d5810b20713b660b290cb022e4572448c78b11213a5e1ec8a1d2392287a4b0c44b12c22ab2635cc0b181235246a69133143e3a6452649618a5e2d8c2258597093a258476c84650aae31ac48b893726fd31ae225859718d60afc2704c6b8896165c258804d18d62d8c433903f1d2e498c448c787014e1c0c0d788910359498e42389fb181230346a68ead1c9a261c4ee4e97919e3a5a76cc44b0b2e0afc26e4961893a112c4b08461090215e476c8cb692c3112c232855709fe2894514873b134621b44358da512f625843784c6b8f761f3c5148597145a2ab427f8481093a08bc2738cec96c7112c53882bf179523466ee8de720823072433c44b101e20349b88a7126fd0d2e15f844b10ce269c1a54867857e112c1a582bf0896219c3c380a70e0606b40d782b911231e1c3818ec100b64b4a433c04d10ce3024635889111331f3c4234891889629dc2cb936d24c5219e15f8d4d10ce29dc9ca893324c1219e02687cf108e353415f844b181e30346f38ead10ce1bc44688a4d112224cc44c8171035a019430c80a691a31bc4225852f0a9e05c44a59037083e034481c48679a9a37144988a4d148a15342a389e310ce274c73f85df16c60a3c358486790ce218c45c88b711a234c438186b1026e06b29bfc6f112fd4db645b8e96a60f243c47e8868a503357c93450ed8a8e2d6a1a8c441069729c45e540eb89620194042807d00e2020c1a884cd250203ac1a5804d14ee112c53887cf09761e1c263848d108e302c6078c091dfe34046a48ddd1a9a4c1c87686f1261a493c2c682b90ac54c3648a930d0a222d646be863d01de19ea986c91526fd43b6041806521d94c1e0268ffb237647563788ff6a37724dc8c28b591afa053c31e86ae9ff724549d7448d901e202c378835382de06b21a5c0eb250213341a9834b06a2020c038807d136646ec7fd843f273e31146278c431dfe2aa46a6848d14da242c25d84c7275e4b3c37283c512524e5c28883f50aa611745be448d924e123426392cf07ea0fdc2a28b591afa053c05d91d50dc93fee2588065010a020c1a58353099a46ec7fd81a50b1a04dc2978dad124e24a46aa856127313fee8dd80eb2502021404184cd06a60d2c03880650962038c2c693070242047408c810d1c2e003c3c387d10b1a14bc9d0930d12de313c6268aa918220ae44238567100e200449383fb07ea03045e38ffaa61b11842c6852f121229b4493857912da07c46278d171552120c1fa837b07ad4c1e07191bb13664a04266835306960d44041807100fa4e7c6228eff0976131c9d192cf023e475648683c6a377020c26684b1086646ec2588065010a020c266807d00e20d441a9928101d626cc8ea82b9249d486668681692431493e219811d249d47562198065096247549838707121a05c44b781a5188a310c62680e31d823bfc6a68c11078e478c1bd858d0a5e15942ae8557101e119465781c900ba08d420e8771122e1a5c4238a4b149a21cc3e487bd11c6391a983c433023e493e0d28dd71a1a05a40e38d1723b2129c2c651d5a3aa25b46228eff249e1b949d682b903a9493e219890d02060f3429382b9084147562198065122e493c372817123aa0692927d3ad124a29b28eac19501c610cc486896f188a3bfc1e3837b057242b24d9d2810106133403289b3086643b687681ad02da343415c811693674a040428083099a26cc21f903121da0ae408e49b381d64a040428083099a0d4c1a5835100e201f403284b1136629b448584bb098e25bc9678c45189e3bfc55493af21de047c0d3813707ee24a486581c7046a345c6e8876124d126ce9408083099a0d4c1a5807100fa0194493896d188a313c6218eff155235344d9848d23aa131c96783f507ee151409b845d034e2dcc071852b249d47569408a7d01d5123624684911c4a0fd46e493b3149926ce9408353124e25b46268c11188635346278aa9188a3bfc266834b06a2020c038807d010a01948ea84bb0f0e131c96783f50a5e26cc3e08801108d47564b68c451a923bfc03287d31216149c9d68a1d276a45bc1e284f723a926ce49384bb098e4b3c98683f521de0fdc2a7854511f6243409b8dcb034e321c43490f713da269c0f88a450ffa0ac2075d281010613341a9834b00e201f4258939b0b2e10cc21f936d01d61f4c3e687c12756249c4b6930718860dfc1be83811a9a33cc6be8c8517ba27b44038a450922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1984629824d01a623fc9f88632815b02b419d92e911a124f60e582788b7700342f78f628677252c9d740ad8b7e4e6c7e086e9127a003405685bb08960b5c16880a7279102b62df939b1f8224f400686e9059e0b5416c80ad14e2034c19d9092815b24f49cd86e9015a3c1c36c91ef05aa0cec167819183963b82056c93d05aa1ba42df939b001a363405689731a460c0c6298e9f059e064475b88ff199e161c900821926c14ffe3e789150cfd02b688886cb23de02b4a02493da73616fc374800f0bde501c6c6897327fe24f46dc82d5222124f60269407127a1972a03c6e9273616fc00785ef0db647bca028dfd05aa28daa02c6330e6618ba97bc0a706a5266e76081aa8b7706b490582cb014d0c0e37492bf1b4a16ec53d939b06060b5480543038dd24afc6d285bb14f64e6c97b8d8d0b7e3fdc8888c532636333c0ba940505560abc0fa8219043e3e0438e899b06061222a02c2cf0499333e66786328b774afc81494050b7e1ba474f8ff70f3a0b3498d81110b754c6e00792bd9bfa17bc31945bb8dd2363495e862b111616ec68f871d01be035c98d5405a57e1ba416482d32415500e86593ff946e06b29fdc37b1edd3ade0ba8eb6a57f110422182d9257d4fc610c8278a57f500c22093ff257e0b3422152bf8f3a16fc37492bf27e217bc2f5800f1e9e1c740e5809d0fc608046db53f1a7e2013295fc6e9009a21b495e8633257e331a95ec6e90bd64af49fd540392e641e422182cd0881500666f885ea7ff11041698442a7fb26a43a98a4ca7f72a14667cccf0c694fc6319809d1ef9421e21e8f489dcf00247a78ed5210d31f628a8ee68b7f1ba463e93f10b7e4f729efc44723814f760048d471d82376a9eccbdd172a16c22dfd3df0b7e17ac00586e905aa37f49ee93d8a7f30a5413c53dda7ba4f7a9fbc4490af54fd64a593eca7e72f7c64253efa2de3ea41254c7da7be0b2c9f78d470dd24fc46ed802f18f94fc69cd93de836f06dc2258352a7df0b3c9ef53ed886225f29f5ca8527d34f9438e53e79bfa1e7431a53df8b7e17ac3748a8527be1c742de863501420aec66f82d31c954f963f18858a7c729ec4bc522ba456194a9f0c5b117262bc29efca850dd216fc2f58d4727b34f6431a45bf8dd24f4c2df8a84a7b7149c50f45bf8dd24f6c6c685bf0c5e028416a8d46a7b71ba49e993df1a8e4f8431793db0db54f869cd816ea7bf1ba49e993dd85aa314a9edc75b27b316f438e53d788620cc41b953d58fa23ae29e9c633005218aa9e8cead17094f3e18a8356a79b002476081c704f54f2e0e3800b001234d476091d904f2118c12c53c99d82069a9e3cbb518bd4f1628f93c3823a0f6a9e0cd9d1d054efe038904aa77b1aa435780470bcd4eee4c992cb1632314243ec99317be21fc43e86390ce94ed63c392d30deb029c2f785eb04023b0437a53b3a196069a9d7c43720514eb65ef8c8513dd4eae07181a6a7472d6c9268cf302020f329d0c51d23ab110c8ea539f9e9634d29cdc2c512c14e6628c8b5aa72f146454851bd81d233ca7d2c98913b9237e6c38139027e19fc33d859b0b3e393467988df19f63e944d391bca6bb07247b04e79886a39e279ec3db04f20e540e4822f1e7940565568597093a4052953c27f04f2479e0e587f293b33ab44ec51b9888e163a43dc35d06aa21ec1708deca23716440e48d549b0b031427a8d84a2270b9448983c6a1db15348765089827e4d72814c6e912f9405627d85789e271e1c9664ea18b3e186a6d1c39707ad2da624181dc96c7222c2e74a1b8192446a4e3cd2312f511b62368bd692c30b0c0db48dd8dd225e2468c6e91e25224622391b890cf11f424083d71c5a28940688f5489a7289451484851112444a0dbc2b9036d12a648a85271d2d0d2e22587710f161e1c0538703047f06bc0d6820d846a08cc066802b23cd078e4d58e7e836f2d8c433834b089601344b08a770f9e22444238c0b181230346a68ead205214bc2c381e3047e292c4f289e313c208348b884a90e06230c4678e4d10d21c7c2cd8dcb25b206c40db8d311a2e08d43b0879e89530134225886716c6258453b889106962342106c1e312c229dc5b1804d0896219c3e78891108e30246a690290a5e08fc46e89a9181e379c605834b138e234452589e113ca013438184a9265a372c207859b10d239a410692d889533524236846907b24e5c726440f93ca4cb45aa859b16d2186c07584d2847f2374814852f009a219c5b1896114ee1f3c2258891108e302c6a48c091a9a28c411f9015122a047471683db0dfe1bc449b8f4b0952103c2688d351b4508fe46e8b63146240a4297804d10ce0d2c4b08a770f9e112c4488847181635246068ead1812286c750823f0de2234615f88d0847f26fc4c28987146226a46a6892b1c6e4a9c74c823f16cd3a8648b844b009a285c4ee8915023a25f438186f1119e24dc2544a1b922e112c23389891436148c08e83db12fa13ec3788465126e157246ec1e3205214bc026844b10ce2d8c4b08a770f9e22444238c0d1d5a30246a6834b149a292448b88dd13ca3a844348dcb2112078c5b1896114ee219c026844b0f9e22444238c091a9a40a42978a4913ca0d2c52688dd181a3ab448b8ea110d2372c2c38c0b1a92131c264846f1a62234448a86f1126e493a750c98513a6230c75041e392c2) (ReplayFast.packedGroup 6 0xc8444f8b5b28cb26244ea54638fca518653c8a2ca8bf227c4ed545d8dc22172752cbd9286522fe714861917b22e742f44875a8ba1ff475282c1056a0aec161854f028a22fc43a945e9ce3153c6278c4316022aa46a683f907f6292c52689e3093226a47388d850525517e493945f0006515c93e8a790be231146278c4315b22aa46a6818f07f20fec5258a4d230a03cc00c80171e4e238c4f18e9907222ccc60c8903117a22122f8d27d14f225b44b591231196242409484e10d2a4b242f8805f046522fe49388bf119225b245fd45d0ffa3a9400189270a9e05146228c4f18862b645548d4d031e0fe41fd8a4b149a03d40798019002e3c9c47184f70932188c1c88b3308ba306445f890313222212a2fc77128c21e72a2ecea5124e0514a2e945f0ee25186464896d189e311c56c8dd5031e0064883545f828a249c16182b51d4a5174a2b82c10a9e216442d8a79119225b46278c43188e2b646a68dd5031e03d400c80170dc2441c868881d0f023932a2bd4570fd1517616182bb0f3a3a9416082b5124e051443a885f10b229e4a2bc7e7121203d4a2ac96b271b3a340c748759d4a000416189270a9e051437986e701ea207472c818f1cae18ec5678e8b1ace353462683fb149a25b44b58f270eaa21d46f84ea585820ad415d80010586249c2a7814500ca063403a8077002a13843ce8233046a072ca2a938d0dce3a94a2b885b0f761fa4484938592d64e1433f5457903a29e4484896b188a310c6808dc51a9a19e433f92d5149a1e9c3ea8e6e9d4b0b0c15d82b50582019403a807709c21e74119823503963a929c6c1df124e153c9c68a79121225ac6228c4f188634045808aa91a9a19e433f83f90f4e1eec3ea88590ffa0a4c52689a91b0951563ce84e1046a072c11987e70de63a9442c4e3990b238e47d754539f5e216271cc71f0f2e38e47264f27912a227c4b68a4d1347353462141f983b61c7465c81f88e1f1404a2b4623856a038c3f886230e1e3c9c1ee470f8fe21c3ca298a2a8e1f1fc484d462591123362311c70f056a1fc4071945504b2002c06e80db0d221a4c1ee86230c4a16d42db871d1ba2120c23281db061a13640fcc1f90465121624289a2a8b326945335455856a1fc48d2c0e304fd318e43691a48e1f0ad43f880e328aa318c54b869328be51645168a2b11de27fc535870f0cae5172a2fc0e3056a1fc4631869328aa0f7406f945d84b209faa2dc063001d51664448cd904f63cb606e825898c70ad43f880e328b20f747968c62a8b30ad43f8945501c609fca2bc0db04b1515607182b50fe209fc15a87f101c614142808a2b07ba514e4448cd91ba151462eb85d52425513e2cc8692a88f2494a23544d905a2acc04545f18c6a1a442dc800f01ba037c06c85f0a8972a1442c54498a6614e45ac5447903a3c7a3ecc8c91fb91f1e3e387d917bd511625e84c916b5510e2eb8d18a883240c7448c91189250fe45e8964a367261c8d98f3ea87b20642e98d18a8770fe41fd8391166630641918a8ea8733274624896a9cd745b473554378e8e3a22a1ac8150e3150ce58d8328a86323dc4b5542f9192378a7a0c31106dd00d63f28a791e8200d2991c6f3264550b65ef942b98ce26d2327ca8f15322edc3278718a85323dc48c8966a84f2ca4756835d25962752327c64f0475509630b86190e4216caa11c427072a347aa06cb6f1d2a2c349d74b7f919639fc4ea403596fe503401a54219d1a25baa0fc4fb07b52fa64d38be8a83b04ac1ac541b884e138417a94199ec21632a0bc9d5130e1e3aa0ac43907b5504e494896aa8230134493892914e64202a06c7e514f228b4514850308ca12144cc89971c5a109c7aa800b01be1a4434985cd0de53d065168a29006a3d5400580df0d221a4c37988871e8100d653c87e5145228b41ed83dd08720d1c00580350d262a5c477940c96ff109c5bf83daa81f144c2928b5a96ff0e641cb84270fca29e47168a2d16fe0d1c01a8693152e503632f86e0a817142c28b8b5aa813224c0208a94a52b23dc94a507fa22a41fa89dca7d1071235646a913aa80f109475a53af86ba0d6423582f2a737051c0a28958a6e72c4c5ac4dfb9142012c6fd5343809a23245ee8bdf172a35f463385b30bba21fc66146df8dbe1b4c2f785eb0d1e1a442dc9343001d4c6e21c8eb4a5d3109c55652d5924a2074358472d8e5a00745eb52af920e4b528c9c82f10b53dae2ea91929ec7046c37b8f6a9e871d4444b8dea9b1b019430c8a369ad34e241584ccf8eea211a60fc2971daa09f24e8c8cf032125e66398c911e86274a49ec9e50a224dcc7d5430980160c24098803691a347bc37cc2a503a238ea0c8c5bf0dd20b0c16782d505b206447e08c532636093406986f924423e0237cd1f5067724f438e41918b7e0b0c7e082d905aa0b3c05686e9246e314c38e931b049a0cec05a81910b221ce4921433b85860b3c37485bf05aa314c98d824d01723f0491b871d03961c7c056830305b20cec02687cf1fe203ec29785850ace3e0471d823508ce06440ef82a500ca1cec36c8db90912245c6c685d105be21cc37c880124b605044e846f9922e1f3c16a82c301f608d460f80650df24abc0c746f98f9e03ec0a08d690df10cee2df8fc10dd20cec91b8ed50323314c38e819126350cee2df8fc10dd201344bc86c10d8a)) (q (ReplayFast.packedGroup 6 0x51fc38d9453028e0ad46fe869500ca0b04430911f14f6022c8858c4f18862b646e2818f288e038c31b90e109ae1574a4580fb0d21522e213858ca8a71b9ca2954899d163134885548794f65216492896aa907511c6e28c43221551fe15a82c3057651faa40c7e30e3951fe6fe93350e39440615d869500ca0b0415a82c314f6232c4b78c45189e340456c818f026e051c373867f0cf6166431b91011bfa4cd47d7947d9c3a1c7299ac7e303963b8a880c79d0dce18b488085ef28dd405ea3781cb202d23064b79335118222d467d547b919625baa3cc6790cf61c9c2d85475903a24ac31d8f1ea613231c2ce82e512262f8433f947907994b7e0419308a3e710d44bb8da495170b8c2cf8a8a8f6b1cac2d84659a3e6194a237c59f0b363bf45ef92de81171ed4237808b009a153c0a282c305760ad41608a7b282e2074a3a8441202a165c1ed83d709ba048c186865912f551d649b808301f6063c72c8e5715a22b3c5698ad90c7a18e431d85d70ba6175477f8d011ace37146898e9d1c4a4934a3a88c7122640646548be128f31eec4c18a13145951d677e8c1d10d22a2c0dd8dcaa8d31e0496c54178dda409a96fc92d25bd50561fd892d0ca523665dd8bdf0fae166c33f867711b2194a922c59d122619e2832c2ed08ee49123dac08b05860aec16087ab94f6111c832423d847a1eac3da8cf30b3e19da3dbc7b714954f8e44a88a10c2d4dbe6798b369ce325dc73850e58fb6245450e44a98fb612a27bec521079911be15a846e9e4f1cac39089d29deb0c5c74a886900ea4c946e5446f858611ba738ca7b088e3692237c46f011625dc15d82c10f3a29ec430885f0fc620f43b18977009a4f8c32c8f7c9b0b1d8c319446f81160b0423745f18c6600342f84b638f3a1a549648af18bde17c62f5946e88df29ec83c408b9b0a0b0415d82c3124e022c23786e70de62bc44b5910b1212243421c8a7920c911be04582c3057636143ce82c1056a249c2a7814508de2bc44b585f10fd224243f34af1924e153c0a28c4f18862aa46e283fb00964b52237c0390f3a11bc42c85f1104a313ca378aa91dea1a52237d4730fce1f8c484871d12d617ac6278aa907f60c54964408b85860aec6c2879d05820ad4493854f028a022c05c846f12da31146278c431a022aa46e283f9019202f4a2386e728e621d442c87fd1f5e1c7c73848758f761f9c484867a8c4708cc11a81cb038e1c740fb800e88df37f43ce88cb09c2487c11982350012017c02e81cb259218c41ba8b630de5022e6c282bb10ea249c2a7814519e620b4559846f07f636b45a78d671162232c45e8e8b1886022c67d818f12d6439447c88f70c4511be43a8d7d19e60b0415d89270a9e0514188846f15e2232c45e87d919f610e41c08b4726692bc643a8d7d08de2a645f88ba51b0a0b0415a82bb0586249c2a7814512da31146278c43188e31246a48b01155237146a68ead07f239cc2f392d528e62bc44d5848f282e50d2578c54f124e39cc43a8af1233539ce4d4881b14992bc643a800715ca2a3c5788a99174a35f467982c3057636143ce82c1056a249c2a7814503da179c96a86e728e639cc52591850526278c1244e73966e1ff440a885917ba1eec3f389871212285c4bc88e309ee1c8467d90cf072111be16182bb1b0a1e7416082b510ea249c2a78895062e269ca348f27064225b434a84e10dce51cc3fe881b102a31146238233046a21645ee8d491d5a072c3dd87e7130e1c7448489d508de4dba6c2c2c1057621d4493854f028a23246d6896d188a313c6218c471a022aa46a68dd51d5a0fe46c29415031a01ac041947528f235f4739919b1e4e206c40a8bdd1a261e043094e739356123ca1a8a4d21861e04739547989c20194188837f08720ddaa3ac8c91142181c304943523360ca4064838d153619e44828868a86b26ac24789daa82b36142a78145124e23244b68c4f15520fe46238dd5188635346e28ad91b5a0b0443a818f01d203eca0a8cf315322cdc5d29475114251e467d83910b3a13dc8838a4b0f021d2ca1a547991ca238ca238a47135217a2a3aca99119225b46238dd51886353430b86190b3a166c3bb8719102a292c7938c3ea82b038c49388c912da313c55483f906f636b418a94149b0b153c0a28927119225b46278aa907f2310c6a68dc515b20b0415a82bb10ea0b0ca3a818f1b0a4b542eb94789b0b153c49388c912da313c55483f9017a1f9c6238dd5188635345808dad0dc24214a3d8a4b149a3c9c4d589a928fa278c6fd80490c320a4c3c08d84a8fb02f4084837d070251ac8cd547b8ffa206c42c8dfb28ef1dc430c547585860ad43f3854f028a249c464896d189e2aa41fc837b188e3ab46218d4d1b8a36b416082bb10ea01ac041947728f21b84842947506fe0df41c08cf319f6269c79383210ffa206c40a8e7f10b21dc44e95479903a511c52580c911ca51e2a3bc08300d6153c0a28927119225b46278aa907f2311c7568c431a9a37146d682c1056a0aec43a82c310ca51dc40e944714960324a3cc7b3222d51de431837b0dc242144c2947506fe466c4d5848f13a951d621c8f70a8e729e483c5471917a241c4b3546fa13e0802a36c1cb046933563f38cd4a8d70c541898e9519e635f45ac8b37098e0e4492c89071652311c4b35469903a3c9aa33d44519f6) (ReplayFast.packedGroup 6 0xb9468d827f1ba2438428081c7001e49c420c8039122e04dc0be818f103a039c6d1d4831c99346e52a82c11c3a0b0c53d8a791216431c6218d4d189e2b646228d010106051415a87bb0fce03ec5b8c18f050a0a1c46f4a55828a022c70e82c1056a0aec16190b5084e29ec53c88c914aa242468d88531b46020c8638c4f165e4b8c7b0858d16e212c411780e306be0b7ca1152e385760ad4160814501160b0c85a8d1b10a6368ca408e1d08c213740e48e3b046a07dc05b8f4f2237096413c4da3884e1384a0d858d1ec232ac6d18e029a370ad415d82c1028a022c35a81110586387485a8a7914f6295448480e316e2155c7b081c920a92dc685a8a7b1192109c2c684b109c208bc0418395218e313c56c8b2f031e0d7409b831108311ad621386b494ab109c3f381290d6b09fc8488f6107471634117850107b5051615d82c319720b041618a731c3a0ad415d935d028a020c88d84b1045e13744678a550016003405b946f0e36209c5b8885b0dda420435a87e91a3624242e48c1b134227dc4b78871189e2cbc1d1835e96e3295400582c1058629cc15d82b5223608bc5e584dd028a4d7470e871b104e216c3f387e91a36172438589a113ee0d444ba8307183639ea52ac2c1058629cc15d82b522362f2c0a28e1d119e12c4041935d25c61eec3f387e929021d1c52a81470e1610d41a880fb122a063c5688ad31a022ca4707831506b9295697182c3056a1f9c15d82c1223608bc68d89f70cba277c9ae884929021fa43dd8a73028a3874467855b09d212c404186ed121225bc6228c4f1a922b645978a1d06ba0d7c23886b514ca1da436e8137031e525407480fb25862dc429446b585860aec15a82c126ba1bb40a28e1d2236233c11787e70fd224244b78c4f15b2346c28288492902020c9cd8a550d6a063c3b780e3043609e268dc2c305760ad4160935d109252043f487e714e6446c1178bcb028a3874467855b09d212c40418d3d14be269448b939b12ea1c2c68d8f1d28ae313c6238ad9165e3ab40c7835d06be420c4ea80e9062a11dc54852e385820b0c53982bb056a446c11781451c3a233c041885b1056209c0a3871d039609f46e8850501c6063c7458c4d14524b8c004802304014b8e53992e3216a50bc1a852e3825e013493fc90b12dd446e0a282c3056a0b045398e1d0576446c05b85910ab6355412c81c91e3f36ac13c414585860aec15a82c114e6387441c90b3112213840a2911b00ca3c7c38e882710b623243f38cbf01f6405ea10818e9e3f0aec16182b50582138488d93351c05387616082b505760b0c3ce8e1d25c6446c27082c125c60b0c53982bb056a1e7470e911b045e13a4258935d12ee49fc83c8147202e24a4465932929021c7442d871f03961ff4747820104fa077c01c82370a0a28a4484896f189e310c6238ad916023714756949505263c7c35885490c7a18e46798a9916b61c643a591b0a653232c3a3882710b61fa4484896f189e311c56c8b2f1d5a525499480e9031a0d748418315062e001c6798c5f16b626d4a32511b94e6446c11a501785860b049718a730aca164416182c123e64b8c53982bb216a49fc48680fb056a41e40a3879d1c3a12c411784e911963abc9949481202e1c72994c8cb0e8e209c42d87bb0fd225bc6228c4f1a02352456c8875031e18f431d863900d233cc54c8c850e3227bc994535d94e6411c430527f85820b0c9718a7324fd4b8e70e82c1056a0aec161808b23e652349ae9079216a051c4929493096208bc27488cb221631146278c431dfe2b645978dc51a9a511c96a92e324ff1bcc93f52e3903a051c04580fb292a51d431e86391ab2523c0348cf3190a2cdc4f68393148a444c971549385860b0404582b505763874a46935d0f3a08d40e48f610b2152363ce947ea6bb523416182c1011647cc15d82b51c3a4af4492881d028e29e43ce88cb221631146278c43188e3bfc56c8b2f1b8a3534756944728ea4b5431e8639291e524ca4a949700d2012c1ae84b1046a4d74a455497800e33cc5ce8cfb0bce26144d4874b13a5525607a8075031d524e492881d134e177c526852f0a9a151ca4584b116fd523e07d818f1c4e01d4034800719e62e748768e73149a269c2f3548d85860aec15a8e1d0f3a1f9c37988591b0a0b0c37982bb0f3a0ad43f388591c3a20f495e54838a9a4932a3fc42d09c232aca0c52bd8f3a1b9c2f8c5f122024af4a3751018dce3cf22f8c6e70f3a17c279ec5eb0c65387616082b505760b0c6fe947f0e3652343dd87e70fd2523c04591f31212520c83c86e71f5e05dc8808e1d01c603ec06e84271e7947ce53d91f2a907051ca47808b05860ad4a4687e90fce51fc3a382bb1bfa1a5403282c112122494a41896b0c76313c6218ad9165e37140c792d501c603ec3338427072e347c46582df06b24344a48c8a1009637c2a47c2c3056a52343f487e70f7651fc15d8dfd0d2a1e741608a73104e41e442f814712ee242453980b900ca232c4b78c45189e352456c8b2f1552063c07180fb01ea42d44949083291e1644117822504a209e2a47c52f1aaa3d6c1fc846719e62d6c27b84ed14395236a3f871b057637f434a806505861e741609453291a1bcc4bb948f14e6209c42d548f828e0b0415a82bb0116442c9c680e301f6438421384d71e75523616182bb0f3a))) (q (q (ReplayFast.packedGroup 6 0x1b048658681280a3e3439886288d83351c80f4683916a3ef2340cf3d0b6e1b946dc8faf057e47ba2fac43f0736347a2dbc33d0dca195436486570d8228dc31785f5280a16e42db90cd0e390cf679e86e50d061b7c19e87a10caa195c3408a370db617d4a0290128f430cf436f86e50dae17bc87b86908d0317bc87b85ed0caa332c438433d8dbe1a0c79e86e51e2240cc34087a10679353e50e8d4f14891e863ad87a0a8e30c5474a8a9913ce1c62819c6df0dca1b6c36c85eb0caa195c38e8a370e6217d236fc6e52196351c08d85b90c5e1b3436186de8d071b9434186e51a8e024451b90cb21ee195c36b85eb0c3a40ca788c6e5023643dc34290cb1e2143ce95790f328e13d0e4018f42846308c44da54eb85ca0f12a74c0fd209d539e2f5862ca9cb2f7c87f54e397be319aa70ca6d145931be6378a4c9e7b029c3728c5329c216d479e871ca9c3029c37286348d0316d4340871d0bd61b5aa3ec5b50d0251f2625ccfb1c322f7c6328c4aa9bf232c4b38c45189e352455492491df9537668b91d909560dba2e2d0f10d92171434754db921a10a408e939f0349536621794d79a6206920d4c43b035153568e387190efa211aa69c151062a36b2a68c0e3026e069aa67c4a5067d5336472837f0ca14ece37293b2a9971eec3e7811f21215326485890902420f6aa63c8cd12d953160ab86ae9f8b0f347e2867ea987072c0e48dc11ad1451e1898317228d467e4c98bdf18b1007600e84751106467aa60c31d1efd52fe5c58bc8a97b1ef431c867aa97718ec49786aea9730fa41f386aea96f0fc43544c238dd61b6409b8efd123a248c87f88691776372c3298313184552d649485d3100a1ac2a59c54316b543be96790eea4270f141e680bd259e484aa3ac9f1144d511e040808300ca511ca3a84e1296141962359064a8eb511c040806528ea52c6a4f949319721c7411a8233039e07cc12a825308c95296a49823510b24fa4a41c73d0ff551d6040944701061364a418464a88f020404194b128ea511c0408065294a08d2a58c0811972019404094b319be52c4a47821b294952ce66f81f50f2652c615594af98723f02a56ccb927d152ae26192cea9532f245e28b8b1922160c25b8e96a94f29ec2708f81237152960408065292651b40408cb900ca0204a49823303e6119438e8cdf039e3f0415782cd0ab1528e4548374a943229c2fe549fa92651b665c946d0e39527653c8e08a93721ac4ae549999be3e0484286bd8d7a0ac2a49c1f50f2608caa47d48104f9520e166824ea8eb0b342705465883e0d942115457985608d2a23c08119715086416838316a5506e11a8233039a47c28d5c56f05620abc0f991aaa83307240e5856f273747bc6b4533589c2346a46fc91f11bd4ca64ed89d7117a494a8f9c96123e548b652289a71352179a844cd7d0c9238624f5c9a7135626a42f48b9d1746001c5aa85a519f624644f58a4aa0ab0f1c1e4847105e138764348b719356372a52ac393167221a2096c009001a04b246fc8b112d90b0e2c684e1085a15740a38f60858323245d18cf30b3e185c88387770bd10aee4b08a7a856b15942c64147a04a0de424191d8828b0b0c15d82b50582051404581471072138446f80651a363d84655885320a9237e8448b7105820b0c0a2808b056a051c41c8a7b1c3a232452a8a79121625bc6218d4d189e2b646228d010576063c142828711be1eec82a4f3b885a3cea844c2c10586051404582b5028e0aec3f3905589c2346c2ab8f611e3f072477190549b4708dc1494d1b885a16325b8c2c10586051404582b5028e295421682bb09c2038c07d87e7212250620bec5990d19051e15d82c319720aec15a814703920b0426e84611c3a08d405b82591e3d051e0a2808b05820ad415d8f6102fa164468d8b71028e3b8c6d1414794aa0b0470e82c314f629e448590c7188635346278ad9188a34046238d1b056a0aec0d881cb0e3a1d1c0a380fb21123ebc84dc6e110b1422652a80f30312039c70e82c1058629ec464808314f2242c8638c4f165e4c946218d4d1b8a0514045881d124a4b54a2385d7000e33cc58d90ed245a2384525414794aa387404181450586063c0a38285050e3ebc42c86e11516237c84487d50f862f726d1cdab1ba12dc616182bb197105f615d82c319720b0452a8e1d01060b0c0be80e316e229ec53c890b1b46431c143938c96e3038c70e88cf0106051404582c105763f2421a8b7121364b8e0a3938d1b75426e161885b14aa0ad415d90811f5e20940e58ee3025e0024011946e9b47051470e88cf09622954041890b12de313c6218c4715b22cbc6a68ead031e0d7c9798285027204fc17282e31c9a33cc48f891919f52dc60a28e1d119e295404182b505861eec3f387e9197e2dc20bece1d05820aec467814501163d8452a8083056a0b0c0be8fc9086a368c3dd87e70fd232fc07d8b7192de31146278c431a022b646a68b709b47051416082bb01160ad47b0817d1f9210d470e88cf045e13a426b84b114aa020c161909b1ba2438442d81cb038e003c3fe8faf0072051c4928dbb189e310c6238a2915b22cbc6a68ead031e0d7c97980e705ca368a0bece1d05820aec467822f09d2135c2588a550106051404582b5058629ec53c858b1216431c6278c43188e2b645978d4d1d5a0d741af92f30622) (ReplayFast.packedGroup 6 0xadc6abcfd919be017e02f92648d871b946ab81a70d8605ba6abc6e521aa10140cb8d651997195c85f46c38dca10140d393b319961b0c3664ccb8dca1b1c6658859057a32e2665c2b70fcd1b3694c8fed0da51b0e37281a7067a1b0c36682b70fce216465c88590d1a1d7488749578f1a45c236ac4050dca1b1436c86db1e02003a367c8ad06e51b1620286e502ca4632326c7a509f31ebc50e4405867a01344648404835304840d44405880a254c4478917009a13e4367864d0f7610ac3f287e70e8e242c2938967188a35249248e6a8c9b19343678cca8c9b1014453864d0d9e1b5445486e5023643dc087811f21960234031917303ee32e438e842b21be2164362868b0e8236ac15b858a8dab1b940b78cdf1aae4b5c6dc46cf8c9a101445388a90dca1b3c0b790ab0daa43dc0ce92d08dab193437286cf02de013448b8405067a25b46238dd5114e376c0328d350cae1b548f789570d1a16643c3861a92af1ce434746cf809a245c20289570c9a0cf44b68c4d1822311c6ea8c431a9a313c59784f912a61b942a7880f149a1e1c42382b9058a1eec08f86c929a61b3c0d380651a6a441c9928619017227aa364c44521a913e632686e51fee19343728f110242101445384f91aae3cf40d386c9056e048437287e722a61a3279ec405114e193409084f90dca065c69a86d51f5e1f7c6654d578dca05bc66f8ddb0daa34d227cc4050c9a1b947888121114e21ac19e82c502de376c69a86d505a2355c27c4f11887e3fda706c04d197e2a5a326c04d122e0cf43268f111c1a25b46238ead1baa313c597811f080a254c4ab886f111e1b943c682bf02de42bc7eb81ab00ca111430d84d106be21e400f89dd1e7e2e3c79e88fb16dd3cf6026896d188e3ab426890c5189e2cbc3c68dd50c3621e44ee835f003e3cfc5c7872b15124c948418619188a1b0418a88bf233a4b3c32589e911cd383608f8e0c9e23193408f82d71c1b1f9c665c40510d60cf43728a970d221b2436281a710b200a439985cc8c9b0b2466582cb080a254c4ab8917067a1b94788823914f2383211cc04d0a4e242c4b38c451886311c77f8d4d1d5a45bc11c8527009a242c6a491750a9e1e34739916d17ba2f7c5dc94450c9a475c8b842398a4e08e41be90729e230b2c6658405114e254c4ab8917067a1b94026816f19be1b546dc86370f1a3c3c293890b12ce31146238d4923ae3ab48ba916d20be13446b28f3c9e1f1f9453c885c99971b9409082b3059205bc2e246df8bf217a43a78755149917e6025804707f5171621f81aa880b10142e290af0bf20b4420285c5215e05bc3728cdf034e043c93285f9080a171485786e502de069c87b82c903e117e62e2816f080a1b940268e05034e10cc87b85f919be404c8bc895d0b123db454945f98dca10142e2816f034e43dc7028433215e3cf419e82cb03e217e426b822f067e3c3c8d445f983e2345c11987370f3e47bc2fc8cca8b8b17148b486de9e070c5c1ab43a587f60fe418b83a48dbf0cf42e28787009a23247818405122e1b940d793b3034e10fc2198445002204dc364896d0d22313c62687bb15523044423880f051243c44398efc8b8b101478186df1e7a0cf402688c9122e1b9478881af2766069c21f8433026e1b2434887bb08561f943a3852712162d442e24f11880a3c0c36f8f3d067a013446489170dca038c08d90f70242432c01c81ad1e2210cc4b38c4518863bfc6a48d4d202625742a78e7311a645ec53c8527079a45b48b7864f85c6193a809c82b14e645e279ec6e5088a06bc87b90f902413c0e16282b70dbf1014372811f0fce069c367c6c90d21101636786df19be1012367c6e50d9e013c36f808d00aa3cf45498f029f7b0cac54d88689e7b1b9436786df011a1b147d787df0d220acc08f4f11809a242c53c917a880b1b943678055009e2a4c36f8051009a4a4c158811f0fce06ac202885d12ba294a781c04d057a0acc08f87e703562174219895d14e51b7e367808d057e1b7a6a9c43303551b7e48b86cf0dbe023402a8051009e01943728ccb0d8a457c6a986909997013454982b10ace25742b146df85ae0232367c6df0d9e195c69a804d001e00a432a8c2d1aca019419e8789009a21c448b896d189e311c5978ead09a24d3236fc6cf0cae003c0138029009a30b46b28d350caa21c436286c921ee0cf437286df03561e34268843f08662574539885d0f761f943f3888d1216149c8aa46dfa1ee1b9466986cf0cae34d416487e68d9f43dc03289170dca013434887bb0d9e1b7c6988ccb08561f943f38cb903561d1c86f8f0314fe294c15b91f49e070cf402688cd087e10cc539890b0a4e2a746d48f032105332e19e804d119a1b9487b86910f76245c3c38cca9aaf0b4416287ed23dd1b7e36786e521ee1a4403289170dbe354e19e8789009a1eec37281ab1996233416b8444999725b46238c4d1baa304430c88470ba21ff46dc46df8d9e1b9487b86910f76019448b833d009a1f7c21587e50fce3ebc3a38db90eba06ac42f86df059210fc53984450866242c2938a9d06261b023d0cd5712cd1b7e464804c8d9f1b9487b90dc8d97439c4b645b792da16dc3094629919233444b685b7954a313219ec6e5067a16dc31485ef0d9e1b2c87b869128fa1a3a360c8cb09a2354c4b3468191c627ba314c5b70dca)) (q (ReplayFast.packedGroup 6 0x424a9d9c31711720d729d5c9010c7619ea95ac67b0c7619fca5e859b1ed6342c4028843256a32a29c7c5d700e22a7a9b2cc1d1032204c5ef52bf88861c0c8054ed3a57e3b4a9a6c6ed28014d0e0e5933da9023ecc42d531d926e3722984c24f03963a3c13c817d83e23d3a09ac78702f904c6098800b02692d464658b5088df167423753059216537a97bc60326853cee5e49308922342644884f0789aa3cea0bac1751e0d4bbe40b92eea193009c86452e599ca25ea0fcc45f03f13ac63798eb0a5af13749db52d394da4c121dcc3b91be531560278c549d4700247514a8b80fa2a2a43ac8750fd14b46a438a72a36721fc8d947f7906a1fda951c3cf242949ee379927aa1a71bcc86950d1917a4342863d0c714f54a6649494c6a1cb149c8724ec98eba3b2294bc0fb2755374e07c8dd2a52714749e247d991961f6293bc817271d49ce2a59296a4d71f949b252398dee49aa210c433084148ce3c392d29c2f127470b4e9b91963a6a905c149254547ee0a49232a3ef1bcc8fd51e58dc24a6a8a4c541229144fe3c3913ea25344a476d4f8f901a3e3a342c6e10d0917d608685f4a31b05fca0c420d9c8608328bdc6eb241545e637593dca2d31bac97b51678ad247928b0c70124f9453e539914ea2ab1c6c91c51538dde3b6a8a5ca73179544d64ac9272875b10d41d6511d8de649da88cc4272231443e2179134a1b31bac86c4e718dee452a5b4c9611ce122260188b68890b222424250f98a0a0962877c59d118e186a871c24d27e202d286fc917125243761cb841ea1ab2aa4597835927f60fd2866c37b1a3d42fe4b7896d121224a401450af83e6093405a50738562107c20c81f31e2d40be0ab881d25aa40bc2e04f07a3ea20dc15780dd1e0e404ea508db89fdb367c05a4f9f9e2e107a7bec3d7068e2892795c429206e3aa675481ac9e03531c3804ea38e3607dc0ee8e8e9cf71bac6ed4e0d93be141427f8d3b1495351647c90e299a738646414ccb88861c140d74c61924a2334612c90912c92c8e0e882349367073468b4789a71208ca372c58d1d463e0236ac89d0eaa37aa366c90516451b0e40785c08cab05c434b8433150d1706493943924c1101692690ee867b3b5451342398b3a166ca72405f85c23df2014c029023e08e415c8029023e309411c833d0f0e013411c86e5080a00a487b810f023e046c865805f106e47bc38f87fd0d860484071833d119a0b2c8558433124e25b46228c4f1886311c6268eff165e35346ea8ead1822211c3e0826921e6235c2a2854b02fa26cc86189db1cca269c47d83de82fb1f4c46693250c32372c62d90fb19c21d5466b4029867a013411c86c3119a1014372817d0b8205bc99e86550f120b5c0d581a7087e00a41658e0d12de311c6ea86190ba21b6c3fe936b152d195604c8dda8b8308e4162817d0472170415f82b90fe2472a2fec8ab0bf917ee2cc8a968b830cf411c878702fa17043dd87d3057e472a2e0c5c1189a304411c817d001610143728847057e0ae4407915d038e09e46e893cb04b242642c2858b0a0a297a2e0c04d067a1b0c466927f0dca10fc32a81aa82fb08e419e87870d9a05f43e9804d18c2432c36188cd0dca4ecc0d585fb087e1ff44858d4482fb013411c86e5067a1b0c3668c610b82432c36a8ccb119a1e1c6698833267a07549d98db3124e25b41658c471a6a375432b817d220d334e11c82b90d99332e4188db30e3a538439f8a968fd72a5c39f8a2c8b83432c37281a70dca170436682390bf60ae48f745c18b821fac54b4c6184720b443664c2585a208e2366c4050dca30949d985fb047234d415f883323de42646e886e51e551b16171864f80320f322fdd0cb080a1b94362800f00aa1b6a11cc6e504721f9c2fd90cb023e45846e845fb84721f9c08f84050dca069c2fd86c50db6374402a8025001d17ee3728239023e1f9c8fb8fae84731014372864f0bf608e40d38ccb1a6908e616482388bf7447411c45f792064c7211ccc610c9e0cf402686c3119a101437285f7026e05bc865816502e2004432a8527121608e4840941114e6153ca6f87bb1e0108e611c85fb1f3d195686586e5087e459a2fdca7321be3e843ae86550d9908e611c804c8bef318402686e50d860cf432788cd080a17140d581a7217e149c48584330caa195c69a84d10f1a3fb436d80550bf6334c00787bb0856009c68285f7130639ea7f6c04d1056337c11cc9270471318632786e50fca3fb47878a791f5e318486f4f019e021a427f6c7e50dca4b92780cd351972069c36388589aaf264c1798b1718b5193e32786e5080a43dc08d90cb021e3c02342c82b1e79193e37284050236432c08790f72026355c3428fed0866153c02689270d86048487b803901c6149c4858da9188a310c77f8d491a9a45bc50783cd22da39cc3274fed8dca1f947878a791fda3eba82fc73514591a16372840521ee046c865810f1aae404c361804d02420cf44669173035a015402986d70db619543428faf1eba249c11c8a791fdb28b439a90de8d871b94361844520be3fb436490f921ed417e36186e5023e1b22819c86f2539017e02f86da8d871b0c16b82c505a234c48574fed8dca048421d90d49faf05c421781ac9edb26149248f3f94321ea44f74f3d94d61f9442e46c3880a1b94361811b21ee043c08f90cb1e03) (q (ReplayFast.packedGroup 6 0x53ee31a86b70c61191e51e85590a0e0f3c32387bb29f609fa323c4410ab210e44658591096228f4283839b079e0dec21384e9059e3b5c13f82790ffa1cf40e3871d23de003c3a390a51b7624940a48039189e310c6268b2f155237146088e2507ee1abc3588847062e1dfc3c385e7173a2e945aa8b5f0c8e18e43228a990fe22f6403a82e710f24342a80ce3114c234f474788a5137a1c6c44483dca9ff245c4938e30922b314c6fe876529ca08cc38e81cf04a9242e48a890b009953f68fa8df8a9f71eec3e98a28a9f3380c6fe825529ef02c402782b0a9e3008ca7854f588a207523b2cdfd0ec953ce280825308c2038c2138cb9296253b442c86e129de0ac412a94f1804e0f72a77c04f0305539638d94e4a9db10ac3ef94e583ea3e1a93dcff1088242d4493885b0f76217c258822f0b0a232c4b68c4f165e49ec07194e501f210ac88e81f50106398c1af850102555396117824f1dad49ee49388cb12da311c7568dd5189e2cbc56c822f09d212c45f886e72102020c8618909031e420c9d9835f153a04ec0a082c108e22d6a5f8c927119625b46238ead189e2aa456c8c451a0208bc27484b10292063c712806900ea020c93d89090cf619fc31c863d0c762a64679917117e22d6c390878f131226a44ea54e194f242d47f88441087e249c4ca94df196a08bc2c284dd269e38444658e630562094c09b871d197225b46278ad9031e0194041910128fb3a8c0c14cb5932a32e453c885b1a3a1fa40fa94931f0a51f465a8fc1016e4992a3ec065029251f2a6fc7990fc2216a4caca791f6632e43f08861132a08bca0cca2d2832164216ec2dd14f20754228859685bb3ecc38f87fd124a242c4b58c45189e310c77f8d4915b235340c78149028604f4a6092af079a0f241718a9919e6001c59b8b0305ba45d438c93db91ae26a427893db1489530665c88291f66149ca4081cb26c23742a30c3cd07920b8c6798007166e2c0c16e90e513ca4f6e4f08392a03329eca308d6b14f6423402680651cc602d47d9882f197204dc38f809d10c23edc3dd8d1d0e7a24542938e3b096213840c78ad1159e2b4c77f8d011a92359c5948ead079219ec8ba80c927b637f40b98937276640629edc67f119e430c68994c106b935ae6b5897729be398c05a8fb31972212404e93db09c246e29edc04f1c8604dc0268065016e02c40c190db039e063c21a874504f62b448e989831a921f6c48a93daa9bf35ac53d94609ad70194a6f8a73109e0abc731813728fa35aaa6fc06528c2398c05a882f026e529c34a818f1d1623246268dbaa94f0194a3ed489031d518610f8590a37329ec8dc4d6b8d2a088403284e1291a07d4385842b28fa242c6b5946112520524a2a4d6b909e4b441578c4f026e35aaa46c4390b192c8e38e8cb916454fbe23282531c0652c29f0c1491252232429785671f0236ec2338dad189e311c56c8aa91d5a063c1fc943500ee01ac967522b83e248ba704c52715f23bfc680826f141e45bc33d922b27dd0dd600f865305e22c445db434589c208cc0f881f3046a524c7048cdf0dce38049f4873d11124b241ba83790bda0d142164e09a9be38249dcc6f325d53826270823303e6537ca3e82350dca07c4a498e090aa2216c53d8a73124a448c6228af91dfe34046a4871d122a06c438f81d10396073c23285270fb6003c703826f22ea19fc1ec93e127dd154648a81f11f6620bc14c82a303a2072c3a081cf294e149c09887db001e24944b58c451dfe34042a893b90cf551f653c885b054a1642704d4df0dca2454a3e886128c2216c4bb89291c1225aaa3ec6e5122a29ec5398925224631146278eff1a022b64a3e8013003e063c33f81490fb65232a6fc4e1046a524ca43c73d0e391b9627084390dc951f6270949312160f34293946c9c1303d46278ad9188a340477f8cdf10523824a3e8149031e52540328015002642c4270946d121a19fc13483cca8fb313c59790b50ac651842c8807509624ba2a30c563085a13842c752e9919644c2704cb2f15b201cc0c781490ac620e426888cb06be0b8c974499599be29e42ac8aad1f661f8438f882f0ffa50444ca8743145227d4438888f1c12013421a844112ee374c0a489370106063c72b8e5915a22b642e98eff1e7638da704cfb30fc229e466f8559155a3824231846109ce504451489df130612c438f882f0ffa075449288cb221605242288c4f1886311c56c8dc51a9a3ab435886af148a27743aa9439006a44740718083031d50e6385863917d71e3c5448beaa8233ecc3f09460a6173ecc3f08a792822093c985827ca8233ecc3f08a79145a5044a0cc9991f01504653c8fb30fc220bc516873510c2506438f8cdf0ffa164455684b119da08bc0d0807f28222b445678ad31d162b6477f8dc516523134885804d086a11044bb8149126e4ecc79d8c1ca8334c2c6e85411a82210d4223814900fe063aa08cfb30e3e20bc3fe8a7903aa24940a4818f00ce0204039807f223a42c448694111c66313c6218aa91b8a353471186b129761abc31c863d1532321c38c89ed0eaa2912a08c1d5105e1ff449288bd12d6310c6e286b129761abc31e9408a80b398c15880d504ad4fee13e8ee321f10f0633b83c10ce94f761d883b30cfd4f161be853107f13c0e5ef919f18ce0b8478189b4a76f07d40f88ed51d82) (ReplayFast.packedGroup 6 0x1f3c48580fb031e2b445698ad51dfe34045948c0f1c4e52f466787191b9612ec9d98f7e8d7f02b41e78559147a0b3c4af8a25254e427c38e871f04fa34e43fe87cf09d220dc4568d5d096223747f88a7d0d7e020c467878725fa211c6e690828d7f3fc437486bea5fb242c07d89d1164e2c9459692631dfe34046a68e8b05c6525433f83c707d60f9c2d58e4c93a303ec97e48dd8ab202b4167895f0ffa28f49538a25213e09f469c83cf106e22b46ae84b101f613a42c5845111ba04bc00880231d1e077c8e889d11562498c97ec35d264a4cbc1af813b05ca063c80e8ad10c86475a931c0fb164e2cb477f8e8b1c4e063c8f1d31f16b12ac618989ab0a962ac484151d1810616fa763cb95203a38642d889a7126619fc5e388a291bb1f3c48580b901a2141c4fc88d311d23b1c46e50299a02352433f8a17130a16c277dd01d06b93b1e07d8083119e1e1c4239049182a167c59792589abb16346d5823508a202dc0c848ad89c216342c88a7d088d0f3e05687fd115a257c41b8ec70ab228f40bf80b503e20b3c2318a25213e1c7438f827d0f9e242c07d84e9079e232c4b7936b188a310c3ba87871dfe34046a68e270cfe19ec77d834320520dec28384231aba27e2814c3c722260b8c2d88b8f16a62a244d5863f0f66291448f8b6e9df7242c447886f13f2141c1bd83c722260b8c2d88b8f151218fc5b74ec78ab2257c3e78435075a252c2c68311096213848148083119e1e1c1ae8dcd108d22b61678a3d0ab202b44af92a7144a427c13e871d0e7234e43fe8d71115a04bc6d5802309c21c3452bc43523a11c3638688cb1df64daa456c559147a02b4167846312be2894953909f04fa35c43fe800d019a034405a8507149e295c2c88ff110723c6410f843511960d0c456870d1d8e4daa7b8c0d10a0d289695381f50eb620cc6af80b504fa4c849a5820c92bf0b3c05680fb147a156427490a10ffa498c9ef91d314ee10d42c88f7125fa072c0e38229044a47bc8f1827f0f763b543a390a50ec624dc4af8ad1159e2b546808dc51a9a303c9d586b10d5e211c31c87870efe2f7c642863113da173c52288730da9257e0c7949500d2020c31885990b9e21cc4438a2513be50245df8c090cee257c4235409926e37146a694bb0d6229144d38df0a5fb4bf485052638ab228f405682cf2142075493192fd84f209f476a81f510664c8405a52639ee2243485087fd01f6072c8f7892912d631146278c43189a340456c8dc51822063c35886af0082478c13f87bb1daa19fc4238747002a257a8f1d321271202d2850c2af1cc607d476a827d04fe071c066812e9ee304dc0a482af23ea47bc76a8ee7839609f276bc9df21c90f3e27085591a350e6e0bf894b215902b616780ac869f21b44fc40ad947a0e6c0268559079e2ab453b858d1dae4a9c7a781f1016a016c09b91e30072038c3fe87cf06a213847b888cf118a22e40568095126e4284a4a818f1dce0d3c4238c15181e2aa46ee83f70d621abca5d80c9281142863e78acf15aa371460786b12976333c6f84f718ab20f3c2c68a3d1dae1ff4556839b14ee01343e7835109c212c427480e31e9e00e40f891e3016a04dc721805b02f624dc7b88acf15a62b546b38dc51d5a303c71286b10d5e211c66786390f0e1dfc73f8e6f13a93dc649b804d0f9e52540c780831dce211c9318c0f181230342a58ddd1a9a3ab48d891ba9dcf01343b887750efe18c42cc8a230cee1abc652cdc5177d288e31c863d19dd27063e78c43189a371460886af108e333c4afc6390c7a42821cdc559079e2ab42c684e1147a232c1cd8a7d214a0b3c76b8a4f106e141c38e8395039605246f1827904fa313c0718d3915b2063c032930887370b3c51e855908c60e6c05a81f503e23b5477390e1001d0e6e2ac83cf0b1a28f476b87fd09c2232c4af90b9124e25b46268c11188635346e28c4f15522b6427481371382141c1bd839b07ee0c54511827f04f21eec3f88ed5038e211c419800f0f0e1c3497e4a23826e038c7a78129031e05eca4a80830d621abca5d86390c7a2a3c0038c81173a27b491649c1826e15641e7858d09c2232c556895f2172249c4b68c4f15b228f42818a2307b63dc413e80e31e9e390c114818f02f6016c041870d0c650f3e51e8559079e398c64681f513820b3c7a78ed51949270651e8559079e323473182cf1381479e465896c9383191c7a7827923ce3292323c1f5213248aa1e7c4390882232c4e0800b0c8e0f3c3fe85590882140c4ef8427087228f423184612a060b3c7a7827921c2072c8f7871d029224a46f18747214a310c6268dc51a9a304435886af148a211c44e877f2a0a29f44fc859110da39541ee55058fe238dc1ee88730619540e4e0864708c61eec16790e19e9e43824e0c647147a003c1678f4f1fc5191e1e787fd13be109c21c8441147a156401c81f1016a04dc0bd8929119625b46278c4315b237146a686b10d5e191c16787fd13be329413e80e30252072c0c794950c7a1c740418a99214a2e94916464783e202d40bd81370ffa013c4b68c431b8a1abc3588c4d182235346228d4900721eec69c88471d1e0b3c3c387750efe072c38e90a5148a22744e08e6f0c7219143f88df11206285a1e7ca3d0ab2141c1e7839b0c8e162c167827f04f2071c00781f1191a02d469c804f0c45))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc6cf816f002224a4374858d155a12c42708a7d119642fc6278c4715523ab408983f907ee124c18b855316f62df45aa8c17131246c44ea87751369044e46590bf189a30446238ead188635346e28c4f165e31146a48eff15f200443e9837b2992044c08c8d1f05be0d7c1ab831506261ccc292940f157233cc044838d0f0e341c80e4733943e28744c4898511c64072089c8cb12521f4c29393050226287c50e884713b61ebc40284951cfd1ba649487d3088a10fc8918527121631146278c43189a2be477f8d49155237146a68c1122de492450e916d0226211c40587af100a51c45ef83f7190a0e044f7401b8fa610842ac80ad09d2006c222843f1196149c48590bf188a310c6268af91dfe34046a48dc51a9a3044399837b0a020f2415780b501fa040c3fe81f50052333c42389290dd11cce3e98559015a006c21f890b0a4e108422288cb217e31146a48a1d13be287c4c4916d249231346088c4f15522cbc77f8af9188e13a423085071bea34d43fc8591122a29f43c388470ffa1ebc15881f504aa1c740e782350e6622ac1c0901d13de32045b08c1908ba26c43a788ad92462f9a455c3c9078a038c81a47f9815a15646fa8d350a0e10fc210916f1d5a375422288cb09d212c42c592c10ff20f241e280e302060d240d380290dee24a43c393bf26560fd424a924c8ff345bc9608237070240741ab83b105c6092c137803d00e206c49288c5324e63a3c14c8a6080371f4c2108559015a13a42c68aad0962138453e88cb217e31146278c4d15f23bfc6808d49165e30443fc94c9115a149c924916f1156287c50e916d25820e044c489df00ca407428381a506ae08dc071826f0496006c01c807115b643dc8b48c79297a27ba456c8ad07b6038c3e98121200a19fc33d803903e247f415887fd106e1c7466794bd0e3e2f7c511940f002a420a456c7d3143e28744c489df0a0e37d411b8d3526f6069415880e302421ff441b826f297a19fc667872c9157149c8b783c92582038c03281a48ff30dec28080b50da207c40d2900501c6149c48583c888431564056816d086610842c68aad09c229f446591671a6a375c07187f906f60e54293890b27520f223fcc55908c642b420c8a511e2e1c960f882b08dd31e1c05387d32492242c50e916d22de044c0aa8d7d15322f745cc87b30b621c7435486750ba21bdc61d41139086242c3e98a1f1312492450e916d22de1abc35888e10f6641fc39283cf022506de37881b68da3026410f8fec8c93260c538804d0206112c48583cd05be0f3c0b690ad111a35da1e7c10312160f248b69175126e235c2a583e71cfe12a42ef86b0867706c4704424b879a017c13782e31afd044e4f78c81190632145b08bb915ea1d2c12586a904de040c32840ad859e1b441e7833b009a02b451e85590226192453e8647016a01342c88ff108a205e49a58eeb04f1192685290991dce1c72089c5590c8e02d409b8e630ffa013427481d529ea1fc441f89290b1a42e413e827f119612c488581131dd63abc6228c4f188600e477f8ad9155237146a6818f1c4a1ac435780830dd2141c4ef8a45245a269c5ce8b55000e0b841bf8649078e241c5ec46e98a061ba2368c33b147a156427082cf0c8e398c05a86c703961b443f8827f1a6e0832374c3a710da468a368c2cf147a138419d86470ab202d436381cb1cc61b4469b82328da313842c88e0301ae141c4568a4e8d8f09e47218d16879f0cec51e8559059e0f3a35fc2350c6a34a42da81dc8d771dc411a46b7924e479a1e7c6471cc602d441991ef0d8e1aec0bd8fc12132170c775868c867702b451e855909d20b3c4af83cf055e398c64681df03ea0cec0bf8eb71f8200440e3827904fa390c01786bf0e1a12c411186b71fe21ba44cf8a710da21fe2374c137121603ec465896f189e2b640c786d1810653ea35bc95f0ab202b41678a3d079e0abc19d817f1f82071c13e8c8d1cc607d475b86bf0e1a12c400881df026e03ec274858b08a2267c45589750dd21adc0418787031e1fe45698a650da2336a455c17f08a23f040ef89631a46298453289f719b622ac663496388a2267c00884e912c61fe24cfc8cf0b7d258e22891d08ff32ac493189d08e1b16342c8845112c61fe453846bf89c236c490f433b947a15641e78e6303ea0abc16780ad0d7e13842c6842d26420cea35fca3d0ab20f3c6468e63055e0b3c05686bf038e086c10e800f0b1a1644106817308a2258c53887f904fd1afe51e8559079e398c0fa82cf04fa36c41678a3d04f202b42ac83cf055e0334097802f002232344cf8e4304fa398c0fa81df026e257c3e7890b01f6083425886bf14ae202c6fc870d031e2b445678ad315aa34045948c0f0cfe19ec66788791c6e288c18e85e1153d1c3640587cf121603ec03480830e1a1dd45118ca50ba218c2386c80b0f9e242c42389fb181630346808ead275652f47fa88b922e11afe07d88cb0e1a25bc4028c45189e311c6808ad91d5a19fc33d818f00d2210c511872b13b90f3e4af82cf015a28f42ac84e90ffa4a9c512909f04fa34e438e871f0e720f3c35f8d71264202d40f88dcd1aba13826e6c5911b56293c7b84d5d82921f3c48580fb11ba01940348075010608d425886310ba217fc4478ca50c7618f45118cf30eea27ec67d4ca58cf6329435548dd8292) (ReplayFast.packedGroup 6 0x6c27081b701f249ec5f8852728c110862158d1d026e29ec539842112124d5c03294548c93006c2ac8e6303ea10ac0db825f0aa603e468e87bb026e163455684e114f629cc42a88cb12124d5c4b68c45189e340456c867f031e166404192428aa7006c0fa842b1a3a1eec09b81b70ab213a40b6816102de34d42a9858d155a138453988551be640c40718a7b0bcb149c484892912d631146218eff1a9237146a68b5121e6287c40b83ce8aa7066c21085910446217a210c58b10a608d212fc5591cc607d4a43801b0ab2398c10d859114e629ec10e820d293a163410c81f5191a21640cd825f039e1d047e0800f01b2035c28389f910de17fc349870b0c61097e2ac93891cc506de00d8559049e02b470882af03ea5204a47827f0436087410640ad9f6620a40e5948e80371564056801b049e00f47f681f1276e3b049538646807b045c7f1401b815a1564274801b009a112c3e891d30b1a2ab425884e114e200f40db880b108e302c6048c0d1a9227ec6808ead08424afc46792f32656430c4ee91b1134e26ac71b8baf1b9639fc5b393072266097ca5e4421803602b422591d30ab2163401e804d0fa22ab453881b71016211c6058eff09c212c44fd8d4909d2149c4858113143d06de2ac80ad0036112c2c686f1036e1b44129816f2071044e485804d0206149c1e4837b14e21f4440588471816303c6048d011a9237746a6867f0b32192201ec7710f0e029c38181ad1be6367c015802f24863a3a00dc4210ab202b4274801b0226111421f88cb0aa625b401e8c45189e310c3b8877f0eea1e1c77f8d01165e371405385e50eb21fe439988fb0ed20ac474781371b3e05bc019880b0dc618b23b4c4e9014e1fe439981f10ed234a43e88103121a19fc2cc924291f71e1c0538771046a08cc0f88769006644fa3fcc4610962539411a823303e21c740e787699b3e003c12982ae8eb3179408980ad088a232c210801b0aa625b46218d4d188a340401e87750efe1dc421f84e908c21ff43ac84b1098e12ec4e494e516b6372c5228bdf21f61ecc6b880290206243433d4759815a108400d8553007a1e1c0898445119625b46278b2f188a340477f87750efe10fc27487590e671bac39986f68eb302b4210801b0aa600f40898445119625b46228d01087e1d6401487d10206243433f8599227d1d662f280ad0842006c2a9803d0f0e029c0898445119625b46278b2f188a340477f87750efe1dc421f84e90e6635c438d81f524f1179605684210036154c01e878702261114465855912da313c5978c451a023bfc3ba877f0ee210fc274846314da27cc2c884b10bca20d441b87331b664b4a399c8cb0fa2040c486867b297a017c33f863d17be2a249608b5b171e0054189834d0b6117960538a611c6234f415888a5033626f43b486328aa71564493892914da27cc41b94fe807b02b40898445119610fc00d84210ab225b46238c4d1d5a304401e8a6d13e6164425889db13ba26944c18d3d144e1ff4836403d919625b46228eff09d200f418985e3101605bc01485530206243402f8b5a8bc70c4c18b88cb12da31346088c431a9a311477f884704d21f043e68267255e43d446b88fb07c6407417083c2807b232c4b68c4d1822311c7568c4f15522cbc6228eff09d211e426384bb16b6372c62d803d07ee0fd409b852113a6154c423826919c2099c9574553901653f4948403d89d2232c4b68c4f165e2aa46238ead189a304423c84bb098e372c6438b5b17462bac6218d4d188a34041c0837f0aa6148401e87330bc649341ac80eb0eb243ec2f2880b108d1d6638b880713da29122f1c5e31b8500f60f385e3007a0d62290c9a914821482399cc1113a62f94434898b2522211c3ac90fa8bc7316c75682e510d2269c5f389d30bc2178c4c98ce300521cac9ee455386fe0dec258896d188e37546218d4d189e2cbc27484611c1a36b42838df5122a03ac1ac8619008e493223cc9db13ba0d741ab89ab0026154c23b88811dfa0fd401d92ce8227006c2108559015a13a423090b90b1a249c25884e1119625b46228c4f1886311c6268af91dfe34045978aa91b8a35346ea8ead182211e408989dd13b6260c4d389ab0e660d741ab80130aa611dc6d68b5b018200ec679473386f6156421080ad2172249c1f18e0d0a0e37d469a873302de00a48b491f5034a1f4438e80e3108e1c7c36687fd252233ec158838126f51cce85c880b108e1eec5154113924e232c4b68c431a9a37143bf878722d239c44058113062a0f941f186b10d5e372431c8e6e82271e1c8b488cb12da310c6e28c4f15522cbc1ae83570026044c7ad8dad01120304399411387ce52e43588041022511e623c83f707ea0d741ab854b0076004c2a9878722d202240a78733905a2aca2a9c9dd13b611dc4d48a411b96148687d884688f30c5418b831308f22d6c6e58ba30a42276c4d490fb108e202c948802922d2166c660452197461dfc3ba878725222f7c2f391691ce218e435444798aa611e44ee87710f0e029c8b481a501c61ccc80282e10a420f0a399c1f11d460a0223cc47308f211dc1af8065034a038c1e18119200a04840f887d11fda08dc1374553826e367c0b7801110161ac43578113108e27744ed87c10f9a26343aa908917b9044e3bf87750f0e288c738401b8842156405684e90036)) (q (ReplayFast.packedGroup 6 0x2d446790c722ce17940ef938b188e0554939924c8d27006c12f8cdf105e0f3c53d8925109e10147d9871f197207740db855909d2111421f858b0866232c293890b12ce31146278c43188e2be477f8d49165e45d43438065014e34d4841932504a6372c05a871903be49da343c527121645bc1198235034e077c0f881b101c643dc939805f0fb6358c13743cf880a006c12f8cb9105e3ecc0ee81b70ab20f3c05a823704a634d47f88e8f087e06c439e8527121621846d486fb188a1f6c0818af904dd0f3e2ac8aad04be077c202801b197220a466f882f0ffa06dc274844b087e242c2938433088a232c6d48c451886311c77f8d491b8a3534939868710c21eec2158a1f24920f3a343c9250e021bec93b9392880b006c12f8fb30e3e32e466f882f036e13a453c949d272a50443f08ff110c212c4270893713061d0c8b0843f0896068c37d88cf020624344b58e8f188a310c62381df1dfe340493b8ead24e6017c4ea8dcb134e1c643e28ca884bf077400d8559056207d438e825f14f2537a12fc55903ba0abc00d846104a634d4a5884e119721a1c46582b103ea1da438e81f1001e073c0db825f1fe2216c42f843f08661ce40d086ef0a4e00dc16f938a84bf15640ee82af003611841298d35296232e434381b70842138446584b1056207d43b4871d03e2003c0e7871f0a02077c539858b1a224dec81c81a51cea32f429387011e021bbc017874521e631146218c471306352493b8ead262507760db801b026e097c1298501053a0a5465c81dd02da367c0b78d35080a3e14747871d1112138401587470d0e24a4368869314f2162c3fc8d1e8d271a4c7f847f98a4e242c2108b508da329cc5e586938336217a343c7051c9510863dd87db0da1077600d825f19720a5414e8253046e04dc0db855908c2077453d8a7314f24d5c3fc84b10842138407b85271216232c3438967188a313c6218c4715f23bfc6808d4915b23714756805f079a45d48b682e30eb221643dd842b04de1d1c5eb442183ba15640db825f04a60a7414a801b19721fe42c584b114f629cc9ab8a790a0204dc23086930d0e23ec74781271f8244ac1ed910b0fbe038c6228c4f1886311c2108858824f049c0188d1e91f70a7472194f9004e347a3fccf8529f208ca349c4e129191a1e48480f9197225ac6228c4f1886311c6808ad91b8a3ab40c7806529623a3c2588759290621620eec01b04be32e414a829d04a6141409b81b70ab211842c8885b09c207743fc90b50d0e03e43498d1d29c2298ca4c94ef28f91a1e00d87f9216a156412f859109c232e414e885f10b614041298505036e118c84087e50d0e53bc93d95008ff3156412f859109c20774465801b19720a7442f8ff1026e06dc07b94f50ff2242c379896f01064e320eec25f053a006c65c885b1fe20a5412981b708c24d3421a94ef03063a3c004873d03b91fe612f8ff10ab21644270801b19720a7409b869329e91da621586d18df62162349c01b10b61eec36844219a022b646e28ead0eb1097e09b801b0ab2097c7d9882f19be32e415184050842164427086931d1e01943b4818f291240623b4c04f036e006c07b80f9216a447405b81828d27006c12f882f1f6632e415184050ab210842c884e1132a12c47f88cdf0e3e1ff409b81b7039e1d0439e88610ed2003c01c8179126e1fe48858c45189e310c6238d0115b2371475686af0eb218dc07180f90d251fe60268977088203e446780831d5e39645d58e568ed3033406c80d702e6141c49b89df13f221b472a869307ba1f6c07c8527121611448728d4f12ee32444d389a9178a32a2210c01b04be337c7d98cb90546101441787fd036e156453d8a79109e212c9ab8421039e1d043b4800f019a036406b868d0a0e1f6c07c89091e36277c4fc8c451886234c6808d491a9a19ec50b8a450c723a623b4c137009e016c0bc82330c5a1384041942f189e310c56c8dc5031e1abc07180f90c9318dc3464421826e3a3c71d8065009e390c25884e10b16232c8858c4f15b22cbc0c7835f01ee1da2202c1611b3e34d40e78e8e84bf04dc0db801b0ab213a473181df04be10842a98a7b14e629e49ab864902da05846cf816f1a6a00443fc87710f3a088c464858d088a10fc85f8527121631146238eff1baa3ab4939916f277e46c420247f9846a216425884e11e021c0437d88cb1886311c93b87db12123714756927316a24bcca078e2117bd192600d85591cc610842a98a7b14e64d5c53c825f191a04dc0db86490b1a12c42708223119621644b68c45189e310c6238d0115b22cbc6e28ead0eb2038c07b80f90dc21bcc041835f0ed30b7c68f942301ae060a3acc8cb031e020c37986e70fb6242433f867b0c7218ec8b8872128721cce3a588170d61192600d8a7b14e64d5c53c8559026e06dc2c58649046a21640328733031e35ac7458c4d1e391cce07b80f9291a109c37086f30dc702dca774649803632e22a9c5910446216a210c25f0ab2398c0fa8c8d026e06dc00d84e90f763474215855301f21924210859109621384111885f0da24d344bb8441086a233c0418183031e02e45698b2925811b4600d885f09c206dc07c84e91212232c4b78c45189e3bfc6808d4915b219eca4a818f00d2020c37386390c7a18ec547882d19022e3c36889ef142e261c81446d19212) (q (ReplayFast.packedGroup 6 0x16447c08563036e0a6c0e18cb503ba121c0e682552926423402780b112ed095668e8a2c83bb352c71d8d1719461b8c3ce41cf83921b1a0e1c0e302624882096ca79003608bc0968f810ac606dc15581c3196a038c09887e92121070ea6f871d2926352c8468977016e095c0e441b794f2537c9c4413181c603dc07c8034825b280c00dc5590036077412f812d14f252742708995269e0ac2096c5c304be06dc00d84e9025a04c453d858b0386073c213892704aa05248858c45189e310c6808d4915b22aa46e28e25069e038c07c83cf0ffa213c357863710961a421e7c25f036e13a400d812d026229ec2c581c30b86073c213892704aa05248858c451a0235246278ad9188637145548e25069e03e40ee855929e60aba1a7c18f00ca32ec034808300ea524c184842b0de647dc42c87fd08090c263ed89090cf618f46be8cf316b2503c8004255803604c409681cf0b1607740db855908c2337c90e82b104a61404a5894f104a9073e0e1812d0262162c00d8a7b0b86097c0ee81b70ab213a423080f70a4e242c22881cf19be48748fa8e07122a431c6228eff1a0235241e4917514360c243ed867a861310ac8f241cf80360c2465c81ce8613070c485825f036e03dc293812d0b86006c0988a7b2216311477f83cd05c635248ba916d189e2b64621858b03ba156423082532962245403282dd031e0ac40a1813d03be35f493b8bdc839f06dc293812d04be03dc48585c3003604c453d81c32216311477f83c906f635242c581dd0ab211841578507109e0b744ef80650106439435f41c3825a04c42c5801b14f6170c12f81dd036e15642318461291a10b49f780f70a4e242c493921d055e02d40a487fd1972212c9688c45189e310c77f8d4915b237148b783cd141e45d40c786b10d5e01940098041046a154488b41318b8604b412f81dd036e006c2ac84e90b2212c427081310ffa337c65c81c3016a08dc0e790b5086a03dc29388cb124a442c6228c4f18862be456c8b2f1a9a356403280831d1e44740d887db04dd073e2ac81dd038602d411b825f003604c466f8fb30e3e1ff42c884e1096204b42e181b709d2052449b81cf009a110407c87db0a4e0c246498ad915fa2d14554949504de389c71292508613242c29387db01f224dc0a490e52492287c4f0925b1312152c5ac932d095222e496f85df1d5e3b1a0e7c01b0262337c2e1893704be05243fe85590b22138425881b71196442c1848c45189e310c623911d1a922b645548dc51a9a3ab404190c31c4a1ac41a786ae8387097c00d813119be1ff42ac859109c212c409685c303ba06dc0ef81f1043e086c14c81c3029224dc0e78441221631146278c43188e352456c8dc51a9a49cc35886af061244740419277069f175c0c7826504ce03940789441252a397a184c4e101f21f6c5f841cf926e05242ac84e901ee149c48583cf06121f6c33d93ab0c7a073c1bd83c916762cfc5a08d67165249cc64883f709520f6444a8ef4839f1184283834f039d070e12f801b0262337c3fe85590b22138425885c3025a06dc27490b5086a03dc293890b119624948858c45189e310c77f8d4915b22cbc6a683c91ab20dec04185071dae4472098c5590b2213842e1812d04be07740db801b09d20ac4157855303be07d410f8223043608dc12987bb085649ec12a871d01f204c4293890b00221c7c39c803705be0f3459f8b431dfe2d0457d8c45192209bc50f898924a2070c9398adf118210d22e1c1dd003615644178a7305620abc2828a60825b006c8a58559025a2ab21e7c9370292013488e88cb01064b7c55890f4839f242c3ed81ce861303dc5e48bc315b22d14939818f079a45bc034924c839f04c407b867b0cfe18dc2cc80e10612003a096c55923f204b40f881f503be0f3c00d8a7b04be07740db855909d2118446581cf19be487412985012962095465c871d20e612c4008892712da31146278c471dfe2cbc93985c301ee149c48583c922de017c9608069259d170e49388cb12da313c59785c301061b9c2de86348b8743241eb41cf825a07d41e7801b14f6097c0ee81b70ab2442c6278b2f039e03e4215858d0962088c9dc80f701c6232c041918e839f442c6238ead188637146278ad9188a340449281f103ea11840e782af04a61404a5882550e3a41cc2588149031e1d6404185bd2485073e8858c431b8a313c56c8c451a0224943fe8fb31972213c42581cf031e1014041859923ee1f6c484867e839f1c7c8858c471d5a311468088cb0292050c09e9167001e00440e78d7d19e608d45f78b21096217944c187450b7a170c86187db1212383a2f2cead284e27544ee8083251104b61e7801b14f6097c0ee81b70ab213a423082b1016a1ff47d98cdf1972213c42582530a0252c44928e8f096213840e787411196442c0078c4f18862b645978dc51a9a04b407b8d5903161012096c92507b6038c0968405029247ec88288eb0d151016358818f0ba2020c31643cf803629ec12f81dd036e156403283cf056202d43fe8cdf109e212c1298501124a37f4701858d119e442c2588c4f18862b645978dc506ba0c4420c81490d5e063c31b80e301f21a421e7c559043e163212fc1dd036e006c2ac84e904be20bc66f8405079e29ec4278693207206b40d590ab206202e412980a71a62038c3ed89090a4e) (ReplayFast.packedGroup 6 0x35044234479924e01940538d351a6211bc0cf87870e0e02e4a638c4f188e313486a8dd51822186c30c88470b3e201c6fd4135804604c453b81d514da249c096801b045e00a44058479026a10fc0908e710b1a0f6c716878711923e0417a8301298e367c6238c4d034a375460880651a6a211c30d80df0f76513a23cc023005204c4536812d003608bc9db811f0fe2480413f9093049a059c046925f0c4504d60988a7703aa29b409680230052202c00d822f026a029c73886f7088a1a4c49388cb12da31346088c471d5a310c6a68c4f15522cbc6228eff108e1f043e6826704d24abc46b85450a96178c23c84c71b96316c290899313a504d60988a7703aa29b409680230052202c4938787119225b46228c4f1886311c6268eff165e2aa46a68dd51d5a304442387c10f9a099c13486bf255e235c2a2854b0bc611e407581348d7f008c014813114ee0754536812d003608bc2228d310d8e069435f810f03ea49943ad82328d8f202c3c38927119225b46268c11108e1f343e08c471d5a310c6e28c4f155204dc6cf86b1296a00442ea85d717ba33c458f943506511afe0118d31088a00a40988a6d025a006c1178e49034a43dc08781f12836471468b46938ee208cc0f890f71a5231fa011c12d00460b3c0f9801b08ca07c40fa81c91daa1c7477090931332003c345c02d24d917366299456804704b416780228aa30fe407180f7246111be46588c90d29008e0118f8108ce04c42978a7703aa29b4493812d003608bc0e48caf1c7601943b88c53119225b46278c43188e2b645978aa91b8a35346ea8ead0c32186c2fc818d039e0a7c1268e0307de1fc490080e30252063c9f0813b08de27ac526446f8bf22004403919d05c6168c1ac8b5f062e2e7436f43ef8ba2249c388859f0b361984405814917561aba0e7c2ab1a7209f20c6c29b039d008e0988a7703aa04b400d822f00460ac473180d5031a0d3c7e081c71f0a345c3b28e431c06009c6e8870d1daa1fc41ff83dd0eba1c4447988ed0da50d3e0c194ef195e345c1198465039630f4257417b9f8205ec0929092831b008c1588e6301aa006c12b4023825a0b3c0c6829d003608bc126858d068a34e43ad80230e3a038c75d43459c7608cc7c281cb0392003c38e846524063c8a011c7fd026229dc0ea8a6d124e04b400d822f0ee234e43ad8c530e3a232439b873512da345c6e88c4f1886311c62680651c06008c56c8d4d1baa304488394f50162063c4238129007204ec3de8a2b1a26277c4d48a44831b006c11780b5068a1b1c0e591ef031a34dc00d822f016a073c232858d026e04c453b8a6d04660834032827f031e3b547458d6f189a42748858366831b006c117813114ee075453680b5068a1b1c0e591ef039e11942c680e3107e063413f84391daa34e4465910b1ade08cc627909d29de2cbc18880d7283904c600d822f0b223e0400d822f069e072412f8e3b0262314a12fc1f5183d04c600d822f025a3e047f8834f079e01940e485630ace14bc098877104be15443dd8ed50fe21d1c3ae83ef124e23244b68c4f188e313456c8aa91baa304430d8619108e167c2cd85f910022f74689931f01d2063a1f7ced50e8e1fc43dd856700ca3e0423385630a5e110422380fb016e154c13c829b07de05040c78acf15a62b546b38dd5181e4b34423880108dd0fbe46780fb0f761a2c56c8b45165e17340c7892d12660fbc1f5813b06b2444c1718a948d17233c5d88c1518ee4b3430c90ef108e166c405880117ba467c5d089d30bcb269c2f445cd919e03ec3dd8ad9165e2aa40c79083029204ec33089750dba18dc32e88d30b86167c2ce92cf1d2a0fd22e1cf13192a19da2a9c023025d1546096801b045e3fc412f8f81069e0f3c03281c9026250646e88ee10e3a390c0118e030eba1544026812f0881154607185630ace249ca6394f5189e04a456c87110cc210160a4818e879f0724657823503ea0a5c629926904f90d3e7f88131068b0b3c096425f8eb634e4a0c871c8263006c11781310b2106de69c8e3b0e7a3e1a098c43f088a006c11785671f0204c40e8899928321224398823501320c2c4368cb68263006c11783050896159c0968f81088a04c40db871c84ab0a844d98d9e836f1eec49381f5036e029c69a94c7189a304412a802910661fd447f4255901607763c38846826304c400d822f060a112c2b38927025a3e04297843f088a1c743a381f5145a121c4cb8e3b1a2e232c3ad87950eba026469a8197033a41744b682ab0b9a03746228c4f0d1a36e46808aa90fa224340818f5b1c1d04c609881a3003608bc182844b0ace04b47c08445036f1eec493871d03ea08cc657877118a61fd4a638029189a202c759413183463e0400d822f0e3a28b40fa84871a2d04b60968a791fe104b653c801b045e04b40988fb3036e068ca49871c826329e400d822f026104b653c801b045e04b47d981318fc25062096ca79003608bc09690b10b223e040ee80e301f604c43f2909083bb32e409681c314f2006c11785911f02119c709842d088e159c493852f2162216c3dd87e90fca34744868747292601944648969188a313c6218eff1a022b646a68fa90cf619fc0c7859b0b3e4c7c5ac8bdd13561eb43d98a4883871e7434a8344836f423468e885c825b29e400d822f276204b453c801b045e)))) (q (q (ReplayFast.packedGroup 6 0x4c42b181130ace249c0119123188635346278aa9188a35246808c47088a232c0d081a31f0214bc00d822f0e021bbca498f5b06965204848434b9216040c3ed81351c1e09569fe9272839b006c1178f8104aa07341a5425582623e0423385630226159c493852f004601940538d3108de531c6278c43189a2cbc6a68c112106095401486fb1016372452591851352278c6e594d484ab044c2378d3100ca158c2b389270046029ca638c4f165e420c6228d49188e04c40cf8f81039a095409a8ff110aa424212acd310ac6044c2b389270a5e008c05394c7189e2aa409881cd0dde3d6c484846f00ca2cbc8418c451a92340469a80b9033e02342af801b045e165c427885510ae43548708421062e3f3c74b80ff19e6503a0e6c5670046044c53e8ff08263006c1178f81026209540e681ac84ab095400d822f1f0204c423385630226159c493852f0046111421f9123188631346a68c1108da00a44058dc9149646144d489ab1b964cb48e3877f108d11b64939123188e3ab46218d4d188a35246808eff15f2242c46587cf0bc6069c94b893d0cf61b8c9d2852722da1a1c8798a0f079a39343b8917105c6202c403846d1c11095600d822f1f0209541a5d493164509562b181130ace249c0118065014e34c423794c7188a313c6238d49165e420c0e68589087e423476d9481085604d6293890b0fb604d425441cd822611bc69880650ac6159c4938023014e531c6278b2f210631146a48c47003608bc7c08131215640c481f890909521f6c29381359d12269c18b85d917cd04c60b08d3504a9044e09885670ac6044c00d822f14f64e72098c01b045e112c2c64113803608bc22591eb022504b669883791a2e08cc39b88888227008c089890b23aa202c49b801b045e0d2c02687cf108e30246a69185089637244d389ab260e372c34984671f01044e00d822f0696112c0268023025a044c349852f1f02119c098816f0de240fa098c7cf101624dc4238c0b182a303c6048d011a922aa46ee8d4d230a372452581311352269c4d589e10cfe2d6499685a71c3104c6080893710161f3c6e489a913563a2429183b523760fe402283f4825b008c02687cf003608bc1a5844b257e47544058937108e302c6078c09181a34046f38d4d1d5a04b407191eb1b92292c4d489ab13c627842c68e2d1f020bd423388cf081e45c2096cddd126e202c3e7867b0cfe52f46c3863b0b36167c7b58e4d1c8e342c0aa83ed1fea22dc6174113804601343e7844b0226245c49b8e7c82273fc400d812d03e6119423381f103ea008c53e81130ffa123440580a71a6a05bc3788df301a6404c7614113803608bc0118a7d0696040c49e8527108e302c6048eff1a0235246a683cd0cfe45b48ba9249143e393400f81130a964944704412d803608bc2c681030046149c2978023003608bc53e834b025a211c60586a518d504b63fe848d101634d40b786f10556033c6f94023803608bc096813114ee29b40ea8927004604d423c890d12d6313460885e30a42345c11985db0ee23e042c48255195e07340d287d10266033c42387fd05551486290812d026229dc0ea8a6d124e11e409a890d12d6310c6a68c4f155231146808eff0046006c0f993b708ca040c3e884671f5219ec2e685890dc61c343688c81190611745dc89ab1b92291c388c8e10ca51b4637186bf0da247b4523470d818633da371c8010f66292a368c6bf1496202c40388d922d11afe47089ec8b9b11e409a8023276e040c096813114ee07545368927121a25ac6228d010fa219fc33d8eff1f52006c0f9846508ce07d40ef85210bc631346088c47045e1634222927316b61734a2b80b90fa21dc4423880b1002201c46c8c528b9b119c0ef8927121a25ac623927316b22d6c465863703e2178c6268c111d5a313c554800f283600443b888470ffa34ec405880125220a542cd8f270b4e1bac61189a71b7238642f688d312b91486096813114ee29b40ea8023026a11e42f18927121a25ac6268c11188e3ab46228d011dfe006c117852f0a8a152c2e685db0b1a111446585208bb704b40988a7714da0754011813508f2178c00d822f0bb514860f993b708ca040c3e8805f283619fc5ad8dcb0ee214844238f272521176e68b82330e6e1c743ad82b1280a4d1a2e6c13114da29dc0ea854b0a8a14bc0968023026a11e42f18927121a25ac6268c11188a340477f801b045e002c0b08693088a176c2e681a70dd6202c35f93b70d8f09347f646bf82061f4402f94bd0cfe211c6e587210eea1c622e6c161019e02d40fa81f30b9a1192349c01b23c1176e0988a77119204b43c380b9001a29b40ea854b0a8a249c23c8135121a25ac6268c11188e3ab46ea8c4f165e008c2ed80eb00fa01c44ed8a99148214849b5810b2125176e3c393250c3618645ad8dcb0b3e166c2ed45e3924e24344b58c4d1822311c6ea8c4f15522cbc6218065014e34d4698846f264a420c3c380b90c361864877859f0b36178c2a28b5b1b96176e67992910bb64d8c42345e38bf23bf454792cf15920fd40ad8e291d2a174c34d8c3f17e511e609a8023026229dc0ea8a6d025a006c117843f206216342978f810bc64edc08e81c9195e4f5423c45e38a5e40c43e8847904aa0694802810d03e2506c68b873709063a6c2f191ef24c9178e3b889271016) (ReplayFast.packedGroup 6 0x7cc23283cf0b19027e0c884471fe2010c026802301f6242c3e7893d003608bc25480651c06027c34a8ee5017209346b68fc10d2614bc7c088d108ce072413c822101a6200415289870b3619fc8248d01116e04c408985d112e236e2152c80710024a445b08b5f16b62edc5ce82a502820c7c0c78ad1159e34046b394150cf50a96689867f192a3642110c7cf01f6242c4238c0b182a30246808ad91a9a19fc6c3818f0b3e166c0a08cf3039b472497041918046010c0268305054a073407d890b127a088400d822f08da1dfc1678843032212a403288dc88db008c021804d060a0a940e6846d0323064402144a9846a08cc0e4848d83e61192236c0fb029224dc4058847181630546078c091dfe2b645548ddd1a9a389c0c794951c4a01a48dd41cd8f0e0732152c043009a008c07d890b060a24f41108a7b269a052449b82a510be25dc041818f15a22b3c77f8d011ace3714713867f0cf6361c712859b0c72342c5ad881717bd0a9653d934d009a010c07d8023003608bc3fe8fb329821c7c236897710c21cf471d8235054a0a6480c446d81064b7c8118e591b02395a182c2210086013407d80230f761f3c3ed87c30faa29ec7db934d10b625dc0a489370ffa020c0c78e591cae2b4456c863b1dfe3cec7b54221809a008c11087cf197108860218023197201343b88c53039b03ec485893d119e020c824859f039a2b44593818f21064c948f141cd81f6242c04188cf2092167c2ce893d1dfe3404713867b039a092c60a884710020882125cad9165e063c84191e28443166c04188cf100e4a446898b5b0282420c907818e839b03ec09d837f0c86063c80e8acf15aa359c60783f307ee290c423413195a22ea4605818f0c2a211c0a0813b1fa9044e3e780b9019a1b742e8811315a22ea4605818f0c2a211c0a08fd4822734046a4867b1b0e285c4708658808704c41108d35008611b4125810b049a4fc2021c2210086073409880230226006c1178a7d0b1e0c142f1843e88db04c400d822f0b1a010c11080a70f0e044c2378d31011a34d403281cd00461f3c4848131087e10cc0d18d2d0a4e040c0ba8c451886311c8118929175a34046e28dd5256a211c1a5c6a30c3108860e6802300861f3c08989090262006c11785910b1a29f4222843f0866232c85f8c45188e313477f8d011a9230441108527020645b487292491f52283c02f83cd0cfe19ec80e82e30f6627bc6408b9316c230642d88ccf0bb21d4445642218226010c0118131003608bc2c88a7d026a07d40f981f108ca3b040e49091046a49a462941359a2e072c0e3871d1b3e20d46b440438262006c117858d026a044c01181cd1212006c1178445087e10cc1108a731b52249c6228c4f1886311c57c8eff1a922aa46a6949f0fb6040c293916f1f5245b402f83cd22ea0b8c19d92730a9638949fe804319dd0cee6b1925104dd088600d822f0262164209ac113004607344848065014e0234698846f067607d4110834b08da10fc219819d1a5a31146278c471a922cbc841848d10be50047db882f125204d2246c023121234b46228d49188e29cc493813508f35204849446d86960cec0f981df0226029c04c8d9f1a62023469a8023039a2424098801b045e37cc818903f0b1e034406785270fb629cc8638c29243a31146218c4724e6352493b8e88869704c400d822f0346163219dc0991b3e04c400d822f05620cec0d1884f0b1d0cee00d80991b3e04c41588fb3045e32e471d81d108ca122c69880a719be044c0e68023105e31846228d49188e249469a8fed019e092c2378df30b8a04d421941cd8262006c11781cd0df642ac19d80991a6a06740cb834b1fda0ac406e8fb319721f7c71d87410d190d2e08981cd0df642ac22288cb004600a42198929087e242c4b38c4f165e0cec0329083264a029c6218d4d188a35240ef81f50c8e0884215852722da1da488f91750ffa49dc8c28b5c8677044c0e686fb215611144658023005210cc494843f1216259c6278aa9188a35246218131003608bca49842b223e527c087852722da069c8ba81371c46389497881df03e60a8c232885908ce1e745ad927717bd07360148131003608bc0e686470496345c11981cb038e367c38e8d6924be20d2125c0990d8e34d20e6c0290262008c089801b045e1f4c08781cd00ca02640538d35011a34c42378d9f0f0e02e412581f503e61194233833b188a311c6268af91baa3ab460891070c32211c2e987fd10161ffc157872d046e1c7438f92f7003209bc293843f0b190cee94c8433185249fc1cb424b8f0e02d415880db0ffa211c6078c49253210cc18290ad14fa2942087c10f21ee07c40b38f44839b07340988692839b008c3e980290262044c222843f0866232c4858527125225946228c4f188e313457c8eff1a922aa46ea8c1122de2874924916d039a069c09b8d9f00221ba42798efc839b00a40cd86f70f0e211c9df87fd0f5e20141578bdd046e35f407e824a8263008c08985670ac6249c09881cd087e068c8918c4d18220cec01486fb0dee202c23687870fa6211a19dc1cd087e04c42b181130ace249c0119123188635346228d491dfe242c0d184451f0214bc00d822f06961f3c23681030a4e45d48798a0f079a287c8b68e4705be260c6e4833b091111b67c0801b045e0f3a1a5c1cd087e)) (q (ReplayFast.packedGroup 6 0x405a10ec077003e186a0e7ccf3259e2c544d582f11102274a0c6c04302f60b3c65c417b813e008c00d822f031a05ec0e78a7d0b21073e65c830a82f70c2c629818d003608bc0118043013e073c185817b068207cc10e8cb908ca07c40fa92810f3e424c77087350d1604ba1a0c0fb0ee2242c65c87cf18a623244b78c45189e31346808ad9182219ec33f83d3108e166c3fe87ad08f24a320bdc18d00860c2c3b8809f039e008c485801b045e191c65c834118a623244b78c4d182216342c8834f0f7e211c3fe87ff0562398c75b8de502f6114495d434f9972242c62988c912de313c56c83d3189a30446238ead188a35243b884af0e3e1c4c3e5898725e61c744238a1f142e274c23490a5106a1d7c28889df092209341588a6716b6101c601834f104512be62988c912de311c7568dd5189e2b646228eff19721dc423c861b095e0d9c30c44af8022007c07983c7031e0dec09b80b5056209343ad883714a2003c38e81491e321cdc0298d1688f3314c032807700d6345c54c873720ce1c621e9cc530172039c23c818f00ca020c75f8d1708ca071c39b800f07a61c7223cc13b027a37921a2c01f0689103e39383cf930e287a1b5c7bf09f2211a1b3d2f726061d545c791b719ad0d464d4932c868b03cc1e64341831a0c2c04f8023003608bc1a88590831b073c04f8043003608bc2b38f810ac607240c683410c8e32bc1e78e0308a23fc21a0c30b1972008c0e7890b013e159c2b1892712d6313460887710f9e211c40581cf008603ec18580231216027c2b38563124e25ac6268c11189e2aa46228d491a023bfc6248f810a5e1dc43e788470cf619fc40088070e1a0d020c6c30b0046073c485809f0ace158c493896b189a30446218d4d188a35246808eff1892006c1178f81031a07242978771001a02e41268ee304f21eec69c80e31dd619ec155867f03ea523c42386e31016201c1a0c34113061cac9368b6105be2edc7c483c686831dc450b89e10ca62edc5b085a7183222c44bc430b8086027c0e780231216006c11784a900ca0c2c29785671f02158c49381c91c7607d4323829701f609f413c948f12d61eec2a98c45189e310c05c8eff1a02352456c8b2f1a9a19fc33d818f0dc605240a0834105be007c9368a9913062ef47e6434180ca0f1c1c083e50ca62edc547859f0b561a5460c88b506b10c2e00d822f0952073c04f8043068207d40f981f10c8e0864232858d0b221c741b3800b049a3b8c1a282790e760a8c068926d06d6114405b830b10da21ac1a1842314a2256c35c911086cf073c0218553001e424c013840e868b093413c80cd055d0d0600d822f095238ec7c281c908ca0d1400790af019a0d021a2c4a9001a0d121a0c01b045e16340e484650396073c04f80432126003c13990af0e3a05cc6b7845106ce427214fce3b0562398c106804f04e6424a0e7c043003608bc0e7858d08720a7c65c84a906820fbc71d8f8503963ecc236d4f705590fbe0fa81f108f10a7e00d822f039e164404f802314fa0a7c1a083ef212611b4007824d214a4a9c84c446d803608bc0e78341212612a47c2802703ea07cc38e8465081f1cec93643ef895200340f88345809e0d121a0c1111e9e08346d581f104e202d214fc09f003608bc0e7858d0872232c2c8802314fa1dc414f846503e60d040948f4f1e5224241e9896f0e3a313439b8c111a2e211c72187fd07dd0d060e7809f003608bc2c8802314fa0a7c2328c5306820f4c9348ebb0e390f4e4dc84af23f90d060e7809f003608bc2c8802314fa0a7c23281f318a6163421c948b0086424c69c926907de398c4dc824d213a0d3c1a0886f12a6425214fcc53039e027c00d822f0b22008c53e829f07de07242c6843900860f4c6578e43009e02dc6e8800f0e620c04936899d10da0ffa1e9c1f503e249a41e943ef856235a40f8873107a73d3c849429f803608bc0e7858d106a34e438e90910e6a0f4c93641cf803608bc7c081c9031a0c1471d81cf1972027c2b18567124e008c0218f8103920c1400d822f1c76345c237896d189a30446238ead1baa310c6e28c4f15522cbc624818d079e42c43b880650a5e093414f8c531e2618642fc83ef025242443dd9099108e1d1c400880b081e46748d9813b12f236b448188f7117d103e00f85a306b22f7418b8ba10bd10f3e00d822f1c76027c011835194fa32e204fc01b045e027c220859714f6010c167801b045e027c220858d1f0207240c68305195e38ec0e7824d1c06027c220804d003608bc2c68f8103920c140c685971c76073c126829f195e29ec0118c53250248047a780550086158c03283510f9e1dc40718d6d0cc225c436e865d11e60f5c16f88d30c6e119c29788cf0b8616742cf859b079e2ec460a8c771942211c40088072522391c8b88cfb0976103c4998a46879f2b64597818f06b204ec74a430583e20a5c808418d8542063204fc01b045e027c2b184350b190a963b88846813f006c117809f0ace29c42c84221990e27ba0c8c9b90df9027e0c8809f0f5504c60a0806b031d044e07d87db2046242c77f8d011a9245bc1e68a0f0cfe19ec8b69175003e0bc45868bb316de20b4544865312660504977409f80860b3c02680230322027c08982271c061a54126928104f9044e0c88447003608bc0898caf1fd5044e223801b045e) (q (ReplayFast.packedGroup 6 0x29b404f801a83a342447718daa836f1594a45418da7f60cf20bdca73223e044e42f80f7904e3472078c7410c6903960a2801a809f1fa4027409f94524b4c51693fb090e3552027ca7314524b4c52d8ed080472424696401b803608bc16780230ace29cc2c84023859e063400d822f0046019423440438a8a2d6a011c2cf022606340bd8043003608bc07281f5292620a47c28023016202dc0279264804706dc00d82cf01ca20a40bd81f5280a14bc11794930e8e0ab4089818d013e010c01186f31bfa216405c87bb01e204dc0a48657246d03c6465892712da313c597908315522b646228d491b5a063c1fc831701ee03c4132944120ae50320dbc01b045e06340bd80e529ca119c167871b055a027c0118043022609743fd94530292232c18540e5813e0ab44938023059e010c089818d02f6006c0db82dd03be07cc232846701ca14bc15081d1121203e43ed896b188a313c6238d011a922b645978aa90cf619fc0c786370b3205040a4825d0dce217c36c85890c02232c939895d11a623b4125835907ea0b7c00f92cf07ad097607c8927121225ac6278ad9031e05240a087db188a340433d80c30cfe2cbc6a48af908f2167c12e928715324a545de865283a314bc493842b10b621642c486e1221605246278ad9155215440c740e580360b740f9846508ce077c167818d013e010c0db82ad124e008c089817b08da0abc11b81d1119a531c6228c4f1886311c57c8d011a922b645978479085621643709273029249dc0c780f701ca03c4133826528824a5474a92f5281911e6466890901f21f6c1858d870cfe04c409d859f0b3620b46798d7f161a09bc293940f06264eba0e8c2cf031a027c02181b708da0abc00d82dd03e6119423381df055a249c011811302f608bc0e8814908f21b9c42c842b121203e4a52871d04ae232c4b582190e761ce406e8f83188a313c62386011a023524597927312ba19fc469824b06b20b7c244424b81f20c5c74b8513049616ac80e41d1859e063404f8043036e11b415782dd055a249c011817b003608bc0e882351bfa033c06e848c88db0b74167818d013e010c1568927004605ec00d822f026e083423681d1046a37f406c848d891a03e49c68f1a891b10ac8fb86f30d19074600d81f308ca0b3c04f8043022606340bd802303a2232c18586f3270511b600d822f031a083409b82dd03e60ab408981f108ca0b3c04f8043036e249c011817b119a531c1858c4f08562b6442c818f0dc203dc0c180b701ae08d424183dc85bb063402181b70226006c1178f85046611b40c6801b045e38ec6158f80836f0b3c0c6801b045e3ecc0db86f91f0106de02182ad059e337c0a48fb3013e008c089818d02f6006c11782dd1c763e1411981b70e821cf4106804f29de036406a80b109f2447443080f91ad50b7602182ad059e337c0a482dd0ffa027c4938023022605ec00d822f03be07cc0f8846508ce164442588cb22160c2c6278c43188e31c456c8dc51a9a49cc0c786af0d62461407280f10c6e2d6427c8d7d0bae47da0dbc043055a0b3c66f81491f66027c0118113031a05ec00d822f1c7608cc05a848d036e1d0412b80b7019e037427c911d01f2529a27cc84f11960c2c34642ad859e063400d822f0ac611a403282ad291511a6119949303e62c8c23242ad808605ec07b8023121611a46278ad9031e044c021817b01ee008c485852708d2311477f83cd05c60f2406082ac88d3027ca3d8112855b158c16e8137055e08dc00d8469045e063415681f308ca0b3c04f804302f603dc01185271216044c6228c4315f23bfc6a48d4d079a4abc8ba82df22da13e448583c9124a050c54c8cf30e322cdc40b93da88d3158c04f8023059e010c089818d02f6006c1178083119a11a4232948b1216149c07b896f188a313c6218af91dfe352456c83cd0792063c16f82e3018204dc24681df05ba0abc11b917522da12bc27cc479143e09bc4c18cb2895f49dc0a18cee85bb010c0bd80f7059e044c04f801b045e0b7466f448d9c760ac40e88fb288d3044c0c68043003608bc0f98469016e08ca234c01b045e06341f5817b0abe07cc7c2800f009e3d121f5c23328361232167c17b059e010a08ac5632915044e021817b059e04540718112868310e42978f8107f20bd48664113822612bc0e1d31b1f01045604f8469022610e48a5892707d6380c05c8065008606340bd8023038623244b68c45189e310c6238d0115b235346ea8131031e052466f8479022a361c25789090cf619fc297859f06822a6460344af8226006c117948c8683166c46489271c9a1eb440f87490682186208ac04308d2052466f83eb1c06044c0c6817b003608bc08a86e110b24c6ca7644798f761f6c84d43eb8dca044e0c6801b045e044c119823503ea07cc61584648227010c34a8e03017205ec04f802300ca0b3c07b8527121611a40c6846f12de31146278c43188e3bfc6a48ad91a9a375475683cd0792283c0c7813107d60f9c09b814919be044c2b38a730562420476b8a608227337c293890b1a9245b48ba906507a6044c5fe86e110b21eec21592490e8e207c7264469803608bc203c5631a350f4e0038b5f0eee08720afc007153233cc563886921fe24840af434f9baa441a1a0c92701f21f6c1858d870b3e166c98f8e4d0e9e2f72185c90901f2) (ReplayFast.packedGroup 6 0x26ac3d482b90f764dd413f811f1d821f2401c871916c22a6c6408329248227b2161c2b905850b3e31288890e7a28aa161d3c3121a32fc08f827e84db0334027801b01ca34c4222803d0b1a15e42528376819b03940668d31086600f4161801a819b006c072939514f210cc01e858d1ec2157406680a72432069415c81c902161d92066c0e500364e5453c80cd057200f40728433273e493a066c0e5272a29e400d803d086616347b082bb11963cbc027880f0572006c3c3936b1e3d00f6072822f09c2135c01e80991a6a023406684330aae34341ce8f9f08310336072803d1a6a02e427080a7119e019411784e90962013c1368927298e313c59792c106be0b7c2fa403d845e138402780e50036033421f803d057625846659395155a405408c84ff1ef900f6066822f09d21384027801b119600f453c809f216a2074492854f02ae36ec6278c43155237146a683f90d5e292c47180c90f661afc1c882ad9672321a01ec01b057200f2148c6f72075033601e801b019a0ae4270826d00360394465804f045e13a42588a7922c2454c9ca881d124a055c94c854f189e310c6238b2f155237146a68ead07f24b54525837f13be4b045138609262909b600d80e5032f0aec4b0817b88961c146d240cd807a1374072801b02f60aec4b0844b272a1c1468e809f035a06bc3c98ea3019a06120bdc7bb045e13a4270804f0036039446582b914f234743f293950e8e040c486854f124e259c6228c4f18863bfc6808aa91b8a017c04f815725aa3d6c0bd881d0b8105ee4d389ab16b62e8c65485e6813f03943779084807b1384027801b01ca027c3f48ed512c2203c465803d26d61dc40bd8ec104ee07dc747417b8036027c3f4896101ca138401e88cb197e25bc6218d4d1b8a313c5548b2f1602013c407936b0efe1e1c3b88ed50e8e1fc411784e9096205ec21985850a9e249c7068197026e055c112c6eb034d065e1fc837b0a0e08dc1399345052505ee86c81a5124a04dc96a86af0c7218ec5af8b61173a32044f68a4b148a48b42a689a70082012c43d403d89c2006c072809f0fd22584465804f087e04740d2813702f600f41ed8d0d21960dec2a78927168e36ea0bdc0e5087e006c38783da813f039400d809f0e1e05ec2c593c3003605ec15d809f0e1e0394027822f09fa162c6888a7909c2232c28284b112da311c7568197121a28ac08f8983035e27743c386f6832f006c0bd82bb14f2027c38780e5009e08bc27e858b1a221384465896d1886371427484b1044a065c08f422581ca006c6e881a5038e072c114821b1a1a432c38e883b205d065e3878d11119625b46268c11188e3ab46278b2f101e08dc0718ec1022e09c401c81971a1a1064188805d06ae3a3c17082e50ee2314c42389dd21861f243de919e832f232c4b68c431a9a313c5548b2f1602311477f880f0a9e1b0c73989ab032e0fe4149837f03be07b49608e8f15ca314c03e8006832f052c926835707ca0f1a0bdc22f013e1414514409f845e027c2c384ff1451027e072822f04fe3b0408f827d0452072c9ba93cd09c2013c00d809f02f62ab49ca844b0342153c49388cb121a218470689a312cd05ee117850313ea277c27084dd060e013c00d80e5057629e42c58a21119624344078d1112de310c6a68a4b0a9e3434938910522f61a5c2e4888c813f0394117827f023e038c9ba84e909c212c4027801b1452141c15d8a7906f6232c486896f188a311c77f8ead078e444c1e482e10a562dcc609845d1356276c4ea877f1325013e07290b90896013c0bd8197088a232c219843f14da027c76a87ef0fe232fc4b78c471d5a09b40e481c704e635542c884b1045e08944f9850714be23b41d3800d01ae4f241488d3d10621d8c1f0870710d63d1a148c0e5134a26dc4ed83e10f0e1baa136c0e52172112c22288cb02f610fc04f8cbf12de313c5978197086609b47478e3b00ca34d4258822f017213a4960426d82f6027c76a8a6d01ca1d9c3b681f71d8209e41368cb11a7909b60bd80e5013e3b540fb8ec10ed61d9c85c844b0036013c22288cb087e32fc4b78c4d18221eec2ad8d5504b23cb496b80d5014e068c3c38db9101a211a04fc17b013d013e0bd804e84cf209c962417b81ca42e415081970896006c22288cb086610fc536817b29be217c42d871d24d61c0437787bb0e8e040c4868157125238cc6228c4f1886311c6808aa91b8a3754707867f0d9a0c547ad93bf0e42342c148938e82f7006c15c87fd032e039485c844b003611144658433087e20ac0bd882702ae24a437d87010e3a040c486871f12d231146278c431dfe34046e286af29761ac431c863d0ba6175c2ea8f6b1a26383c51190c1255e01f41368020832f006c0cb82b91971065e0cb8d39013d065e3b880e52172112c00d8445119610fc536819713e227cc1178cb9057216446aa8a5903924fec76a87f126d61d843ae880d1a2e068c6634197832e0a8465c419784ce0ab407290b90b0a35542ad844b00361114465843f14da07240cb87e9223e06846e841978ee20b3c3b0875d1a2e34d40cb819d03463b8c13c936b1e5a20346dc42cf867a1cd43cf42ad94da1e743ca82a11daa28a2150c2b90035099e5368d3d1c621d7c45289bd09ae164212ec8ef0da504fe1c0891d07f104e609f813919e5092e6aa858c813f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x224027814b1a62138421f80390bae40140d7870102a329f42cb414b82ae153c492881d1196534c6d690bf062e0c4c6278c43155237146a683f90d621abc8c28e7314962384064839116662e7c22e8a8f1832179c17385a521a1013e04489250036207401e890b0296153c0ab896b0b8240846228c4f188626a44d389ab1dfe2aa46e28d4d07f20fec71186b10d5e292c2fc87b31d0e0544027825b1c4e148c3358b5082a30c441bf803d01ca13842228d3106de0ca48cd82df16362e6c5ec94cd0b5643420a5c089007a006c07284330296033481b80e303a205442708d31035a05a4686802d005653720e8c0e5086640dc81f81691d810546492890b119625946228eff1c4e310c6a68d491a02207429387db22ea45b487983cd0cfe235c13b82e30b622e5c876414b81ca10cc01e80890036052c0a884b1045e13a40e88a7d1f910746492890b119625946238ead188635346e28c4d188a207438086fb21864bcc11f8e4d04ee15342918dcb265a1c643e186390d5e0a2c3dc4151811200f400d80e5029610cc0a88a7d10ae213c38088550df609b42c68f610392074213bc925119625946218d4d188a352440e8277149a39cc72689ab05b909de49288cb12ca31146a4881d0a8e153413b871305bb1f547444277924a232c4b28c471d5a310c6a68c451a9209dc3e182dd148a28644d48e7e85bb281451a89d513a6131c3bb932c84ef24944658965188e3ab46ea8c451a92287494a8e8913c63dac3bb90c301d61862136c9251216232c4b28c45047e310c6a68dc51a92340477f881d0a4e108408190e522ea45b433f89e511ae342c2cf854d02a60c220a8c0e52729052e41c80e51a62138401e890b0112249453e88570e021beca3f82331192040c3ed852703be25946228c431a02352493b8ca91c1e3a242ea89a7064a2f92044c03d01ca0224698814b1fae44ec377414b81ca0224698844509c200f401489090036153c493896b189e31345548c1104da1b240d6813721960fec0168f40811300f407288cb01123c44377826d14fa303c85a8c49217d022600d80e5119600f4014890912de31146278c43188e313477f8d011a922aa46a68dd5182209b40a8854f124e39cca69808904ee1eec3e787d50f862f745ef8ba1047e07341d287fd029621646898d7d0ee201f46c8423f8b3a428a044c8cb005224244b78c431a9a249c2a78e73189a30446278aa9188a3bfc0538089047e4a5c40782c30d86389c52582cf93564cb213bc54f1196249ca69890912de310c6a68e73188e3ab46278aa9188a35246808c4904ee20541678a17143e25e451985230f02275425d932c859f26144c38bdd074a052c6898d7d020219fa13bc54f1196249ca69890912de310c6a68e73188e37546228d4924c2461452589a713563a24291825b16b24cb40a58ba11afa1e042d18cc084db0394014803d00361bac3778787101e22620a8c0e502e210cc014803d206e40fc07190e50a4e1f6c4f289e30792286c33d40898052242446580a70a9e249c4b38c45189e310c77f8b2f1552353411f81a7252e389c7d5825b02a2052c04483f5078e0c4c926408980523bfc71380a707ca09b400392cf156a0224841426d9dfe1e74171835906ae0f3400a84b10a4e428c11a82771c71096e48488cb124e259c6278aa9188a0fe41fd8e25027e0c5480e92cf0b56428a11fc927119604dc86583f907f604fc711801106fe0c54a358007156a0222112c0e509c2111411f41bb81ca10fc09081ae80bb232c492890b12ce31146278c43188e37146a68ead00b90336072843320750176554881d0a9e055c7ad9261230a39cc525902107f238944d389e31d0e0dfc02786b31cde37c4a4b85ad2145013e1bf924d299a445c5db845d16c2148c26381bb08f500f600d80e5009e033402e825b087e112c01e809f82ae207446589270a9e534c4b68dad189e310c18b8aa91b8a35341fc813f1c461abc7398a4b06fe1ecc136403d80ba006c072825b0896232c066804f124e10fc2a78029013e2434407896b0b82534c6228c4f188631344d489a71dfe2aa46a68c11149600f41618bdd044a052c67b4225921a08946be88e3020241da161c77f0f92211a112c90d04da0df427783c907ea0f140809256807b039412d843f019a013c22589270036027c014890d12d631346088c431a9a311468082a1007a4f2c865880f0a9e1ef437188470cf61e1c07180a7044909b646589ed19022a3c60c8b61131616b4867425b80ba013c00d80cd0a9e00f4072825b0b2e0aec53c89271196203c4b694d3189e310c6238c4d16022aa46e28d4d1baa30449308e73134e26ac136802922f61e1c42387c90f7a2f745d08cc10b3a344c70c814b071a0fe2136c54f101e292c0ab83f90d5e032427b86e30d7e32046428ae715ea07b4124829284b700f400d8597057229e202ec03d01ca11142c682c304da0394698803d00ba314c119405d80ba00f4072801b27961114161826d1a62033402784a70af20de423084fb2786096c7ee886b1dbd0176066804f00360b0c13680e51a62111401e812d094e15e427f8379059e476402e8fdc85870394222803d14f2165a136c0e5088a013c00d80cd0a9e00f44b0880f0f0e249c464826d09d2163427e84fb058625946278c43189a2aa46a68c1124c239cc5258847134e) (ReplayFast.packedGroup 6 0x55c4948089007a242c072896b1886371435885d50d5e09246268c1103ba23246238ead188a013c53986fb047252ec11f8e370f02312a124c8191c290776072801b10261abc31c87a703ba1bea112c089018e00f4485801b01ca0614494896b189e2aa46228157009e08943c3878114e61bec5ee8239047e0e92112c089003606140ab80c7007a242c072892912d6313c55483f906fa0dfc4648dad027e31346088c471d5a310c6e28c45009e089453986fb047246c411f901c8473039422282a6844b203438388470d5e19443e58d88830b031c044803d1216013c00d80e500521bac11d86ef0f9e1e1c4b78c45189e311c6268d011a922aa46ea8ead1822211c4018809050e0a2409f823904d6312c4c286cd0b3a0f641dd8884818f022401e890b009e006c0728185018e00a43e78225047625bc6228c4f188e31345548dd51d5a3044423880310120a1c144813f049208e41258445047e312c135c923114236b2125c0e51db240fa11cc61919a2166c00a82390b3a1c646d68efd157600fc043424980360394063824918a61bd2124c03d003603940278089030a031c11d890b12de313c554822500521f3c6268c11108e0a1c144917b088a311c75691b104961ff412486d2849704fc48b90f11b5a0fe44398f9c8493039406380a7007a0224027818500521f3c485823b12de311468086370cea1664317423b81ca232c464844522f50896027818501ca006c3b893b4818f013c0c28089007a242c00d80e51252055c406896b1886371435886af0ba2031c2229233044908be47087b31bd5089646586371252242c4b58c4d1822211c9b587cf023e1a42063c01b009e0614406892902ae022401e890b01ca25ac6218dc50d5e18dc6268c11188e3754063811f044a1f3c15240c7809e061407281af00ca029c23780c6844b039481f801b009e0614406892902ae022401e890b12d6310c6e286af189e2cbc6228d011dfe038c7608e43023e08347d5803900b208943e7863d138212c43ec867f002a4b020c2d35d223e1e4ca4040c7811200f400d880d0f0e4dac30d88470b321f3c346408981ca10fc0638089023a40fc135915c818f013c072843f2296006c15c80e5087e013c06384e11a6208ba063c0e5009e10fc8a5801b030a1bdc3c380c7005224a44068121007a531c6268c11108e1eeca65827f1aaa0e8a0c2c0c7009e039421f914b007a006c3e7823b0492022412584b109c242fc6238c4d030a3ab46088929123a1bac3c392f3108e4cac7e88f428497039408e843f229600f42c6856105050926072843f009e232c270822f86f20bd412541858036031c07282490dd6055c027843f2296203411d803d0f9e313c6218c4d1552371460894bb0d621abc4238ccf05860ae431c87710e322d7c08e8b39173a069413581850072015c2f38233114208bc274828b07ed09ae072811d087e3d5a124c23b007a013c072843f2296006c38382b9023a0694865816b2396357c940946e8477013c072843f229600f43e78909018e006c03280a71a6a34c423787870e0e02e46968c47189a3754608861b0c32211c2cf880310120a1c14482391bf636b20ddc86f068506de4d889da818f013c04480e5087e06dc7f093c28113039421f804f0542452a027c03d01ca013c21f80c7216a29f40a886fb0036039401e804f018e42d453e843f02a21c0446488550112249440e890912ca31146218c471a0237146a68dd5037608ec0719005023a00e43ed8fcf1c1e17547399277051e4b5211dcd491a02039421f803d0d6a06943ed81371a1a1ac435780110bae174c31e86391446344c70789870f0245b4135872e8377340400d881d007a03940328d35033e02e435a87db0376054c11d86a90c32185c31c87771a2508ee0a987db1a021a6c2e9823b1a2619d20ddc6b10d5e175c2e986391a26383c30d80ff0f02288a0a8d0371e56043469a40c7809e0224492801b103a00f4072854f02ae052c69880c7149632746ee8c490d6217440a881bb121225944648701259106ee07286fb03750546044803d00360394027814b09c210fc0a840c781ca006c01e8089009e052c69884e102ae10fc492881d018e32746ee86af049218f40dd81510df5092600d80e5007a022449280c7193a312413b881d02ae377435786b119422aa44f189e113ca153c027843f04920a2c1fe831111421f6467d896517760e9a124cb33166e30645dd8893184a1942063c03d13c2279400d80e50112013c0a581570a9e249440e92611ce6269c4d580c717aa37145808aa9188609dc70c886915d22a6c59c824903da0ca414983fd018a0e42124c03d13c2006c0728089124a207493089a7018e3714621827710d22ce470c8af317aa2aa458089e313ca013c0a58d3102ae153c21f8039000a40141c881af07fa0c4402487d905262594124890904db0ae437d40c7803603940448925103a00f493089ab134e153c73989e313c22794027814b02ae1ac4357830b15da0b745a78d6715fe310c13682771be207b467d88c905262eec4b280c7074f2424328430b807a278c00d80e513c20224492881d24c23a644d3854f1ce6013c0a58d3109c210fc5d288690e32240c45e8277188a09b42f385a1110a0c1e16f837885bb2a6c59c828b07fa012c194428b81920e4213bc903287d09b6072801b007a)) (q (ReplayFast.packedGroup 6 0x23340cb8e33188e37543c690ef03b9092e38287010df6006c890804f903a24a40ab878d1192013c037944281cb00f438289290e021bec0ab801b023a06948b180e5224220742a788c9047229e442a890904fe259411b8c4f1886311c5808dc51d5a0a4ca5d86af040a18e44ab42398036165c5568ced09b641a427e87e303a3076c13c40e5823a006c0668597155a1274273846108fe09e406a8258819b1c1453c814b14e500f601e843f023a06ba01ec03d01ca038c08f81d10472055c465890d1c66311477f80cd14f229cc7d58e270a9e096a11dc2e5203907467608039023e038c00d878d119e074411cc2bb0896369210ac59b1dfa4d94a5941dd803613446278b2f15520d7c1718aad0a5e3bf20e8c01b010a055c494890d032e50f47198c451886311c6808dc51baa383c30d87bb0cc621743fe86ae81cb00f400d84d102ae06bc2258929119603943c68085287a065c0a981d1189e311c5978aa91baa3ab4992908325d20d749df92cf07f2150c8a389da83a324a47199123121a32fc3f5926a832f006c539815381124a62072c03d035e112c465892902ae006c0668a7914e6242c02e881d0a9e36a48108c4f1886311c2e094d3165e2aa46e28ead134e388c1fc86b104b60dfca4b80792649033682980c7a9021e446c2885e8113153c46680851252055c6278c47165e2aa46ea8e231c4a3d6c1fd83f9027e0dfc99784c5203a4b3c2d282150c3500f622281af1d8200e408f811d2242153c49b881d02ae00f45b4890d12d617046278c431352269c4d58aa91b8a0fec61a92d4807b11140d78ec10072047c08e91210036013c15d803c809f1e342a78937103a055c48688c912d617046d68c4f1886311c4d389ab06522aa46e28d4d1d5a2c6c711813f0d5e292c5fc8bd916aa18e435f84c91a0d00f62228da48037006c0728197007a006c072804f0112242c063852702a6033449482b914e607443ed81031e3631146238eff1a0235248b783cd1f52283c33d867f22da43941ec8a1f003e18e44c489ef19022c445c98a8f1832445422e82f10b620c5445989af17cd074637d9128819b03940a980c7007a0224485804f003603340e8896f11920ae438041d1988a09b40c2cd491a023bfc293890b0fb6040c0e840cd82a600f404480c70a4e242c02780cd0fb6040c0c288c912de311477f8d011a9207461e4867b2756439406484f70c7227bc1568392830b03942199037019a054c0638089009e00f400d80a7035a05a46868011005a00ac0c284e129b9061608187db0a4e242c465896f188a3bfc6808d49255e0f2433d867f275643948b684f70c72418a0a9c0c701ca013c00d8153054229cc415923482a70ae437740c78476092c11d804f01ca031c2198fc914e6074400d880d02a61c1c0ee823882a700f400d80e504d6232c044890b018e25bc6268c11189e2cbc6228d01047606140a68153009e10cc7e48a73101a04dc2b280a7052206943e782c301c6163466787190cfe12c454c801525d108ee063804f01ca10cc7e48a73007a0224485801b10061efc11d826b119625bc6228c4d1a02304442387710f0e029c14894bd01c606940b48d0d28de071c6af8dd084d7013c0638565266908ee02780e5018e10cc7e48a73007a1efc00d880303a2022448586eb04763ba20c2c1850497013c07280c702e210cc4ac8f5f06223f24539801b03a21bac3c38565083e00f401487cf04760224485896f188a313c6238c4d1a922cbc7568c11108e1ff4404824b130e1c6414184e104d64caa141c04f01ca031c21982b484d726944e18a6706ba23c4281807100fa49d41d4424b942e335c112c9df28b10616063804f01ca10cc7e48a730aca00f4044890b003620340c282390f9e4cd4465896f188a310c6268d491b8a304466782c316c23204112891b0c761aba11cc01b009e039406384331f9229cc4068565007a0224485829111921e1c99a896f188e31346ea8ead1822335c4ee8847092203ac3e58d9d0c32174ca1641858036013c07280c708663f24539880d030a0776072804f018e10cc7e48a7305221e1c464811f007a261c044890b12de4dac6228c47189a472c77f8dd51d5a30446868847034a284c0328d350c36186405c8367003e193a0c2c01b01ca00f44c38985009e031c2198fc914e620340e885650112242c3e78707266a232c4b78c45189a34046088ccf151206145c7867b0cea04042d8418581ca013c06384331f9229cc0e88707014e00f43e7801b130e26144068089121638dc458892112ca313c6218c4d165e371460886b1108e17844508771139e288ca3f82e306ad031e01e80891216013c00d80e5018e0614494815712d631146218c4d1a92371460881dd0dee1c043e7880d0586211c35886af199e52ec31c8b61190208944c28e370472272c13542398a92150c73f42259216285c50f851113dd077604480c7007a242c00d80e5030a24a44b58c4d1822311c7568dd5188637146228d4902ae013c46481dd049208942a485431cfe092c3fe880d14e61bec11c82770ee21e0442d87190f76372c2918a1e84ef39fc4ee91b101d6372c30d859b0e31092e00d803d018e061449481570112242c4b58c431b8a313460881dd049208942a185491cfe23246238ead009e1ac42ea824b0f0e211c66187cb29c5092e0c280c70036) (ReplayFast.packedGroup 6 0xcaa2c5c6390f4a19da201c56f080516260808a8a8af301ec75042418e2a264c6288b6f105a2d4c4f4864b04822db22b0c53f1b91157600482f70d9e4a722aac11f034d154608e9375034a15261268a368a8724949ad452b8e0610dc9b6452181ea46f2283c91b2861130626084b51b95140e49483f889fb2d545bd855489f74014602832f07a2106227cc50d0a32372a270c2f726911376490891b1c31131e680867b0cea131c26bcd011a9219d443f8a16898f03d42d844c58a1a4e6225dc45b0a7612e64f68a46892310947a8448d96a6362a244c909123a35144f3863f1ced121e3fe880f20c111ee2148f3888f304048ab446f81861eb4677400d801a0584101446d8d521ac4061865088d3248448d8cfa87fb52f49ec867e847709ac1af823b06b90e9e09e8e0f0f86344a1d1c44115590d9e7db908f0f2252021a7c63b13c24dc45fb8c9117a63a5c50b86af0a1a204473f42dda01e0aaa15ac9310f4e391c45b85d517be2d846428bb70ca219ac33182ad0c2e2ec45d38de715b22cbc6a68be518e60ad420282dd0617050c0c742dd97be2c845118327099a52541af89d50d3a0b9c8cf8e8714890ad63d3845b0a7612dc52389d5140a1afa156c06b00ee288a152c04d0cc618f47b58777054a185430981b9116e33ea152c7470036391c026866b0c7a2e9c6f3927718e6077c1528a750fba2fec65c8c19267a22dc0e590c3096238ea152cde718e62e9c93b8d4d17622b6440b82a50d3e24c467d818f037301ac0dc42a58eee4ff42bf8f3085431ddc93b8e84851b1aa45e68bcf1a0219e4689877716c909b631d89e104da1ddc2e989a916ca326c522426d93c2242c28e8d130cf22efc5e28d4d17e632447268385143214ec73f425b9cae396431d8f6a8017002c0ed424b80360acc0ad4239820203bc679420f8ace081641b8eb682b700a40cb917b08962434219819f00361344465815b20f251cc53989271b5231146278c43188e2cbc5548d4d1d5a08142a7824b047204dc71183fb07f2389412d831506fe493499291b11312148c107847a8473153c49382388497153c49388cb00ca28dc1af835d21064ba405c82e5062a493477e9185051a2d5a11cca850dd6069c8808ec1290217bc71c862d05ca16648684205a2f641e42c486eb005205bc66f91790409056e3758029009e05bc8bc815b0ace20dc102ceb7001e17bc330415b832e067c8bd8433089600a4027816f1196006c3c584d1121a25bc6238ead13b627746268c11188635346278aa9165e31146808eff0dd6249c8628205108e056c38f872b0cea18dc91b871c82b728cc520880113563404014929117ba2ee40ad8865131a21fc5ad867f0cea388c05d865282b72b2c72383a50702239c1fa870d062a056a102c9a713561f243de87cf10822a245ef8c51040a264c72382e108e644f2102c4d110ca0b944c6818106ae2d6c0368079242615140d1c4ef1495067e05484450dd6461c375819f005a1b220cfc0090152111437590d91fae00bc94e85ed0c5d065e21f90d90dd6400c08c940283270fec27883f682f73c0c22b919e82a73134608801b02a61eec3c5884682a71bdc08f8c431b8a054c0d381371b3e1abc2dc864882a7047c99c8a3681cb236c472896b019b1abc044cbd31899017608f86f7035d00f601e804f857e006a01ec03d057605ea01ec03d0036013c066843f0346067402e819701ca1f9c0a9819280bb00f4066843f009e0224494806502ae006c02e8c4f165e2aa4465826c819b013c01e801b019a28dc3808d4726da042c06a827f04f21f8c0ed846108be11fc2c685970af229ca027c089125200f40328157003611140479121013635940548ec1103a013c05c8445003608e41488a790f1a23247f98d190df6175c4848a9912ca167c1a78c46811324a401e8157003602240cf808f2242026c6b280a91d8220742a7824b047229e43c688c905223fcc37d8855121209fc4b28237189e310c6238b011b8a3ab41498215297608148b8429181aa035c13f82791a3e1f8c17a81da849700f40cf80a9011244840478ec11aca006c027c24b03560364027828f8fce1a420cfc089007a033451b870126da042c06a819f0fce09fa0cfc089007a033451b810b0e024db406b83db017224a4032815700360a446278b2f15520a0c14740cd807a006c0c382a10df6067c07280cd0b2e2ab424e84e708c211fc88d42a1807a006c0c38fb903560474072811e811300f4222843f034606740448c4f00ba23340cb80e51c661f9c485809f0325017621f84450522077402e8a7921a50a4648688cb1c65022601e819d034610fc222892900ca055c00d8b2f15520a0c0448a3701720a3e26888cb258107765399322811324a40328157003623340cb80e50fce217443087fd0ee234642ea81930a9e022409f8e33120e21a20c9c8611d76064a072c1dd003500f60ab801b007a1c1437d870112520394222843f010a23344868e33189e310c6238b2f155237146ea8249042a09b438c8783208109b6141826b04da12e46e542838a8633e2136c35f06ba0b9417183131dfa150c6e5426b898a41c210ac63910261aba0eec90d119a38cc6238dd5188637146278aa9165e0214494815709a21e34992908327664ba48778215220d039601e870512521c0437d815700360394486824b010a))) (q (q (ReplayFast.packedGroup 6 0x1aee4858649825212fa0a0c035009a147428f812905b21f9c1698cb9097e050422a814925320f6c2be8c4f06f62aa428144bf9ba2424c0e581c902f20d667d991aa81d700d4026844f21561bec0148929119a242c4b78c471baa310c6e28c451dfe147408f80eb06b202e41bf86a51a6a06946cf8843038e46844554359809a00d4485851d01d6047c22790ab0df623344b78c4f171618040148929188e37545548b2f188a3bfc1ac9369034a04dc6cf93c50022071c997864509621aec9df4359919a242c4b78c4f171614743008929189a30446218d4d1b8a2aa45978c451a923bfc29f880b22663d6c2c19185097e49346e58359078a53541f294b481d7047c01a804d119a25bc6278b8b0c02113c01489291552311477f806501d601c403e81a50b0604dc298864506fe4ac41e24645a49a20b46c183cc88db0d7c1ae858305c6124ca2840fd99e6493407e83cc88a31bec3f38555250a34d40e58eca823700a40268925006a23344b78c431b8a313c5c58c451dfe01940758071034e160c07190f7023614bc29d8535079a07c49268ecd0d4902ee48588cd12de311477f80bb0cae35246268c1106d6310c6e288470d4a1aac3e5891b1dfe181c7b592a105ca33d405e83c4820f3bfc4858029009a001c4168d7d151e2b1c5608c831666056408383c909e20e4c324891b108203920ecc04d006a2334485896f189a30446238dd5188637146228d491dfe14740148925101644cc352845103b2186c9df88470d8a19120ecc035009a1474466890b12de313c6228d492266202c4928c431b8a2cbc3b9877d108a2d845ef9295176e0764236445180e201f42288645108d1a9632b86af0177030405d83c88caf02fc06483c88c8b001c8ad8ac702b21ac2228c7730c1253543588e6d0d5105063708e00806b11440a0803514f21f9437d885d003621843ad87a30e6a518a01ac04f006911460a28034843b4c5c5164035828201340ea8035005224a400d84d10f1a02144668f052532313c6238b2f1baa3ab488389dd10f2007c3224035828201340ea82d914f208742b3882f006a1144556403594f21f9400d8a2d006a28a42c8848118e204a40af81fb09cd0876026801b09a21e340a08085119a249c78294c7189e311c5978dd51d5a443410e89dd10f2191623b838b8e5645aa0f7c5d51c31050600d8085009a233432b878d09a2050401490bf125231146278c471e0a2cbc6ea8ead0d664ecc88387792362277400f91b3236e46644f38645171e23dc473838b16a505060a2801b09a21e340268657010a2334343814103de313c6238ad9165e375475693b325d2181488686191fa2276c97985b30eaa2e3c5c6882d01ce17a20f7c6a5003613443c6804d0cae021446687e7025205046e88c4f188e06c45778b2f1baa3ab410b86b30c0a0d7c30c91b11fa21d5c0f7821d1bdd17762ee86188caf1a9400d8085009a23343c684d10cae00a4361890b28f6313c6238b2f1baa3ab4974835d220e38a49df8fd113b64bcc36885b28d8710cc37d801b024206bc0d5864f030e436c0668a968caf051435285630d861bec219816d0cae381487b8121023601440298aa11fda24ec20c46c3803613443c6804d010a2334361890b28f6313c6238b2f1baa3ab41ae92e90c3618647e889db25e638a42d9804b0da31264367cb8f16320caa361c01b0d4a0b1c36146c782be34f2361c427009a006c268878d0ac6021446687e70252522c5568dd108fe29cc0d884e70916128435c910b189e311c5778b2f1baa085c1ae93bf0ef236748a146b999be4cea073c0e7027a063a352c01b057e013400d878b010a233416c80290d4a42fc4948c47189a37547568c110c361de42688f0513ba007c8d987bf0ffe211a35acc4d182231146a48847143a1ff469f46b386263e42352c2d900360b2c08f8029009a1e2c04288cd086605b4268869b14fa1a944858d2d189e311c5978dd51d5a0d74974861b1b3a1de47e892f313b6126461b46a58ac6006ca4586a509ce11f490246a58ac6128424f82b114a23d7a34dc56308662ab2349c24f05522602346c1290cbe1a42345c7411f7d1a1e163801a8cb30acc00d464f886606ac0d780271a1903363f380cd0c9e006c16386578df605b46a9464f8fbe03347d987e70fca10ac02682c9059a07d437d816d0562423453f857482c7341c2d940cd8fca1f9c2158145056e00a437d804d086606ac0d7813702d2058c86d8c2d0d1e18dc66488eb11de23cc68f890b0c9e207449280cd12dd193e2b28a7314bd192e37d910e8c933bfc6a4890b079228741c990570d010b6616a82d90035191e48c891f1c3107de0fb809300c50d0e02983428c0b0c54036835c82bf398c28294048283006c16382d523ce24a4493882b14e641e4466896f12121f9ca2e4139a1fe247409c813b0282057a300c5370966160a27aca75211a347476d40c589ea03146b145f58a7e4c722f6cfc12985178e40e94c48bc33434a6c45ab898616aa2edc09303e208ca2e6d1ab0b9305e40b9921e8b870bdc00745ad82fe252c19645ab8992006a2d3c17f19be46aa2d1ce531db516862ce88848b1f174c3a486188b17013407d818f15a62ca45678dc515a2340431c8e590d5a1e9440887b10b16175c2ea8605275619ec537859f10d22a6c54c8aab0766365c1af83590966) (ReplayFast.packedGroup 6 0x36749df910713ba50d4195801f237e46da326c82f1e790cde0b6864d0a36450408f93b71ba209fc84981cb0392093c046871d235611943b1833700c51936090937d08f634d2112c7f1023e4edc6e882b103963e6a084c0bb006a133402688cd0106089408482d90fca19143429299189e311c5978b8b1baa3ab41af835d0b0614c432487710841192630c89dd13b6174c23b91468c8b249c29f8107298d04260268035044a13342c782d30211163e22a8083119a4a640a48c4f0afa2b645978aa90a0610141af837b075e038c7b74225806a0b4c05d82d90fca0d2c02688cd006a1334041822502120b6405d82cd2216313c6238ad9165e2e2c6ea835f06ba160c24985350b1e4c9497480e708db0b946e5846d173250922c7c7e50c91042605d82d90211089601a82d304490d2e65c8420844b013401a80bb05b204243f284cd044a0b3425f864901c63bac2848179069620bc535857508a3537c6b4434b810623348858925189e310c6238ad9165e35346ea8d590696063a112c04d119a00d405d808305b204243f284cd0ee210848858c4f165e0d7c23882cd097e19240718509044910865359192844b1ddc3c08083119a442c4928c4f18862b645978d4d031e039c6ac835d25d2204424b84ae82131f948f240cd892612541ae921113b502ee01a84cd009a23340848225019a02ec85f853d020f470c62740bb819a042405d86fb006a041c0908429057a40da083c0cd044a04240148035099a0134466890b28f631146278c43188e3bfc5978b8b1b8a37542c19359051214e4083835f06ba0b9437186a508da1ac2083c035019a13340268225121651ec6278b8b056e160c299853905124d646238ead188637146228eff021200a4466807100fa1914352865712421aac30485d313b646c48a440cd844a04240148035099a013446680cd217e313c6238b2f1716375475685830a6214fc08380850f1a1de41ae89db2362451a083c0bb006a03340268225099a042446690bf189e2e2c2c1853f105e14c46238ead25e618046ea8c431b8a2cbc6228d49005224a437d90ab089e041c22893b306ba0fb4326858f0d621abc2e9868d0f8e108463387711d051a3650f8a1d0f6639fa228c109024200d4066804d044a133446690bf189e2e2c2c1853f0a62311c75692f30c0237546218dc5165e00a449480bb0df6019403e81a7026e046c4ed91b11b962d645cc8b131fa216cc179861306ae174c8a3411b8eee182435886ad0f5a35ca083c6fb0fce0b6c42c8b030ee246c45aa40cd806a041c1648107021202ec37d8225006a133402690ab0852242ca3d8c4f1716160c29780cd21ee043c0ce81f108c2118c27192f0819b013401a810901761bec8558429121651ec6278b2f119a13340b6811b06be0b7c6238dd51716089401481a7019a34d476d80b914fe11b441786190ee2216208dc04d006a0894266890b28f6313c5c585830a5e042405d86fb00ca046c0d3882f03b31c9487b4107821205b405d86fb044a00a401a84cd009a233408f855503560194214890b28f6313c6238b2f17163754756835d25d2160c24980eb0f1a4efc8838d9d13ba1b3c8db40eb82da32e422840bb806a0b140268035021200a411282d10f0e133446680bb217e313c6218c47165e2e2c6e28dd51d5a18042c182d7277e46c47e889db0a6214fc0758dcb16b231a4083807d27663a0a083cb13119a35f4179814f06ae52d48a340bb809a00d4084802905ae1e1c11284cd119a047c3468c45189e311c6268d49165e2e2c6ea8ead1822160c4ee852f0d76242c1b580bb220e186497485d3236502ee02688cd006a0424112878700520b5c08f84cd0d1a313c5c585830a5e1aec4858c471d5a276c4d2830f03b21ad44208c451a923134608836b1baa4efc03e80bb020d1aee0b6937d21c634d2346c11f00520134a3d8dbb12164da49be4225821200a401a84cd009a233428e851f0a1a14640908225058a1bec3f38dd104fe08dc3458157217e14f44948dad189e310c62394d306262c046e28ead057a2d545ad824925e62b945ef81ed10260a4a345c429035e06ac0128d0c844b042401a851d0242147c01482250df61f9c6e8827f049a1a34436868b152d089601a85190a1a14740848029099a01344668787044a42fc6278c47189a2cbc7568c1125e63f444ee89db1426211c40587ff100a2a248a38b0d06ba0d5c03e82f2844b00d428f81090a3a04840a0c42905ae4e7c6eb4109828a020c01a84cd009a23340a082d9059a0b4c11286c5285e05244948c45189e310c6238d4915b22cbc5c58dc51baa3ab40c7835f06ba4ecc841858325e6005c18a85310a7e19342c786af017e4cbc084464d919a23dc481901d17b2262462f8e5d136a2752112c04d006a050416c82cd0fce0b4c04184cd119a1b0c6228c4f1886311c6a48ad9165e2e2c6e28d4d1baa3ab41af835d0b064bcc29784930d8a1b4c41782250d76163c368813724560ac22c7c58f0c9a35ca35dc03505b20b3416987e70d75089601a84cd009a233448b86e3120626144ea822514311b8e44d804d12363ef467d80010bae2e5ca1246d38926133446690c30a6a1b4c4088a4116fd1b4e49288cd2186020c368813d02861b4c54692ca8da7499c5bf46d1831e1abc3588017017e5142362c7e723c91b0e3f3804d28f6)) (q (ReplayFast.packedGroup 6 0x15c75b81cf08ca074c0928eeb1f8207ec15841d3809a075c00d82d90fce049c464892712da311c6ea910d0dc217ea0e7c46703a6038c098818f079a0f2409d81ce83a7074c6e8412783ae049a362c82f09b207cc2b98cb9053e527a342c82f2985075e16981d705b21a143f8804d001a00d43628321245e05240718129007223246f18c4f15b22aa45c5840500ee1bf429f834a8dfb24a41fd85830a06123ca55468585a6013434281d708a60b643f3890b001a00d43628321245e052449480e3012607c48918c45189e3bfc5548b8b079a0b7c32f853f0deb32e4417838b0899197e1fd8583062212c41b741d785b200d416987e7245e024c0f88ebf0cbd074e0eb81d30e3a45540074685806a04a416c87e707cb0b4c190c27f049a380c342400d806a0c841f2801b088a384c00686f5059629e237ccf811b3e16341b681a48deb003401a832107ca006c293900905961bea006c32107ca00d42228029009a047c17a857b0df60034374c7f1053709fc126824f1aca33b40d2829b0b19003624b892900361e2c2228e130a22242c4b58c47189a3ab460888c914fa159c2c684b119da13544ee89db049e284c00688471aca1ffc40281a51cfe04dc24a84991b59125e00d8563080e377c67684d51aca093c00643e5864200a401a804d07ca1bec804851d0a2a142428d91410c9a047c13f8dd10666232426789251b76443c12681b10f1a313c623853f1aca2bbc5548ead0aaa430c4ed81371b3e26ac6d685030022125c967806f042d0f961688321006a0bd48a082d70667047c13f824d1aca093c6e8922f021e072c08483eb02ce0ccc38e875d03ed0bd608f843b07ca069404d8d65049a09fc13c87ed1c5a0bd40ed8d3087cb10ec79b8d9e86430c8400d82c707c91b3e25e8dca87cb0c8401a82d907ca16463f3856714e620bc374859087cb0c84093804d05b21b4c3f3801b0f1a23240408035124e25b46278c4715b22aa46ea861907ca29e437181490d9e039c6ce85d7031e152c07983b523360fda371c6e125590f9602688c90642006c3c68081024e249c4b68c471baa186462782d90da61f9c01a86e319be0f94374c05719d91b8e291851115b2052436780e70bae063c2a5924687cb0c84093804d05b21b4c48585230a22232400d878d0102249c4b68c471baa18642e8910d0b32310c6a68c4f15522b646228eff006a337c37086e50dc6038c0928eeb031e3f047ec8a93056225740ef8051111e528c16f83c707ce0f9436f8b9d17462d54a228abc8dc70b6437146e58dc2337c2e88599009a249c00d80810a5e17e437180e3024a3bac0c78fc11fb204ec6dc8a9312ba18dc44791d70dbe2e7400385a517b11b8e370912e80af15641278e1104fe0abc02b8eea8da71f9c01a8439025209fc1278ced2399049e00d878d009a020401a81d5107210b420384b119da136c12786d1024e242c16c92d10fce313c13f827d15de3bac0d880eb03be085a093c129072a09fc13c81270fda076a368c56303aa05fc90e82af14fa20da367c14915b22aa40c783b50a050c8616683208d9728b44c18ce8866f05e41978425066e4092190c2d30641141e492850d09f24cb45ac87191022292c64e8c490a0e1b2a190c2d90fce013401a86c5245e00e404981f11d7e232432f81491252378c6278c43188e2b645548dc51d5a1a140718129031e14542c0857d00ee36b4281813f06fe4b3c0dc8a990642126467d89db13aa262c3bb860902361c6440886b08d0b043c26c949e8cbf07c425f80eb19720e2e1388e8e866f137c084856f1301043e13f8dd1049e465a084c4d909be1192075c56f02f202d206ecdd118c6037432f40bb923a248c4344035809a233401a84cd017603ac087810900520b143f286fb020e29ac15e8eda820f15040838dba844b29ac894410f81d600d402688cd021200a416286fb044a36ec4928c431b8a0adc15e811f021e0a3e2f18637051d0896084803501d60b1405d8a6b0df61f94935905f10c1043e084803501d60b1437d80bb0fca40ec214851b023e374413f81c71a1a0a3c0d380dd1a6904260a280eb817600d4266804d021203ac0878645044a1bec3264225806a13340268109005203ac94c8c4f1716043c2c1852f0c8a02ec16b82d1023e1fc484981670449043e0268109005200d40759299188e3ab46ea892901761334466810f010a1e3478289dd220e11c4440801f0715043e0268109005200d407592991886353405d810f0fca1bec855864d089e048454b8cb9066d11b64c18a2a866f216494287fd0e7e3bcc705410f82120134014803501d64a646238ead1886353405d84cd119a1e1c4ee8983021e0b443f8811f1ba2424c0e481671b820892087c04d125214fc4058a8314960b444ef87f1144d03ae0848029017600d4266804d119a1a1419b810902da00a405d8035099a013446686cf0df603ac855864d085236ec6278c47165e2e2c6ea85830a5e14d429d846d1972043a236c029006a133402688cd00ca34d41af932525d202e4236410f8df6069c87b810f03e2118423184e304651b3e084816d005202ec01a84cd009a23343c382d10fe21b3c2ba82248d9f36ec54186c3843a311a35ad33f13b90cde0848029017600d4266804d119a0cdc342c08505ae1e3437d864d1b7624946278c471e0a2cbc6ea8ead06ba) (q (ReplayFast.packedGroup 6 0x244443785fe8dd314d46e545cd99561732372c109049e4d2c13d429985323a3a06cc0d905b20482371c4250ade485420c40d981b2013c16280d985b21b8c16b800d05b21bdc06c80a7203e31fa370c4730919036606c861d857e0b1400d40d985b2036430e86370ba21b8416b86e3887e0762370c00d0dee013446586e5014e4df40d38929026e1b844b6468f9252052437141a9872e095a06cc61d0dca003416c86f7015210ec0d4805b01b2003c17b91028c3b1ba437e82d9001a1a3c2dc861d057e367c16585548dfb1ba416c800d00361a3c2dc82c518fd1bee49481490d611ba600682d90ded1b9616c80288dc7378c370c0890d5919466e286aa8c9b2ccc1c9405d8866003437b936d23020172325c5230a222d6a2adc00d0de6216423dcc971f650ae600686f30fce4a3a112c00d0dee029c08f816d034d07660068e70806b30e40e393f8801b00d4006822503b20ae40a28445216d0ae6325864d03b20894006808b00521bec15c902b1e1d0ae611281d90c9629e43f286fb10c10766112800d006a076401484450c9a00f415c847b14e62ab453984450ab6413223dc1d9005200343268157009a24a423d9123188637141248225007a242c2938c451a9245b477f916f189e2aa42a791750bc604fc90b464d844a00d40ec84450c961bec88790f7011e05a40d6464b844a006c15f800c8bf711142c6447b844a006c00681d9005211ec159803c8b6729cc85943cf94f220e2147c4b10a5e522a112c00d006a01340ec802911920f3c16286fb056e047c199892912da310c6e282bd051e089223dc1d9006a10ec79b812108f634346b281a4879f07640068035058a0f3c15b8332879f01342d988c9121625bc6218dc5189e2e2c5548c451dfe14740ec8029001a00d40ab853d125236b409f828309c2160c2618b59163e2ee41e785d50bae0ca22d9c00d056e07642d98121006a10ec00682f50c9516ce162800c8b4b10ec25884cf1a62178400482f7038e53721e7c00d0d621ab440986570ca10cce08f864a851720742f1918505150bd601486fb0fce09fc0d781ab01aa3ee20ecc1450019073e26f8d74810f13e4434405790c6466a006c087003600d402b8445039e0034165811f0dd10036043801b006a015c22281cf0f1600a4006804d11920a8c19990bf03b231146238c4d1dfe35246ea8ead18220b2c17a890b06d60f3c0d280651aca441c3bc86191b3a02e420792f717be169400c8a0f19f50f3e46490bf188a35246268c1112160dac6238dd503ae3ab46218dc5189e2aa477f8929026e367ca5a8011079e2c5c54c85b306fe115c25e83c51a0e0bc21e7d1c7079e1c622d9ca9b15320dfc32b83f70d5a17541944333806a015c0438445039e006c165811f092d0a8e53e8e1283b300d402b8087088a073c8af801a810f015c0068035009a021c0ec86fb039e1934464842f0a7e249c4b68c4f1716160c25884cf0b66076401a8057039e00340268087085e1bec326853f124e23244b68c4f1716160c25884cf1a62524c26184e1188e375455490090052069c97881371b3e0a8c1fc83fb00221da419992ce8b6743dc1a2ccb90bb50cce3b885d7007e18620ecc2d7010e0b4401a80570fe20cca043c0570052003401a804d1192021c37d81cf201210bc48590bf188a313c6238eff1716375475684e103b21e3426781d70b22160c683853f0a622d646e58b1318d20d1403d93c0868b0bc496783c483b30034026803500ae021c0e7842f119242fc6278b8b09c2311c7568dd5155231146a48eff005224a437d9009121634c40928a7f105e0d142c885fb22da45bc3698b5916b62e5437085831a0e14bc2d980111b3e07640d345b399e616cc2eb86128dc3015c04386fb006a0134698812514fe20bc258949319721da2369c90b278a53447d5462992522d645ad8ab717be174c30c85b7002a00ec679803f07f517ee37d92dc868b00d402b8d31039e0134464842f217e310c6e28c451a9200a449486fb2012242c00687710eee1da442c81f529261eec0848a1f143a13a48d48e7f0d1a04dc3d786ae810f0b5c04341d780de412a043c787009a232402b8029001a00d47cc8de1217e31146278c471dfe2aa45c58ead03ae242c270859105a20d1404345919312130c67444e1896e14dc2c14345921600a4026892906fa4f147d583c502aa053c00b8de8810f232485f8c4d1822311c6ea8c431b8a31146a489290f0e2d646e58ab7068a471ca5a85d30c52186401dc03b002a021a1a2c36b108e287c4028e7e83af015c01a8f991a6210ec0d28f351b3d074e21d91590349073e37d8e050af6023c87b416392da25bc49381ce80af058c3438056839f29cc48590b082c70b3402b41278ba6184a092d08d08563b6a079c425065a13847164057806a01340eb801b01020b643f3805703aa29e42c890b10dc6249c0a488c90f1a25b46278c4715b22aa46ea8ead01ce063c74e861901e6175c6798a2d288a4c5202bc2d903ae00d42c8804d024e249c16c81d70036020400688c90f1a1b4c4b6890b188a313c6238eff1a922b645548dd51d5a443430c8345081e015c0738e9d0bae33cc4169445171e058a02bc04d024e075c16c86d31216249c464896d188a3bfc006801b188e3754886834501021e3430c8ead188635346278aa915b21f9c01a8cdf0dca) (ReplayFast.packedGroup 6 0x15a41288173016907ee0fd8d9b065e0cc4206840b081225ec4be82d3073a0424232839f06f20bf417d88710742003a1cfce0301b60b6442782ae873b0e7c280839d10e2152495241fb83f6104c2b78411090625ec4be82d9059a11ee42a8dd088270034014890b01f614741bd83c916863a2c0fd847b19d6104c6ca854906ee0b6416682d3055e02d47018829043252046db454985b20b3416982af1f6a1b9223dc00d005203ec4bd897d150e04dc0bf9059031e1c240138081059a2154372837683f70dc41b982d302120e7470140298052109475a8fe508ca38b46cd856f084a0be417b9059065a10644aa8697072e0e640fd895a86db4c6c2128335065a0f6c71683971842170a19ac42520b20bdca118d1f19da102c1b8404d809a501c212856f07b638b47a98397072a103420982f905ee119443881fb801e229c0fd833506da018a026c4251d6a0132014c00d084a3ad42d680290e124652014c029084a29d4666897a812f22dc6ce8e5b13b900a62128029012e25f46bb893f05f2508c6764097812e00a42128ef112a244da04bc029012d10ae00687bb0fb6374204bc425012e501c04e80f31342048474943a5940e291a1a7c00d0c7627845f942f5801a1e342ce8d071cb639a20eec00d12560d3a0ecca7b107100a60068097280e16b4384809d01e610944d081211aee00a44bd412185f22232014d4070ade10944b8802881e73b7400640dd801a199c33886ad1d1235245e640d98a6a28fc51c8dcb1312275c7568c8f1431025ea03804d00bb10946bb82f9247a347a026c56f084a00a68d780f2801b025c06c800d14f21522006c097003600a402680dd1252017406c800d03b2232c26881dd0242242c293896729d231146278c471dfe35245978ead22de45b48ba82258c0a43146774121812e036400682250de6048421f85c5035e3d5c51b4225812e0bd400d41d9812e006c02e800d01b21bcc71f409780ba0adc02e82c901b2025c0ec83a50fbe00347b9842b0f221bcc05393831d6107660268225012e037402e844f056e07621d2c05d012e048415b83a5012e003406c86f3105e21647b185b5152d08962dc800d012e02a41d280d90de64c8c112842b10a61a2499381a6844b03641d2882f04490e9602e82b701b211ec3f285ff012e037400686f3009a076491c844f02422a5c1d28f6310b216d66cf85b48bff017415b85fe8d23334c4f645ff80ba025c23d82c901b21f9400680a90de61e7497545b9856e017223dc00d009a017406c8a7f2212013402e800d012e29fc06c82b72471037606c800d01ba077402e82b708f5156e18884228aab1374a24447b80ba11ec06e80d90aea20bc0b682b105920364006879d03ea1da223dc14508f5152600690d288f7037406c800d012e29cc88e40dd80ba0374159847b01bb036406e87e5001a1bcc2a481d90aaa21647d990e9033a003406c86f310b24adc7d9454981ba013404b81d481bb03742a482b300b9152606e847b80ba049615b801a81bb049402e80dd03b20b242194125828a0492199c9a71c39049602e82c701bb003406c86f3009a006c53f81248053037400d802905eb0b1c02e42b9923250a44f08e7682a70f241e682ef14a904a64ea8a311431047e4d689da81bb00a404bc2cd00bb003406c86f3009a025c465805d01c6047c0948eeb007203740a9801b09a201fc0ee892522164b8c6278c43188e0d9c56c8b2f1a9a3ab453c818f01ce4ba41ae90c502922a646798b21284e4b2c4c387191022499a0a9c153066601720a9c05d023e0b4c0a940dd801a0364542805d001a3bac2f780d90de616e47c68fae80bb03643f3800d0de6152406e86f70572017401e8367109a156a15cc14501b200342a487e70de611ea06ec0d90fce0034379905301ba036439682b9012e01342ff844f05e917fe15c80d90e5a1f9c15e872681bb03642a487e7001a1bcc02680dd14fe17fa06ec0d90e5a1bdc3f3800d0de64dd406e86908e5b051415cc54901b20034379804d05720d9a37bc54901b21f9c00686f3192e3eba313caef042d16d631381a6844b003437b4097812e0894199c145023d089611280d9001a077404b85b50e5a0514199472d811600f237bc6f32895089604b82bd044917fe4138e668b7303643f3800d0de621622dac0d9001a335204bc0d90fce003437983670a9221347d985b5012e03642ad4555801a036454240979dd6025c31a4549801a036437987e728950e9600680d90de6013415cc82f1f6629fc8744225801a1a5406c879d0fce1bcc42c92c90c6a1d8c83e4153801a03643ce82b881b3003402680d90bfe232c16c861d1ce200a437b82250f16134416b82cb0866047c494896d02a6313c623880b100a1ffc5978aa91d5a18144ee89830a9204dc6cf80110b720e943f88a6d28ea42a21d2c9db13ba46c47e8898717ba2f7c63383a5092a4b3c4da831707ed152611282d70c3a0b6401485ff009a232c0068e71086624a44b682cb02a6202c2b387fd0dee15542a482ae844b187400682d91ce217fc06c804d00360b4422782248e4f003405386f7023e069c8e58d0c8bff18742ff82d905ae11140ec47258aea21bc4a789bd1e3223c4533462f812e17cc31746fd94da28a2317c32f02f24c622ffc00d00361a5416c82d100521bdc08f855518fe059c2dc8cdd0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x35245c3867f143a160c2cd825a8c2b00342d38137028646ac05a87fd1f66077c38f8dcf0a7617fc3bb9277174e2efc6ce8fce8bff00347448e3d1c1d1726006824f01a2154c0978cb9244e523a275c2d309be04243dd84028683003448587191cfe372c50c82ed04b728ec12d426d84da391c7b5828d054a0ad615a8e3684a3245c498892b23f6063c5688ad51a922e1c2c1853b147228644c29252824310c401481231e9e044482c832f024215bc1288eaa82430cbc21891af083235dc951809d01e63b3c09041639fa64ec2014c2d9001a00a414f801b088e0204464878d02c603ec486896f188a313c6238eff15b237547568131031e441c30c8579027616744168cf315322c3482a837d070251148ee886882c7003414f801b0f1a0b1c22388c90052020421c90b1224229e44938163188a313c6218c471a922b645548d4d1baa3ab488386190af217241a084eb09624732275c9db13ba269c4d589890bb213ac27685f907ea0fe409d919a8bb335842944341801a242449384390036287c50e9295131227944f19171096212f42c68b59263e0d022e4c00d00520a7c00d82c7088e448449380810f761f0c338827f0262063c1278149027633b40038d130b1a2e742ec852f0dbd111e2238a7b1c250a7e16c829e8b8b052428145c388ee0f322dcc149001a2b3c6e28ad11a0221a431d94bb0cf219ec356874f26cd0f963dd90ba86e30d840848370853f0b342e1829f07ca337c169832107de16e41cf88ff10a2042470194af2351170e16683e5059a003414f82d30e1616e61909481211a29fc1b887f70b6b093c08443718d8a0fbc1b883211b8252040e48d4a8b5b4bbc20645499b962d6470c8bbd0ca64912241c7e910b90a7e166829f07cb1fa41f2429f853e0b4c2418a6f0a9232e49a64549859a0b4c01485490a5e088c1f4856980ca527a1f4c00d0a6214dc0a4851d121603ec2028ad1159e2b4c77f8d491b8a37541e483e907c615a42d687170eee174c6ce86150b3e477a2d6c00d121603ec77f83cd1a02052470784090f861f541778d7304b515a600685d7154e395c35687530f5a1a343ea8d72844720bc084824f214a398ca4082232325152600682d301f600a4272806500d601dc08f84b12926520465c9192823f1474485858317062e1477f8d4908123ab438b877723be22dc08f44e5801a147448580fb080a2b445698ad51dfe35246ea8b871f56283c1e6858309c216ac6e58b53190e2c347b682f110d2167c45b85d50c2d120e006829f05a6147407d80290a7e102c37682cd19be120c1cf84b10212137c2c191a9288e2e1c56a89ba890707d4a56440b801a14fc28e80fb029224dc977839d00d601dc2048b4917060fe42c184e10b564b3a204c00d12163bfc68083c91c1e0dfc3e19390873b14fc202840b15aa2e1c270429f859a0b4c14f83ef087a0e74204441b96922d346a48c9d0819105e1fc83fb231650ca20ac00d0b3a166c6f544138b064f448b8440b801a052449b92ef080a2b445678ad315aa35246b38dc51a9a37545c383fb0b0616ac205840d082217549f186650d591046006832915364c1a206c00d1d121f549968a4713862862205c00d126e4bbc2eb83230d5a102c8118e89253e199430b440b801a1f543318e371186185a204c3210fc652047d98cb91a96176c90f82731eae0aaa1d0c00d0cd619b4744439f99be23fc701949e853f0d84084837103e632e4254829f013a3eca1cec43d283e04221b8c36108ca0fbc65c8fa286c3093c1f78031815a398a014c02900620b640ecc00d03b20754486801b0102158c21680fb11921e34163896f107244846228c4f188e340456c8dd51d5a063c8868619008e16342588ced2186093c1d386d083b30b640ec433185521062018c2d900620b4c16681fb8fd20c82018c2d9001a07ec2ba852f00521474018843105a624349af8c45189e35245c582cd0b060c8425b87bb286e520217fccdf02fe0aba0fdc2d303f60b3419082fd8fc63ecc6b48cb90b9100c616c82d303f6409401882cd0fd2424a17dca750fd2271451441738fd209fa018c1730061087e32b839282e70034014851d121603ec1698173122e25ac6228eff079a0b7c0fd837106f2105c20a8e0305b20b3412680b503ea0864a40827a83f70bec2b482d9059a1b9412787e329023ecc77c4173801a00a4169851d121603ec0fd821f05fa0de416f817307990bf67019229059a0724126827b05b252040fa8d4a843f0034014890b01f60bec1698569083e4d7c09b817f188a313c6808ad9031e0b3403582d90dca1eeca4087471c1d07ee00680290a3a242c07d837b079205ce77f8c4526bd00c600681fb02e6366c197821f06c20d8c16980311aee252c675841705fa4a941ce8464806325ec4be803109060b6465c8234806300342b79229083e003c0bf80310e12215c11a421f801a07ec0b9821f129633ac20b841505fe0de41698e03059a0934198439d84a60cc632d80e085ff0bec23082d305b20b343728fb52355087e0fd81731b3625ec4be821f08c20bec1bc82cd05b20b4c0e488551b6e380a17dc2d30211087e006856f2452107c0bf870910aa087c1bc825185a6380a10fc56f09ca0b34372417382e6087c6bb82ff05fa41648e7421f883610742b782fb20b105ce1b88373059a0b4c084821f1c06) (ReplayFast.packedGroup 6 0x524977806b1c1e2f245df8bc3178a2aa46e28ead19220fec2c082b5055a0a3440886ae856b1e044c38d07142e275c152c9e106650a3600682ad17be1ab45ad860b0c1250d2136c00d0052038c123840b022224dc032853f05a6408c1368715102232e431184b11b9d09b6006802901c601ac29f893702924bbc123825120460b4c2058f4f04da12c41a2426d801a23f429f893702924bbc035858317022e146b38dc51d5a0fec1368781130e4bcc4eb88b713561042136c00d055a09b2128c5ff096e0a32123c00d0a7e24dc0a492ef00ee01ac3e187d50e320ab454c82a504a2143428c802d193232746808ddd048d0a9600687d50f86243c47e8a091c8e3dac52392ed0d59094629f893725de09442c184e10b56106c6e5838907f109460068b83170234046e282478cf2181c356403199723a3c1388030848b00a4071802105a6036428e890b08161bb4122824704a204dc65c825b99be38049f482751ee90946006853f031e2b445678ad315aa35246b38dd5170e287c1fd858309c2273c7148e96848b003406c840b1216147429f802901c6245c4968933048e094433d86372416063c56882451a923c22123c2d30f764a6a122c00d121614745688ad51dfe34045c38fab0792160c270837f0b56152206cc02905a6048c7a7803903e2036466f839f1f8204868d4810881b3003429f802901c6052449b8405073a18545688acf0a1a14646808d4d005a361c70788fd14160ccc523402d801a1f0c3ea8a0d0e322dc45234021805210c401089490aea29bc4178a6505a61b1411182fd04b6216c82c8e430f2600b49eb89bc80430b4c06c856f09be04842b48020824315bc0e484df073e07d414b948e8043003406c856f08ce14bc090890b0a3a0b4c01480e3048e008481182450e2626a440b86151a9e373c0a1813d13ca12dc0f38b5a848b091425b85ff054a0c2a122c583051a2e1c0a18ad5031d008600680210eee26a42e98817149a326c64e8dd51bba3da2010c00d0faa1f0c485851d05a600a4071871917be2a6c5708af703820a842c184b7265a372c152818f01ce050c1228a991a260c9c01082b5070a4dc455f40219216230c4c282ef00422f8215accfb1c8e3dac45b8a47185e3272152cad1159e35246a6840c854300343e187d50e32242c28e8b83170e3bfc6808ad5079a063c0738143074e2a6433c82ef0c760ad2123c00d01b215bc233852f0242242c28e802901c624c44958247204621a458b82511f9e00040a182f115ae063a128d4a90019091e495893102420b4c06c856f0392137c233852f0052038c12887771352174c40b8247096e0a940a1813d03ce33ec5ad88c3130a279492a41e7801a174c5758cf303ce167c15042a5801a063c5678ad31b8a37547b386aa848f0034014812105a60364297856f08ce137c0e482510faa1f0c4958931121614740718583048e2e0c43482a51dfe340458b83cd0cf2167c1784251801a1f543e1892b1262242c28e80e3082a2f7c67d8985048e12dc9968a191926324456c8bc5031e1a7c33c4247801a261446187d50f86242c28e80e30826160c3b88b8317022e1c6d58e3b0b422b5405c81df05de12bc0c740d985a60944032949f001a094403b806b0242242c28e82d30052038c258810909be13a412785a72696172406c824703160a343bb89a90ba6205c97786b1194a14ec5e7863d16ca001c57281e6851b003470785ff179214ec8e14247801a048416985a708621f0c3ea82470eee26a42e98817051a1ac435491fb0c76488c152428d979e37747568c9d1e61091e00687d50f8601dc035890b0a3a00a40718a230e322a6c57b8a99048e04f41a085830a760c9c73f8dcb051a1674461924505da2f1c5f1428d801a1f543e1890b093628646498c9101963774146449b801a1f543e189e1146a28ec5d78f6b0d5e22dc5e988a2868300345c18b811a022aac6e29245051b0e1c136cf6b0d590366006812105a6137c2d384b100d6242c28e802901c624c406c8fcf17922f145c58c910b0614ec74b40d9801a048416984df0b4e24ac49884b100ee01ac485851d0052038c09487770ba609b429d80d910d216744618d071cb6184a136c00d0eee1f543e1812105a6137c2d384b11216147401480e30b06104c5c188c30c2234041528678825300343ea87c3125624c4511841517be19e467d8bc3178a230c4c28ead192204a2128c2d3086200a4128826d02fe252c12d426d8862048416982510b16242c28e802901c640941468ad1159e2b5477f8d491a9a2e1c1e683c906f60d0409b8143027a096c20c8d77062221cc95280cf055e02d43fe8fb303be1c7c93b826d09350d06485851d0b5a14ec30a83411d1118562e988171cad16b62c185ab096e16b21a0c00d0faa1f0c28e85350a760d02146c00d0862094409082d3204a162c17e890b0a3a00a4071818f01ce04dc0a1825b1aee21cc95280d1019e106415780b506221ff47d98cb903be1c7c0e5826d09361c5c93b89a90ba60a846448e350519126e0068e0f0bfe2f1425b853b1356126a136c00d12160b4c01480e30f8609b22c5c029122e096c65c820c89d724c449592770829096e8d7841f01a232e490f4251801a0484485851d05a610c401480e30962042426f84e9049e169c9a584eb204617241288615031e162c5688ad51a02)) (q (ReplayFast.packedGroup 6 0xd9a460c79d208e49f245ac5751e9e05e404a81f118f522ce0508dfd20b2438a2aecc531af1102e25486350c664c242ae840a8c63072c31848ad9f820ac475b91f08953042425448a792924b92371c63b0d5101766728e4509220cbc0bc91af0dc60172422cc5b0e3226a44ed884513ad0f063368639078100fe16c803e90ef133428a850916b2493458f835f06aa22e4195403f807e20fc4bb87e914ea49f41698876807f0b6401f488783ea3a3a2f6c837038e17b2296c52d08ae11cc67f46319dc237446fe8f4f18a63fba2f9d333145913fe7cd8d6884bf13c41e4422d858619b45ef403f90ee20fc3f4825f028a0b4c3ce883b08420524453803f031e038c3de83ef0396043c8498fb3012a527c38e84a30be61dba01fc065107e21dc12f814505a61fa441d879d0842229c29f8929029200fc26688cb08aa442c3ec80691b5a313c1898aa917160fe42c1837b09da0c84246846707b608b47a781f1128208ca190c515259d00fe3ce806505321fa4210883b064208b401f8f4f0246176c0f88109261246a427f805b0c62102c4438a2a807f14fc49481490a861dfc6278aa907f60fe401f837f289a0044097824d1dc60aac0e59388914f14fc49481490fd22b3c56a8e8b1ace2e1c62683fb0fe21adc46f896b0a86182c70c8bd906422dd458d8f4f00720ca422b845b0a5a138212fc83f0fd221dc0a282d304be02846fe90590fbf093477180ad039246aa12fc79d0fd212fc116856f0392097c747422d8f3a0a6401881f103ea07cc7a787df049e1194116871c85333ecc05681cb0531226e42d81cb208922664b784af117a16c243bc83f10ee226416c814528e61fa453c889b114e20bc44a48a79196052400d807f09a21adc6278c43188e2b645978dc51d5a1f640c786830c0a43140748007173a2a142f3885b0ffa1bea451c8c521ad226e53b87e912ee414a44cc83f05b205143f48a79216203ec9858895950a216a449ca9906fe415243bc2d9028a075443b488992c229dc428487da08a216a43dc46109c521de53a886ba3e6214621a8dc690771b9c41d484d94ea3bc2422c8771325210e45888bd19f520fe166868690771e7470048358dce1e74a0048318dce2a14700482792da25bc30580ba901f29e43738cdf10132a1442f44898bd61dba006c4890019200e9c2800c89af135c00645218a42003211cc23900191fee9ff800c8b13162400645a18b420032263c4c7001909de13b800c85870b0c006423f847e00322d1c5a30019150e2a1800c855b0ab40064185830a00321fec3fd0019085610a800c8ff33eec00645798af2003223cc47900190e9e1d3800c8feb43bc00646cd8d9a00323f9cc6100191fc66a2800c8aa7154c00643c1878200323f6d02900191fae511800c8fcf4eac006430986120032011c02300191f9678d800c8fbf428400647dda226003211ec23d00191f6ea6d800c8fb3525400647d7a97a00323ead24500191f4ea5d800c8fa33c3400647cfa8f200323e6cfc500191f2e872800c85830b0400645bb8b7600323e4cec900191f1e9b8800c8f8b21f400647c3a74600323e0d37f00191efe94b800c8f7b374c00647b99b0e00323dbce9700191ec68dd800c8f574c1c006479fa70e00323cad30d00191e4e7fd800c8f234e9c006477fa64200323bed35f00191da65e0800c8ecf389c00647659c1e00323accff500191d5e685800c8ea73f3c0064741a092003239fd0230019197632e800c8e7b32f400641338266003239dcf1500191c2e385800c8e0f1c1c006465b8cb60032396c7f300191c9e3fd800c8e13357c00646f799520032097c12f00191bce730800c8cc3198400646c59c6e003234bcc1d00191a26717800c8cff38ac00643d987b20032333c667001919ce339800c81f303e400640fb81f60032337c66f0019198e331800c8cd719ac00646718ce2003233ec7d7001919ee3ea800c8b37166c00646798f920032334c66900191996332800c8c7318e400646778f8a003233ac7c3001919b63de800c81df03bc00640ed81da0032320c641001918f631e800c81d303a4006459d8b3a003231fc63f0019190e321800c8c7718ec00641018202003207fc0ff001903d607a800c8b3f167c00645a98b520032081c1030019188e3e7800c8c231f44006460d92260032305c905001917fe47e800c8b9f240400645c991f200322d6c90d0019162e33e800c8ad319d400645498cee0032272c679001912be33f800c89371f6c00644318cf6003220dcd1300191046662800c8817173c006439d921e00321c4c909001900861668020870b0abc158934f03e64fba1a2c8110f6d0d0626f8378864f35349fe9276856b22dc49885d517d10086014802114ea0b4c122c7e91da2047e3f48fb31972072c05685b526c1024e006863910223962010c02901c600841228a6f056a024c032808100d601dc1238f4f023e14bc111c223293d047e08f82fd8962527a123c24703e236fa15ac2d3282d024e01480930a5e0fa47a782d3048f088c1a2409380520b4c2728f4f012607c437a424585a609140328247288e09b665c8caa848f00341228077004214fc01480e3029224dc205824704da143428c828d121e23f45088a0b0666291c64c8ca1193634045548ead2876160431e89d713aa183433b428d801a1464286853f126e) (q (ReplayFast.packedGroup 6 0x6c268835d06220d7c38c8a9925d2007c175842709ca2ab454384190d8a29cc1cc888f12b5064e057801b00fe017401f8389119625bc6278ad9031e04f40348b2f09a20d746238ead188a3404257843100ea21e431d82211532517c43440af807e017416c8389119625bc6238ead188637146278b8b165e311477f84cd05a605140c980fb0a3a02bc18592af0792160c33a867b09e2028424a849313b60d745f5818b0e921d2c35586b10c7618f44908a54832700fc02e82d90f3a064c53f82cd05aa1eec42d86311f650b5601f805d05b2064c166892514fe13341c488cb12de311c7568c4f17162aa46228d4906160f941a482d519ce3f444ed89a9134e26ac74387b70d8a13e45cc84c685ab0c2c02e8925007e0b641c488cb12de310c6e28c4508162fac3c789e30c720b545f6434981c60fbc1b3879d00ba00fc1c488cb12de311c756871f130e3ecc99e89d5069226942b7876f0392187c747440b83121cca1f2c0f501d214fc0a485831eb6251c2869396832700fc16c879d105e064c2ba834906161eec24d9193116a23621a4c79d01c603e445983ef09ad0c2e266805d007e0e24465896f188e3ab46278b2f15b2311468084af086218f403a806904422a646738fd117323f7a034c069061501d603a801f06bd0886390863d15321fac5cc874d0b6226144ea4193899a00fc02e82d90712232c4b78c471d5a310c6e28149125202bc0c986750cf619ac04a868f0d5e276c3aa8d72832702bc074805d007e0e24465896f189e2b640a487d9155224a44a384cd05b2311c7568c431b8a3114680822119ce3f444ed898703261c5c31c868f0ad2227461985b08327261c0a481930fa61d446b94193930e24a40a48e950daa064c37d87511cfd088602e89290292310c6e28c45007e0e2404582210e2a18e43c786af17da1ebc16acb91098d08866218dc5188a3524680803f00ba0e2407080950ad2261c31d8a1f142e143427c8220815f017401f8389119625bc6278ad902921f6449484cd05b2311c7568c431b8a3114680840500d202bc40184310c7218f454c8b9901c2339c7e88fde81c31c8404a40af80ba00fc1c488cb12de313c56c840500d205243ec8aa91252251c26682d9188e3ab46218dc51716311468086750cf6025467391b11fa2284c2c1853116b22e546be863d0f9d02565f5808b8e921d2c37d405d80ba006c46882d514f625dc435808b058e0d9a02ec2d912ee025407093f5012a03842df805d05b225dc468808b1f8202bc25884cf0f3a1a5441d863529264d02057c53f007e242c28e80fb0b062e0c68082cd011602ba17ec79d15e1038604a803f00ba242c07d82d90b7e0bf45c18d01028a0b3407042fd899a14742c18145059a0b4c2978cdf115903864bb85bf1f8202be5428cdf10b24fa43dd85eb246e18ac31b85990b15025601f805d05b225dc4688095015e051416682d311b502be485851d01f6022c29f893702920b34169879d0d2a4b2431a85d10b3202bc17e8582815f2e0c5c08d011b8a12bc1f286b08147147429a853b0143242c6a480a3081e0c0a04ac8d100ba00fc28e890b099a025416c80fb05a61e74166814512ee03840328dfd017202842c18b8317022e145c38eff1a0235345948ad508f2228c0c7814315322e643e7863b0d3a4a2a050cdfd049a02e4050905900ca25dc1b3879d099a00fc485851d01f614bc29a853b055e02d44148fb31096086438f827b01a20c0c5688b27031e228c0a180af249a16641aa8fa706222514211430392163bfc05183cd0ece11e444188f481c300fc28e890b099a025407d82d30c6618d42e885991e4a03842c18b8317023bfc6808d4d079212bc27287bb0cea19ec32b863b2176391c8c48a4913ca2952070c0fb0a3a3c94266890b0a6a14ec0518ad1164e2f34057818b00ea01a4070863d037f1aac52186ac81c3242c4168d7d249a2b6c5ac87cd079a262433d8b3f037e2aba057c0fb031e039c0a1924d079a3e4c1aa8b4311722f1c7de863b09c9028e4858eff1a021d9c1e484e508ba195c31d864c812b03ec29f89370292160c5c18b81170e3bfc6b38ad5079a0fec1a4840480bb0b34181814505b225dc04a843d081601740518e4520b209341cb811101c202bc32d405d91ba15bc02e440b812a10f416c897711a24594169840a812b0b6443982d312ee1e741b388df0142025482c8f4f115d21ce266887305b2234401f853f126e05242c18b8317022e1c6a48d6715aa38947ad83fb0fb20c5c16989770f3a237c3ce8977013a37f494280b90f762a643d587b69117337c31985eb27d121ce181814510e515262a48a1509c921ce16c897711a20b4c2be858110e610f446d9165081521ce3ce8977007e146428688df00ca027405080951bfa3ecc7a780b9049a0fbc155827901ae07241ee82df061a21cc445862b0ba2416449b814911c22c9456783550fb20c547ca48e19ace37141fd86ad0c76407246fc29927d221640fa94931d1e072413984e3093a398a46ec43d1d56501c1978f4e80bb10f42488f4b065e3aac02e48db8f3a1a5414c8cab09524fa42b7824f1df1102e3ce8695081522be3ce88d9097e0fbc2b7884b0556072445748d98f3a12fc1f788b31096135e1588c3920b10e761ce84d691a3234434382cd11a10b5616a801a91a30b645378977028a) (ReplayFast.packedGroup 6 0x1b9c41a883b14fe03840f1c6350e721c9a070ccdf0bda221c9f4401580360b3402e801b007e0e24070896f188e3ab46228d491dfe0b643ce801500ea1a5425484e906e226144c4807f14fe078c94a833313b612c411a94932685078e01f805d00ea0b6400d838901c225bc6228eff00fe1a5400a879d1a92311c7568371095213a41528c431a9a3714624857d074a025421181e280ff1a543ce84a9049e006c1c4882f0ada01fc852844d02fa0abca4080fb0a3a1dfc22983cd04f60b7c10d837886e3006c4ee8a1f096214742ed83450465038616c805d003601d401f83891162100c16680e1137e0a943f28c45189e310c6a48b8b1a9a0dc41d28d2f0f6d0e962be83a486e3017400d803f00ea0b6420182cd054a1f946238ead189e2e2c6228d0101c226fc34a879d095213a44588015105e01fc0be80fb0a3a1f9c2709328854b24a4492807e81c301d434a82d90f3a006c20182cd095213a402e88bd002a00fc1c480e10fca31146238d491d5a287c50b89d70a3a146414c82a502fb12a4127856d06e205f4226442380ea01744d487510eaa1bec03f440385b21e7402e801b00ea1a5401f8389096227342ed823301c21f946228d49143e147c28e83459e9e0fba03fc5750f3a1a5403f40e185b21e7403a869500ba24a4492857501c201fe25490a700fd0386166801a802b051400a4089923618ec35640158ee201d434a801501c603ec07c84a9049e4c2413c81c7011247bc7e091a904361e22044c01501f2038c03a86950ee212a407d8463021e1eec98484e9195603d4074805d003600fc1c4872d06c20fbca40852f0ade37041198747029224a425887e5188a313c6218c47189234046a48aa9171637146a68ead0b8a0fec2c18519011202545f580e1130e15a44ea863b0932393a04ac6391022278c1a28b6a81130e2445e89cb1f9650ea00ac77100ba006c03a8695007e0e2416c80150dce20ec3dd808912de3114680808ba3b612ba044c6e70ee2272c31a888b0b32147c2578e3d143d005616c877100ba01d401f8389002a25bc6228c431a023714044879f0862139433a867b01c22fac3a3874b0e9201fc49286a88113017401f8389002a25bc6238ead188635346e282d90ee201d434a8639011219ec24d8beb012a1d1c3a4874d00fe24945228a0528da12c44ea40898c72017400d803f071200544b78c471d5a310c6e28c451a020b643b88075095e166439080e117d61d1c3a682cd0d2a006ca408089130601fc53f933d03961d1203fd48100fd02264ea84b10532173200ac2d90ee2017403a803f1396005420187bb0cea19ec24d8beb0e961d24045807f124a1f9404486a880ff1a542548cab00fd100e00d8389086234045e28c45192225ac50f8929124a147c28e8575116a0dc200ac9cb00ba22f44588771003601d434a803f071218e431d8e191906005433d8721100612bc1668925178a12a464884e91fb5005602e88bd116218ec70c8c8316de2e3c4348b17167218f431c89cb05b21dc400d80750d2a00fc1c486c50e8e00543dd849b095213a42018b4501160e4c16a86950952093c417856d055e173482c86e50022415445a408b9252022c04487e488071dc434a8bd5012a126c2548cab0f760e24627896b124a01fe41784030b99005602e801b00ea1a5401f82cd09525204274824f00fe2b6400a82d594fe064e14c885a802b13a401f805d071220bc4f7856d055e285c09b8c91031e2f1462484af002a226203fc389189e324c4b58a17124a27ba03ac03f00ba0e24465896f189e311c5778b2f1d5a064c268807f06be0d7416a91b11fa227744c3840f028a01d2207c0e901ea03ec07c82f3161a2c544168adf009202be0e2821680eb00fc02e88cb05aa0b641c4896f188e3ab40c984d113ba261c7e8807f015e313c5978ad9188a34040c782d3058e04dc83c8a73218a102c31b843109ca19d403a93d88817337c373923727d50b560a282d487cb262417942d5815e064c3c586e70ee201fc02e803f0712232c66f82d501f24fa42f5910124de19849e98fc085ab1e2c66f86e70ee225bc6278ad9188a34040c782c7026e21649f488750c6e48da0c9c0af00ba00fc1c488cb12de311c756801b099a064c07180f9028a0b544ed89a505b21b9c3ce8cdf07de12249f442d5832603e40a280e3015e1dc416c86e719be0fbc9f488ff1bfa44020c9c01b099a02bc02e803f0712232c4b78c471d5a313c5978c451a92340416c814510761eec257843100ea064c6738fd113b6261c2d88b8f17322e541f282d517b90f963d9863f143a2dbc4d784f88327017401f8389119625bc6228d01015e0b640a2883b0f7610c42578721015e00fc02e82d9003613341c488cb12de313c5978c451a0220ec3dd84af00ea064c16ac747059a52020c9cbeb0f1e1ecc5f68b910fd902be02e803f0712232c4b78c4f165e02bc00d84d100fe0d7c16f819301c603ec16a920486931fac18e86c485ab064c07d80f501d2017401f8389119625bc6278b2f015e006c268807f06be311c75686050d06148454c8b15174a0b548d88fd105e50b5602e87850ef61fac2f3868e832702bc01f805d05b20e24465896f189e2b6400d807f028a13446238ead165e31146808069031e04dc0a4813d03261eec33a867b05aa4314185c82f14e6225216ac5631196)))) (q (q (ReplayFast.packedGroup 6 0x152c4ee813993122d62070c74f08de4d9c21840c38012076408a40c18cea01d632984e480e70e2400488c900e6006c4b782d9189e311c56c8b2f1baa051416692b30e1601d404184cd06ba0304322868321060c54286851901850306039801b00120b640a282cd25661c2c033918d1972168c71d81f5290101d6004807300360b640a282cd25661c2c039801b028a002416682d900ce0e7c0fa94811972168a039c2d300ba00240a2802901c61e340408389119220e4858892712d631146278c471dfe2b646ea8ead1f56063c09885790c32052409d8cf3153251145d290c30bca276a02ec4d100b9019e1c48009119212c40a2883f00e629fc53e8587003602043c6805d19da00a412780e3218e31146278c471a022b646ea8ead031e443430c90c3026e011c0334073907e0514258838900122324039801b12de313c6238ad9165e375475690c305b20304041835d00ea19143419083062a143428c858f01872d6c16085210276063a03ac01b071200244b78c4f165e020c258835f06ba311c6ea8b8b15b23114680807508ce32e47db85a30e1652040bf91f50a5e160c286851d018603a407a8dfb2586185c58680d98b3a0bca061c7bb0012063c43a84af008a030c2cf8df681830514004802901c601cc08484e909be12c44648389003625bc6238ead2186310c6a68c4f171620fc03a853f0b06147428c80d9124e00b4146944680eb00242d3870b256501ce16984b100ba0b64039405d8012020417a878d071223246968c45189e310c6238d0115b22bbc5978dd51d5a0d741af910d0af2186486192f3236250d40258e29081e4cb40c7805d027224647de4073828a20fc004808109620e244648e13107233b40148585124e093c071896b188a313c6238d0115b237547568131031e4434861813700cf0e9c90e405d8012020430c857907120d741af804b081e063c1d388bf1bf603040618bf280af291c3d78a4c808718dc218403f8a3a0f32019c6e70d2a2d8c445400b95322e645de800b0ca500560bb90dc80130514004400b8e2a19d44f187ec8013002c07c80fb01c6002403a805d007e0a9421c90b1002a29f40e186e719be3adc2c68e4519da093c8d282af04f2214ca408fc10066539a00ac2d90b65002e00a82c7007e002c311800919be1eec373944a8017002400a8075007e01741c4800b054a015c4b58c45189e311c16c8d0115b22aa475684310c6e102c09b817f1f82063c00880670422084c0218f770c86032432083f907ee0c2c2a588b1117a3a92021c07313b627744d589a71312010c20b40739162210c32188e507f20fdc2a5919a80af245c9ab8927085a158c41c90ad0da21404613400b802a0b4c00482d914e641e2004c145054a01d402e803f00e624943f28c4f1552002c3dd849b0012038c07d8189234a10e4127842b19da0f542c64009854a00fc005849b0cf619d43dd805d00e624943f28c471d5a313c56c8c451a02310c00a807501c2015c185818f026e0524198842d0ac63c1c2c68ced049e080c2c9827f001204ba02bc86500ad038601f800b0cf619d402e8073124a1f946238ead188635346278ad9188a3404152801500ea22c445e80571086391c4348bdf0ef6205c7268a451e6213cc2d586ce80af3714492838911a618ec1a784e506f6015c2168563220a04dc82c86af0022205c9ec405782921f4c1c6818f102e3102005c05d007e01cc49287e5188a0a9400a8075058e060c02b8b9701c20b5407d85210072002c24842d5924a1f946238ead189e2b646228d010712200c21886390c7a0c2c0c78149028610b42b18cf30b5216345ef84b12189015e00a82c700ba00fc03989250fca31146a48d0118860a9403a8b7705aa0db407180fb00ae0cd41984057854a005407d80f501d2038c03a800b0072015a1b6c03f00ba0a9403989250fca310c6228d011a922ddc16a8b37030600541638c471d5a313c56c8eff00ea0e2440184310c7218f4185818f026e05240a1842d0ac60cc42c684b119da45c427482210726007c1e343318ac610b408a8ced09aa1a4a185c211042645c20c1c015058e017401f8073124a1f946278ad9188a35246808eff18860a9403a83890616038c07d83310a4200e41b6800b81f610e407182c705b2070c2c68ced09aa136c12791a5040609e43f1800b030503866a4803f00ba0e244f0863b01c2285a198cb7705aa210a185c8bd1162200c218863b0c7a210c4348f771672063c09b8149028610b42b1840719e633b426a801f09d2093c1c98331078e0e5202bc2a500ea10e402e8843166e00fc03989250fca311c7568c4f155200540a481c30b1a33b427483910b8a0fdc2a5805728cd0b56492838913c218ec94a834f142e10c4276898901f603e42944073854a00fc03987bb0c460c2a039c2a5002a01d401f805d07120b544b78c45189e311c77f8d0115b23ab416c8a73107242cc0a480fb08621f9c0c78fab0c7218f403980670422084c7bb8a9913ba32145cc898713de1fb216ac389116222f416c8a73107242cc0a4892901f61f946228c4f1a022b6421887e7031e18f47bb8cfa854b0b4c00ac1450029086e3738b6281c3261c263407f8c7215a200ac05d003601d434a803f002a1eec311849b0f3a20ec15287e5188a3bfc16a807e802b017400d80750d2a00fc00a82d90f3a) (ReplayFast.packedGroup 6 0x117c05c810f197209f42a9812f18720fac14b802f09021d146b4406b826e011c03382cd05b21fa41698145097e1f7c7a781f1023e245c492806a823f019c02b84cd0012020c46481370102313c597835f06ba311c7568dd5188635345c582cd028a0b4c16c80470fd212fc7a78039023e1c2c09e816302ee05e42c1853519724a1438f818305ce11dc6798b21284d060e5ac8dcb163e35f462d942705d6264a0bcc57d08e2068c2464177801242ec351947682c714ec4d5943523d2293208fc06700ae133400488c921860b4c0a282cd05b2011c3f484bf1e9e07c401c80830d72337c8c685a70a5e32e42338583015e3a3c71d848d00aa12042778a47134a269c965876f16421c745d187450bd2166430b408180ce0b4c0a282cd05b2011c3f484bf1e9e07c43ef8057001223244b6910b122e01ae66f918d0b4e32e47478e3b00aa120436e8a2b11de197202bc067008e00244648081028a00a416682d905a6047c3f4806b124e14fc02b896d188a313c77f8ad91716063c202813700ee07c47a785ad08a6058c1e6858305be12c41bc8e0304323b820b1c0091192019c0a282d905a602041668029008e01ac493853f12da310c6a68c471d5a015c6278ad9080a02bc08f818f026e01dc0f88f4f0b5a04ec0988dd5188a34042c08c7d0a2a14241608cf31b96218c4d3859f18b6275467084ae815f12dc4d589d52186276c5268a470e461ebc5b08bff103d01de090839e80d729ac1224057801223240238029059a0b641698065015e310c6a68c4f17162aa40c5807700d6249c29f83f902c604fc1bf8cf3190a015c9678c7d0986160a02bc9ab00ae12ea0b1c009008e00a416682d905a601943f4811f1e9e07c475f8177288d03862c084ed0dc233a2057c41112da3d3c4938a6b048d02060338047001223240a28029015e020416c82d301c204dc721818f1d1a058a070c11f0fd203848d58eef1c0502060578009028a00a4023806501020b643f4811f01c205fc0bbc70b25b5058e208896d084a3d3c48b832f02f2073c19640e1823e09b48d540af859a019a044c82f14d6537c5318a6502be1db438e407394d620bc158838503ea4d3c591406785b2019c0238687028a075400d800914f21fa4985848310b61c2c0398567041e2ab4a7a86fd145a3d5439a87a3090a45547a783dc80e7006c03384d1008e05140ea80090f1a020446486b7189e311c56c8b2f1baa3ab40c7835d0af21864861813b1bf5019e16c80470d0e051400d8a790fd242c4033816327623dec83d8cec80cf16b4023814503aa002400d878d01022324493896f188a313c6218c471dfe340456c8d4d1baa063c098910d0af2186409d859d0b3633cc54c80e1162a41541c083e71d0233ea02eca791c25011e00488c9071201740a2804712de313c6238b2f1baa3ab403980e301ea03ec14f8083099a0d741af80670d06420c18a8521162a319c7418777136a27544c283e480cf011c16c807301c603e407d814500ce0fbc00488c9071225bc6238ead053e13349798c4f165e020c1af835d01ea03a46ea8c431b8a31146a48d0100ba20bc2ba8de519720ac4385813710b24fa43dd8747015e167404482f30a324002044c009161a2c5c41685d7063a022443440af8012185c2b4804b0fd501ce00488c90712011c4b78c471baa313c5c58b2f15b201cc09880af010613341ae86832106063c20283ed0276160c093c2c1098902be00488c90712011c4b78c4f15b201cc0988067028a0b345c58c451a023bfc16c805d005202bc0c78405026e04ec0938dc108ce137c1cf81f11e9e14747d583c909c2283c5ad92cf1776167c06084ae824f20bc1028d69055e380c3cc80c3849e12a2057c145001200a4033804705b20b3402e80650dea062c004807700ca0514014805d008e0b64464838912de0b340338c4f15b201cc0988c471d5a310c6e28b8b188a3bfc0f88f4f0a3a00fc22983c909c20b7c1bc837f259e12c426f81b90b220bb4979944708d2046a039c067028a011c16c800911920e244b782cd189e2cbc56c805d105e15d40398083099a0d740c78311026e46ac6b482af0562118422f871b0f3209340f8872527ca19744fe870b12b21b742fe8a6680e7051402e857500ce011c16c800911920e244b782cd189e2b64417802900e6063c09b8685235635a426f87990fc64d82039c145001200a402e857500ce011c16c88c9071225bc1668c471d5a37546278b8b188a35246808eff105e01940358077006207c40fa8f4f2902147401f83c906f601cc38588590ee2164405784b728422c34178859d07b21f5433d8127055902be68389db0b060bc4278849526e501ce2ba89590b4e05fca328b2280cf0b4c023c14507120024464801b01021e3402380e30052134469682f5189e311c5778b2f1d5a0d741af91b125e6103a023c00900361e34040814500ba159c1c488c912de0b646228c4f188e29cc41782c71a022b645778dd51d5a063c88685790c3204dc2cd82af0562077c023931f15ba058c26891b1015d011e0238a730012006c3c6883909a2276c4d2875514ca0e9c4ac405d87120024464806700e629fc53e801b01021e3402e81450052038c0618927218e31146278c43188e340456c8d4d1baa3ab4098818f221a15e430c813b0b3a166c98f8cf3153203848c28e4d288a)) (q (ReplayFast.packedGroup 6 0xf649d9940c812f14fc28c850d012e2d2c6cc83f30a420c4c5ad40dd80521bb40a280090042020c08884cd000214fc16682d3024613d40c580b7026e063c5698ad5012e06a205bccdf056246a41558577093a32e438e8d4b04e6380204bc50d0a32133400488cf01062ca46ea8ead06be0d7484193b321860c5427c8b59174a2c4c2f486170b3a04ea000c021022213340a280290012060c0d18097023e29d453780b70246062c7d9800101c6062406e8bcf170a323c2c1852f0a7614d406c8cb906c241647c2871d0e8e0e840df85d10bae1dbc29084a3236a2d6a000c029030605140d18123031602dc08f8a6f14ea025c01080010221062e3cc81cb013a3a3a091c1f10689047e01488a7028a00a40c181a30326062c04b8ce500420444266811f037a038c0c483ef01ba2e142c1852f01b232e482c8c311871037607a80e90012233c0418b291baa3ab41ae90c30246514430b86730ce2199c06e8e89125624c464884151bba2044355412388ae116c09141bd8052051401081830346047c08881930316025c000c4cd0012020c00081b9970a2b4c2c1818f0a5e04dc06c41938f321f8c04e819281b33ecc6b44001899a0024467808316523ab41af835d21864bcc058800101b2262417483490372175c0a18069159e2b546e28b87037e160a0dcc8cf099a3ab44ea89a725e6430c594835d284e3ef458d85ff16be19d412840d9800202c400488cf099a3ab497990c301062ca41ae835f1baa0364002806902462b5429a81a9970e160a000c0b10012233c2668ead25e6430c0418b2906ba0d7c6ea80010006167c17593e31f7a0cac2ff8b1b04a219d41e940d980121fac0c8813d28a233cc30b8b1501b10646004818f159e2b546e28b870b0614d40df8b590baa4c02058c009119e133475692f32186020c594835d135614ec18d89d50b0626145c08b87175e353456a8a49148e1a9c0c740978346060c0148ce5004204442668009028a06a453a8a6f0a32143405b809701c603a407a84bf02461eeca40885310aa2f3c64d8bc30e8e237c0c88b5b0a4200e405880270d1102de0d18145030604440108029016e00220d4c029114e00a40a2818b0222068c0c18021099a00244678083023e1464286809701c603a407a8189097e1eeca40874702462f3c64d8bc3191e064427c8b5b16b22bac56f8521166a2c4c0f581bd0bae0e3c0d4835f164a2cb490d8aa5063a185c3d5859d03ba21a20d4c009119e020c33f82f30b3a261430b8a1717524cb43c0872e832306242868519099a00244678083135606442eb831906ba2cb45958b2f154a31cc15a861713aa199c1d286ab1256204420a419181ea03a400488cf010605142908d7d162a2b7457981bd048606441af8b27165631cc97989d50fd606e45ee4191801219fc179859d130a15a44ea87eb28d231b2091c009119e020c5948dd51d5a0d7c1ae92c3161a0bcc2ce89850c2e27544d59450823f33943f4811f145a28a4091834707ae0e641ca89fe812f15f426680090106051428c850d0322326c5e18ad300d2063c09e81a909f22d6c57a81e719e6090c2cf86f30a922f7c73f863b0f0219ec04b87b910d106a609e8009135606a42cf85490d3e1a7452641a993560024467814519e635f458a8af3048606a45938b2b18e6430c97989d50fd62f7450981b9940e20445b641a98012233c041835f06ba19fc179831b0ea6167433d867515462f720c8c50d0a3215f42668009119e020c5948dd51d5a0d7486192f3032213e45ad8b59265a1c6458f81a9028604f41958cf30b3e4f8a0d4c6750c7220440c7809315a22b3c4958931073a353492e41918012233c2668ead2186020c594835d0afa26ac18d89d51422284c50386f717922efc56c8d4d031e0e943538a48816f252c0bf8cdf0dda1b6465c88df04b602dc0c8865c83470b4c088419199ca3d4a0c5cce51f8d060e1668111828a00a400d8a7b0882165c0c182c7155a3e042ac847d1c5a0f5c08883ab11da25ea0c1c029028a29ec2b183a282ef02d40d4841880430514014800900420514014844682c729bca0b413b8b3e0bca098ca49140e275a040c4150c3501ae15d883880af2d646e58e190f56011e31d84308053011c02b80e301f603e40358029028a0b643f481730102374425f824d049e071c0e4845507b60eac436830d1c59047e3f484be81030b4c035c2d900ae03e4023806b14da05149d885670052006c00487e9105e1ef48a7842108fe1c2c39b84e70e3a128435e819080d7006c01484d100d600243c6805701f2011c46486b705b2311c53c87e9043900a602b80e300120514014406b808e05140ea406794f21fa42cb90691559015e023806705b2051416982cd0fd20d2c02b806700d6115402382cd05b21fa41698145099a002404188c90c8a1adc2c78c4f188e2b645978dd5031e04c41af8683210604dc09d82df08e20b0463e8b5b09d238b466f8f4f024607c445682ab0aee09c424e8cb926c101ae0238067059a0b643f482d3028a0d2c0a2800900ae020c464806b031e3a2c626841112da4d5c040406b808e019c16682d90fd20b4c0a28057099a002404188c900d61df46278c43188e2cbc5c58d4d1d5a0d741af92e9008a047c385813d025e24940b1412f899a21dc92685350b05047e09b87e919be46342d38df708c2) (q (ReplayFast.packedGroup 6 0x24944b28c43188e3ab408f878d1a0e276c19988d3069e0dec882411f80021c048054111800205b46769119065e0da48028dde81f70004465801b09a210fc0cb81710dde1e3404281ab035a038c802874100a6166454384190caa245c1e88965111a4c5c62340f985762ab207ac00101521c0475481ae81e700040b886ef1fe503a66a4900c81cf1daca50403f921600fa058c8bb118e02c482b8868816322ec46387c0812719ec33a871881070f2421887e7043d00d61c09054805307c42ed8d1704e21cdc955400185b20002010d4510c31002640082408003051401a8001107e1fa42108cb905a602c2000c021016213340498035000203ec00488cf0106051401482d3059a025c1f481628163024c014803514de05144178021000203ec00488cf0106006c2b3878d09a202c441f87e909061bb4556814912ea063c5328a2d13b22b4a058c02109a200243c68093006a000407d88cf01060514014890b107e02dc0a4818f15a22b4c77f8b291baa3ab47d5811e812700a401a8145012602c441f87e925ce1082058c0210052051400080350126133453780fb0012020c169851d059a02c40dc80dd8f321f8c8c940b18042000400480830052051401a8093099a03ec28e88cf12163e4c17182cd05a6058c7e1894914de15d453189df105e29944d28b291baa3ab41ae80dd25e6276c1a4877123261eec7288430812729bc73c40358042000407d8009119e020c01480350126133429f82cd05a6025c53a9417029224dc2028eaf159e2b4c6b38b2911463bf204bc90b0a3a3e4c7e1858305c22e0c5c28eff1652283c7d58efa812700d4010800101f600244678083028a00a400d8a7b09a220fc04980970fd24c2c42e86ed029224dc0c78ad1159e2b4c77f8d671652389474e93b30476173c1ef40978126008400d84d1006a000407d8009119e020c485904f012e052449b818f0c2a2b4456984091652181204bc1450002242c41f802914f600d407d8cdf0dda025c42e87bb1279024e00d883f004213440a2802914f600d400080fb0012233c04180932616120c3768149126e063c5678ad31ace2ca47128e9d06be09ac45193b31b960ef42dc4093803620fc004878d006a008400080fb119e020c4858511012e052449b818f0c2a024c5678ad31ace37547568e2504ed025e010801b09a205140148a7b000203ec00488cf0106337c37692ad1c961eeca40875d0ec223fc3308137031e2b445698d01165210c4034d083265e190c11d4035806a000403482cd0fd205140148a7505a632e4074885a80d300a401a8a75028a214201ac021000203ec00488cf0106242c41f8035012e133428e8f9301622e14569858300d2039c29d8535249902c601080010012020c04b84cd01f6242c467851d1f260b841718fc3107e00d45948dd51d5a02c41ae80dd25e60d2407a818f032203cc56785d7009220446e2861709d61ab207ac021107e00d46ea80dd012e000428e80fb01622ca40048083099a242c4678f93028604f412882a1025d03ce004818f03222b3c2eb865081d33ecc0e58299097e3b8c2a94097828a00a453d8850806b0514000890b004203ec00488cf010600a44a5817f19be1bb436d86d90ba218dc01a84cd05a6147404b8e0127ca1eec06c84310a5e470c5e4409780121dc43cc86191baa06e201ac94b0dda337c0bf86d9086a158c1cd921d11e63652000c1450052000401a8a6f012e038c07c80e90fd21ef4516827f14521894126912681d3051404b80f901ea038c014803514de00040108111099a00244678083016e03a41698123032632e48c9933d0f761fdc12682731d1e53bc27f852f1b82160c2338b83170a352459483d906be0d7417983150a422c52074c0010052051401a809701f202dc0a4811101ea03a40718a6f105e00842668009119e020c16981232566064c65c9193267a1fdc12682731c763a3ca7780f309fe14bc6e0848108fa38b44ba8c1b111a0f74438837b1eaa234c52e89a502562d2c6cc83f30a420c4c262412b96523ab41ae89d5130a3a5208fc35f0c920d7205bca6f105e1bb46918fb710ba52043af875d1af63e8204bc0b70002044400480210106025c2028ad5170e00a401a8a6f028a20bc26682cd05a6160c09181930a5e036465c8e632326093413994ef1d1d037600488cf01061ddc2e98618816f02dc0008111001200840418097080a2b4c7568029006a29bc26688cf028a060c3f48a2d0842260c3b889dc816f008400081110012020c46784cd012e10145698b2906ba0c549d9908306be3ab46ea8ad11a0200a401a8a6f028a13e428687ab0c921d4c3b887bb2325025e014803514de044416982cd282d00d600080210222133400488cf010614fc01a8149126e025c07180b70b062e045c28d6716520fe41af837b025502de01080010012233c08880350292020c29f84cd126e43ac18a80970a42038c18982cd0052131453a87e905f64d543de40978012233c0a480830a7e133449b90eb06264bbc166840501262b3c5698ad51ace2ca47568b8707f20d7c2c184ed08e22d6c24692f317bd00d60a280090042020c08884cd000214fc16688cf0052337c37680dd01c603a407a82d3024613d447f818b016e04dc7e081c71972380401a87bb004e0b7412783ff07ba234c1bd80970b062e0c5c28d491652) (ReplayFast.packedGroup 6 0x313c6218d491716353409d858309c2133c261840d064e060a09dc00101e6031c04a818b071229fc0c889271192259c6238ead1baa310c6a6853f0a3214340c986ef030602bc09d90088323000438083668317000404a811d018e03cc214816d01ea050c70f8925071223244b28c451886311c6a48d4d1d5a06441938193013a249446483890315064e49288c9071225946218327188e3ab46a685190b024bcc28389ab074a27520c8c00111920e2408e80c701e614bc2be853b0a6a15fc35d90c30f1a3a242c88dcb0125027625b84c30819025600080c701e60b2404a8705088640c204ac00101e6025429f851f0322126c06383891192249c4b78c45189e310c6a48b8b143e28742c184e11d0e133419386ef2011025600080f30a3e064424d80c70852027416490310e0a1bbc1c488c9124a25946228c43189234046a48d4d064e02548b683d9252a3a247358e471ed62f9418d83251bc2038c3b2409d800210a4079851f0322126c063853b013a0e2446482c90afe40c44b786ef188e249475690c315390276000816d08521c1480381ab013a40147d980511a55064600080c701e64afc38080fb0712402429f8927099a232c0c5c7a10b05031e30e80c68263341c1998130828b24b494141118a321eda063c001018e1c142218111023a387c0a28f5922b9052e00093c2828b00040a28111018e04746658e1f0886062c0a58fb922c6061c148414b8002432c012814a8317000408880c7023a332c70f84430e0a1a2c686814b804e0526000811d1a3e1c3c13c414580020444063811d199603cc15e80a6818f00040798541071229fc0888145018e23240a4892712ca313c6218aa91b8a35340c1881d02ae052c2e091890fa64b546d78503135617e41458329163a2cca0c1c0010dde409a0a4c00101e629fc0888145018e232408e83890a82050c40e892512ca31146218c471a9235341938dd51d5a292c52689e113c627944d58e99029239345ef932d0b42131417483d90bc21eec8e54149800204743c092f304ee1692063c0010e02029c0639160828b0af4079414380020474214812a81f7000421480fa82230adc079c0010222047400d80f30f16188c21f8143031e29f40c892bf278638b42688085119e0dec16f86ff05ea1bc44058847182a303c6048c0d165e37746f387c71a9a3ab41ad857903ae36748d881150f623ef20a1c61d01e504f62d58fa4825f49dc3bc8207218904460bf80f3800210fc00d813d023a03cc097811f031e050c53d84d1124e0522079c001027a10fc0798a7b2786405408840f3800204f408e843f00360e240a280fb02561e34464881d124a25946218c471a9a3ab4079867b0cea060c1938a4b1c9a2f7c4f294451a0d060e000813d028a10fc08e812b103a03cc33a892501f623241c48965188e3ab400d878d0a5e151c2a6948b0962431484b40f3800210fc09e811d0256249407d88c9071225946238ead188635346228d4901e6006c1ec8a1f252a28744c389e31c9a0a3c4ab413d8002060c21f813c83070004079843f0036196408f818302de1bbc66f81ad200606ac802805124c9060e464878d0712126c4928965188a310c6238d491baa3ab41ec8a1f143a4a548ba916d13ca255c74c8f6b097a322c30c820724ed03ee00087011d2203d2079c001087e006c07980fb0c461e2c0c1811d031625849e18e2d257e0dec16f86ff0de2202c49b8847182a303c6048c0d165e1f1c6a68ead230a06442688085119e0d6c8d889fb20390646000843f023a38b4843931b0df1062e0c180fb031629f40c7c001023a10fc2cb8aad1f0211f4716418b8c3a03ea0c4c00101c6401401c8752830703ec0bfc2cb003503ee000843f01f604740bf870527861bfc716417f800203cc07d8143023a10fc00d8927028a047c26881499fce3c120a2c0010286249c08e843f007a153c0cb86ef298e06bc0d58c4f026e432c55483f9004e43320a1c001023a10fc02d803d2162402442a829a81f7000421f80fb027b1c148be40fb8002196421f811f0a261494079801b124e0e2407d8085298e1b0462383131baa04ee5a98b0d119a02143c684d105ea15e41798f0481f7000421f8659023e0e2407989270036016c3c688c912ca31146238d011a92375475681d70af203ec08ac4bd207903ee289940f061203b4679405b80021bbc7f98ff90d91016602d8059000202a41b982f90fa103ce000843f003603ec08e80f302da158c08a849703560694556812f14fa14ac4b8818707b638b454383950672127c1a1412f800210fc08e816d034a01940d581150962158c55684970036047c0958e1f109e21543c687f30562374462781df0362189a079c0fb02220aec53e80f28223000408e843f0b2e2ab47b0855708fe11f413c8a8104b103ce00080fb023a10fc07987050c9e38b2079c001087e03ec08e812b103a006c07980f5010a1e3426888cb05ea24943f98c43188e3534756811125e63932095c00102e21bbc0d540f580021c048c140f3800203ec41c82bb071210fc00d8a7d01e603d440e89250f1a23244b28c43188e35347568111149629344f089e313ca26ac4ab84c90bb1044607d852f0a8e1534a4585d909623e9207dc0010cb210fc2b1858d022212c455685130a4a126c00d82cb0002158c0b6843f003629ec1c488cb01f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249c2278db5100606ac0988c45189e0b243b480a715f23bfc6a48b8b0172167c2cd876722ea180419d440387d60f9c060809504b2242c1648407188a34b43ce883b014e100a203c49b012a149c081890b1dfe34046a483c9086245d43e589e51435100e31a86330e7248ea1f5c3e70182025424d85270206242c00d83eb127a249c4b58c45188e3bfc6808d4908f21d9c8b78a0f086245d43298bb7177a1174954927287d705bc12c8563035e48740d58131019e1da21f3c2b70cb10dd6398872685470bc45888b3281830dd420180c101cf087c0f3834a8183025415184070a7e0dd420180e707ce242c6da8927188a313c77f8d0115522e2c16b8583041e0304122853f012a242c6da8c4f1716160c2d58623188a352450e89e5143e249c46484e12492261c8d683ea880f0dd4201816f01ce0a8c16b8213041e098401481f10212137c12780ea805300a413044038c3a039a1bac0e705a20a8a0b2c94b043e4fb2073c2a307ce0254485825902ca337c07383f70a7e0d2c0e881e71b6a249c6228c4f1dfe34045548b8b0182160a0e8c19d041e023c103809b049a3adc47f84a70aee07fc230871b03a103062d584b102de242c0d383b901c6098401f8a0f079200e4014837f096a13049678bbd003e0304401434b82de1014047834481cf05940b78cdf04b202541a581e7043204c43b4808f0152033c0698f830556039c6dc434b8936025408182a307ce242c1a5853f1b6a249c6228c4f10063bfc6808d4917161cec8b7803f141e10c48ba858308d60dd21a5c259054602941bc416584b20d2c20181e7080a023c103826102ca06aa202c0f3026205ac130440385460d2c1ffc2bd14fe060a1fbc25903d604ac1bc83ef811e09821a5c2b7054709b41a583e504b2087c151804f0697006c165826d0036025412c834b0cb2337c0b781310ed2023c06780d3243a0aac6dc855f20d50fae04a890b12ca268c72643e7812a147429383e504b2087c13683e705450fa60a0873d04c212bc21880390e1a106a1f3c0950a3a149c027c3e5009e09621f2c26d0696042c130820702d604c21ebc11d03550f5613e8141026e0a3428182f721990f4e12380a901e50f4650e8a19012611dc6e540879c520c6c3c1932c8077227c24c80868003000401d43c78002377a1dcc0010da50e9e00085fa874b000424b43a38002535a1cfc0010c51092e000824a832f00040cb419f8002067a1cec00109f5054600081508737000434d415b8002056a1ccc0010aa10e3e00085e0871b0004295403d800200f21c2c0010ff10de60008fd686e30004802412d800204b21b6c001217d0da60008fec826b000409a436380024eda1b0c00119950d6e00094d886a700043ed434b80021b221a3c00127ed0d16000899a868700049b64339800245ea19ac001146d0cc600093c8865b00049e54325800245a218ec00106a50c6600093a0861b0004949430b80023632184c00126e90bee000916085f300049bb42f580024172174c00121150b9e00083b885bb00049bd42db80024df216cc0010b5d0b56000938085a700049bc42cf80024cda166c00123a90b1e00090ca8583000488742bb8002451215ac00122e50ab60009002854b00047fb42a1800240da14fc001200d0a6e0009030853300047f9429180024022048c001012105ae000816a82d300040b4428f8002376a0b7c00102dd059e0008166851b00046cf408d8002023208bc001022d0a2e0008d34823b000408e427d800210ea13bc001085109b60008444811f000404740a78002029a054c00101510676000819c84c30004760425b8002356a12cc0010ddd091e0008700848b0004375424380021c12115c0010e05087e00086f0833300040cc421d8002348210cc0010af5084e0008de0842300046f9420f800234c2103c0011ac907ae000842e83cf000422441a78002069a0d5c00103550776000843e83b300046864165800205920e9c001086d070e0008e1e837f000422141bd8002112a0dcc0011a1106be000843282e300040b8416d800205b20d6c0011bad06960008d2a834300046d0419b800208aa082c001020905860008160832b000416d41938002066a0c5c00103290436000810c82bb00040d0410b8002042a0acc00102b9051600081588133000404c409b8002026a0a0c001034904c600081ac8233000408c40f3800206ba063c0011aca0e5c214841906c62a02055c59b0f06186a03dc07b00de33ca04ac00101e6031c04a8623031604740c98443257e1e1c0a0853f05ae47544058937108e302c6048c0d1a9235341938ead0bea05147059185231226ac4f1841502620f64726833309864bcc96c88cf036234c4055810903a504c6405918913c6105468087870c4614645058131265a1bdc13092d883531c246e841938002031c0c5811d012a188c07983890282249c4b58c45189e310c6268c491a922e2c6a68c1105ae04440d187871192211c4bc88071002261c38c819309c23a220c9c3a5135613e2088c53f0c46202c2fa8193231226ac08841a38002029c73d41938c46202c2fa8e0b0586333c16741418002031c0c5811d012a0504079418b81e60b4404a413b80024afa04ac001018e025408e813b0886387c6658d9f004e000408e8e2c827703cc0c5853f012a031c1c48a7f124e06444648967188a) (ReplayFast.packedGroup 6 0x311c7568dd5188a3404621801b0a4e148c0e688cd0f1a075c097811504a901ae00d800b04da01ac311880b0f16211c6058c0f181234046a48ddd1a9a0ffc4b0840103c2101c1d2c0951216188c50e89e1143e44cc0058937101649244c48403130e04047b58e4d074a1ac2203c1e1001609b4035880b0c46006c3c58847181e37741ff8961080230246a68c0b1a020254485852308060eec203898511861682203c00b126e0254485880b0c46211c6048c0b1a02303c6ee8d4d0a46100c1da834f230a30347568333148a3724503854b13a622dc8964403801624dc4058623012a242c3fd87b90b3e166c7268757074b152c0aa87b083c3002c136806b1016188c00d878b108e303c6ee83ff12c210046f38c0b1a9234046068c09012a242c2019133143a287c4f082cb2492261c74c8f6b03c2038c1d241e19d5a002c04a890b03c222dc0eb812f0ec907863db86f70ea607845b244038ac605b413685271c260e940858261040e46bc4b88130880308ac0548219026204dc0b6828d126e00bc80d86b087ff002c035808f9016188c00d878b108e303c624809512165212035c06b088e002c047893700d6006c04a87e5188a3bfc6a483cb04da242c1e983a101c60a3400881170a4e126c1e692491006287c8b6847704a70bc490685b0811f01ac136801b02da158c1d083cb048629ec8dc81310b2a33b4047820704a6080a1e5c78d001602544858925119225946228c43188e3bfc6808d491baa3ab40eb812f0af2045409e82551d1219ec049932d162e2a646e585f701de0e0c17883ca84ab242c28882548743091c054813080d709b400d800b012a242c40e83a10cb200f403581cd124a1e344648965188a310c6238d491b8a375475681d7025e15e408a8e890cf6024c3f58a99075b053435743a184da006c00580951216149c2888523007a01ac49281cd0f1a23244b28c451886311c6808dd51d5a075c097811504ab192c6e5823901261d920e6c24701ea0d0c08b81d881f327844c3923f22e10306266858280a70adc19c400d837a45f2005c05301820034005825501f20b5c30e81cd00d10e3628e890b0b062e0c77f8479170a2ca404b80ef24b10c7603280710f7e0f24257837f0835073629f80950a3a188c4858787099a233c2c18d0517062e144c28d49080501a610f81d305420c74085828a801702540608255001a188c07c80530a3a187416b81a302de0e3429f84cd001634ca029c0f9043e0034311825501820254485801b12c21e2c0ad81bd02de021446781ab080a0d14071811700a601543a083ad0b3624f40348431179234045a28767039901a62688637090e211c60a8b2f00d107365938c0b210646b442340f9818200340e6809504aa03e416b82b9119a242c6968c471d5a14746228d492266188c94a8787099a45c215cc16f048a0ce4227918d014e0cc42f781f11d1e018c3cd8401273507360608095001a188c12a890b00361e2c0ad88cd1a5a02146228c4f188e31346a48b2f1baa3044135861b108e166c4039291039a1acc996864b1439073600680f914fa0e6a07cc61d001b0954060809501f200341f382b90a3a14fc266858317062e045c28d491a9a3ab41d088cf25e6430c11f84030cea2d7c5ef8bfd103e07321d0ccdf02de09641b3833912e616fc36d83eb067717ac31093e88573337c0b782590036056c0de8405068a061c125c0550cc1003607c825904aa00341258a7f2565092e060800d0996025428e80f919be05bc12a82591216092c4668d2d010a313c6238b8b1baa160c29781a51d6e19842e8876b0c321dc49f4424b84b229fc1b3400d8182025412a890b0036056c46682b91a5a02144938c45189e311c5978dd51d5a09ac35984d10d821e3411f90c325d2181445f861b259e475c0068643083503e612a82590182025407c851d0a820cec1f3824b099a160c5c18b81170a3bfc6a48d4d1d5a0ffc467823f25e6430c20187bb0cea2f7c0e687fd10b21dc44ed91711356283c1d091d68807233c75690c325e62ca404a890b143a287c74489e113c62ebc74c831321063994499860917cd0ffe05392bc87d70b1c12c81a704c217bc2dd886d0fa1002e04a890b1a9228744f080c11dfe11e4680825501c609841e4843100720dfc00543e784b2074c0b8894b080a04ac085826100a6015420e8f5d11e61b5a19dc0f904aa0ffa125c2bd01f3030412581bd14f63f1c53d81bd003603e47fe85968497006c060824b010a025448588cd1a5a31146278c431dfe34046a48b2f1552353413582b90a9e249c35994d3067611e4967879307920fd417280ef1d2a475c33592948677249c2a78095121614443258dcb06162834049881b14950c2e11c843110061c342cf8cf28573030404a890b1a5a311c7568dd5189e2cbc62288cd0036021412a8259035e04ac202810b04c21344974878d047e4314185803906ba22fc6fd83870c860ae212ac25505a205fc12ac49b012a149c08180c11216096419d83e702de337c1f584030a7e24f4266858317062e045c28eff1a0235246a6876722de283c218917522da18dc3298f8b0db22edc48b825508b9100e12c81d3129604ac09886d901a61da21f5ccdf02de096400d81bd1c9606ac098876901a6061c3108db88677096424d80950a4e040c060890b07ce05bc1f58403127a)) (q (ReplayFast.packedGroup 6 0x79c6d280a9001a14fc28e8583096237fc1d080f30f3a083204ec095001a008429f851d121602740b48d49143a287c4f281e501820254485800d0a3a00840b48eff041214fc00589371702359c7ad89890f8506ae48584790ece44940d541e5812a242c006851d013a05a46a48a1f00423bfc10484791a02091c29f800b126e12cc300831317022e146b38b291eb638941fa882d026e2e3c0d580e30762069c0328354835712bc67a87b482d3025400680210a7e14745c180c0813b091c04a800d004214fc00589370a3a242c054809d02523bfc6808d49143a287c4f089e5003e038c08081a707a604dc0f38daf12d6313c6218aa9171637142818583076216ac3c98dcb0bf20c8c43486b1131e205c996401f8b86007a094c0a9012a0034010853f001624dc28e890b16922e0c62285831b6a12c40f383a106ee04dc776409d8152091c04a800d004214fc00589370a3a242c22b80991dfe34046a48a1f003e038c1e981a703ce04dc4b58daf189e123c8e1401f879a12bc440872b003e094a04cc095001a008428e8b8309c1021e1458099049a0da491282ae80570d241ae4021810e002c010880b0c4600ac04a800d0a3a242c3c38847181630246808d491a9a287450f924925fe46244c387b719f62ebc93b81e504721d4a043c00d0a5e0b542a0853b00160084405862300560254006851d12161e1c4238c0b18123524744874724ee077c1404021810e090c0e9809d05420344130849b004103460b482b4804300ac10088cf001a1334043824303a6027415080e3012a002c28e890b004204a40b682b502620984032828b1f26033c06882e3025e14bc2c18b83170a34046a48b291d5a10c48b6835d21860d22097c16d083e106405a84ab1e2d04a60058095001a14744858541103a160c5c18b81170a34046a68ead0862462497990c30d890276100812f0056021400684cb010e074c121809500161474485878d119e02740b681ab068a038c01c8f93209e0b8410582510cea024c0948a990442160c2098b81070e0d3a110c53b0dd1082e3bc8e5b2189027615e800c810f08040158087012a242c0068d2d188e3ab46278b8b188a3524466851d099a027486185830a763a2424d809316160652043c095121600346968c471baa313c5c58b2f188a3524466800b124a147426580851e0a160c1ae877904d60b9429d853507a2021c8964201801a07ac10082430146082c1078131056e05b2105c00d0402090c16480a284030254006851d001624943f28c4f18862e2c6a68201041619ec24d80310a8220742c18a4b149a16ac25b83508063083c109826103e23afc2b78030813b002c4928095001a1f946218d4d188a352428e890b0a8239cc04e81068417002c4928095001a1f946218d4d189e2e2c6228d49005614744858a1d143e27940a280e306b6084c16a881d0b06270c5264201879600aa0a2c90b0a3a1f946228d49143e340477f86cd100600fc041859f08ee0a8a051c1eb0582042c130820702d204c2015c00d00560b5c30e80a702da028c0e9822b0261028e01580a3001624943f280951216003428e8623188a352450f8a1d189a30446278b8b0016202c2668ccf0b0614ec74340a3801a00ac051822b12a23bc2051c0a903d6002c015880b0c460254006851d121624943f282c5188a31340b6873d1dfe34046a48c110ff600fc66782c30e76007c1fe402b848e028c0e981cd025e029c3ce82a1026205b40ec8169005600bc1008e8f0ed618b2097c2c9001903e68bf81448147002c492800d012a03e43f28c4f17163114123851d099a29fc4658583020e028c081836681f300340f5806b011f0adc0e6406b83d605b41d0402d8962133c0f582470f3a0a8410683a0801b01ac006801b011e06f4016406b80160034405862300361e2c4238c0d1d5a303c6f38c0b1a923404604806b012a242c467812f022a46c40eb82551d11023e005808f001900b64b0822b05960782010c59d05ca1f32006c02104860032010c095121601ac00589250fca311477f8021005a082423c8c471d5a313c597801b01f219ec33a84d11196089207cc02d01f20082104c0ef06fe0f2207cc00b124a01ac04a87e5188e3ab400d88cb09a243146278b2f188a35244858a1d143e4a549248e8913c6279407c823b041249ca016c0210016249403580950fca311c6ea8c4f165e31146808c430036148c01688cd010a1de43598255062a4efc0aa860504164e3a016c00b004202542918511124a01ac3f28c471d5a310c6a68c4f165e31146a48d011dfe006c26888cb218a088401680930a96372a110c01b00d6134430280950a4614440058221077604041ab83130f29088600d806b09a218140058095121610c425787e70c7245c411d8079044107861a18161051a0cd408b80f280430784010801b00d602140058925012a1f946238dd5119a1de4756890b0f1a045454e8d9d0d82075c9038092804300842b1816d03c206bc005892500d602543f28c451a92340400d890b048e03d40e6813101c6126c3e58335012212bc50f89e5019e1cac101848b06050086035800b124a02543f28c451dfe242c0f084791886371440e86a507fe006c0358085119a002c49280950fca311c7568dd512161e3408a80210d810ffe0d7801b056607320f0c1af0016249403580950fca) (ReplayFast.packedGroup 6 0x90c6d24021801a196401e804e801b002c0f5800d004203ac0b285c7009a05b42b782c1041e06b416a8363016a497c1c542d5804207ac005800d05a20592160c00b004207ac00682d702c90aa62b7816d1b36119412782a8854712c412942a193be11b2129c1eb065a4094130838e82cb25848e040eb82ca008600681eb00160084026816d03aa028c075870705ae02a40d6836304c218bc97d40eb801601340ea8021001a0b5c0b681eb041e06b41b1826100523afc2da80ea8133002c6e58844809b1874006402180420b44006402d8c721afa010c00b001a18740ea400d80160084026800b079e02642a18c4f1716311477f85ad001a07ac12985830962133c107802d02da1cf418383cc80ff002c5268a4b09ee01fa016c00b079e013404c8543189e2e2c00682530b06133c10784b7005a130c2588c431a9a31146808eff124a16b40f5881d056e2934525807f09ee0f241e280e305be0dbc0f2832f29b901fe5ac807f1626219447183c904ab0f1408082f084a7013400583cf0132150c6238ead1baa310c6a68dc5188a340449285ad001a07ac28d81cd11920c9c128881d102200c4267878d19d204544ed81d718fa269c11c87530e522f7a128c5090a2a002c5268a4b135631f403f863b13d21aa45ef85d70b3608e4272407f9356372c643833313da16743d4807e841718f41d6409980160f3c12c8171013108065ad845d17be32042cd867d0d7e15a20b4c9a716b60ccc5d1859d1981013600583cf02d204743f48dd103ca0af402641e5838e0e3a0b4c00b079e044615b82c901f30cdc1b88212818f142c28b8332818331bc4ed40b18b3a338204ec00b1baa3ab4309859b10890036005800d0043090c426400d801607ac2978dbd0afe002c0f5852f1b7a150403588c9001a02542a18c471d5a37546218dc5188a340477f89250b5a008429a82d5218602c41e683c9013a0dec3dd841f08324414474832f11a6030401882611ba228ac1e38025145d030633b867d20ca088438c40b183d6038c07781010e7a0d6c032878d0c36276c0eb8667148203e4357409d810612bc2188b330b3618e45b0409983d6028c0528130812b07ac095825905fe0de406782068043002c0f5852f0afa36f2006c52f03d636f429781eb05aa1504063839d078d002e04a800d0a3a008429f809d0182027404a800d0a3a242c010853f0132188c0058937101635444f18b8317022e2477f8d491ace353460884790412287c7ad8561108e35f43a6872317b9027604c800d00420254485809d1b6a04440584129826e1cf2088c00b0132202c3118021012a003428e8787108e302c6078c091a0235246ee8d4d074902c611581e71d3d027604c800d0016008404a890b188a310c6268d491a9a30440884099813a026433a867b012a0034010853f001624dc28e890b02d23bfc23c820902522e046b38d4d1eb635f40588bdc8253082c04ec0990cea19ec04a800d004214fc00589370a3a242c04e812917062e045c28b871dfe35246e28d4d1d5a31246da8243064e2f740f28201131228644f08251007e038c33585e3068d09461769065044b22dc70c42018126353433a867b001a008429f800b126e025428e890b265a372c50c8a4706fa0d3c74c41e58f760034010853f001624dc25b89ab148e293450290bb0ee2275a094c251001a025428e80210a7e160c258809d0132126c48584cf041e04a46da824303ce03cc0988c5504c104a62d5800d004214fc0058937012a14744858c45188635246a68327081902761238099093619d433d8095001a008429f800b126e147448581291dfe02745c08b871b8a35346248db503ce0f4c0f080e304c220742f18e73079a00e446b82ef0fd5027604e81291dfe02a41238099012a0034010853f001624dc28e890b0b0607942d5896b189e310c5548d4d0772372c04980b1902e41ba04ec2470132126c0058021126e0254485825117022e1c6a68c491b6a079c0f089ab103a498204cc095001a008429f800b126e1474485809d013208041128eff1a9211e41048a1d143e27844f2825317022e145c38d6716523d6c3e18a99249a16ac4c880b11d2a0d5a129c095001a147401080990a7e0302112c1690131080604c800b013a025400680210a7e24dc28e890b096618043228b8317022e145c382431dfe34046a48d67165211e41048a1d1eb638944f089e319e62a6409b80b103020c9c18e409980160034010853f012a147448580991a92094c1128b811a9a0802112c095013a026477f8d011216003428e8d49143e28744f182250202094c4f280210412002c29f85830b562d646be815500160034010853f126e025428e890b25de3a22112c095001a147448583cd08ee0892129c0951216003428e80991a9228744f18a1f1a023bfc005809d004214fc49b8457044a038c1288b81170e35346248db504860d1c9248987103a3932128c095001a008428e84e0844b0254485800d0a3a0084104800b0a7e24dc1e687b9095e167c2cd82f1161a2a24416815525dd0266005809d012a0034010853f0a3a242c5c18c45193202642c18db50b56090c0f38201099e324c648820f168a2f1407980e3012a0034010851d121624f45a98b0d0e7e0f34257859f05e1082e04a800d004214fc28e80c084033a243db88172311079604a8021048e))) (q (q (ReplayFast.packedGroup 6 0x14240f089ab13522d6c1168c091a9a0b52116c22d108d0b560058021006a017403f81e72382145428481e1058226a404e805b01ce202c00689370a7e302c6078d011bba0942160c5cf0c1a0cca0f0c021006a079c00591c100b6017400680e705ae0d8c04e81db0f0e202c49b853f0bea030464d8c9d193e22dc4618ead1bba30444eb8847058633843368c51233e2dbc2e986e283b7083c258819b0466071c8e2828d0eb60e8c13882ce82d3079c1a380ad8262059c130409d8456078203fc1e72382171c08e8f49051a0e8c0a08207049a410c184405d80b6002c01a81e700420b448e0405b801605a401ac035001a249c04e85ad12d631146278c43188e313477f8d0115522e2c6e28d4d1baa304402e853f00b6202c16b85611d020b0c4d589a9015a23243c38251108e08242c1866d09860e7c5af807f1c462c6c0ed40ad8ac226a44d5880b058614fc74082990b06130c4e488470cda2d7c38c8b9d1b964ef41be866b0791016e010805b00161fa4160820f05aa1364084810f049e02b416742d586c64bc2160c00b00b61fa4006805d0a7e249c04e80350b5a25ac6218d4d1b8a313c5c584cf0b06080c1238299054b2a1485d42998a12145429f800b1d02382c52689ab1352086e63e8dcb1746321c01693bc8407249c2d6896b189e2e2c29f84cf0b06142428a8c471d5a37546218d4d1b8a2aa46228d0100161e34464832719d204540eb825118fa372c18588110e522112078c24703c1017602d800d124e027401a85ad12d631346088c431a9a313c55480210016006c136805d10161e2c16188470f7619b4078852f1f02372423389ab134e26a45ef8b2116b607de1be8e2303b70fd40aa832881e309b400d858d19da136c26a824f1f2e1c6c6b8825a80b70034493809d006a16b44b58c431a9a313c5c58c451a023bfc010800b02063ea402d853f0592146c168820f079a0f242c184e108d612c45ad94931a3a03c4193807f10222f7c0b9c67d0b36200a078c20f0f3a091c94280f10469016e00d826d00b50276010827d013a05cc08e81d183a20e8a0b9c09d00360b44006809d003614fc010827d0536083c01a89270016047c4648dbb189e310c5548d4d07aa0dc408c818b03e205cc3fe88491972213c7d98a4b1d1e1d0c4ef8a2682e7006c15891a91c2e15da04ec27d006a0034010800b013a14fc16b82c9023e047446481731b760934627820715520f5204ec27d006a0084005829100ba1c1c054809d023a05040e8cf490519027613e80210016016e165805c806b00840b7800d001600d400d820f013a0b441b1812100b608cc68b81cb038e47148f78d690eba46a447f8577001e12940fb405b813a008401a801b001a14fc493805b0b5a25ac6278b8b05a2002c1b181210f0e23246238ead096204242c190c313b613a428a89a706050486107816f064a068c014826106ca17bc031409d804200d40b7800b19be096404d8d1d2535026e10781f50242524a02dc01b02de09f414d83a304b20b4408e4035806a0b5c02d80350592133c006853f0b5a00840b789270016337c12c834b0fd2074442c81a70ee209840858039013623243be8661188a313c62385d11716375475686190b0615e486289db022a14542848c7d06420bfc04e807b033f190c473409b82de096416a81a6806b003402d85ad004205bc493800b04da067c709878d119229e44b58c45189e310c6238c4d1dfe34045548d4d1baa3ab460885790596026c01a8841100e20041f48065040e441c30c80b90bf2106a01ac00d149a211c16189a7135219b45ef8bdd162a2e84660859d082a19c401a409b80160454010826d1c2629e4006852f0a8a16342588ced09aa43144ee89db049e29041018847058600e43368bdd1afa0264239820880b700840b7805b05ae096414c405b84fa00840b7800b00b604740a082070136093418482790fde3ad40ed405b8596016a010c021001618740b4c1e704863a9a075c11d01e50086010800d0a9e002c49380eb054a16b430e87e9043625ac6278c43188e2aa45c58d4d1baa3ab416087fd103a206c40a828704b236bc9e2813f119221643b8943505fe130c22e8169190212e217fc58313b614540b442c1801a008416082a50c3a086c2d685c1124e25ac6218d4d189e2aa46228d011dfe083c075854f1ce63a044d582ff0b02130c4e4830702ae01fc2814307801a249c2d6896b189e2aa46228eff041e0964181837d1c460f2409b87be860726ac464800d124e16b44b58c471baa310c6a68c4f15522d6c0b48ab9174604fc36f8cc10003000430c42ff8b5a17044d5892712d6310c6a6854f1d0239cc4648a4b1b8a313c5c58aa9188a3404623800b0c3a1fa42c185150a12094463e825917461b7c04e87710f0221645ef88250f5251bc01c830a813b26ac6e58dd502d227a404e421b854a16b407582c1001a249c2a7800b0fd21e7412388590ffa086c0ab85430b8236bc6228c4f1886269c4d589a91552371409f820b25aa08542fc94911cde466c45e82ef131616a444242a581d60b04107800d124e153c13e811d028204dc15288c912da313c55483f905db0dec0a542a581d6187415242d5848e098408b85ef07d61f44436949a85830af401042a5823a09f41e9420184b20a920b2c5c913d20802075c2b70041013e2f78370809b) (ReplayFast.packedGroup 6 0x2bc02289190c8e0ccc62b9352815f1f543ee86cd0f4e286a024c3bb0f7e01941af40458012020c00684cd0a8201744678411189e2e2c2c18515188e3ab48618c431a9a2cbc5808c451a0216b400580350fd204a405780d1135600e40388c7d04c20d745ef827f0092011440a8da282531e042cd8ce70e5212ba068c009001a13342a088cf0822313c5c585830a1214546238ead218616b415e8c431a9a2c046228d01015e26ac1998c7d15d62b345ef81ed102a27a40638159047a0a4a063c3870c82239a057c0090a820034266800b149a275440a919e8117096409580d104c1020e004800b006a1fa413b811d1ba20af40e381d907b605041cb828a80bb00242a08035001a133400581cd01f6074c465805d124a20746dd8107188614542848dc51a9a39cc02fd189149a292c4d5821a80bb00d41238009057a1e7405385f08097091c0d3811707d500d6004800b006a090c02582c909e900d60068009099a002c465805d009600d404581290206146c2d6877d188a313c6238eff1a022e2c756805f0b06430c110852f0a7614d45ac8b35015e020c33b867d0e3102be0b68cdf04b247d468e92da8117012c02e800d11960024266800b124e531c29f8645188a313c6218c470a16145c13482651a022cbc6a68ead0d9a430c06380af0116502c80e8c030b9205942188a4b0c7e207a094c04b00ba00344658009099a01fc6dd8c45189e34045c581290b0609a413286cd018d04a600680091196012c03f8dbb189e2cbc01a827705361334005852f02520c441ae806505b60b4c08682dd034a212465c884f26a23eca063c00d119600242668dbb188e3ab48618c431a9a31146808925001615f428b826904ca011c06389db149a27543c08811233d04a613b816d083226041cb817705160b74169408b86ba0d5c03e8d0e80ff09dc0b68cdf04b20ab4095829f04960dc202ec00d11960024266800b048e00d43ce80a7009601746dd8c45189e3bfc6808b8b00fe03ec081851b0b5a017c23c92af0792160c29d853504422d645cc8b350f9e18f431d839280ff003400488cb1b76313c5c58c451a02133429f858304d20994023807f0c16022a023c5c9008d01fe03f8009001a133429f88cb1b76313c5c585830a2e142c4938aa91eb6311c7568c431a9a2cbc80e80c706ba0d5c6d68a4d13aa291c009814f0d46205c3918be5187d01fe004853f001a13344658dbb189e2e2c2c1826504d2145c2858c471d5a3114680800b19ce276c4d589a91b96502c62d87c50e56262c25785c9018d0176053879d048e38048808d1c80970adc004403585920026006800b0036134401a805d0f1600240de8a7712c2012c4448597013a2ab446780850a5e3e04233848100fe04a451687bb1daa05fc4058937108e03046058c15181e30344d38b2f1bce3ab430288a30af2186c4ee859b0482467a0bfc09d02de087c2028345030e015441986608253003400d8009037a01744b0804b013a0214467800b11121e2c8419211022901fe00481bd001629dc025859700ba25845568f81090214bc006809d119e006c3c584d10e8e201c4d4833d13be0082025c17f00b9002600d805d0f1600d400684d10016232c2d6896f188a313c6238b2f1baa3ab486289dd022a276c4d3807f010a18642bc87f504d60d74883804b001101fe00d803500ba1e2c00688cb059613442d6896f188e3ab44ed90c5189a30446218dc5189e2cbc005815b124a0afc40581d5058608b442386050cda39bc354863b0fd601e40c0405d80ba090c0de800b14f2369202ec00b14f200d4006801b09a2232c2d6807f03aa249c4b38c471d5a01743f481910f1a1ad202ec00d1196006c26880350b5a002c03f81d5124e259c6238ead218a313c59786051baa31146808eff02063ea402f805d010a1e342bc92c104761acc9678165033d017600680350b5a232c005807f03aa249c4b38a790036203c123805d034241443f08fb280bb00d4081800d1196006c2688c471d5a43146228d010b5a27744ed805d134e12bc218872b10fe1b1203fc0350b5a0034465800b14f2006c26886590fd201fc3c686c31a5901fea398067807a06bc0e6405d801a232c00d8c471d5a045426889dd218a00d42d68103188a3bfc02f800b0cee19f48cf80990a1e4aba02dc247150a32b201ac00b03ba00d453b805b12c2165c556856310ce3e0202dc00b006a090c6c94035801a006c268800b119600d402d878b00ba0754493896d188a313c6238b2f1baa3ab430290c513ba04544ed89a700ce02142bc87f51e0a441c23b80098b36467c336800880cf0034465801b09a2002c01a805b0f1601740ea892712da311c75689db189e2cbc3028c4d1822310c6e281dd032e202c16188470f7619b41cc8e6f026e1ac202ec00b006a187402dc11d03ba019a01ac01b05960034465800b03ba006c2688a791b7a165c24e84e708ce19640ea811f124e02143c68f0512da311c6ea8ead220e15e43fa89dd0b36355a010d24b13b50036006800b006a079c01091c10a7e016c02e807f01ce24dc40582d7041e0d8c04e878703b607842c18b8317022e2477f8d671b8a35341938c110bea46247058847058608b44d5866d164232140fb89ed10ca1f4c09488d683ef24dc0fb41e180b6008401a81e700ba02743c380e71016002c03f91c10a2a)) (q (ReplayFast.packedGroup 6 0x339c4ed8473135603844058e0b0586211c277866d0131038600688cb0012133401a8087124e25b46238ead00921e1c4ed89a7135614fc6278b8b0b06339c23990c3189a30446ea80e116b62e8c11692910b363302070c05d02de002401a800d1196021c493896d188e3ab4024878719ce260c266853f189e2e2c2c18c431a9a020c00582d106c62a0c27484ef14961ff415882ab11fe15dc145849d234e28b2024c009001a1334043853f006a232c493896d189e2e2c2c18c431a9a3714041800b00ba0b441b180a701a2202c70584ef009217d414c87711356123461c823308ce0a34271849f093a0ac414090af0ec6516a024c009001a1334043853f006a232c493896d189e2e2c2c1805d01060b44068880b1886353470584ef189a30446238ead1b8a002c67389db08e626ac024848c81a3068c15c811c810f017401a800d0012133400580d10f0e233c07081d30106017c1b180691016041c043852f0ade119c0e4812b02b205944ee89db134e05dc6058c15181e34045c58de70b064efc2848c7d058208e437b87d70cf201120bbc2c3108e08b43dd866d18fa37448cf858301c62e0c77f8cf482cb31dc63a8b8b1822160c1168c7c82b3002407081d3006a003426680d100be1e1c02e808300d2202c0058363010e14bc2b788cf0e8e26a476a871d00422664779412b806a017407081d30106017c005836300d2021c297880b001a034446787870012133422d89ab13b603040108c7318ea24ac4988de718220b0c423866d13da32045b08c190ba604562ce8612810f05b405a925f010e0e2c0d64107a17a0a2c04f40e1801a034446780350f0e01740b68009099a020c02f83531a5a313c6238c4d171637547568c1113b6430c4d589a701b203842c18c7d174608b4948859b10163302070c03500ba0344041805f01b200344678009099a1e1c0b683531a5a311c75689db1356430c6268c11189e2cbc29a8a41045a2c845ad82e1264a0d5c03892ca81b305b413b811d07ae027c383828b231a3bda06bc2e5233d034601a800901a2074c1158e9e81a301740b680350012003400588cb00be020c1b180a706a625bc6278c43188e31345c58dc51d5a304404f82b900921dc461c92f91d1e08cc0e4856f2356138c3b190af093e516a024c03510160b0c492800d119600242668ce713b6211c4d589a7135219b45af8045173a160c9de8049131a1b1204fc11d05b5020e01a82d70011017e00482d10069017630e8034808b003400484cd0a2a142404c4035801600d43f4804500ba090c53a84831f6e417c7d9405d808a002c01a87e9001a002426688cb00ba020c29f89270c8a531c6278c47165e2aa46ea8ead2186017c7ad809f032a2c145848ae703d249cc63e811d1ba2424c08781cb038e02340b381f920d2036204fc00d124e531c6238ead1baa310c6a68c4f1552002426686450a7e232c00580850f1a080c08a8f050c3203840bc86a30a05017e3f4816f19be096442c877100bd020e02e8045001600d43f4816d0106027c1b18cb9015e072c0e48358815f3a3c770828a813f003400488cb1b76311c7568dd5189e2cbc49284cd001602143c68f05220e1fd41ae93bf19ce276c23b859b2775020e022816d00ba00344658009001600d43f484cd0286337c12c877d10b2313c6238771165e375475690c300bf32e412c80850af218641ae85d11bf602e4330405d808a002c01a87e90012003412380f100ba113c08e8309049a2a1419a8859053a069a02ec247008a00d4004800d00ba1e7405388de80bb003400488cb006a002c3f48045106236ec6238ead188635346e28c4f1716249407d8247099a431402e8583054a002428485150016017a02ec00d1196002401a800b0fd201144188dbb188e3ab426690c5188637146278b2f188a3bfc49280fb0b5a05b4123805d150a4a1485d871f00920b8413583cd00ca038c0d34049801208845d2804880bb002429d800d099a43141238045001600d43f4851518fa08845d1805d0e3e1e5c85d80498e3218e402488632779017612392b88093316c0068009099a002c38c89930c7227544d393bc808b002c01a87e9008a090c53a886110ba1d6c41e800b006a1fa4022824314ea218442e875b1f5e1cdc39a818c808b003402488cf001201142a08035099a002c493864512da534c15e8c4f18862c045978aa91b8a3534739805d089e027c2848259080a019414580b9258101762a0800b0fd2003408e83091ba208dc0e581c700ba20740ab87d31c160a4c4a3821509de45da02ec2591f5e0b1c42c8227034d012600580350fd2091c0248a7520a501260248009001a011401a800b089e027c19c4049808a00d4005811d009229d40df81c31da60d840a580d71f71012600580350fd20c2411b8009001a01142a084cd1196249c024881d02ae36ec6d68c4f1886534c083831316022aa46e28d4d057a0a4c1fc820b0fa639cc0f684ed07222cc45724049806a002c3f4811d1ba201243ce81cb28a5012615e8008808b002c01a87e9010601141218a75205a0f9a022c00d0012020c02e88cf0a82133420885ad188a313c6218c471a022e2c6e28d4d1d5a160c8618045103a249412840458012020c00684cd0a8201744678411189e2e2c2c185090a2a16b46238ead165e31146808eff001609640b880490252) (q (ReplayFast.packedGroup 6 0xfe41fd8311041e2e2c0b281799ef2160a0b2c37b0619054e0a982431de1056608389da82a7030401e8389119225946228c4f188635245c58dc5027a147415b83f7057a0394071835b071e04dc124814509d204241964145801208540a285830b5612dc6e58e7f190e024c6c74145851214e4357866b0d19039615e820f071223244b28c45056e147477f83cd05be0394274810906de366c197846503925372072c2bd0a3a0e244648965188e37546218dc5189e2e2c6228eff028a19ec07285830b5612dc6e58b5901262adc00040e587920a24142820b0d62039412486af0baa175c0a987ea800323243bb85d3049200042db413d807a038415e812b823a07941c782f70291041e3a989ad0ec9038615b803c811f023c01e40c78712369a060c009007a091c15b8067857a2302031cb8718921f9202fc185188900f60048a7300ce00f44178567010e017c3f48aad0842064c0ae82b11ba21d8483a405f801229cc01e882f0736019c04e80870486006c0318085119e017c0d0856709a203040ee8193020616b41588e3303be313c5778b2f042e1a0c359826321e9030600485671b79021e0048567105e29cc8a7848310be34743b0875f0d8d018e1238062807b006c02f8087056600f204ec00904da42da031c00914e6018c3f08a85208a217a033c00900be29cc00d8067105e159c0d080990486091c1c488c912ca31146278c47165e3754756857903ae04f41cd809d09a2021497989db1a0e1de46ce86b31e0a26944da8d3d18be2c3c4ef8b5f17b2001c06382f2813b0024539826d1c2502660048567105e29cc8a7885f0e621c9c38e87610ebe38445004067801229cc03381bd0099019e1c4805f0036019c3c688c912ca31146218c471a0237146ea857903ae021c01e815709360854124876501da2a640d9841b25b21c62041c0090105019e02f865900cd021e0048a73010715940d78aac80c70024539905280bf0024539882b04b2217442f805f0fd234743b080630012159c0b791a92809018e0048a7300be0964415885d00360acc3f4405f80120964539882b10ba217c02f87310036068403187a30e8e1d7410e8083037a348c4bf40838012021446784d10712531c3608c47062a0c5c1898dd51d5a3a0c8a6861880c7002453982591056202202fc0090e620f941368727216d01761e283c30b9e183411c8cfa8093174c3b986a90c26198c42340038a122cbc5548f5b0092000c03e932e809331f41908cf3029e0fe2022c14f19e500d65978aa906ae0ebc1fa402d8ba61dcc30c40218cee18e4218400d8702173c1e4400b8b5a34b2004c00d0012133401a80870a7e00844058937005a1e1c46780c11356269c4d4800b02ca2774022858317062e045c28b891dfe359c6e28b2918223d6c16188470cda02645ee9325131a01f434b814f1af901160058035005a1e1c00480870a7e00844058937001a133446780c1135226ac28a850918fa0b041168c0b181e30246808ddd1a9a0942005c00d005a233c01a8787010e008449b880b00be0124004853f099a002c08e81bf07b638b41bd82df008a305463b8ca1108e277470587bb054101165978aa906be0fe40328137028100b602f800b00ba0024006803505ae0d8c024809d0456029c016877105b208cc74781a708fe138c138849d016900b602e80490276021c0108937006a202c004853f001a13340058063008a059407089dd0182020c2c18b8317022e2477f8d671b8a35346088f5b1c160b0c423822d0cda321404c8e6f08b200b435440838012021c29f80350042202c49b800d099a038406089a700ba012409d8063008a05944ee800b0a2a142463e80831b9608b44c5887f108a302c68083c081c30174024813b008a018c0438021126e00d440580090a7e003426688b9118a020c2c18b811712359c6e28d4d18223d6c2fa8e0b0586211c117866d1cde1aa2041c5150a1231f46e58ba3045a21a4607863b1bba4ef2022c06300420024043853f001a00d426687130e2e26a42fa8ca119362e2c75680450b05018e0438021126e00d440580090a7e0034266800b08ae0c4c4d585f50182328464d8c9f117223145548ead18220fd44eb82c30702386a010c05d00be01240438009001605bc10f808306c600843fe88ff056246a4155828b0aee0a3c24e930e8043012402e806301060b3400688cf006a1e1c10f816f0012021c29f84cd01c200840b289dd020e160c5c18b8517123bfc5948c110586211c336809905c24c944c680651cca1efc2e783cc820f00d40318787001a002426688cf010e012404182cd0a7e0384010816513b6269c4ee800b0a2a142463e8dcb174608b462d8c15181e2e2c6f382ff198221942cd899280430384024806301060b3400688cf006a1e1c00480870a7e133400587171352430c060802118ee24b45c585830a2a142479040e18092018c04182cd001a233c01a87870012021c29f84cd0016116c18989ab13b603040108c7718ea24b44998b2f18220d5c42382e50cda1a42031c049043e01740b7805f010e00340058083014e068c1b183310bde018c07094cf067e02d424f930e81c3087c43789430b750266004800d010e13340058099233e0df430694ea80930024043853f001a00d426688cb124e25b46278c43188e31345c58d4d1d5a30442c180490f0e) (ReplayFast.packedGroup 6 0x160c0338dd103920372033c51500ce053463e40dd801203720a6c8cb12da311c7568c4f165e311468084cd01c60984033803918b2051c24c85f2828f16b409488cb099a0d5c1ae82e505c6264c67387770c1e1fac2724119814a038402c81cd011e03542d68183007a232c4b68c431b8a313c5978c451dfe1334089c5390a660a242be82850d4a1ac423c85d728a249341ab40dd82823744113889a80cf2b7c2d688cb12da311c7568c431b8a311468080e304c204a401c81c10b1233cc0a6806681ab00243f4811d1ba2072c0e3904503b2216c1138140811f00f43f4808e81970024123879d02260bea02dc63d0195016600480a500b2090c0dc4059814a00f402c88c901aa14f44b68c45189e310c6238eff15522e2c6e28ead057a083c07087e90306055c6d683f9042a09241bd805b0b5a0a0c06e858309c2197c2618dcb16b60b7c38c83cd0f02166c11c85d70b6d0376004820f0fd20dec02d837f0622060c1d783b5023205046e8916303960374822822910b5046600485ad0622083c68088c9022e098401c841b09ca0374258810920f6260c4ee89d50b421e0444f86c481bb0dbc7b28a2c80b704741848f4d00b503560048059014a00f407087e9011e083c09580c1036a15c426f81468183028c06081d90316472a060c00906b6042c130832f08322a1c4a790fd0751023e464896d188e3ab4267878d0d95019e10a824917bd016e0a08dd101aa336487c8a2680b302a40478059001200f412380a500b60e140334059848e0f4c1d0837102320162052c0c1014a0374026411b801220bc731824f1401037601e84cd0712232c0638c45189e3bfc5978b8b01ba05a408d817d0a3a11e4104858309c214c4997808500e206546be8b0682fb002408d803d02d2037408e8143024632e48c994810fee0934139828b1d1d050e00480c7188e3ab46ea8c4f165e232c266878d010a3c142bc87f50b221a0c84182f317a23a0a08dc009119600f40638c471d5a13346278b8b02d24bcc06e8c431b8a2cbc6228d49071220bc28f849b0b0628741ec852f13be050c69e82b1134a04dc0b7828d13b606bc0088777023603b4a38835c82d30024417824706ce217c164879c81bb002401e80c7188e3ab46ea8c451a920e24417857502da0ac4096814302d2037427f41698012232c266878d010a3c1467389db220e0b7c4c189a50b322994446895482a70024417857502da0ac401e80c7188e3ab46ea88cb0712133403f81230f1a02147828579277e1fd44ed85910d8236741798499258e0caa0a1c0090a3e126c50e82c913be2982052c009018220bc052824310be217410c87310e4e0fbc0b440a5818200f41c480a50a3a03e409688c90efa31146278c4715f23bfc6a48b8b1baa3ab410484e1003a050c2c184b1099e083ca4f4143801200fc2978531018a083c11140c591921e342bc81d70b222a4201fc2590695007628e83890936040c3e58803143e1e7c7d483c9007e00744c487b3018a09ba096c009105e041e123880881f3002401e851d071220bc2ba816d00d6025415788c90fca31146278c471dfe06145c58ead00620934267878d040e160c2c889db0e7a125412f84fc814b00241c480c1105e00f4148811f04b223244b28c45189e310c6238d49171637146ea8ead01f2029408384cf0f1a04142c1859103ae276c2bc84e10a5e14c44d28b591b9634f46be89df029e18f450e86af0d5a1d3c0494107801220bc1078cb902f90416464838912ca311c756811d1baa313c5548c451a021e3467481d713b615e450981070afa0f5410380b9151e2b0c08240a5801200f4060811f11920e241488965188e3ab407c8c4f17162aa46228d491a02096428f849b143e28744ef80a50962133c4e1820f025a14bc6e083d5039e062418885d517cd04b6004882f14c204b2052c0090522096441785830a5e0b240528a631a7a298445282b107c2059c14682f7206503e6004882f0aea05b407c82af099e1e344ed89a514ca34f44a7850513f90306026803d02a6133406088cf071225946278c43188e2aa45c58dc51d5a4bcc15b81a5028614f415e85830306055c1248215128e13e438c41a5807a0e244678965189e2e2c15b84cd188e3ab49798c431b8a311428e823f0b064d6415e828903061ac42ea86968287002401e8153071203044678965189e2e2c15b84cd188e3ab49798c431b8a050c0d2858326b20a242998539049208543588bdf16fe1754a1541a5807a03040a98389119e259462782b702860af408e84cd188e3ab49798c431b8a2cbc6228d01036606bc0e181e103d213e42628719158a06920f4c8cf071225946238ead25e6310c6e28c451a02126418d89db13aa261436285690c061ab414386a883c304741ab835d05be01940a481410393071c0ec41c38eee174c40c85b70cce1aa20d9c0090f76284c6e88ce703961dc443e41af919e0e244b28c471d5a4bcc6ea8c4f165e311468088030f7210c42cf81590eee183c0154159919e4efc0ac41a5902618e410585690b3e04120d0ca1301261ddc673419f871225946278b2f188a340440187b90862167c31e82f319e60646038835e82a7054c026418d943e28744c393ac82ff287c3b2831f1cfd054e01e81530a7a0adc15e818302ae05fa0c0c1450cbe0b7c01f417f807a0e244b58c4f1552))))) (q (q (q (ReplayFast.packedGroup 6 0x240b78205066a069a00bc00900b21814123836714de0e2401e850d0a32018c06281a700ca0cd434186b306be02e412684c504fe33cc3dd801705d6015a062c009007a04dc1468947002213145cb8ba3180633cc31e86ad0d5e1d3c2f388210f4a218c38a808b8b6215a2031c009048e0d9c417816f034e0cd4102824d11fe294c13f8d250ed63ffa02cc009105e15d40b68059055e093419a403f801200f4123800703ce07ac13e851d007e022c3ce80c50212018c2b6824f105e42949f44063818a12c401e853d00c6160a062c0090f3a02a41238233046a072c822885929021dac964408b800e079c031804d007a133c01f800704fa14740f3838903d613842c185310fca31146808d49011502969f488590e8e1eec3468a1d143e1abc3d78e7e8117002441780a9048e2a149f488590c6a1d1c3dd85990d1a15a202cc009048e20bc0d382b1150a09840fe93e8809b0af401e403f801200f412382b7105e0b243ce88590152078a003c009007a01345358a6f0712016404588c912ca31146278eff165e2e2c01f84cd014a031406680eb0a3a082423c84e10b0606542988b03265e01c400340eb81ca048c14d885510ae02ba072c0090d0a071c14640cd899a23241c48965189e2e2c5978c451dfe050c042851d04121acc99785310b05031600480a5009a29bc01e803f099a022c4648a6b071225946278b8b165e31146a48eff0a3e126c2708583143e14c44c48b5b018a45bc997807101f90316004804d14d629bc1c4808b119225946228d49007a147c24d8a1f131202946278b8b007e138426685830a622d6458983d905922cbc10081af01fe03b417981911af90296004804d14de00f401f84cd01162324535838912ca313c5c58c451dfe0164417857502da0ac415781df014a054c126851d08f2160c06181f1051609840d640c3801223241c48965188e3ab426692f31baa313c577878d010a164436082171c5203340e291511d050296004882f02da15d415882af059207c483980db051604c416e818504b100fe004808b00b201345378a6b007a0294072803f018a030c0b3828d04c2071c23d821881870024107882f074604c4167885701850316464838912ca311c7568dd5189e2e2c6228eff099e03ac28e820909c2160c29880c481d7133c464838912ca311c7568dd5189e2e2c148811d020a13842c18531018a02e4103818902810396004804d14de00f4052808b119229ac1c48965189e2e2c6228d491dfe2be402c882f0a3e138400e829110ae0b240c483a301ca0dc46e084df0bb5039610783a305620abc067c10d05b90296004804d14de29ac02c882f007a15d40b680f9055e044408e824d040e0f1a045c00900b201345358a6f071200f4078811f0a3e126c081808b014a031c6228c4f1dfe34046a48b8b1f52287c27081aa814b03c408f8103007a126c28f83890fca311477f8d011a92007c50f408b8012091c417857502da03d41578131019e0cd202cc009009a29ac5378389007a016429e808b119225946278c43188e2aa45c58dc51d5a0af405284cd0b06147428685190402055c1248daf042a251c070d14716fd0296004803d009a29bc02c853d01162324535838912ca313c5c582bd188637145548c451a923bfc070820f014a1474072815704924f140c040e584b21012052c009007a013453780590a7a022c4648a6b071225946278b8b057a083c554820102ae140c6d78165062205e2045c009009a29bc01e80590a7a0384535824706861f946278b8b057a1e7405380eb01e6147410684b10b05016600480e1009a29ac5378389007a07344648965188a313c6218eff165e2e2c6e28059099a029428e8583057a044c04540a580120134537803d00b2133407081cd119229ac1c48965189e2cbc08e82bd02a2215403991cb03b101ce08e814100ca0a2c1af83971edd016600480e1039a01345378a6b007a0fdc0518855027a039415e80e303ca3742026c04d0012029402c882f020e00f403987e908421dc465c88c912da311c756812d899e1b2a039c009007a04b40528059105e041c464896d189e2e2c164806704b201cc266814d0a5e011c28d8582829b002441794df00ce35a40cc8cb9084234740fa949302be5014693887a808f002426688c912da313c5c58aa9165e3114680852f1b82160c7ad846704d2099428580470d9a40741fd83f506ba053c1c8807d26dd01ce00480a5007a01644178107025a0b240338259119225b46278b8b1552311477f820f029a16b4081851b079a0b7c039813702ce197c819852f011205f41f040738012083c03983411b81053601e80a500b20b24033814d03130a340c58f3482fb22a41b9414d801220bca6f809b0e3904b6004803d00b220bc052857502da0abc158812d03be232406e84cf0f1a05343f4824d049e10843b0871d0e3e05a40428f0512da313c6238aef1baa3ab410b91070fea339c23a8fad1bb2264a0b4c00902da15d410383c704c2047419791af0832253c1d4414d814a016406e8119859200f206ec009105e15d40b6845080cf002476d87e1208a48d202cc04d007a016426680a51196019c29e80e10fd2023ca638c4f057a2aa45c581830b06055c4a383f900060bb2047c24720a5019e02c88cb007a133405280e10fd207344b68c4f1716023c0c180d50232) (ReplayFast.packedGroup 6 0x1e343be8c45188e3bfc6ea86130c3215e42ce808500de02ec87f8239162e224a013c0090592000448b803d000e24a40b782591ffe20bc08e81a7067600240008917007a001c494816f04b23ffc164811d034e015414882bb030e02cc32e802711e60f72003c009007a20bc00089170aea05b415784cf0592016412788c90f1a010c2d6877d188a311c6a48dd51d5a276c4d2889714ca299c53589df13fa14746838a1d11a623c433a8939083e001c04281ea80870024417816d0aea0abc127824d00b20ac40008917023a09dc1eb814102d2014405984ad004a11ec532403d8012000448b82b3057a29cc0418929105609647d8885d29021d7c3ae87c904ba2972010c0090a66320ca2489891e7e287a00bcd070b221552003c77901010006004803d000229ac021882f000e090c27a82c90905001e0048043105e005c01088cf007a13340008a6b000e25b46278c4715de2cbc6ea8ead00ea113c02387e90906047421082591ba200743b881d7036202147828ce70fea085c05586b30ef211dc57140478012001c01e802100ea113c00b8043000229ac1648067029a011c12c40758012001c00b8021119e00f44b68c471d5a37546278b2f008613340008a6b01ba09dc3c680850b5a339c3fa89db0d8202ac9928e29132612649e38e82804300240008a6b002e001c01e81e704fa23242d68969188e3ab4021882f00421fa4241842102ba1dc409681fa80430024021882f000e079c13e85ad002e23244b48c471baa313c5c58aa9188a340477f803d03d60004535851b02060b248b784e11f52019ca6f8259032635a4010809b0a5e370468e846708421dc40b9839e80870024003803d000229ac15b82bd00ce057400ec00914d61fa46e881cb208a3b42000c009002e001c01e8001105e007402184cd119e01d45378243037e074c05b8fb710ba416c959890b0a3a1eeca408d05010a1d1c3b0875f130a261c08d852f0b06025c1c68b81170e03bc080863b07022fd46b3947107e901d60048043003a0004417803d002e001c03a80cd089e03940918cb91d1e0b6405782f5290101d6004803d000e010c0638c4f1716311477f8389099a0074000882f002e15d40b68277056214740ef84790b06030c27f81f303e21f8c030c261021d010e00e8001007a005c00381e703d609f41c488c90a3a259c6228c4f188e3bfc6a48b8b1baa3ab410484e10086083ca4f810909d206541c48b0316162d544c48591143e1ddc04940438012138446484cf0f1a15e42c185910a62372c5ac8b5b18d235f403d85dd1d0500760048001105e0074537824310be0dd442e401d802e00f40038001003a233c266849b0a3e0e2406382c9188a313c6a48b2f17160f6450e8a1f0b0613cc4c4852f0086113c2708b5916b62c4c02b819f01fe03b46be82f3279d015e004882f04b20314145808d02e9010e0048d01093609dc0c2810304b2010c89a401d8a3e079c0f5827d071223244b38c45189e2be477f8d491716138400e4001801200f400b8007056e00042668057037e074c485851d0a7a160c5c18b811dfe08fc6b384791dfa055c15e816280af005c00088cf007a001c15b82bd00ae113c29e811d29a601d412c806080eb00240638c4f1716133429e85830a3214346238ead1886371455481570492251c1fd821501c101860638c4f171613342c18c471baa2cbc4678061034e01941458683210602e40934061818e313c5c584cd0b06311c7568aa9188a34041c48137058e251c1fc8011098a13e467981a1019202f42184057801200f40038001018e313c5c582bd188637145978c451dfe005c1c488cf099a0adc13b851d0b0614bc089882b04b205c410e8959007f1b6401f806505160d7406f855a807f0cc43df806119f9000601e8007056e005c0f381eb04fa0e24464853d0a3a25a46228c4f188634046a48aa9171637142c184e10b56000412c815704920a0c1fd8215028a372c049817e800314f428e8389119225a46278b8b0b0616ac27082bd041e311c6ea8c431b8a2aa46228d491a023bfc1dc8dcb16b22d6c55b803f02ae00041fd8215012605140bf403f80122ef46438389119225a46228eff0412313c5548d491a0200fc09b82c7027e0fec0088f6d19e60c8c434403f8712082419887bf0072283c1858d7d0cea167c03a40178012005c5358009020e03dc04740178012091c01e803f002e1e740538057105e216405288de818b05bc14782b103e20dc2052c0a703c5015e0048017014e1e7401e803f099a091c00382b7118229bc1c480c7188a313c6218d4915522e2c6e28057089e14f408e8583034e143409b894707f213e46438063042a1a04052826710b102963dd9481142e1d1c73f4063814e1e740b5910128dd015e004803d000e00fc00b8247056e230453780c7189e2e2c6238ead188637146228d490712133413b851d0b064d6429985390512013405086af0d62051431d85df0eaa1d2c994404d8012029c17e821c802f002401e803f099a091c0038119009a0d9c53783891196031c6228c4f188634045978aa91716371402c844f023a005c2c18057026e0fb40d380650d81015e0048119048e01341b38a6f000e00f401f8059089e04740638c4f171613344658c451a022cbc5548c431b8a005c2c1852f00ae14c42708d49071220bc54280a480af)) (q (ReplayFast.packedGroup 6 0x8c41b80170ace05bc15881df0f16232c01285ad059625bc0ad8c4f188e02145778b2f1baa3ab410b800b04d60d74055861913b6071424c88a10eaa2b6c62e89b4804b00240008011004620dc00b856702de0ac4013819703ba00c408e818f028229b42c680510166128401281a903fd008e0048011002e159c02380090002009c26880170f16232c01e85ad12de311c75689dd1306008c536919100120004013803d09a2232c2d6896f189e2cbc00b8011004607543028a6d0f16311c75689db134a27740058c4d182231146808eff0ace211c3fe87ff100a3e3c69e89f107c2223c0158a9906fe03bc3ee875880571c64395898b0ad218ec43440238002008c3c5802709a2232c01e85ad12de311c75689dd189e2cbc0058c4d1822311468086231fa2261c42387ff100a1c645ee83fd172a03bc2d88a990ad201b40154023800200243c5802709a2232c01e85ad12de311c75689dd13b6313c597800b1baa311477f8085005a36740eb80ab11460d741358499136a317c6338bb516aa264c2888022807b00040048027119600c4268801700221e2c0c78a6d0c460e240258707007a24a47198043189e311c3ff8805165e3ab44ed89dd23623f444c380138e322f7c58b8c672272004a025c01703ba047400883d7053e30c41464047837a47fa021c0011a861f92020c6a7075e0fca01ec009002215d408e8011004e05b413b8141066a02441cb824d025d00ce1f1805c804f00040048011002e009c41b816f059600f2013c0090002004400b809d0c4609b42b3878b006200cc6268c11108e1ff401e816704c2009a01fc0010012188c50f83d9143a0dac4c4898717be321458a82f1078a0df4340403d801209b42b382af049e309a013c58d19da135412780268067002400b809d11220e24a098009002e09b4008856702da00c400e82a714a22a1c1d384db055100c61658000805f1ac43e981ee804f09fc384825a803b00240f5816d0aea0abc126824f02d1005e16b8000802318740004007800223244ed89dd113a467c2cd8cd0800300240038243000229bc762400b80f244c2003c001000e006c0058011125209640b78017003a009c22782b50689009e004801d00160004008892902de09644178007041e01dc0f88330803b002400b8001122e002c008892904b20aec31b8007003a006c0818027005e113c192402f8012001c008800b000224a412c801d122e0aec31b80170206009c107828f01a604cc01793e6804f23243cf40178012001c00080111252096400e8917001605bc7ff882f0036009c00b851f1972047417393e8804f013c0d14017801600040088929000e006c12c8291099a00741c48d2d00ae313c29791c28023002400580070002245c2ba80270112002400880270206002c0008917002e232c0188259057618dc3cf4031801216b402f947a804f0024003800b105e15d40b682b103e207d4a4082612125005e00480070022002c2ba803100d6025402f877c80230024005882f000e15d40b682b1055e000403f827721be0a2c16e400b800e006c0008011125214f412c801d002e147401384cd089e160c5c38c490016014a013c00700020044494801b056e009c3ce8032804f00240038001002224a412c801d0036005c28e8389105614f4464877d188a313c6238eff1a922e2c6ea8ead0412160c27084c3004e167492489850f7619d433d85a110b20bbc3b889d30c36184c020875519dd009e1c480bb162e372c1be82551f5500760048a6b00cd005e00080111252001c00d8917056e005c05380630095005e0048389000e00040088929040209f4465801b099a0964415853d123a248c6968c45189e311c6808d49165e2e2c756858325e6143428c80170b3a341c4c287710eee27542d08859228e1eec1ae87b90ad2285c03887b3017e430200bc91d0176407458b801386ba0d5c00982f28023002400380110b5a009c00b8a6b01961fa4464877d188e00fc00e82e50b3a4cfc5ed401d8012001c00d80010022009c00b8a6b01961fa401f84cd0efa311c7568c4f17162cbc6228d011dfe060c490891b119216b426e886918ae00f42848515003a372c0718261025200e44c981470932275201ec5830a66512417083c5007a0f3201fc00903d603042b580218212094a00bc0070036009c00885ad0002147400b84cd007e0134a3d8c45189e35245c585830a6614e401080a1249219c4851403f8012005c465800700361334008851d004e16b400089170efa31146278eff1a9208fc5978b8b0b0614bc010882b04b205c401f821c8043246c26e8020802f002400880070036147401385ad00020fdc0f5891b039a23243be8c45189e311c6a48b8b1d5a0a8c97985830a66008400b84dd0eee49247b6867527e500f60778a548077198c3554023847233cc1c183c8802300240038277004e004453580d48023001c00d8277004e04ac26680fb119208040a880010046313c6238b2f1d5a01cc0ec8199002200f43b88fd1007500f60e3801b046a35e42718301029100ee48d892116de2c340118c471d5a313c5c58b2f099a23244ed91b1002e0bcc2c1803b06ad009e09280078012000401e800714e60e6c49482590132021a003c009007a000448b8007125209640b78fff0ba20b240138043067217bc22782610152069a021c5ad1192) (q (ReplayFast.packedGroup 6 0x1474016400d800200f400687bb0c461874011400d8002005c010800f003e001c0f3803d001a242c016c5c70c3a00ae004800b041e010a006c001001a201401f400f8012002c00381e7041e00f409b815707460064130811703e23afc68b8dc10212093c1b4400d8002005c004800b000e079c107803d007e1ff4406800d0b8e0d8c6e0804d026900360058001002e002401f87ff101a008400381e7041e1e1c006802d192632446478b8b178a3ab4270802b1cfe011c4ee9311001e3192023c0170016000400381e70746058401e801903b639040fa829524d209ea016c0090319003601e8019003e24bc1c080471cfe287c6498c91168a2f14006802d051a1cf2023c0170a6e172c270403f8002005c004800b0042001c0f3820f007a0b1401f85c70087008c1b18dc11daa04d42da90a4807f005c000801f0f0e211c60a8b8b09c2303c6ee8c0b1a92492450f80130271008600b8009000e007c010851d194d00860048001001600f400381e71292015c3c3803f009e211c6068ead181e37746058d490086014c3a385d3008e016402a84e90041016631d88d50d51015e004800b0aea084c8d78260808f005c0058009000e079c01e801f14d2171c76a804680ab000400480170e2e1e1c50f8a1d131227bc6408c8308ba003c25b81b680a700040058787007e013c4238c0b1a02010c015861d042500ae01e802a809f000400b800b0012001c0f3803d003e1eec3118a690b8e011e0da80c080870024003801f1216329a01fc001007a1ff4406801c805f24bc49a8414803f002400381bf0022007c01e811d003200bc534814b1c5a134c13c80db1ea900be000800b002200f400c811d000e04ec0df82791ba20934384828b05ba49a4747401f801600240df89490aea05b420f8397072a0a2c04f825705a5004e3e98f0b005d003e4618224800f002c0008007014e003c3118611008d003e0058007014e004401e8013002e013c494800f0b5a25ac6278b8b15522cbc6228d491a023bfc003851d143e08242708989003e133446585830a621f0c0d5831502aa4cc41ab401f802e0004005800f0a3a013c49485ad12d631146a48a1f130e26246278b8b09c20f6401e8d011dfe004400380a7003e040401f87710eea12a42748b590d1a2e54045403f802e000400785ad0a3a013c494896b188a352450f80071dfe340400f8101189a30440218805007d013e004800b002e004400380a70aea05b401e801909fe15743cd82351d1e07c4130835b09c611f46e882790e720934681400f8016001c053800f007a011e008801398a600c2007c0170016002400380a7007a04740088019008e004c3b88d79046a3a3c27181f1060a09e423e8295049a13fc00785bd006d004e00580170002002401e8011000e029c04f89290fca313c02388cb099a311c7568b2f1fa2277402191b113b6261c3ff88050025011e005811d04fa074200dc009001615d40b682db04ee0b4c06782b0800f002c00b80010e0e00f400880470032001c00d87bb0c463b841458023089e02b4108402380160064770828b06c6345c799810880370004004800b000e16b401e801100322324023892912da31346088c471baa31146a48d011dfe1e1c42380250ffa201400d820f0b3e008c1b18ebf1a2e3704026c109049e398a011c0170a3a00fa003c03d0022006408e8eb9000d006600581cb0045001e00080170f0e2324023892912da311c75680110e0e00f414884cd13b6339c08e8c4d182237546278aa9165e211c3fe87ff100a0064026860b0b92013c09b894700a20c5c003847706ad01460048230809f002c00482e929863b546e8404d802e000400487871192011c494896d189a304442388050ffe311c75684cd13b6339c6ea93bf188637146228d0102b2006c2cd859d0836199c5ef919f029e1ab463384570baa26d200cc01700021e1c4648047125225b46268c11108e20143ff8c471baa00443838291277e13347568c431b8a313c5978c451a020e248d892f31a0e06bc00d8bdd0032106c3338b13029e1ab4179860706bd011e004800b002e0004008803d11921c1c3c380a30aea05b426684ff06a6072c4b78c45189e311c6268eff1a022e2c6ea8ead1822339c4ed80470f763b8406c828b0f7e013c490891b00a2142428a804d0ba626c46688b590b3a1372026c0090016000400b88c90e0e00f4051801102da0d4c4b78c4d18221e1c2ba8c451a02311c6ea80470c460d8c15887fd099a3bfc6278b8b1d5a339c4ed80d909fe072c3dd8ee105161efc0278921123601442be8515277e2cbc116817718b20132028c0170b060f341e48cf5092a0b842788dec809f002c0048001002e00442ba803d02da1e1c38388c901460d4c4b78c451a02311c6ea8c4d1822011c311836305621ff427f81cb0f763b8414580d90f7e19b42668ead13b64efc6218dc5189e2cbc77f871f009208b438c8c590096145463e804d8932051a025c4790d4a2a62023c0170002009413b8e9e807b000416880168063002c1b1802700463a3a016c63b070215a42cc88aa8057038c13080390ec9009e00581cb0e360d8c76a80ae804b00049df88470ffe201400d876501de106a011c00b0012071c7cd828d2985006e30986990ad1005e00d800b8012005c011800b14e206f44e3400b8002002401384d10022) (ReplayFast.packedGroup 6 0x2c00182cc80ff00246e0407d8016314a03dc0030012348a03cc0090006256203bc0011d3e005a03ac00b00122982039c00b1a2d01c600581f080df002c75f406d8012000c41b406b800600246f24067801215d2031c0090ad90186004857280bf0024718405d80060a3a02dc00302dd0166005828a80af00245344055889e005a029c00b1d1d01460058234809f002c053404d80061b72025c00304890126001821e808f005c1878000808b0024001894c8087002c10740418336005a01fc787000100ee00489f0807319e400040358cda0002019c509002d00be00581f2805b133400b40278c460002012c583002d008600489b4803f3344000401399ce005a007c8470001003600186d8800f147400b40058012000c2d68fe91046166c5fe8c01173600146228eff1a02352410485690e222872002c7f121ce1042001c0170016000400182c518a6002c00380030456029c01e80191d1e07c413093f90661000e00b8001003e1e1c00684cd119e003c00285090a2a000c00985cf0c1a0ef41db901d06ae2c945968d671822211c01083f30d4e0fd2001c025181a000a012c017000219b433c801f000a145428e800f001a233c266878716523ab44ed89dd004a0c4c4d880d706ad00960008017001a13343c388cf1d5a27746ea866d0cf2007c00285150a12147463e8dcb004a2f7a001c0170002008433686790f76007c00285150a3a003446784cd0f0e00f416280191ba2038c130803900062ec45e48c7713b6277401389b1233e1fd43ea807d0fd5009e00b8001001a13343c388cf0f76001401e82c500323744010800318ee27745d8801f10821454284851d1b9605dc012cc5b0ba604546704021802e15f40024003802e2aa4597803d04c200e4002800f001a233c266801f00060c4c841803506ae01f4497893505ca0ebc67d804507e5000e00b8b2f168a00f4130803901c6007c00285150a12003c00688cf099a000c5ac892f126a386445187dd00fa0c82009c001002e0014007800d119e133400f87870026302c60a8c0f181a34045978de71d5a4efc0ac83bb04720d5c1898c7c8027000400b8005001e003446784cd003e1e1c42380250afa1ffc402801306260c5463e800304721a8401787908027005c5548b2f000a003c00688cf099a007c01a804106ad00160008017001e003446784cd003e1e1c00286230042004c22c853106fa160c5c18b851dfe3754756847904120f149df89dd19e60b9462c8ce08027004c0218c148043005c00080050cda19e4007800d119e133400f87870b9e183433786691ed6184c5d88ba7171637142c18841296e1aaa009c017000200143368679001e003446784cd003e1e1c0098b83170a3bfc6ea8ead08f208249df89db1afa2f742e989ad1362184c33883de8027005c0008005001e003446784cd0f0e160c013884117622f5400985d30092184c1f8803a8027000400b8009001a13343c388cf004e31dc4ee89db17624efc5ea8005003e210400784e10cda19e43118bdf0e32319c5ad89b5131a24d40bd8b3d0095001600b80010012003c00688cf099a007c3c3800508b614c42c18b8517122e2c5948dd51d5a304401289db13ba211c48585cf0c1a1ffc402817b00a2166c90440058002002c008803d00261ff4402802d182a00845c58363000a009a016c0010016002400b8013100a1ffc3fe8011001e003446784cd003e1e1c01e803306c6011c2e7860d000a2e045c28d671652375475689db13ba05ec2cd86130baa1a84351894700a100160008017003e18342e78011001e003446784cd0f0e13842c1852f0562398c09b8237000a2ec45ea8c7713b6014449a85d50d5a19943094005802e003c00688cf099a007c597802d000a00fa016c017165e2d14007800d119e133400f802d077e0ecc02d924c808f0094021cb8b004d0096000800d119e1e1c00f8bb117920092013c017003e00342668583001e13844678b45165e0824013803f80e24b02019c001002e004c40287ff001e003446784cd003e1e1c4858d051cfe13845c18b851a02375401240138002005c007800d119e133400f8787108e302c60a8c0f1dfe2cbc5c58ddd1bce13842c193bf004e183401682e1249a2d640a78012805b0d5c18b8032804f082492683c507c60d5a010c01700021e1c00688cf181e379c9df801f001e30545c584e1181a3ab46058eff121646c410487c2801f0004004800b001a1e1c01e8007002215d40b6802109fe1ff400788470f76188c534905f004d003e00080170016002400f802d0a1200442ba80071292074c0b68a870622107c1bd800d119e13343c3803d181a003c756890b13b60d8c4d280b51a2a3652016c001005a187400b800b0012001c00f851d14d200f42ba816d09fe009c3f7905e805b00040058009000e25240e9803d003e00b431180110aea05b41b1841f016a36544368ebc805b000400b8009000e25240e9800d119e133400f8787002215d40b68a87062200843fe8847182a30345978b8b1d5a0d5c2c189db05c2125427e40218012002c0b680071292074c2ba8a87083e00f400f91ab055e0ac422f8d9503e206ea007cc0b182a3bfc59783c906ba019439e400d80021874000800b001a13a4084820f007a00642548d1703ea07c40f9926900c100360008017003e001c0f3803d001a)))) (q (q (ReplayFast.packedGroup 4 0xfc00788c90b5a00640368047143a00044ef80050e8e1d444ed84b10082014403a8089052e09ea010c019023a028c010802f00c2018c03f809d04f20264126807300a611f4044875d07ba01b402d83ab008a23cc026402f8042047400c806d00b60abc04780a10562093c0178465013a0c0439c8036804304740368059049a026c042400980b6303c62480090efa005e025804f014a0cc403880a68013303c62487f1181a3ab460a8b8b003201b402d811d0146232401f836d12de25b441380970c16248c5bc80410562374470c89db0a5e3b5463280250e8e002422d802080170044024803d003201dc0058059033a3bda005c011015200b400c806d00b601ec024800d0c6e020402e87bf0662042c08b808300e2028413a80730a5e01fc32e848111de28ac485808d086252fc01240038016000c0688016815704a400b40a98006039a053c00300160482034c00b000601a2052c0170016000c15c4009801214b2014c00b000600a2051c00b0006068a00ac0030029028600580031159027e0058108813b002c087409b80164fc2000c36b000102660058304812f002c1b1409580160d4a049c009228d024600180091fd1023e0058d68811b000c0058319002d022e0018dfa811349a4000408780160be2042c00311fd020e00582ce8103) (ReplayFast.packedGroup 3 0xec32e400980720002003c03500010016013800080071eec000c01100b601b4000807900ce01ac002803d00d2007404a8097000634b40038047188a03a402f400580ce01e403682770036005402c40018022016c005803d0042005c008803d0042002c00488c9007e1df40078c4f188e2cbc6ea800100ca010c02c91070c3200b405c859f0e9e022c1ae40018016004401e80210efa311c7568c451a02002401f800f119216b402d8001005a01544ed873d0ea202ac21887ad01210006008803d004201b402d8005000e00040418029049e027a002c09700de00aa000c00b002200f4010877d188e3ab46228d490012)) (q (ReplayFast.packedGroup 2 0x313c6238b2f17163ab4012801313b600cc000919f01260d32000c003007a00140008011012e01ac010806d00b60ac429780190082008c018807d010e0934039807f0902002c3be8c4f171600940198771119e311c75689db0026375423389b10eaa372c00f8c5b0161002e0018005009201ec02b800d144e) (q (ReplayFast.packedGroup 1 0x1b41268086800300140038009007a000c008805b00da021c00c8097004600c41268041056201ac039877100fa14bc03f80210902233c233800b0efa) (ReplayFast.packedGroup 0 0x600f400080590022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700462 : (runProg 6 (evenMask 217) (s700462,get4 s700462 0) p700462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h40 h60 h64 h80 h94 h109 h116 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2385,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z564 u73 73),Z3158,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1179,Z3754,Z1179,Z1179⟩,Z1818⟩,⟨⟨Z159,(R u49 Z2531 49),Z159,Z159⟩,⟨(R (R Z723 u80 80) u94 94),(R Z3313 u124 124),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u89 Z1318 89),Z3869,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1955⟩,⟨⟨Z266,Z2744,Z266,Z266⟩,⟨Z926,Z3467,Z926,Z926⟩,(R u89 Z1490 89),Z2074⟩,⟨⟨Z347,(R (R Z2892 u116 116) u118 118),Z347,Z347⟩,⟨Z1046,Z3614,Z1046,Z1046⟩,(R u16 Z1618 16),(R u60 Z2237 60)⟩⟩,⟨⟨⟨Z61,Z2405,Z61,Z61⟩,⟨Z600,Z3185,Z600,Z600⟩,⟨Z1199,Z3774,Z1199,Z1199⟩,Z1853⟩,⟨⟨Z182,(R u49 Z2591 49),Z182,Z182⟩,⟨Z767,Z3333,Z767,Z767⟩,⟨(R u89 Z1370 89),Z3886,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1994⟩,⟨⟨Z289,Z2793,Z289,Z289⟩,⟨Z954,Z3505,Z954,Z954⟩,Z1517,(R u41 Z2119 41)⟩,⟨⟨Z395,(R (R Z2995 u121 121) u124 124),Z395,Z395⟩,⟨Z1084,Z3647,Z1084,Z1084⟩,Z1726,(R Z2272 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u16 Z2439 16),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z638,Z3230,Z638,Z638⟩,⟨Z1242,Z3823,Z1242,Z1242⟩,Z1880⟩,⟨⟨(R u1 Z206 1),Z2641,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u16 Z785 16),Z3372,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1406,Z2015⟩,⟨⟨Z306,Z2818,Z306,Z306⟩,⟨(R Z985 u81 81),Z3531,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1563,(R u105 Z2152 105)⟩,⟨⟨(R Z482 u9 9),(R u60 Z3055 60),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1115,Z3672,Z1115,Z1115⟩,Z1755,Z2333⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2487 u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u16 Z682 16),Z3260,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u89 Z1273 89),Z3853,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1924⟩,⟨⟨Z244,(R u49 Z2698 49),Z244,Z244⟩,⟨Z894,Z3420,Z894,Z894⟩,Z1437,Z2058⟩,⟨⟨Z328,Z2839,Z328,Z328⟩,⟨Z1017,Z3570,Z1017,Z1017⟩,Z1586,(R u105 Z2200 105)⟩,⟨⟨Z520,Z3107,Z520,Z520⟩,⟨Z1148,Z3706,Z1148,Z1148⟩,Z1784,Z2367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2389,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z574,Z3166,Z574,Z574⟩,⟨Z1185,Z3758,Z1185,Z1185⟩,Z1827⟩,⟨⟨Z163,(R u113 Z2557 113),Z163,Z163⟩,⟨(R u16 Z734 16),Z3318,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R Z1340 u94 94),Z3873,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z1968⟩,⟨⟨Z272,Z2748,Z272,Z272⟩,⟨(R Z931 u81 81),Z3473,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1502,Z2078⟩,⟨⟨(R u16 Z355 16),(R u60 Z2959 60),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1056,Z3618,Z1056,Z1056⟩,Z1641,Z2241⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2415,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z607,(R (R Z3208 u94 94) u118 118),Z607,Z607⟩,⟨Z1230,Z3783,Z1230,Z1230⟩,Z1862⟩,⟨⟨Z186,(R u113 Z2614 113),Z186,Z186⟩,⟨(R Z771 u80 80),Z3339,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u89 Z1380 89),Z3898,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1998 u40 40)⟩,⟨⟨Z293,Z2797,Z293,Z293⟩,⟨(R Z960 u17 17),Z3510,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1521,(R u41 Z2123 41)⟩,⟨⟨Z402,(R u60 Z3005 60),Z402,Z402⟩,⟨(R Z1093 u81 81),Z3653,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1730,(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),(R Z3234 u64 64),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1246,Z3829,Z1246,Z1246⟩,Z1887⟩,⟨⟨(R u1 Z213 1),(R u60 Z2645 60),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u16 Z789 16),Z3385,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u60 Z1410 60),Z2019⟩,⟨⟨Z310,Z2822,Z310,Z310⟩,⟨Z992,Z3538,Z992,Z992⟩,Z1570,(R u41 Z2171 41)⟩,⟨⟨Z497,(R u60 Z3062 60),Z497,Z497⟩,⟨(R Z1119 u24 24),Z3679,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z1760 u97 97),Z2340⟩⟩,⟨⟨⟨Z147,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z147,Z147⟩,⟨(R u16 Z687 16),Z3292,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u25 Z1289 25),Z3857,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1932⟩,⟨⟨Z251,(R u113 Z2718 113),Z251,Z251⟩,⟨Z898,Z3427,Z898,Z898⟩,Z1447,Z2062⟩,⟨⟨Z332,(R (R Z2863 u24 24) u40 40),Z332,Z332⟩,⟨Z1023,Z3582,Z1023,Z1023⟩,Z1593,(R u105 Z2210 105)⟩,⟨⟨(R Z534 u9 9),Z3119,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1163,Z3722,Z1163,Z1163⟩,(R Z1791 u33 33),Z2371⟩⟩⟩,⟨⟨⟨⟨Z35,Z2396,Z35,Z35⟩,⟨(R u16 Z582 16),Z3176,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1189,Z3762,Z1189,Z1189⟩,Z1834⟩,⟨⟨Z174,(R u49 Z2576 49),Z174,Z174⟩,⟨Z743,Z3323,Z743,Z743⟩,⟨(R u25 Z1345 25),Z3877,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1974 u118 118)⟩,⟨⟨Z281,Z2752,Z281,Z281⟩,⟨Z936,Z3491,Z936,Z936⟩,Z1509,Z2082⟩,⟨⟨Z380,Z2964,Z380,Z380⟩,⟨(R Z1067 u17 17),Z3633,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R Z1655 u80 80) u94 94),Z2254⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2425,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z615,Z3222,Z615,Z615⟩,⟨Z1234,Z3791,Z1234,Z1234⟩,(R Z1868 u116 116)⟩,⟨⟨Z190,(R u60 Z2633 60),Z190,Z190⟩,⟨(R Z775 u80 80),Z3345,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1394,Z3904,Z1394,Z1394⟩,(R Z2002 u40 40)⟩,⟨⟨Z297,Z2804,Z297,Z297⟩,⟨Z969,Z3519,Z969,Z969⟩,Z1555,(R u105 Z2144 105)⟩,⟨⟨Z459,(R u60 Z3009 60),Z459,Z459⟩,⟨Z1101,Z3660,Z1101,Z1101⟩,(R Z1736 u33 33),(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z652,Z3245,Z652,Z652⟩,⟨Z1250,Z3842,Z1250,Z1250⟩,(R Z1896 u33 33)⟩,⟨⟨(R u65 Z226 65),Z2651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u16 Z793 16),Z3393,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u60 Z1414 60),Z2023⟩,⟨⟨Z317,Z2829,Z317,Z317⟩,⟨Z1003,Z3543,Z1003,Z1003⟩,Z1574,(R u41 Z2182 41)⟩,⟨⟨Z501,(R u60 Z3072 60),Z501,Z501⟩,⟨Z1127,Z3684,Z1127,Z1127⟩,Z1765,Z2344⟩⟩,⟨⟨⟨Z151,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z151,Z151⟩,⟨Z702,Z3299,Z702,Z702⟩,⟨(R u25 Z1293 25),Z3861,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1942⟩,⟨⟨Z258,(R u113 Z2725 113),Z258,Z258⟩,⟨(R Z907 u17 17),Z3445,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1458 25),Z2066⟩,⟨⟨Z336,Z2874,Z336,Z336⟩,⟨(R Z1037 u116 116),Z3598,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1597,Z2223⟩,⟨⟨Z543,Z3133,Z543,Z543⟩,⟨Z1168,Z3732,Z1168,Z1168⟩,Z1799,Z2375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2400,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z593,(R Z3180 u64 64),Z593,Z593⟩,⟨Z1195,Z3767,Z1195,Z1195⟩,(R Z1843 u40 40)⟩,⟨⟨Z178,(R u49 Z2587 49),Z178,Z178⟩,⟨Z763,Z3327,Z763,Z763⟩,⟨(R u25 Z1356 25),Z3882,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z1988⟩,⟨⟨Z285,Z2789,Z285,Z285⟩,⟨Z944,Z3498,Z944,Z944⟩,Z1513,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z386,Z2991,Z386,Z386⟩,⟨Z1072,Z3641,Z1072,Z1072⟩,Z1712,Z2262⟩⟩,⟨⟨⟨Z88,(R Z2429 u109 109),Z88,Z88⟩,⟨Z621,Z3226,Z621,Z621⟩,⟨Z1238,Z3803,Z1238,Z1238⟩,Z1873⟩,⟨⟨Z194,(R u60 Z2637 60),Z194,Z194⟩,⟨(R u16 Z781 16),Z3357,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1402,Z3910,Z1402,Z1402⟩,Z2011⟩,⟨⟨Z302,Z2813,Z302,Z302⟩,⟨Z980,Z3525,Z980,Z980⟩,Z1559,(R u105 Z2148 105)⟩,⟨⟨Z476,Z3044,Z476,Z476⟩,⟨Z1105,Z3666,Z1105,Z1105⟩,Z1751,Z2300⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2483 u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3252,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨(R u25 Z1257 25),Z3848,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1907⟩,⟨⟨(R u65 Z233 65),(R u49 Z2687 49),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u16 Z797 16),Z3399,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1428,Z2027⟩,⟨⟨Z321,Z2833,Z321,Z321⟩,⟨(R Z1012 u24 24),Z3559,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1582,Z2195⟩,⟨⟨Z505,(R u60 Z3076 60),Z505,Z505⟩,⟨(R Z1144 u118 118),Z3699,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1773,Z2348⟩⟩,⟨⟨⟨Z155,(R u49 Z2525 49),Z155,Z155⟩,⟨(R (R Z718 u80 80) u94 94),Z3306,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u25 Z1298 25),Z3865,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1947 u40 40)⟩,⟨⟨Z262,Z2737,Z262,Z262⟩,⟨Z922,Z3452,Z922,Z922⟩,Z1471,Z2070⟩,⟨⟨Z343,(R (R Z2887 u116 116) u118 118),Z343,Z343⟩,⟨(R Z1041 u116 116),Z3604,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1605,Z2232⟩,⟨⟨Z548,(R (R Z3152 u109 109) u121 121),Z548,Z548⟩,⟨(R Z1172 u24 24),Z3739,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1809,(R Z2379 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z565,Z3163,Z565,Z565⟩,⟨Z1182,Z3755,Z1182,Z1182⟩,Z1820⟩,⟨⟨Z160,(R u49 Z2532 49),Z160,Z160⟩,⟨Z724,(R Z3315 u124 124),Z724,Z724⟩,⟨(R u89 Z1322 89),Z3870,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1957⟩,⟨⟨Z267,Z2745,Z267,Z267⟩,⟨Z927,Z3470,Z927,Z927⟩,(R u89 Z1491 89),Z2075⟩,⟨⟨Z349,Z2946,Z349,Z349⟩,⟨Z1050,Z3615,Z1050,Z1050⟩,(R (R Z1628 u24 24) u64 64),Z2238⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z601,Z3187,Z601,Z601⟩,⟨Z1200,Z3776,Z1200,Z1200⟩,Z1855⟩,⟨⟨Z183,Z2600,Z183,Z183⟩,⟨Z768,Z3335,Z768,Z768⟩,⟨(R u89 Z1371 89),Z3893,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1995⟩,⟨⟨Z290,Z2794,Z290,Z290⟩,⟨Z955,Z3506,Z955,Z955⟩,Z1518,(R u41 Z2120 41)⟩,⟨⟨Z398,(R (R Z2996 u121 121) u124 124),Z398,Z398⟩,⟨(R Z1089 u81 81),Z3649,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1727,(R Z2273 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u16 Z2442 16),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z639 u9 9),Z3231,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1243,Z3826,Z1243,Z1243⟩,Z1881⟩,⟨⟨(R u1 Z207 1),(R u60 Z2642 60),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u16 Z786 16),Z3375,(R u16 Z786 16),(R u16 Z786 16)⟩,(R u60 Z1407 60),Z2016⟩,⟨⟨Z307,Z2819,Z307,Z307⟩,⟨(R Z986 u81 81),Z3533,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1567,(R u105 Z2153 105)⟩,⟨⟨(R Z483 u9 9),(R u60 Z3056 60),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1116 u24 24),Z3674,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1756,Z2337⟩⟩,⟨⟨⟨Z139,(R u49 Z2490 49),Z139,Z139⟩,⟨(R u16 Z683 16),Z3261,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u89 Z1277 89),Z3854,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1929⟩,⟨⟨Z247,(R u49 Z2699 49),Z247,Z247⟩,⟨Z895,Z3422,Z895,Z895⟩,(R Z1442 u124 124),Z2059⟩,⟨⟨Z329,Z2840,Z329,Z329⟩,⟨Z1018,Z3572,Z1018,Z1018⟩,Z1587,(R u105 Z2207 105)⟩,⟨⟨Z531,Z3108,Z531,Z531⟩,⟨Z1159,Z3708,Z1159,Z1159⟩,Z1785,Z2368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z575,Z3167,Z575,Z575⟩,⟨Z1186,Z3759,Z1186,Z1186⟩,Z1828⟩,⟨⟨Z165,(R u113 Z2558 113),Z165,Z165⟩,⟨Z738,Z3319,Z738,Z738⟩,⟨Z1341,Z3874,Z1341,Z1341⟩,(R Z1971 u118 118)⟩,⟨⟨Z275,Z2749,Z275,Z275⟩,⟨(R Z932 u81 81),Z3475,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1503,Z2079⟩,⟨⟨(R u16 Z358 16),(R u60 Z2960 60),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1057,Z3619,Z1057,Z1057⟩,Z1650,(R u60 Z2242 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2416,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z612 u80 80),(R (R Z3209 u94 94) u118 118),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1231,Z3784,Z1231,Z1231⟩,(R Z1865 u116 116)⟩,⟨⟨Z187,(R u113 Z2615 113),Z187,Z187⟩,⟨(R Z772 u80 80),Z3340,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u89 Z1381 89),Z3901,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z1999 u40 40)⟩,⟨⟨Z294,Z2801,Z294,Z294⟩,⟨(R Z962 u17 17),Z3512,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1523,(R u41 Z2125 41)⟩,⟨⟨(R Z403 u80 80),(R u60 Z3006 60),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1094 u81 81),Z3654,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1731,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2464,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z644 u9 9),(R Z3235 u64 64),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1247,Z3830,Z1247,Z1247⟩,Z1891⟩,⟨⟨Z218,(R u60 Z2646 60),Z218,Z218⟩,⟨(R u16 Z790 16),Z3386,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1411,Z2020⟩,⟨⟨Z314,Z2823,Z314,Z314⟩,⟨Z997,Z3539,Z997,Z997⟩,Z1571,(R u41 Z2172 41)⟩,⟨⟨Z498,(R u60 Z3066 60),Z498,Z498⟩,⟨Z1120,Z3680,Z1120,Z1120⟩,(R Z1761 u97 97),Z2341⟩⟩,⟨⟨⟨Z148,(R u113 Z2506 113),Z148,Z148⟩,⟨Z688,Z3293,Z688,Z688⟩,⟨(R u25 Z1290 25),Z3858,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1933⟩,⟨⟨Z255,(R u113 Z2719 113),Z255,Z255⟩,⟨Z899,Z3428,Z899,Z899⟩,(R u25 Z1448 25),Z2063⟩,⟨⟨Z333,(R (R (R Z2864 u24 24) u40 40) u64 64),Z333,Z333⟩,⟨Z1027,Z3591,Z1027,Z1027⟩,Z1594,(R u105 Z2211 105)⟩,⟨⟨(R Z535 u9 9),Z3120,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1164,Z3725,Z1164,Z1164⟩,Z1796,Z2372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2397,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z583 16),Z3177,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1190,Z3763,Z1190,Z1190⟩,(R Z1839 u40 40)⟩,⟨⟨Z175,(R u49 Z2578 49),Z175,Z175⟩,⟨Z750,Z3324,Z750,Z750⟩,⟨(R u25 Z1352 25),Z3879,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1975 u118 118)⟩,⟨⟨Z282,Z2753,Z282,Z282⟩,⟨Z941,Z3493,Z941,Z941⟩,Z1510,(R u41 Z2085 41)⟩,⟨⟨Z382,(R Z2971 u57 57),Z382,Z382⟩,⟨(R Z1068 u17 17),Z3635,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R Z1656 u80 80) u94 94),Z2256⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2426,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z616 u80 80),Z3223,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1235,Z3792,Z1235,Z1235⟩,(R Z1869 u116 116)⟩,⟨⟨Z191,Z2634,Z191,Z191⟩,⟨(R u16 Z778 16),Z3351,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1399,Z3907,Z1399,Z1399⟩,Z2003⟩,⟨⟨Z298,Z2805,Z298,Z298⟩,⟨Z970,Z3521,Z970,Z970⟩,Z1556,(R u105 Z2145 105)⟩,⟨⟨Z470,Z3016,Z470,Z470⟩,⟨Z1102,Z3661,Z1102,Z1102⟩,(R Z1737 u33 33),(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2473,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z658,Z3246,Z658,Z658⟩,⟨Z1251,Z3843,Z1251,Z1251⟩,(R Z1897 u33 33)⟩,⟨⟨(R u65 Z227 65),Z2681,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u16 Z794 16),Z3394,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1415,Z2024⟩,⟨⟨Z318,Z2830,Z318,Z318⟩,⟨Z1009,Z3553,Z1009,Z1009⟩,Z1576,(R u41 Z2183 41)⟩,⟨⟨Z502,(R (R u60 Z3073 60) u64 64),Z502,Z502⟩,⟨Z1133,Z3686,Z1133,Z1133⟩,Z1770,Z2345⟩⟩,⟨⟨⟨Z152,Z2522,Z152,Z152⟩,⟨Z704,Z3300,Z704,Z704⟩,⟨(R u25 Z1295 25),Z3862,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1943⟩,⟨⟨Z259,(R u113 Z2726 113),Z259,Z259⟩,⟨(R Z908 u17 17),Z3446,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1460 25),Z2067⟩,⟨⟨Z340,Z2875,Z340,Z340⟩,⟨(R Z1038 u116 116),Z3601,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1598,Z2228⟩,⟨⟨Z544,Z3135,Z544,Z544⟩,⟨(R Z1169 u24 24),Z3733,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1800,(R Z2376 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2401,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z594,(R Z3181 u64 64),Z594,Z594⟩,⟨Z1196,Z3769,Z1196,Z1196⟩,(R Z1844 u40 40)⟩,⟨⟨Z179,(R u49 Z2588 49),Z179,Z179⟩,⟨Z764,Z3328,Z764,Z764⟩,⟨Z1366,Z3883,Z1366,Z1366⟩,Z1990⟩,⟨⟨Z286,Z2790,Z286,Z286⟩,⟨Z945,Z3500,Z945,Z945⟩,Z1514,(R u105 Z2101 105)⟩,⟨⟨Z389,Z2992,Z389,Z389⟩,⟨Z1076,Z3642,Z1076,Z1076⟩,Z1723,Z2264⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2432 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z622,Z3227,Z622,Z622⟩,⟨Z1239,Z3806,Z1239,Z1239⟩,Z1874⟩,⟨⟨(R u1 Z195 1),Z2638,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u16 Z782 16),Z3359,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u60 Z1403 60),Z3911,(R u60 Z1403 60),(R u60 Z1403 60)⟩,Z2012⟩,⟨⟨Z303,Z2815,Z303,Z303⟩,⟨Z981,Z3527,Z981,Z981⟩,Z1560,(R u105 Z2149 105)⟩,⟨⟨Z479,(R (R Z3046 u121 121) u124 124),Z479,Z479⟩,⟨Z1112,Z3668,Z1112,Z1112⟩,Z1752,Z2329⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2484 u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z671,Z3253,Z671,Z671⟩,⟨(R u25 Z1261 25),Z3849,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨(R u65 Z237 65),(R u49 Z2688 49),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u16 Z799 16),Z3412,(R u16 Z799 16),(R u16 Z799 16)⟩,Z1431,Z2028⟩,⟨⟨Z322,Z2834,Z322,Z322⟩,⟨Z1013,Z3560,Z1013,Z1013⟩,Z1583,(R u105 Z2197 105)⟩,⟨⟨(R Z509 u73 73),(R (R u60 Z3077 60) u64 64),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3701,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1774,Z2349⟩⟩,⟨⟨⟨Z156,(R u49 Z2526 49),Z156,Z156⟩,⟨(R Z719 u80 80),Z3310,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1314,Z3866,Z1314,Z1314⟩,(R Z1948 u40 40)⟩,⟨⟨Z263,Z2738,Z263,Z263⟩,⟨Z923,Z3456,Z923,Z923⟩,(R u89 Z1484 89),Z2071⟩,⟨⟨Z344,(R (R Z2888 u116 116) u118 118),Z344,Z344⟩,⟨Z1042,Z3608,Z1042,Z1042⟩,Z1606,(R u60 Z2233 60)⟩,⟨⟨Z555,(R (R Z3154 u109 109) u121 121),Z555,Z555⟩,⟨(R Z1173 u24 24),Z3745,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1810,(R Z2380 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2387,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z571 16),Z3164,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1183,Z3756,Z1183,Z1183⟩,Z1821⟩,⟨⟨Z161,Z2548,Z161,Z161⟩,⟨(R u16 Z732 16),(R Z3316 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u89 Z1323 89),Z3871,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1959⟩,⟨⟨Z268,Z2746,Z268,Z268⟩,⟨Z928,Z3471,Z928,Z928⟩,(R u89 Z1492 89),Z2076⟩,⟨⟨Z352,(R u60 Z2957 60),Z352,Z352⟩,⟨Z1051,Z3616,Z1051,Z1051⟩,Z1637,(R u60 Z2239 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z605,(R (R Z3206 u94 94) u118 118),Z605,Z605⟩,⟨Z1228,Z3778,Z1228,Z1228⟩,Z1857⟩,⟨⟨Z184,(R u113 Z2612 113),Z184,Z184⟩,⟨Z769,Z3337,Z769,Z769⟩,⟨(R u89 Z1378 89),Z3896,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1996⟩,⟨⟨Z291,Z2795,Z291,Z291⟩,⟨Z956,Z3508,Z956,Z956⟩,Z1519,(R u41 Z2121 41)⟩,⟨⟨(R Z400 u80 80),Z2999,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1090 u81 81),Z3651,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1728,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u16 Z2448 16),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z640 u9 9),(R Z3232 u64 64),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1244,Z3827,Z1244,Z1244⟩,Z1885⟩,⟨⟨(R u1 Z211 1),(R u60 Z2643 60),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u16 Z787 16),Z3378,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1408,Z2017⟩,⟨⟨Z308,Z2820,Z308,Z308⟩,⟨(R Z988 u81 81),Z3534,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1568,Z2169⟩,⟨⟨(R Z484 u9 9),(R u60 Z3060 60),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1117 u24 24),Z3675,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1757,Z2338⟩⟩,⟨⟨⟨Z141,(R u49 Z2491 49),Z141,Z141⟩,⟨(R u16 Z685 16),Z3262,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3855,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1930⟩,⟨⟨Z249,(R u49 Z2700 49),Z249,Z249⟩,⟨Z896,Z3424,Z896,Z896⟩,(R Z1443 u124 124),Z2060⟩,⟨⟨Z330,(R (R Z2861 u40 40) u64 64),Z330,Z330⟩,⟨Z1020,Z3575,Z1020,Z1020⟩,Z1588,(R u105 Z2208 105)⟩,⟨⟨Z532,Z3109,Z532,Z532⟩,⟨Z1160,Z3716,Z1160,Z1160⟩,(R Z1787 u33 33),Z2369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2391,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z579,Z3168,Z579,Z579⟩,⟨Z1187,Z3760,Z1187,Z1187⟩,Z1832⟩,⟨⟨Z172,(R (R Z2574 u116 116) u118 118),Z172,Z172⟩,⟨Z739,Z3320,Z739,Z739⟩,⟨(R u25 Z1342 25),Z3875,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1972⟩,⟨⟨Z276,Z2750,Z276,Z276⟩,⟨(R Z933 u81 81),Z3488,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1504,Z2080⟩,⟨⟨(R u16 Z364 16),(R u60 Z2961 60),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1058,Z3620,Z1058,Z1058⟩,(R (R Z1653 u80 80) u94 94),(R u60 Z2243 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z613 u80 80),(R (R Z3210 u94 94) u118 118),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1232,Z3787,Z1232,Z1232⟩,Z1866⟩,⟨⟨Z188,(R u113 Z2617 113),Z188,Z188⟩,⟨(R Z773 u80 80),Z3341,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u89 Z1383 89),Z3902,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2000 u40 40)⟩,⟨⟨Z295,Z2802,Z295,Z295⟩,⟨Z967,Z3514,Z967,Z967⟩,Z1525,(R u41 Z2126 41)⟩,⟨⟨(R Z404 u80 80),(R u60 Z3007 60),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1095,Z3656,Z1095,Z1095⟩,Z1732,(R u41 Z2287 41)⟩⟩,⟨⟨⟨Z113,Z2467,Z113,Z113⟩,⟨Z646,(R Z3236 u64 64),Z646,Z646⟩,⟨Z1248,Z3831,Z1248,Z1248⟩,(R Z1893 u33 33)⟩,⟨⟨(R u65 Z221 65),Z2647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u16 Z791 16),Z3388,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u60 Z1412 60),Z2021⟩,⟨⟨Z315,Z2827,Z315,Z315⟩,⟨Z998,Z3540,Z998,Z998⟩,Z1572,(R u41 Z2173 41)⟩,⟨⟨Z499,(R u60 Z3067 60),Z499,Z499⟩,⟨(R Z1121 u24 24),Z3682,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1762 u97 97),Z2342⟩⟩,⟨⟨⟨Z149,(R u113 Z2507 113),Z149,Z149⟩,⟨Z690,Z3294,Z690,Z690⟩,⟨(R u25 Z1291 25),Z3859,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1934⟩,⟨⟨Z256,(R u113 Z2720 113),Z256,Z256⟩,⟨Z901,Z3430,Z901,Z901⟩,(R u25 Z1452 25),Z2064⟩,⟨⟨Z334,(R (R (R Z2865 u24 24) u40 40) u64 64),Z334,Z334⟩,⟨Z1029,Z3594,Z1029,Z1029⟩,Z1595,(R u105 Z2212 105)⟩,⟨⟨(R Z536 u9 9),(R Z3130 u57 57),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1165,Z3726,Z1165,Z1165⟩,Z1797,Z2373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2398,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z584 16),Z3178,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1192,Z3764,Z1192,Z1192⟩,(R Z1840 u40 40)⟩,⟨⟨Z176,(R u49 Z2579 49),Z176,Z176⟩,⟨Z761,Z3325,Z761,Z761⟩,⟨(R u25 Z1354 25),Z3880,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1976 u118 118)⟩,⟨⟨Z283,Z2754,Z283,Z283⟩,⟨Z942,Z3495,Z942,Z942⟩,Z1511,(R u41 Z2086 41)⟩,⟨⟨Z383,Z2989,Z383,Z383⟩,⟨Z1070,Z3637,Z1070,Z1070⟩,(R Z1657 u80 80),Z2258⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2427,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z617 u80 80),Z3224,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1236,Z3793,Z1236,Z1236⟩,(R Z1870 u116 116)⟩,⟨⟨Z192,Z2635,Z192,Z192⟩,⟨(R u16 Z779 16),Z3352,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1400,Z3908,Z1400,Z1400⟩,Z2009⟩,⟨⟨Z299,Z2806,Z299,Z299⟩,⟨Z971,Z3522,Z971,Z971⟩,Z1557,(R u105 Z2146 105)⟩,⟨⟨Z472,(R Z3025 u57 57),Z472,Z472⟩,⟨Z1103,Z3663,Z1103,Z1103⟩,Z1749,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2475,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3248,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,⟨Z1252,Z3845,Z1252,Z1252⟩,Z1900⟩,⟨⟨(R u65 Z231 65),(R u49 Z2682 49),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u16 Z795 16),Z3395,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1425,Z2025⟩,⟨⟨Z319,Z2831,Z319,Z319⟩,⟨(R Z1010 u24 24),Z3555,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1579,(R u41 Z2184 41)⟩,⟨⟨Z503,(R (R u60 Z3074 60) u64 64),Z503,Z503⟩,⟨(R Z1142 u94 94),Z3688,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1771,Z2346⟩⟩,⟨⟨⟨Z153,(R u49 Z2523 49),Z153,Z153⟩,⟨Z706,Z3304,Z706,Z706⟩,⟨(R u25 Z1296 25),Z3863,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1945 u40 40)⟩,⟨⟨Z260,(R Z2731 u118 118),Z260,Z260⟩,⟨Z920,Z3447,Z920,Z920⟩,(R u25 Z1464 25),Z2068⟩,⟨⟨Z341,Z2876,Z341,Z341⟩,⟨(R Z1039 u116 116),Z3602,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1599,(R u60 Z2229 60)⟩,⟨⟨Z545,Z3140,Z545,Z545⟩,⟨(R Z1170 u24 24),Z3735,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1801,(R Z2377 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2402,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z595,(R Z3182 u64 64),Z595,Z595⟩,⟨Z1197,Z3771,Z1197,Z1197⟩,Z1848⟩,⟨⟨Z180,(R u49 Z2589 49),Z180,Z180⟩,⟨Z765,Z3331,Z765,Z765⟩,⟨(R u89 Z1368 89),Z3884,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1992⟩,⟨⟨Z287,Z2791,Z287,Z287⟩,⟨Z946,Z3501,Z946,Z946⟩,Z1515,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z391,(R (R Z2993 u121 121) u124 124),Z391,Z391⟩,⟨Z1082,Z3644,Z1082,Z1082⟩,Z1724,Z2267⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2434 u109 109),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z633,Z3228,Z633,Z633⟩,⟨Z1240,Z3808,Z1240,Z1240⟩,Z1875⟩,⟨⟨(R u1 Z200 1),(R u60 Z2639 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u16 Z783 16),Z3363,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u60 Z1404 60),Z3915,(R u60 Z1404 60),(R u60 Z1404 60)⟩,Z2013⟩,⟨⟨Z304,Z2816,Z304,Z304⟩,⟨(R Z983 u81 81),Z3528,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1561,(R u105 Z2150 105)⟩,⟨⟨(R Z480 u9 9),(R (R Z3049 u121 121) u124 124),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1113,Z3670,Z1113,Z1113⟩,Z1753,Z2331⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2485 u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z674 16),Z3258,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3850,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨(R u65 Z238 65),(R u49 Z2692 49),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u16 Z800 16),Z3417,(R u16 Z800 16),(R u16 Z800 16)⟩,Z1432,Z2029⟩,⟨⟨Z323,Z2835,Z323,Z323⟩,⟨(R Z1014 u24 24),Z3561,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1584,(R u105 Z2198 105)⟩,⟨⟨(R Z510 u73 73),(R (R u60 Z3078 60) u64 64),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3703,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1775,Z2352⟩⟩,⟨⟨⟨Z157,(R u49 Z2527 49),Z157,Z157⟩,⟨(R (R Z720 u80 80) u94 94),(R Z3311 u124 124),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u89 Z1316 89),Z3867,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1949⟩,⟨⟨Z264,Z2742,Z264,Z264⟩,⟨Z924,Z3458,Z924,Z924⟩,(R u89 Z1485 89),Z2072⟩,⟨⟨Z345,(R (R Z2889 u116 116) u118 118),Z345,Z345⟩,⟨Z1044,Z3609,Z1044,Z1044⟩,(R u16 Z1609 16),Z2234⟩,⟨⟨Z556,(R (R Z3156 u109 109) u121 121),Z556,Z556⟩,⟨Z1174,Z3752,Z1174,Z1174⟩,(R Z1815 u97 97),Z2382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2388,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z573,Z3165,Z573,Z573⟩,⟨Z1184,Z3757,Z1184,Z1184⟩,Z1822⟩,⟨⟨Z162,(R u113 Z2556 113),Z162,Z162⟩,⟨(R u16 Z733 16),Z3317,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u89 Z1324 89),Z3872,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1965⟩,⟨⟨Z269,Z2747,Z269,Z269⟩,⟨(R Z930 u81 81),Z3472,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1497 u94 94),Z2077⟩,⟨⟨Z353,(R u60 Z2958 60),Z353,Z353⟩,⟨Z1052,Z3617,Z1052,Z1052⟩,Z1639,(R u60 Z2240 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2414,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z606,(R Z3207 u94 94),Z606,Z606⟩,⟨Z1229,Z3782,Z1229,Z1229⟩,Z1859⟩,⟨⟨Z185,(R u113 Z2613 113),Z185,Z185⟩,⟨Z770,Z3338,Z770,Z770⟩,⟨(R u89 Z1379 89),Z3897,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1997⟩,⟨⟨Z292,Z2796,Z292,Z292⟩,⟨(R Z957 u17 17),Z3509,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1520,(R u41 Z2122 41)⟩,⟨⟨(R Z401 u80 80),(R u60 Z3004 60),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1091 u81 81),Z3652,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1729,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2456 u40 40) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z641 u9 9),(R Z3233 u64 64),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1245,Z3828,Z1245,Z1245⟩,Z1886⟩,⟨⟨(R u1 Z212 1),Z2644,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u16 Z788 16),Z3384,(R u16 Z788 16),(R u16 Z788 16)⟩,(R u60 Z1409 60),Z2018⟩,⟨⟨Z309,Z2821,Z309,Z309⟩,⟨Z989,Z3536,Z989,Z989⟩,Z1569,Z2170⟩,⟨⟨Z496,(R u60 Z3061 60),Z496,Z496⟩,⟨(R Z1118 u24 24),Z3677,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1759 u97 97),Z2339⟩⟩,⟨⟨⟨Z146,(R u49 Z2495 49),Z146,Z146⟩,⟨(R u16 Z686 16),Z3263,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1288,Z3856,Z1288,Z1288⟩,Z1931⟩,⟨⟨Z250,Z2705,Z250,Z250⟩,⟨Z897,Z3425,Z897,Z897⟩,(R Z1444 u124 124),Z2061⟩,⟨⟨Z331,(R (R Z2862 u24 24) u64 64),Z331,Z331⟩,⟨Z1021,Z3577,Z1021,Z1021⟩,Z1589,(R u105 Z2209 105)⟩,⟨⟨(R Z533 u9 9),Z3113,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1162,Z3719,Z1162,Z1162⟩,(R Z1789 u33 33),Z2370⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2392,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z580,Z3175,Z580,Z580⟩,⟨Z1188,Z3761,Z1188,Z1188⟩,Z1833⟩,⟨⟨Z173,Z2575,Z173,Z173⟩,⟨Z741,Z3321,Z741,Z741⟩,⟨(R u25 Z1343 25),Z3876,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R Z1973 u118 118)⟩,⟨⟨Z277,Z2751,Z277,Z277⟩,⟨(R Z934 u81 81),Z3489,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1508,Z2081⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z2963,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1063 u17 17),Z3632,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R Z1654 u94 94),Z2245⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z614 u80 80),Z3211,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1233,Z3789,Z1233,Z1233⟩,(R Z1867 u116 116)⟩,⟨⟨Z189,(R Z2626 u116 116),Z189,Z189⟩,⟨(R Z774 u80 80),Z3343,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1392,Z3903,Z1392,Z1392⟩,(R Z2001 u40 40)⟩,⟨⟨Z296,Z2803,Z296,Z296⟩,⟨Z968,Z3515,Z968,Z968⟩,Z1553,Z2143⟩,⟨⟨(R Z405 u80 80),(R u60 Z3008 60),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1100,Z3658,Z1100,Z1100⟩,(R Z1734 u33 33),(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2469,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z647,Z3240,Z647,Z647⟩,⟨Z1249,Z3832,Z1249,Z1249⟩,(R Z1894 u33 33)⟩,⟨⟨(R u65 Z225 65),(R u60 Z2648 60),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u16 Z792 16),Z3392,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u60 Z1413 60),Z2022⟩,⟨⟨Z316,Z2828,Z316,Z316⟩,⟨Z999,Z3542,Z999,Z999⟩,Z1573,(R u41 Z2181 41)⟩,⟨⟨Z500,(R u60 Z3068 60),Z500,Z500⟩,⟨Z1124,Z3683,Z1124,Z1124⟩,(R Z1763 u97 97),Z2343⟩⟩,⟨⟨⟨Z150,(R u113 Z2511 113),Z150,Z150⟩,⟨Z696,Z3298,Z696,Z696⟩,⟨(R u25 Z1292 25),Z3860,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1941⟩,⟨⟨Z257,(R u113 Z2724 113),Z257,Z257⟩,⟨Z902,Z3439,Z902,Z902⟩,(R u25 Z1454 25),Z2065⟩,⟨⟨Z335,(R (R (R Z2866 u24 24) u40 40) u64 64),Z335,Z335⟩,⟨Z1036,Z3596,Z1036,Z1036⟩,Z1596,Z2221⟩,⟨⟨(R Z538 u9 9),(R Z3131 u57 57),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1167,Z3729,Z1167,Z1167⟩,Z1798,Z2374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z589,(R Z3179 u64 64),Z589,Z589⟩,⟨Z1193,Z3765,Z1193,Z1193⟩,(R Z1841 u40 40)⟩,⟨⟨Z177,(R u49 Z2586 49),Z177,Z177⟩,⟨Z762,Z3326,Z762,Z762⟩,⟨(R u25 Z1355 25),Z3881,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1977⟩,⟨⟨Z284,Z2787,Z284,Z284⟩,⟨Z943,Z3496,Z943,Z943⟩,Z1512,(R u41 Z2090 41)⟩,⟨⟨Z385,Z2990,Z385,Z385⟩,⟨Z1071,Z3639,Z1071,Z1071⟩,(R (R Z1658 u80 80) u94 94),Z2260⟩⟩,⟨⟨⟨Z87,Z2428,Z87,Z87⟩,⟨Z618,Z3225,Z618,Z618⟩,⟨Z1237,Z3801,Z1237,Z1237⟩,Z1871⟩,⟨⟨Z193,(R u60 Z2636 60),Z193,Z193⟩,⟨(R u16 Z780 16),Z3355,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u60 Z1401 60),Z3909,(R u60 Z1401 60),(R u60 Z1401 60)⟩,Z2010⟩,⟨⟨Z300,Z2807,Z300,Z300⟩,⟨Z979,Z3524,Z979,Z979⟩,Z1558,(R u105 Z2147 105)⟩,⟨⟨Z475,Z3042,Z475,Z475⟩,⟨Z1104,Z3665,Z1104,Z1104⟩,Z1750,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2478,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3251,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨(R u25 Z1256 25),Z3847,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1901⟩,⟨⟨(R u65 Z232 65),(R u49 Z2686 49),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u16 Z796 16),Z3397,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1426,Z2026⟩,⟨⟨Z320,Z2832,Z320,Z320⟩,⟨(R Z1011 u24 24),Z3557,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1581,(R u41 Z2185 41)⟩,⟨⟨Z504,(R (R u60 Z3075 60) u64 64),Z504,Z504⟩,⟨(R (R Z1143 u94 94) u118 118),Z3697,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1772,Z2347⟩⟩,⟨⟨⟨Z154,(R u49 Z2524 49),Z154,Z154⟩,⟨Z715,Z3305,Z715,Z715⟩,⟨(R u25 Z1297 25),Z3864,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1946 u40 40)⟩,⟨⟨Z261,Z2736,Z261,Z261⟩,⟨Z921,Z3449,Z921,Z921⟩,(R u25 Z1465 25),Z2069⟩,⟨⟨Z342,Z2886,Z342,Z342⟩,⟨(R Z1040 u116 116),Z3603,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1601,(R u60 Z2231 60)⟩,⟨⟨Z547,Z3146,Z547,Z547⟩,⟨(R Z1171 u24 24),Z3738,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1808,(R Z2378 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2404,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z599,(R Z3184 u64 64),Z599,Z599⟩,⟨Z1198,Z3773,Z1198,Z1198⟩,Z1851⟩,⟨⟨Z181,(R u49 Z2590 49),Z181,Z181⟩,⟨Z766,Z3332,Z766,Z766⟩,⟨(R u89 Z1369 89),Z3885,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1993⟩,⟨⟨Z288,Z2792,Z288,Z288⟩,⟨Z953,Z3503,Z953,Z953⟩,Z1516,Z2117⟩,⟨⟨Z392,(R (R Z2994 u121 121) u124 124),Z392,Z392⟩,⟨Z1083,Z3645,Z1083,Z1083⟩,Z1725,(R Z2270 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2435,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z634,Z3229,Z634,Z634⟩,⟨Z1241,Z3821,Z1241,Z1241⟩,Z1879⟩,⟨⟨(R u1 Z201 1),Z2640,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u16 Z784 16),Z3370,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1405,Z3916,Z1405,Z1405⟩,Z2014⟩,⟨⟨Z305,Z2817,Z305,Z305⟩,⟨(R Z984 u81 81),Z3530,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1562,(R u105 Z2151 105)⟩,⟨⟨(R Z481 u9 9),(R u60 Z3054 60),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1114,Z3671,Z1114,Z1114⟩,Z1754,Z2332⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2486 u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z679,Z3259,Z679,Z679⟩,⟨(R u89 Z1272 89),Z3852,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨(R u65 Z239 65),(R u49 Z2693 49),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z883,Z3418,Z883,Z883⟩,Z1434,Z2057⟩,⟨⟨Z326,Z2836,Z326,Z326⟩,⟨(R Z1015 u24 24),Z3566,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1585,(R u105 Z2199 105)⟩,⟨⟨Z512,Z3105,Z512,Z512⟩,⟨(R (R Z1147 u94 94) u118 118),Z3704,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1782,Z2366⟩⟩,⟨⟨⟨Z158,(R u49 Z2530 49),Z158,Z158⟩,⟨(R (R Z721 u80 80) u94 94),(R Z3312 u124 124),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u89 Z1317 89),Z3868,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1950 u40 40)⟩,⟨⟨Z265,Z2743,Z265,Z265⟩,⟨Z925,Z3465,Z925,Z925⟩,(R u89 Z1486 89),Z2073⟩,⟨⟨Z346,(R Z2890 u118 118),Z346,Z346⟩,⟨Z1045,Z3613,Z1045,Z1045⟩,(R u16 Z1612 16),(R u60 Z2235 60)⟩,⟨⟨(R Z562 u73 73),(R (R Z3157 u109 109) u121 121),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1177,Z3753,Z1177,Z1177⟩,(R Z1817 u97 97),Z2384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700462 ok700462)
