import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255266859) (lf 57349) (lf 57349)) (node (lf 48929945329673) (lf 3178813) (lf 48929945329673) (lf 48929945329673)) (lf 93696104730989123407757334) (lf 61029271330887)) (node (node (lf 40134925950981) (lf 2039929) (lf 40134925950981) (lf 40134925950981)) (node (lf 121506572230797) (lf 3408225) (lf 121506572230797) (lf 121506572230797)) (lf 12819325099) (lf 16577650839)) (node (node (lf 80999653353768227677749252) (lf 14093884494345342271550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628003282983) (lf 3539327) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 53332555816989)) (node (node (lf 149534722342924) (lf 3522841) (lf 149534722342924) (lf 149534722342924)) (lf 11611185293) (lf 113812943986823) (lf 140202833862815))) (node (node (node (lf 4630683653) (lf 138554170245292) (lf 4630683653) (lf 4630683653)) (node (lf 828746454143238280) (lf 3211591) (lf 828746454143238280) (lf 828746454143238280)) (lf 31339772715033) (lf 745559)) (node (node (lf 110511187370117) (lf 2056315) (lf 110511187370117) (lf 110511187370117)) (node (lf 52228882915343) (lf 3359079) (lf 52228882915343) (lf 52228882915343)) (lf 68723839311925) (lf 53332287234073)) (node (node (lf 112710479093893) (lf 3293443) (lf 112710479093893) (lf 112710479093893)) (lf 1035927981128999046) (lf 9371810785588751548574) (lf 139103322218715)) (node (node (lf 46732801155093) (lf 3473695) (lf 46732801155093) (lf 46732801155093)) (lf 11142328850567594852366) (lf 119310502125705) (lf 1585320401457348696))) (node (node (node (lf 2617319431) (lf 68727329169461) (lf 2617319431) (lf 2617319431)) (node (lf 50031738707979) (lf 3391821) (lf 50031738707979) (lf 50031738707979)) (lf 136902151184567) (lf 102762974726248130400518164)) (node (node (lf 2885804043) (lf 1135045110511911098) (lf 2885804043) (lf 2885804043)) (node (lf 105014031999119) (lf 3211639) (lf 105014031999119) (lf 105014031999119)) (lf 106115557138589) (lf 136904298930329)) (node (node (lf 25840603750411) (lf 3522823) (lf 25840603750411) (lf 25840603750411)) (lf 1400875) (lf 12953567416) (lf 9298167940976811278492)) (node (node (lf 954862087250813060) (lf 3506473) (lf 954862087250813060) (lf 954862087250813060)) (lf 12483739828) (lf 12175328519692063694858) (lf 1925351))) (node (node (node (lf 11208417415) (lf 69826975162455) (lf 11208417415) (lf 11208417415)) (node (lf 33537051025429) (lf 3342675) (lf 33537051025429) (lf 33537051025429)) (lf 1531963) (lf 6376054855)) (node (node (lf 15944059559947) (lf 139104664395965) (lf 15944059559947) (lf 15944059559947)) (node (lf 29140078338053) (lf 3277179) (lf 29140078338053) (lf 29140078338053)) (lf 35738356211759) (lf 8255135771)) (node (node (lf 113811198713999) (lf 3195157) (lf 113811198713999) (lf 113811198713999)) (lf 129204361715851) (lf 116561655931012) (lf 69825364418639)) (node (node (lf 87421443301511) (lf 3506479) (lf 87421443301511) (lf 87421443301511)) (lf 12685058197) (lf 1495237412451287052) (lf 16577781927)))) (node (node (node (node (lf 1106053) (lf 1925323) (lf 1106053) (lf 1106053)) (node (lf 10330573028832560988180) (lf 3408193) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16577405111) (lf 12322920480632667160590)) (node (node (lf 40134926082057) (lf 1693419988264583224) (lf 40134926082057) (lf 40134926082057)) (node (lf 121508719730837) (lf 3514795) (lf 121508719730837) (lf 121508719730837)) (lf 16845856939) (lf 66526963769431)) (node (node (lf 86321394720907) (lf 140204511772862) (lf 86321394720907) (lf 86321394720907)) (node (lf 30239724199943) (lf 1294366) (lf 30239724199943) (lf 30239724199943)) (lf 106115691307167) (lf 53332555767885)) (node (node (lf 79724123619464) (lf 3277083) (lf 79724123619464) (lf 79724123619464)) (lf 34637770743847) (lf 1035945575865442438) (lf 140202699579599))) (node (node (node (lf 10000343173) (lf 69826438291535) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850667656) (lf 3375433) (lf 972878684850667656) (lf 972878684850667656)) (lf 35737953542169) (lf 1794263)) (node (node (lf 110512261243017) (lf 68727732002875) (lf 110512261243017) (lf 110512261243017)) (node (lf 52231030431759) (lf 3539303) (lf 52231030431759) (lf 52231030431759)) (lf 33538661785629) (lf 136904298930391)) (node (node (lf 7527046286980775231620) (lf 3391749) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 31338833174537) (lf 1581121) (lf 123709890928845)) (node (node (lf 10182836931263069331460) (lf 3227941) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 104465350082726) (lf 972888033719779464) (lf 193520556818520))) (node (node (node (lf 4764852231) (lf 139104933028053) (lf 4764852231) (lf 4764852231)) (node (lf 10404369013426366930954) (lf 3539277) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 106115288703129) (lf 14564368533)) (node (node (lf 5033517067) (lf 68727732084797) (lf 5033517067) (lf 5033517067)) (node (lf 855771350710796430) (lf 3342711) (lf 855771350710796430) (lf 855771350710796430)) (lf 103915996946589) (lf 9150562459341049888920)) (node (node (lf 43432789794823) (lf 3522827) (lf 43432789794823) (lf 43432789794823)) (lf 32438613270539) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 30238650343447) (lf 3309867) (lf 30238650343447) (lf 30238650343447)) (lf 3825639445) (lf 129207314800843) (lf 6778560549))) (node (node (node (lf 1122313) (lf 13798732086666477617206) (lf 1122313) (lf 1122313)) (node (lf 51129237020685) (lf 3473751) (lf 51129237020685) (lf 51129237020685)) (lf 8254890043) (lf 5839052823)) (node (node (lf 42333143932939) (lf 69827243729007) (lf 42333143932939) (lf 42333143932939)) (node (lf 10773348927599102173188) (lf 3391869) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 69823350956079) (lf 16846135515)) (node (node (lf 96217938911367) (lf 3326229) (lf 96217938911367) (lf 96217938911367)) (lf 33538124898341) (lf 56630151028807) (lf 105785658228184424664186958)) (node (node (lf 118207768879239) (lf 3227955) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424645268) (lf 13758980293) (lf 1892521)))) (node (node (node (node (lf 1089541) (lf 15772246187) (lf 1089541) (lf 1089541)) (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (lf 12282290327) (lf 122609439662223)) (node (node (lf 92918464454791) (lf 1693419988130136120) (lf 92918464454791) (lf 92918464454791)) (node (lf 990895282651873428) (lf 3228003) (lf 990895282651873428) (lf 990895282651873428)) (lf 35738222026797) (lf 66526426882073)) (node (node (lf 112710479093899) (lf 3162371) (lf 112710479093899) (lf 112710479093899)) (node (lf 10847144912192706764806) (lf 1572928) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140200551866543) (lf 53332555702301)) (node (node (lf 9731948680) (lf 3391773) (lf 9731948680) (lf 9731948680)) (lf 61027123585067) (lf 48933166964745) (lf 9371954918371161194702))) (node (node (node (lf 11074117765) (lf 2007157) (lf 11074117765) (lf 11074117765)) (node (lf 32437673631771) (lf 3490121) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119897) (lf 7852466261)) (node (node (lf 7379454317793767399558) (lf 69827243499579) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10551960982613777399822) (lf 3285391) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 95507501207548606221221916) (lf 136903762043033)) (node (node (lf 25839664226315) (lf 3482023) (lf 25839664226315) (lf 25839664226315)) (lf 1333088032240467976) (lf 1441187619047702584) (lf 139103322218653)) (node (node (lf 10182981059645553156100) (lf 3211559) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 855780147877691534) (lf 43435877294091) (lf 123709958095064))) (node (node (node (lf 79187223900077411688054791) (lf 136355885252788) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 120407194837147) (lf 3457359) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 14295802005)) (node (node (lf 11476770955) (lf 14020088513050675216444) (lf 11476770955) (lf 11476770955)) (node (lf 999903581552427150) (lf 3449251) (lf 999903581552427150) (lf 999903581552427150)) (lf 9298023808194401697948) (lf 6241869899)) (node (node (lf 87420906365067) (lf 3244303) (lf 87420906365067) (lf 87420906365067)) (lf 10994736881380184383498) (lf 55530236715013) (lf 69825498701911)) (node (node (lf 47832447000599) (lf 3440941) (lf 47832447000599) (lf 47832447000599)) (lf 3557072917) (lf 1053962173398212746) (lf 7449927719))) (node (node (node (lf 22541666164743) (lf 140204444672215) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478164998020038606868) (lf 3244381) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 3959775259) (lf 14564384967)) (node (node (lf 42332338626565) (lf 69827243532351) (lf 42332338626565) (lf 42332338626565)) (node (lf 99517145063557) (lf 3506557) (lf 99517145063557) (lf 99517145063557)) (lf 69823216705567) (lf 14967070875)) (node (node (lf 6420178585566483398790) (lf 3277079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11068316684945203691532) (lf 56629748359175) (lf 123710025195727)) (node (node (lf 963870386419851398) (lf 3359031) (lf 963870386419851398) (lf 963870386419851398)) (lf 3825655831) (lf 990904631520952460) (lf 2039977)))) (node (node (node (node (lf 4630585349) (lf 2072781) (lf 4630585349) (lf 4630585349)) (node (lf 119309428007063) (lf 3260741) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 122059683872910)) (node (node (lf 84122371432581) (lf 16712130745) (lf 84122371432581) (lf 84122371432581)) (node (lf 17044242358287) (lf 3391845) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860077) (lf 66526426865737)) (node (node (lf 95118293082253) (lf 3227907) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005338443943) (lf 1835104) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 68725718556701)) (node (node (lf 29139004497941) (lf 3522845) (lf 29139004497941) (lf 29139004497941)) (lf 61026049777679) (lf 1477220814650114056) (lf 9371954918370892693662))) (node (node (node (lf 7231862348606289805445) (lf 66528306045013) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50031738724379) (lf 3260747) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 6241820693)) (node (node (lf 1812045835) (lf 140204713140459) (lf 1812045835) (lf 1812045835)) (node (lf 122606218076311) (lf 3277173) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472891) (lf 119311307448473)) (node (node (lf 43431850270727) (lf 3358983) (lf 43431850270727) (lf 43431850270727)) (lf 12416524455) (lf 106115691421881) (lf 139103053652125)) (node (node (lf 99516071190661) (lf 3375401) (lf 99516071190661) (lf 99516071190661)) (lf 168229171806260) (lf 58829979639883) (lf 843877))) (node (node (node (lf 13355786375) (lf 69827109511255) (lf 13355786375) (lf 13355786375)) (node (lf 981886983818403978) (lf 3195219) (lf 981886983818403978) (lf 981886983818403978)) (lf 9150449853405433594024) (lf 6376071255)) (node (node (lf 13624270987) (lf 139105067245789) (lf 13624270987) (lf 13624270987)) (node (lf 55528357437477) (lf 3162491) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 8255168603)) (node (node (lf 96216999387271) (lf 3457297) (lf 96216999387271) (lf 96216999387271)) (lf 129204361732267) (lf 11953940565911115702276) (lf 69825498701855)) (node (node (lf 10256632915856673923078) (lf 3359023) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 12416622757) (lf 51132458688525) (lf 2023655))) (node (node (node (lf 22541129293829) (lf 140204310323383) (lf 22541129293829) (lf 22541129293829)) (node (lf 86322065875085) (lf 3244383) (lf 86322065875085) (lf 86322065875085)) (lf 12819341499) (lf 16577716439)) (node (node (lf 24740957888517) (lf 14093884496544902529118) (lf 24740957888517) (lf 24740957888517)) (node (lf 98967590576260) (lf 3408255) (lf 98967590576260) (lf 98967590576260)) (lf 69823216607263) (lf 9224371956933029609626)) (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (lf 11068316684945203691532) (lf 12027736550504451858438) (lf 140202833862871)) (node (node (lf 48929945346069) (lf 3211577) (lf 48929945346069) (lf 48929945346069)) (lf 7986470967) (lf 43435743043599) (lf 1925227))))) (node (node (node (node (node (lf 90117) (lf 7181262891) (lf 90117) (lf 90117)) (node (lf 48932092846101) (lf 3211583) (lf 48932092846101) (lf 48932092846101)) (lf 12819308727) (lf 61029271330831)) (node (node (lf 22541666230281) (lf 66528440393785) (lf 22541666230281) (lf 22541666230281)) (node (lf 121508719730843) (lf 3440993) (lf 121508719730843) (lf 121508719730843)) (lf 12819325083) (lf 9076798002144061472918)) (node (node (lf 81000833945388945089052676) (lf 140204578889951) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239321546759) (lf 1179664) (lf 30239321546759) (lf 30239321546759)) (lf 106115691372719) (lf 68725718605901)) (node (node (lf 149534722342920) (lf 3162395) (lf 149534722342920) (lf 149534722342920)) (lf 12684992653) (lf 127008023109831) (lf 140202699612367))) (node (node (node (lf 4630814725) (lf 69826438324303) (lf 4630814725) (lf 4630814725)) (node (lf 972861642219094152) (lf 3260743) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136297) (lf 185823505596500)) (node (node (lf 92919001391241) (lf 69827377979499) (lf 92919001391241) (lf 92919001391241)) (node (lf 52231030431771) (lf 3424615) (lf 52231030431771) (lf 52231030431771)) (lf 35738221912093) (lf 66526963769369)) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1035927981531652230) (lf 9371810785588751483038) (lf 123709890977949)) (node (node (lf 29139004465157) (lf 3490079) (lf 29139004465157) (lf 29139004465157)) (lf 11142328850567594819598) (lf 13490512009) (lf 1585320401457348696))) (node (node (node (lf 4764803079) (lf 13724936103172250435636) (lf 4764803079) (lf 4764803079)) (node (lf 10404224882845128286218) (lf 3440973) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 101717107875993) (lf 14832836821)) (node (node (lf 5033287691) (lf 1144052309766652090) (lf 5033287691) (lf 5033287691)) (node (lf 122606218043535) (lf 3252619) (lf 122606218043535) (lf 122606218043535)) (lf 139101174472885) (lf 136903761928345)) (node (node (lf 43432789794827) (lf 3178761) (lf 43432789794827) (lf 43432789794827)) (lf 32438747504683) (lf 12953551032) (lf 9298154428528259072156)) (node (node (lf 954862087519248516) (lf 3522857) (lf 954862087519248516) (lf 954862087519248516)) (lf 1482805) (lf 120410416455883) (lf 1917158))) (node (node (node (lf 13355901063) (lf 69826975162423) (lf 13355901063) (lf 13355901063)) (node (lf 51129237069845) (lf 3391829) (lf 51129237069845) (lf 51129237069845)) (lf 4228358203) (lf 7986733143)) (node (node (lf 24740152582155) (lf 16980353213) (lf 24740152582155) (lf 24740152582155)) (node (lf 55528894341157) (lf 3309947) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 104576584825608357357895706)) (node (node (lf 96217938911371) (lf 3227925) (lf 96217938911371) (lf 96217938911371)) (lf 1053944578930204810) (lf 116561924366468) (lf 52232641437727)) (node (node (lf 100615985504407) (lf 3522863) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 1495245658989871116) (lf 15503777959)))) (node (node (node (node (lf 1138821) (lf 1925291) (lf 1138821) (lf 1138821)) (node (lf 10330573028832560988168) (lf 3440961) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12819292327) (lf 12322920488879339945998)) (node (node (lf 79790579942186610048679940) (lf 13872496543863466033208) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 121508719730829) (lf 3539297) (lf 121508719730829) (lf 121508719730829)) (lf 16845856923) (lf 53332287348761)) (node (node (lf 95117487743115) (lf 1148555360443547838) (lf 95117487743115) (lf 95117487743115)) (node (lf 56628540137479) (lf 1376296) (lf 56628540137479) (lf 56628540137479)) (lf 140200686117039) (lf 68725987057749)) (node (node (lf 79724123619464) (lf 3293467) (lf 79724123619464) (lf 79724123619464)) (lf 25841409253391) (lf 1646665) (lf 122609976598687))) (node (node (node (lf 11074084997) (lf 69826438291503) (lf 11074084997) (lf 11074084997)) (node (lf 972878684850651272) (lf 3408201) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524816023605) (lf 14631485652)) (node (node (lf 7379382255801213173892) (lf 68727731871803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551816850382935736334) (lf 3359083) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 68723570810925) (lf 123709622509721)) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 31338833158153) (lf 35738356260921) (lf 139103322218709)) (node (node (lf 10182981046451145187332) (lf 3260709) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 96218677297294) (lf 1663051) (lf 193520556802136))) (node (node (node (lf 2617434119) (lf 139104933028021) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426501148682) (lf 3359055) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 136902151184565) (lf 14832804037)) (node (node (lf 80396297311661228071944203) (lf 68727731888189) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 999886538786652302) (lf 3375481) (lf 999886538786652302) (lf 999886538786652302)) (lf 139100905971869) (lf 9150593986187708924056)) (node (node (lf 43433863536647) (lf 3178765) (lf 43433863536647) (lf 43433863536647)) (lf 58827831877675) (lf 42336097181701) (lf 69825498701915)) (node (node (lf 47830836387863) (lf 3326251) (lf 47830836387863) (lf 47830836387863)) (lf 4094074917) (lf 120410416439435) (lf 1603345245796859940))) (node (node (node (lf 13745036271623) (lf 13798705064517816729654) (lf 13745036271623) (lf 13745036271623)) (node (lf 51131384569877) (lf 3539287) (lf 51131384569877) (lf 51131384569877)) (lf 4228341803) (lf 7986667543)) (node (node (lf 42334217674763) (lf 69827243728959) (lf 42334217674763) (lf 42334217674763)) (node (lf 10773348927599370608644) (lf 3416479) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 69823350956063) (lf 14832853147)) (node (node (lf 113810124955783) (lf 3162391) (lf 113810124955783) (lf 113810124955783)) (lf 24741897609229) (lf 43435608825863) (lf 105784551419033653416149022)) (node (node (lf 118209782161559) (lf 3277107) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 14832738507) (lf 16711999657)))) (node (node (node (node (lf 872488965) (lf 2072811) (lf 872488965) (lf 872488965)) (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (lf 16577388711) (lf 122059683872966)) (node (node (lf 110510650499207) (lf 136905775554777) (lf 110510650499207) (lf 110510650499207)) (node (lf 990895282651873420) (lf 3260771) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738222026781) (lf 53332287332425)) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 10847144912193109417990) (lf 1638472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 9731932296) (lf 3440925) (lf 9731932296) (lf 9731932296)) (lf 61026049810447) (lf 48933166948361) (lf 8265145767599913156766))) (node (node (node (lf 13221601413) (lf 68727597867109) (lf 13221601413) (lf 13221601413)) (node (lf 50029859676187) (lf 3539273) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 5973385237)) (node (node (lf 7379454317793767399556) (lf 13946306041455445884986) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10551960982613777367054) (lf 3482023) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 95509714816837451367415836) (lf 123709622493385)) (node (node (lf 43431850270731) (lf 3514795) (lf 43431850270731) (lf 43431850270731)) (lf 1333096278779019272) (lf 175926223028284) (lf 139103053717709)) (node (node (lf 86321931657349) (lf 3260711) (lf 86321931657349) (lf 86321931657349)) (lf 450613) (lf 58829979623499) (lf 15101313244))) (node (node (node (lf 9597689991) (lf 138554908508340) (lf 9597689991) (lf 9597689991)) (node (lf 120407060603019) (lf 3490127) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184553) (lf 16443416725)) (node (node (lf 13624254603) (lf 1711436586065559612) (lf 13624254603) (lf 13624254603)) (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 8255152219)) (node (node (lf 96216999387275) (lf 3375377) (lf 96216999387275) (lf 96216999387275)) (lf 10994736881380318601226) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 30238650327047) (lf 3457325) (lf 30238650327047) (lf 30238650327047)) (lf 7852171301) (lf 1679437) (lf 7986798663))) (node (node (node (lf 40133852209159) (lf 140204444672183) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164998020038606860) (lf 3277149) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8254873643) (lf 16577667287)) (node (node (lf 24740957921293) (lf 69826975227967) (lf 24740957921293) (lf 24740957921293)) (node (lf 98967590600869) (lf 3539325) (lf 98967590600869) (lf 98967590600869)) (lf 34638307647519) (lf 16846119115)) (node (node (lf 7600770206283894702214) (lf 3293463) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1351112876580225060) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 1253401) (lf 3424567) (lf 1253401) (lf 1253401)) (lf 7986421815) (lf 1695823) (lf 1646761)))) (node (node (node (node (lf 1409392645) (lf 2072749) (lf 1409392645) (lf 1409392645)) (node (lf 101715094446217) (lf 3293509) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558569) (lf 122059683840142)) (node (node (lf 92918464454789) (lf 136905775325369) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696870935) (lf 3457381) (lf 34636696870935) (lf 34636696870935)) (lf 68723570860061) (lf 48933972287513)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 2031736) (lf 127005875364007) (lf 127005875364007)) (lf 140200551768223) (lf 68725718491165)) (node (node (lf 46731190542357) (lf 3359007) (lf 46731190542357) (lf 46731190542357)) (lf 11142112669538808283150) (lf 1477229061188665352) (lf 9371950412022486253726))) (node (node (node (lf 1105927) (lf 66528306044981) (lf 1105927) (lf 1105927)) (node (lf 32437673615371) (lf 3293515) (lf 32437673615371) (lf 32437673615371)) (lf 94300641405253634983526424) (lf 7852433477)) (node (node (lf 2885787659) (lf 140204713140443) (lf 2885787659) (lf 2885787659)) (node (lf 105014032031887) (lf 3309941) (lf 105014032031887) (lf 105014032031887)) (lf 103916399599773) (lf 136903762026649)) (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (lf 11342766217) (lf 106115624304824) (lf 9298167940976811344076)) (node (node (lf 117108257235077) (lf 3408169) (lf 117108257235077) (lf 117108257235077)) (lf 1499317) (lf 50033081278475) (lf 876645))) (node (node (node (lf 10134610055) (lf 69827109511223) (lf 10134610055) (lf 10134610055)) (node (lf 981886983952621706) (lf 3227987) (lf 981886983952621706) (lf 981886983952621706)) (lf 9150418326558640242840) (lf 7986683991)) (node (node (lf 11476885643) (lf 16980599005) (lf 11476885643) (lf 11476885643)) (node (lf 29139809902597) (lf 3187075) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244527) (lf 6376087579)) (node (node (lf 113809185431687) (lf 3490065) (lf 113809185431687) (lf 113809185431687)) (lf 102815948431499) (lf 117111478853765) (lf 69825364451407)) (node (node (lf 10256777044239291973655) (lf 3408175) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 12416622741) (lf 51132458639373) (lf 1892551))) (node (node (node (lf 40133315338245) (lf 140204310192311) (lf 40133315338245) (lf 40133315338245)) (node (lf 103914386186389) (lf 3277151) (lf 103914386186389) (lf 103914386186389)) (lf 12685107371) (lf 14967038103)) (node (node (lf 42333143932933) (lf 14093884496544902529086) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 3441023) (lf 1368103) (lf 1368103)) (lf 96114251522628260181950494) (lf 1810525)) (node (node (lf 1224988445433233416) (lf 3424537) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1351112876580175884) (lf 12027736550504854511622) (lf 123710025162911)) (node (node (lf 31337759301641) (lf 3359035) (lf 31337759301641) (lf 31337759301641)) (lf 3691307031) (lf 61029271330891) (lf 8255299691))))) (node (node (node (node (node (lf 90119) (lf 13355992209000575352874) (lf 90119) (lf 90119)) (node (lf 10330428896601853558792) (lf 3350935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416639143) (lf 12322920488879339946054)) (node (node (lf 40133852274697) (lf 66528305946681) (lf 40133852274697) (lf 40133852274697)) (node (lf 103914386137229) (lf 3473761) (lf 103914386137229) (lf 103914386137229)) (lf 16845889723) (lf 1777753)) (node (node (lf 81000834017446539126980612) (lf 140204578693311) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56628540153895) (lf 1245208) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 51133398229021)) (node (node (lf 149534722326536) (lf 3195163) (lf 149534722326536) (lf 149534722326536)) (lf 846771849111306380) (lf 127007486173319) (lf 122610245034143))) (node (node (node (lf 78582687194285503361908741) (lf 69826438324271) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 972878684850667668) (lf 3293511) (lf 972878684850667668) (lf 972878684850667668)) (lf 66524279136281) (lf 1761493)) (node (node (lf 110511187435657) (lf 69827377979483) (lf 110511187435657) (lf 110511187435657)) (node (lf 52228882882575) (lf 3457383) (lf 52228882882575) (lf 52228882882575)) (lf 68723839311917) (lf 66526426767385)) (node (node (lf 7527046280383705464964) (lf 3326211) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1384489) (lf 9371810785588483047582) (lf 121510733389981)) (node (node (lf 46731190509573) (lf 3522847) (lf 46731190509573) (lf 46731190509573)) (lf 105015105904783) (lf 13490495625) (lf 1585320401457348696))) (node (node (node (lf 1543626759) (lf 13724918087123332661300) (lf 1543626759) (lf 1543626759)) (node (lf 10404368998033204142090) (lf 3457357) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 136901614297241) (lf 14564368581)) (node (node (lf 2885902347) (lf 2072701) (lf 2885902347) (lf 2885902347)) (node (lf 122608365592727) (lf 3277175) (lf 122608365592727) (lf 122608365592727)) (lf 106115557073053) (lf 9150593986187843240136)) (node (node (lf 43433863536651) (lf 3293449) (lf 43433863536651) (lf 43433863536651)) (lf 25841543503883) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 129206509478091) (lf 7852564549))) (node (node (node (lf 13356032135) (lf 69826975031351) (lf 13356032135) (lf 13356032135)) (node (lf 33537051025421) (lf 3359063) (lf 33537051025421) (lf 33537051025421)) (lf 4094124075) (lf 6376054807)) (node (node (lf 42332338626571) (lf 1139548161054572732) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528357404677) (lf 3342715) (lf 55528357404677) (lf 55528357404677)) (lf 69823350956087) (lf 14967087323)) (node (node (lf 113810124955787) (lf 3277077) (lf 113810124955787) (lf 113810124955787)) (lf 1053944579064422538) (lf 1630279) (lf 69825364418591)) (node (node (lf 118208171548823) (lf 3162419) (lf 118208171548823) (lf 118208171548823)) (lf 12148056213) (lf 12249052438445024641036) (lf 2040039)))) (node (node (node (node (lf 1138823) (lf 16846250187) (lf 1138823) (lf 1138823)) (node (lf 10330573028832560971784) (lf 3473729) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12819292311) (lf 12322920488879339913230)) (node (node (lf 79791760605869319544422404) (lf 13872496543863466033208) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846763051944411276) (lf 3162467) (lf 846763051944411276) (lf 846763051944411276)) (lf 9224227824150619963546) (lf 66526426882121)) (node (node (lf 112709673787531) (lf 140204511576254) (lf 112709673787531) (lf 112709673787531)) (node (lf 10846928735012546469894) (lf 1409068) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200686117023) (lf 53332555767837)) (node (node (lf 79724123619464) (lf 3326235) (lf 79724123619464) (lf 79724123619464)) (lf 61026049810471) (lf 48933166964805) (lf 140202699579551))) (node (node (node (lf 13221568645) (lf 61029808201775) (lf 13221568645) (lf 13221568645)) (node (lf 1269787) (lf 3424585) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 1744981)) (node (node (lf 7379454313395251101828) (lf 69827243630683) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960965571011592206) (lf 3391851) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 68723570810909) (lf 136903762043081)) (node (node (lf 1171471) (lf 3424517) (lf 1171471) (lf 1171471)) (lf 10920724715757726105608) (lf 1441187619047702584) (lf 123709890928797)) (node (node (lf 10182981059645553180693) (lf 3309861) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 104465350082702) (lf 50033081294923) (lf 123710025212121))) (node (node (node (lf 4764917767) (lf 139104664330421) (lf 4764917767) (lf 4764917767)) (node (lf 87421711769739) (lf 3408207) (lf 87421711769739) (lf 87421711769739)) (lf 101716973658265) (lf 16443482325)) (node (node (lf 9597722763) (lf 1711436586065756252) (lf 9597722763) (lf 9597722763)) (node (lf 999903581552459926) (lf 3408249) (lf 999903581552459926) (lf 999903581552459926)) (lf 139100905906333) (lf 1794139)) (node (node (lf 43433863667727) (lf 3244301) (lf 43433863667727) (lf 43433863667727)) (lf 58826892337163) (lf 55531042054213) (lf 53332690034719)) (node (node (lf 30238247673863) (lf 3375405) (lf 30238247673863) (lf 30238247673863)) (lf 4094074901) (lf 129206509461643) (lf 1892455))) (node (node (node (lf 22541129293831) (lf 13798732086115580952630) (lf 22541129293831) (lf 22541129293831)) (node (lf 10478020865789331144716) (lf 3391835) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4228341787) (lf 103367511432038939215052822)) (node (node (lf 15944059559941) (lf 69827243663455) (lf 15944059559941) (lf 15944059559941)) (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 34638576082975) (lf 14967070923)) (node (node (lf 113811198697607) (lf 3211543) (lf 113811198697607) (lf 113811198697607)) (lf 33538124898317) (lf 56630687899719) (lf 105785658228184424664186910)) (node (node (lf 118209782210711) (lf 3309875) (lf 118209782210711) (lf 118209782210711)) (lf 4228325431) (lf 13758980237) (lf 15503794345)))) (node (node (node (node (lf 1409359877) (lf 1925325) (lf 1409359877) (lf 1409359877)) (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (lf 16577388695) (lf 999912930287337614)) (node (node (lf 92919001325703) (lf 136905775554745) (lf 92919001325703) (lf 92919001325703)) (node (lf 990895282651824268) (lf 3309923) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723839311931) (lf 66526963769429)) (node (node (lf 95117487743109) (lf 3195139) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617059377319) (lf 1671244) (lf 100617059377319) (lf 100617059377319)) (lf 105015642808479) (lf 68725718556749)) (node (node (lf 1220629) (lf 3473693) (lf 1220629) (lf 1220629)) (lf 34637770711055) (lf 1477229061188665412) (lf 9371954918371161194654))) (node (node (node (lf 11074183301) (lf 68727597867093) (lf 11074183301) (lf 11074183301)) (node (lf 32437539397643) (lf 3162443) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023593) (lf 6241820741)) (node (node (lf 1138699) (lf 13946297033705294348346) (lf 1138699) (lf 1138699)) (node (lf 86441664369572064459407374) (lf 3178869) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115557187757) (lf 136904298930389)) (node (node (lf 17043571204103) (lf 3522821) (lf 17043571204103) (lf 17043571204103)) (lf 1333096278779002888) (lf 175926223028280) (lf 121510330736797)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (lf 483381) (lf 50032947060747) (lf 15101313240))) (node (node (node (lf 10134560903) (lf 2023543) (lf 10134560903) (lf 10134560903)) (node (lf 102815008776331) (lf 3539279) (lf 102815008776331) (lf 102815008776331)) (lf 136902151184537) (lf 9003002018649834291348)) (node (node (lf 10403045515) (lf 14020088513050675216444) (lf 10403045515) (lf 10403045515)) (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 6241869851)) (node (node (lf 113809185431691) (lf 3408145) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 55530505150469) (lf 69825498701903)) (node (node (lf 47830836371463) (lf 3506477) (lf 47830836371463) (lf 47830836371463)) (lf 7852171285) (lf 51132458688581) (lf 6912794663))) (node (node (node (lf 40134925950983) (lf 136905775308983) (lf 40134925950983) (lf 40134925950983)) (node (lf 85837127663780156267462668) (lf 3342685) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8254873627) (lf 14564384919)) (node (node (lf 42333143965709) (lf 69826975096895) (lf 42333143965709) (lf 42333143965709)) (node (lf 94569275629700) (lf 3359103) (lf 94569275629700) (lf 94569275629700)) (lf 69823216672815) (lf 14698504347)) (node (node (lf 7600842263877932630150) (lf 3326231) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1351104630041640972) (lf 56630151012359) (lf 123710025195679)) (node (node (lf 13745439023113) (lf 3473719) (lf 13745439023113) (lf 13745439023113)) (lf 4228309031) (lf 52232104534087) (lf 16711753897)))) (node (node (node (node (lf 4630618117) (lf 1679533) (lf 4630618117) (lf 4630618117)) (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558553) (lf 712789)) (node (node (lf 110510650499205) (lf 16711884985) (lf 110510650499205) (lf 110510650499205)) (node (lf 52228882915351) (lf 3506533) (lf 52228882915351) (lf 52228882915351)) (lf 35738221977645) (lf 66526426865689)) (node (node (lf 112711552868493) (lf 3260675) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005338427527) (lf 2064508) (lf 127005338427527) (lf 127005338427527)) (lf 7084410014100092207262) (lf 105180088500219139439820828)) (node (node (lf 29138736029701) (lf 3408159) (lf 29138736029701) (lf 29138736029701)) (lf 11142328850567594852390) (lf 1477229061188648968) (lf 1843297))) (node (node (node (lf 1006706695) (lf 68727329300565) (lf 1006706695) (lf 1006706695)) (node (lf 50029859659787) (lf 3342667) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719529) (lf 5704818709)) (node (node (lf 5033271307) (lf 140204713140411) (lf 5033271307) (lf 5033271307)) (node (lf 122606218076303) (lf 3342709) (lf 122606218076303) (lf 122606218076303)) (lf 139100906021021) (lf 136904298930377)) (node (node (lf 43432789811215) (lf 3424519) (lf 43432789811215) (lf 43432789811215)) (lf 12416524425) (lf 106115624304824) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3424553) (lf 117110136316053) (lf 117110136316053)) (lf 1532085) (lf 58829979607051) (lf 876647))) (node (node (node (lf 11208351879) (lf 66528440279127) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3277139) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 5973401623)) (node (node (lf 7453250302387237781643) (lf 16980598973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 8255135819)) (node (node (lf 96217938927759) (lf 3522833) (lf 96217938927759) (lf 96217938927759)) (lf 102816082649227) (lf 117111747289221) (lf 52232909873183)) (node (node (lf 10256777044238889312262) (lf 3440943) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 16443187381) (lf 1495245658989871172) (lf 1892519))) (node (node (node (lf 22541666164741) (lf 1117028512710705334) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506572230805) (lf 3318163) (lf 121506572230805) (lf 121506572230805)) (lf 12685107355) (lf 16577650887)) (node (node (lf 42334217674757) (lf 14093884496544902398014) (lf 42334217674757) (lf 42334217674757)) (node (lf 30239724216359) (lf 3473791) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405487) (lf 53332555817037)) (node (node (lf 1224988445433233416) (lf 3473689) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12684992683) (lf 118211393167559) (lf 140202833862863)) (node (node (lf 48932092846103) (lf 3391803) (lf 48932092846103) (lf 48932092846103)) (lf 7986405415) (lf 52232104534031) (lf 7449960491))))) (node (node (node (node (node (lf 141837671120900) (lf 2056427) (lf 141837671120900) (lf 141837671120900)) (node (lf 10330573011789929414664) (lf 3375425) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12416639127) (lf 12322848423038629232654)) (node (node (lf 40134926016521) (lf 1693419988264583256) (lf 40134926016521) (lf 40134926016521)) (node (lf 121506572181645) (lf 3490145) (lf 121506572181645) (lf 121506572181645)) (lf 12550758555) (lf 53332287348809)) (node (node (lf 81000834017453136196747268) (lf 140204511772894) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 56627600613383) (lf 1277980) (lf 56627600613383) (lf 56627600613383)) (lf 140200686117047) (lf 68725718605853)) (node (node (lf 79724190736521) (lf 3244315) (lf 79724190736521) (lf 79724190736521)) (lf 1433647) (lf 1035945575462789254) (lf 140202699612319))) (node (node (node (lf 9463472261) (lf 61030076637231) (lf 9463472261) (lf 9463472261)) (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 1794261)) (node (node (lf 110512261177481) (lf 69827377979451) (lf 110512261177481) (lf 110512261177481)) (node (lf 52231030431767) (lf 3506535) (lf 52231030431767) (lf 52231030431767)) (lf 68723839311901) (lf 123709622509769)) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 31338833174565) (lf 9371806279240076607646) (lf 139103053766813)) (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (lf 105015105872015) (lf 14564270217) (lf 193520556818524))) (node (node (node (lf 2617368583) (lf 13724936101521842143284) (lf 2617368583) (lf 2617368583)) (node (lf 10404369013426501156891) (lf 3490125) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288703145) (lf 16443449557)) (node (node (lf 5033385995) (lf 68727732084829) (lf 5033385995) (lf 5033385995)) (node (lf 122608365592719) (lf 3309943) (lf 122608365592719) (lf 122608365592719)) (lf 139101174472861) (lf 8265118743802991411352)) (node (node (lf 25840603750407) (lf 3391755) (lf 25840603750407) (lf 25840603750407)) (lf 58827026571307) (lf 46734412161093) (lf 1826911)) (node (node (lf 17044108140551) (lf 3260715) (lf 17044108140551) (lf 17044108140551)) (lf 3825639461) (lf 113813212455051) (lf 7852564517))) (node (node (node (lf 7305658333200028598407) (lf 65427854778423) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33537050976269) (lf 3424599) (lf 33537050976269) (lf 33537050976269)) (lf 4094124059) (lf 7986667591)) (node (node (lf 24740957888523) (lf 2089087) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528894275589) (lf 3375485) (lf 55528894275589) (lf 55528894275589)) (lf 35738356146207) (lf 14832853195)) (node (node (lf 113811198697611) (lf 3293461) (lf 113811198697611) (lf 113811198697611)) (lf 1417261) (lf 47834058006599) (lf 69825364353055)) (node (node (lf 100615582834823) (lf 3195187) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 1495245658989821964) (lf 1892553)))) (node (node (node (node (lf 9262121092) (lf 16846250155) (lf 9262121092) (lf 9262121092)) (node (lf 84122774184073) (lf 3506497) (lf 84122774184073) (lf 84122774184073)) (lf 16577454263) (lf 122609439694991)) (node (node (lf 84122371432583) (lf 1693419988264353848) (lf 84122371432583) (lf 84122371432583)) (node (lf 990878240020267148) (lf 3195235) (lf 990878240020267148) (lf 990878240020267148)) (lf 1548349) (lf 48934106505241)) (node (node (lf 95118293049483) (lf 140204243140798) (lf 95118293049483) (lf 95118293049483)) (node (lf 10847144912193109426215) (lf 1425454) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 105015911243935) (lf 68725987057741)) (node (node (lf 9731948684) (lf 3375389) (lf 9731948684) (lf 9731948684)) (lf 34637770743823) (lf 40136939708425) (lf 140202699514015))) (node (node (node (lf 10000375941) (lf 69826438094895) (lf 10000375941) (lf 10000375941)) (node (lf 17044376608779) (lf 3457353) (lf 17044376608779) (lf 17044376608779)) (lf 66524279119913) (lf 5973385285)) (node (node (lf 7379454317793297612932) (lf 69827243630651) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551960982613777399830) (lf 3457387) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 68723570745373) (lf 119311441666201)) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (lf 1333096278779019300) (lf 1441187619047702584) (lf 123709890863261)) (node (node (lf 10182981059645284720644) (lf 3326245) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 104465350049934) (lf 58829174317131) (lf 123709958095064))) (node (node (node (lf 4765048839) (lf 138555110105300) (lf 4765048839) (lf 4765048839)) (node (lf 102815008792731) (lf 3440975) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 14832803989)) (node (node (lf 10403029131) (lf 1711436586065756220) (lf 10403029131) (lf 10403029131)) (node (lf 999903581552459918) (lf 3424633) (lf 999903581552459918) (lf 999903581552459918)) (lf 9298023808194401697964) (lf 6376104027)) (node (node (lf 81605370723245044522893318) (lf 3211535) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 32438747488267) (lf 46734143692805) (lf 53332690001999)) (node (node (lf 47830433718279) (lf 3391789) (lf 47830433718279) (lf 47830433718279)) (lf 7852236853) (lf 1053962173263995018) (lf 7986864231))) (node (node (node (lf 40133315338247) (lf 140204444672231) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164980977407000588) (lf 3490139) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8254906427) (lf 14967054551)) (node (node (lf 24740152582149) (lf 69827243663423) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119098552453) (lf 3473789) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705583) (lf 16846151899)) (node (node (lf 113811198828687) (lf 3227927) (lf 113811198828687) (lf 113811198828687)) (lf 33538124849165) (lf 47833655336967) (lf 105785658223678075989245982)) (node (node (lf 963870386017198214) (lf 3326259) (lf 963870386017198214) (lf 963870386017198214)) (lf 3825655847) (lf 14832738445) (lf 2040009)))) (node (node (node (node (lf 2483101701) (lf 1925293) (lf 2483101701) (lf 2483101701)) (node (lf 119307280507017) (lf 3227973) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651826838) (lf 113813011087502)) (node (node (lf 110511187370119) (lf 16712130777) (lf 110511187370119) (lf 110511187370119)) (node (lf 1302559) (lf 3342691) (lf 1302559) (lf 1302559)) (lf 33539064438813) (lf 53332287332377)) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218610196615) (lf 1687630) (lf 96218610196615) (lf 96218610196615)) (lf 140200551833775) (lf 51132995575837)) (node (node (lf 15944596496389) (lf 3490077) (lf 15944596496389) (lf 15944596496389)) (lf 61027123585063) (lf 12101460469257547055112) (lf 9371954918371161129118))) (node (node (node (lf 13221666949) (lf 68727597867061) (lf 13221666949) (lf 13221666949)) (node (lf 50029725442059) (lf 3244363) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023577) (lf 7852499029)) (node (node (lf 1006739467) (lf 13946306040904549089338) (lf 1006739467) (lf 1006739467)) (node (lf 87421577519247) (lf 3228021) (lf 87421577519247) (lf 87421577519247)) (lf 106115557187741) (lf 123709622493337)) (node (node (lf 25839664226311) (lf 3547567) (lf 25839664226311) (lf 25839664226311)) (lf 11342766245) (lf 175926223011896) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3326247) (lf 117108525703317) (lf 117108525703317)) (lf 483383) (lf 58829040082955) (lf 15101296856))) (node (node (node (lf 11208302727) (lf 69827109511271) (lf 11208302727) (lf 11208302727)) (node (lf 120409073901723) (lf 3162451) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 1761367)) (node (node (lf 11476787339) (lf 1711436585662906428) (lf 11476787339) (lf 11476787339)) (node (lf 24741763391493) (lf 3539321) (lf 24741763391493) (lf 24741763391493)) (lf 9298023808193998979228) (lf 6376087627)) (node (node (lf 87420906365063) (lf 3440913) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 11953940565910847266820) (lf 53332689936415)) (node (node (lf 47832447049751) (lf 3522861) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 42336231399437) (lf 13208400242012120989734))) (node (node (node (lf 13745036271621) (lf 140204310323415) (lf 13745036271621) (lf 13745036271621)) (node (lf 10478164998020038557708) (lf 3211615) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 94905178124558541550600218) (lf 14967038151)) (node (node (lf 42334217707533) (lf 69826438225983) (lf 42334217707533) (lf 42334217707533)) (node (lf 98967322140804) (lf 3383707) (lf 98967322140804) (lf 98967322140804)) (lf 69823216672799) (lf 16846119067)) (node (node (lf 7600842271574514024582) (lf 3375385) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1351112876580225036) (lf 56630687883271) (lf 123710025162959)) (node (node (lf 31337759301653) (lf 3178809) (lf 31337759301653) (lf 31337759301653)) (lf 4228309015) (lf 61028197556295) (lf 136354878521512)))) (node (node (node (node (lf 2483200005) (lf 16980222125) (lf 2483200005) (lf 2483200005)) (node (lf 119309428007049) (lf 3162439) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023607) (lf 745557)) (node (node (lf 92919001325701) (lf 1121531563521802424) (lf 92919001325701) (lf 92919001325701)) (node (lf 34636696870927) (lf 3539301) (lf 34636696870927) (lf 34636696870927)) (lf 35738221977629) (lf 66526963769417)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531660455) (lf 2080894) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9371810785588751548590) (lf 123709890977997)) (node (node (lf 46730922074117) (lf 3440927) (lf 46730922074117) (lf 46730922074117)) (lf 11142328842320922066958) (lf 14564270279) (lf 53332690051161))) (node (node (node (lf 1543577607) (lf 68727329300533) (lf 1543577607) (lf 1543577607)) (node (lf 50031738740763) (lf 3375437) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719513) (lf 7852433429)) (node (node (lf 1812062219) (lf 140204578660539) (lf 1812062219) (lf 1812062219)) (node (lf 122608365592731) (lf 3162487) (lf 122608365592731) (lf 122608365592731)) (lf 106115557138605) (lf 123709622395033)) (node (node (lf 43433863553039) (lf 3457287) (lf 43433863553039) (lf 43433863553039)) (lf 828755251310133384) (lf 12953567420) (lf 9298167940976811344028)) (node (node (lf 117110136283269) (lf 3457321) (lf 117110136283269) (lf 117110136283269)) (lf 1532087) (lf 12175328519691929477130) (lf 194620672491620))) (node (node (node (lf 13355835527) (lf 66528440148023) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3293523) (lf 15944730714125) (lf 15944730714125)) (lf 9150449853405299277976) (lf 52232775720983)) (node (node (lf 1155085) (lf 139105067049149) (lf 1155085) (lf 1155085)) (node (lf 55528088969221) (lf 3244411) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956091) (lf 6107521051)) (node (node (lf 113810124972175) (lf 3178773) (lf 113810124972175) (lf 113810124972175)) (lf 129205167055019) (lf 112163609419908) (lf 69825364451359)) (node (node (lf 10256777044239291965446) (lf 3457327) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12685058213) (lf 12249052438445024641036) (lf 16577781959))) (node (node (node (lf 40133852209157) (lf 1144050110474928310) (lf 40133852209157) (lf 40133852209157)) (node (lf 103914386186381) (lf 3375457) (lf 103914386186381) (lf 103914386186381)) (lf 16845873339) (lf 14430036119)) (node (node (lf 42334217805837) (lf 14093884496544365527102) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841275035655) (lf 3506559) (lf 25841275035655) (lf 25841275035655)) (lf 106115691405471) (lf 68725987057755)) (node (node (lf 1224988445433233416) (lf 3490073) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11611234445) (lf 127007486189767) (lf 123710025097375)) (node (node (lf 31337759285257) (lf 3473723) (lf 31337759285257) (lf 31337759285257)) (lf 7986405399) (lf 61028197556239) (lf 8255266891))))))
set_option maxRecDepth 524288 in
private def p700489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b415182490f4a260c54089131256257c57481a918ab0f5446b4c4398862f4e1e483d50a622f4c46b4c41844a08ac02a81f0986b14cc504892b15d2234c46b8475178b1b845e24c33832a037c12f8b07045a0a3423c83c1078613645888b9f163a123c14786fb0172006c61a86250c521cec2e9810312962534489891b1306258c0d8861f0c7e092423a8c3311a130d60ca80df04be2c1c116828d08f20f041e184d916322c445cf8b1d091e0a3c37d80b9003630d4620862b0d9a310c626cc4d18a230f458d4c53950e24cc507853298a310dc3518531189f283c4998a870f55313614e81f703f2312e2988c498f4a311e5078c4595122a1a621c1a912be244c4c1824908ea30cc4694c41852e065406f825f160e08b4146847907820f0c26c8b9f163a123c14786fb0172006c31686430362257c48989111306001c01d81f1044a2c140e38c3d163610dc2988a0912562ba446984750dc2092261fcab3141930f65af87f10fde2c2c58984330d4214cc61dc20b1873282c61bcad112f530d60ca80df04be2c1c116828d08f20f042648b0d078613645cf8b1d1606123c14786fb0172006c5ec862b0d9a09144c1891312be06c431f88d718672ba44958c31941214ca5eccb19091e1bec58381950c5a1cd40d88b1512be244c4c18bd90486091423a86db11a62ba44958a09150214c410187a4985f305c58783af0752054c4058362985b1de44874c2b963630a635a8c20984f0ccc612c9371385308e49b8af2984321d45f84c1f887e07ac6084c1d960e1c8c396862b0cae131c58e84c50e5e130425b83c107d6123c37d8195081a100c2818507161e2c7c6088b05182a305c46988ff18372b9c60ccaf715e9305e4178b170eee1ed433888211012184a60ac8a70dc209244c3891b13d2296c1dc81a10c45304e35a8bf098231aac1124bf9832a2c1c116828f0df60a3424784c7163a130425b83c116322fe421f8540981f1a1434f822b181b02945894c0b95d62ba25fcc43f032a10342838225163e1a145fc4c0992962534489891b1306258c0d481ab076a301e30f8248980b1c8c396862b03da1dec1664c0392562ba45e34c01813a2c4a5ffc5050a812ff64858b1e96832d045744bfb882a21cc16682c90dca057c3c84bf9978e2ba45fbc92b15021e825fac7470eaa0b3c5f9c15f162d2fc644f864d10a52fbe28281e3087e0b341128bed8dca190c337862a97d7078c5f5808f02ae088c33782ca97d7078c5f3866f059a0b2c201815104422fa604c800e97cf078c1128223080602641648151001d2f9620c8435179608825f1c875088a1ac444f4be196062c244628529032a037c12f8b07045a0a34247828f0df602e400d81030202174c1b38bd91226257c0d481ab07860f241ea862d099e235c39d847f08f22ba4372892b059e28240ae8b0f0a5e2f7e2748bdd921a2c7a5ecc3670ba62c245828b19118a14a424786fb045a24444b58983000e090c122803b076e1184238847508da188436686db0dbe076c26788d30e760eec1eb83e315ce2ba457786250c860894115893b125624c40348099014a028c49c8a091502274c522800f16262c2c0a887a10bba0dcc297869f0b1a0c9c58d80510076227c3f2858710fe0c845ec82c50f1e2c5c0a58bdb875e2c3a5ecc2cf0a362c3c0a5861b8c362c5a5ebc4d905992f562748b0e97a72ba45758a0897a316745894bcf88060f025e6c419083608ac5e5c0a316152f262b58606978f234c46b88a7114a0f545e2c63f178709240d88bc193062efe56d895e977b13642758b0902ba0b425ddc4a70a652ee6204840312152ede29f854309fe141422583c0976b2ed43da87b30e421ad25dac7750ef61ad45d387b697671ed43d986eb0d692ec63be81610c352ebe1c28b0c975b1edc3da81910c2219dc372879a9757129429b4ba990de1f0a5cbc511172d2e8645d8ba0974f1cac390862a974b1df44864b8d89462e3417589e517472b6c4d34ba18ee624325cfc4cb097a0f025cec1c5032a07d45cdc22116092e6645c89088d6b1aa435a4b978a2e0f025cac4dd0a592e4e0cb819b1691094e129828e9723152c2a38b49800e2d243114b8f8f661edc33787730d6b1ad43154b8d893e124c1dc4b8b82b2054c0074b89825a05841588767162d2e1e1a7814107412e16041808517072c2c3f98b1296ff2dfc5854b8190261f0a5bfc7f116352d7e3f787f116bd2df6419889096f70ddc5bcc99516ef2acc4e94b7591ae2dce4488b7195d22bac5664b6f8a162c3a5b6c7a316d7179c5b4ca8116cf2bac5204b65932e2d8e5448af096c31fa43f38b5f961602245894819963a206458a4b5d902a2d6e3f387c296b32a543df4b5786860e82597c713165e18dc52b8b5595b62ad25a9c71f0c552d463e88310969f1f1c1bd4b4d800e248c4904b4b86860dc25a4ca5d168f2ac448e4b45920e2c7a5a1c43d088e0f025a0caeb15012cfe58e8b3d90262cee3f487c296732bac4c84b3793362cd657b8a7e9667224458d4b318d4e1acc3154b2f8e021c343114b2d89b62c3a595c7130f552ca635e86c116262c14044820c8c6f18dc423485189ba1d3411f82af056201140ee43e78ca60f9c428431996160c645874b278e921d3c3114b2581b21742591c6130c3603642e74b219122221c1f9886c808716742ca80430af5) (ReplayFast.packedGroup 6 0x18b4321873503562c544af80f712262c344c18c59048609140f1846d0db608943d38419151632265e18530990f188c0d886e107aa2342642c6810cf20b32641c403059932061dc81b108ea18fc4684c7f8f5631f60c18c7b950a31e6559895898ef060c63ac537187f30fc4ac4bb9803602e412f8c6316122c44435819501be2c1c116828d091e0a3c37d8b19160a2ee46268b15020e1c941b3862b03ca1ac4112841907ae14dc2678c6d941e11e449982cd150e1d1c3d34c4d81be0a3c1468bb9091e1bec58c85d301ee1cec58686e518b211140f182cd044a13643428bd598a61eaa5e1c93714212ee63218735162a03dc5868c59088a078c112486b84be2c1c0ca80df045a0a3443584b70982131c581828f163202e400d8bd517862ee4314873b0ba6040c4a58c091226244400381c707821bec6368b1b0d4631342a08419087a10245858071041625ec4978a830f4a1d1c3ac890f921e2c7a639c33318e325f4637cab3137d31b637d887508822fc43428541189b13642818507161e2c7c0a3875905662cdc3d24bf784922f040d44bb9832a2c1c116828d098e2c741478bc30c561ba437284b709820f0424786fb16322fdc5828c4d18da2c6c35185410f562ee45408c03163d31b66268c6b88821502626cb1d0df6100c283840f163e1d645e38ae912562a043d286850d462fe65f88b1a97ef2c1c0ca822d051e18ac37486e5051a12dc26083c1163210fc5fc8759163e141c485841510e6089411080a50d892f0e5838195045a0a3426384c1096e123c1478b190c5a2fdc62683c1163a1bec2a0844116361a8c3d58a8112562ba44698bc7114211d458f8bc30e8e2ee2626c62d16322c140d58bf912be1d343a98c339226295c3114bf7960e131c58e8643096e13041e0848f0df6065420684030a0e103c1128b1f17e22c143ac8bc716362ba43518bf697ab037c12f886b0172006c6318103032a2c1c116828d098e174c14784b709820f04584850517aa1cec37282cd080e2ffa5eac195160e08b414684c7163a0a3c25b84c107822c245f78b05091e1bec58c862d17aa2ffa5fdcbc716821e9a5eac505045a101c22082cd16361d1c3518bc30f4a11d45b1ca8716c6234a5d5cbfb17e121ae581819501be097c583822d051a123c14786fb163202e400d8b1117560eec1df83eb18662c7439b872711be2384315886b17aa13642758b1f10f62422606c89f0cde241a5eac195160e08b414786fb051a123c588886b189a195c0ca8b0503d62f8c58d8be50a62282c507892f12662b3c5438bd50356257c4898a570c461d343d286850d3e30341114bd58c66261631f889090d708b458481ed10d6136416682c90f1a05745ea8b1e90d706541168b0917d62c1432b83eb18d6260c4c289871226245c48d895f158227a452d886b07720f240d085310c46283c36d8bf392662a1c3d3486b832a08b45f58b0503da195c1da847503621a5c43582cd05921d1c3c5878d02ba1e9458b8b1f161e29fc417893b15ea23fa435c51910d62c7c3a3875517e60b2a635c195045a2c245f58b0503da195c1218245076a11c423a861f0db606c44af8913157e21ac16682c90f161e34096815d162e2c7c587882f0f4e0e8453f8c6995ee2762435c3eb0a32145458f8b0f0a66281c507893b12662bd454388fd11fe1e9441586a310d530ce588819501be097c583822d051a123c14786fb0172006c46284cf06ce04044a5894d1812318c489891b130627944b18c329847308c2984c6182aa317604d800e986730cc23682a304920ee43d386e107aa2a1c5b188d0986730cc1dc81b108ea1a5c31f88d116821eaa619c3b507920924298874d17b328443d3893715152eae588819501be097c583822d051a2e7c62c8c3307ae133c23c8bab17b1308e5088c2311a12eae0ca80df04be2c1c116828d173e31641eb84cf08c210645868b1d1622123c14786fb0172006c5e284e3175624ac57488d311ae1b841ea824917c30ee45e9c987158627a25d5ca0917552f162988bd3141224ac57488d3178a235a5ecc19501be097c583822d051a2e7c58e8b03051e02e400d8c6302062f842e981f317b2310e31286290e7530ce588819501be097c583822d051a2e7c58e848f051e1bec05c801b1866310c31286290e76174c081894b1226260c4f28c6318c211b4271824907721b841e483d518ba2342633cb13013a2e2a630c25f160e065406f822d051a0a3c37d80b9003631845834c63929a246c4b1894b1226260c1218245076a187c0d84c4384be2c1c0ca80df045a0a3458c8b9f163a2c0c247828f0df602e400d8c4303e62f64631846d0536138c1518c670c561b341248987123627a452d83b907aa068446b862315d21a2c5fb4c678df618b45e18c6516352f0e35187a5150224ac57488d311ae1b8441b8bc298cb2d7c3f787f116262c2c35084330f4a082c61b8a8298c70654583822d051e1bec1468c61891e2e7c58e8bd31869317e23a88d297b32c1c62c8b0d173e2c7424786fb045a2c2462b86e50c5618b45ec846d0486260c489895f03620f241ea88d718bb2ba44958c5b941214da62cc4c909760f0262bc2cd059e055c0f74bd9891e1bec5e98bd898872c640ca80df04be2c1c116828d173e2c74247828f0df602e400d8b0518122f8414b8c410d0a190c31586cd1886)) (q (ReplayFast.packedGroup 6 0xa3412181ff051e1cbc58a80f7161a316439687230c56195c3988b1d091e1bec6018b09178e2c4405c801b179e21ec6168b1b09b210dc5e24c0384862c440ff825f160e02e4116801b032a037c147828d0df61cc4397848f163a2c5407b8b0d18b2301426c8519163e300c2994bc784862c440ff825f160e02e4116801b032a037c582828f051a1bec39187310e5e1cb4247862b163a2c5432b80f7161a31640f58c11083210242018c05185a2c2458f84eb1789090e12f8b0703fe065406f822d051e1cc458e828d091e1bec58880b90036302461a8b1f178e2ba44958a09048613ac2994c2b886e30aa121c25f0172090a61ac25f160e07fc0ca80df045a0a3c3988b1d0e5a1c8c3158657051a123c37d80b900361de461a8bcf163610dc65f8bc509b2138c6168bf710aa235c5b8888a997f1a143da4bcf8d6a21c46708c2d07ae11e45e74c3584be2c1c0ff819501be08b4147872d0e4618ac3bc8731163a0a3424786fb0172006c5848243141224ac57488d711a60f544508c3509b232144854c03980628225e2c531141224ac5748cbf178933865f883e3113d337e57b899a99bb04b40c74c0984be2c1c0ff819501be08b414787310e5a1c8c315828d0df602e400d8b0518121aac08083670f6a2c742478b11032a1dec3bc867b16122c7c60884eb08320f5c5e28461099d336e49d895299b31ce458a80f7196132a61248ca90c450c565858315161d335e40b8b0c99ab1e8c53f8a83127624bc4cd897b19892f463f78bd098bf01b462f4cd385fe0e6a668c919000d333e0c18ccd987e14b2665c5010a0e0f025a8c3a116a20e6a599c7ef166532fe1db8cbe994f001c1248ca712312d765ae8b149993246401d800696bb2d745894c7d98fa1ea2663c4b709820f024c6c927131933160e482b307da082a259ca010965330e5618a5a9983073c1054cbf88ea2fdc4684cbd972e0ea265dc359167532e64cd82b2835706ac3a987a6996f292c57b8a28993f327c0d84cb58d421a8c64dcc9b162532ce21b843316fd308e2758c15184532c640d8b0c995f02241054cad8866317a655c933141e14d2345c68b049232a652d8ca79586261a64dc7ef1635325656d8ad8990f313c29a4c818f4e301e623853497f71fd45894b4193ca0ee2435c3b913ca27a4489891b12be261c60381b0853318fc3d58b4111ad07fe58c886b053207fa5fbc3d50c7e06c44af891313ca295c1dc823f0c450a6600d80b904be065406f8b07045a0a3c1468c95098a2c3425b84c1078203dc58a8bf71612123c37d8b1d160e1cd4392862b17f6195c1f58c9b16361a8c3d58a8115062a14495892f12622ba44bd8959053201ac003891112322474489891b123e257c4c38a5d190e187c31f8ca704910a660c181350532001c1058911123a0f24489891f12be27ac6404ca788ea234264dc6fb160e1cd4392862b17f6110461086850d5a1eac5898a85010a24c44ac818302762c3c281854097f7195c0ca8b05087e07ac110822500d219cc0d58a83150a24bc49889bd12b22c1421f8183026a04ec0038b0f1222140c489841712be0bec18a81a916160f441984bf784be2c1c0ca80df045a0a3c14684c5161a03dc58a87350e4a18ac25b84c10782325458e848f0df602e400d850503da0b343a3878d17f62c7a5f9c9650d2f2d1c00341ff84be2c1c0ca80df045a0a3c146886b091e2c64588869717ee1bec0ff4be19266268a14fc7890c2507fe5f987ab150e24cc50785370a6607fc14f8be097e7080c100853717c2283c1508bf297ef1a5c58c8b1104be2c1c0ca80df045a0a3c146848f0df602e400d8c9b162a1cd4392862b17ee195c5078933150e06aa652c4e303a60aca0d5c7ab0f4e18cc3a681ab1947188c4af8adb14ad326e34b8b191622097c583819501be08b4147828d10d6123c37d80b9003603dc5868c59160a06545fb8a0f12662a1c3d587a70d0a0a8464d8ca18446101c1154bf797ee14dc299861f047e0f241f681ab193f0ee44af8c9d95b6279264dc06917c12fde29b8533079211b45fb4c9995b6260a64bc0a91615317e3f88b0a97c3060c4ac8931141a2a1429982a30f4d2ee656e8a768d2f2c64588825f160e065406f822d051e0a344358c95163a2ee400d80b9091e1bec34b8c4f048714dc299841d085211b45f082428d2f1a5c1018537141224ac5748c5f076a0f5412188d1130e1b8448d8a5b0d15317e0d8895f1226260c62f82428d171a2c34b862298c730fc2994bb99772318a64ac4cd0e722c3407b8b14992710dc646c6a319171eac641ca871266283c29b4c6d91ce1e42631c01b0172097c6318b09162221ac0ca80df160e08b4146848f051e1bec58c8b051916323420c83d719062c54083872506ce18ac267853703ca31b2641c5d301ee1cec58686e518b2078c6414c8d963221ac6458b0504be2c240ca80df160e08b4146848f051e323458a87250c56079411282210cde01a416682cb09b204b4648c533191f30fc0c14c8d963221ac6458b051612065406f825f160e08b414786fb051a02e400d85d301ee1cec58686290d9a1b9462c824503c6260c4c3822504420b34489891b0d0a1b14034851512be24643d580a9161e06a40038a8316160f241e8892f05fe26f41964c8b960a2c240ca80df04be2c1c116828d091e0a3c37d80b90036) (q (ReplayFast.packedGroup 6 0xef42694b2d8fb6161a470cc09161904065888cb30201237e1ac8b0e8c2b185458b41ed966e0aba080c3c9003606a44b1891b129a257c48989e512222c0c5838b0516322c440f682970df61064121819501be2cb446f875909d6238431487250e4e1bac58a8b1d051a123c5d583bb077e0fac26783b906ce229c08080b701760ac423b899d15d627f25d5c2970486006c0ca8c4118b21a1458687a501d629fc003893b13360ac402282ae91c32c1c5828419032a23845d583bb0c862fc420a822491c30f2400d81a912c6246c4a6895f122627945818b050832065443a86b1044a08ac5e681e90d0202641dc88e1113d2cb65888b1b086a2c2c051819291bf2c7c5838b0503da0a5c20c8b191622065406f88df051a1bac59683bb10e62fc45d5c62b0d6207ac1124b2d8792006c0d48963123625344af891313ca2c0c5828419032a21d43588871044a08ac5e6889f03d202641dc88e1801e118405a83c10206212c2e98c4291bf2c7c1e4801b0352258c48d894d16062c1c58282970df610640ca88df0d9a1b9439386e9163a23841dd83bf10e6133c4858367081a040411080b515b3023c5f448e1891e22041e4801b0352259c4918abb12be244c56c8b0718b22c340d58c1f1501237e46f8737173e23845f1862a91bf237c31588750c8621cc67048df8d6221c46704875985e3102101cc1d160907b65818b0716121064588819501be080c0f6828d049a1bac6308b2d16351fd617d83a284bf055c00741f7812231720f6cb070df60f2458882430036065406f848f03da10dc21a841f18c22c140d48b0b0e4e2f944af80a3163a078c489818918b227940ae8b0d07722c3c26f88a7068630120f6cb070506239c20c8b191622037c58d825f03e607dc2198b0b03da189c31486e50e4e21d45d587f50d8d21d662b84790a3e0574165818900aa07ba0f6c283091e2c6458888df17ce1cdc470862b03da21d444f8c3d0cde2f5a5f3c3bf0776133c5d586430c5607b433782cd0596102c0a88157001e0bbc04d833e97570eec6108ce1081e2eaa46fc283091e2c445cf8c0f17ce338433a866f11be0b325f3cc850d0219e446fc4790a3e0574165425f96362c1c14188e70df60f2420c801b032a2c140d4895f12ce244c491891113ca295c55d88df0d9a1b9437387250e4e2c5458e8be703c60884165808f04bd2f9e5828b1b091e0f2458882430036065406f8c59161a03ac003803b17ce1a143618b130f562a04541892b125e2ba451688d70c7e211431187c50ade16525f3cbcd17ce137c1dc4be7883208ac5e680990772003c4538c0502a20d0406e48df983a237c315800d0c8619345f3889f0fb221fa101cb0716122c440ca80df04060a343758c6117d62c6a5f8c6430e6e2fc2630c419086e10d45828b0b17ca028c0f2822b185f190c3154beb832a0a343758419049a2cb646f8cad1609237e60e862b0c86089411581e117d1080e58f8b07161210645888283165a10dc0fb820316362fac28c887311be33843218c290c561b94374890a985314643c681ed0599237e39b872711be18ac3c6890a97d707cc141848f16322e7c5f58c0f0dca315c26c8c3c981f303c315873516292fae24786fb0f1a21c4670867517d60b32607c1f30df62c642e98c4318ca30f43a384d918ad2cb6583848f163e2c2437d83c908322c64588801b032a2c140d4895f12ce244c491891113ca2b6455d8b2d17ca10d460781e51616028c11586430c561b94374890d17d713645ea4b2d832a106458f8283160a2fac62c8b0d173e2c7424786fb07922c6c60e8b2d032a106458f8283160a2fac62c8b0d0e6a30a458a4c1f9256307a614cb050036037c0758007007621aa596c62b0d9a1b9460f892b141214cc26c83ed059e0ee40ae8b2c983f273c57488d311ae18fc42287bb0f8e22dc239837297d72fac0f18519044a0b3432187870c5530763588c1783ca0892602c8d308ee2b9c57b89fa90f715bc2cd486b831e064c12fc15117d1090e00d819501be08b405c825f160e07fc121828f051a1c8c397872d098a331c3158b15161a0fac32b80f7160630145848bf710d60654583822d051e1c8c398828d0982331c396862b18522c6c43d8b1f180a2c2460f8b05163a123c37d88d715ce2ba449d892b15ea25e40c7819300d2305c14d84f904162c3c3528c66982f0654583822d051e1c8c398828d0982331c396862b163a195c60f8b0507d621ec58f8c15180a2c2425b84c50e5e063c60b8b170ece307447f8541080a30ba60bc1610eee2c3c65f8c1704160a7447f4c298d6a1104610487b999621ec616486b845a2c1c0ca828d198e0fac1e4886b08da10641168b07032a0a3c1468cc7180a2c2439687230c56307c58284c10e6230a458d84391616150460e8507163e1d9c58b8193031e02446304c058a0a3012674cc591619339e3f287c299cb11fc23c890899c720543e14c3583060e84615cc6912a5308e3f48c09902e1f0a4bfcad5151225fa601c1cb0a62281c505893b125e266c4bd82b30cb2082a4c5ca7d13152f3e40e8b0c978f22844694bc5827a060a121cc0316122f1c1218b1103fe097c58380b9045a006c0ca80df051e0a3437d87230e621cbc396848f0c562c7458a865701ee2c342648c5907d62fdc5e28b1f184610646154bc584be2c1c0ca80df045a) (ReplayFast.packedGroup 6 0x24ec497899b145a0ac415587530e9a01343118be918b931661e481a912be244c52b89e512d62c145838419032a10d420d8b1b18b22c2409a818312a6255c49d892f133628b460f86330c7a2f4262ccc1d051e0a541288c590c56078c35d82248fdf1fbc5894cfb8f561ea431c86fd0ea633e665181b099ef0954246425f82a2097a67ac937134924960038927124933ce2b5859a99e3245c5104cef8a2a0f02676c3b90f7e27ac675cab1152533960af87850c312fc65f889d899c324c45174cd9816e14ac1554103962232cc0814b47800e2d1c4f543ad875a2c3a656c41503dd3276126828e990b028c0c44beb92122c7a59ec92114fa2a524a6c9631586253259bc243003609a41338c4917d62a0c319863d125e28b42ce410382062c4459b8b3d16152cde21a8b3698cf314c6244c6599ca2c7a630cab314a1317631e8596820704040818b188317057c0c54c57908a259c53e8aba98931e9c3d586590e9a27de3198bd6831305740c44103963a2c0c58889f70205307e5e683b893ef099c134801b13ee14cc14c8c1f16110a661e4846f13ca244c4af81af0c660a6260fc0df09ae2c12602ca8313f32b4451649f7879227e248dc1af12be244c4fb41ab8db2234a081cb11163a2c1458183c90832006c0ca80df160e06a44af8963051e0a54489891b091e279452b894d0fe62c2423785330036281c507893b1266266c543810303551fce23e824d04a22b6411582210fe307840f281e3001e18ac1e0864507be00e23f7c7f30fde2c2c21a8b1a8207090c00d870b0e1e1bfc0818c1f0c4511be1f684dd077104065888cb31622040423787f1189203cc07a8c04989b01bc09c818298933364583487190e22c7a3f8c7f104ba03cc5e78740987b1d544804c178b3a166c31e856b10a127e65048a0f125624cc5748a870f561e9c31981af12be244c32c89f794ae234c36c8622887710ec1dc8c9d13ed1fc658c8b1d064a2c1437d83c90832006c0ca8b070352257c48989e50fe2174c39a87250c56305c53f8a85150e24ec49889331336256450789f9083e0ee424a853309b2137426f8b09163e07943c682d1044204b4034818293f30f2400d81a912c6246c4a68961122e27e458284190486065458d843b183a0fc41f68b090a660aac252812f020d305e58281950f5606ac3428c1716113086037859b0092060a3f8c3c9003606a44af891312222c54072800716322a3437d87f118422c6a617c1e318b130863f487f30f862c4c3fc869f00de1eac541892f145a166c2ce85710a921efa237c10116222c2c2378c0f81e603d44354c05962a207c5864bf39832281a5eac18311b331ec3d3486b979e2c52428cbf3035d11be21a8b1b08362c1458c83c90832090c00d8195160e06a44af8913122227941dc846f0e6e1ce43938b150c560394358800700da307458484dd026a30140c180450e7b337c4a9446f8792106c00d81a912be244c4f283b916321bec58e873d0f5612545408a87125624cc5748a0f0a6611bc469473d8792106c00d81a912be244c4f283b9163a125458c8a5712d62c1c21a8b1b160a1bec20c81950c661cf439a87250c56195c31188ab11a62b9c49d899b10a23074584473d8c661a141e4841b003606a44af891313ca0ee458e8495163211844888b07086a2c6c58284190486065458a80e5000e2fac01d8b090456089462681e3049a1bac14183c1001e1cec01587338c9a0fa2080cb1119660402082c3b9124e27ba080c101162221ac0828b090df61cf436686e50dd21ccc584826707922c6400d8bd5083e2362022c2af056201140038911122a244c48b895f12da06bc30e81dc97ab2c2c58d8bfb17a91cf658181051616303c5858b1916122c14051825d0df60f2420c82430036065458a873d01d218943168643035e089c4af89611226245c488896b13ca295c4fc8007007607c41f5843b07722f344cd893b14fe1eac3d3874d0e892fee1e48be917f5307e3a980b705611d16319868917ad1d063a286270e81303e3f48ce2820b04145844be98c662f9e3438bd7994606ba46cc26711b1041608286e90dca106c13386fb07922c6439988d98a662364627494b95ee292a46cc2670a66281c49d899b0486006c31981af17d6257c00280b7122625ac32f473389b213ac5ee4105886a2c6c20d8b0504ce097437d83c908322c64121801b17ae1ccc315873d0cae1ac42e98c0511b2303c5f386330f4a29fc49d899b055e0ac405b8045020a001c4a58adb12212f9e00d81af12be244c4b589e514ae0ee45f38be8981f099c121801b01ce2fac29986331891236626c84eb163e21c444f88d9121130163a38759163e21c444f88d9120d2fae0d78beb12bd2fc657b8a068e67106c13383c90486006c3168733035e2c544af80e917d7244c488896b13ca295c00383b909ba2f345f3c99b12762f9a5e6c4dd179a2fa6428862297af099c12e86fb1632090c00d8b1d0e7e1d0431685d3035e257c4b18913123624444b589e514ae25341dc84dd17ae041400280b717ce24ec4cd82ab056219940ee4be7940e14ca32fc2ab0562197c0ee4bd789ba099c121801b01ce001c2998a07141224ec495899b15d2234c4558623179b1d4c0ea82ae83db1d6427581ed0f4d2eae58e8b3796361f945c0486b960a2c0c06f84d790d6023c0c944d389ae)))) (q (q (ReplayFast.packedGroup 6 0x2c4c31680690fee244e21c83670f9a206c58e84a70e3614dc5048a0b125624bc5208ae912f626f451688d7041a082c19a8333106620dc0cb8d5705d6012c4894909875224241aa88c09acb342c0c74ba390da0bac5d18abe9ac71adc3db41038c4e1894081879b1ac3239421f844916aa332c29f48e58a86150425f8cca844f239458e41039a9e1adc3138d5f058e0b1427f81030892089a6afc53f0a8210fc5aa4d5d93da29f452f4d5b894e356621a85369aaf159c32e859a9227341c4d385e3122603a46aac911000d2fc65f883a09aa7207440b87c30fce1f6c30b85cf1aa3002c00680ae987f30fc0bd4d4f801600340564cef961e143c6774d4d8a7e2c426a5c445089e0f026a4c17f1a2b24dc4ae45158a2a2c3a32aca290b2d169609f8c768abf0eac58740ab984602aa25dc6a5041a30e429a40ab81560af425d81b7181202c225dc0ab057a12ec68a86550b4a157a1d8c3b1161d157e68a80ab057a12ec32a802d103a157a25dc62716621adc05842bd8232063a055c0ab00a6003c013802909760a3c15e87b29a8f0bec42a8416897702ac029800f0052189c013828f052a12ec12d40ab821e02ac14786490f6d351615982b1038e329a6a1cac3123127be41988d68157207408780d5031e189c055891f96621eda055c00d0016345405586b7036e157c32a490b8f02242a39ec91f13dd02ce39e82b0816302cc00480b09a83077c69fc62312da34f656e8a589a77341c3058d1b104633aa59ec7bf167a001a5f9c53117e634c23d8c7470f6134e609e87671a5934de352859c98131f9c60449b79246165c490854b000d249e49389b69a6b0ee40ef8d3393ce2b744b64d3191fe240445188a51a5f216442b8cea9a5b05f44a9893b1496183430585691a57159c6834d2999560612693c4e70561349645188049a47159c34688911a43166c68fcce115a534763058cdb82fe336c5254d1b914a1c0c3714d1986260ee44d88add13cd345e50685369a2b191c3db4d13844a08ac02a8d11804e003a687c419086a10dc5858b050456027e04a809f001d34361128b049a170dfc1d54d098efe1ec2683c5ad0b5e33ae31187bf19d62972682c5450baa195441888d69a071e044864d018e8e1d9c5ee4cff894e14da67ecbc509d632ae655895a99f71f542cd4c91922a279c003834f077131ae255837a98cf0bf427a83a298bf2a4c48e83a107460d141a382ff0602001c3df82e5066931761a184ef074131661a283a0989324ac52085e2839b073417f8c2f884210025aac4b5097e0f024b5c84716aa25aa60fc6290c4a331c2618742983b16b42d88bfb9722179a5e7cbcd098612e41e08b4317fd2f362a1853f09fe2d0a59bc95312ae24ec4978a4b137a28b419a859b0b3a0b642b4856b0ace2e4431185b102662974305891f104627be54987be929f1414635494d95221efa3f8c77f162d18e62b3860c8a7b11241e0446f89fe093c1664227844a00a40db81bd015a00340298102844312e427f853c820709641e08505059104060c7819302a207da050c75909d60ac204bc0970142003a054c92312cd006e5888cb316222c640808103044e2c540548221003621aa0d4c5670b35006e58483c90486006c07980e30352257c489891112d6279452b800708de04d43f88639129a266c49d8953140e060c2998c5f09222c6c20f83b8929b11bc15583f1183d1fc61e4846f1892319c53f849112760ee44cd83f1055508865828419032a037c5e78c9d051e0a541158221049e09443f8481f93de188c4938a6081532c4458c81010206089c65980a88f3f247c32fc9eb07710a66003814f122a2b744a742698ab206c4083cbfb143102a60348b1516220f2400d8b050f3e2c2414c8b0b012a02a404f8b13001e02d4083826904ce319c1f68b36820f0f24121801b0352041c4af894d12260fc41f68911000e04d40c1873d05550a6603483c90486006c20d865f0532001407080b70352060c63e895f12a61d4c489893b12d627944cd81dd08de0aaa14cc06908362c541e4801b129a2c34083826904ce319c14c881f163925361e4801b01e606a44af891312222794003846f077204d42488c90820f006c083894d0351258e56189628cbf106c1e48243003618cc0d7895f122624444b589e514ae11bc1dc865f000e04d460e8bcc8cbf001405b865f183b1cf40c1479f960a065406f879f012a027c0078c9d179f2c1c0798bce8f3f2c44585843516361e7c5e74bfb923e25925f4c9f912ad1e7e58283c90832006c0ca80df01e6038c58381a9193a30744af828f052a244c1278251122218ac00386bb0076089400781e3005a0f041f18654844f2c6458881030202090c00d80df01ea039407b8be919662c3458383c90832065458281a912be244c48889e5000e30bc584846f026a1e7c036803f16160aac4cd893b14fe2c241e48cfb16122c141e48419032a1a1411381c50556266c49d8a7f18921bf43a28bfb163530be1108c2f05291e7e1e481a912be244c4f2846f026a060c4a98959127624c44cd8a85056233ec3cf8c4897d3040c07b8b0d01ea03940808b191622090c00d80df19662fa25a3cb4707712fa60348b070792065458281a912be244c48889e514ae001c01d8c59161602a404f8b13001e3274584846f026a317467d8c490dfa2fa262eca7f1506) (q (ReplayFast.packedGroup 6 0xb3c33d81ee9037206c40e8b1d162a24be38787a6902f0d5427e83a88fdb29fc541893b125e266c4bd82ad03fe081a3ccc08516261fb43e1479781061a8c63e45f98f2e18a43cc43af8f820c6c1d483af01ae0d8a29fc37706f60d0c1a382d505b233b229ec4350a69142e46c818489af10fc29e417182e22c22268c4d909ce117e1648b0888bb2bbc4988a450bcd0e5e4728b43096a140429f417195b2042c26b41038a860e5c2a040a3989232da04ec0a309a2304c0b8809d0157117c1dd845c813b189c05587291826205c04e87c30fb6300c58b87dd01462c146048b1302e22c6c352810316061cb45838b150c8618b403487b50a16009c0c385f9007602ba3bfc9371301027658f8c090146304c582810316062c4c055872d160e1ca458a86430c5a189c034881719ce1f0c58d87dd0d4a027458887b50efe009c0c380af1aa600ec2fc8b168eff304c055864302062c0c60480a3102e339c58d809d16221ed43a38b0516261a943968b070e522c54285818f0efe05845848b0f09f232e2609c33d09a3308c0558625174e190c31384d111ca150c2a087b5163e2d5425f84d90e8e140c2078505161e304c584879b19722c6a6b2c231045e2d1a65cc0a3160a302458986a5161610e4055872d160e18945d38b1d0df618b431380691aa6205c09680530f8602bc3e680111345244e0e5897689a32c2c0518b0518122c4c05587290c4e01a426888170f861f6c6018913162d2dce4198b7313dd300e3be8b2292271ca458a872d160e2c440b88b1b102e1f0c352862d122513465888b1f1abe027631280ab174e2c7458580a3160a10cc3968b07094e040c5818c0916261ca432186fb0c5a01a4352809d09a22c243da877f031e2c5c01380af1aee015c495cd65161d134627585311412282c495892f15d225ec56789ef1b0a223c42b822482472974311409d960a2c4c3528b07094e01a40968123013a2c242758531141624bc567888f10ae134204ec15f013a2c5a268c4eb180614c4504892b15d227bc112ca3111a5028e0818b0301561cb43128ba70c9e190c0518ad90132042c6c3818f025a2e2c06b8155161e2c245858b07163a189c31287b50e8e1e6c6b08b11094e139c0b88b1b09a235641128a07038a24ec65c44d1870a0f5c26883bf08b10e161c28d8d87b20bda165c2cb16110b361668b089abf2c6c0b8c81719cd040e08180ab0c861ed2081c06901561ca458a8c090e5a2c1c07a818512aa24ac0bc864f0c8636345888103163e357c3bf8c0902f2308c05881f31a9e2c242f98a4101561ca458a8b130e5a2c1c07a8625174e2c7437d862d0c4e205c2f185e719ce173c3fb854b16361f6c30b80530246003c0b8802b1b1e123c1c283a50a7d363e574899104ee09cc46b88d3046608bc41b88a3177f17040d78bbf1469357e31386251abe1e6c49180b0820702ac396817918121df461181030161363605580690e522c543968b070c4a2e9c58e84a718462c2c40b8ce7163610d46c04d8b89d62eea6c4c92b045a26441394d5f8c4e18943da879b1abe13fc1628505078211241124c97992e2c126c3c151031d36160e586910415360e26b8b08813b01a412f815d09ae02745878b0516261a946bb4d8181ea35fe63a81848247009c0668187024535f663181849af734540c24d798e0e08cc1394d77905e13a42988a0b125e28b46b38531141224ac57488d311ae20cc5f98761146135d607d80e9000d35ce4698bff948a2acc5774a31914622946754933926628c25e9c8850b390eae1dc8bd304950d661ac83aa9247245c4914bb989d223fa491cb551799245e21e8bfe872f14145aa430f827a05f44a98955127624ac49c899b1482178c2f385b10b5e15242a587bf1a0e2a3c54a87630ace245c4918d2d1362248400381d500a20acc1fa8397061d1db6311876d177229626b3c5690b35358e2a485e6923f10dc69440ab9846189c48f80aa9a17306469840ab9ac602c43db881d162a2c2c31386b516362c1421c86850f661d1c0558b070c5a01a4685877f0efa2c2458f8d53025a014c0b0881b015e2c3c58e87f7002213e438d87cd13471e7c15982b1039608cc11789778c46297455881c7123a001a3cfc4f91336268c49d893312ee2b2c5738aff041a082c448888f033207244198d31104a23a43df88d31526126c3cf4c9189f224544f38c91000e0ee411788a7093611da685cd6301621edc40e8b151626189c35a8b1b160a1a143d980ab160e18b40348b171ace142c0138187015e00ec02b85f90fed32de3068cb70b3531262b485671ad2341c6248a4c8bf3037c3a387cd1a16206c1c18b0f163a14fc38d84d91ad635c45848781163e20bc6988af515fa24ec4988a29147e29442cd85e30bf235a26b8c14d1ada166c2ce85671a0e178c51f893b13360ac46b7c233045e2e426b6ca29145624ec495899b14820acc2f181cb1a0d35ae2a48d370bce24265b38a2a8a172c4c5858b1b160a10e4058862d0c4e1894034818f00a602bc00587f70f821f343ee87d910362c7438d8d6b02ba1e6c28589089ad704b458b8747161e05dc3c082c7163e14fc417848f1ad615244198d3711ae302c5154d6b9ad2292c528893b12622b2c5738afd111e234c4758d309ad3182c695860c9acf02ac5838d63160a2c4458b8b0b0c4e1edc35a8b1b0d0a) (ReplayFast.packedGroup 6 0x2c7246ec8dd1639205640a8b149027204c58e411b960e2c5408d8b0285170a2c583437f86fe2c32142c285160d0e0e1c18b0c84ff09fc583438187022c32087cb0d021e2c1a085cb0d02162c0a143c287160d0a061408b0684f309e45834113960e044c5814109960e04245814111962a04445834721963a1c8458c484f99622c721f3c88107cd1b264628881109d0be6440858b03e61b2212ec36705f104ae1b3825d02f2174c0954b8b961e2e2c581412784ba0d9c2e98179024d21fe473887e8b0f162c2c345898be616225c0cb811639208646283670ba62082429c8c510a50bce192836705e5185e30b8b1697432c7458f8ba116310ea61d48b0e852b0a545834b238ba62c8c58b4ba596362ea458f48c1918a2302592c5f31649230e47388c297332c7c58b8ba51631096612e825891bf2c745cc8b1e85230a44583428d851a2c1a147c28f160d0a4e1498b0686bf0d7c587436386ce0d8a1c3c8df16190d5e5868357161d0d761ae8b0e86c30d84587435b86b62c321b2c38706c90ce619c8b0a86770cec5854317961e0c5c5854321864a0c8218ec31d161d0c8e1c3832286370c6c5874527870e0a5c4738526863f0c941c3831e90fb220443e41f1852e07c20f7c1f303dd135612e88c506ce13525cbcb1f172e2c3a269c8c50a5209741b384d288b7220419281f308b5116644083250a52116225acb0d096a2c421aacb0f06aa2c3225ccb1d09722c4245fc8bf163d095e12b8b088a0f2c442838b1e857f0afc5844511963e144458745218a52239c14b85208a7314e458843a5874a2c3a280cb110a022c7a1d3c3a7161d13f658784fd1621140e5888503161d148e1c3829711ce14a429142c5858a2c22160c2c116110aee15d8b08858f0b1c5844525870e0a5c47385290a49147e1c3852911ce147a28ec3870a520a5c28e451b963e2c2428d8b0e8a2b14545844513963e144c584450f9612143c587450d96222c242868b1e96df2c445b78b1e8a132c445848509161d14165888505161113fe58884ff1611184e3098b1697632c6458f8b03161e2ec458b455d8aba2c522adc55b16252e265818b89161d227e44f8b1a845708ac582422984522c122a0c5411621150e2a18b108a7714ec58840af83e6162c19280ae814f2c4c58180a71615061e0c38b028437086c5824217842e2c12052cb13160602945824c0198022c0a04ccb0301322c12636cc971625026e585809b160502465818091161502c619281f302f2162c05842f7864a0bda17ac32506ce0bd23fbc8810b160c943fb40ab864a14a444081f301552ca658c8b29163517362e68b168b9f174c2e745d18be617422f4c5e91629172e2e58b168bdb17b458a45c7962a171c58b40ad82f2162c19280ac82530d9c12e85d3025104961b385d302f204920b9c5f302f20a5c0b94175870e17cc0bc8174859f0b3c58442d185a22c220c8c1911605186630c8b168ac7174c2b141c384ba070a0e0c1f3038115862c585608d971e7444081f30b161b2a356cb130d5a2c6a354cb190d522c6a0f2cb0903ca2c121bec37d161913165888b0d098a2c1a264cb0709922c32266cb07161a133458e411f961a047c583411982322c1a08ecb1516060474586411596060454586479b8be6239c14b879a82ef0e1c2f9829702ed2eb658c88e7052e2eb4581418f831e2c0a0c6c18d1605064e0c98b02976f2c6c5848bb71621048658a8121160d043658a810d1605045e58a811716051ad658d86b5163117be2f78b148e731ce458345eb8bd62c52395cb190e562c7239bcb1d0e6e2c1a398cb07163a1cc458c4ba7963a2e9c58c471f962a1c7c58c4735962a1cd4583473f8f3a231412e873e8e4f2c743938b068e4b2c543928b068e5f2c54583872f16311cee462879d0ba61cea3a0c8c504ba1e742e987408f132c7c3c48b168eef2c5c3bb8b188ef32c7c3bc8b188f1b2c7c3c68b088ee72c7c3b98b188f5b1eb458c47938f3a0a5c2f987928bf317cc3ce88e7052e17e25dac79d0be631b23cac79d11ce0a5c3ca478596121e1458b478b96121e2c58b478f962e2c7c3c78b088f0f2c7c3c38b0885870b0c584478196322c7c3c08b088fe32c643f88b088ef72c243bd8b188eeb2c243ba8b188f6f1edc58c47af8f5e2c623dac7b516311d0e462825d0ba61d0a267c529118a0d9c267479196122c6c58e8bb516310b2616882c90de21e4208ccb0302322c326dfc8d711a620dc45383b89b7b1a8c21b87ab1b77223c6dcca83121b2b445674907921a103c4834739963a1ce458a4db78eb21ea26dac6b70d5618aa6d9c08701062c4c35fc6bf160936c604281849b5f22e44864da99b5206126d6c7b50f6e1ddc5d34dab87a206ba6d4c6bd0d822c4c0428b049b4f04f40c04da5827e317266dccdb0c19368e2258441078134f642c88570af2188c69e8a209b4311340da822a9b3f20d44198d2e9b3b2e9c3d94d9b8bd6184a6ccc83503361a746ca4d9793222bac4bc4d95841a25fc4484d938c4628c452e83070d2d364618082ff167924de49b89e29b1f13ac6bbc13d0ece0aca111c22316093576544895a9aa7234c46b8d11914e229465cc835106e207a609cd5d07712d4e0668d108e531ca45a94c03903a0184164497b8326045c12f8190927709cc13784ad0336207e40f83b892631a8c3d4481d8592))) (q (ReplayFast.packedGroup 6 0x160430d4d1390ae2402552cab3154a1f5a684c5e70a8e1e72681c99519ef2acc5224cef959e2b4457d4ce981be063260fcadd13ce0ee25adc56b163f077469983b89633283c62287a89613185c30c86771659239e59d833b06c2157a3cec5e70bc6152468345f39a9a150c27e8b428593239c2f9879d05922c22483c907163d2c165828db516312c766d98b1896372c746d78b1e962f2c646d48b1a96232c5c58e8dad16312c2e58d8da316212c1e5838b051b422c2a58acb191b3a2c72589cb151b362c5a586cb5b1625174e58885d3183d0c961928d8c813b2c3404e8b188fdb1e743f64bcf960a352c58d494f96362c244a78b1096072c445858b1d179e2c223d8c7b1163111be5838b1108de2c2215ecb07161a0af45814b3b96762c2a673cd5f1619242e6898b04903b2c7c58c890b161107ce0f9881d1611300e0f98c03161133966778b08961f33dc5844817961e2c4440b8b0c96ab2c445aa8b0c8f331e64585439796222c7c5858397161905c65818b0502e22c32491cb0d16222c244918b0a9037206c58648e5961a2c444728b1e98132c4c6048b0c875f2c2458c8d03163d0d9e5878367075d24ae586892b16050e16586832507090d665868359161d338e5848d871605040e5868b1102062c2248bcb111612245c5854bcd96222c245e68b0a812f2c4c04b8b0484432c4458e8221161125ee5848b1512f62c0a26bcb0509ae2c4204fcb05013e2c2a66ecb0d16222c7c6b08b0490eb2c645848d09162d1ca658a87291631162e192858b03e635420bcc3250b1605e46a747f3960a2c2458187f3160d0a5e582829710e932766738b1a83ef2c0c0fb8b0a95b32c0c56c8b048a532c2464e8b0682032c0c58581011611006e3ce8529003530a65848c29163d2cb62c58b2c99972c0c5848ce5162d331e5828d83160532b60f98cac990b2c145878b0b16063214584418b96062c240c58b1683132c0c58781891611080e58d82031611097e581825f16113106582829718810a7e58f829f162d32fe6718b14997b33745814bd197a22c6a599cb3316252fbe5848b0517de2c4265dcb0d161e32ec5854cb19622332c58f4ca1960e331c5884c2d963e30b458c4c97997e2c62611cb0b18462c32606cca116092fe658d8c0d163d2f8e58d8be3160923164628bf8988733a45834c11960a304458c4bbd961e2ef45814bf596062fd458441ff8f3a07fa5f2cb0f197a2c7a5e5c79d0ba623146214bb3960a2f9458148b9963a22e458f427b84f62c1a144c289160d09f613e8b0690ef21dc58f490392062c7a43cc879163d21be58f886f1635093e583824f1611094658382511611224e4498b1a912b225458d42b7856e2c2215cc2b9161121ce58d8873163d132e58384cb1639212e58d884b163921364268b1c89832c442608b0684b70a5c12d41bb83762c120d9cb0503662c1a0dbcb05036e2c1a0dacb07036a2c120dec1bd160906e60dc8b0483d707ac58241e1960a0784584420f841e2c120f1cb0503c62c22221cb0b08862c122bfcb130afe2c5a2c1c583162d21c64388b1a91772c7c45d8b1c920b241458f48bd963e22f458e4519963e14645844517963e145c587489b91362c6a21fcb11087e2c12228cb05162211445854445963611145824449960a1124588444d960a1134585444f9636113c582445796362c2c22b8b04842b0854582444b9636112c588444196361104588421184222c1210cc2191609115658d8b0508aa2c4244bc89716350cf619e8b0a8fd72c6c3f58b0a913b227458d489991322c6a5afcb5f16351f963f28b1a8fcf1f9c58944bf961a12fc58844c3963a130c5884b9f960e2e7c58e44c7963a2c1c2638b1085070a0c58344bd963a12f458344b7960e12dc58845a38b462c4a361cb1316361b0c5824337866e2c2a2d4c5a916250cfe19f8b0a85db2c2c1768b0c85df2c341778b0a85e30bc458544479616111c588443d962210f45854b4396162d0c5884ba9960a2f2c581445396362c2c2298b108fd31fa45854b3f967e2c2a0f3c1e7160907a60f48b048b0b161458b40939626024c5814095960a0254585408f960a023c581425584aa2c22126cb07049a2c22308c611162d054e58781531605056658781591605056e58b815b1605055658b8155160505b658b816d161d059e5878167162d054658181511611058e5878163161105a658781691611055e5818157161105ae58b816b161105965848165162d05765848b0f02ba2c0a396cb190e5a2c1a424cb1b10922c7235ccb130d722c1235dcb1b0d762c1235bcb050d6e2c623becb19163e1df458b457d962e15f458945c98b922c5a2e2cb170b8a2c52307c60f162d16065898581162d058658b8b0f02c22c0a0b7cb17161e05bc584415f962e2c0c0af8b088e472c643918b068b872c542e18b168f072c7c3c18b168ee32c5c3b88b1884a7094c58345f18be22c525c7cb1f16362e3c58c4b3196322ecc58d47b38f662c6210ec21d16091afe58986bf1631084e1098b04843f087c58246af960a1abc58946b1960a1ac458d46ab96321aac58246a796321a9c589488196262cc458c45a78b4e2c4a2d0c5a116251b0658d8b190d822c122cfc59f16251ace58c86b316251af65898b190d7a2c6a363c79d03e6162c36346c58f3a162c44086c491c7238c58e48db91b6) (q (ReplayFast.packedGroup 6 0x182c47f834503961b7c60a868b1a8a01f41064e69896e399c0c8818f1b42391602c861a8f2b1e5437286271c89399e0aa815b001e36840c980290519395625b8d4c8d8f286c3f28cbf0d5a1b1c72a887f081e150272ac6c7143621cc6eecca10a851b1e7268a1b1caa377450d86c71c9d399663d87aa9c9f150c4a78ca08d8f2eac7268a1b0fca32fc356870f0eb21e945408a8515d62acc2a18ae9145e123c46b8831113e326c64e8b5f0d8e20242cd86270aca1e5430985671c9d39363f28cbf14362eac22a85430a82123c2608ca109b232c41f5840f0a0a103442986850d861c3c3ac88d90f422a045428e6515d62acc06f8ae9145e064c0c788d300d22b642cd859d02aa159c6f785471c99214e44f8d0d036e214a732ca81151629fc5758a1315ee273c5208ae913c62bd42f388d711a620c4452889f0d862dfc29f837710560c041a28901074621840a38b9091b303dc46c8e349cc723647294e6184a20b3272fc7591c8d3976650853a97c71b9437882908d5b2eac356845517c6150a72dc1b51a192f8e31284c11942214c5f146ad8d5a2eac5e586251c8a2c2c2a18541098232842078e5790a6227a356cbab1796189435886ad1cad39664038b449caf39145858e558a8615042608cb09ca703dc0c24e519c6e1eaa356cbab0d5a19c433786b10d0a2f2c32b86250e1e391458585430a82123c65085050eb21ea45af8e4f95022a145758ab315d228bc4698c9d17a2166c40485470a92184c726c569146139161de84b71c8a120c6a64e4b8c5219bc724cb45121e12144604e47827631f2722c293052200bc0e04a1b8fca286a721c19903362112720cc490c1938fe26a853a9c77009c0944e3995022a145758ab3148228bc2cd8b9d8ad2159c6844a1b997e03fc50d8bab16fe326c64e8b5f0ff22e746aac2d5085a31ac665c335139e2bac4dd4b9d8d4203fc2578713173a1eac5408a8b15d6284c4c889cf14822ba44e1827304ee0ddc2f185e71bde065c1a183450dbe36441d58be788420cca5cec6a101fe12bc38987ab15022a2c5758a131322290457489c304e609dc2f38def11ae08c41178197033636444228333156a10845a0cadb1681286e50d8bab095e1c4c22a85430a82136423c84d507760f0c1f083e30fca32fc07f8b7f193632743fc880710122f9c44f86850d621aec3158ccb0a4e2d143a387830f4605345408a8b150a2bac5098ab31322273c4d28a2f04e609dc1bd82b3045e007c60b80691739332e26c850d199636a441787a115022a2c5758a13139e290457489e306f60ddc2f38def11ae0b5c1a285471b2221141d18ab50296330e56d8d5497cf115444b822b1a1a023c34081f11c75286e50d8dea964f14344874a1b81e62eac257871317ce38e44aa895915d62acc4c889cf148227d4542827304ee0dec1bb85e30bce1b7c0638199032e066c3e48347068607342ab86a10f462794125898713122b0c5588a5b14722c9c2e049e58eae1d4c4c1c5c10c46330c51b41cd942a286c56d8a7d151a24444f28a57130626b43df80070772188c12582e909e6219c0e64e399b62326a5f3cbab0e2612bc0798b7f1936021c0c2895515d626444e78a4104e609dc1bd85e30bce1b7c31e802105aa2f9c71c4e3d992a257a71dc87f0a1938e60798087030a25544ac895315d62acc57b8991139e2904542893904e609dc1bd83770bc6179c3d180c70c7a008416c82d5068e2f5c4288d910cc2199409b80509c6f35ec5454e35827606026ebc3a3068e375a719c22900523432718c1650c3138be36087b69c5b1dc4315430f827a02140be830f12aa18745758a411a11389e27f8e269c57131c2a14e298bc61e8c2d587470c25389e28283c09c47388c2f14e25917a2faa711cd071c430b6419a4e1f8396082a70ec5830f16184a70dc75909f204ec1584e1995122bfa70bca0b1c2b2b444de49df9566277a709c12d073218643a388fe9c23213c387886a9c1f1814706c5d50b2d382e30d86170dda173a704c55f17b612041b14e078dee096a702c10f023e003a5a9c05316a534fe69f81dc9c0723e4463888a9c031a0c3154dff86be0ea26fec055082d37ee40a8b3a9bf30ee445a89e915862b7a6fbc13d0c15304e15882b304c608c40e5820d0c4610b46094df5802a18cc4284df394fa26b26f8c433191537be3e288d69bdb129c38986a314231eac5458a13142235626f5c7e5197d2cbe35180890416083419a888f11220ffc335819b05b22cbc6a0874b0f4937a62d585e29bcf22944694de58f1e186a6f1c78f0c31378627485329bbf146c5ed4cc9958633226eec6a11935376e5408dd995d6273a6ebc3451b21375642b888e8b1319fc2c44dd38eea2c126e8c67b174d373e34287b69b9b07941664c8f991e14f26e5c959041a2acc4be41218242003a580c9371601256e4ad837b151227526e4c4d917d5371e26c84e71b8b1e3c4874dc3852a033c1484dc1849a0a42446c847111934ae2cb8d2b0bc136d609f81809b671cdc393862a9b5f04b41d64dad89b213a4275815d17b536a63a387550eb2057c30c4da38e8e1d5430d4da18212044c0074bb9905e2ee26cec3d707be0cfa6cdc4e70a6536363aa84e9180d361e2268d83836a2e6a603cc070f51358649b83a29abf09341674d5190de2e026a7cbaf0abe352e08a8b8a9a67) (ReplayFast.packedGroup 6 0x9cc0cc8197033608c41178233089632743fc88071012202c1818c9b16be2b0c51b8577046608bc58b8ddd11321d9c5b78d009bbb152416c85e706f231265248b319426275a58bc5c10bc62924509895d02fa23160b080658abe185c0328b08913315dc0cd88991c8223145098a331492178c2f385f70b361a3c6b7879d007620a45b78beb10e60c841d448c58aee066c4d2844109b22dbc1598829038e072c0fc8d6d1ade1672220c54107520eb4220889d80ba0c8244cca4d10a72bac4e783768d170ddc2f2cdd912a9112e1858577175612bc3f28cbf0e3609cc119822f046209dc0cd819703320d041818ac3138a112c3fc8c9c860724644f48a5b000e0ee4311803b038e0c0c1f5842106420ea426c8b6f0eca21941598401133e2b444f945779cde13f42818b0b1bb9112e38d8273046208bc1a9430b861637aa187c5f1051e00dc2b0430b8d160c3c18580df01ee03fc0c98e81031e2dfc64d8c9d0b16014c40481771d1a2f42187c68b17561154360830f08962edc2a0850d09fe13541f083e304061f94744444b88aa393a187c68b0d8211545d5830f1cde112c2a184790a4e1304206840f10a50c3e34586c1175611542a1854108f213541dd83e107c6149c6208871113d0736187813b095e1c6c041817b12aa25644a98aeb15662bdc4c889cf148227d449c827304ee39341bd83770d5a08bc119819703360b641a381cd1b22155c2f285c1146e2b0c548891914b61efc0038623038e15dc028430b918a0c2c5bf8bab095e1c6c345894f176e326c64e87e516be35543fc88091132150426c850d09fe13541f1889d0f661ed459885d3162e184c30c805f1d192c5e342882f162e3124096825f002239e457589db14560e841d1859d068a15246c84e79939e29041bd83770bce178c16c83450a8e36441d189d913c22bdc5448a2914a6166c2fa8e4098930b2c0c8805503dd2c5e41786b50d9a2c5c09f895512a630d45758af706860d144c889d904e6319c1d5489d8a8214343ba877b0d6a3a2244ccbb7129e12bc38d84191616227444c8539199611f43db87b518ca0b643a386e50fe220bc3a1862d189204b409f819108be01540f94c499892390465b8a4d14961a3c5758af7148226e473c4e9386020cca185c8c517560c2c7498c9b1d323a5c5bf4e99832606440668129001205da74bc58b1c76063c74ac05302ed3a4e74a80690d162eac462830b193612bc38d8b7f193a1f942c587f91012355471d818f025a056c0578e8d00223a4a74ac68b175623141858c9b095e1c6c0c98191019a04b40ad812900222dfc64e87e516be1fe44048d551d1a3a4e3db87b50e8e1dc43bb877d0c5619347448419161611847478e9185b2332e665837a9d1f3a3c57b898f137209cc199822f1b213a3e27c899b1d0e0acc41581c919d93a262a08e89113d3a3635a86a90ee23a2e59686129baf375c1d04e859d0e3a1457b89cc9d13103c43f4e879336276415883a1074608bc1a38d909d0b02241bb8347068a3644363c3a313b22bdc4dc833286170c2c64d830f895e1c6c0428db112aa255c5758ad11322273c52089bd04e609dc726837b06ee179c2f1822f046606640cb83470f92170451b8ac313d226a41dc82e908421b1a185c13b095e1c6c6d3895512b2254c5758ab315ee26444e78a4115d225f44d089f5127209cc13b8e4d06f60ddc2f3822f046606640cb819b068e1f240e68b5f0aae0c2c5618adf061e20b469c88b711a50c3e09d8d09061e1a3c3b18e83998a14fa185ca91123227a43df800707720c2c2b481c700a13a0673e86b50e4639fe3ba87b29cfb1edc3da872d0e4639ee3bd862a9cf30ccc1808d0886d320bc73c874713b2292c1d083a318ce39cc1808a490a7e284c1b489c3066939e63a389cd13aa2bdc5448a4b148e39ca462c68b16be2eac4628e7797a21ad473ac7230ee21eca5e8c7b70f6a1cb439187770c5523162258e6f09b2326c5bf882f118a2c2c44e846109fe1d9c5e889cd13aa2bdc544899b148e39d2462c44b105e39bc2a18e4f091e1304650814d0ece0fac20788c50d0a32dc2b485670a7e27344e789d515ee2bac5448a4b1456291c305859d0baa3422462c8c50f6d112e737850719623284225854297a3326c73784d916fe39dc5248a3f1482284c57b8aeb13c626945258a2b1cf2326c3db87b50dca1cb431586570ef605341d082b30562182c1a281c70b5a39b45c8869b17a139de73b8ab314a239ec3db87b50e5a39ca73dca2f14a239e6342889d0b3a166c72785470a9215a40a68d689cef39bc26c897d134239d4342889d0a86393c247814d198a14fc2b48cb69ceb1edc3da86fb0dca1cb42f385e30c56152c2d685b10ef605346a24e738df61b942f3862b0a8e15243bd814d1c8139c64e78a4115fa39aa737c5411a9a11046504e6d8b5a16c46544e6b9c9a04fc4178cdb1a3a15a42b3856b0b5a16c468487151a0e188c52f8a5d14fa2ac44f6891d000e0b94635837b0772232c27a88fe9cd318f401081b09c9b126450dc34306ed1b1e1a383451b220cca356c2d518d51a2e5d587e5197e286c3568e4d0d8e112c2298b0b096e1a2c6588d4c8f2b27b41dc468b88c210643878e5509b213fc241875911b21e54734882f029a1e9c5458a8514fe284c5598af713c626944c08a5115ea0e8463382b30562))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba4520884f0e3613e466b87c30f9a01942f385e30b562c343ed854908d2184c3a387710eee0acc582862b038a1edc04e864f044511060e78cd70f8611042288799010e1f9a3ccc1cf03fe13142208d4d09ae120c39d830b10d60c6466b87c302762f443db87b50ece20bc396817f12aa254c5758af71482292c73987e68e772c1410e872305210c6606f80f5098a11046a6845109ae120c240831886170c0c26b84b5061507fe0ff84539846021c60441ff90d6114c5408aeb148238440e78a8b142625741c280f50bc616ac5428ab3145e019466b81ff0f850e1626285431a9a114426b84fd0906120409d818101be0c6614681b3070907fe0be812d027a185c2b2857f0d3e166a0e7ccd70f860c640e7850d03fe1e046a6890f10f22d520ffc86b0632073c286831d01ea335c3e180651c221a8c3d58a8115162bac5098a4112ba07fc2f185ab0e762e140be473b825a04fc3c7890f0fbe185218ec4c51a9907fe66b87c3039e0c64286837c839f0c6466b87c30f9a21ac4278065039e2e1449181ff0e3603d418e8b0d0fb635ac0c2895512a62bac57b8a4115d227642f185ab08d21fc430944698e3620bc09f85af18ce1efc5498ab113d60f666df849b095a0ee218eccd70f8614241be41ff8206335c3e187cd10d613146a6850909fe14141e083d907b607fc15f80df1c0a00ec58687db063a1fc40b5861a863b2a4409f8d4914910afe5d7828d049a0d920ffc6fb05220afc3d941cf80ca213c18c8cd70f861f344358e110d461eac5458a1312ba2d840e780f50309073e35187ab150e2a2456a8a8b142625744c084c5124610e45be820b041a06140ca86a30f562a045758ae914da037c07881ff051a0a54128873b0c5a073c51888cd106e06c44af8adb151a295c3df86230b661d2c37141cf83a2073c234431999ae1f0c3e6886b109e01943cc83190e3603d45c2831d161a2cec3ed8439030a25544ac8aeb156629044be85e31b0a16ac684877d0c250c763cc8b8510d60c6407a884f0e36335c3e187cd00ca2c3459d87dd0fb61a946b584391b32259c18e817d12aa25644ab8aeb15662b445208ae912fa28b46c2820b041a166c6848a310392071c0cc857b11a6288424d8c1e92cf1a9407a871b027605f44aa895912ae2bac5598ad1148227f44be8a2d0bce3614105820d0b36152c68481c9038e06642bd8cf119210c76096813d0abe186c30b83570ee2173a18cccd70f86019426284411a9a10642018b0d16762d84352845b07860c645b7813b12ce060a18cc0650f3211042628d4d0806335c59d845b077a2c3435287c316c2136420c83190a4e037c18e813d0ece05f458bc95912ae2acc568897d13422b4c5168d85041a331415888910b3a00845fb496792b2255c5598ad112fa26f4516820d066a16740108e690f920bac6f98966957f2b4c44743198806131418c8527077a120c240845b05260a345d7872d05de070218cc403098a0c6427e845b07b60f641468295175e036c391825a8f33335c3e1886b00ca384435187ab15022a2c5758a13148225743cc80f50bc616ac58687db16c238e40be8a01825a185a40bcb6f06fb0df46a647998f321064032884f1c221a8c3d58a8715122b545428ab3145e2a2c509898115022bac5368cd70f861f344358b0d16c21674448888f0a9615242a3820b1b0a205c106479980ca213c70886a30f562a1c5448ad5150a2acc5178a8b142625744c08a8115d629b466b87c30f9a21ac3cc8b0d16762d842ce854b0a92151c21c820b1b0a0834448888f102f07240e3883717ee06c44af8adb151a244452b8abf0f7e001c311886d0b6e1d3468d479981ea0c0c09d817d01061e62258c7e317b50c665a18319102d11a607880e5000e244448e8adb1562257c50089eb1b7e0f340d884b1106a11a4466431d86fe38140b6831d0abd01960328ce69523178c2f385af0b6215242a58b3c913b064c5d7802b07091f963e4833488a71d6440d4441898a150a1bec37d16aa0c6c1d4430b89fa3532181c5430a82140c5aa40658616114c22a8b0b1756110454884af060601946f58b7f193632743f28b1710160eb444e83a8962f1c4c27e8b6f07821d641e187a715022bac4c88a4115d209dc2f388d70c7a00840d7854918ad2c2e284854095230efc1dd85031c7d274e59c895488a70c2c22989d30a1205745db8541075a11ec58549d38616114c6f580650aee2eac3898303193632745af86a11012202c46288998eae38e43d1445380ca0c0c5d58c9b193a2d7c0c286a1102a25643878ab3150a1eaa220c4551cde150c1f1c50319410c0e185857701fe37aa032c30b0fca32fc2bb830301fe0192181c30b0fca14245db854108a62c2c23d844080cb0c2c2bb8bab00ca115436085410a8613f428184d507c20f8c6868c410d02227a032cb7f06160c0c0968899027a326c64e88091016019244cc30b0aee1f9465f818f0322009c094858b19350c0e64e880b0605112e041817a86070c0c4c88aeb12aa263c57b899b061615dc5d584af0fca32745af87f9101205ec2258441046208bc26c84fd0a062dbc1e083c3132a2acc4e9898f15ee27c41bb837b06a60b5c16c89c515862a4448c89e90f7e001c1dc8863038e0c1c617444b888213645b782b117121d1c3b3861886070c2c2bb8bab095e1f9465f871b04ee) (q (ReplayFast.packedGroup 6 0x41c25780f3162604f4225895512b22bac55989cf12fa0ddc1058341039214fc58bcb6f07512c4e3be89a2820f020c39787b30ee61df43bc862b027a18b40c1895912ae2acc568897d137a28b410683350b3a007c1e881b105b2041c2ac4abf956228624b3cc670a7d24ee03288190fbe32fc3e68815039e2d7459d87dd0fb62d843528439127612bc0798d991d22332c16b8abf027a1d9c225895312ce2bdc27c882f1d0d2afe21c80f3095e332c16b8e911b321a944d18747162604ec27c844b0f3e3a144ac8707104a2acc6978abe962703cc1338967025a112a4d1cb130f65259e257843912aa25645758ab3139e2ba44be89a106ee082c6c28341039228c42af83a911a604b426c8707182524ee21c86a50e5e1ecc3db87470cde0be431386490c8a1e6c466813b09f224ac06f844b12b2255c5598ad112fa268456989bd041a36141588cc511220cd416b8bf692570a3c14a85f1096e171c12d48e58d4a2c5c0c148cd902e3534148829509fa033c12d4817994212dc28183668fbf205c40a8cbf10321f7c3ec87db0e8e1d5c44ece490b86184a40bc7590fbf01943518815197e073c59d87dd0fb62d847238797025a04f4133c61717b6157c2e382668f3b020c0c245b5800e16d43114799919a12d644188fc86cb1f04410430391ae234c41988351461099e27e8362839f0c0c0e7810282e305c418541cf839e0c0c66b886b109e01941b2830b0706099c04e837f07cb1dd473d437f8f661ed44d1874284cf073c181830b070621ac66b837f00ca1a9442783650e361f0c3e687ab1502099c575850d15d235343ec848f178e2faa1bfc37f0f850c2e0c8830b0325099e1928439150e2a2456a8b7d150a2acc5178a8b142626045408aeb15d201a4105820d03360e0c6ab82671c710e0e0498c0104be003c085818e86ff057c1d2818f022a003c2c28e0a86cb131408c8193031e057412f802b00522ebc15f848705190c9608087df0617045412f43038606073c1858cdd09f201944278cd70f861f3443583e50e362c3425f8767105e0dfc18181cf061612fc0a68cdd105e1d9c0328c2307ca335c586838309f221ac427806901322b6404e80b502160d940c784d7064a035c25a8bae897f0e9456c819112ce064a240c115001d0e960858155031d0e0e427886b0e36335c3e187cd0eb22d7c40d819103262a0406f810b022a2bac0078a4100762a440ad437f8322064c06f83830216150c0bb841909ae00ec2308a91148a2acc57e8ad315de240447f885910b622941ec8cb913da224453e869906fb297c31143658e3633742a18541091e2d5425f840d038634343428b05196e1b342b3856b172216745158c2f145909960a686a30f5629fc57b8af5150a2acc5288a8b142626945408aeb14c61d5c41784f90c16183448088ff04ca0acc15885b10b5a16bc2b3856b07fe229c60a8b911b3e1904736430380ca213c4358cd70f861f346118439039e12041818c0916c20df435287db0fb21c6c472881706fe136429c850106ca06440c980df02160454007803b074a056a1b2c43906fa1a9438d858b06ca227406f811516a6003c01d8381074b35ac5488a491482284c5758999130228ac1058d85041a16740e4819b1ade35c4139875d093624ea1c0c77d0c350dfe6a6890f17d612d43b988c086fb1a9438d8d990f562a045458a85150e2bac5098ab3151229044c08a2f15aa082c6c2859b111e07240e3886d15822b1c56e8a7d122a28946ba879d0af50c0e66b81cf18461f0c03283030fba0df40c9838307020dfc6a68c571a9d0df60328cd7161a1a943e18b610fb61f740e7884f10d6308c240879906061c6c21c87cd013a162c1be84f918ae35341c1818f025a014c0bb800f00222fea1bec1cf19ae1f0c495818706fa14e41d2889c98af100c22d83bd0a4d1e6638d84390f9a1d6435187a515022a2c5438aeb14262a245368ae913022b545be8b6104c10c0e427886b19ae073c61184810e36019421c87c30f9a150c2a08303070613640c9818f00d2014c0968b0d0fb61a94057858b002205dc3cc809d17f71e7c3a387b51646268e31482f88f3f36644d147998d4a366438d87590f421e643cf8a8105620acc575822f0466071c0e58a4117f530be5758ad115d22bec46b89ef106a34c2240c4c50232150c6a6818f113a12041d280d706c9099638d87670d461e845408a8b150a29fc5758a1315662bdc5208ae9134a294457a82b10566182c3068901046607240e381cb0b5e367c1ec88d713ce099456e8a91144215e25c2ce1912012d7e034809915b202943d3810b0d3e2a140c78ab3025a2e2c0aa8a51145e20bc71c860b0bae16721f2c4c50232064c0c78ba901322b6406b80d5175e0a341f282f692cf04543f6c15b001d16ce2f185b10b5e2cf2130cd85041a082c0cd81c914620f6446688d313d6126c1308ab119722a4c37185b30f7d1f7e0c8818f021607da133c26704491e6627c87590d461e945458a1313022a045758ae908a6051c6ba891d156227ac1ec842508d3072410544538d461e945458a13130226945408aeb15d21fb41588cc5039608c4119826503ff32e446b41cf839e07fc081c10309ae12d4220c4ff1a990c660d9828c83ff073c66e8453039e07fc1858c23088221ac18c813b02f6254c57b89d912b22acc4d0895515d6) (ReplayFast.packedGroup 6 0x4f4083806519ba257404387cd1a9e05fc4aa895715d62b444e78ae9145a286453887b30f6e1a14582859b0de2159c18188170e760f8a538c7290e5e195c181c4af0605286637d87b70d0a2c142cd859d0d9a159c31a862314b629745618ab114e2286438e84af06f60b5c16c85589a9f037c079872f102e0f8c3db821d0529346e09e875717f52efe2ce86fb1b9d25be448848f0832150a4aec767027a13e43ef882f030630d44ac8953068a2acc57b8afd13422764525890111fe35dc63383a30c16216445282ff0b7e077451b889d958625ba325c107039e0194325895d113a03dc617850716de32c409d83c30892150c2478ca109861c6c41081810ff225545758991148209cc13b85e70bc608bc119863d00422efa51acadb146930be6a6854108a2135c3fb8365097122764ae864b039e019440c8cbf102a1f6c3f487dd0fb22c4c043869f185e391c3a3889c985f2dbc1338b171a9a059c50fc47b06c525763258107039e01944ae8c2f1a9e2e043fb8451143e150c2a084790a4e0eec26a8d0197a239d45824c2f92ba04ec325810700ca32fc3ed87e9010e34024aec64b020e073c0328d1b01ee353c5c087f70f8611443fc88091016150c2a083e3091e140c27e871b09aa0f0c1ef83e112ba35d46c98c2f00d20cfc1158b9b062e1aac0f84d938e3625544ac8aeb156626445208ae914d209cc13b85e711ae08bc119863d0042367c4288bd70ade1a343b281d50cd935d634f87aa92bb03dc5408a8b15d6284c4c88a4112ba09cc13b85e7185e08bc31e802100de21426a7c3650fd231ec6a4cb11160a1aac69cc771162931ee04380f70d3e061463d8db69a37192c08381cf00ca32fc40a87db0fba1fa41338087025a340666e89a30ee21ddc58287290f6d33763ac88d98d3e31f2325c107039e01943258b5d0fce2c345c0880710121e643878cdd0a0e2dbc46c8cf18e8e184c5a2857d10f933762a08bdd17d610fc609c78910f9192e08381cf16ba03dc609813b09f21f9c5c18b81143e1afc5e887b70f6a1b943a387770e8618b4325864f19ba05ec03485a9044630342c081f099bb12bc38d895512b22bac5598991139e268413982770d5a0dec159822f04660b5c648cbd703aa214250fc759143d304e0e78b5d01ee041c3f38b0d17062e04404880b182604b40b380970c221d645fdc70f16031e9c49dcc7b0301184635f8bd10f6e1ed437286110e86192c2d447df868e228c41288ff16020e82135c66f0c5a0be20e6c7bf0af233c454741078fbe073c08380f700ca07345fd80850d4a317c09e817d12aa25644a9895715d62acc57b8ad1139e29044be89a113b226f4516859d0b36359c2a385490ace15ac68486fb0f661d1c662826b17021f0c38187f919d509ae2a480650d4a02140e780f706ca1f743f48439041a0cd416a893b04d614fc1bb8341162d317e3be87b30f6a190c17c86290ce619c45a2880716452fee0e687df039e041c07b80650fce2c345c18b810ff220244058083087235543cc8bc512aa255c5758ad1139e26f4199833505f60b6458b8e4d119b0c0417e8cec8f331df459b87b4839b073c08380f700ca23345c087c30ff2202c0e6813d0ece1e645c180850d4a05f44aa895912ae2bac5598ad1139e290457e8a2d1cd6166c6b38c910ace1c6c68447998ece04f407b808308721e744a9895715ee2b444ec89bd06660cd417d82d705b231643cc871b095e2fea62cc4f9105e31646c8479981ee1e744ac8ab3134204f41f183a90abe136428185390562116c11683db051a0334092800902e5073608388cd0f86202c40487f900ca2e040e780f7039a021435287f7185e25544ac895715d62acc568899114822ba457e897d13422b4c516859d0b36151c2a485650c2e184c0968747198a317c2f1879907b212bc4f48273158608bc11988e5946e17023cccc9109f234c415988e51056072c518879899230f8c5a1833909fa0ea21f1c54307c61502472c6a5010a223c47284d911d6353424788d298bf1c0c6978887111e231c20c88fd09b21502617ce3502fa04b42af83171611073608388cd0f86202c4048b810fbe073c07b80651706020c21c8b3717a21c6c2578ccb05ae0b645fd81cd089604b46094bfb887236644ac8bfb156625f46c24c138c2e157c1d685810a060c825fdc95512ae2bac568899115d226f413988d3066608bc1198d92966f22042cf87710c2523360e780f700ca1f343f487e716c210e4352818512aa25644ab8aeb15662b445208aad12fa26f45168d85041a082c19983350b3a166c0ca801f07a218f40e481c705b2279c2bd87671a72342459b882f0df61b3438288cc93cf28845128add14fa2a3c48a89e7136a1efc00383b906260d1c45788250b6e201250fc70f11b11f7e03286a3020e073c3ef8a1f17022d7e38787aa943f019435181cf020e1f7c6db80f70f9a0d943f487e70fb62d8421c879d12aa25644a9895715d62acc57b8ad1148225f44ec89bd145a3614106820b066a16742cd801f07a2071c16c893b0e2216cc714493b898e39a46a6895f12ca13645b78adb156204ec5468a1f18be1efc413857a8fbf03dc5458a8514262acc4ae8a2f0f3a1fa459d8b8317022024042870f02fa166c71c812d0aca185a083c1cf00ca206465f87cd0fbe24ec3f48b5d010610e43ee87db0d4a))) (q (ReplayFast.packedGroup 6 0x20543e6845316ba1b2c2a687e90fba1f6438f869f01b206440c980df0236045c08684af0e26003c01d815b0eae1e945408aeb1322273c574827304ee14fc1bd88d7045e0ecc16b883510a1036638f86cb00d22b64086818f02aa036406a8561095e1a7c3ab87130f4a2a045428aeb15662ba451788d30b3a22842a28b450be21b9439f86250f25158649587350e4a3924315867b0436328421f8507082d086e2a1821b0519153608384530d962d7465f87cd1032073c03284f9162615340c88193025a037c2f7811b022e04346e787b30f6e12bc00787470d6e2c140ad805b0d9a20bc3f487df0ac210645388af713b22bd463389010a7e367c4e78aeb159a2242538c9cd159614fc4ebc85b111d15862a18b9b07c2070a2a6c6cb09f22ea404c8ad9016a04340c7812d02aa036441787670fbe37cc25785610df61ca4538865715e62bbc5738a1315662bdc4eb89e315362bd463383a118ba0e8c47f853f05fe229407c836b1972001c62c87cb123a153455881228ac317c43db86b70ac137ce397892a9627041c22986cb09f2019440c8b5d039e1d6434f8b130322064c06f811b022e04342578713001e1e940ad8a8114fe20bc5758af713222ba457a827311ae234c48082331146367a589c69f0eb21b2c27c8ad9021a063c09681550fbe20bc4b786fb0e2624aa4b7c7a115022a1453f8a8715d62acc57b8a8915d2294457a8ad50c16240447f86dd1b3e25bc46b47ed95ea2402365c555022e04345c5868395b206422aac193031e054c56c4453997e1f3440a8819020e073c03285550d061fa421c8b5d0fb61f645b086a508a62c4c3f68df30d96064a6f9c4af029a037c2f78ccb1d221ecc16b87470ee61de4315862d1bba284c5198df31d0a13646a68beb18ca23026f9c8270f7e2a3456d8a150ab216726eec9d7134a26047414d4f85a600e2229c06510321a0c65f8b5d0d4a2d843ec87db0aaa073c3f487cd102a041c3f684af0e26377409684530326037c08b810d001e056c3ab8d4e88a71a942c584529bbb063c06f85ed0c2e1d5c0a68d4f8f4a33545458b310a7d114e38984af025a014c0bb8b170c261d1c3d28a8115162bac50989cf15d226944c088d3198a228429f8beb09b2114a58bc5c30c1e39223f6ccbf0d061f6c5ae87e90aaa041c08d8193031e162c029892b02ee1cd42f58725053e18aa341c555197e1f3440c8107039e019434184af17f61f9c3ed87e9162e06440c985ef022e04346df87ec962f1b2c2f785ed030e36fc30b46cb8b16063c02980af02ee00b44d187770c1e1ca42f846838aaa32fc083811b0326063c341872f12561f9a341c10700ca20642aa8cbf0fce1d64351811b0326063c029812d00d213e449586fb0e6a1c943d286cb0c562a045458a8514fe195c5758a1315662bdc57489a51302294457a8cc505620acc11681c50d06287e0aa8e6703ee003c24784390022235c5fb820c8d071d6427c882f0bf2240430688550aca1a0a495c053143e05dc0078029005a0a3c2f886f51255287e06c80d50be20c3c328828e8aab205465f81cf0aaa073c0838815197e019440c87cd162e12bc5fd87db0fba353c3b387e908722d743528b61143e36fc37d85ef0e5229c465e865715e62ba45098aeb133226944c08acd04e633144488231046632e26dfc7b30f6e19bc17c8d938c4e1e6a6a7c16104cd287e21c86a501be064c0c7858b02c22e2c0168c410df629c45798a13134a26041068243171213646a68a1f075131063d985f10dda17425fdc6a30eb21c4c3d28a81150e2bac5448ae915aa235c4698833106a22944518d2f0f7e2a4c55889eb07b210944474b178236205c0c9818f02a62e2c0fb8029052a0a34392825b077a0efc27e845b0a7515563ee87d9091107360e685791442289456e8a7d122a26d40038311032e155416b80249433073c1b2806516de2084403880b17ba2fac58b841317f516d64f589ed156229f448e8a5f0b691eb607987130c971a7c728448996de2c5c5f58bdb01ae12241b1430395a2267a083c1cf00ca041c325830314321eb44098b0d0e7730bc65884490e751eb607b83651042201c6a785071962112468d854311b20f842e98c4110fa1eb45a24d4f8a822f745f5843f17f719e443e4a198c960c0c09e8107039e01943b38a1917021f0c3fc8bfb185e1fdc228854308f2353c29383bb0816103426a8d9300d22e6c19f81b304b9364e07b817f12aa25645758ab31ce1353e228854308f2123c07b83e30a0613541e183e11b2605f40348c7b84562e6c6ce8675062e07c25fdca190f861fe40328b810c961d9c18181cf01ee04f40838b8317f61afc3db87b50df61b943cd86250cae19dc33d8743177e13e463d80691a7b088c2d481b30ac531ee417817f19b634744aa895912a616b45758ab315ee290457e89d90bce24041d1885705fe07342a98d3c977f0f8c26b84fd1ca9286632587670606073c07b813d020e01943e683650fce1fa40438c7b185e05fc26c895512a6255c5758af715a229044ec8a2d12ba20bc1d083a319b634741a282ff0ace16b45488b91177d257628184fd09ae0f0439dc4c30a850c0e325810700ca206465f881516ba1fa43ec808706061cec38fc8d90e521c7c3bc8e4891b31ecc3db877316091cee09e875711b10c0e0e78cbf0fd22d74043864b1032) (q (ReplayFast.packedGroup 6 0xe9c19c853907510e9e2a083a7067d073609681610b4e10640e6437f8e8e36a41bf41cd89f21a9438d81cd00e616d41178233000e24644908ac314fa28dc54a85c108ba1efc2f1885710562e1452345b584e60ac466f898e839b13e439f879f039a2b9a2d3c541067e102c191445d8a9211744f741cd90ae20ac57b87ec830f026c08381910326037c09680d900ca368401d815902b61fa459d8b8309f21d9c4178b810ff21a940c3896f1b7e1cb4391828b0c56150c32b841917ee29145598afd15a623fc4808891114a367a0c3c6fb0e1e36fa04dc0d9020e073c0328069013607344098b81167e1f343f387db0fba1f64352858b0912061c07f8e971c76317c0c78711025a315c2a3854b04ca1d1c5a288bb1645099638880ff08721e8c66a8a8115162bac5098a41138626046ee85e306663614254849705fe16d20c3c6a51c56131c6a68cb10a020f6c1ee82610df6236c3938b4504b61d1c3988b13030e09943d142618522381c11341cd8136036408381cf00ca0d9450c81cd0ba61fdc0498c01001e02d4130892a89ab35342a083d709aa0efc22d44f3832e09da130c14d087212bc38d80ff00d22c342d38d5519961fe416b82d904c236443db87b506661d1c3b989bb137a26fc3a18aeb15a22acc3168991139e267c4be827704e639346c28233173a188c0fc8a5f056629f427987949257024c600800f02aa063c069892a888f150c6a684471961174e06c81cf039a03fc08380a700ca01a438d809b03ee024460a8d6b0d4a28641b28b3b067a38e440385430a82307426c8507196231643a387b3168a174c43e4c59829a31642b4882d196d316662b8547029a35c46b68cf2982b055458480d3031d073606c809b039e0d940838065039a1fdc60a4c578bce24242ce4c1d8eae24c260ac1f70212063c06a8b1317f7328421e8a1f8a0e15020e6c0d90136286408381cf00ca029c0498c011b42003c0c780b502aa03540e68a1e9627150c6a6828d07b632c250fc069161a169c3fc82610f6e279e3da872d0e461de4315426188721a8c3ab87a515162a1c5098a8913862b54199833516fa0b5c6c841cd8df61c3c149828f0f6e130432481c0813701a406c8107039e01940e686a504c22e043e6809b01fe287c2c58e3b031e04b4029800f002225e474b876711cf239c71c87a31b7e238c5d38d4d0cae13646848a491482284c57589a514562e24159859d038e35ba4bcc43901fe1a940b08453091e130c25c8e9119960f0416a83eb0a7e27344e78af715d62aac4bc89bb145636141058333038e279c2bd859a943f098459f48e78df61c446df409b84c22e0440981cd020e073c0328e2b098e3534201809b0b16153422d84fd07b60d8c3ee855f030e0a543938a1e8137131c0fb809b1686111c084848305260a3439b81c084c3073406c81cf00ca0d943fb826086ff1ecc3da864306fd098606c82610e36073c07f81cd00d2041c03281f716260cf447385278a86150423c8527077613525cec20b041a07240e38199032e2d1a589c6a5025a054c0aa84f9105e1d9c6b58cb716262e72130c1cf01b20d9403281cd0fee09825fbcc1d0bc52c4e5228a4115662bac57e8a2b1a62292e2a3859c943f353414684fd04b527663d986f104b5098603281cf01b207343528069020e07dc04d8109031e04b45c5815504c220bc3b38dbf0df61cb4391833d0c5632dc2a186570ad2123c65083eb1aa62bbc5598a51145e2914305859d0bae34220e6c1cd1337204c58645b58b6a0ee20e6c1071802024c00781cd01a6368406680df014e01a406c81cf00ca12bc472892b8b46185a472c71b0ac210e438f873f15e62ba45098aeb1332260456682731b0a082c44882310466072465c473f91a6235c45288a31b3e223c56b8a131302361410581c91aa51c7e3428c970f6e1b943a186250f35158621c86a30eb22fec3d288571b7507360838c010126003c05a8065014e10e403480d9039e063c0968b8b02aa13e4417876708a6123c38f80ff0ac22e0426184b90f9a0f041f5853f139a273c4e88af715d62b444cd89d9149625e449682b307460e846c281c7068e0734306456181fe1d9c41784f908721f7c38d8d991aaa332c2b082d705b2234c4538e8e8e3f019408380a718022e2c229848f0126003c0aa8767105e073c27c843900d203642a6826119420fac38f85a70f6e1bec39687230c56195c6a98ae90ac22bac41a8acd16651c7e21c86850d221a743db86fb1aa615865798ae714262bdc4e18af5066a0b64698445388a6150a2a6ce2b098e114e62b8d4c84cb2a045758a4101be178c2d580691b42016471c861684c31a8c38787590f4a2a045758a6d15d22a2c50989a5130229fc57b8af5150e2a2456a8261150a2acc5178a41132201a40968cc504ca03fc25783d90bc62fec469827313d2031c3ff86dd1ace2b0c47242658d461c3c3ac87a51516284c4d2898100d204b4662805315022bac5368ae914fe2bdc57a8a8715122b541308a85156628bc528845309f20acc15881cb045a287c38786a31ace0992229c12d00d22e2c0b080110136359c21c8b7d041a3614448883517ee34ea130c069014e024c6008439001e2df4105820d1b0a0724229818f1b4237541304453816a04b40a9815509f220bc1588d3111fe066c60a40d9820e073c0328819197e) (ReplayFast.packedGroup 6 0x270c4c0818312621eac199820b026e1b3c3a8870b05fa3502133c50902de12c41334611953626fc41982d90fca1f2a2fccaef119d17ce1a388251a49174e37f870b0d4604b409b8da3000e1ea4488891d15162a1c56d8ab114262a244af8a5d13022b54311820d10b206c441b888a84cf14240b7881704ce14ec14a831b07b6116a2d3c6a318fa060c3a8895912ae188c5598ad114ba295c4be8a2d15622b6c48e895f000e166c026820b040e10c40d845898dca18aa2b0c2fd066515363bc853990ee3922293c2fd0735141e45e82268a072f4473a888089fb36144bb820a898715ac039859a8973125c50d445386861e52224cbdb01ae0d8a223c2d5066910f60ea82b287cf111c26184b919622d0c2a043e397f6111a1bfcd4d0a8212e426b428788a2150a0fac3e30be610f4650418791762d12051c0071a862b7a04dc09b0146061c10f81f50437130c25c83c083eb041c0fa8193039e03640c880cd0136028c0c3821f194204a4017803300620024032836514323a641bf87f71042086c40486b90d5e167c30987830c55087e2a18d4d089232c20fac0a30136036408381cf00ca02940fa873a830f10fc50f40a38136036408381cf00ca061c1438b81014606440c9812d019a04a4008802f0fce114c74c87e9043e13f46a484f901fe1d643d08a8115162a1c5758a13151229044d28ad50bce0ac415985470a9208cc0e283e71736209420c85019a5e223a27ec6fb0e220da63db87b30ee22c1210fc6850d3e2c42051c28717021f3406c81cf030e03fc04d810700ca01a40478ba915b2029405a8c150ece0da410f8c570a8e1524229814d105e028a229c1cf00ca2574617421f8ece01a407f86fb0e221c143db821f0a86150424784c3097225741e0814d105e0fac65b853f0ad6159c4e78b9115d60e9e515859c86d31a7c6e7868d074e1bec471872b1a12150c6a68a3f083213644ae8af7029a0da2143c0d9039e061c04d810700ca0d940fa819103260334094800900620a1c3fb837e87cf13e43ac8e87166a35d21d3c6850d3e1ed21bfc4510b4e0e9a143c10703ea064c0e780d9032203340c38129005e00cc00484af0e3601941b280ff01362e0c143876705161a1435f86b90d5e1d042fc862b0f4a2a045868aeb100e20244c886f9045a09ca145c5a90b12088a143c19303220334094802f00660044004812d095e1c6c07f81610c2213e42938759087e16d4117823304361a143d28a8115162bac5098991139e2ba44d282770d5a235c15988351921086e2d482230afa07c20fac0d900ca073c1b2809b020e07d45d44187813603640838065030e38ac26384d71a9a120c242821b0322064c06f8da10076016c13286fb0e6e1c9c39882870c56088c32b8e670eb21a143578bf716d21e82132c22707ce0a4210dc08f1b42086a0c3c09b177e073c083818709f20364032836503ea06440c9812d1b42044c0ad805b00be1d9c41787df0fee0994145868512de1afa145c5a9044606dc2b142658df61c3c130c6bf0f6d07d63fb80a4830f11445d485430a82064c6508285081a2e6a04dc0d9020e073c032809b0322064c09680df019a061c1308129002207d44098b81167e1f343ed87dd0fb22d843f384890d4a3a6462f871118ae151c13287470c262d143798b2283eb041c04d8193039e03640c880cd04c204a40188009030e037c096806506ca286438d84af1d3220844038809051610e426a87f709b2141c3cc86a319e216d43d28231045e2a045458aeb142626444d2898104ee0acc0fa8b9c8517111c2d38b43087a14e46328c1317b909860c38107013606440c980cd01be03640328da102b60a2c5c08e2b098e3534658850116c21f9c1ed83dd04c21a9437d88990e610a2e083809b0322064c6d08159039e061c02e828b00ca10e402f815b0226033406f812d01b20d943fb8821100e0dfc281850719621404650854307b613f43ab845289fb13f439687230ac622042d445039a9a15045f584091941114e3518c1d15022a1c5758a89139e2b54726888f08a621546e444fd93b20a42229c6a3183a2a045458a8715d6284c5448a41134a2b542f182b3112216b40e481cb19710dfe37d870f06071edc3d9877311010a2e2238d9d194232c421e8540830f041c04d81910326033406c81cf00ca061c145812900220c0c4098b810f9a0dfc74c8b6112f22c321bfc30317021f34409828b0136041c0c8819301be04b406c806502c21d9c5b08b0d0d4a239a181c1070136064c0e780d90322033414581290066061c03283650e3612bc2b087f7104220241818e99166e2eb42d4430380ca036404d81070322064c14581cf019a04a40c384d50e3612bc2b084d9002210e406f812d02c2140c27e876711ca1c7c1e085b500e20f0c118822f000e247455889eb0772216c0e4888f05660c0c567428b80ca061c21c809b020e06440c980df025a03640e78da102b2056c27c84530a9a1d9c417848f19420a2c1b283eb0fbe1fdc2e9873f12de1edc44086cd0f3e2dcc1bf479f8c3a20d46a98b7116651cfe34286a30f6d174e38787030e2a1edc342837f0f722df429f8dd915990dfe6978d3119de223a0e6c07d05ae332a0c3cb3f020e026c0c981cf01b206440668187025200c4008800901be01941b284af16762e0c3fc880910160dfc0e68e990be6)))) (q (q (ReplayFast.packedGroup 6 0x184655f865e896f37ac286897b1a9a16ec40c886b197e184425b4a598ef21dcc3154a57943e27222bac94d0aea2802322c8d90f661edc3bc864505f1294e02b8dfc805b014c0164a518e1a1c043114a47822e043400747eb97d622e43f54a4585620acc117823103922d1a520c069032505560ad8155001d28ee5a6892516b222b43114a3990e21e245a2402d805a003a517c18f0326056c0aa8a2d9802003a512c18f032605540fb403585a600d419a841904551fae3f587c294471a44510c859111d28161be812316b20b7c34b46af8d721abc31544b78f8212da2a6c7c10a991fce13f87f292d328144b449af940a26ba4e5ca05139525d6502897486fb29f41be4a1f94fa28ea50cca7d1449251653e894492e729f44b94a17956228e2509cab1144526ae55889aa938f2ac44e349b3956226ca4a6cac312992646561899087732b0c1dc4a01958633424ffcac3156d27f65618a1693532b0c4d449cf95ba273a4c0cadd1301001e56e800692c32b744b049c395b6270a065ca13019501465098050804b284c012499994262662371ca890dc527ee5448a4693eb2a2452949979512265a4f9cab313e5278e55989e292732acc49c49eb95a227aa4d2cad1134925065688940926b2b4449a491595a22452402caeb10091f2e57587ca937f2bac4df464195d6190223bcaeb08ed24f6575893c92532bac49449f195ee27c24f4caf713d1267e57b899e928f2bdc4a3493f95ee24fa496caf712592016556880493e72abc40249f1955620123ebcaa70fad27b655487d693d72a8c3eb49e995421f5a3e5ca990f95279654e87ca93c72a6c3e549d9953e1f2a3dfca970f7d273e54787be93872a343df46e394de1b8a4dfca6d0dc519b6534866c937b29ac33649a594ce19b24cfca650cd9190653186408c472984311499194b6188a4c0ca590c4511de4fe8476929327fc23b494793f611da200c9f5080125064f98400927f27c420043b993d20ee2065c949019524f64a380ca80a325040284939927e014249ac93d00a124b649c8050804b24d401249299252009248ac92d0049001e48a800692f30e5470944bb886e12ea25bc4b7098d17162e28b168a9b18a42a6497790e22fe24b7c82f1b491fce13d87f292bb2e240ae49598d0a2ca21c1c383061524ae3398e4a92431b5c4f2491d89d2371a48cc0f719d124463ac8bf491cf1a7c6e748e5827a32f2471c4e91779226609d8d2690f31d543d84367877e0d9a3a2c6a30e89205e3518c968fdb10dc5d947ad89da2e1a3cfc3cb171908061008df48e4b04242944585803e36aa29cc68119590f6628483ac84cf14e404d826712f616ec2c28cbf0f9a20640e78065095e0f64286861189aa1fa22ddccc7021a2b621ecc7550e261a8c3d18a8115162bac5098ae91302234c46b88a3106620d43df8a3115262ac44f583d9084a074410545398136099c2c2897b102a32fc40c81cf00ca046c663818f02021a8c096815d04be10e40088c01005200b42e986fb0e4a169c2dd878d0a7116ee3aa882f196e159c3d08a8b150a2a1c5098ab31512270c4f18a510c222b541998c5d18ce182c4488cb90b7616e46c845d3851e17c41288b248b0b25ec65f815f031e045c08685d30b0a003a3cbc78d1b9912de65084b710f22fac487831b8dde2302133c0651032073c13387ad16b9099e6fd826700ca205465f809b039e1f642f9831b087f1cd4650843f0a0a150239acd4d0a8613fc26b45f38e8e1d5459345eb8c1a19b45278ad114cd12c60b4800e86371e5c096813f0a120eb45ed831b1806093c1268362824305ac00741118222048215dc1b70c55099e65f88190136073c03282671bf61f643f387db0fba1eb42f584b10c2e05940b58121057512c639d87cd0bda171c15d861b0f1e1e7c25842bb82d6003c0d98295051e328415b82bb087e105a2d3c7350e4a18aa2b7c5850c2d15460d9828e896316ac2e385c3096204b40b5817f001e25540d98aeb052a273c2d344b18d3e186c6d1878b0c5618b40db8295051e123c65085a7045a0fac4e689cf15ee2bac4fd8aab15ea25544dd8a2b15022b343f685f302fe166c2ce87a102621bfc258856f077210bc16a8cca8963154416b8d2f0662221c1ca84b08f3f038c07780f301be1f3430d8da30c2e1e143c585ab0c5606dc14a879f102d21de1b98327073515be4f589ed156229f448e8a5f000e15bc31147ed914e0d0c27784768f3f1a7c3d48c7d150a04dc5598007145e2454490859b15ba29f45108a950af621645408a8715d62a245568ad50be6221c41987be8f33078c168473b8a1205bc5ed45eb8bd61cd43928e1d0c551cde14a829303660934007430f82ca003a133ccbf1032026c03282671bf61f6418784390d4606144ac895715662b444be8a8515a626f410587ab1262223c199870b0dfe1d4442d804b1a811c7e10681950529174e2f68b530c2d169e2478ca107d614fa258c8c711f9099e65f88151032026c0e7806516ba1fa43ec87db04ce0c3e2868dc484cf038c07780f304ce169c2f58a0084cf03cc07780e30b4e037c13384b10c4e09442e1830e8b4f1a8c63f870b0dfe169a258c6a30962166c2b2859d0872038c07780f3025a04dc2e9861b000e35d43c58911150a18ac56d8ab30c5a28543088558896310e43518a2d14662b4450989571506) (q (ReplayFast.packedGroup 6 0x2f6a523c7510e96207a4bdc24f07811a2e168866789060b2a2f7c65f13560ba22e9c13101c60d1434581808b7714cc29b83ed09b610ac3ca4579800e26c22b7c1b5078112de2b38cea84d736dc2758c52823b199c436410d96ee283206cc8ff0af22402016cb5d01b20474016810d0e521aa408dc77b0f6904363db87b30eea1ad2016c0d912f629a4016815d0a12063c523805717b500b608e8a6901b216ec352886b12f601a425b802d023604340fb8439103217bc26a87b70f661364135811b095e037c65f85ef0ade3a443e687b3105e29c43a38d0a805b047453480d90b761a94435897b00d212dc671818f10320404096825f02be00b421c8011005220bc2e984af09aa136416386c70f660bf437d87290cae354c5ba8af3106624dc6eb45d38e5e20542e94a6981b216ec352886b12f601a425b8a69156605740c7811b148e2ab4251803b0a6e282c61b8e15121a082c199888f14460fec42b8ac383be0c4c55bc9b312e12ace25b84e901b229a42dd86a512f614d45048a0b1bb2243455980df0236043425181f7111e216c42b853e9567282c4868a0718d212dc27480d914d2063c40c8101025a097c0af8b7d002220bc6eb4aab81f213ca08ec11d1bd52a562438362823b047406c897b00d2099a08ec4b701b216ec3508a69152a046c08e8a47094600ec55680890a6e282c5078c371c2a24346228aaa955b036408681f712f516ee2dd897a95572a64597470d83361c3413b4a9581b22a54554c15d031d2a5625b84e901b229a434f881910d632fc2528de11416283c4868c451b1a057c54a87db1b45269637f8de68d9720a468945d1914e23fa2bccd2f10020dda2a7c193031e30045c54117849215e4509898881b32d746f5809b0a9e12dc06c811b022e04745238b8b09462ac44d2856f01b321ac06c854f0aaa12dc36585d10946269640c876709d610dc35285311412281c5058c0b19be30dc4d287190e0e188c5548aa18286251e11782b08d9721ac2a78161031a01a406c8aab0d4a10dc2e884b709d6128c2988a0b186e2a9c21b84eb094614c45058c37041a066c10581c9153236145048c0b140e20643838d5306fa13f41318795114e0d244a345d18e5e298c3658193031e162c0168b8b02c217c401488150ba21bd414749cf92ea2b222a7c54f1bd51dc63b886b48a9f026c25b8aa1105e05343b384f90a9e1a14352868d0d32273c0c9819101be046c08e8a4700b6128c530803b0446282450381951672337c6348c1904da0acc1d18bb90dc20fec69f49cf905e05343b384f900d22ea421a8a6f0d8e281c17f82fd19be306415882b317721b8469f454f896e2a84417814d0ece13e455980df0236047452384a314c200ec5048a07141a376466f8c6918320ac415983a118ba0e8c5dc8d1312021b84117866b068e0fec5568d3f03ba25b400389cf0a9e0b945a789e2955b29845058c37086e2ab455380a311692ace55080d9096e21ac417814d09f22acc0c98069175210d45378a07141631a470a833505ae0b646eb4ab3905e05343b384f9086e14d45038a0b19be31a460c8c3705620acc1d08c5d07462ee468986e1038e07241a28ab3154e2e745a68089136a0c42559c4370a6a281c66f82b1045a1cbc6a2828f00fe065425d4aa195561a945504aab9556045c523815515612a86435856f15412ab65308a091672128c6bc8aac9543206425b8aab154213e421b85351416128c4868a0918161c1c5118aac8e0f1c1c6f34aa181b22aac3978aa1032628940c7860f0b1600b42f84ab1811e0642557c8911b3e223a556ca61141630dc5048c0b1bb2128c38c8aa31552188a555c193031e02640aa4aa9886e2a9c492807309f92a9e0cb807f04192a8e1a280e706ed1c6641a871911ad2a8606c872f0f652a7e1178b92934b072c2b3885913492a7627587590e261e9c5458bc3177515be2b78cbe953730cc4af858506f52a662188a978332083254ac69f0f4a1c2c37f87e9086a2df44478bf3104a34ba508c4330a6905de004800b02ed036625b881910d632fc40a80d914223272549c433180d2a3e56c819294db0d1405c8376942312943ac869f151d19163c78d328bdb0b5c1bd44b796ba28442f68a891bd612dc2f68a6910d62064252869f0c8a046c3898c8a8c8b37ac25b85ed10d6206440a8a11031e29a4252825f02be0544536871312f600b401485d28bdb32fc3e6886b096e20642528deb102a284454988e70fd21f7421a85ed01be046c08b810d148e00ec6ac8a091416376461b890d06f60ddc5be82d70c8a38241a283471679191606f8b8b11b239341a28b61173917b665f8a930fd228446f585ed102a064c32288d90b163102549c5ed197e21ac25b8819094a37ac34f8757151f1ea45458bc31ab21fa22f6ccbf151e15be2f68117148e05542b74a8f997e2064508818f02aa1f643ed85c5053e184c2f887830aba18aa546c1b10411299e0068a6695131e043d94a11942221aa543c4dd09c629f60828ac910d929be273853c94db32346634a6b82be378a534c437086a2ea44bd4a1196ba1bec25b8deb103232fc53487e90d3e12945084a69997e20642a687288ff71fec4694a678b8e2c22532c08904160ccc1fd830110d9298e0c9818f02a607da530c4a31b35297e16b8334896f026c25b4a5d8e521de452dc6ab0f69) (ReplayFast.packedGroup 6 0x8c427682b09c3b21c44874e198a9a1fda709c56919b537f642b885b062537ee45188ce8d531aa43da4df580f62d326f9c8d90f661edc3bc82f89bd72d345718b59116e20cc4674de58d0a1eba217c2d5085e0cd26f1c1371bbf04c434b4ddd84f22e6a6eac6bb0c5522fe45f86ef0782373e439890e948b0acc0e38a449b9b22e464e4561884615826e4c24f0521371e35d86b115b618ac12882ca9b8b1e343154dbf8f0e0944730805b059d07c61118c0d03e136ae3c38e609b4b03340ba4d8d921a223a6b8cdd91029355e4d98312987f129461f8d58997f1a345104c8f906a1a644484b5d99ca117a57fc413064129d62b388590c1a24044fa8afe94e701ec49445c78b8e1e52533cd3114bb20ac5ac438b86e20e2c197497985b21f2a164c2c90cde0b42435c07b0d2d20666c38b34902b0d1c1bb472f910e1c7667788fc8c8338dc3d4460f906a19022f4c0870c95171e1a28b4c805b00b443545c5810e323a2dcc4350abb021c6bf44778db609ca1ccce7f1609099e48b8ca1179905b63f887b2820f37644ed402d96ba099c016810702da37ac23b8819197e20543f487dd0fb61f6425280871ab2283463c8399030604b409e8dde87331df41cc85c50c2511de1338deb005a041c5ae8819197e12943e687e91ab2021c21a8a09141637646058e15066a0ccc16b82d905fe0bf429f80f301c60dac34b8d9118fa29cc26d88a908ee233c46986d5106a1c720b6c16d1bf514861a0855e86cf04f4275835d98c60602134c12d02761fc430c416d903237ac08384a516ba00b40438267086a35645048a0b141a302c70a8c79066a0b6465f87cd0a42041c65f87cd102a2d740168087086a12946ac8a0b1c2a0ccc17d833505ae0b4c5068c79140e30646348a0904ce09a41b383990fb613ac1ae816d02ce05ec00780df01e61cbc2ae85e90b86183c3d78b05097602c40ca80388abb17c4309855d0eed14866998d7f14ea1efc079836b1146208c46788d3100a20d42dc871c86bb0bec096812f008e38242af8bdb169a0d744da852107d60c4a1ccca671c110d9e3f8816f06cd09a619a82d905aa0ccc18082fd159e09a21b3c5c70c3109a619a82d905ae13a4134817b1bae038c4128cb084d30cd416b833302620e2c1cc8979196216ac4024107903237ec13382691bd600b408387810a1a1ecc39784d514b909a66fd826906cd268e45188d286cf00b465f81070fba14242a08d4d06ce0ea41eb847b078109a60168b5d010e268c133813f105e060c4a9895719be31a44a58e1513f225bc63382691ae21d9c27c8d770c1618341588c351aae15ac36f80c7068e16fc63e8a37066a22741dc842d03b909a603289a3005a04fc4178b5d010e060c4a98c6918ce255c4fc8e15186e25546058267020e09a24d1c267005a32fc08387db0fe2268a6b8c7b50f6e1dec39442698d0a166c2b3856b1ae21ecc3378775160a18ac21c82690c5a082c25787071a8135c637d872f095e354a6b6c8a50daa234a6aaca01194a0ee26a1c8a311fd15e62bc83108eef1ddc7164d339a7634cc0368079124934ee0718133030134ce0c2818301c603bc09c89249a4f05bc6f24d25825a04ec6f14d0b8d2a1eaa678c76f14f3264453c4ced801a0d84066855f075a33a6205832099c7320c3d3405d875a01741d44cd588da09ca668c433010635fa662cd2f111132f616582d109060962133c26716b932de27c890099630cd419982d91b2132b639e8b59024608f45a64c91906e33b2646cb4112be06ba645c69502452cce58687f91936223c6cf8b3298fb0b5c16a8b4698cb04b409d8adb0c35317e3d387a90d121c2a62cc1e1064531063518e50985f136c2994c1d825a04f467283ac982b320c3d44c1388363006272853497f703b45a6411182221cda5fcc5370a66109c20d8bf589be1e525dfc0f3094635fa5dec5330a6e139426f842702090126024859a8b8f171c7044b5b8dbe08fc5ad860688a734fc1be845319a52a5e2168a969767263451e4bad89c22e1a5c2c4df17092e360da828c9713027c00781b304552e1e13b87a70f5618cc1e486590e92207a5c2c4290f29099e1338dea96e70d141b84b71800e2d344b6879503ba229c42c88fc96c3107c59bc4e10a692cd6289851907810476447811d0b352ade55b81dc965f15e41894b29866a2c9e70a8956964b26bc50e4b17883e138c29a4b138a6e14cc215841f09ba197a57bc44303c62e6a57ac293173e14640f182cc95d708ac5cd867503e10ff641b83fc927704b40be47e58eae04f449d87a884d310e42ce820d066a1f9431e802105aa09a21fec42f1121099e01683fd1bf6021c1334ae983ca1e2c1684add83c2003a56dc7850f1618aa1bfc37f0e6a141410d4ad1906e2b3e45388a319d92b266ed87aa8e171c2c37f86228c6b192436243fd87fa21aa2accce10b350ff66fd8435005a021c34f83fd0c6a03bc5568a3315162b5c40c859b0b3a35d43d48b7d0e161bfc330855915672afc0914635886a021c34f81850c9634a44ab8c7909c2136c70a89f9150a0cd42cd859d0f520b5433086350d9e207a1fecdfb086a00b4043869f103232fc25287cd1ab2282c5068e1513f2243463c83350666223c0c28c2105ae0ff418980e30af12ab66128bc3066a0dbc29b4a71978634542dd818102622d32534c31702d2))) (q (ReplayFast.packedGroup 6 0x28608c84cd05250186016899900d2106403080a10e9a1d4c15180b90f2a119c11d85330d2e283c0918c450d261eaa05ccb4d06fa02e406386930a8e1eac5b485de81431e9c5408a8b1bb22d9c5e180a10a6613743ca8b4d017203141b88ce6814300b42338795169a02e406385e280c307a40308d83173608a40db81b30d0a18ac3d58a8b19ea07b4050812d032107b667a825303da286c5cb88bf112e2faa50dc4e7029a0ac2129c75703db05540c8406183d207140f68a1b04561a1435d87ab0c562a2c67a825315d60024031806100b631d41578cd989b2139c77b4c758e8e1d5c30d4253877e103443981e71b42094c37486e517f9094e14782531c0e1bc45fe4a1b838a07b40db81b50426286c4398e571755286e0f481b70c561b340da81c503da286c1e0805b08c204145728bab193a1fe445b818d01be0464252837b13ef234c0f5cb7715dd07a63588229045607a40f58a1a933300b43888999150234e44fb4999805a1c444cc8b67167200b4388801b18ea337c53f8d3898eb359413984930a561e544b980a9169a06bc30e863d03ba177c06182aa93ef00b4388899993ee1c444cc4a518d0e1e8a4cccd6513321374295879504e22ce45408a509333359463a84930f2a2d344cc8a8b14a31eac3d386590e9a0df24ccc99919ea09bc05b82b105561d343a98d3e93ef359430e861f0d2629440ee89f70f561e545408a8b169a2ce467a826f19b209c269cc7ab0f4e1964349874d17ad29464b68975183e294469c4dc1932e283a69cc49309ba31d61388c31967230c2606cb45101a0a7a4fbc49309ba14cc5048a0f1672311413889f70f55286e0da81b30782003c23080b5168d1f966f98b8e882b200c2e08a5706a50e2e3ac8db70d121e9c37e862284d7370448540ad81be123c5cf827f050a131c1c58a1b015a3034686890b00d22d4c0e2840d03c6104420a80d1030a1b0c4a98cdf0762243c09d84e70e8e0aca056c48f173e09fc14284c71b660e2c50d84cb01be1a14056840d03c610543f2826b160a0d9c69c47e58d0a123c63a87e51df218ac35786bb1dfa2a2c3d48747121d3bf668a8bc3030a0604589806f00f63bee09786969df322ec3c18bfc98eb2c143b988bb17f902b624780df173601a45a980ad0d821adc35f87eb0d8637ca3f5cdd305951b0e2758d7c815b009c5a980690d0a123c06f818518f2283463a8ef904d601a40c28c79141a123c05685371b3610d418a8bda815b21cc3618a53015a1faa77cc069091e037c26c8d7c98eb117c6728de11669286e06f8419080a101c2018a1b025a31d40c04a1b81be117c5ed84d10a5a283463c8e3491bb0494016438b973e0fac26684c7050a09fc24781090226368456c81e71736106420284090886100c46e8ef70076037c77d84d108be14bc5048a0b1bb2385477c81410716286c63e4efb81be04b412f8ef989ce14bc5048a071bb231a41d183010a7d237624780df1df223745f54ef99dee20ac274852f1412376429f4ef797162f6a741cbeb1d0621f277ac1e504323bce5d387ae9de3093c1488eef83660844258845e9ddb215444442f3824e0bcc01c442390b6108c4474eeb819e00bc0074ee980d208a23e1c7dd0f853b9e3f882ce9a6b0fec0258d349a33082c67d83fb0096346233cc6790d020b426e2c7871b893b7e21c8ede9dcb16040074ee38cfe07ba0dfc84d037e0fa2770c06b00ee2d3276fc0830d46061476ec20b186e255a54ac0db15290bde17b8bae9dab10e40418ed506653b6e3bf820a9db31d3c3d14ed78106060a76ac9c11aba0612769c4eb0a793b4634e81b0976b1b945da4ecf8832223a58fc7590276386c1598467163d377e73a80f50926377c0c24ecd9cea03dc72984911bbf060403d8ddf0cbd3b2e043859c9d931d2c3a8837c9d8f190c3624ec589b20eb2761c1e51cd512c60b184b09ce305947384c878d4610dc6434bef99420a245f74ec198de2b4a594c07905ae2ca40bf4db98f4236e45be4ebf8ac2391a75ec42305fa216c4a04ebb88660cd23b8c7b30ee21eda279c0ed09e53ae658287b481cf039c1178272900b208c4024eb792e6077a6f5c8151c9a0ddc1a28dea9d6b0c44124898b13693ace73e87b30d671acc1f24eb180b6003a757cc7d06692fd65a684e517e93ab640088d294b71dec52d49cf939e077a755c615061f05ac1874ea983be25cc4d64ea786660cd418082d916b13a9631f83d517ad3a8e01088509d43144c5e74e9f8e921c043d14e9d89c20bf41d14e9b893a197a74cc6010b293a363a787491d193a5e5eb823710a13a3e0f282ca9d1b1a4c1be4b21827e060c63c8a0d0b4a14cc20d842709b61e52379c83516411bb637686f29d1320b439e4e8784be02940c64e85886e320c49846f38de62d12614c1e518520b346218b8d16693a0e5ee867917d539fe1278bce9cf7052c17f83a29cf312443ca4d339a66317a73ac06f026e060a333c78b02be2f3c0f2866715d139ce0f28ad91ce309341654a2d812628b2737c2d10596120c28f45598ab22a125eccbd91bc139ae0d9822297ab1d6409d8bd49b471d640b78da29ccf128c079835c9cab097c0f082ca98cb04fc6324e51914e229440f4e4f906625e2725c4f505fa1b1a2e8c4ef0ba1391e19a833305fe31f271fc8490c5538de3ed87c29c5b159c347859a9c53) (q (ReplayFast.packedGroup 6 0xe8c3fe83509edf1f1c17544ad893612b43ca4f6d8926127c3ca4f6b85620fdc1564f69884e14da7b3c63d00422f5a7b2c43508661b027b1c273055609b438b8d3f00022f5a7b0c7810f5d12de2b484b69ebf198c3e78cea98a70b3c168825118a527de453849913ee3932179c00b05e53b9630c861b0b9a3b923c2c7850b961862705c00d0b02382a7aec70f0bcd3d6e0528dda9eb336840c7464581ea129c6be416b82d619126afc1651abd2bd61078af49eaf1fc43da4f5590b219944804f53886614da7a8c3f71cf3127473c4f4f886e14d238fc48f0e3d313e627853c9ccb39943ce4f4d871e14ca7a5c4e702760d727a4c37d15c53d1e55184b904953d164c5824a9e87026c6ed4f4189ce04ec7334f3f9e7a1ebc391862a9e7b1cb43d74f3b84962ece5d985c09b1336245044f398e46094414749fd93fa261a79bc90d14153cd625184a7109d3cce17f832e9e5f026c01682b11e5e0aca798c427093e14c22a8c0091b421542797cf2f151634545e18f2d0a6a14cc20d842708ce197a797c7a90f4e197438486fd06fa048c7968c79141a14d4299841b084e119c3ca4f2d8302060c072806d0d2d0e2e016809b0eb214f45068a0f18f231140c081830f5203940368695124a0e2a795c57f17013ca60d9800b00122b646d08aeb052a0a341df86eb04b53c9e6d0818c823b359c08e4cf380ea33ca3e2c84706fa1f142d685dc951b01f45464f2586fa2b8c45b4f238d5a2d3c4224f218f2a31f45a680fd06f53c7e25284be9e3b12843ca4f1b81ca2d3278cc07901e2061278bc83711213c560418e9888d310842344ca992e2077227bc0c508e232a21bac2d906e913c63d1862f0bcd07560d780a909e2259477d82b3056208bc118885103aa3c52278c4f709e13bee09a8efa9e2b06bc5eb895f12ca08cc5a084f7055e0ac40e98efa9e271a7c7654f118a961672539c233045e03d46b7812314e61a5a787c13500de05f220ac0c908293c362d685e29e171d5c3d34eff84623bfa1e4c3c917ad0e1e1c383ac9e1301cc5ce4eb1895e2b42351c6850d461a7c0528193032228be1158229019a00bc75849f3914616bc41189f2812706440c780931b41094e5178da10126094a783c8251a613c160c781090d052b464f788d315a2235a781ca8114fe302c60c89a511ae367c4804f018e1e1c442634dbb8d4636ec4984eff892e09ca77cc4550a813bae0a68dd6948309cc52082769d3304ec0c144f189e21e52746c82f0ba2197c34b81450b62182a6f9c7590eaa376e0af819094830f246b249098bce24242ca467b9ade179a030c0610832022404385410a8601a452081911bb619ec20682c100b60f845754ddb973608a432483e1005e070c142487f8e2a2d22240c7b709021ed233dc5430a8211e420683c08b131f6443f44818cf616220f4c68d0ace21644cf4061811201a420c843500c21b0411581e90902374632787b68903022403486c1090208a2629c1e50c551206360802d0f6e12043da86e50e8512063608e2f1ba21ed2194c4eb09d205720f4c0890832018403484350d82020403a841b084e07a40f6862b0e461eda083c6870e9e1ea205cc10b090102860f082b7001e04540c6406180c2109c21a841b06520cac0438075010202240348419020e028405c8c531bb62a2c5e18533094605c2629c22d0832314c6edc7ab0d0a08a411581e1056e3bac0c64c538a562a0459c8273003609c205cc0690112020403a808706560ca420d8435084e01840508419020e314c05c817098eb1e9c74687aa970f2ce45b382770bbe151c0d7491182ba062422f810b022a2b7205cc52b09b200b407f8b8712221e9c5408b391bb209cc05c8370970f00b407f852b09b231d45c3878f1a73057c1674c7582ba0b3c1d6874706821e9c6ed8370970f14ac0a184db06e227544cb8c45170d314e0348089010201d4043832b0652106c21a842700c2028420c8107005a05c425180ff18a6050c1b889cd13a227546ec8c6913f2265c6228a0907360e7413b82731bc202fc34b8851040229ec30e861f0c7a1e8c74c876e98a705740c84bdf8eaa2b2662987a683cf2e6c11486490d6218aa050c419020e07a40f6862b0d9a09440f38d3901421c9c37486e50b8e2b2463a818d04be06cc5cd8af5851a078c6214ac989b22f7a050c41904a234e40508af5094a050c564837295eb046457a4c75894a050c1b989cd13aa31a4622839d07361e843a386030b8e062a050c251117e02844cc874715b61e84545893709d231d269cc15d031236840f08d8316b931d641781430739041e01686fb0e221c3c0f481ed0c56094405088bf13322b6c63a80df1b42055c0f08d8308be1364672882f02860e74083837498eb1bec57ac28f0366097c0c649998b8e0a3c14981b3173e097c0f182ca917f09443c38af50b8f36840898e5482870d0c2e3406180c210640348089010201d420d8427010e10d44cc81e903da18ac36681e7065600b4384819301be368408c814304a7056c0c84143805a1d5c3d48a8115162a146ec8bc318c222fc29984910f2a2d341be814304a522fe295837a84a716c411dc5670c0d0186044808100ea106c21a8427010e0cac03041e78d0e079a0f6c1b70d7608aa0f3c6850d2608a41158623036a06cc4928105016a118400781e7078102e623880c5168d) (ReplayFast.packedGroup 6 0x2f5427c82dd1a02303c12d82e713920c240d2800519a60bfc1888f71076a11942388f62861313e43b282b30cba19a42cd41a589f200b468082e71392096c1848311034a08c43ca836901360e16213852c86d312b46a441a58556077469f896d034a001a188c3b705fa3dc2184c4f905ce096c11782b105561d1c64b8a4b1a7e319c2ce8825105615245ac42e784b60b9c797876505620acc117865d0cd226da173c25b1e5e1d9421e42dd83a613e478a809a83ab1e545ac842d05ba0cd20cfc11703a6021c016813b0306254c4a58c6919be255c27c8767105e35dc73d8df70c1a0ac461a80b318ce16b42d7856708e22e441a889c5113a26441dc8a0103ba067c16d80f11229074e08b81d300de01ec01684f90276075404d875905ce0c245458d1519ea2f0c0c082b1056614d40728467078a0fc45a3430983aa1d6408b87a90d3e2dfa173c02d0a660d7450780f7188a206a0eac1d5022e074c04282e70ece3402173c11703a6021418481d51a02045c037807b005a13e409d882f01662d3417389c9134231e463089df030237dc1d080f70b5e11941a840b3827602cc07283a118560602184c1d5022e074c04284f9027634043b3882f061206044a98cdf18d20ac417380c507410c26417876703aa045c0e9806f010a01ec01684f90276039407b82e71342337c63c8c6113be281c1c2860d074614b42b483ef0af10b9e08b806f00f61a5c4c48971105e1d9c042802d09f204ec6bb82b105ce092431085ad03ba37dc1fd8d6114a90b9e1db847103ba0e842b38f8113c10a761db83b516e1075608b81d300de021403d84f90276303c1c5818112aa254c59c8b6719be31a44a582e705620acc1178b4d136a0c2414e81d4861320bc30683a30ad20fec18841d5805a045c1c581d3010a3e1c1c5811703a601bc03d813b181e06044a98cdf09f202144aa8b3916ce0b9c158822f0d2e25946ec8277061218740ea8585184631ac6a44309981e00b408b813b030225544a98cdf09f20ac45b3806f0cf50b9e01687650ece3e2414e867b04e50a762478287040f128c61141d3805a045c27c813b14e6303c0c1895512a6255c59c8cdf18d227e412d81d3076e0ed41188e2905561d941038f63091e124c1434207805a071c66e82070b3a1a945bf42078a922e443d6882514b9074e09d84f914e600b408b818312a6337c12d895713f231a44aa8b670716303c75881d305ce1d9410382ab039233743ca42078eca1d1c61b802d09f20a747978795040e098c2a48d6f061224d41d18571104a2d62131c5e70059081e37d82631bca081a173c2b30392072c797879483a729cc1c582e71d6204ec27c802d022e060c4a98cdf04b6255c4fc8c6912aa2d9c59c8c0f156e285c15882b3045e075c0e98b910bce1bec1b44a17805a13e412d87651f12285c14e826f1ece179a05dc0c90175285e01689f9156e13e412d82ab045e178c2f385471ade048c1848a17074620942e04f89805a3e1e38d8d48956f13e412d8795020a197c50f897313662adc3b28f2f86fa1c5c2a385e6956f13e412d82b1056608bc55b83a3104a20ac2e087bf1d6b15242f04ab780960c440ee865d19f50b9e09d84f914e6045c0c1895319be096c6348767105e35dc15883a305ce0fec55b4eb1984629cc09d8c0f09f212a40c189551bb2026c1bd83c7199d2ade08b813b0306254c4a58c6919be13e43b3882f1aee18341d1804d0ad20c442b38ab6998b0b8c1e98cc494e729cc5bf4e5f8d36167270dc429093a14b266ec37d0d36292a36ac23d0daa1b7c5a6854b0bbd2f5601681170276060c63c8a0d12a6337c27c809b0eb2397c5ea8e1b0a6a14cc15986930d0e1bf423383c507e2207a539c11702763374539813b030631e450684f91a023d3c04d4b938faa1662539c02d022e04ec0c18953129631a466f84f90ece20bc6bb8df70c1a0ac461a83a30b6216b42b5856908e20fec75a42e7805a303c0be8953129618342b3856b045e2e444ab89f912aa07245c9859d0d3634b4539891306fa0b9c3ca4db7969a272269ec71b11a52c7e38d8eb096031c6c13b467789520dea240c63b0c5e221a08bc09b0276045c607818118f228347a08d8b109d0e2e607802d02761d643888b00822f13e409d811701361d642408f15071606041ae895318f2337c5068a851e5e0acc29a8db700020fc432e8427163d0e2e2408117005a13e409d80f10716326a240c117005a120407b8c228903026c016875909f204ec0c0835d12a631e466f8a0d150a308c15985351b6e1e9c24e849107e2197438486fd103d045e5c18503105e1d9c01684f9022e01a40418b1d0f6e1ed4391872d0f36120433b8d3c822f04ec74c8c3512a602cc66f8c6912960ac41598e7b074637dc3068471060216b433481169e2b3c542198caa9f0b216c1f7888e9f0706dc1154d938336066440f4589881e162252bc6251b25096e119875f056106960d2871704dd02ee401835114ae1702059c0bb018a02cc0c040db890e036c12d4f8193ea18326cac437010a1a946ca4f7f926e2952597c56b0ad22cba4a1c4d907510236661894301193df626e84e30cbd3dee41a88d6844b1c641124f79938e197a2f8c03b02e5170e2e185f09eef2b1c4364f759c2a24341998dfd11113dce6c2837c93c718c431789e293db215c4f64f718736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7940f181e11b662e7c6d087369f2716bc2f1492d8ad601d44964f919ad21d8c3ae837c9f1f026c7138ef8821b12a42138537021a19da7c6ce110f553e2e3a487a69b9704fc21485a503060f346e54f898942213a431ce99010e326a292c82f187904ae4538862824f049c005812a8a47148c1df85249d9b12747664a758ec229d201ac02b00692dc62138b709e5b0b7479641a581020692614c78d185133163ac8cc49a7b12bc69e494389ce250a0f4c76103d13af627a8ebc9b471d546d148bf8e4e22fa692c13f1a4909a609f826899db1f046764c1d827e3072543c4eb150d39562528d588be71d5c2f94da7981e369a2bcc16f0af128be5a98a2e97df002472a428385062fba703c48b1c0d31562508c549f0f15242ce4f8386ae0eb27c0c1b707c93dfe3c087b49ec71b043da4f4184be117a798c4e91901352e2aa8d4b03213cbe27385349e2b1cf45704f0d89ce05341594ed98c5606f60de822a8f331e3c59a87991d632cd41e0847d059d0b1e5f582c716893a2e0dc8b9a962308ac11481b504fa07840f281e3001e18ac1e086e706b603723b8c77116221c8435a4ba59b663a2a5bcc90f16362e92283c4b916f23bfa0c3c893030e0e2a25ec4bd0a0d240e48188731d172e7c1134e6b80e2051c0e382ff12593876254819904ed19de16a86768d431e2470e45598d4202242ac87a89caf1a6c0cd820c987710cc0448f530d1e072c61d4e1f8d1e387a714c1610321388e41989ef119e1b4c45b4e17838e082a709c15f09ce05826fbc6a5155d37a6331888e9bcb13a45dd4ddf86020cba6eac63f04ed35de47f80d91adf08cc369827294f30c4c49387be8ed329e43b44d6188663d4c61ccc39041934fe40088b69837234c60d88f899df0b641b940f981f20732671c2d701f213e4555470184661c041394861932221844a64ac599de2402379cb590e7a0df456286f295d72e6c5758411067d33163a38b44992f2f3c44f4c7b975206325decbbd0a6a3cc42498c7388360412431c8a50c461ab46b188630209102e205831e8ca7227c3298e5690c7218c5184c71829a182a635c37b1892179a61ac1b7036a2cd46294a7d85fa0c0453e4bd5908e0df455d4b6d894a1c3c6714a9b994a21422f7c02107a21f242f74921860e388a32ecbc314910a6e388829a83f307e4278c4e701350a6e54d8277132a2ce467b8a8109e107e614d871101fe19743ab814d0b6a08bc11881f905fe31f4490809a83f3197438880ff0eae05342da823304622f540fc8b6d04ee263c4ca8c6916ee0e8c416853e96db1d5c07f8711153718cc31e8b6c8cbb026c38880ff0eae05342da823304620bf45398bd51412281c5078b3919be311413b82b30f4618cc0fc429b829a1d5c38882b319be29fc3d341f9829a1d5c07f8711053607e41d1882d0136197416c892192420dea32ec73d0f7e048c0eb865d020a1e8c623838483f303fc38889db13c22ce46ec8c4504ee1e8c32e81f9153530ae37e8f0c97ab0d1c5d68f7f07352eb62d788270c152dc624e82d50a6e385c1964b4791761e1c5a24af787220e3c3054ab78d0e3b62539c41b14e313842964a5d84ee09cc12583ab130e069c4c8492193aa37644cb8c45141214cc5d685369007200c4904a17810a394c5f4859a889311241d4472985aa1ca24dbc2fd084231cc2344729885a2a5c638833484af1f7419f41c3878e331201bc037010a01a40e182568b932274128897a84af22743f8802d162a095c58286eb0f65095e44e822b0f5e3cfc32786eb0e85070e01b8085010e110c1e08257160a3d5a01bc7f1010a01a40e1803703ca1aac1658e6b061d00de0e18085010e1fc479f85c9043a00da2e4c7f11e7e2c1412d80690522172423c8af70781172673081e3078211fc37c85c91675170e5248cf717862bbc297841f15a1070e0428087090e3d5c35586c103862c12243c4511c4e15020e1c02d0fe22c5438d80f5090e01bc03d84a714e229240e1812d06ba136427487b30dd20eba0e1cde90c3100de3f8808500d2227401b825b12f604840d981e303c2003c24283c0806f01a4042889d0fe22c540348085113a1fc44db8b050d6e084c0e182cd059600dc01784d91c4e04b4253835d01ea1ca42e149b780d2021444e87f1045207844db862b0f5e1b9c74549b78c9e21d2242c1650b960b3c24286f882432e6c73882cb036604824bdcb051f0618aa48ac49f1bbd22760f286ab04511bd612d8290890f1fc4042816f0dea339416882cf03c60f0424383ac8deb05bc3f88085010e01a4226889d059608a458286f50c31227604281e103ca05bc3f88b2d0c3521ae115822903722b7240dcce505a20b3c0f1897a8f5b107c60040ef8cf603bc34b467b8302061401e886a8af306d40db8ce515b6314a2b8c6d10dbe09ba27ccb7906f512b63df846790b6041221ec35313961efa1e2c12d07610e2e3588dd486d31a243a987a886231bfc184c74d0f4d0b9e1dd83e118f50b76078807902fd096e391872d0c55074e0438e12834b0b5c2a58914833f18ec2ab411788361e52059c09b027613e408b81d3010e2f540cf802d030631e450689531296337c7a08d9b0a6a3c5424e8491083634041dc8767105e37dc4c382b1016616b4124419f833e045c0e98087005a04ec0c18c79141a255c4fc895318d2337c4aa8b671672) (ReplayFast.packedGroup 6 0x1c6c21f4275808e00b407b837f00ca27dc1cc8275106e3e9213ac6bf005a1a1407b8b1d18ae151c2a58b050d9a374c1df8a331492166c2f185650b5609d40bf812d027e185213ac02d12aa255c70a85610f2a32341be856704ea34021ccc02d01ee27dc342836d0d720e6468a8b310d5a114403c842396be06045418de3121a108c32f44519a2a05fc096813f15b60efc58680111dc90e66016868506da03dc5248a8b0bc61e842d587470eaa167c309436d81ee27dc0438c570a960db44aa89bb02fe15842178fa686db03dc0438c570a9615244fb8dd916ce1ab42f1836d077e2a2c3d0874b07310efe68a8c2502fe15847d343998a8e021c3a88ec917221e5409b8561164e05fa1b6c0f702620d142db817f119a254c63c8c69150a0e6c1cf88f70f410a0e2c4889e84eb03fc13a4047808e019210bc25b0e6d04461cc87b6808f037426b82830a1a389c2848047198e085c5a98110842f389c06e84d70a860f8466381910d06033c10b87eb1a19085e16282170f690a0e06e84d70a81011e06e84d70d4600b41bf81cf077e0a0c26c8e270786011c0af8f04808f1c3c3aa882f0f422a045458a8514fe2d9c605893718c230642e88c3d11fe011c42c885710b6228c2f3865f1ca2154c39e428381ba135c29d8e5d05061fcc0f185511e81011e07e882f0eaa1c3c61e885910b6354c255836d1d1a0e84023839c877f0dfc016870f077e20bc0af8f431eb62b640478cc70883034c58443bf81fe0dfc25780dd09ae150426c806506fe037426b86a3077e37cc56c8cc701a636a21eccc991e8d0efe3d08a811ae23c0a18cc7ff11690bce3148cbc85871abc76c42c19a1a08a471981b7036a003c31583c10cf2294a15dc0690309088637b86ef0599087e12881b50e4e0a42108c027024906ee09f817e82230b04745825e81e7248407941038d7e31b47cf40f394b62c5206ec4ff022206ec06e822112423bd416840dd8376044427f83bf077a3be406e87811d62087a06ec2c303760aec08884ff08c20ef46a681030a82123c23e847b01e610642288ee7059e117c1f281c503c2085410883d9027e0c64016871b024e178c2f385ab0a8a037400782f30072021c1698cca863303cc5248a431a2a2cc475e817f06f62a8c0368c7c858706ec27f83190586117a18cc1bb09fe150410a8190837706ec161c47d0e6906ee0dd84ff0222374c16682190a8106ee088831908820f9416181ba888304443da431982223e740888f570222374408887b5077e11045aa82bb01e6044427f82c308aa088a0ddc15104be2b640dd82228577044427f83bf1942093c145846f059e079412d86f5052608441098a2e85170f943bd81b70de9044627f83bf16d60a2c650824f0632097c7a082cf03c23e546d082bb02210c660898318851713fc1458d4c8ae71f6443e447f868e22da1c7c37706e6037c6a7428b88fa2dac27f828b08be0e3c0ae428b96d613fc23e85410ae63d0c7c7847f077e086c5aa848f0a82086410881e10ae61c4c37c8a81159a0a2c34f8ecf0f4221543a38df317f90a2e0c88cc704be00cc3f3828a8df3086410881e5005a1d0407f871316ce302c2f385e30b56341431586f9058606421c7c4ff16d611f42a08573077e2d54016821b1f1e123c2308f41059a117c096815f071e088c0178cc6871f1d1c20c80ff0e261a143d08db915022a1453f8a831bb22d9c6058c611832243440a8c2b0e32235c469838f0f0e22dc3578adf1d9e39043e7894c8ae7026410a8f40871f03fc1bb87190e0e20bc06c84f5071e32e458f85730c193e3e1de8f8e96d72dac0164fa79bc6197a7d2c4ab0d5a07ae0f588d69f4723341994b6b96d610fa246c1b7036618ac09286ef01a212327d0c2cf059a07946d98291052606cc06681249b6f1a2434a837c9abb05bc1ec4b6b86fe13fc5b584510a8134ce257895512ae31e459c8dd918162434542827706f6268c38c87071656070c00f874496d7073c6db84ff00ca1c4407b8b6b18be060414d812d13aa0b3c62287471a661e3a62fc4af12aa31e459c8dd918162a1413b827306f6235c59587a70db60b5c3448ea496d712bc38880f71aba1ab41bd82d70536255463c8b3918162a1413b87070e8a2caa14dc4af01ee0dec16c82d706ee1c440c2818100da021c09680c1059e24943a38a1d18be0a6c2ab8b6a9abb1c444ea8b771aba265c6228aef1e3209dc595870711ae0f543a242bb85260a343728bcb0575169e2d685b1169104460f285a70221156e702831885e700b40dd855b05e536de23e844092cf1adc39587ae92430f946e9872b0f6d115622a82150a81115652d802d00d20b3422f83e50f02374c096862d013a1edc73e86fb174e193c2578d0d0832114422a817f12aa254c4ab8dd916ce302c6348e15121a0ddc2f187070192248404b8163105e3a4c4b349218bce32fc5c8892106652ece6db8352837b18ac58281bc8223078c0f08ca1022109d62578b391bb22d9c13a88151546178c5d98f469353170417489a9146d3e7e3db84510456193c7cec3e50f6927f64fe824a9f37131c22083e50e561dd43c084c71186191c3db48c3844e201c4614259859a0b4406a82589b273bfc13982770466364a703c2911b86381a71fc7831c7d3e66104820d007e077a7cbc36b0bcd377e1be8bd5158e0b546ef886c9f2b)) (q (ReplayFast.packedGroup 6 0x5e45fa86cd07de080c686828d052a18ac0f081e3049e193400783c1006a0fa21f7c02906230c3c61a41658cb20c445fa410f945e043c61a890a822f011c2168d15178601040b280bb8cbe10ec78c8de31e59010624a8c2e8017011c21680b309d202ec24a800b151634540208047085a326c1a8811716fd0d4673a8921026306040c281310e4d010668a841f0f2a197c4e380410262378c60480f10cf5002e51a800a8177011c274870f085a2f7c2998a09140e283c5b38c0b18d231143d587a70cb21d2c05d88d31ca21a4c34a8c9a817719641db83ef11a6228c47683a3073a04c409b80bb06a227144c88a010c5e03c42ef457f8afe23820b2c41b16fd002e02384a7091e1c3c20c87ab0f4e1b4434286590e8e1d2c5fa841b16aa381439b8b89001609347388165051a2bd40db8b1097eb011c47c86230d26326a020cd15126e060c0c080f101ca2d340208f70970b1d9c6384b6b971631ea5abc9d31b4d2d5604a81e104512d4e40d843182d2058c5c4442d885a109c2158b7e83d71c3c07b81eb06f510b6023842d08622dfa2f2c0f706f617940c04b2782de1fc440d47cb8a921f2a367c02d01ee05fc4aa8b670b5a347436785e2963f0ccc3df83130a922c262b5859895ff339477841a581fa0692559cb3916ce09cc2ef86df0495299e47f87cf11f9294e20d8534946b00b43878d751811006638784a501ee060401e83c714922a2c7ae85e3125e2d7c31780190cb21e121e3c03d16622f0c1bd83770a6e14cc1e3801701822fd2509c12d030205822dec07f1e21090630f8847156a270c6618b41115a16f412089be940713a46558db493972fac02e83a910de21cc190494d91762f723f9c78d1cf21fca490c0f11e3510a6214841d020913ee60f8a0309f523e624a84a1020922563c687f310d7125478e47f38f1a14cc5c2853689672d0425947e78e8e1d6475547e3875a157c30d87e319d11f2659c8dd916ce09cc555837b0bce178c3e485570dbe2aca3c6c41d180117b607e85ec8cbb129438785370cba179a3c2c0c30dae2d223bdc8bd1b661dec3c68bfc8e731bec73187388ef722544388ba48a171c4407a850a8ec7015c57f46ff8e921bfc3d3475d830a060403b8de28da31d544974613888e0cd430983328b7f04cc5fb870317210c6673e8eb30d4e096a16ec8290da234bc2b4837d13222b8c51b85bf0bb2175439a8599146628a46708d15184a30644f48ad3063206ec16e8741827205fa16ec37d136a169c186843505ba0cd444485fd05b62f5468888f886331b441db84e5083e23ec44488c706311cd6037807b0b4d1be601685d5096e1a342ca80471a5e00b42ec85b1167e33845698a2903d230645198d150ec21be42ff882916b205fc393c06f1be91be63468f551c06137c272842b0cf6197a32ac68d03d2195237bccdb1a3a16bc25b45ef8e3609dc2f785e68d7303f40758b4c88ff0ed416a84ab11a611fc1b946af8f1e357a351c80b175d1a0e4508b4485db377c1d98bd48383035406b8293051a2ebc39682ed038113b62768b56888f10b422346398b5a1d74305461385b22332023c09b008d167e4868aae88e7302c5b38dd9095e1c6c07f83770bc63e4c69e80c908e616b445b846f88de0d4a2c4ccb911220ff403081050b3a151c31145718ec618e22a9c7c10641154642f888e8a871834305856b0ace16b45c88bf70b3a03ec34c85a68a7715546a5810b15b1135e2a48e4e890f1a5438487a088df272c572443f9c0e089a211cdd9167209dc1bd819505a60fa21f0c181030a01e477d43df86d21e9c3d5874d19150f16118826c825f04d40978b4c877f381c5d2439986820f121bfcbdb01ae0ea21b6c1e902722d22162c22910d61142160ce2305d10aee0708bfa850f374c7308b0484eb2c1435582510de90336126828d019a0b3a029cd0d05a20b34517805304f609f439b421783ca078410b41039ba62c143558e6104a2084c37a40dd88aa00340f08dbf00a60b0204bca130af5011e0e7804701ba135c585404781ba135c023850d0a81011e023802d01ee0dfc03280dd09ae025c13a82870a82040c243848f122e10fc26c83c3058a255415d825787c20f7c6ce825718b22e6a162c0f70e3611746ec8b6718162a8c1bd88150bce178c38c870700460ba44d38a351386330c61985c1105604dc53a4275808e00b407b837f00ca037426b870f087e12bc69985d30302061409b806905862a045af8d750d0a09d2161cb3916ce302c13b85e70e32235c1ea8ea285373c1c5334275805a03dc115822908aa07940f18d33078236d40dc82c310d60c3c3c24097877e0e6413a8047005a0dfc03280dd09ae025c3a3892f1cc62a0454580691bb234541148455058a0ae414d409786fe011c016806507320efc13a80dd09ae108c344869506da03dc4fb846f0f4e1d2c3aa8ec9024614ec4aa895718be376422a86ad012e1e5473881c51d7914ee0c08f191bc511be07b8a8115162ce46ec8b671a2a1ab42f18181030a3c6409b81311bc601a410081230ae21152211c37f008e00b40328399077e03dc4fb8b5f15022a2c68a8dd91e321ab42114455845608a40da845183c60f021b6c69f06d90efe13a87b51eae00b402380f701ba135c1f287b70c9e343411582c5057211521ccc275005a0dfc387871b1cf909d6016837f04ea) (q (ReplayFast.packedGroup 6 0x2f342a089170e3610645a1847d08f614a40de812d180205f45f48d66837b300c1d841638fd2058c5c041b9867237fc0774163805a2dfc61180f7094a058c387869f16be192c5408a8b1bb2345454f83770302146c1a08dae82c700b45bf8c231676270c61c84a501ee058c38d84d3037a06e426c8bbb0c8a399c504806f1bb2030416141bd805a03dc096816f030206f42398954837329a41d68bdb06be0d8418a833b066e0b1400783c10d6e06e436483e8837b00b425280f70bca06041ae895509be139459c8b670bdd058e0b184d919ca35f40da80691e7222740de416394d2058c582828718b3084c79c49c397da2cfa446cb59138625cc55a81df07660ffc4464bed805a10dc07b84a5185d1ce63a38db317da1ce40f28ee88a531fc40b782ce82c710c45c48163049a14a47c082ce88631cb439183e518a62c142184b63893a2d8a088c11114b6096a61cc02d1846129407b80ef0a1e30e45048a0d1bb231e41bb8341075a00b461180f7025a060261ec0bd06a530e620c8536939300b407b84a5083230bc22b8c3908c214dc6bf8a09141a01ec6ec8c0b18f20ddc1bd8d3b0e4e26b44e482e906a620dc6fd4c39883203bc617c0851afd0bc61d4855f19ca0bc42584c29805a021472949f1805a16bc45189f0980330040be4c21805a1a942a48b7d1a3e34da600c02d12aa255c5b38c371a12330454848f389be23cc4778105106e222c4868aed119d2fee2cd8a3319c22f0c569853111e6223a5facf15116912b642b84ac92ff36144bf8a2297cf37646058377119e20dc0a148e9911223a44674bb3846208bc5d94b659af22d943834bcb8926127c60f4bc190ba223a5c3c4df02092d4e5838b5285730ae41114801962e23e45b188f9100204125b1c42b0a6d2d2e5f8853283cf11140f34a93996a2a4a588c94b0c0d2c3e4e28352895712ac24c879489f3005400b84f904ed0bbe20c843717522dac00482ef03662baa49cc1c700e615ac49c4b0b8eae32d43d443c58246197c0cd83c490031374299446f900211ba385c70b1ef6188a538c86f121d0aee20f8a70826339d415d8130912b34545e18c4d169a225257ac6931d912a7e68a83c7030129f612888c2926331146ba40538f02110c0f18519059a0a1c02985c883cf078c28c8dab03ce0e2c686893100a529ee3528437187214da529c293049a027c1498a35088617221e7c27904450f361e683cf1b2928d61498295049e15ba077c443089a0f0205bcc4d1a7603ba00eca8b150a34546708183030a30842ce80b7003a2d321b9c32f07120dca498c1b71b89246e2cd8891111e159c1e98a7c87eb0fd41fc83331d82223a36ec8d711a61b7465c48638326063c0148b8a82d30a5439b81b7036a05a41f2881a8edf138c529475d9a320cca399c7370526023c128824f179e079a060c0c1016e0dda05ec0bd01920dda389c6c11ec11ac6128838a8cf7311449846598ad21cf231ec22117f9038e071813302fd18ce17e8be68c6305742848d4d161632842028bda8b0f10e41fe839b0419149659c8dd9181609cc1bb88d30dc202ea289ce4311a9126e13982771af22a7a21dc86f10e2161a151cec911e218c446840ed96c61eaa05fc7130a6e283c62287ab0f4e283463c8a09167202fc6078272817f196415186db08da303c0c080bf14b903861db83b30e2614dc5078c450f561e9c32c8cb51412302c59c80e104e209cc31980ed123503865068c790876038405f818088771c4c5078c450f4e1b6c3d586591412302c1258987132218c446b43ef87a2007c67c439b9cd218f4651435b85fe01c41994221859a0884245825883db19842cd41eb893606ae1188272830f28e444f8e3f168905e6358838b1b661e0c45d8187044d059607f871b16723764605827704e60dec69e88d70dc218fc7a38bc10b09045e1ce85ff0735043e1ce839b105a052c59e40dd8f2a0eac05485b1170d02ee23880c50755000e00182d716960eaa046c4e90a4900d601680f70e1e129421680350ba603740c08185007a02ec3d5810f03d6235c00b832b15de023467b85930bcd043e4428b7f010e1fba06ec4a512aa31e46ec8c0b141a2a1472688d711a614cc3d587a70c621b641f68659103d02ee5408a8b1bb22f0c7a683768017002c0e78035996a1c3c216841d0f562a2c68a8bc300821e5432f875d01e224846f1806b18fd002e023800b083e10b401a8b5f151634545e180410f2a0d443f740358d3e3022005c00b008e1c3c2168419022e2a2c3d587a70d0a1d1c32c8b7f0836059426c84db09ce14ac08280bb12aa255c59c8e15006a03d458082730c66033636d8622806b373c0878c43006a093c61482cd05260a340f081b3036e0d6c00740359b9e03741e084550e6e06d40348bcb019a0a340078251006a1ccc31541658832002c3878047022e2a2c3d58b7f0f4e1964579842d02ca118424a80411412283459c8c791e3205e443186590d0a11540348183027e378c53d81ab0edd05e602380f516021914139835d0c6600f474b4165808e1064005870f022e2a2c3d5868516fe106c3d38747085a1e5405d895718f238545068533091e129c0b2810f02f207b4115822908aa06cc0f081e50a26003c39b835b8c560d6c3748b0e82f3106438780470f561a143d38747094e106c0b2810f091e196403487ef18ea) (ReplayFast.packedGroup 6 0x10022f3c0c301be0d640968a2f02fe1a14582828712a6255c36681c513f216740b784f39052208c0f482be86b300b453483ad01a208445c485c91ba60b3a170c02d01ea12945f680c301be1064077844d08c2093c5938eef05c211741ec83590dbe05fc367895518f22d9c6058a0d0bce234c297854709e51b7e0168b27025a04e440d845f0e8e0f940e2862d17e6139423d868d03d228a451f8d67152111ee0168d5317fe2fda1ecc02d049e034423d8211024a040c76186f485c300b407a8bed089a2c9c07784610832129406180df0df61c0c38a8aff08f60d641ec895512a6255c63c8dd9181630644868a0d06f614bc27286df0c46198c082813902660b8449246df8d1a21643b08e028cc700b43118cb9020a233c17184f391e21bda1eccbed01de113437d8aff08f62c9c06180df183a05fa16ec2dd1a0d0d664148823183a05fc4aa8c791816283429784e511de233c4198c9081eb030c08f8e0509620c5c1ac8b3a8187198c01680f5006e011c04280c31606248c38d84af1ca6255459c8dd916ce13cc13b827306f6358c2f1819905d21b7c1ec89a68cc700dc1334593805a128c38880f50a6e2efc5048a0d141e01bc03d8b6718f231142c98180806f00b401b86630e22030c4418b7f1aea2a2c68a8bc316c22452441c02d006e198c38880c316fe1cde3228a8b1ae9198e3318b7e8b2f32d4106820b0d4639a40ef804d0b2d1a8e106820b1cd219a42cb4663805a198c01b80c30d3e1a8c27084db0a561cdc24e8ecd0f2a255c63c890d150a35d43d486fd0e121e5e6f4837c8e6f00b47088d75151634541a88f890f291a8e01b8663091e030c3cb85ef0d461274248873700de01ec43f83eb16c228d450786fb126121fe0168491093a3b3460f865f0286254c4d88de318d22d4239bc02d006e17bc694864b0832107c37d86fd0e121e5439b829506fa2d5432b86348d4700b406186a3006d1e5e0168037018603dc351ce111aea2a2c5e185350016213a331c03701861a8c5bf85d3805a136c270869f0c8a28cc5458d750f521bf43848e110f2e00b403d806f01ee191456b85d30e4e24942dd87950c46282421586631bb2222c3ccc3d306f51e5e01680f71afe10ac3ca81ed83da0df23c2c437185d1a8e3518b7e8edb2e7c6d98a348b2700b43d587a70d0e1a4c2c987850bbd1a8e01686a3006e030c34f86450a661b245458a0d00f62d7c6ba87a918f21bec37e87090e8e384407b835d1b6a04b46f181230ea230d414a84cb0f311a8e01b86a316fd1c7e016865f13560dec2ce85bd0a920ba2364c02d1afa14cc07b8a0f188a3e32351cc8708ee3842322c02d178634541a885ba8b6729d40de4037806e2dfa0bac1050cbe1cf451e85c11d6900de01b80c302ea1fc4611819d094603cc23b84d909d22c6c59d4477985210dc666419d8e621eca0bac02d006e030c2d980f702ea128c6da895518f22ce45068de10f02067426c84e109b611dc31387af17422c12313c6fb174e09cc116879688ef10dc23b419d827e399a0bac02d0b6603dc061813f006e1cc431387810f5e1a143518085185210dc322895512ae136427084db1bb230dc105820d038a065416682d1052a09342478175007606744b6847d03bd067660f819d07a22dcc00346a38e62294c0298b9e8c8b0214614843712ae333c61b871e8c4f00b401b85b301ee030c27480f30bdf021448f45b3806e213a23bc02d12ae30dc4a9894b12aa2ce407a813f010a1a9454c8e570416041460f896d08fa188c0ef85ad0e0a15ac23b860688fb255c4fc8e2c84b3096431486270e420be43d74037806e2dfa1b0c6c11ead00de01680c3184603dc2528bed006e0d846808f5711b2059458286e712aa34940c04361805a2fb425280f701860d840b289551b690d863c08bed01860d8426c8219072201a444e85c904b60b3414782131ec10e4601684db09c204fc25280f7037625544a989571bb2302c4a589f906ee0e441c4847d0b66188434685671ace165c2a58dea8b6700b407b8dd906f62d9c09f8bf7066e1c0c38a82e50eda1bda23ec02d0ad624d466d86090cca1b5c36e87150ed908663c080ef049e1e5c166825b04323d821b0c02d17da03dc061833b00d201bc03d835f083222742e4825b051e3d840da8213166a0a1a1afc4a50a5e28245058dd918160cdc48686210d1a2f046f5433b805a129407b81bb12aa255c63c8dd9181627e45068e4d102a0dec29782bb085a04145a08ae5134e388c17487bf0a9615a42cc4037805a308c5f684a501ee030c2748339006e05945048de4806f1fc419d809f083203bc226852f0d1600dc5068c7912750cee0f28f3f18b22c1219cc02d09d2129407b813f105e29d40fa806f00f60cdc4ed8a09074214bc15d842d02850cde0168dd916ce0ddc5fb83450e0621fa0fac4e9037607d463c8a0d05750b164ed89df18162bf40de42bf805a15242a38cea842f14bc79b8aae83eb04fc4178a75037625544a98c7918163064506852f085a06f60168d530e2a394447d8883119d04860f18c43042d027e3f88e71013e1724090416385160b320a7c6a3057d030e611816300932dfc59f802d008e021407b86a5037a1c3c5af8d6b15022a2c5428b671a2a33847ae817d0a96012401685e3018628044a8814f1ace16ca0dec02d008e1a94042850903ea)))) (q (q (ReplayFast.packedGroup 6 0x6ec4ab8c3700a6136427084db0722381401d80950d4a10dc6e5820b0f2a11f475b40959b7e08645828b5480a7030c06f85ef0676381404a81e11b0e2cd404f40258002030c06f84e90bde340402980010186037c012802d09d220bc09f8a7500de2fdc5248d151b69047e3ad860a81eb11ec20f8662804b00b4274882f027e29d403d806f0e061c543118735124a047c24a84a1004a2be457e8b6718c203d208fc4e9105e29d408f852f057610b41628105069e0e8208fc02d1412281c5b3894b01eb17842c78608813f0a1c111828504f2058a029c0c301be000427485ef00a6129419c87f1023e027c07a812d024a2c1435b825118a605d416541258fe221d479f82811d1d03d6274817f12aa254c4ab8c79181631a44fc8a0d11ae0e8c29782bb110a33ec568409f805a1fc406f84e90bde1bec381871510ea1a1458286b704a2049404f80f5025a1fac0bac1e30426147c23c827481eb12940bf895512a6255c6ec8c6913f220541d18cfb01e9049627485ef160a1fc44c0812314ee1dac092812d1bc60b3c3f5801103c2078c00784850a3d049627487df02fe254c07a8c191a25047e01680530672129427480c301be2094415811f0b86178c2d5826902fe255407a8c0b1bcd047e01680c301be17bc37d870310ea1aac58286b704a203d40bf812d18ca1fac0f08b2c81eb00b4252895518f237645b38a0d1c9a0ddc29782bb068a10b40ba409f805a129406f85ef1abe314c092812d002205fc4aa895718f237644fc8a0d06ee14bc15d842d10f6050a029c0c301be13a42f7811f1c0a00ec0f080530fe2027c187868b01dd014e01684e90186037c09f882f037607d437b895512a612542508b6718322fdc012c02d0e061c54465862308ce23ea000c0c30002146c3c08a69121e38145f68053043210c43d786ab0fd221f2000c0c301be03d45f684a505c21364672844d036a0094000806900de360c583889d12f6071434282750d9a367417d8b3b0ff216cc10b841f035a0b8c23d41ad90b2159c3b08a75078e26f2012cce5089a05bc3f8809f0c3607840f28b2c800300b41708ce50786136407a84a517da030c06f8001004a11740d6861d10b21d8437b8c1b17e604e409988a7083e07643ca41ad835a107c23d81bd0e8106b62978663141a04e463c817e804b00b4012868d10b2159c3b0890115f62bf44fc8c611c1d009601687150e0612945f680c301be188c1be892712d226340d682dd0a5e107c7288105037a05fc0718139048a24945c8830d004a0db41a589f31291009641982e5004a27621b6cb591a5e12dc47d8aa515f906f64aa8953181630640de42dd805a1c0c38a8623094a28245068dd916ce31e41bd817f01c604e42df89250bc20b942d782dc800300b41708ce50786136407a84a50186037c414882306da11743df89af0b862a44000813905d2256c0bf436d904620a407a8bed05c233940da844d0786136406180df07b21a3442c85670ec20db420f8401027204cc0ec8b590f2a20cc453872e83b300b42b38973169a07642a58654880300b40bf895312ae252c4fc8e0d0c0d0db601680c301ea2fb417084d919ca0f0c22681b507b21c5438188231052129406f852f06da28243df86f91bb22d9c4d7837b0bc2152c17443d9805a1c5438188231052129406f82bf06fa2d64419836d083e39444678af315de345467b817f0bfe17821b6c02d10661c5438184a501be085c29786851412281c506890b1a1a1f2c63c80b5038a0b941b6817e85c303d42528bed0186037c170806900de0f6444e85c912f614a436687751cc20b3c5a981c5025a12c43428031067e2cec17d87f90b66179c17184008bcf21642b387610bd50b8e016871500f601bc25280c301be188c49282e3085a107c08284df06920ddc4e68b7718322bbc0de42e3894a085c26f82e28b6700b403784a5105216cc2008a9110b2159c3b08cf70cd916ce03d806f094a16cc42c85670ec22a7c4de45b3805a1c54414835906fa0afc2d3842d083e2d642f08e51106633dc2fc43d9805a0b8407a84a517da030c06f841901de1134230824f164e3bbc1ec85b30bce11744e44663805a2fdc23d8a4909ca32222f3c0f517da2c9c171868d10b2159c3b085e7183a18322f3ca4f18c2243457e8e0285c700b438a870300f601bc25280c301be169c3118927131a249412381330cc614bc272830d197204142f385491d6a0b8c4fd89e48bcf00b438a87030d9e233c5798aef019631842f346cf805a1c5438188a311d623c451884b70c1627d43eb4663805a28245038b67127a252c75a85e7869a12dc30445b3805a03d45f6844d164e106403784a50186037c41485b31522292467b8bc315de14bc2728ad08b6700b407a8bed089a2c9c4118829083201ec03784a50186037c1ac868d0ace16cc27288f30f7e15245be8d1f0b2916ce016868d0e0603d420c84a5042d0d6601687150e06208c41485a7057e0df42f08b59148633dc419890d15de23a2170c0f517da030c17085b302de0d622d9c0f517da0b842f384a50186037c36f895512a631e46ec8c0b183228341bd86cf094a16cc27286f70cc6354a37bc5670ec2336a2d9c52f085a107c2d94663805a1c5438184a509be139433146df85c203d45f680c301be05fc367c12d06b110060168bf708f633dc20f84e510b6) (q (ReplayFast.packedGroup 6 0x1a5c4af81c701c108061458f3f0f5e079444e8223036a09f422c8403059903861028ed1041501ae005899b181212944428019803216fa005c00b00d6026c0238a890a1a1e043da88810dd61ba416782cd103a01de02d853880d701dc0058047133606f46078cb5013617845408b3916ce302c0e784af15561c6c33189ef04e61c34478855708ea1b8406389fc801701dc607899b094e3024005806b017e282472a8b82817f06f459c8dd9181635e407381eb06ee198c2378d3e80d7129c0de8c0f1b36141c5048a0d167237646058c7904ee35e41bb837b0cc61c6403580799a7e38f42c2400b933630240058077037a303c03c851b0f960ebc50488a11816198a03ccc0900ee266c5c1803d894e06f46078e551412283459c8dd91816059463c82730bda198c2258de30dc226247a3400b80ee266c25381bd181e002c4d788850302061427c803d0f963bec589403d807a129c0de8a09141e2ce46ec8c0b188a09dc0608b2b18aa0802005c07700162e0c607899b086a158c150400b80ee266c005857f1706129c0de8c0f086a35640708d7f141e02fc0368079188a0d74640896f0dfe04cc3a78b488017129c0de8c0f0016038429b80bf1412283c1ae8c811672311409f8273165625bc36d868919e101de4cd80770552026c18c42a9808e026c134850d07c60c7407b87de80ef266c15483e1086e30242528537141a31e45c180f70f3a0f82035c0f71bb20dec1bb8c0b02762054726834502f6112c770806b00ee2b8c4d68e2305d20ecc41b8be711ae1b4c69f43e18d7e279c13042a9933630244e48b8301ee12944428181086a0f8415486549393302407b899b094a22140c0812d0b7e01a44d782690a36270c3c786190b5623c40ba8685196a292440d8bc31caa2c1a4e1c0f7094a22140c0812d04d20eb41a0837713aa27ec62281750bfa1e9a442c26912aa31e46058a0d150a235c29b88850bc126be25280f704d200d429b8a09141a2d9c63c8175030216ac692457f8afe349a4c0c3ef1d7525ee3a8874b01ee13a476481231cf21e546f086c906ba0d0c5048de31bb2005c1b8496f8672342a4adc30f05a2357c56e48cb8e623aca1f0c53d141a283c63c8c4507c2232a4a8c0ef08a9123622f81e5091924ee65a820a926b28843114931861a0862497c43509223aba184c369125e1a541be82e3061124be3d487ab0e9a2452493c1e504450c463c781b30621242648487a89243247c6db8918923f0b8c7c549198f521eac3a4874f122b0ce41be490b87f2223a484c7ab06723b22479cdc518a523c63d58b6902e9232e1b483df05c6232a477c48705c60df2475cb171d362c4a15cc49d02850a2e1f2828b036e0ae2474c3ef0669232e19c81229107131c43dc09b0a123532150c245181e30242518537141228345078b3918f2311413981810f561e9c36d86890d2a0a84678469d83361a74106482184e6039c3818c7d17660dc240cc7030c251fae0418439181e36d44ab8e1512a631a44aa8b670e0625bc30947df810631023ebca6716b11f2e25187c90a6614dc20f84fb08da11ac5bd82728f9310ac24f85368f8b1afc43a45e58f6a1c84440402d8bca00b20b2c1650059142e285802c8ed72c04016400b801600b200cc01900591d0e490802c8d731ae401640dd81ba00b239acab300591cbe3e4802c8e373d74016435186a200b20d2c1a500591c5e695802c8e2b1f2c016465d8cba00b2388cb1f005916262c4802c890f121c01644d789ae00b2368c6d1005911ce239802c8c7318e401645bd8b7a00b22f6c5ed0059150e2a1802c8e1f3e5c01647099f0e00b2108c2110059169e2d3802c8e0b3e4401642c3858600b2381cf930059049e093802c891b123401646fd9f4200b236ac6d500591be6615802c8dbf337401646cf9d6a00b2355cbad005904ae095802c8cdb31ac01646639a7a00b20fcc1f9005919565b6802c8bff285c01645f99c1600b22f5c7c50059179e790802c8bc7292c01645e196be00b22efcd6300591776497802c8bb73a3401645d9922a00b22ebc90900591756766802c8b9f3c0401645c99c7200b22e1ce3b005916fe729802c8b6f2fdc01645b39cda00b21b2c365005916c6720802c8b5f2a4401645ad9cc600b22c7cc570059117622e802c8ac7346c016454b8b9e00b22a4c919005904a6094802c8a8f1d0c01645299a1200b223ec821005911e6683802c88cf35a4016444d9b0200b2218cd2d005910062eb802c81ef03dc01643d98baa00b21e3c5d900590db62ed802c86bf1c5c016434f8e2a00b219dc54700590ce6384802c861b16b401642f18e0a00b2172c70300590b8e37e802c81d703ac01640e981d200b2170c5b100590396072802c858b152401642878b6e00b2142c5af005903f607e802c81f703ec01640f181e200b213ac54b005903fe07f802c84d31c3c01642458e2200b210cc5dd005907d62ef802c83b3178401641bd8e3600b20d6cb23005905d62f1802c82c72e4401641258ac600b2000c02d018600040938c22813f0cfc65d82f0812b30647aa81e880a720a42b489ec8003000459f4025805a16b43ad8d1c8003030c06f8001004a1e0404f805300d20214037807b012a38146d2812509b208642e482ce824b0d7c20c889d04b6236204ac09503c2206204fcd0117da308a029c0c301be) (ReplayFast.packedGroup 6 0x11c016800b010e061463c8a0d1da605cc0d68d010e6210d44ab8e15066a0f2c4278e21092204f4005818518f228344ab890d008e34a458b84d9020a2e8455e8b050f5e1d1c52c862d108e10c469188890f9e2a1a0b9c243008e00b40058087030a31e4506843512ae385419982fb066a2a144fc81ad1caa35646948b170f8a128426c8f7d0f2a0dfc5ed89b313560c24680817300760c4c3dc8b9304db09d4175402d967e090c023800b005a1a7c2f08a8b04da3bf2150c4b511a1017647e88c9111500b61218047035a0a84680813d06ba002c12181ad1a0204f4016817d18f228344a9894b12aa2d9c6ec82a1008e136426e84e3184623ac1bb8b63138e0d043ca805d075a05cc05a83530f7a1eec38187fd069e1c12016c243035a0d9c680813d0542011c005807b184600b477e818115e6255463c8dd9141a0ddc37f834d058211ac1ae42c190022b945b188eb13560b021c0c2bf0b390d9e121804705420d9c12181ad1a010a86121826d808e129461141ad801606b412285e9167e002c0d68243008e09146ba8a8b1a2a3c3c5408b39094e0a8413941ad8486011c0058381010e10d40c2895512ae31e459c8dd916ce38544fc8a0d066a0ccc6ad8ed3035a19f42518e21085e0b5c29684dd09c604143ca826d19e60c1c34c868d0f7e0df4178870284db011c25188211aca0d7c646826c8cfb090c02383810016021c1e8c18518f228346ad884e835b011c427877d094614b426c8ba11636243c58281ad0f5e19f45d34381967e090c023800b094e06f41c083d1027a1b8420f875f00de01ec5ab8a408ebf011c20f842d037a129c005817d12aa255c59c8c0b13f207ac0978bd311ad1b8602384a7184613162398c5a87a3129c3be8c23167602fc4048955142618621c0c243008e129c1c083d10d8504be005833b04ea011c2538795191a04bc3b589d302f90f46023841f09d606f4253800b00de01ec6188a408703011c27581bd094e002c2988a09141a2ce463c82731e1e0a8611782c284870f4407b8243109e026c21b8c0f053a2a2c5418bc30f8a1b82121c3d101ee213c26283d101ee026c607800b010a090c1508ed7178a04b41c086e38fb62382262c3d1098303dc6114243848613ac5058f4e848710dc60780f101ca002c3528085186e27e41068d850416090c0e3869712ca16741b6840102c639a43af88a518aa1b8c57843d18f0a10e400586a5010a1f2c0c28ed512ae30dc70a89f908d2083410583351d9633ec0e383d1062639a44b089b089132dbc2a08d4d194213042628409080a2f945f5880f09111f2e3c2843900161a94042809b030a3b544ab8c79186e38544fc8a0d08d22a6455383350e1234643cf8b948f0b1e1459f47c589ba125429847858136002c61184a50f091b8600586a5010a30dc486820b1122072441b8b4112be1b823a0c65f0e061cf239ac73102d11766056826485bf10d44978c7d09be14ba16dc2df05b60f4c5a689b51ee90b7e32f810513661a5c55e8f7505be211a098cb61001604c42ec85ba8e4f091432542218f02259c1d7890f17420884340862a8ae72d1448385728dff2c5c005806f0e4e1a5c4358b128dcf20dc32f46e180161a940428c3713f2243410685bd191e06c203bc2cf00ee0b32350cd51168912f65b3873505c207d2005c00b193512066d987830c56212425e8903192d020e65a8433010612040c28d2906720b8c4ab8c79186e2a1410587a90cca0a9c678457d8d7a1df43d78ef30e4215f451c88b90359197609982e10c0d196e2278aff179d18be5fc8c131cf115fe65a89090fe50856227821516b912163158db30909158e29a853709ca3db229ccc19147d0cae252826904c619b432e8a49065635ea27cc4a506f5120665a8e6488df1df43508f3e889727fc4e2416782ce3e0a150c0f101ca10dc4ab8c79186e283458b8f4f0a6e137425087951dc20a82154cb590aae215c240429d996a1782144ce05024108061348f0a82f7169c183847880db01b43a041358c5e0b8449285a7143a196c2ab88331111002e0058b8280d7228c45285c08017002c035809b008e266c21c8c090402011c09a80f701061fc40b687b50d0a220436686e70c3204b40bd8957121a2cca100cc0900d6011c005899b026a080404d850909aa0c62100c99b01660c640de87ea826b03dc0238cb504d23992035c06b170503862118a0880d70a744cd8c09094a03dc035843504022c343fc82890a6e282459c8dd90bda0ddc07081bd04e62ecc09a806d187d038660480f71336129421a806b053a08041448537141237641bb837b05b217b43568a0d18f2282c61b8a071832002c27580e11a010a2658687f102de186430d88110b021f8a070c0f70106112c77d812f12ca038415281c90cbe229c1a587d6840310d414e899b1812129407b806b001602cc27487f1007a14bc5048a0b1bb2385440a85ed06ee0d14658806901062c7410087c51e7e0a24493429d9706266c60484a500d6002c154829d0631116630388f70c11113607b817f01c604e463e8cca87c337645b386ad06ee07641dc80bd050a2c3a154c99b094e06f4607843519a235642268a09141a01b463c818102660b0a14ec13d0ece13ac21a8d5906ce33f45048a0701ca03c4041806d1816337c60c8a011b1e0ac44c38d6d053a0922150c65f1682))) (q (ReplayFast.packedGroup 6 0x10e405885411a9a123c6508ccb080a101c169828913f209f476582d1059a1514258827b04fe00e2144c0f713a2255c1bb839902fd09f601683e50c5a1d1c02985091a9a32841f58001008e10e400580e501ee123c0e6808718421a940908e1513f20ccc2cd8e2d09862cbc0bd847b02660d6468e4121805a039400080f70016021c0b787f10c3618642b285ab01e210d45f684a5022221d479e86fb06fe05d426c8c891491044600586850d6e166c4fc83cc81e31fc40b786190a12357477388111529014e072800101ee002c04384af037a11742df895512ae34546ec8b67181627e42f6837702ea1c64383866313460324453843d082a014c0d4817a81cb213c01680f1181e03940908001039e10d40058087026e1694090802d01ca03c46078137039e000424a8111027e10d400580870d4a3b5c4ab8e1513f22434136c33512360cca09bc7811cfa1ecc12d86730ce2303449540f1826e04840e7800b0002021c07881bb18f228346ac4137826e213a0d4c00b010e1a340d44137800204840e7800b010e10d407881bb12ae385419982ff1d260cd448689f912aa2d9c072802d092a246c2d786850df63d82078c001039e10d40058087026e03c46bf413781ca00b43c08121000203cc160819c81e3039401687810242073c00584a71a0239f43d985ef04b619cc48e40e5824200040e784350016021c2748137027e20bc53a86c706020bf417f826d01ca03c434b827d0a5e28245058c0b121a213c6478ad105ca048a13ec0010242002c0e78137027e021c2748435105e1b1c17f826d0e860bf4435884e84db002c09f808709d210d441786c705fa29d421881bb004a254c4ab8c7918d238544868a0d07420cd4297846507961e542598c8f06f904de0058001010e073c21a812109d210c413680f11a0213a421a800b010e00b43528f4f07a2171450581371bc630dc4868971041632fc0ef426d805a002c0008087039e10d409084e9086217bc14480f3080209f4096817f12ae31e4136836684fb1fc4168868b0596147c1288403160a18ac608827d10e909b624a84a1086a002c0438e1513f2243419a83330ac23a4c65f82ff11f2197c51389ab0af61664162826c8863303c69444018d6e06dc04e82228513078414443cd9416255c297817f09b204b41bfc3e518a50d9e506852e86bb002c0bf895318f2252c506852f09be116432f85691aad06b60058435121a323c65f80871c2a0ccc42d84e5060a22242978833140e28345188c1918f223f447d860302fd04861e6837f005a0d7400081cf086a002c0438367035a1e0428d85b918ee037c096812105a106b621a800b010e16e463b853701e204e4505874303590f36247837f005a0d741b383cd0a36040c4278f6104b6153447043cd891e0dfc1ae8001039e002c043802d079a037c39a84a1092a10c43ca8743189a15ac09c895312ae17144a589f908b210042cc443181e210d4005808710b613943d685c5141604e470a890d0e860cd444489ad1edd0f3621a800b010e0614694895512ae139426f8b671c2a243419a8cbf079612cc3ca8c8f06fa0c34172817486ff0f340e7800b0d4a000421a802d06ce10c43c0851b121e21541bf8d588863002c3528435010e33447a98c7701ca03c45058139169a385448689b5066637f444743cd805a0d741b383cd0f02146c48783af00ee09441278cd71182213a1efc00b0d4a10d40438ed5030a0fec76e43cd839e002c3528001086a0f341e883d3109e03c4072800b092a22543ca8a3309861d0a1e9c00b0d4a10d40438ed5030a17bc4ab84df186e27e468c43d18f1a216c1bfcd8d14150d9e0b787f10dc6186a1aec001039e002c0438c0f07a1088628d8220858310e400586a5010e00b46078db11daa255c17e82ff186e38544fc8a9904162a9c19a87090b360bac3348ea8800300b40058001016700b400580c304ce049c491402d805a002c05980871d3231e4506817d94de026a059c0b3005a308c07b8e3518f228340b9cd9b013502ce260802d0276002c059869f0136060463c8a0d150a2d8418487ab1cf23842059c48f005a04ec059817d008e06044a98cdf184605cc252873106ba1ebc58282c11176241a1aec04701661d1c3bc8a59113206dc11686f485831cc40238b0511762e8413284830a39090e002804b1ee105f6016813b0166002c04286a502fa255c61b89f9184605cc1f1843709ce082c0e481c70b7a21fa0b9c4a3013500b60058243008e00b40788173010e10d4160835d0a6e31dc5058a0f1df627e462283df06da3c4a1aec2c10486011c0b984350016021c0168c0f1a0204f463b42c1805a03dc4278243008e00b460782c11a02002c34f8173010e03c42508269189e31fc77d8f7c8583123c121804702e610d40058087005a03dc07880e501be2f144ab8c791c2a283419a833305a60f2c17d8baf06ae14d426c8f7d17b617c434b41ad9c2a26d44d683351eea0f4c7b74173898200b61218047001600b40438435030a255c63c8e1513f224345068a8506663b4c0b9869f06120da44478cfb162e3dda0b9c243008e00b40058087030a31e45068ed302e610d44ab8e15066627e44a9894b035a1cc4680813d0582333c26c84dd09c62e8458287af0e8e2964316884f1c4210bc2188f7d020a1f444d9871106260a145e442c18486) (q (ReplayFast.packedGroup 6 0x3a4c3848ecb1dbe18cc2ff835b067619a46a081df111a0b8c4b88703012d007602480390002002c0e78c23086a007401e836d1e2628cc68a8c251786060c19983950a7900f60e78c23086a002c01c800100921a7c3d58c7f189e2a2c1ca8c26803b073c611801d086a002c02780390092061469485b912ae136c270803c809f0004024800b181e1c9a025c5d111fe34c448088a3034212b2024c0390002002c0428047009e31e450680490ba614ca024c00b010a011c025841f009201ec0378087007214ac43f404f8072002c04280470096107c03d804900de10ac0a1802d010e030c06f83510baa16ec4298a088097012401c800b010a011c000869f0096255c63c890d141a2a145b085371aea1ea44b78e7905c61e5a025c02d0016021404380c301be00e4023800100f61a7c0c08de3009e174c3228737180e2b5c19c804a809f002c03d8039005a021c06180df0002021402381811bc6012434f85d516c213845058a0f180e24346228d7512de012e1718de902450126016800b010e030c06f8039010a011c00080690d3e38443d58a8b1a2a2f0c6da8181026204b470281e1009210640778535049e1342024c1e116aa2e6c13c864915b60b2a01cc00b00021a7c0168039009203dc02580870b72061421a8641092212744ab8d29121a0fd444788f509f5012e59f8039009203dc000800b0d3e00b413485e1094a192c5408a8b110a2a7c478806f00f637640c0851b017a270c14c40498072308c427801d886a002c04380010d3e09a42f08c4f151600741fa8bc310d6356201ece1509660f2c19a40398016000434f802d008e02140e780f700921e744ab85ff1dbe3b544fc8669009633ec1fd8ac2804b1d2c1204001805a00943c0803d033a000402784350072039407b800b010e16fc251895512ae376470a8561016100f6000804f086a00e401280e501ee002c043802d17da00f402983911a01013e012802d0f02011c027819d008e013c000843900161a94012802d0a1a1e0407280f7010e16fc4ab87290bfe3b5461b820b038a19a469a846104b1013e000843900161a9401c802501ca03dc043802d009e04dc09f817f12aa255c6ec8e1513f22434726826c809f00b400586a50072000407280f7010e16fc25781bd12aa1ca476a82fd0a4900e6012802d0f02000407280f70016021c28d890f007210d40718ba101e21cc47b08685160a19cc61483df05f217fc76a89570c5a1f540278c371c2a27e4189820d088e16f44d88961036103c60718001005a03940128039086a03dc0058087044216fc25186a507be25544ab872908ee17fc76a84fb167230dc236804f0d3a082c139866905e23502071c001005a03940128039086a03dc005808717da12945df80e3079a1adc3968f6081c70004072800b010e00b40128039086a03dc2528ccb05ae2efc5f68d011d22146c1d788a10f02243c42a8e1513f2243419981a9191e223c0bd86851ec21bec6b9817480731e0428d890f008e12242a08d4d09aa102410d40258002039407b800b010e00e4012843509d22efc2f78d01027e20bc0dd8b2912a6255c6348e151c42375a029c4a519963a4429782d51412282c6ec8e15102a39347d14025805a011c029802501c502c6749853e804b00940008047087200e407280f70016021c0e680b1027e20bc0bf86f712aa255c19b8e1506b502c601680e5008e014c01c80f70fe202c43d986fb13ed00960238053005a0094071cf9b03390096023805300161a9401c800101ca03dc0438499016204fc417817f0dee00944a9895718d227e44868c670b1102c60008047087200b407280f70016021c3f8816d0f6a1bec12d86710c3604b40bf895512ae2d9c70a817500db158472382870c25014e000843900161a9401c80e501ee021c01685bf12ae31e439485ff1daa30dc02782fd0d3a2a9c10581430cd2350469a88b109de125c11c894880730004072800b010e014c21a806d01e200e450589570a5e139426f844c807303c401c80e50002014c21a800b010e2efc398802d00da03dc70a89f9066a3884217833303520b5c07180b10f5e1d1c1f2862d02f609ec09c813305be0b6c5a68a0709be26d460c86cb062502c60058c2f010e044405882e1165d038e00080e50016021c02984351c2a0ccc48680f701e230bc01c8bbf0e6200b41f58f85173e1a1407140f1807203940008053086a002c0438bbf0e6200b407b848f093a0f4c0718b050206087c67240e382d21eba036c0530072000407280f7005a1fc4079819d19a2127c1e940538072000407280f70016021c01680470a1203c435284391a9a131c10d85bf07d625544ab87290bfe3b5461b8e1513f215a42b585670d3a2a9c7108d1914f211e459788af0692201201cc00101ca03dc005808700a6048401c8435094a332c0d68a0b12ae14bc03680e309ca137c63e41ad800203940058087007210d407b84a519960b5416b8e9100a6048470a89f9121a06b419981a9191e05ec13e817f06ba09ec4a9856b00961d6c4a5859909e6182213ec00100a604844fc81a90072039425280f7035a38540058087086a332c09c813301ea0b7416f427b801605fc1ae89530ad62c420b4c3e5036e0a2c0b48dc3042102c600580870d0a04446798b2f02660d7201cc02d00a6039400080f70016021c02385090d4a) (ReplayFast.packedGroup 6 0x31d448f810712290066024807b005a002c0938133006d003e0978049010601ec0168001001e1e3c1888019091e12940428ea10271006600c812f010601ec000800f03ce04440058049005a007404380f71afe106401a8b9f0179021603d8083009200b4000848f094a1bf473f81388033020c03d812f001e0c4400081e70f1e04440058049003a021c2df8955181605bc28d8ae9121e2f740b48d51114209a4469400f80160124016801d010e16fc63c8a0d00f6020c09780f7000202142748de1003234a42478419027206cc0db830f15b6256c007851f03c6371c73888dd0275003e03d8adb061e020c097824f0d1607840f28485001d04e603d80830002080c6d9813f05290216005801d010e01ec041812f005a012407b800102de15e409c80851a5235f420c820302d1021603d816f025e020c2bc8139005a012400e800b010e16fc63c8a0d0c5e03dc00084d915d205a46bf8419010a1db45cf8db3027d021663c8a8512aa302c08882690bba0a8c042416980f6020c024802d0002123c252876d1b66196c09fc2910d6209aa00cc02d009204442528c63003104be02480f70222091401684a3001601ec0938037010e16fc4aa8b3904e631e45068593026635f47b4841b025e11b427d413d822200b40058087027e060c63c8a0d027a2a141228c751eda2c8209ec02d08362cda097c02d0016021c041811100f6303c122850b030a255463c8b3916ce2a143d586870d2633c436d86d704e609bc0fa849f092609d4646841b025d04ee03d808308aa04ec0d981b7036a083c007895b07820b2c02c840f04a2380209dc07b0106000409c82030ed904e603d80830002078c2228dc71a1904ce088800b048a00b40438c0f030a31e454287ab0d261a1c506850b0e963b24311856317f214ac5de412f89c234a2042c5e10221020e0058085022200b40248c2912ae30dc00e8433127631e45428a0d01ee04bc65a808319a2284448c8f50825f0124088802d001630a463c8a0d150a15fa088c07b00023a04005801d010e000409986c100f600b402480f7094616fc4aa8b3902221e0438986fb04ee06540978ef30c4e3a84101412f805a0124005801d010e16fc63c8a0d094604e453980f712aa2ce4000807b0266044438986fb04e62d9c6ec83610d5a3934536812e8273012407b802d0016007404385bf12aa2ce4251800100f604cc08887130df609cc6058b671bb20d8428d8221075e22841bb826311aa11c419d8f2308960332088c13300f600740008361009200b42518111175504ce016801d00f6002c0248c2918f228340008791026312947a9412f8016177c09f807b0e820eac41686db03a504861708b4c822300b40058087181e06144aa8b390ed606f463c8a0d00f62eec67f83ed09be10b45fc8103931603c625e80e584ea0cec64640e3869e0b9431140c3889e396a05ecd5102f237340c3407b8002007403d8baa8163354404bc8df193901ee02480f70016021c0c2895516ce376403d802d094a09a419583770b5a05d419d80bd100501ee03d8001175501ee016804901ee12947a58001012e1b040168049094a03dc005801d010e061403d895512a631e459c8dd916ce337c50684f906ee1ab4061852d0832106c0588d01027a038c23882ab056207143d88d0d04b606d4438865281c7007402480f70016021c0c2800118f2283401684a5018614b404b895516722d9c6ec84f906ee1ab420d80b1193a1fe468082d912a6252c360810507721efc4e28569019a0d4c37d87b10cb902c602480f7037a07ac05840c3803a012407b800b010e061401684a512aa37642f686ad12a6252c5b38001012e1b0426e84e31efa04144e38efb018634041f0833b019a1bec17283d90f6208ec31140cd86ee05d43818c3c818700b427184dd009203dc0058087030a25546ec86ad094a0ddc27c8b67037a02c6097870e812f00b402484a501ee002c0428c2912aa254c4ab8c791bb2337c4fc8a0d012e04ec2738e4d199e386c214841d08661c7c0fe869b0d1e0acc06682aa812f00045bf802d009203dc0058c2912aa376427c8c79141a255c61b89531296021425284330d5a17b416c852d09ba138c7be8b4107723bec4af8ab515be02c41f0833b012e39a4102820d038e072c153858d0b4e181a04bc00b010a01ec024802d185225546058b671672129407b81bd1af2025c059c703116d02c602480f7001600b461489551bb21ab463c8a0d094a10cc29684e309ba2d0455a895f0f2a136427c82d9010a01ec4ab89f9186e302c59c80011732228404b846f0d0a1ad435186cd0dbd025e00081bd0a261daa03dc02d0092129407b86c280df307c1dc896d138a090c0ee404f94b22d12024c00119cd00f60de84a7093500e60ec85f70b3100b60008064803b2dfc000c03d00de10d4016803d009e01bc21b84190002002c00e80f7009200e432582e30df6061463c8a8512de1a7c3d48a0d16c62d842f080c312f601ec364848f1cf224641be83110cae370c148826b0422237412786c5173600c40df845080f701bc01e80390002002c29585d280df0004005801d01ee012401c803d0c960b8c0c28c79150a25bc34f87a9141a2d844ab89f91afe07b473c403d8002002c34f80490072007407b818518f22a142f08957121a27e470a895516ce00b402380b30872))))) (q (q (q (ReplayFast.packedGroup 6 0x63e0008bee831b000477b418b80020ca20c4c0011221061e00085c6830b000425f4155800205520c1c00114c506060008a6a82ff00045584179800215520bbc001118905c6000817082df0004192415b8002056a0acc00102b105b6000818a82bf00040af41578002055a0b4c00104bd023e000808e82270004089416180022b6208cc001023102460008090814b000405240a78002029a0aec0011b41054e0008bb0820300040804151800232120a7c0011b5904fe0008ba8827b00040fb413b8002063a09cc001171504ce00082bc825f00040b0412780020572092c001031104560008724821700043f6408b8002022a084c00102a5035e000815081ab0004085409f8002042204cc001013102360008190810f000408a405d8002063202dc001032500b619d8e5e805301fc0398b4c80370cec42240138002073c009802904d20e0c34f802d09d2016c25f8755105e1e845408a7f1506302c60c8095121a02340438bb90ba2216c68888d70eaa1b2c45282bf16ce1a7c13484a100ba3944294801b0c1d016e2748269190d00b6000801300b600b2037c001014a062a02dc1cf005209a46048d7515162f0c6f280010052073c1348013094e30246ba8a8b1786016c6288531083210d45d48c8501720c5c04f405b8002004c0b88029039e13942538269181235d45408c0b1506243421b8a231aa500ae3ee88e08053000400981cf00b6046403784e907060af40c9832502e204b412f815f00d210d43528011005200ac4178c210d8e29d417e82ff01aa123c2978a071416252c60c8e15121a0cd41fe8c8f05d6176c4d3875b186503560008119051a093c0a7406f8002016c009802c80b700040e7806f09d2129c02d81bd00260c2c192817100d210d4352853107a228245058c0b1c2a3a4c568406f800201bc009815d037a073c253830b064a063c04e843501be02e41f2853100aa3624165406f839e004c000815d0616063c04e80b907ca0154471405b80020e0c009c001039e13ac00982690eb230246ba8a81151629fc6058bc31832016c043806f009627bc298842b054212fc45384ad011901be00081cf09d6004c3ac8269181235d453f8c1900b6021c541890d151624dc67a869f0942125402e8437083e3c7c046814d1e1a2164037405d96fa12b402e4087904a350a02dc001002609a40e7805b181235d45458bc3023213ac0438531086a0bba043c001010e016c25f801304d2073c6048d751506243453f8c19151633d434f875909d6123c250849501aa10d46dc805d191e12b44118d3081ab000408c8c7b16d605644ae822d0ab5021e0098269039e13ac643405b839e2a74009404b886e32d462540138002073c275801302320af40c9812d00d230240258a8f0a7612fc5d48099016a035c06a8767105e10d453a86c706020bfc02d848f0a5e281c505894b1c2a24343558639066a323c502405b800204645c682f68097000460480130232064c03482bd039e13ac21b86a5010e148c02d8767105e3a540bb8c210b160704247853117e62824503833b069e3064025860e80b70004352843700d20e940aa81f7005200ac0558a6f00b6282c6218c371c2a2434088c20b0666223c06dc1c51a8d021e0008c090d4a073c21b80130232064c03482bd025a13ac043886317161d9c008802b184225fc02d848f0a62017c5038a0b104620a45fd8cdf121a15ac1588c8f1959016e0008119175e0a3414a872301b5004e00081cf022214ec25f801300b5017e2988bf314162434647401389d605344178a750ece06f4253805f15e62bbc5738cf5178633dc6308ce118322a847868a1b0a621834365854307e2013421585290026359202fc1bd094e27bc38c8d53083e2fca02dc001014a1afc0c981910172045402f805b0b52088c32881248223073c25384eb086e14c45048a0b121a302407bc6a5181606f451180b7806a354a043c00102320072042c42d1e2d020e0f48e2d03f6288a03dc22515a207440f440499506228c45284390b3d00de00080df017200ec2d74035884a275a016c119155100760008161031d0066000854e801f00041c1400b8a36025a000c049010601ec0008019010a04cc01b81e700162e7c097400b803201ec007851b0015003e0248085001e00b407b81111b6a31e401a8d16801701240888269010a0064005801d010e16fc2d689550e8e2f746058bc6806f021400c800f005a012407b811100f6002c09382450b2600dc2138087027a106c2df8d7d12aa13ec59c8cd4810b0064024808300f600b4000848f094a128c0f38085016e04be09c81b7036a371459a83c1049e1bf2042c019010601ec0008049005a128c0f38085094a123c26c84e1027604e4097856e8277020c03d8001009200b425181e7094a123c5e7877b0cb50066016804901ee002c00c813b1afa021c00e413b803200b40078111009203dc3aa800b09ca137c00e80870c8216b46bf86870d260b8c213881e826700b402480f70106000400584190aba115a00cc019001e00b402480f70106044424784a5010a0fac27280b7027206d41e0812f1b6a280c4a983f318320232097c07b049e020c09c81b50366012408884b119ca206c39c848d052502de016804901ee020c000800b0832115c0438d28810b00b4024849d0922003c088800b1cf2197c05b8c79150a) (q (ReplayFast.packedGroup 6 0x243409a40d98026011c042806501360c6426a84d90872088400d825501f203fc58687f9105e1c1c46b89ef0e32367c06c8a23111e0df40918817157e1d1c1548d310a72098a06cc013003620bc5668ad7159637645b38937183205d46eb85fd01b1095625782438136024a110c085008e006c009825500ca088437d81bd0f661edc33782f914ae090a110c047010a004c12a80890036088421c86a518422dd441a826711a62bbc5738aed19c22434261809b010600d423d812701be04ea133c8a3114a2abc25b8d2084ab011c04d801900ca142426a4221891e21ea0fdc0eb068a0dda09ac047010a10e41ad801b002605d41318703061a2abc309807d0269024e04980d702d207a4089805a816f03fc555827704e605d41ea822d05c20eac12583eb130e33240f940a7891e2f32042c0470036004c04d80a7105e099c08080ff095e06f448b8b8316fe1fa459d86a508ba1fe40428b6718161c1c38c80b7011a04b40b4815700620c8c19f84191bee2b4c6308ce10b62130c3b085b6816f004c04d8267095e011c05380ff037a006c5c18b7f010a302c383845d16761fe438c84b70d4a20bc034833d0b3615045148ce109b22b4c04a80b6810b1a9400d8a2b149a2b3457c84c30b7a00d404285db0ec211ea060c2e9164a155a053c09b008e049c2848541011a245c5a18091027a09540f9406d893212ac08286b901c616da00cc0190126044c09c406b81ce09dc1398c8d10a201ac0a38ca480d70d040978bb3087a0eb42af803b0f9a33a2024c26f04d9006e0538013009207ec134806d094a09fc13e828905160a64213841b0542302c469801b0d0e1a4c728401b80da029c14c84270836004c0fd8269094a09f4024827f05120a2c03082a11816234c4538105157a28f43ca88d71bb217b45b3822109d2006c51989f9126e2a0c3d08ec911da0cec41e8dd704320304035401b8e12006c2ce42a180260a6e2528a091bc10a660368049014e07ec1348013094a09fc144828b09d2057c13e852f1412283c6ec8b67181631144d288d311460a4c146875114a10a4e252852f141237642f68a0b1c2a014c0758cb0851b01a403a854906ee098c1a28162844313a400984a504d21a7c21a852f16ea2824505883318160882145c179037e027c0b042898eb213ac564427d802601240fd826900da129413e815f012509fe65a8df084fb1d645ec812f012501b60fd82690092029c0098047013632d40f6806502be022409d815b03ee037c089805700b2163c39d833b13ee01b40ba8a4916ce2cc4356827c80db10e42d587e70f422a2c612806c84fb26ec5408561148e1e820fdc04903f609b63f8815f02b639140fb41fb809207ec6804221921a32fc6478e1511a6235c6a988a3114a28c46cf82fd0ac21404415859113d507ee0248e770136004c25280a71ea6282c61b89f9121a07ec1728503011230ec35285870b3907ee04d8013094a029c7a98a091816012473b827d0092140a00ec12f02b6007404f815d00ae01642af8e091022185a064c37702ea032421e4049802612bc0de827f04da0124110827f0092029c009826d037a07ec5048a81026218bc3d587a715ea0702024c27f037a004c25780a7008e32d403287ab009203b213fc1bd002612bc07f80a704da057c3f8826f04fe13a41448361086a14bc5048b6702ea16ac30c4289802603fc0de80a704da09bc0af87f104fe27dc2578f5314122ce46ec8b67181609cc551881502ea1c1c79d427f803a023430c80d30b8509be3f8815f008e1ed409d808d0b86034c2c585a10c2909b60de8013095e03fc053809b1b1613ac5048a07021a2d9459c8dd916ce302c0fd8c1901ce09dc2f6881504c605d446b8def0c7e17044c18a37143e1d944b189ff0536390c0d741fb837a004c25780ff1bb22d9c605837702ea1c1c33188a70829029e053826d050d031e18b815c814f09fc13480c704de004c0fd80a7044337845048a0f02ca311465a87aa814f07ec009815f030608842e180910882029a13fc26d04fe0a1e0af815b012207da13fc26d02be1fc40098101011a170c0698e3084db07ec136415b80b602340ad815c84fb10dc35284eb11a6228c452821684f702440ae41fb818e09bc00980ff037a2d940fd8de114122ce46ec8b67181609dc07384f9102a05d446b8c550f8e007c4d441fb818e09bc5c18b7f01ee04fc11040f789d610dc2988a091416243407b40c784da2e0c023826f002603fc0de81fb196a03b43d588f1114622944538a8115062ce45b38c0b121a1c3413982770bbe235c06381990b8228dc4ff83b9006a21120fdc047002607ec04d87f102be02342e18091019e034c77382cb0c2a1414771426f802612bc136c1fb013e057409e815b011909ae6058b3904d21c3413b8197033204143ca8a1d131612f46f785568027004c673425f814e016a12cce6b045e2d32000c0011a71094e000886284a3000429d4243800218c211dc0010e6508960008b6a84430004714421b8002336205cc001017108460008f40840b00047ca4203800231ea0fec0011c2507ee0008a2483ef00047ac40938002024a0f6c00104a507a60008a2c83bb000479341d380023ca20e0c0011eb506fe0008dda8377000478f41ad80023a1a0d4c001117d06860008666832700044cc4191800239ca050c0010141) (ReplayFast.packedGroup 6 0x6c41784a5170603dc5048a0714163764605894b183224345bf809500be01ec41b88cf1146070c27c80df078e2e14080407b81c63064172834f00da00cc274801b105e004c2528e51020a233c47d834313e2367a02fc6fb00da00cc274801b105e107c42d88fb1202231c43c86851115008e009806d006613a400d882f094a017c01180f51bb2302c2f681fb11a6235c45188a701ee281c5058c691c2a39ec2f38c7d085a20fc6c8832e8047017c00d8023002601b401984e9105e12941d9841b14e60bf45048a07141637645b38c0b18d238542f681fb11a6235c73d8c671146229434b8b4d025a2ae4753832f051a0b6430e80951089017e00d806d006613a400984a501ea302c02f80f7140e306403d8b7e81ef004c03684a51bc200ca02fc01300da129407a8c0b11a6229446b8b671bb2006c011803309d220bc1d980f701be017c5038c1916fe04044f788350ece34c202fc01300da00cc252805e81ef004c03684a5006607ec00d84e9105e0dec2ef826304ea0cec17489a7135630cc6618ab9029629d442240f5802601b414d80328183004c036803309d21294060407b9aa62b443b086ca8047004c036803309d2006c41784a5004603446ec8b67181607ec46988d7114a229c07a807b01be03fc07b852f083210cc7b28427014a08a411585e7077207140d9814b1cf6261c0d689e104921d9c5f082b481ef004c03684a5006603446ec81fb0bda13a400d882f140e31a473d85e7106e20fc7758e8080f717b4356861100f503d6009806d094a008c0688c0b11ae00cc6ec81fb0bda2d9c274801b105e106c53982fd140e282c6348e151cf6319c1ce8cc3025a285403d80df06d60174034832c80f7098c5a7819e8047004c03684a501a237645b38c0b11ae01ec3cc802281a3004c036803309d2129450480c18fde14ba03dc0df04bd008e1bd82630f8e18ec01180c080bf0aec5bf4033802601b4252803304d2006c5ef803304d2006c0368013094a01ec144812704fe1364272805f01a2037c09280d982c202641268211059e07941078bb50229034603684df09ca004c03d803304d2006c25280c515021b42062cdd916ce1ab47bc80cc80bf00cc134801b00da004c252807b05121d5407f810d0bba149454040338036017c0bc808302ba06f401986c11c5e1ed437285470c4a295c3268127011a058406780d1042a0a0c062408382b205fa019c03300f601b421a805f02f2037c009801b094a090c041812702fe02340ae806902c2332c06882d7018a13642978a0914162d9c6058e15121a05d438c8333197e05ea062c1270759020e00d801300da129427587670a5e28245038a0b16ce306448681750d96323c65f847880bf01b4009807b0066129421980830112017c74084eb187628445058c371c2a031437d834f05ca1edc4748958818b004c03684a509d628445048dd90bda281c66f8c0b16ce283461d801b0ece234c45288a7018a037c07588e51a8903162db852902920c1c49c405f80f6020c019808900da10cc009801b094a1a9402f8127027607dc06f803b1996073416a809101ea0b940718359124a02dc2978217140e0d344f840b789ca2e1a048ce2d1a3e288a02fc089003601b42198c210d4a004c25284eb0ece284402f83d11412208c4148c0b042e0b94568407b8036004c03684a5013e03fc0de807b027e05e4046812d024e062c09c81590ece004401780310b6a2bac118822f0832115c2988a09140e2ce460582c319be09dc38c8ca518aa323203dcb7f00da027c0de801301fe006c01984a50d4a10dc07b845d024e04040468069012204f406780d1016e13642988a09140e282c60589f91ace01ea05bc12703e60c541d8409f8306027c0ae813d02b20232019c01300da12940198269170609fc14480a5010b049c04640339706006404180a50d7e05e4046812702720564017803303e2088c33f85a8810706f400980ff00da129400d813119c604345048bc316723764605827304ee13e41bb870711ae11c4062863f05b2268c1a989c513fe15d41dc899110c23c8c3b081d10d2226f2036c01b0026011c04280d904d21d5465a87a10136020c044806d176e253c65080ff0b91020e041801b01b21d541348047196a1e8453f8c19105e1744042801301362a0459c8a83012603fc257870d04d61cbc21082fd09ea074443289408107036404d801b0eaa09a40238cb50f422a046058b671672004c07c81270a1201b405b857680db006c06c875504d2011c65a87a1150624345428ce11502302c5b38a7f010a004c041803507fa130c0368d5281f3006c06c875504d2011c65a87a11502302c5b38b390026026c0938509012602de25787070cc6235c45380b681b3021400980d901f2026c74081bd0026006c042822101b203e404d8e8101fe011c04489f702562bcc5778b31184a33dc67086ad0c66098c0ba8e2d020a0cec18686228257004c042822101b2006c07c813501363a0407f824313ee32743fc80470e0e198c09588d684870b1416c866c825704ac2168421159e04142b48abd108a0cec34d85d6825702244178613199626ec4dc89c105aa37645b38933119a098c716833b057e04ac25b89e8826b123c04d8bb681f30d943fb40d981b206f412140d98026088404d831901fe27dc03280d915e62bbc5768c2519ee))) (q (ReplayFast.packedGroup 6 0x31c31f8006818f00d40958025086a004c0638bd5068633ba003cf99041a25b403e807103f6001a05cc01d016e1d2c3a8803502560094274853d1416243461b8cb5012210d405c8e7912e626147cc40d987d63af40e28e6e816f00d400e812b004a13a429e867b141d0136012801d025600d421a8245009a1d54798404d806a0074122812b004a13a429e8a0f188a35d45048dd91672024421a8c871e6225bc03787510e96264400780df130e128c7a3827280932b5c56a8bc3188a14bc09a8e78804b00d400e812b086a038c024869f0122009414587550026081402684d9180d01662b38057858a1652026c12708be0b2406c83cf02490126012812b01c6007434f8035086a004c1228d7515022a2c5428a8316ce30945e18ce1121a22444478cbf10b6215c3e485630a7a14dc05b84a317962af40c289b10bd633cc18988390091009607180250122007401a869f024e04ac21a808d03ee015c02c814f1b46301a012c01d006a04ac044869f086a004c1228d751b7a2a045458a851506216c42b88590efe33844868aa704161a7454c87090b3622445ea804d0049044616c8bd4817304ac01a8435093a12440634091803a00d4275812b0eb210d4009899b0d3e301a00ec12b006a10d400980b90e62007446580f3033a39f4473884f01121d1c3ba83e50fe2024431686490c8e046c274882f0046215c088848f0a5e281c5058c69183238544fc8e7b177238842de8a3b028a375a088c1110521046e093813b011a07dc0898057031a143c28a8b9f11850446127815681b7088c08a8160815b0dec03480df00b9007600980b90e6204ac01a843509d6007429180db0f6e1ecc47387470cde0444417814d14ae1e6c01182f90de21bbc42a8265091e2e7c056852f051e281c10e821318d21fd420b4111802602e439887b70f6619bc06d8035003a148c09584eb1a021ddc7a786490c8e282c61b8e15121a04445cf83be81b700d400e8523025613ac00980b90e62098428187b70f6602ac7a7882f0ece05344408a070de21bbc66f8c691832099478683a3196e036c5cf401d802602e4398811b030600743db87b30cde295c31582f90de21bbc2ec81788307004c05c87310232133408fc2530529046e00c80b9825600d421a801301c6046c07980890d4a0154274853d09760f44505819b033230dc70a890d04160d6c75d8cbf1122077c3e3896a80ab03cc093808d0276056404e858b01720f9402a82f31629046e09580e3006a10d4009811f14de28245058bc316723764486810d01fe128c0bd817f0236352441787670305046e095803501fe29bc5048dd91786128c0bf84351416243459c817b197e004c04486a50236364c394889105e22f52088c435015602243528110823f00d4275812b01c6004c21a810d01fe128c7698a09140e282c5e18b391bb22d9c60c890d197e047c3b386cb02f605fc0c1882316b20df41788528830700d40958ed3140e30645048dd91672128c07f84eb1aed05fe16c8b4f058a27620bdc69906be3754448411f825e2e041bb87dd0a41046e0e48ebc80930ccc19780810f3d00d60958013008e10e40868049196a026c08d8883098e38ac0498d4d0112136471384ff07860f6c1ee811f006a055c37d8db302f61d5441787a100462a045458a851506215c6128ce1121a0d6c71085bd0b3a224419d824117a905ee0af815b03ee01643c5861a82af29f414840358256011c024809b0236024c0448013110632d42b08ec10069047e009811b1c56012404d84c71a9a389c1ee840309b204ac0238cb50872195c3a88859174a22840a0411b8092026c0238cb5021a04ac21c8013048a038c0448d7502ae2a045458a8515061dfc670890d154e24ec34e859b0e1232fc4488035111e01346a087d30049038e009899a8093011c09580130092131c3988e2b1a9a1ecc201845b077a0f6c1ee8be311850126086812b008e10e400980ff0136012408d8089012205640968127105e038c62e89db1bb212e2071c439011220bc72586a501fe038c3ca82d50952332a071c0ff01c620bc044817b023e0df419d858e823f0c3408f417b949a29545b38c251031056609d808d0b16170a08dc1590d4e046a0accba7162a1acc3db4157952e365c06041418e3a223a09ac8ef0f41042e09f8419021608a40d9863502d219bc1018279030d04c6080808d02ae0572095c013167d0436009884e81f3046402d405f8a5e223c24e805e81ef1f4c44340f58282251a071c2f106be0df2068cce112f900160028f08812b04fc112825d012903360e38208818f041449a40c181fe387203dc0ff1b260f141af807b0e790256063833e80f70df41a5879480db124424e8013120223fc42d8e7900da0a14456860506fa15ac19d86b903b101b642d810515ca12b445a82c50da624c202fc8570f2a12b450c82c5008500ce0d9822480472b14447401b819a098c0ba89c506760c344c840138026006c03684a5006613a4011826917bd008e02f802305ca06f41a7801300da00cc274801b105e129403d80f71412281c6ec8c69129617b40fd8e7b0d2e048c3b08567012a18340a68e8080f7017c01182e5069e1bec009806d006613a400d882f094a03446ec85ed03f603045038c69183239ec34b81230ec2240442c86bd0f6d017e01182e5069e004c036803309d2) (q (ReplayFast.packedGroup 6 0x14b45048a0717863764634817f1bad055e003863c827b17940654139800e146c09e8125014729a40ae407b886a1a94657406f800e014c05b80a3086a266c03d84e7021a022403787310fca1edc42787b30c5a192432387470efa05343638301087e123c2968a071416252c70a8e2108cd01be4cd80890d4a139c21a884f01fe128c048852d1412281c5058bc31bb231a461b806f02fe082c1528dd6821b001c46c87210e56296475c407b800e014c4cd884f1702204c3ee87d902022e5c03d84cb0e621f943d9884d120a089a03dc00700a6213c4098b810fba1f640808b97078613644cd87db02a61f3405180b7086a03fc251852d1412281c5058bc3167237645b3894b186e05fc1bb80250682157c09685710a521bec46c88e7011211a403d4101800e389422440cb800e0c0a061c2e10195028e59f8053800e02dc051878101861ed43d980cf0202014c0864131800e30b2086c0070f02055c3d940538df6190c3428435094e151c31486e905f205c407f813109b214bc0298a09141601a403a8b67121a04340df4131800e2f72080c0070f021ecc37d87b50632003c08086bf1102129c26980ff141202ac03b811b98162cd446b88310845033e00387810f66146c09382cf027602341d786eb019e0a042e1848b19ae2302080cd5b0631030e00380a30f021ed43d981010c862e0c061854704f604c2061c0070c861fa431486e905f204fc046890710fa0b1a051c007016e030c08d8435023e139c09c84a5014614bc5048a071bb2135c63485ed1bae0534680877d17a21ecc70c864305f104e600380b70186046c08f81390232016c04e87e502af386412d4139816e139c21a84a7037a356c5048a071416302c634894b121a27bc6478139029a2d2c1d185710c720c041be8ead16b104e6003877d0fee234c3ec8682823f001c21a87f70f820d943ee87db0fb215341288153011204e426c8b9702ae132408c825b023d055e35284a7037a366429880051412282c07d80e9181630dc4698b9d115613f209cc00707522fac4878355063504d6679810c8237030c05b811b184604ac09c8134829f236412d87230ef23ae209cc007029a02dc25284e71b3628245038c0b19be31a44a584ed074215c431c83470272050646b88d3106a3c9209cc6fb069e1ecc27b8747143504d6003877d17a2056c3d9813d04b62cec2e68671053d04ae00384a5037a298407f8a090a0e2ce46ec8c0b04ee35e440a84f90cc627bc62a801f05d222dc64a89a68237001c06180b70fd2308c04f84a5037a03fc59d8807101620240bb80e3000a00c609f808302f2023409c802f00622bac07785110371001621b86a50a6228245058b3916ce30dc486801d000a0436063888e81c7001c26c8943062a3a0a06cc2e7099d02fe00384a5017d031e2d7885d0b6d030e00380b7170610d406184e7181212942978a09140e37646058c690bda07ec0518503029a39ec5a584ed1bae1a5c1a38ae11c45028e00384a5086a139c2978a091bb207ec2f68a0718d2302c59c81bd01fe198c4f785071ade20546eb88b7028e028a061c007016e00642538d591412302405fc0ff017d02e600383e6816f026c056c0070a1a1e040238a890f6a190c03b862b0ce630b203bc0070dd61ba403b8bfc812310cc25180ff0a5a28245038a0b1bb2337c70a806f102a022407a8cb080df065c0d2406d811218ca033cc05009101362658205043e0e2c06140498ace1a1c2cd404392e602a42cb403581fe12e440f802585e20c340ba402381fe09dc139858506e20d0c1a2824a8027339c24784a3040a008c6d980128047057c6e381a10f160644114401382be371c11d80db02ba09e40db8adb031d001e00380131755007624981aa800f04ac01a8435003a009427480070eaa20bc021869f0046216c42b8859021a0124448804d0a5e28245038a0b141e3764634894b1c2a311473d84870f420b8c0638123085e20ec040846700bf051434b404d821a0074021869f006a009427480070eaa20bc09584350046216442d8e79026a2a045428a7f16ce318460c806c808701340488092800f02440268025006a004c0af800700ce081402187471ce20b4434582cb02c2147c0b684031bb9010e048800700ce0614095801d0d3e057c01a802509d210d403780b700922244021852f1412282c5078dd91c2a311424387a105c6031c16a80ad085d010e00e80070d3e04ac01a8435004a019c0c284e900de02dc024888f10ae2244009849d092239e40828a19026a2af45458a851786338402f80430f760cec42340b780de001c03381850256007434f8035004a13a421a80130c42216465f802302822b5c4128bc30a5e12742488df880df001c03381850256007434f8035004a13a421a8013076e0bf442d888f0046050456b8ad5104a20ac6128c45065e1e8416c82e317e9019e095801d0d3e013401a802509d210d40448c87097614f4603833905c6282c3a88e1511d1001e048815f009a00940958013000e0294037820503ba160403380b708160c7c22f84051bb902de3e085f8800f0244007815f006a0094274812b003a10d465a853d1412282c6ec8c37121a02dc3a3875101b202e4071889107aa001a071c12b006a0244012815f003a13a429e8a0b016e1d1c06c80b90e961d444868c371412376465a84351122) (ReplayFast.packedGroup 6 0x28246ec81fb0bda1a5a018cb7f1756026c00f8010805f223c5638a64805b325455a401f800a09a4252827e8023213c008809a8037001465a80711c2d00460028c230866339c14e8a8b17861f140088c09000a0a74541890d150a3384545877f196a0224234820d191e16f41fe8c9e802337b4002c007000a1e043d987b50022296c75c86c10dd215ca008c007000a1e043da87b300222c5433988db16890046003802d003e006c00287810f6a1ecc0568011005e00c409b831904b6209c33980c109b204c2018c007000a02b4017802d0156007c25287810f661ed432186fb01fe134c2a38d5b00ee046c504402f800e007c00280ad094a00b421987810f661bec3da8e810d6a03fc26980770dd2136459a8b450a5a226c44980e0805b001c00287810f661ed43218b8316762dfc40382f90ce62d1200fc007000a1e043d987b50c8630246738c230fee0be42a6884e8037001c00287810a36049c06782d1121e1a0458a4005800e026c00288d9021a1bec00f802d094a00bc07f8507003600c46ad8a09167237646058d7904ee13e41bb871900f2234a018c007003600b4002802f01fe026c00f810d094a139c46c86fb00221b0406887b5105a05343a387790ee629642da862d0c9a193c117813d083214b45048a071672376466f82770d5a17b454d853e80370014017802d003e006c086402f800e053a016c007003e001446c86fb021a026c0088ce71812308c0c28e190fee20b412d87d91ab6129c5048b67181600dc469805b11420274027401f800a04341288365003e00b436087f70d7d00b6003800502f2020c0ae8251021a11f400f8ced025200bc0b087b50ef207c200fc007000a0944086803108f90016003809b0022007c00284e7005a2cfc219807b01421cc406587b30fca1edc39f80890e8e1df43248647104e20b421f848f0a5a281c5058cdf1c2a27e450d806f196208f401e407b805a2cfc002801f013603544cd80ff094610cc273852d1412376440a8a0b1c2a30dc59c807b011207240e58ea701220bc46c940d581aa00b43b840d5803e03fc002809b094600b459f843309ce14b45048dd9102a281c66f8011105a05342f6867706f614fc52282d9039218045ac8259055501be03e8a5e805b001c002801f0136139c252802d014210dc2968a091416376460589f9121a07ec065806f0efa2f443d986fb04b6234c339868280df10dc0088827105a030403740cb800e032c12d87790d4e1ed2060c43701120a4a037cb830d4a2df426185bd167900b6003801f0136129400284e7002203fc0de802d0a0e338c06a84330a5a28245038a0b1672376466f8d79018209dc073881506ee0dec0cd8913071a0e4c16c82b31ebe1da4330894100de1e5206ac1bd095e338c07f814d105a209c27384330a5a28245038b391bb2337c6bc80c104ee039c1bb837b0a7e29140cd8913071a0b647af893e805b001400f801b96fe0066095809a800b001c00f8011013600145d58b3f1336204c5c084370f9a1f643ed87dd02a6040426c8517172e006439887b30fca1de4482884d1749006607f84a3007214b45048dd916ce0ddc3fe802c800b001c00f836508fa202400c80050efa04bc30c4019813e02843fb8018800b007c04d84a5000a006c6ac80bf141100160de801f01fe11f4403880b06ca026c2528b7f1706038c002401f800e30246738c230d4a10e4044884f039e238408f87cd136e29bc5058c371c2a24341068d85066a223c5be83fd003e2e8a068c0070efa3d8a066c13f01b2011a00bc01705d102de05480fd0d7206c406640918d3a3dca037c27704e6065c12c403984660bc40128d0304e500b62198089005a01bc01c8a0b146614b43bf8c2509ba138c0ea8e1f06f901be0448e1513f20cd4716803901d201ba016ce5701a200b2037c2bf1612281201cce2d057e00e2036c58d043100f671683808023001c008803d0f0203cc7bf403d800e0044037877d1ec6001c05b801100de0564273877d19ce028425180ff01aa10cc2968a0914162ce461b8e15007a15f4044809100da395c0b687af0df62e9c32b8d9282db001c34286b504161b340e58768807b128c07f843309ce14b45048dd9102a281c6348b39141606f46bc84f90d5a39342f68aa304ee0b646c8819b1bae244c0a3803d169a179c5ac886712810566003877d019304bc30c8809193901be003801119ce02dc05084a301fe035403786c11c5e04343da86fb0e8e1de43b98a590c5a193432780c909ce05342da822f027a10642968a09140e2ce46ec8c6904ee17b43568e7b10a104f6003889f10e60a5a064c007002238bc36087b514b2193c3bc80a119ce0354041817903e2170c6768c9c80df004405b80a101aa01bc5d540a1800e0322037cce7094a10cc0de80ff19c6006c273814d0a5a28245038b3918d203041398e7b1d3a359200dc00719ce10cc0de80a101fe129464d8c9d0486201c40589cb09b214b45048a0b1bb22d9c03780c5003607244338305128103ce0038c9d112e396206ac01116fd03265c7872d04b6296435440a181fe128c26e8eff1b8214b2037cdd916ce1c0c0644055800e057c35781e900b9005e00b801f0419014e06a80a08023001c05b805300de1e0409e8b15033a03cc59f87b50cea19cc6598055109e03fc2518159025a05a4008815709b2)))) (q (q (ReplayFast.packedGroup 6 0x3c09f80848023011c007c007002200a400d850d001e1e3c0af82d10c3604ec04680630b46009c057400f800a001c008801b0a1a32d400785411a9a173c6508409003e17cc3d0401f800e001400f800f003600442868d4d098e0c742e7848f0052024c0448489087232d45408a8b0b92302c61280eb01fa234c75f88a91961003e003801f0022006c2868029001e13544cd8007000a32d41228011003614342a08029003e35341eb845b0812101c0ab87470f462a045b3800f01fe1c0c26a8a83121a2a146708a8b0efe37143168439011201246b384c312761c24446400f800a001c65a82450022006c28685410052007c6a683d708b6102420381570e8e1e8c5428ce115161dfc1f58439001e02240248d67098624ec6dd89cf10d9007e032801b800e0044021815f0f1e00a400d801f005e3cac30d402f800a001c01782e306720044021815f0f1e00a42198cb50112186c2b285590b3633c451986651db500be00280070052006c03780110086057c3c7802f190e09fc26c8463093a020c02a861b0b02057200dc011008600bc00d406f80de001400382690022010c0af878f005e354430d8181121e2d145a385191172152c5c0800d1ce2160c0f7406f808600bc0f6800719ce01cc25280110086057c3c78029030235443768b451172152c2c580d300b9010e002802f005210cc65a80790086024424e806f00e213845b08c871526282c19c82e30e9e30dc4868623111e25a403f4071800a01bc03c80910922010c0178029002239e44c58921151601ec1718247013601f403882b90d722d340a280c28137001403d82e3012201e473c833906fa010c4908a83121a2a2c612877f092212740828abd005212942198cb5041638843358637111501ee0028043012201e473c8921151624dc5408b671bb21274248865f00de00a403d807d00e20ae435c8b4d0e060dd40a288cd0e7a20b41cf407b800a010c04880791cf224845458c250efe2a045b380a909221274082806f005200bc2198cb5041a38847498e690f7e0a1410c406f800e024403c84a50086004428d812700f62f6c33c84130fc221f2021cc9b00f2024425280290112026c050804312fa31bc6708633000a00a404482e3067201e473c804906f9010e00280a105c60ce437d809100f2129424e809b00520224247802f086632d4106820b032a0a5406f804305fa07441be839b07de2e0455d832d0f9a210c4dd89c112f22d9c49987168087001401780a100f200a42198089196a083419c80910922127473c8043015228cc0d88c2500dd028603c809109221274041409d8bea0862041c005005202242198cb50105026e0038d5100f502460028e110022003c0028079005210cc65a8089109e125425080838f562a2c542877f17863384105804307ee14d203fc3ff151a24ea03cc005005201e403f801f1d0a1d243a7827f0672266c01484330a6e282c70a802f0112260453d407f9936001c0028079002200bc03982691aa201ec03f802901120b8c19c8433196a14dc6b0810714160fbc3118c371c2a0cb44ba820b05fe0bf40ef407f805202242198a8b150a1dfc6128bc319c214b453984db088e010e0028029011200bc219801100861e5203dc0070022146c09383ad17b6237c54a845f0822300a03cc005109e09a4039c00504fe00a2017c005048a32d43d58a8b178600a42198f350a6d00a6003801100521434017878f02be2f3448b854107ae3ac2017c00700520f8c0088029014e00140038011005202e4134850d196a0e5c2a080ff16862cac23088f101da2a041708285061a2ce445b82731e8a2b8a014c01100f600a410382868053001403d802f16fe10dc0088cb50106024c03c8a8115162a145418b670efe2f0c670890d01221294248849d16c239e4082898b12e602a455e859700e600a403f86b902860514170893d048e188430f82e30bd62242048c01102dd01e603c800481073cd403dc00516fe10dc29b8a0f188a01e614e8b3e80b71834305856b024100c630686ab0cb100be01780310097129459f4031800a2dfc0088c931d0a09143a38016805f0044003851b024e0e1c59d401b82be04ca00bc007024e146c167824d027100460028011013600c421b8017009629bc5048a0b1bb2302c61b801b00b61d343a9802f13361294002870b00ef17b40fd8924805f0014003805b0ea600c404d8017009629bc5078c451416243470a8c37086e32d4184802e80b7001400b809b0096139c549404b809604bc02d84d9075a2f6c40587c280b7001400b804b025e026c0188437196a14f4505890d111e215402d8747198a186430d880d1c6d016e002809b1526005a027c2691335012e0028017013600440188437196a1d5c585805b180e3a145458a8509ba139c24e877f184a33844cd80890eb9005e5c18005002e1d4c3a6801101362cfc2528269006235d46288a8109ba138c60581fe802f0014008809b00ee2cfc2528269006210dc65a87a500962a0454584d909ba138c27381fd1bb2302c3bf83ad13de235c1a08837106a3df43ca89ab009e005c1bc4077967e016e0028007013600c45858a8b17861dfc5408c0b16ce10dc0088cb504d2129407688d70f8a314441b883509c60ee43ca8adf009e1be4059404f800a026c0188437002232d407f80b6807b09a45d540378a5a) (q (ReplayFast.packedGroup 6 0x188c4b4898d00450086008800f003a01e4004800309462cfc0958164803b004400280790012000c2518a09150201c2004c011000e00240018079094600740068a0908e6266a00ec005001e001c008800300f203fc2518245167e006c100875700722a045458b3916ce302c67a827701ce0074381871b0cc631541618021116e05246aa8ade80130014008800f000601e407f84a3048a35d45408a8b16722f0c13b800d001229845b087c90b7614cc4c584db01e100366ac801080130014008807901fe128c12280031aea2a0459c82731816002423a8663167d00260028011048a01e407f80031aea2a042518b3904ee2a0c486869f001210ac1ea8890801300140088007048a01e425180031aea2a04541890d15162f0c34f80090a62003448584fa801b0014008800f000609146ba8a8b178601e4251853101fe2a0459c8277150624342718c1f158205ec03d8015191900260028011000e01e407f824516ce1c0c6058003083e04145728b3f0cc6009445b400399360044002800f00f203fc2518245001a2ce413b827316ce3764004807f005a2dfc01a806700be0edc1da84db068608e411a852d000636445038a0f18d2311408b8ab71ece07d202fc011000a019c03c80ff094609140068b3904ee3764004807f005a2dfc01a805f07660b540d18371068a364419789b9138238544a58c4514162adc2968a5d061a1d2457b405f800a0044007807901fe128c122800d167209dc004802d00be1384081879480bf0014008800900fe019c041873d105a2dfc466803500f2128c122852d140e282c5078c691c2a311455b8081065e3a7473d82d700bd020e0028011001e01e407f84a3048a003459c8277005a25944c484bd067600840d7400d993600440028009006a01e42518a090a5a136c5bf8a73150226ec03f80ff048a2adc033800d131e26545bb808105aa0dc41c4832e8103001c32f8c1f119a1cf4560882d0ad221a44f4400d800a00440338a81048a2adc004807f16fe01e407f84a304e609dc00681a7034602041808d910e7a08dc091408180f200345bf82d5137600d4197400d8022019c004803500f2128c504852d09b601fc5bf88cd0019019e002801116fe01e407f84a3048a090a006c011000a003c0338083001200d403c84a3141214b426d8b7f14e61e5405480ff048a09dc4dd800d0d2632342c28081065900360078005000e00345e788bd048a2a043d187470d41020e008800f000a001c016803500f2128c504852d09b2091407f8277032a0034115838b0f0e253203fc005002201e407f84a3048a1c0c624881480cf00440078009006a01e42518a090a5a136c5bf8a73137601a40b080b51c8d00d6008800f000a01e4004802d01fe128c122841916fe106c21380671936018401a8b391bb22d9c1398277032a08ac342838b0d9a000c05d80dd06e2136c11a8327182e02144fc83c915062ada01acc9b000a00440048b7f084e106c540807901fe128c1228ab700fe09dc4ca8cf716ee00d400280610d260cec1d3407f802200140078a81048a2adc20c8b7f00c2019c213819504561a1474f8f67074d019e008800f000a00245bf842700f203fc251824500d202940b080b500fe136c1a18083167237645b3827304ee0dc411c82d7064e02141e48067156d0216002800f00f203fc12286930676305c0fa8a33126e045a041c005001e0044004807900fe0d0c26d8161016a2dfc07f84a3048a276c041899519ee2ddc381837106ea0b5c193810e81070044002800f014a09145408ab700fe01a45bf842700f203fc251827304ee08e47b383a70d260f2416b866c80ff0014008800f014a00b45bf8427083601e407f84a3048a1e544c5807f167212f4072827680ff0044002800f005a00245bf842708361e544b98161016a029403c80ff094609145408ab703b601fc13b898f132606945a682ff029624b203fc0050022003c052824516fe109c20d879500fe1a4c054807901fe128c6468585004219b203fc00f002200141228b7f084e106c3ca80a515022adc51580691d3e178c1be400d802200140078079001200b4251824502ca282454080410a6e14cc21684e10f2a31d464d4009800e00b403c851b024e2f6c5bf807f012e21cc437876306420494004800d025101fe003801100f2128c26280050022001c03c802d0a36049c1d6834101fe128c122842d16fe106c239837714122754299899719aa13ea03ec007172e02c2016cbab000a0044003807901fe128c122820100722a0459c8b67181609dc00e871b0e06198c46b8c550c7e37bc45b802d108901e60028e1100f2003c0b840798022003c673802915162f0c03c807d14de04fc07c407d801e01e408c817880f70014003869f150624345428ce1023900c63558e89006101e60148a8b1786213c0088ce71ab6308a039c00f0022339c09f8161086a04241ab8ec50a6101c649085ba80a7001c007851b024e04940c4805305a101be0078027022a05841028b9b088603bc5cf8dc8804f003c0db802680cb1eac0024055850a0d1c10c8545071d011e0028007001e09a437d81a9040a0e2c06d802f004d010e06f815d007616da017c00f036e18941028db301b500a67858004803f001467987a10e921d3c00f85b701d6058a013c00f000e06cc6e281691869007e04e85948037) (ReplayFast.packedGroup 6 0x10d434f87570052301c5408a851506138c5b38ce1121a39e4679888f0d72031a017c005001e001c0018079005e09a401880338a36049c10283ad08be204c54a4031800a0044004800b086a1a7c3ab8c14805f001400880070012002c21a80790d3e005c28d812717b60bec01187470f422a2c5418c2517862434197852f111e0b541fc84fa8047001c00781270a362f6c1d6800300f2206c16782d107762a540f08552803b2a045458dd9184a0ddc19980690a91005e0088009086a320c014400b80220014004869f00f2002c00b8491003a0014007801708c203bc005813f0012000c0138951173607940f081e31d8e05741e082571469005e008807900960044002800b00121a7c00180170df609a4037801d8eae2c646cd40178016008c002801d0e9e005a011c007001e04fc001812d029a080c013815d022607846c38b9b166a03bc1278210803b2cfc00780050022005c3a48757001604fc004869f003a00b45798aef15da2f0c67b890d0576008c65c88910022003c002820301ae000c01380090216343c0f282b71d8e0a3a016c00702810076001802700f200244138347003a32e446b8af315de2cc467b881500aa05a42a4401d802213845f882ba802f002c59f8011000a002434f87a115162f0c15d8a8518c22a0460589ef11ae00c4373400b802201e402580050022003c001802d00121a7c00b801d0f422a0c4868a8518c22a2c67a8a81181604fc03c800b0ace2cfc469802f004a118426e847501de033415781d3038a361c04a402f850a1fec302402d800e003c28d80a302a1009600280070022188434f88d711a620dc45b8adf0772107c2a8400b800a004400780090d3e005c00e87a1151633d45408b67027e000c0118151040600cc096800b08c2137407782b3038a2e6a011c003008500760028269167d002e002801700121a7c03c87a100162a04542830d16ce302c63086070432182c0ba856b0ad20b1435c8b590ff62cfa00bc00500061d1c3ab80168017003c002801100121a7c3d08a8518c22a2c67a8a811816000c005803b0ad605743038151194a1b7459f400b800a003c004869f0f422a2c67a8a8116ce000c03c85b701be03ac07e8151194e1a5c7b58ca9055900260088009000601e4005804716fe008464d84a5003900860078007004e079c02681a9040a2cd41e0838b01b61dec686401d800a01e400e87490e9e00846ec8b6703f6008c0a585fd02c60862011c005002201e400e87490e9e00846ec8c0b11ae00944698b670046136c1a188a9169620b42fd82bf04310096003847f10823d22011c005000e00440108c0b11a600743a480230a6e281c5078c69188a31d457187951a7e13842934023802200140078079004237640fd801d0e9e018420d85e70f2a15ac17f897318ea076c0288a8a804300440028a09150229cc020853718ea10b43ca401d800a004400380790caa1e9c216841b15022a2c5428dd918162f0c63081fb11a601042f381050ad6052c57286070d560c3445b400b802201e400584a51755002e64d80050022002403c875716fe0534005833905c600746ec8021140e282c66f8c69129627e47868a1b004600942b3857103ae181c41683c70a7d009600884e7029a01e4001812309ee334c01b40238022003c0028b7f0012139c0a6807900c2106c213804908a500860088d9b001100760088a091b35002e0028011001201e43ab800b16fe139c0a6801d1bb200845458a85126e2f0c539852d070a0184011834310ed008e0028ce118c22dfc004814d0eae01e432f810500622af416c870913c6210c38a4021800a0044007800900f21d5c5bf801d16ce139c0a68003156e1e8c3498021140e337c634894b1e1a286c011830d0b660edc1da8452804701b43034021800a0044003800f0eae1e8c3498685156e002403c800b16fe00746ec8d5109ce29cc29683850832018444f8c9d10961fe445c8beb004211841a183c1081a08a46868161032a02d4012802301fa0b5c13a8928804b001400880790686139c0a68757047e286c4d089df10ed008e002801109ce05343ab80790c46048c49282ff19a627744f08e1513ea0cc416c8030804300140038b6716fe00240a687570f2a197c60f810506fa2b04572830d10d222cc4df80210daa1b3c2b582ff00621cf4527882d13d50086002801109ce05343ab80790d7215ac17f860714aa309449b833106d6334a00ec011000a003c273814d0eae01e44ce89db141229345408f0d143629cc1c28ab70f461a4c5ad84528017001400882690f4e311c6cd4009802201e400584a50011002e0038d510042002a004cc9b003a00246ec8c0b001e001c03c8b7f0006011c28d812711e60eb45ed86bb068200bc4698377114215245f5886f0ec50026002802104d20022010c00f16fe000c03c807d089e212c26581b507d2074c17a4009802200140038009150a31845458bc30eae00746058dd900f22dfc32a85330ede17b446b88d3083210b426c84dd0f2a0314082883111421ae4572897717ba05243c9805b0d9a1fec45b401d80220014007800716fe000c5048a810012011c28d8127004e23cc5ed86bb0a6e1e9c20c87470456243c53887628013001401e802880070044002800f00f2091425180030012007459c8dd9004207e40068a0f188a25bc3d5891f0d12))) (q (ReplayFast.packedGroup 6 0x1d1c05d801d0b561b3a007c057000100360288000801700ec000400980720002002c6fb0001000e02d8c9c8003000c00280cf00060014004808301120214167822d0002010407f827316722824006801a801302140448053019601f2002c0050006000404880a6800b000c041800115022a145b38ce1000a002403c809703b9002600080030112020c00e85ab00ea159404f80610b3601a42a48174800b2a2c5e18a81013e010400680c7167d000e00180010012007c020800501222e0c0068a09001e266a002ca8b17862a046058b390012000402080ff1dfe00340578277167e198c0618b83150624345408c0b16ce00140ba80a90ffe0092004c00300de00044278c09014a02445458bc300e6308c02e803d010e00cc01580c0800700040018a8b178605f4542800900e2338467a8a8118162ce453f84f11706213c07c803713de00cc023804916761fe400580f500261e5408289450f7e00540ff8037046600446bc401580c215b442e85950b36267c13a803f0095004e01b823103d6004613880fb0089002e00080371502302c4f78061150624345428ce11672010c02680b100160cec41a80f70b29002e0268043006e188c082823103d609c407d806c801305f40b98017167d000e000809118120004001800900322cfa004c00301fe010404d8a091bb2205459c80af04ee039c77f8a0b121a38545038cdf18160004048803d00122c3475f805b002a002c017805500be019c09182d51e661a5a005c04d015a028c776400981fe01040578eff000227bc38c86ad0bda0ddc016804d00d5000e0008091001500060048a8115162f0c00980010022326a000c00915022a2c5e180130006022459c8ce701fe09cc01a822d09b20002009c013003e339c0078baa803f01bc09d808d01020572009cce702e602e404d848f002e106405e400999ce004c00480171755004e009800399ce005c0014013814e019402c804f0112339c00880ff004e02d436c86db04e62ce44cb8a0915e200d433184d90189004604180890042007403a801100fa020400f80230192024a008c083011202cc0ee8063013a01ea007c0bf0021000e008800f0006004a035c00f0022000c03540cf801e000c14540cd8006056a003c003001e001c24040bd800e003c00180bc8197000c0b340c9800e10ea063c00f02c900060018000800b1c6c00240c5800e2de2061cc550021030610d80108177001c17640b99e5e004205bc369000902d6001800719e102ce003800f186902c600386f2815f1c0400240ad998a0012055c00f071502a60078f66814f003c00181c0814b000c00781bb0021028e0078ea48143003c0c9409f801e000c0c2409d8006003c6e3409b94c2004204cc00302a9025e001800702d5025655680108127001c72440919aea0012047c003000e1e22045c00700061e0a044c00700061e3a042c0070a35020e001815e8103003c047407f800e354203ec00f02c101ee007822280f3003c0524077800e2d1203ac0030c3501c6007813e80df000c0974045801e0112036c00f17ad019e3a2800480c31a7c002405f8d12001202dc00711710166349800480af0ce400240558d2a0012028c2e30009013e3438004809b1d4c002404b801e022a024c42b0021011e20f801080871d3400240418946004201ec435002100ee1348004807309140024037894e004201ac533002100ce29880108063003c04c402f8f420012014c7a90009009e3d380048047000c2e6401f8006172a00ec0030c31005e25280108013002464d400b800607b2004c011000a00246738d9b16fe01945058e15140e31a45048dd90d0e1a4c3d3874d0c4601dc00884e7028e01d417f8cd316e20ccc1a18c72801300143d387470192000e0028009009e00440048079000612944cd40038022002c5458bc30012000c00b8d9b0125005e0048003013e005c049400b8052002400180928013008c0048a0b1506009a004c011000a0b8c19c8079003e1274252801d0012002c21a869f1c2a24344478891005e0bf442f8111065d00be00280110012002c21a869f121a22444fc82e3067201e400f849d0922129473c8105005e0df2013c0110012002c21a80270a6900be55e856700ae18da013c011000a007c00e800900f213844908e7880470014008801f003a0024005843500f21a7c0118a8115162a145418b67184a33844868cf3026a0dbc35c832f05fa39e2011c0051aea002200fc011000a007c1718339003a0024005843500f21a7c0118a09141637644fc890d0bda07ec679888f0d2e048c2b3885d10be16541b6853e80470024006800a803f004400e8009001610d401184db0a5e283c5e18c45003d008e01380231515009e00f80239786008a00fc0050012002c34f80791466292400f4023802201e40058009086a14bc00e82bb166230940fd802300ea3afa011c1fb18fa0dca00ec011000a001c00580090d3e000c03c802f08c21244018851b024e009c01183ad0e8e00743d086fb04d204544098362803b00440038079005e1244018851b024e2f6c17d83ad068200240058435003900be00280110012002c21a80790d3e00bc252849d00661d5c01a87a9180e0ce41718a851506138c670890d1cf20414448837d157a016442340338022003c0038079094a000c0194035800a004403c80090016) (q (ReplayFast.packedGroup 2 0x403f800300ed0016000800b0012022c04780ab000d0006002800b0012003c03e800101120934050400180160004007807100f2018401e8031013201a4427800d06da0254519859c801f0024066400d80120034005800f003e2cfc0be8a0f188a282c4868e1514122d9c01e884f00c202dc0148891111e) (ReplayFast.packedGroup 0 0x50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700489 : (runProg 6 (evenMask 217) (s700489,get4 s700489 0) p700489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h40 h56 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u120 := (R Z3911 u56 56)
  have u57 := Z3912
  have u121 := Z3913
  have u119 := (R u120 (R u118 (R u116 Z2867 116) 118) 120)
  have u128 := (R u120 (R u118 (R u116 Z2877 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2878 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2879 116) 118) 120)
  have good : Claims4 f s700489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2699 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z580,Z3598,Z580,Z580⟩,Z1366,Z1994⟩,⟨⟨Z157,Z3052,Z157,Z157⟩,⟨Z706,Z3759,Z706,Z706⟩,(R u89 Z1484 89),(R u105 Z2212 105)⟩,⟨⟨Z268,(R Z3236 u64 64),Z268,Z268⟩,⟨Z943,Z3886,Z943,Z943⟩,Z1583,Z2333⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3439,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u118 Z1140 118),Z1798,Z2418⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u118 (R Z2785 u114 114) 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z612 u80 80),Z3644,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1402,(R u41 Z2090 41)⟩,⟨⟨Z182,Z3105,Z182,Z182⟩,⟨Z739,Z3784,Z739,Z739⟩,Z1513,Z2241⟩,⟨⟨Z291,Z3325,Z291,Z291⟩,(R Z986 u81 81),Z1602,Z2358⟩,⟨⟨Z475,Z3464,Z475,Z475⟩,(R Z1172 u24 24),Z1853,(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2965,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z638,Z3672,Z638,Z638⟩,Z1427,Z2143⟩,⟨⟨(R u1 Z206 1),(R Z3156 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z767,Z3852,Z767,Z767⟩,Z1538,Z2268⟩,⟨⟨Z314,Z3349,Z314,Z314⟩,Z1042,(R (R (R Z1657 u80 80) u88 88) u128 128),Z2379⟩,⟨⟨(R Z509 u73 73),Z3514,(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1897 u33 33),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z677,Z3706,Z677,Z677⟩,Z1447,(R u41 Z2181 41)⟩,⟨⟨Z249,Z3203,Z249,Z249⟩,⟨Z900,Z3870,Z900,Z900⟩,Z1558,(R u41 Z2295 41)⟩,⟨⟨Z336,Z3413,Z336,Z336⟩,Z1084,(R (R Z1762 u97 97) u114 114),Z2399⟩,⟨⟨Z543,Z3542,Z543,Z543⟩,(R u89 Z1320 89),(R (R Z1947 u40 40) u54 54),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u118 (R u113 Z2713 113) 118),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z588 u16 16),Z3615,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1371 89),(R Z2000 u40 40)⟩,⟨⟨Z161,(R (R Z3074 u52 52) u64 64),Z161,Z161⟩,⟨Z716,Z3763,Z716,Z716⟩,(R u89 Z1491 89),Z2229⟩,⟨⟨Z275,(R (R Z3259 u119 119) u128 128),Z275,Z275⟩,⟨Z953,Z3898,Z953,Z953⟩,Z1587,Z2340⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3446,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1159,(R Z1817 u97 97),Z2425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2804,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z616 u80 80),Z3652,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1406,(R u105 Z2106 105)⟩,⟨⟨Z187,Z3114,Z187,Z187⟩,⟨Z744,Z3792,Z744,Z744⟩,Z1517,Z2255⟩,⟨⟨Z298,Z3330,Z298,Z298⟩,Z997,Z1606,Z2366⟩,⟨⟨(R Z480 u9 9),Z3491,(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R Z1196 u88 88) u119 119),(R Z1866 u104 104),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2984,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z643 u9 9),Z3679,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1432,(R u105 Z2147 105)⟩,⟨⟨(R u1 Z213 1),Z3165,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z771 u80 80),Z3857,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1543,Z2273⟩,⟨⟨Z318,Z3370,Z318,Z318⟩,Z1050,Z1724,Z2384⟩,⟨⟨Z518,Z3524,Z518,Z518⟩,(R u25 Z1291 25),Z1911,(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z141,(R Z3022 u57 57),Z141,Z141⟩,⟨Z689,Z3721,Z689,Z689⟩,(R u25 Z1454 25),(R u41 Z2185 41)⟩,⟨⟨Z256,Z3222,Z256,Z256⟩,⟨(R Z907 u17 17),Z3874,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1562,(R u105 Z2308 105)⟩,⟨⟨Z343,Z3420,Z343,Z343⟩,Z1100,Z1771,Z2403⟩,⟨⟨Z547,Z3557,Z547,Z547⟩,Z1340,(R u118 Z1956 118),(R u120 (R u116 Z2661 116) 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2726 113),Z35,Z35⟩,⟨Z594,Z3619,Z594,Z594⟩,(R u89 Z1381 89),Z2021⟩,⟨⟨Z173,(R (R Z3078 u52 52) u64 64),Z173,Z173⟩,⟨(R Z720 u80 80),Z3769,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1502,Z2233⟩,⟨⟨Z282,Z3317,Z282,Z282⟩,⟨(R Z960 u17 17),Z3904,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1594,Z2344⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3452,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1163,Z1827,Z2429⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2946,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z621,Z3658,Z621,Z621⟩,Z1410,(R u41 Z2120 41)⟩,⟨⟨Z192,Z3121,Z192,Z192⟩,⟨(R Z748 u16 16),Z3823,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1521,Z2259⟩,⟨⟨Z303,Z3335,Z303,Z303⟩,(R (R Z1012 u24 24) u52 52),(R (R Z1629 u16 16) u64 64),Z2371⟩,⟨⟨(R Z484 u9 9),Z3500,(R Z484 u9 9),(R Z484 u9 9)⟩,(R Z1200 u119 119),Z1875,(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨⟨Z113,(R (R Z2996 u114 114) u121 121),Z113,Z113⟩,⟨Z648,Z3684,Z648,Z648⟩,Z1437,(R u105 Z2152 105)⟩,⟨⟨(R u65 Z226 65),(R Z3181 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z775 u80 80),Z3861,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1549,(R u41 Z2281 41)⟩,⟨⟨Z328,Z3385,Z328,Z328⟩,(R Z1067 u17 17),Z1728,Z2388⟩,⟨⟨Z522,Z3530,Z522,Z522⟩,(R u25 Z1296 25),(R Z1923 u97 97),(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z149,Z3031,Z149,Z149⟩,⟨(R Z694 u16 16),Z3745,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1464 25),(R u105 Z2198 105)⟩,⟨⟨Z260,Z3227,Z260,Z260⟩,⟨Z923,Z3878,Z923,Z923⟩,Z1569,(R u105 Z2315 105)⟩,⟨⟨Z347,Z3427,Z347,Z347⟩,(R Z1116 u24 24),Z1775,Z2410⟩,⟨⟨(R Z564 u73 73),Z3572,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1344 25),(R Z1972 u104 104),(R u120 (R u116 Z2672 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u120 (R u118 Z2774 118) 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z601,Z3637,Z601,Z601⟩,Z1394,(R (R Z2027 u104 104) u119 119)⟩,⟨⟨Z178,(R u116 Z3087 116),Z178,Z178⟩,⟨Z735,Z3776,Z735,Z735⟩,Z1509,Z2237⟩,⟨⟨Z287,Z3321,Z287,Z287⟩,⟨Z969,Z3910,Z969,Z969⟩,Z1598,Z2348⟩,⟨⟨Z471,Z3458,Z471,Z471⟩,Z1167,(R (R Z1841 u40 40) u52 52),Z2433⟩⟩,⟨⟨⟨Z87,Z2960,Z87,Z87⟩,⟨Z628,Z3666,Z628,Z628⟩,Z1414,(R u41 Z2124 41)⟩,⟨⟨(R u1 Z199 1),Z3133,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z763,Z3847,Z763,Z763⟩,Z1530,Z2264⟩,⟨⟨Z307,Z3340,Z307,Z307⟩,(R u116 Z1024 116),Z1633,Z2375⟩,⟨⟨Z499,Z3508,Z499,Z499⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1885,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3005,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z669 u73 73),Z3699,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1442,(R u41 Z2171 41)⟩,⟨⟨(R u65 Z233 65),Z3190,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z896,Z3865,Z896,Z896⟩,Z1553,(R u41 Z2288 41)⟩,⟨⟨Z332,Z3395,Z332,Z332⟩,Z1072,(R Z1737 u33 33),Z2392⟩,⟨⟨(R Z533 u9 9),Z3536,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u89 Z1316 89),Z1933,(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨⟨Z153,Z3043,Z153,Z153⟩,⟨Z702,Z3753,Z702,Z702⟩,(R u89 Z1474 89),(R u105 Z2208 105)⟩,⟨⟨Z264,(R Z3232 u64 64),Z264,Z264⟩,⟨(R (R Z934 u81 81) u114 114),Z3882,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1573,Z2326⟩,⟨⟨Z353,Z3433,Z353,Z353⟩,(R Z1120 u54 54),(R Z1789 u33 33),Z2414⟩,⟨⟨Z569,Z3582,Z569,Z569⟩,(R u25 Z1354 25),Z1990,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2700 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z581,Z3608,Z581,Z581⟩,(R u89 Z1368 89),Z1997⟩,⟨⟨Z158,Z3056,Z158,Z158⟩,⟨Z707,Z3760,Z707,Z707⟩,(R u89 Z1485 89),Z2221⟩,⟨⟨Z269,Z3249,Z269,Z269⟩,⟨Z944,Z3893,Z944,Z944⟩,Z1584,Z2337⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3441,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u118 Z1141 118),Z1808,Z2422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z613 u80 80),Z3647,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1403,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z184,Z3107,Z184,Z184⟩,⟨Z740,Z3787,Z740,Z740⟩,Z1514,Z2242⟩,⟨⟨Z295,Z3326,Z295,Z295⟩,(R Z988 u81 81),Z1603,Z2359⟩,⟨⟨Z476,Z3465,Z476,Z476⟩,(R Z1173 u24 24),(R u116 Z1854 116),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2969 u57 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z639 u9 9),Z3674,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1428,(R u105 Z2144 105)⟩,⟨⟨(R u1 Z207 1),(R Z3157 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z768,Z3854,Z768,Z768⟩,Z1539,Z2269⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,Z1044,(R (R (R Z1658 u80 80) u88 88) u128 128),Z2380⟩,⟨⟨(R Z510 u73 73),Z3515,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1288,Z1899,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3017,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z678,Z3708,Z678,Z678⟩,(R u25 Z1448 25),(R u41 Z2182 41)⟩,⟨⟨Z250,(R u118 Z3204 118),Z250,Z250⟩,⟨Z901,Z3871,Z901,Z901⟩,Z1559,Z2300⟩,⟨⟨Z340,Z3415,Z340,Z340⟩,(R Z1093 u81 81),(R (R Z1763 u97 97) u114 114),Z2400⟩,⟨⟨Z544,Z3543,Z544,Z544⟩,(R u89 Z1321 89),(R (R Z1948 u40 40) u54 54),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 (R u113 Z2714 113) 118),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z590 u16 16),Z3616,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1378 89),(R Z2001 u40 40)⟩,⟨⟨Z162,(R Z3075 u64 64),Z162,Z162⟩,⟨Z717,Z3764,Z717,Z717⟩,(R u89 Z1492 89),Z2230⟩,⟨⟨Z276,(R Z3260 u128 128),Z276,Z276⟩,⟨Z956,Z3901,Z956,Z956⟩,Z1588,Z2341⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3447,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1160,Z1818,Z2426⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z617 u80 80),Z3653,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1407,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z189,Z3115,Z189,Z189⟩,⟨(R Z745 u16 16),Z3801,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1518,Z2256⟩,⟨⟨Z299,Z3331,Z299,Z299⟩,Z1003,Z1607,Z2367⟩,⟨⟨(R Z481 u9 9),Z3493,(R Z481 u9 9),(R Z481 u9 9)⟩,(R (R Z1197 u88 88) u119 119),Z1871,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2985,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z644 u9 9),Z3680,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1433,(R u105 Z2148 105)⟩,⟨⟨Z218,Z3168,Z218,Z218⟩,⟨(R Z772 u80 80),Z3858,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1545,Z2275⟩,⟨⟨Z319,Z3372,Z319,Z319⟩,Z1051,Z1725,Z2385⟩,⟨⟨Z519,Z3525,Z519,Z519⟩,(R u25 Z1293 25),Z1912,(R (R Z2548 u52 52) u54 54)⟩⟩,⟨⟨⟨Z146,(R Z3023 u57 57),Z146,Z146⟩,⟨Z690,Z3724,Z690,Z690⟩,(R u25 Z1458 25),(R u41 Z2186 41)⟩,⟨⟨Z257,Z3224,Z257,Z257⟩,⟨(R Z908 u17 17),Z3875,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1563,(R u105 Z2309 105)⟩,⟨⟨Z344,Z3422,Z344,Z344⟩,Z1101,Z1772,Z2404⟩,⟨⟨Z548,Z3559,Z548,Z548⟩,Z1341,(R u118 Z1958 118),(R u116 Z2663 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u120 (R u118 Z2762 118) 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z595,Z3620,Z595,Z595⟩,(R u89 Z1382 89),(R (R Z2024 u104 104) u119 119)⟩,⟨⟨Z174,Z3081,Z174,Z174⟩,⟨(R Z721 u80 80),Z3771,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1503,Z2234⟩,⟨⟨Z284,Z3318,Z284,Z284⟩,⟨(R Z962 u17 17),Z3907,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1595,Z2345⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3454,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1164,Z1833,Z2430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2957,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z622,Z3660,Z622,Z622⟩,Z1411,(R u41 Z2121 41)⟩,⟨⟨Z193,(R Z3127 u57 57),Z193,Z193⟩,⟨(R Z749 u16 16),Z3830,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1525,Z2260⟩,⟨⟨Z304,Z3337,Z304,Z304⟩,(R (R Z1014 u24 24) u52 52),(R (R (R Z1630 u16 16) u24 24) u64 64),Z2372⟩,⟨⟨Z496,Z3503,Z496,Z496⟩,(R u25 Z1256 25),Z1879,(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2997 u114 114) u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z653,Z3686,Z653,Z653⟩,Z1438,(R u105 Z2153 105)⟩,⟨⟨(R u65 Z227 65),(R (R Z3182 u54 54) u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z883,Z3862,Z883,Z883⟩,Z1550,(R u41 Z2282 41)⟩,⟨⟨Z329,Z3392,Z329,Z329⟩,(R Z1068 u17 17),Z1729,Z2389⟩,⟨⟨Z529,Z3531,Z529,Z529⟩,(R u25 Z1297 25),Z1924,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z150,Z3032,Z150,Z150⟩,⟨(R Z695 u16 16),Z3746,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1465 25),(R u105 Z2199 105)⟩,⟨⟨Z261,Z3229,Z261,Z261⟩,⟨(R (R Z931 u81 81) u114 114),Z3879,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1570,(R u105 Z2319 105)⟩,⟨⟨Z348,Z3428,Z348,Z348⟩,(R (R Z1117 u24 24) u54 54),Z1782,Z2411⟩,⟨⟨Z565,Z3575,Z565,Z565⟩,(R u25 Z1345 25),Z1977,(R u120 (R u116 Z2673 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u120 (R u118 Z2775 118) 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z605,Z3639,Z605,Z605⟩,Z1399,(R (R Z2028 u104 104) u119 119)⟩,⟨⟨Z179,Z3088,Z179,Z179⟩,⟨Z736,Z3780,Z736,Z736⟩,Z1510,Z2238⟩,⟨⟨Z288,Z3322,Z288,Z288⟩,⟨Z980,Z3914,Z980,Z980⟩,Z1599,Z2349⟩,⟨⟨Z472,Z3460,Z472,Z472⟩,(R Z1169 u24 24),(R (R Z1843 u40 40) u52 52),Z2434⟩⟩,⟨⟨⟨Z88,Z2961,Z88,Z88⟩,⟨Z632,Z3668,Z632,Z632⟩,Z1418,(R u41 Z2125 41)⟩,⟨⟨(R u1 Z200 1),Z3134,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z764,Z3848,Z764,Z764⟩,Z1534,Z2265⟩,⟨⟨Z308,Z3341,Z308,Z308⟩,(R u116 Z1025 116),(R (R Z1654 u88 88) u128 128),Z2376⟩,⟨⟨Z500,Z3509,Z500,Z500⟩,(R u89 Z1272 89),Z1886,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3006,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z670 u73 73),Z3701,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1444,(R u41 Z2173 41)⟩,⟨⟨(R u65 Z237 65),(R u118 Z3192 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z897,Z3866,Z897,Z897⟩,Z1555,(R u41 Z2289 41)⟩,⟨⟨Z333,Z3397,Z333,Z333⟩,Z1076,Z1753,Z2396⟩,⟨⟨(R Z535 u9 9),Z3538,(R Z535 u9 9),(R Z535 u9 9)⟩,(R u89 Z1317 89),Z1942,(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨⟨Z154,Z3044,Z154,Z154⟩,⟨Z703,Z3754,Z703,Z703⟩,(R u89 Z1478 89),(R u105 Z2209 105)⟩,⟨⟨Z265,(R Z3233 u64 64),Z265,Z265⟩,⟨Z936,Z3883,Z936,Z936⟩,Z1579,Z2329⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3434,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R Z1121 u24 24) u54 54),(R Z1791 u33 33),Z2415⟩,⟨⟨Z573,Z3589,Z573,Z573⟩,(R u25 Z1355 25),Z1991,(R u49 Z2692 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2705 u54 54),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z586 u16 16),Z3613,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1369 89),(R Z1998 u40 40)⟩,⟨⟨Z159,Z3068,Z159,Z159⟩,⟨Z714,Z3761,Z714,Z714⟩,(R u89 Z1486 89),Z2223⟩,⟨⟨Z270,Z3253,Z270,Z270⟩,⟨Z945,Z3896,Z945,Z945⟩,Z1585,Z2338⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3443,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R Z1142 u88 88),Z1810,Z2423⟩⟩,⟨⟨⟨Z61,Z2802,Z61,Z61⟩,⟨(R Z614 u80 80),Z3649,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1404,(R u105 Z2101 105)⟩,⟨⟨Z185,Z3108,Z185,Z185⟩,⟨Z742,Z3789,Z742,Z742⟩,Z1515,Z2243⟩,⟨⟨Z296,Z3327,Z296,Z296⟩,Z989,Z1604,Z2364⟩,⟨⟨Z477,Z3467,Z477,Z477⟩,Z1188,(R u116 Z1860 116),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2970 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z640 u9 9),Z3675,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1430,(R u105 Z2145 105)⟩,⟨⟨(R u1 Z211 1),Z3158,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z769,Z3855,Z769,Z769⟩,Z1540,Z2270⟩,⟨⟨Z316,Z3357,Z316,Z316⟩,Z1045,Z1712,Z2381⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,(R u25 Z1289 25),Z1900,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3018,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z679,Z3716,Z679,Z679⟩,(R u25 Z1452 25),(R u41 Z2183 41)⟩,⟨⟨Z251,(R Z3207 u128 128),Z251,Z251⟩,⟨Z902,Z3872,Z902,Z902⟩,Z1560,(R u105 Z2303 105)⟩,⟨⟨Z341,Z3417,Z341,Z341⟩,(R Z1094 u81 81),Z1765,Z2401⟩,⟨⟨Z545,Z3553,Z545,Z545⟩,(R u89 Z1322 89),(R Z1949 u54 54),(R u120 (R u116 Z2659 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2724 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z591 u16 16),Z3617,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1379 89),(R Z2002 u40 40)⟩,⟨⟨Z165,(R Z3076 u52 52),Z165,Z165⟩,⟨(R Z718 u80 80),Z3765,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1497,Z2231⟩,⟨⟨Z277,(R (R Z3261 u119 119) u128 128),Z277,Z277⟩,⟨(R Z957 u17 17),Z3902,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1589,Z2342⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3449,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1161,Z1820,Z2427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z618,Z3654,Z618,Z618⟩,Z1408,Z2117⟩,⟨⟨Z190,Z3119,Z190,Z190⟩,⟨(R Z746 u16 16),Z3803,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1519,Z2257⟩,⟨⟨Z300,Z3332,Z300,Z300⟩,(R Z1010 u24 24),(R (R Z1627 u16 16) u24 24),Z2368⟩,⟨⟨(R Z482 u9 9),Z3495,(R Z482 u9 9),(R Z482 u9 9)⟩,(R (R Z1198 u88 88) u119 119),Z1873,Z2462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2991,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z646,Z3682,Z646,Z646⟩,Z1434,(R u105 Z2149 105)⟩,⟨⟨(R u65 Z221 65),(R (R Z3179 u54 54) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z773 u80 80),Z3859,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1546,Z2276⟩,⟨⟨Z320,Z3375,Z320,Z320⟩,Z1052,Z1726,Z2386⟩,⟨⟨Z520,Z3527,Z520,Z520⟩,(R u25 Z1294 25),Z1913,Z2575⟩⟩,⟨⟨⟨Z147,(R Z3025 u57 57),Z147,Z147⟩,⟨(R Z692 u16 16),Z3735,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1459 25),Z2195⟩,⟨⟨Z258,Z3225,Z258,Z258⟩,⟨Z920,Z3876,Z920,Z920⟩,Z1567,(R u105 Z2313 105)⟩,⟨⟨Z345,Z3424,Z345,Z345⟩,Z1103,Z1773,Z2405⟩,⟨⟨Z557,Z3560,Z557,Z557⟩,(R u25 Z1342 25),(R u118 Z1960 118),(R u116 Z2664 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u120 (R u118 Z2763 118) 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z599,Z3632,Z599,Z599⟩,(R u89 Z1383 89),(R Z2025 u104 104)⟩,⟨⟨Z175,Z3082,Z175,Z175⟩,⟨(R Z723 u80 80),Z3773,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1504,Z2235⟩,⟨⟨Z285,Z3319,Z285,Z285⟩,⟨Z967,Z3908,Z967,Z967⟩,Z1596,Z2346⟩,⟨⟨Z459,Z3455,Z459,Z459⟩,Z1165,(R (R Z1839 u40 40) u52 52),Z2431⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2958,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z626,Z3661,Z626,Z626⟩,Z1412,(R u41 Z2122 41)⟩,⟨⟨Z194,(R Z3130 u57 57),Z194,Z194⟩,⟨Z750,Z3842,Z750,Z750⟩,Z1528,Z2261⟩,⟨⟨Z305,Z3338,Z305,Z305⟩,(R (R Z1015 u24 24) u52 52),(R (R (R Z1631 u16 16) u24 24) u64 64),Z2373⟩,⟨⟨Z497,Z3505,Z497,Z497⟩,(R u25 Z1257 25),Z1880,(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2999,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z658,Z3688,Z658,Z658⟩,Z1439,Z2169⟩,⟨⟨(R u65 Z231 65),(R Z3183 u54 54),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z894,Z3863,Z894,Z894⟩,Z1551,(R u41 Z2283 41)⟩,⟨⟨Z330,Z3393,Z330,Z330⟩,Z1070,Z1731,Z2390⟩,⟨⟨Z530,Z3533,Z530,Z530⟩,(R u25 Z1298 25),Z1929,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z151,Z3035,Z151,Z151⟩,⟨Z696,Z3749,Z696,Z696⟩,(R u25 Z1466 25),(R u105 Z2200 105)⟩,⟨⟨Z262,Z3230,Z262,Z262⟩,⟨(R (R Z932 u81 81) u114 114),Z3880,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1571,(R u105 Z2320 105)⟩,⟨⟨Z349,Z3430,Z349,Z349⟩,(R (R Z1118 u24 24) u54 54),Z1784,Z2412⟩,⟨⟨Z567,Z3577,Z567,Z567⟩,(R u25 Z1352 25),Z1988,(R u116 Z2674 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u120 (R u118 Z2776 118) 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z607,Z3641,Z607,Z607⟩,Z1400,(R u41 Z2085 41)⟩,⟨⟨Z180,(R u116 Z3098 116),Z180,Z180⟩,⟨Z737,Z3782,Z737,Z737⟩,Z1511,Z2239⟩,⟨⟨Z289,Z3323,Z289,Z289⟩,⟨Z981,Z3915,Z981,Z981⟩,Z1600,Z2351⟩,⟨⟨Z473,Z3462,Z473,Z473⟩,(R Z1170 u24 24),(R (R Z1844 u40 40) u52 52),Z2435⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2963,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z633,Z3670,Z633,Z633⟩,Z1425,(R u41 Z2126 41)⟩,⟨⟨(R u1 Z201 1),Z3135,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z765,Z3849,Z765,Z765⟩,Z1536,Z2266⟩,⟨⟨Z309,Z3343,Z309,Z309⟩,(R u116 Z1035 116),(R (R Z1655 u80 80) u128 128),Z2377⟩,⟨⟨Z501,Z3510,Z501,Z501⟩,(R u89 Z1273 89),Z1891,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3007,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3703,Z671,Z671⟩,Z1445,(R u41 Z2174 41)⟩,⟨⟨Z244,(R u118 Z3193 118),Z244,Z244⟩,⟨Z898,Z3868,Z898,Z898⟩,Z1556,(R u41 Z2293 41)⟩,⟨⟨Z334,Z3399,Z334,Z334⟩,Z1082,Z1756,Z2397⟩,⟨⟨(R Z536 u9 9),Z3539,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1318 89),(R (R Z1945 u40 40) u54 54),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨⟨Z155,(R Z3049 u121 121),Z155,Z155⟩,⟨Z704,Z3756,Z704,Z704⟩,(R u89 Z1479 89),(R u105 Z2210 105)⟩,⟨⟨Z266,(R Z3234 u64 64),Z266,Z266⟩,⟨Z941,Z3884,Z941,Z941⟩,Z1581,Z2331⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3436,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u118 Z1130 118),Z1796,Z2416⟩,⟨⟨Z575,Z3591,Z575,Z575⟩,(R u25 Z1356 25),Z1992,(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u118 (R u113 Z2712 113) 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z587 u16 16),Z3614,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1370 89),(R Z1999 u40 40)⟩,⟨⟨Z160,(R (R Z3073 u52 52) u64 64),Z160,Z160⟩,⟨Z715,Z3762,Z715,Z715⟩,(R u89 Z1490 89),Z2228⟩,⟨⟨Z272,(R (R Z3258 u119 119) u128 128),Z272,Z272⟩,⟨Z946,Z3897,Z946,Z946⟩,Z1586,Z2339⟩,⟨⟨Z380,Z3445,Z380,Z380⟩,Z1148,(R Z1815 u97 97),Z2424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z615,Z3651,Z615,Z615⟩,Z1405,(R u105 Z2102 105)⟩,⟨⟨Z186,Z3109,Z186,Z186⟩,⟨Z743,Z3791,Z743,Z743⟩,Z1516,Z2254⟩,⟨⟨Z297,Z3328,Z297,Z297⟩,Z991,Z1605,Z2365⟩,⟨⟨Z478,Z3488,Z478,Z478⟩,Z1191,(R u116 Z1864 116),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2971 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z641 u9 9),Z3677,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1431,(R u105 Z2146 105)⟩,⟨⟨(R u1 Z212 1),Z3164,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z770,Z3856,Z770,Z770⟩,Z1542,Z2271⟩,⟨⟨Z317,Z3363,Z317,Z317⟩,Z1046,Z1723,Z2382⟩,⟨⟨Z517,Z3522,Z517,Z517⟩,(R u25 Z1290 25),Z1901,(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z139,Z3019,Z139,Z139⟩,⟨Z688,Z3719,Z688,Z688⟩,(R u25 Z1453 25),(R u41 Z2184 41)⟩,⟨⟨Z255,Z3211,Z255,Z255⟩,⟨Z903,Z3873,Z903,Z903⟩,Z1561,(R u105 Z2307 105)⟩,⟨⟨Z342,Z3418,Z342,Z342⟩,Z1095,Z1770,Z2402⟩,⟨⟨Z546,Z3555,Z546,Z546⟩,(R u89 Z1324 89),(R (R Z1950 u40 40) u54 54),(R u120 (R u116 Z2660 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2725 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z593,Z3618,Z593,Z593⟩,(R u89 Z1380 89),Z2018⟩,⟨⟨Z172,(R (R Z3077 u52 52) u64 64),Z172,Z172⟩,⟨(R Z719 u80 80),Z3767,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1500,Z2232⟩,⟨⟨Z281,(R (R Z3262 u119 119) u128 128),Z281,Z281⟩,⟨(R Z958 u17 17),Z3903,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1593,Z2343⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3451,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1162,Z1822,Z2428⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2807,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z620,Z3656,Z620,Z620⟩,Z1409,(R u41 Z2119 41)⟩,⟨⟨Z191,Z3120,Z191,Z191⟩,⟨(R Z747 u16 16),Z3806,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1520,Z2258⟩,⟨⟨Z302,Z3333,Z302,Z302⟩,(R (R Z1011 u24 24) u52 52),(R (R Z1628 u24 24) u64 64),Z2370⟩,⟨⟨(R Z483 u9 9),Z3496,(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R Z1199 u88 88) u119 119),Z1874,(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2993 u114 114) u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z647,Z3683,Z647,Z647⟩,Z1436,(R u105 Z2150 105)⟩,⟨⟨(R u65 Z225 65),(R (R Z3180 u54 54) u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z774 u80 80),Z3860,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1548,(R u41 Z2277 41)⟩,⟨⟨Z326,Z3384,Z326,Z326⟩,Z1056,Z1727,Z2387⟩,⟨⟨Z521,Z3528,Z521,Z521⟩,(R u25 Z1295 25),(R Z1922 u97 97),(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z148,Z3030,Z148,Z148⟩,⟨(R Z693 u16 16),Z3739,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1460 25),(R u105 Z2197 105)⟩,⟨⟨Z259,Z3226,Z259,Z259⟩,⟨Z921,Z3877,Z921,Z921⟩,Z1568,(R u105 Z2314 105)⟩,⟨⟨Z346,Z3425,Z346,Z346⟩,Z1112,Z1774,Z2408⟩,⟨⟨(R Z562 u73 73),Z3561,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1343 25),(R u118 Z1970 118),(R u120 (R u116 Z2671 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u120 (R u118 Z2764 118) 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z600,Z3635,Z600,Z600⟩,Z1392,(R (R Z2026 u104 104) u119 119)⟩,⟨⟨Z176,(R u116 Z3086 116),Z176,Z176⟩,⟨Z724,Z3774,Z724,Z724⟩,Z1508,Z2236⟩,⟨⟨Z286,Z3320,Z286,Z286⟩,⟨Z968,Z3909,Z968,Z968⟩,Z1597,Z2347⟩,⟨⟨Z470,Z3456,Z470,Z470⟩,Z1166,(R Z1840 u40 40),Z2432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2959,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z627,Z3665,Z627,Z627⟩,Z1413,(R u41 Z2123 41)⟩,⟨⟨(R u1 Z195 1),(R Z3131 u57 57),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z761,Z3845,Z761,Z761⟩,Z1529,Z2262⟩,⟨⟨Z306,Z3339,Z306,Z306⟩,(R u116 Z1019 116),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2374⟩,⟨⟨Z498,Z3506,Z498,Z498⟩,(R u25 Z1261 25),Z1881,(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z660,Z3697,Z660,Z660⟩,Z1440,Z2170⟩,⟨⟨(R u65 Z232 65),(R (R Z3184 u54 54) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z895,Z3864,Z895,Z895⟩,Z1552,(R u41 Z2287 41)⟩,⟨⟨Z331,Z3394,Z331,Z331⟩,Z1071,(R Z1736 u33 33),Z2391⟩,⟨⟨Z531,Z3534,Z531,Z531⟩,(R u89 Z1315 89),Z1931,(R Z2600 u52 52)⟩⟩,⟨⟨⟨Z152,Z3042,Z152,Z152⟩,⟨(R Z697 u16 16),Z3752,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1471,(R u105 Z2207 105)⟩,⟨⟨Z263,Z3231,Z263,Z263⟩,⟨(R (R Z933 u81 81) u114 114),Z3881,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1572,(R u105 Z2321 105)⟩,⟨⟨Z352,Z3432,Z352,Z352⟩,(R (R Z1119 u24 24) u54 54),Z1785,Z2413⟩,⟨⟨Z568,Z3581,Z568,Z568⟩,(R u25 Z1353 25),Z1989,(R u116 (R Z2678 u114 114) 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u118 Z2780 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z611,Z3642,Z611,Z611⟩,Z1401,(R u41 Z2086 41)⟩,⟨⟨Z181,(R Z3101 u128 128),Z181,Z181⟩,⟨Z738,Z3783,Z738,Z738⟩,Z1512,Z2240⟩,⟨⟨Z290,Z3324,Z290,Z290⟩,⟨(R Z984 u81 81),Z3916,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1601,Z2357⟩,⟨⟨Z474,Z3463,Z474,Z474⟩,(R Z1171 u24 24),(R u116 Z1852 116),Z2436⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2964,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z634,Z3671,Z634,Z634⟩,Z1426,(R u41 Z2127 41)⟩,⟨⟨(R u1 Z205 1),Z3147,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z766,Z3850,Z766,Z766⟩,Z1537,Z2267⟩,⟨⟨Z310,Z3345,Z310,Z310⟩,(R Z1036 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),Z2378⟩,⟨⟨Z505,Z3512,Z505,Z505⟩,(R u89 Z1277 89),(R Z1896 u33 33),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3009,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3704,Z676,Z676⟩,Z1446,Z2177⟩,⟨⟨Z247,Z3194,Z247,Z247⟩,⟨Z899,Z3869,Z899,Z899⟩,Z1557,(R u41 Z2294 41)⟩,⟨⟨Z335,Z3412,Z335,Z335⟩,Z1083,(R (R Z1761 u97 97) u114 114),Z2398⟩,⟨⟨(R Z538 u9 9),Z3540,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1319 89),(R Z1946 u40 40),(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z156,(R Z3051 u121 121),Z156,Z156⟩,⟨Z705,Z3758,Z705,Z705⟩,(R u89 Z1480 89),(R u105 Z2211 105)⟩,⟨⟨Z267,(R Z3235 u64 64),Z267,Z267⟩,⟨Z942,Z3885,Z942,Z942⟩,Z1582,Z2332⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3437,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u118 Z1131 118),Z1797,Z2417⟩,⟨⟨Z579,Z3594,Z579,Z579⟩,(R u25 Z1357 25),Z1993,(R u49 Z2698 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700489 ok700489)
