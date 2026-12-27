import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s698907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547845) (lf 57349) (lf 57349)) (node (lf 118208171548823) (lf 3195139) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015240155307) (lf 3473791) (lf 105015240155307) (lf 105015240155307)) (lf 128656552321162)) (node (node (lf 40133852209157) (lf 68726792429613) (lf 40133852209157) (lf 40133852209157)) (node (lf 1279038238836817932) (lf 3391773) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 4228309015) (lf 114912858317001)) (node (node (lf 42334217707533) (lf 68727329300565) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517145063557) (lf 3408193) (lf 99517145063557) (lf 99517145063557)) (lf 8389107741) (lf 16577667287)) (node (node (lf 113810124955783) (lf 139105067163835) (lf 113810124955783) (lf 113810124955783)) (node (lf 828759099802157192) (lf 3490145) (lf 828759099802157192) (lf 828759099802157192)) (lf 47833655336967) (lf 53332689936415))) (node (node (node (lf 2483200005) (lf 16577847527) (lf 2483200005) (lf 2483200005)) (node (lf 48929945346057) (lf 3490053) (lf 48929945346057) (lf 48929945346057)) (node (lf 8781505959233624260750) (lf 2080894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 112713566560397)) (node (node (lf 92919001325701) (lf 69826438324271) (lf 92919001325701) (lf 92919001325701)) (node (lf 52231030431771) (lf 3211559) (lf 52231030431771) (lf 52231030431771)) (lf 9076653869361651826838) (lf 132506252353737)) (node (node (lf 86321394720901) (lf 1135041811574325428) (lf 86321394720901) (lf 86321394720901)) (node (lf 56627600613383) (lf 3375433) (lf 56627600613383) (lf 56627600613383)) (lf 34638576082975) (lf 12691792317210438565960)) (node (node (lf 97316511015053) (lf 139105067245789) (lf 97316511015053) (lf 97316511015053)) (node (lf 129205167038635) (lf 3359083) (lf 129205167038635) (lf 129205167038635)) (lf 1035945575865442438) (lf 140202833862863))) (node (node (node (lf 1543577607) (lf 1925227) (lf 1543577607) (lf 1543577607)) (node (lf 14563877013) (lf 3244303) (lf 14563877013) (lf 14563877013)) (lf 483381) (lf 61029271330887)) (node (node (lf 2885787659) (lf 140203773485263) (lf 2885787659) (lf 2885787659)) (node (lf 14966579351) (lf 3391789) (lf 14966579351) (lf 14966579351)) (lf 12416524441) (lf 1744981)) (node (node (lf 1171471) (lf 135805189939383) (lf 1171471) (lf 1171471)) (node (lf 127005875298439) (lf 3359055) (lf 127005875298439) (lf 127005875298439)) (lf 1144019320927797406) (lf 14564270233)) (node (node (lf 46730922074117) (lf 14093884494345342271550) (lf 46730922074117) (lf 46730922074117)) (node (lf 59927477723149) (lf 3506545) (lf 59927477723149) (lf 59927477723149)) (lf 12101532535098123517960) (lf 193520556818520))) (node (node (node (lf 13355835527) (lf 16846250155) (lf 13355835527) (lf 13355835527)) (node (lf 10404369013426366930954) (lf 3227927) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 7852171301) (lf 122609439695047)) (node (node (lf 11476885643) (lf 1657386792662171752) (lf 11476885643) (lf 11476885643)) (node (lf 123155906756752) (lf 3391797) (lf 123155906756752) (lf 123155906756752)) (lf 16845889723) (lf 16443416725)) (node (node (lf 43433863667727) (lf 140753864687800) (lf 43433863667727) (lf 43433863667727)) (node (lf 10920940896786378440712) (lf 3211609) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 112713432342661) (lf 121510330736797)) (node (node (lf 954862087519273109) (lf 9445881521099197104318) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 96768634421388) (lf 3187075) (lf 96768634421388) (lf 96768634421388)) (lf 58829174317131) (lf 1892581)))) (node (node (node (node (lf 1106053) (lf 1892455) (lf 1106053) (lf 1106053)) (node (lf 100615985488007) (lf 3260675) (lf 100615985488007) (lf 100615985488007)) (node (lf 96218744414351) (lf 1245208) (lf 96218744414351) (lf 96218744414351)) (lf 42336231399437)) (node (node (lf 40134926016521) (lf 110016824868412175078228012) (lf 40134926016521) (lf 40134926016521)) (node (lf 1279055281468375052) (lf 3522845) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 7986405399) (lf 123709085573321)) (node (node (lf 42334217805837) (lf 1675407238955302964) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 3522881) (lf 125906229502117) (lf 125906229502117)) (lf 68723570745373) (lf 16577650887)) (node (node (lf 7600842271574581174410) (lf 138555311341754) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 58827026571307) (lf 3195235) (lf 58827026571307) (lf 58827026571307)) (lf 118211393167559) (lf 69825364451359))) (node (node (node (lf 9463472261) (lf 16577781927) (lf 9463472261) (lf 9463472261)) (node (lf 48932092846101) (lf 3383707) (lf 48932092846101) (lf 48932092846101)) (lf 97318524493969) (lf 990906280989769924)) (node (node (lf 110511187435657) (lf 61029808201775) (lf 110511187435657) (lf 110511187435657)) (node (lf 52231030431759) (lf 3326247) (lf 52231030431759) (lf 52231030431759)) (lf 31339772715033) (lf 8855446076609906966728)) (node (node (lf 112710479126669) (lf 69826975031351) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109426215) (lf 3490121) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 69823216672799) (lf 14564384969)) (node (node (lf 9731940489) (lf 140754468946140) (lf 9731940489) (lf 9731940489)) (node (lf 129204361715851) (lf 3244397) (lf 129204361715851) (lf 129204361715851)) (lf 57730333745223) (lf 122609976598687))) (node (node (node (lf 2617368583) (lf 7315742763) (lf 2617368583) (lf 2617368583)) (node (lf 1269787) (lf 3440913) (lf 1269787) (lf 1269787)) (lf 1532085) (lf 12322848423038629232654)) (node (node (lf 5033287691) (lf 140203773452463) (lf 5033287691) (lf 5033287691)) (node (lf 10671595665) (lf 3359023) (lf 10671595665) (lf 10671595665)) (lf 4094124075) (lf 7852433477)) (node (node (lf 17043571204103) (lf 16577896633) (lf 17043571204103) (lf 17043571204103)) (node (lf 22542605918217) (lf 3490127) (lf 22542605918217) (lf 22542605918217)) (lf 21475344444) (lf 6376087579)) (node (node (lf 10182836931263069331460) (lf 141304358756543) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11068532865973856059404) (lf 3277173) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 114912455614601) (lf 15101321433))) (node (node (node (lf 7305658333200028598407) (lf 62129722712141) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102814874558603) (lf 3375385) (lf 102814874558603) (lf 102814874558603)) (lf 12416622741) (lf 122609439694991)) (node (node (lf 1155085) (lf 202317723697256) (lf 1155085) (lf 1155085)) (node (lf 24741763391493) (lf 3506487) (lf 24741763391493) (lf 24741763391493)) (lf 1126004372998013082) (lf 7986683991)) (node (node (lf 96216999387275) (lf 69827377979451) (lf 96216999387275) (lf 96216999387275)) (node (lf 92919941079177) (lf 3359067) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 1008927826794610844)) (node (node (lf 17044108140551) (lf 141304359002353) (lf 17044108140551) (lf 17044108140551)) (node (lf 61027123585067) (lf 3277179) (lf 61027123585067) (lf 61027123585067)) (lf 58829040082955) (lf 1876069)))) (node (node (node (node (lf 1089541) (lf 7047274535) (lf 1089541) (lf 1089541)) (node (lf 963870386419859607) (lf 3326211) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015105872015) (lf 1409068) (lf 105015105872015) (lf 105015105872015)) (lf 1495237412451287052)) (node (node (lf 92918464454791) (lf 62129856929839) (lf 92918464454791) (lf 92918464454791)) (node (lf 14832345229) (lf 3473695) (lf 14832345229) (lf 14832345229)) (lf 12416639127) (lf 123709085573265)) (node (node (lf 81000834017453136196747268) (lf 16980549845) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026919682362613892) (lf 3260741) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4228341791) (lf 1777753)) (node (node (lf 9346855575561) (lf 68727732019261) (lf 9346855575561) (lf 9346855575561)) (node (lf 10994520702001000833034) (lf 3342691) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 118210990497927) (lf 69825364353055))) (node (node (node (lf 10000375941) (lf 62129454243881) (lf 10000375941) (lf 10000375941)) (node (lf 10330573028832560988180) (lf 3391755) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 132503030833321) (lf 990904631520952460)) (node (node (lf 7379382255801213173892) (lf 132507192090831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551960982613777399822) (lf 3506473) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 3825541145) (lf 8855446076609906933904)) (node (node (lf 112711552835717) (lf 17114783975) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218610196615) (lf 3293515) (lf 96218610196615) (lf 96218610196615)) (lf 140200551866543) (lf 15101272277)) (node (node (lf 11879456905) (lf 69827243663455) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 3285391) (lf 1417261) (lf 1417261)) (lf 48933166948361) (lf 1144037465621446814))) (node (node (node (lf 4765048839) (lf 8255266891) (lf 4765048839) (lf 4765048839)) (node (lf 32437539397643) (lf 3178773) (lf 32437539397643) (lf 32437539397643)) (lf 4094107701) (lf 100949364644899552838074382)) (node (node (lf 80396297311661228071944203) (lf 9372026984762366017710) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15100797073) (lf 3506479) (lf 15100797073) (lf 15100797073)) (lf 4228341787) (lf 14832836821)) (node (node (lf 43432789811215) (lf 17248985273) (lf 43432789811215) (lf 43432789811215)) (node (lf 31338833158153) (lf 3227987) (lf 31338833158153) (lf 31338833158153)) (lf 46734412161093) (lf 12765696389844702937114)) (node (node (lf 10182981059645553156100) (lf 140204578824415) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318390292621) (lf 3211639) (lf 97318390292621) (lf 97318390292621)) (lf 972891882211819716) (lf 15101305041))) (node (node (node (lf 40133315338247) (lf 59930564993069) (lf 40133315338247) (lf 40133315338247)) (node (lf 102265051635850) (lf 3522841) (lf 102265051635850) (lf 102265051635850)) (lf 16443154581) (lf 131405532684431)) (node (node (lf 24740957888523) (lf 141303419117745) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528088969221) (lf 3309881) (lf 55528088969221) (lf 55528088969221)) (lf 33539064438813) (lf 7986733143)) (node (node (lf 113809185431687) (lf 69827243630683) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318121808009) (lf 3277151) (lf 97318121808009) (lf 97318121808009)) (lf 1026932878649892996) (lf 1826911)) (node (node (lf 47830433718279) (lf 141304358904033) (lf 47830433718279) (lf 47830433718279)) (node (lf 61027123585039) (lf 3391869) (lf 61027123585039) (lf 61027123585039)) (lf 12175328513094859710474) (lf 7047258149)))) (node (node (node (node (lf 4630585349) (lf 7986798663) (lf 4630585349) (lf 4630585349)) (node (lf 13745439023113) (lf 3424517) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715651750) (lf 1687630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1495254455082844172)) (node (node (lf 110512261111943) (lf 69826572574799) (lf 110512261111943) (lf 110512261111943)) (node (lf 34636696870935) (lf 3227941) (lf 34636696870935) (lf 34636696870935)) (lf 16577454263) (lf 114912724066449)) (node (node (lf 112709673787531) (lf 16443416757) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841275035655) (lf 3211591) (lf 25841275035655) (lf 25841275035655)) (lf 8523341879) (lf 53332287332425)) (node (node (lf 149534722342924) (lf 1711436586065690684) (lf 149534722342924) (lf 149534722342924)) (node (lf 102816082665643) (lf 3178857) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173319) (lf 105785658223678075989245982))) (node (node (node (lf 13221798021) (lf 57731139051561) (lf 13221798021) (lf 13221798021)) (node (lf 10268893321) (lf 3260685) (lf 10268893321) (lf 10268893321)) (lf 1080961229026328720) (lf 61028197556295)) (node (node (lf 7379454317793767399556) (lf 132507192058031) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819095707) (lf 3260715) (lf 12819095707) (lf 12819095707)) (lf 12416639129) (lf 745559)) (node (node (lf 7527046280383705464964) (lf 16577781943) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127004935774343) (lf 3440973) (lf 127004935774343) (lf 127004935774343)) (lf 140200551833759) (lf 14564368537)) (node (node (lf 1220629) (lf 14093884496544902529118) (lf 1220629) (lf 1220629)) (node (lf 59927477723179) (lf 3408241) (lf 59927477723179) (lf 59927477723179)) (lf 12101460469257547055112) (lf 193520556818520))) (node (node (node (lf 11208302727) (lf 16846282987) (lf 11208302727) (lf 11208302727)) (node (lf 50029859659787) (lf 3293461) (lf 50029859659787) (lf 50029859659787)) (lf 4094074917) (lf 114912858300559)) (node (node (lf 13624254603) (lf 9372022478413690945710) (lf 13624254603) (lf 13624254603)) (node (lf 15100747921) (lf 3227955) (lf 15100747921) (lf 15100747921)) (lf 8254873627) (lf 14832804037)) (node (node (lf 43433863536651) (lf 140753999134904) (lf 43433863536651) (lf 43433863536651)) (node (lf 10920724715757726105608) (lf 3391829) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11953940565910847266820) (lf 139103322218701)) (node (node (lf 99516339626117) (lf 140204310257855) (lf 99516339626117) (lf 99516339626117)) (node (lf 96768634470564) (lf 3309943) (lf 96768634470564) (lf 96768634470564)) (lf 972891882211819656) (lf 843877))) (node (node (node (lf 13745036271621) (lf 68727060930637) (lf 13745036271621) (lf 13745036271621)) (node (lf 33537051025429) (lf 3277083) (lf 33537051025429) (lf 33537051025429)) (lf 3825655847) (lf 8781587041621250719886)) (node (node (lf 24740152582149) (lf 1153054011731607728) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348927599370608644) (lf 3309885) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4094074909) (lf 7986667543)) (node (node (lf 96217938911371) (lf 13946297033705294348346) (lf 96217938911371) (lf 96217938911371)) (node (lf 828759099802173604) (lf 3375457) (lf 828759099802173604) (lf 828759099802173604)) (lf 47834058006599) (lf 53332690001999)) (node (node (lf 10256777044238889312262) (lf 17248952545) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11142328850567594852366) (lf 3539325) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 113813212455051) (lf 7852564549))))) (node (node (node (node (node (lf 90117) (lf 16443547813) (lf 90117) (lf 90117)) (node (lf 100615582834823) (lf 3219847) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015240155303) (lf 3506559) (lf 105015240155303) (lf 105015240155303)) (lf 128656686538890)) (node (node (lf 40134925950981) (lf 59930162339885) (lf 40134925950981) (lf 40134925950981)) (node (lf 1279055281468424212) (lf 3440925) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 7986470967) (lf 123709085573325)) (node (node (lf 24740957888517) (lf 68727329300533) (lf 24740957888517) (lf 24740957888517)) (node (lf 125906229469349) (lf 3440961) (lf 125906229469349) (lf 125906229469349)) (lf 33538661785629) (lf 14564384919)) (node (node (lf 113811198697607) (lf 140204578791611) (lf 113811198697607) (lf 113811198697607)) (node (lf 1400875) (lf 3514795) (lf 1400875) (lf 1400875)) (lf 56629748359175) (lf 69825498701855))) (node (node (node (lf 4630683653) (lf 16040911047) (lf 4630683653) (lf 4630683653)) (node (lf 48932092846103) (lf 3514795) (lf 48932092846103) (lf 48932092846103)) (lf 97318524526761) (lf 121509793849485)) (node (node (lf 110511187370117) (lf 61030076637231) (lf 110511187370117) (lf 110511187370117)) (node (lf 34636696838159) (lf 3227943) (lf 34636696838159) (lf 34636696838159)) (lf 1515577) (lf 123709085524113)) (node (node (lf 95117487743109) (lf 2023543) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239724199943) (lf 3408201) (lf 30239724199943) (lf 30239724199943)) (lf 69823216705583) (lf 12691760790363645214744)) (node (node (lf 9731956873) (lf 1153060609606975708) (lf 9731956873) (lf 9731956873)) (node (lf 129204227498123) (lf 3391851) (lf 129204227498123) (lf 129204227498123)) (lf 1646665) (lf 123710025097375))) (node (node (node (lf 2617319431) (lf 7449976939) (lf 2617319431) (lf 2617319431)) (node (lf 12416393353) (lf 3293455) (lf 12416393353) (lf 12416393353)) (lf 483383) (lf 61028197523471)) (node (node (lf 5033271307) (lf 140203773485231) (lf 5033271307) (lf 5033271307)) (node (lf 14966841503) (lf 3457325) (lf 14966841503) (lf 14966841503)) (lf 833265998702641304) (lf 5973385285)) (node (node (lf 17043571204107) (lf 1144050110474928310) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981128999046) (lf 3408207) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 4228358201) (lf 8265118743802991411352)) (node (node (lf 46732801155093) (lf 115457101795695841518534718) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068316684945203691532) (lf 3539313) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 114912455614661) (lf 23623114840))) (node (node (node (lf 11208417415) (lf 15772246187) (lf 11208417415) (lf 11208417415)) (node (lf 10404369013426501148682) (lf 3277079) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7852171285) (lf 131405532717255)) (node (node (lf 13624369291) (lf 1657386792662171752) (lf 13624369291) (lf 13624369291)) (node (lf 123155772539024) (lf 3424565) (lf 123155772539024) (lf 123155772539024)) (lf 12550758555) (lf 9003002018649834291348)) (node (node (lf 81604190059559036492267526) (lf 2056315) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 10920940896786378424328) (lf 3277145) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 125908377215173) (lf 139103053717661)) (node (node (lf 954862087250813060) (lf 9445881518900173848766) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1433647) (lf 3195259) (lf 1433647) (lf 1433647)) (lf 43435877294091) (lf 1925349)))) (node (node (node (node (lf 1138821) (lf 7449944167) (lf 1138821) (lf 1138821)) (node (lf 118208171532423) (lf 3285391) (lf 118208171532423) (lf 118208171532423)) (node (lf 131403384971431) (lf 1277980) (lf 131403384971431) (lf 131403384971431)) (lf 59928551710733)) (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 14832345243) (lf 3359007) (lf 14832345243) (lf 14832345243)) (lf 93696104730989123407757334) (lf 132505178595529)) (node (node (lf 80999653353768227677749252) (lf 1675407238955171892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 3547567) (lf 125905692565637) (lf 125905692565637)) (lf 95509714816837451367415836) (lf 14430036119)) (node (node (lf 7600842271574581174406) (lf 139654822969530) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32438747488267) (lf 3228003) (lf 32438747488267) (lf 32438747488267)) (lf 127007486189767) (lf 69825364418639))) (node (node (node (lf 10000343173) (lf 15503777959) (lf 10000343173) (lf 10000343173)) (node (lf 48932092846089) (lf 3424519) (lf 48932092846089) (lf 48932092846089)) (lf 132503030849705) (lf 8117504253868195217548)) (node (node (lf 110512261177481) (lf 69826438094895) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551816850382935736334) (lf 3408169) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 3825639465) (lf 8265082710607389065360)) (node (node (lf 112711552868493) (lf 65427854778423) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912192706764806) (lf 3539273) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823216607263) (lf 119311441666201)) (node (node (lf 97316510998665) (lf 139105000128732) (lf 97316510998665) (lf 97316510998665)) (node (lf 1053937981860438154) (lf 3309933) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 48933166964745) (lf 140202699579551))) (node (node (node (lf 4764852231) (lf 8255299691) (lf 4764852231) (lf 4764852231)) (node (lf 17044376608779) (lf 3457297) (lf 17044376608779) (lf 17044376608779)) (lf 1532087) (lf 12322920480632667160590)) (node (node (lf 2885902347) (lf 131407143362735) (lf 2885902347) (lf 2885902347)) (node (lf 15100797085) (lf 3408175) (lf 15100797085) (lf 15100797085)) (lf 4094124059) (lf 5704818709)) (node (node (lf 25839664226311) (lf 17249001657) (lf 25839664226311) (lf 25839664226311)) (node (lf 57727112241189) (lf 3539279) (lf 57727112241189) (lf 57727112241189)) (lf 21475344440) (lf 8255135819)) (node (node (lf 10182981046451145187332) (lf 140204578889967) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 90673421238057828838834188) (lf 3309941) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 119310502125705) (lf 15101321425))) (node (node (node (lf 1122313) (lf 62129722712109) (lf 1122313) (lf 1122313)) (node (lf 102815008776331) (lf 3408153) (lf 102815008776331) (lf 102815008776331)) (lf 16443187381) (lf 131405532717199)) (node (node (lf 15944059559947) (lf 141303419363537) (lf 15944059559947) (lf 15944059559947)) (node (lf 55528357437477) (lf 3178809) (lf 55528357437477) (lf 55528357437477)) (lf 4094124077) (lf 5973401623)) (node (node (lf 113809185431691) (lf 68727732002907) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716705222823) (lf 3391835) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289221) (lf 1135030266232471708)) (node (node (lf 30238650343447) (lf 141304359002337) (lf 30238650343447) (lf 30238650343447)) (node (lf 61026049810447) (lf 3309947) (lf 61026049810447) (lf 61026049810447)) (lf 58829979639883) (lf 7315726437)))) (node (node (node (node (lf 872488965) (lf 7986864231) (lf 872488965) (lf 872488965)) (node (lf 963870386017198214) (lf 3350935) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 131404458746023) (lf 1425454) (lf 131404458746023) (lf 131404458746023)) (lf 12249124496039062568972)) (node (node (lf 110510650499207) (lf 69826572574823) (lf 110510650499207) (lf 110510650499207)) (node (lf 990878240020267148) (lf 3490079) (lf 990878240020267148) (lf 990878240020267148)) (lf 16577405111) (lf 132505178595473)) (node (node (lf 81000834017453136398098436) (lf 16980549813) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1026919682631049348) (lf 3293509) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8523341883) (lf 53332287348809)) (node (node (lf 1224988445433233416) (lf 1711436586065756268) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736874783114616842) (lf 3391845) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 127007083520135) (lf 105785658228184424664186958))) (node (node (node (lf 11074117765) (lf 57731273269289) (lf 11074117765) (lf 11074117765)) (node (lf 10330573028832560988168) (lf 3490059) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 132503030833297) (lf 990906280989720716)) (node (node (lf 7379454313395251101828) (lf 132507192090799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960982613777367054) (lf 3522857) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 11511025036863824265240) (lf 8855446076609772716176)) (node (node (lf 112711552966797) (lf 17114783959) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338443943) (lf 3342667) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 123709622493337)) (node (node (lf 14026940553) (lf 69827243663423) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 3309935) (lf 24741897609229) (lf 24741897609229)) (lf 57729259970569) (lf 1144037465621381278))) (node (node (node (lf 79187223900077411688054791) (lf 8255266859) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 50029725442059) (lf 3195157) (lf 50029725442059) (lf 50029725442059)) (lf 3825639461) (lf 114912858300615)) (node (node (lf 9597722763) (lf 8855513644349823500462) (lf 9597722763) (lf 9597722763)) (node (lf 10537345169) (lf 3522863) (lf 10537345169) (lf 10537345169)) (lf 8254906427) (lf 14564368581)) (node (node (lf 43433863553039) (lf 16443449529) (lf 43433863553039) (lf 43433863553039)) (node (lf 57728185999397) (lf 3277139) (lf 57728185999397) (lf 57728185999397)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 86321931657349) (lf 140204578693311) (lf 86321931657349) (lf 86321931657349)) (node (lf 95119232770189) (lf 3228023) (lf 95119232770189) (lf 95119232770189)) (lf 7969930299079227113608) (lf 17248821469))) (node (node (node (lf 22541666164743) (lf 68727060930661) (lf 22541666164743) (lf 22541666164743)) (node (lf 102265185853578) (lf 3162395) (lf 102265185853578) (lf 102265185853578)) (lf 1098979476296204436) (lf 131406606491791)) (node (node (lf 42333143932939) (lf 140753663541456) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528894275589) (lf 3359035) (lf 55528894275589) (lf 55528894275589)) (lf 68723570860077) (lf 6376054807)) (node (node (lf 96217938927759) (lf 69827243630651) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716168319113) (lf 3293535) (lf 101716168319113) (lf 101716168319113)) (lf 1026937276696404100) (lf 53332690034767)) (node (node (lf 30238650327047) (lf 17249050865) (lf 30238650327047) (lf 30238650327047)) (node (lf 11142112669538808283150) (lf 3416479) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12175328519691929477130) (lf 7852630117)))) (node (node (node (node (lf 1409392645) (lf 7986798631) (lf 1409392645) (lf 1409392645)) (node (lf 31337759301653) (lf 3449251) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781442908838841073806) (lf 1835104) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 114912724082885)) (node (node (lf 84122371432581) (lf 69826572574767) (lf 84122371432581) (lf 84122371432581)) (node (lf 52228882915351) (lf 3260709) (lf 52228882915351) (lf 52228882915351)) (lf 12282290327) (lf 132506252353741)) (node (node (lf 95118293049483) (lf 139104664461525) (lf 95118293049483) (lf 95118293049483)) (node (lf 56628003282983) (lf 3260743) (lf 56628003282983) (lf 56628003282983)) (lf 4228243487) (lf 53332287332377)) (node (node (lf 149534722342920) (lf 14020088513050675347516) (lf 149534722342920) (lf 149534722342920)) (node (lf 96218878664843) (lf 3211625) (lf 96218878664843) (lf 96218878664843)) (lf 127008023044231) (lf 123710025162959))) (node (node (node (lf 7231862348606289805445) (lf 62129453998121) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416393367) (lf 3293453) (lf 12416393367) (lf 12416393367)) (lf 1080961229026295952) (lf 43435743043599)) (node (node (lf 1138699) (lf 140203907735759) (lf 1138699) (lf 1138699)) (node (lf 14966579355) (lf 3309867) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 185823505596500)) (node (node (lf 7527046286980976582794) (lf 16577650871) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617059360903) (lf 3457357) (lf 100617059360903) (lf 100617059360903)) (lf 140200551768223) (lf 15101272265)) (node (node (lf 15944596496389) (lf 14093884496544902529086) (lf 15944596496389) (lf 15944596496389)) (node (lf 59926403964941) (lf 3441009) (lf 59926403964941) (lf 59926403964941)) (lf 12101532526851584983048) (lf 193520556818520))) (node (node (node (lf 13355786375) (lf 16040943819) (lf 13355786375) (lf 13355786375)) (node (lf 50031738740763) (lf 3326229) (lf 50031738740763) (lf 50031738740763)) (lf 4094074901) (lf 122609573945543)) (node (node (lf 10403045515) (lf 1974385) (lf 10403045515) (lf 10403045515)) (node (lf 86871888822416) (lf 3277107) (lf 86871888822416) (lf 86871888822416)) (lf 94905178124558541550600218) (lf 16443482325)) (node (node (lf 25840603750407) (lf 1153056760913395896) (lf 25840603750407) (lf 25840603750407)) (node (lf 10920940896786378440740) (lf 3424597) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 11953940565911115702276) (lf 123709890863261)) (node (node (lf 117108525670533) (lf 9445881521099734106334) (lf 117108525670533) (lf 117108525670533)) (node (lf 792728653582860428) (lf 3342711) (lf 792728653582860428) (lf 792728653582860428)) (lf 972891882211803272) (lf 876645))) (node (node (node (lf 22541129293829) (lf 68727060930605) (lf 22541129293829) (lf 22541129293829)) (node (lf 33537051025421) (lf 3293467) (lf 33537051025421) (lf 33537051025421)) (lf 3825655831) (lf 8781650092566125297806)) (node (node (lf 42332338626565) (lf 1153054011731607728) (lf 42332338626565) (lf 42332338626565)) (node (lf 99517413531813) (lf 3211583) (lf 99517413531813) (lf 99517413531813)) (lf 8389107765) (lf 103367511432038939215052822)) (node (node (lf 113810124955787) (lf 13946306040904549089338) (lf 113810124955787) (lf 113810124955787)) (node (lf 792726454291169416) (lf 3408225) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630151028807) (lf 69825498701911)) (node (node (lf 10256777044239291965446) (lf 1157564759124345056) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11142328850567594819598) (lf 3359103) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 129206375243915) (lf 7852564517))))) (node (node (node (node (node (lf 90119) (lf 15369543845) (lf 90119) (lf 90119)) (node (lf 118207768879239) (lf 3227907) (lf 118207768879239) (lf 118207768879239)) (node (lf 97318524477583) (lf 3539327) (lf 97318524477583) (lf 97318524477583)) (lf 1679437)) (node (node (lf 22541666230281) (lf 68726792233005) (lf 22541666230281) (lf 22541666230281)) (node (lf 1279055281468424204) (lf 3473693) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 3691307031) (lf 132505178595533)) (node (node (lf 42333143932933) (lf 68727329169461) (lf 42333143932933) (lf 42333143932933)) (node (lf 125905424130181) (lf 3473729) (lf 125905424130181) (lf 125905424130181)) (lf 68723570810925) (lf 14967038151)) (node (node (lf 113811198828687) (lf 139654890217706) (lf 113811198828687) (lf 113811198828687)) (node (lf 32438747504683) (lf 3539297) (lf 32438747504683) (lf 32438747504683)) (lf 12027736550504451858438) (lf 69825364451407))) (node (node (node (lf 4630814725) (lf 16040911015) (lf 4630814725) (lf 4630814725)) (node (lf 31337759285257) (lf 3547567) (lf 31337759285257) (lf 31337759285257)) (lf 97318524526737) (lf 121510062301325)) (node (node (lf 110512261111941) (lf 69826438291535) (lf 110512261111941) (lf 110512261111941)) (node (lf 52228882882575) (lf 3260711) (lf 52228882882575) (lf 52228882882575)) (lf 3825655849) (lf 132505178546321)) (node (node (lf 112709673787525) (lf 69826975162455) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540203047) (lf 3424585) (lf 56628540203047) (lf 56628540203047)) (lf 34638307647519) (lf 123709622509769)) (node (node (lf 11879456911) (lf 140754468946164) (lf 11879456911) (lf 11879456911)) (node (lf 102816082649227) (lf 3457387) (lf 102816082649227) (lf 102816082649227)) (lf 48933166964805) (lf 140202833862815))) (node (node (node (lf 4764803079) (lf 8255283307) (lf 4764803079) (lf 4764803079)) (node (lf 14563877001) (lf 3375377) (lf 14563877001) (lf 14563877001)) (lf 168229171806260) (lf 61029271330831)) (node (node (lf 1812062219) (lf 131407411798191) (lf 1812062219) (lf 1812062219)) (node (lf 8191210140077751713934) (lf 3506477) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1531963) (lf 7852466261)) (node (node (lf 25839664226315) (lf 17249001717) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981531652230) (lf 3440975) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 175926021685304) (lf 6376087627)) (node (node (lf 46731190509573) (lf 141304358953183) (lf 46731190509573) (lf 46731190509573)) (node (lf 11068532865973856059428) (lf 3178869) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 119310502125765) (lf 15101321437))) (node (node (node (lf 13355901063) (lf 1126030764498567338) (lf 13355901063) (lf 13355901063)) (node (lf 87421711769739) (lf 3293463) (lf 87421711769739) (lf 87421711769739)) (lf 93091568025198314593222676) (lf 113813078204559)) (node (node (lf 13624500363) (lf 202317723713644) (lf 13624500363) (lf 13624500363)) (node (lf 1351717) (lf 3359031) (lf 1351717) (lf 1351717)) (lf 16845856939) (lf 1761367)) (node (node (lf 81605370723245044522893318) (lf 69827377979499) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318121824421) (lf 3293529) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853765) (lf 139103053652125)) (node (node (lf 954862087519248516) (lf 9408965512754617893054) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 61026049810471) (lf 3219847) (lf 61026049810471) (lf 61026049810471)) (lf 58829979623499) (lf 1925351)))) (node (node (node (node (lf 1138823) (lf 7986815079) (lf 1138823) (lf 1138823)) (node (lf 118209782210711) (lf 3293443) (lf 118209782210711) (lf 118209782210711)) (node (lf 131404458746027) (lf 1294366) (lf 131404458746027) (lf 131404458746027)) (lf 59928551661581)) (node (node (lf 79791760605869319544422404) (lf 69826572574827) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10537312397) (lf 3408159) (lf 10537312397) (lf 10537312397)) (lf 12819308727) (lf 114912858284177)) (node (node (lf 81000833945388945089052676) (lf 1675403389523623988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 810742502202318980) (lf 3178821) (lf 810742502202318980) (lf 810742502202318980)) (lf 1564735) (lf 16577650839)) (node (node (lf 7600842271574514024582) (lf 2072701) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 58827831894059) (lf 3260771) (lf 58827831894059) (lf 58827831894059)) (lf 113812943986823) (lf 52232641437727))) (node (node (node (lf 11074084997) (lf 1108016365720617126) (lf 11074084997) (lf 11074084997)) (node (lf 10330428896601853558792) (lf 3457287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030849681) (lf 936861435992506508)) (node (node (lf 110512261243017) (lf 110621361574202983892762670) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551960965571011592206) (lf 3424553) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 3825639449) (lf 8855378520966094717072)) (node (node (lf 95118293049477) (lf 1684415537855905846) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 3244363) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 96114251522628260181950494) (lf 14564384921)) (node (node (lf 11879456909) (lf 140754468896988) (lf 11879456909) (lf 11879456909)) (node (lf 1053944578930204810) (lf 3211631) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 57729259986953) (lf 140202699514015))) (node (node (node (lf 2617434119) (lf 7449960523) (lf 2617434119) (lf 2617434119)) (node (lf 32437673631771) (lf 3490065) (lf 32437673631771) (lf 32437673631771)) (lf 12483739828) (lf 12322920488879339945998)) (node (node (lf 5033385995) (lf 140203773255855) (lf 5033385995) (lf 5033385995)) (node (lf 10671562897) (lf 3440943) (lf 10671562897) (lf 10671562897)) (lf 8254890043) (lf 7852433429)) (node (node (lf 43431850270727) (lf 16577667257) (lf 43431850270727) (lf 43431850270727)) (node (lf 57728185999399) (lf 3162451) (lf 57728185999399) (lf 57728185999399)) (lf 21475328056) (lf 6107521051)) (node (node (lf 10182981059645553180693) (lf 140204578889951) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 11068532865973856010252) (lf 3342709) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 119310502109321) (lf 17248821471))) (node (node (node (lf 13745036271623) (lf 68726792478797) (lf 13745036271623) (lf 13745036271623)) (node (lf 86871888846986) (lf 3424537) (lf 86871888846986) (lf 86871888846986)) (lf 12148056213) (lf 131406606491847)) (node (node (lf 24740152582155) (lf 141303419363505) (lf 24740152582155) (lf 24740152582155)) (node (lf 29139809902597) (lf 3211577) (lf 29139809902597) (lf 29139809902597)) (lf 4094124061) (lf 52232775720983)) (node (node (lf 87420906365063) (lf 68727732002875) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318121824393) (lf 3211615) (lf 97318121824393) (lf 97318121824393)) (lf 125907840311429) (lf 1135030266232406172)) (node (node (lf 47830836387863) (lf 17249067249) (lf 47830836387863) (lf 47830836387863)) (node (lf 34637770711055) (lf 3342715) (lf 34637770711055) (lf 34637770711055)) (lf 50033081278475) (lf 7852597349)))) (node (node (node (node (lf 1409359877) (lf 7449927751) (lf 1409359877) (lf 1409359877)) (node (lf 963870386419851398) (lf 3391749) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 131403384938639) (lf 1638472) (lf 131403384938639) (lf 131403384938639)) (lf 1495254455082893324)) (node (node (lf 92919001325703) (lf 62129856897103) (lf 92919001325703) (lf 92919001325703)) (node (lf 1302559) (lf 3522847) (lf 1302559) (lf 1302559)) (lf 12819292327) (lf 123709085556937)) (node (node (lf 86321394720907) (lf 16443547861) (lf 86321394720907) (lf 86321394720907)) (node (lf 1368103) (lf 3342661) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 53332287348761)) (node (node (lf 1224988445433233416) (lf 14020088513050675347516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380184383498) (lf 3506533) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 127008023109831) (lf 105784551419033653416149022))) (node (node (node (lf 13221601413) (lf 62129454227529) (lf 13221601413) (lf 13221601413)) (node (lf 10330573028832560971784) (lf 3178765) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 132503030800529) (lf 1695823)) (node (node (lf 7379454317793297612932) (lf 140203907735783) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10671579287) (lf 3195179) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 712789)) (node (node (lf 6346382602072256233604) (lf 17114783927) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100616656707719) (lf 3375437) (lf 100616656707719) (lf 100616656707719)) (lf 105015642808479) (lf 14564368585)) (node (node (lf 14027202705) (lf 69827243532351) (lf 14027202705) (lf 14027202705)) (node (lf 59926403964965) (lf 3342703) (lf 59926403964965) (lf 59926403964965)) (lf 57730333745161) (lf 1144036915261587614))) (node (node (node (lf 9597689991) (lf 7181262891) (lf 9597689991) (lf 9597689991)) (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (lf 3825639445) (lf 122609573945547)) (node (node (lf 10403029131) (lf 9372026984762365821102) (lf 10403029131) (lf 10403029131)) (node (lf 15100780697) (lf 3162419) (lf 15100780697) (lf 15100780697)) (lf 3959775259) (lf 16443449557)) (node (node (lf 25840603750411) (lf 17248755897) (lf 25840603750411) (lf 25840603750411)) (node (lf 57727112224777) (lf 3293523) (lf 57727112224777) (lf 57727112224777)) (lf 42336097181701) (lf 139103322218709)) (node (node (lf 99516339658901) (lf 140204310388959) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390243469) (lf 3252619) (lf 97318390243469) (lf 97318390243469)) (lf 936859236700815496) (lf 15101272273))) (node (node (node (lf 40133852209159) (lf 62129722662989) (lf 40133852209159) (lf 40133852209159)) (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 8781650092566125297862)) (node (node (lf 42334217674763) (lf 140753663541424) (lf 42334217674763) (lf 42334217674763)) (node (lf 10773348927599370633253) (lf 3391803) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 68723570860061) (lf 7986667591)) (node (node (lf 113810124972175) (lf 69827243499579) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716705222793) (lf 3318163) (lf 101716705222793) (lf 101716705222793)) (lf 1026937276964839556) (lf 69825498701915)) (node (node (lf 47830836371463) (lf 17249050849) (lf 47830836371463) (lf 47830836371463)) (node (lf 11142328850567594852390) (lf 3473789) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12175328519692063694858) (lf 7315693637)))) (node (node (node (node (lf 2483134469) (lf 6912794663) (lf 2483134469) (lf 2483134469)) (node (lf 48929945346069) (lf 3457285) (lf 48929945346069) (lf 48929945346069)) (node (lf 8781505959783715651726) (lf 1966192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 114912724082829)) (node (node (lf 92918464454789) (lf 62129856700463) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696870927) (lf 3309861) (lf 34636696870927) (lf 34636696870927)) (lf 16577388711) (lf 123709085556881)) (node (node (lf 112710479093899) (lf 139104664461493) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239321546759) (lf 3293511) (lf 30239321546759) (lf 30239321546759)) (lf 8523341871) (lf 48933972287513)) (node (node (lf 149534722326536) (lf 1711436585663037500) (lf 149534722326536) (lf 149534722326536)) (node (lf 129204361732267) (lf 3309929) (lf 129204361732267) (lf 129204361732267)) (lf 1035945575865450695) (lf 140202833862871))) (node (node (node (lf 1105927) (lf 13282160193960349040680) (lf 1105927) (lf 1105927)) (node (lf 10268876937) (lf 3326221) (lf 10268876937) (lf 10268876937)) (lf 1080961228892078224) (lf 61029271330891)) (node (node (lf 1006739467) (lf 140203907735727) (lf 1006739467) (lf 1006739467)) (node (lf 10671546511) (lf 3326251) (lf 10671546511) (lf 10671546511)) (lf 12416622761) (lf 1761493)) (node (node (lf 7527046286980775231620) (lf 140204310323415) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875364007) (lf 3490125) (lf 127005875364007) (lf 127005875364007)) (lf 860289795624386718) (lf 123709622395033)) (node (node (lf 29139004497941) (lf 14093884496544902398014) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477723173) (lf 3457393) (lf 59927477723173) (lf 59927477723173)) (lf 99135754527523827993837576) (lf 193520556818520))) (node (node (node (lf 10134610055) (lf 16040943787) (lf 10134610055) (lf 10134610055)) (node (lf 10404224882845128286218) (lf 3162391) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 7852236853) (lf 131405666967751)) (node (node (lf 11476787339) (lf 62129856946281) (lf 11476787339) (lf 11476787339)) (node (lf 123155906789528) (lf 3309875) (lf 123155906789528) (lf 123155906789528)) (lf 12819325099) (lf 16443416773)) (node (node (lf 43432789794823) (lf 135256306548920) (lf 43432789794823) (lf 43432789794823)) (node (lf 10920940888539839889416) (lf 3473749) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 117110136283269) (lf 9445881521099734106302) (lf 117110136283269) (lf 117110136283269)) (node (lf 96768634470540) (lf 3449251) (lf 96768634470540) (lf 96768634470540)) (lf 1663051) (lf 876647))) (node (node (node (lf 40133315338245) (lf 62129722466349) (lf 40133315338245) (lf 40133315338245)) (node (lf 33537050976269) (lf 3326235) (lf 33537050976269) (lf 33537050976269)) (lf 7986421815) (lf 8781650092566125265038)) (node (node (lf 24740957921293) (lf 140753663295664) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119098552453) (lf 3350935) (lf 95119098552453) (lf 95119098552453)) (lf 4094009373) (lf 14967054551)) (node (node (lf 113811198697611) (lf 140204713140459) (lf 113811198697611) (lf 113811198697611)) (node (lf 828755251310133384) (lf 3440993) (lf 828755251310133384) (lf 828755251310133384)) (lf 43435608825863) (lf 53332690001951)) (node (node (lf 87421443301511) (lf 3162371) (lf 87421443301511) (lf 87421443301511)) (node (lf 91277957943849737030778894) (lf 3383707) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 129206509461643) (lf 6778560549))))) (node (node (node (node (node (lf 141837671120900) (lf 134155788124324) (lf 141837671120900) (lf 141837671120900)) (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015105904807) (lf 1179664) (lf 105015105904807) (lf 105015105904807)) (lf 59928551710789)) (node (node (lf 40133852274697) (lf 110016824881924623630630956) (lf 40133852274697) (lf 40133852274697)) (node (lf 10478020865789331144716) (lf 3490077) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 7986405415) (lf 114912858316945)) (node (node (lf 42334217674757) (lf 64328208916533) (lf 42334217674757) (lf 42334217674757)) (node (lf 99517413499013) (lf 3506497) (lf 99517413499013) (lf 99517413499013)) (lf 68723570810909) (lf 16577716439)) (node (node (lf 7600770206283894702214) (lf 139654890217658) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 25841543503883) (lf 3162467) (lf 25841543503883) (lf 25841543503883)) (lf 12027736550504854511622) (lf 52232909873183))) (node (node (node (lf 78582687194285503361908741) (lf 16577781959) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 48929945329673) (lf 3358983) (lf 48929945329673) (lf 48929945329673)) (lf 132503030849709) (lf 121509793800333)) (node (node (lf 92919001391241) (lf 69826438291503) (lf 92919001391241) (lf 92919001391241)) (node (lf 52231030431767) (lf 3309863) (lf 52231030431767) (lf 52231030431767)) (lf 3825655833) (lf 132506252353681)) (node (node (lf 95118293082253) (lf 69826975162423) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628003266567) (lf 3457353) (lf 56628003266567) (lf 56628003266567)) (lf 69823216672815) (lf 15101272279)) (node (node (lf 14026940559) (lf 1153060609606975708) (lf 14026940559) (lf 14026940559)) (node (lf 129205167055019) (lf 3178861) (lf 129205167055019) (lf 129205167055019)) (lf 57729259987013) (lf 140202699579599))) (node (node (node (lf 1543626759) (lf 7315742795) (lf 1543626759) (lf 1543626759)) (node (lf 7969822186296669536392) (lf 3408145) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499317) (lf 12322920488879339946054)) (node (node (lf 2885804043) (lf 140203773452495) (lf 2885804043) (lf 2885804043)) (node (lf 10671595673) (lf 3522861) (lf 10671595673) (lf 10671595673)) (lf 4228358203) (lf 5973385237)) (node (node (lf 43431850270731) (lf 16577896665) (lf 43431850270731) (lf 43431850270731)) (node (lf 1384489) (lf 3457359) (lf 1384489) (lf 1384489)) (lf 175926021685304) (lf 8255168603)) (node (node (lf 46732801187861) (lf 141304358953151) (lf 46732801187861) (lf 46732801187861)) (node (lf 11068532857727317475340) (lf 3228021) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 110514274869385) (lf 123710025179345))) (node (node (node (lf 13356032135) (lf 68727060930667) (lf 13356032135) (lf 13356032135)) (node (lf 102815008792731) (lf 3326231) (lf 102815008792731) (lf 102815008792731)) (lf 12416622757) (lf 131406606491851)) (node (node (lf 7453250302387237781643) (lf 202317723713640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140078370853) (lf 3424567) (lf 29140078370853) (lf 29140078370853)) (lf 16845856923) (lf 6376071255)) (node (node (lf 87420906365067) (lf 69827377979483) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716168335525) (lf 3342681) (lf 101716168335525) (lf 101716168335525)) (lf 125907571875973) (lf 1135030266232471756)) (node (node (lf 1237015) (lf 17249067261) (lf 1237015) (lf 1237015)) (node (lf 34637770743823) (lf 3244411) (lf 34637770743823) (lf 34637770743823)) (lf 50032947060747) (lf 15705358564)))) (node (node (node (node (lf 9262121092) (lf 7047274567) (lf 9262121092) (lf 9262121092)) (node (lf 819742003801809030) (lf 3318163) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 131403384971407) (lf 1376296) (lf 131403384971407) (lf 131403384971407)) (lf 1495254455082893380)) (node (node (lf 84122371432583) (lf 62129856929871) (lf 84122371432583) (lf 84122371432583)) (node (lf 14832345237) (lf 3440927) (lf 14832345237) (lf 14832345237)) (lf 12416639143) (lf 132506252353743)) (node (node (lf 81000834017446539126980612) (lf 16980549861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1026915284316102788) (lf 3227973) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228341807) (lf 9076798002144061472918)) (node (node (lf 1187857) (lf 68727732084797) (lf 1187857) (lf 1187857)) (node (lf 58827026554891) (lf 3309923) (lf 58827026554891) (lf 58827026554891)) (lf 127008023060679) (lf 69825364418591))) (node (node (node (lf 13221568645) (lf 62129454243913) (lf 13221568645) (lf 13221568645)) (node (lf 10330573011789929414664) (lf 3178761) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 97318390276241) (lf 990906280989769868)) (node (node (lf 6198790635083801870468) (lf 140203907735787) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551960982613777399830) (lf 3457321) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 31339638497305) (lf 8855446076609906966672)) (node (node (lf 112710479093893) (lf 1684411688424226870) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617059377319) (lf 3260747) (lf 100617059377319) (lf 100617059377319)) (lf 105015911243935) (lf 123709622493385)) (node (node (lf 14026940557) (lf 2089087) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064422538) (lf 3244399) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 57730333745221) (lf 1008928926440472734))) (node (node (node (lf 4764917767) (lf 7449960491) (lf 4764917767) (lf 4764917767)) (node (lf 50029859676187) (lf 3522833) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 12322920488879339913230)) (node (node (lf 5033517067) (lf 9372026984762366017742) (lf 5033517067) (lf 5033517067)) (node (lf 15100797081) (lf 3457327) (lf 15100797081) (lf 15100797081)) (lf 4228341803) (lf 12544308436063486509076)) (node (node (lf 25840603766799) (lf 17248985305) (lf 25840603766799) (lf 25840603766799)) (node (lf 57727112241161) (lf 3195219) (lf 57727112241161) (lf 57727112241161)) (lf 1613893) (lf 8255135771)) (node (node (lf 10182981059645284720644) (lf 140204578889919) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318390292645) (lf 3162487) (lf 97318390292645) (lf 97318390292645)) (lf 119311039013001) (lf 15101305049))) (node (node (node (lf 22541129293831) (lf 68726792478765) (lf 22541129293831) (lf 22541129293831)) (node (lf 102265185861787) (lf 3473689) (lf 102265185861787) (lf 102265185861787)) (lf 16443154597) (lf 122609439662223)) (node (node (lf 42332338626571) (lf 132507191877809) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528894308389) (lf 3277113) (lf 55528894308389) (lf 55528894308389)) (lf 8389107771) (lf 6376054855)) (node (node (lf 96216999387271) (lf 68727731871803) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716705222821) (lf 3244383) (lf 101716705222821) (lf 101716705222821)) (lf 954875284611965060) (lf 1135028616360984732)) (node (node (lf 30238247673863) (lf 17249067233) (lf 30238247673863) (lf 30238247673863)) (node (lf 61027123585063) (lf 3375485) (lf 61027123585063) (lf 61027123585063)) (lf 58829174300683) (lf 7047258181)))) (node (node (node (node (lf 2483101701) (lf 7449927719) (lf 2483101701) (lf 2483101701)) (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 7010555477762724118670) (lf 1671244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12249124496039062568972)) (node (node (lf 110511187370119) (lf 62129856897071) (lf 110511187370119) (lf 110511187370119)) (node (lf 17044242358287) (lf 3178789) (lf 17044242358287) (lf 17044242358287)) (lf 12819292311) (lf 132505178579145)) (node (node (lf 95117487743115) (lf 16443547829) (lf 95117487743115) (lf 95117487743115)) (node (lf 30239724216359) (lf 3162439) (lf 30239724216359) (lf 30239724216359)) (lf 4228309023) (lf 48934106505241)) (node (node (lf 1224988445433233416) (lf 1711436586065756220) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380318601226) (lf 3506535) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 118211393151111) (lf 105785658228184424664186910))) (node (node (node (lf 11074183301) (lf 62129454227497) (lf 11074183301) (lf 11074183301)) (node (lf 10268893333) (lf 3244301) (lf 10268893333) (lf 10268893333)) (lf 797232803100295312) (lf 52232104534087)) (node (node (lf 7379454317793767399558) (lf 132507192058063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10671579279) (lf 3244331) (lf 10671579279) (lf 10671579279)) (lf 12416639145) (lf 745557)) (node (node (lf 7526974222789667537028) (lf 16577781975) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005875314855) (lf 3391821) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 119311307448473)) (node (node (lf 7674638247921714299016) (lf 69826438225983) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33538124898317) (lf 3375473) (lf 33538124898317) (lf 33538124898317)) (lf 12101532535098123534404) (lf 1843297))) (node (node (node (lf 10134560903) (lf 109412288176133265261412394) (lf 10134560903) (lf 10134560903)) (node (lf 32437673615371) (lf 3277077) (lf 32437673615371) (lf 32437673615371)) (lf 7852204085) (lf 131405666967755)) (node (node (lf 11476770955) (lf 9372026984762097385646) (lf 11476770955) (lf 11476770955)) (node (lf 15100780689) (lf 3195187) (lf 15100780689) (lf 15100780689)) (lf 8254873643) (lf 14564368533)) (node (node (lf 43432789794827) (lf 140753999134936) (lf 43432789794827) (lf 43432789794827)) (node (lf 57728185999369) (lf 3342675) (lf 57728185999369) (lf 57728185999369)) (lf 55530236715013) (lf 123709890928797)) (node (node (lf 117108525703317) (lf 140204310388927) (lf 117108525703317) (lf 117108525703317)) (node (lf 792728653582860428) (lf 3277175) (lf 792728653582860428) (lf 792728653582860428)) (lf 972888033719779464) (lf 9445746397716005191888))) (node (node (node (lf 40134925950983) (lf 62129722662957) (lf 40134925950983) (lf 40134925950983)) (node (lf 15944730714125) (lf 3244315) (lf 15944730714125) (lf 15944730714125)) (lf 4228325431) (lf 8191291231262545068174)) (node (node (lf 15944059559941) (lf 132507124760752) (lf 15944059559941) (lf 15944059559941)) (node (lf 10773348927599102173188) (lf 3178813) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4094074925) (lf 5839052823)) (node (node (lf 113811198713999) (lf 13946306041455445884986) (lf 113811198713999) (lf 113811198713999)) (node (lf 6789194545579406164104) (lf 3342687) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 53332690034719)) (node (node (lf 47832447049751) (lf 141304224686305) (lf 47832447049751) (lf 47832447049751)) (node (lf 11142328842320922066958) (lf 3506557) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 129206509478091) (lf 7315693605)))) (node (node (node (node (lf 4630618117) (lf 108203214782563847118569510) (lf 4630618117) (lf 4630618117)) (node (lf 31337759301641) (lf 3482023) (lf 31337759301641) (lf 31337759301641)) (node (lf 8781505959783715618958) (lf 2064508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 121509793849541)) (node (node (lf 110510650499205) (lf 69826438324303) (lf 110510650499205) (lf 110510650499205)) (node (lf 52228882915343) (lf 3326245) (lf 52228882915343) (lf 52228882915343)) (lf 16577388695) (lf 132505178579089)) (node (node (lf 112711552835723) (lf 139104664330421) (lf 112711552835723) (lf 112711552835723)) (node (lf 56628540153895) (lf 3342663) (lf 56628540153895) (lf 56628540153895)) (lf 8523341855) (lf 53332287234073)) (node (node (lf 9731956877) (lf 141304224768245) (lf 9731956877) (lf 9731956877)) (node (lf 102815948431499) (lf 3342697) (lf 102815948431499) (lf 102815948431499)) (lf 1035945575462789254) (lf 123710025162911))) (node (node (node (lf 1006706695) (lf 13282128667113555558440) (lf 1006706695) (lf 1006706695)) (node (lf 12416393365) (lf 3211535) (lf 12416393365) (lf 12416393365)) (lf 450613) (lf 61028197556239)) (node (node (lf 1812045835) (lf 132507191861423) (lf 1812045835) (lf 1812045835)) (node (lf 12819095703) (lf 3375405) (lf 12819095703) (lf 12819095703)) (lf 12416622745) (lf 1753300)) (node (node (lf 7527046286980976582788) (lf 140204310323383) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005338427527) (lf 3539277) (lf 127005338427527) (lf 127005338427527)) (lf 1144019321196298398) (lf 15101272217)) (node (node (lf 46731190542357) (lf 14093884496544365527102) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403915789) (lf 3482023) (lf 59926403915789) (lf 59926403915789)) (lf 12101532535098123534344) (lf 23623114846))) (node (node (node (lf 11208351879) (lf 16846250187) (lf 11208351879) (lf 11208351879)) (node (lf 10404368998033204142090) (lf 3211543) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 3557072917) (lf 114912858267791)) (node (node (lf 13624270987) (lf 1657386792662171752) (lf 13624270987) (lf 13624270987)) (node (lf 123155906789520) (lf 3326259) (lf 123155906789520) (lf 123155906789520)) (lf 12819325083) (lf 14295802005)) (node (node (lf 43433863536647) (lf 140753998905528) (lf 43433863536647) (lf 43433863536647)) (node (lf 89464347826474012186542088) (lf 3424599) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 810733705035423876) (lf 9445881521099733975230) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 95119165653132) (lf 3162491) (lf 95119165653132) (lf 95119165653132)) (lf 50033081294923) (lf 194620672491620))) (node (node (node (lf 22541666164741) (lf 68726792429645) (lf 22541666164741) (lf 22541666164741)) (node (lf 10478020865789331144716) (lf 3375389) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4228309031) (lf 8781650092016033906830)) (node (node (lf 42333143965709) (lf 2007157) (lf 42333143965709) (lf 42333143965709)) (node (lf 125905692598437) (lf 3375425) (lf 125905692598437) (lf 125905692598437)) (lf 8389107757) (lf 14564384967)) (node (node (lf 96217938911367) (lf 140204713140411) (lf 96217938911367) (lf 96217938911367)) (node (lf 828759099802173576) (lf 3473761) (lf 828759099802173576) (lf 828759099802173576)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524510375) (lf 3408255) (lf 97318524510375) (lf 97318524510375)) (lf 128656686547147) (lf 107598678076773038304034852))))))
set_option maxRecDepth 524288 in
private def p698907 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1308a29029207cc3bb8a8b0565355613b8c0b18120b1c606801b017e306c6aa8b0714462e040e5c1cb0efa1efa590cb4117fa2c826e5ccb7117a107a6e4cdb91831371e382882c9b8b24cc2518cbf12be256437e89a113b6352e45a8d4a9a7b09dc6058c07059230341698c091a7a306a6e1cc11181e370617e83e09b7f35ec1308dbd96a236ee5ea8a769b7322ec47d4db78962303c4f98c929b6b06c447e4bdf97c22f7a6d7c74f19dd34f613b80bf003634f4265845b1a02111428b84a71b5e36ce2a58db19a3e1f0a680c45b099634026d7c71b0452074452889ff14e62b5413084450eee145c6d6c7bf1b57347c2a54da997062c1a6d3c6a5182934f600d80bf04ee34f26d2c72912bd368e6108da1917a23d26cfc4a3094e12b46b781d11226294422689ff098a367656a84449b3730546ccc6a511f934f669e87c31702288c583854d0a92129c25684d11a7f1114680cad515b227fc5038a5114ee340269ec71b045234f42a68b4d16a22c1c4ff8a071446294453b8b8103a21efc1508d3e9a0334040e84d978e361b343e18c5f133934f61148d7b1a7a15326cac4630d9a074452889ff15aa2d34222825b0d75364e26c89969b23295c6c7cc63000d363639485d09527288c5494d8b8a2e07cc15941cb8f861efc36387770396362635d8a5117c22d326aacd550a9a152435b825b08aa11dc0e5844514a2361e5f08ad49b0b22e445987e69aab15342a4845509a235526c1cbe114e536060568c0e96db2f945b64d358a9a152425384ad09a234d412e4d7f8e3608a42a68b01142e2fc46bf844108c609744cb8a770e9e281c5a88d7a9aff07445288a5913fe283c5398bcb04ba35f626c8cee9af71c5438d86ba9af334542a44d779a2e23a26bac1e7046535ce2a48d15033535c635d81d10e9e118c4cb4d6f92b21c044b04d6d83a213646b5c6cd132d35a63e18d67833635965bf8d63977e292a6b0c19b1abf153468acd15149535765c28d5b8a9235665128b089aaf29bc557cbbf155d35561308ceb0391354e68e87be9a5734ac3e14d5193fe2d3435d4c79970231e44cc4d4f91ca353667f87be9a9722bc3f34d4994522fec4df4d4787f22de46a2cbfd1591350e04e800e9a83317c3e14d3f8882115413085471a7b1ddc69dcb090f7e34e65128b849a6f098469ac4451a6729dc5ea8ad89a632dec3df4d2f8d7a1d9a696c7bf1a5733fc4744d29977e2ef2693c2331a1e2df2692cc1911763072691c463133934863de8d1f960e34765c18b809a371d3c1304d198a92345e5de8d15977e2c12689c2331a232c0c687cbdd14d934363ce89df13c621644c44d0b944a2aca684c93b12bd341e5fe8bfa9a0b25a43a7826114ee281c56c8b51088a070c35d4d0397e62fc2680c6b704c1027e04f8c1499ff2ef45df8b7e99fb277c6104c5f98be2fc267dc6d10dfa1afa67cc09b001d33de49d84b90e5a256a67ac9bd137e204c4974cf397e22fcc5804cf1814e303a677c99713321fcc4864a39941628e2676c9bf137a224c4974ceb94e62f845284ce9907623a2673c5610bb53396280854899c7124c24689de99c3112422584c299bf002c17e8301075a113465b8935197933763d088cd02ee1a4433e4cdb89fa33661eb8c10994f222c44c8ca70839335e10c821d0b8114de4888913121e1afc2268c8f0f3a24cc29b89e299ab269c4898cc3196f14c465b4cd38f3a32a2668c7550d7d333e3ce8ccd9266277a661c90f1986323c49989dc99971a8c39d85d899931e8446689e0998f13f465182f915aa2f8454b4cc58a6225fc4ef4cc392221afa660c7a10d221f5a65fc90f12b132f6461897d13b932963938ca4997730540448c0e9973276c4f1897f196f14dc2264cb5921e26b2659c9a712c225fc6284cb193a6274420f4caf837606fc6324cad8aaa1544632c00718ca1aea655c82712ad32a6499870e994f05dc60c4ca58e621afa651c4f909da1112650c16f02d2003a64fc14102ee0ac43c88c18993b111456b8ad91406281c5508ab7193a0fd41fc832b054a206c4e04c9d872a1f74429832b137e0a941fd4c9b871605541fc4c99810a325e6078c95886223f2649c43511f932464a48380991f230c46487e6991b2a14645cbbf158532262ed85d90abe15843f38593001d321e34a8c4d0bb617643eb855d0e0a1afa642cbc111cd320e30c8c8196f631fe5f98b3698fb05dc0db4c7b950e31e65c18bf698ef1a4c3dd8c758f023062639c8f9183931c63c087ba98df2e3c3ef4c6d870a0fe2635c7f30ff60f32634c007141e2832633c00718cb2d4c631cbb1141131864ed8c2098bf2fcc5bd4c5d9166304a62dcb7b18b32fcc5404c5795162ff45bc4c55917a3082629c96112be244c49c844c98a312f425b844c989f17642ed855d0abe1afc2c785610b221f9c00785fb01cd3136392872f0d7d0b461688c06836b06d46034c4b8a26151a624c11707360f6a623c5f70c5d3116288877704b60abc158804703f1310e19b82fb089931066078333182530fe43a88690fbd30f634085610cea30ee2fc800e98731dcc3bc86ba986f0df46074c358b12158c35f4c338c62194c3194c31981e304417f83e0985f1a642af8632985b223c44a87de9857037c3014c298cea19f406f8600984f21f44744c258cfa19fc3438600984717042db80450b0d) (ReplayFast.packedGroup 6 0x9d4730494793be251c4d24e6f92c2243c1ee839d0732314c3f34e6d84ea39ae711876a9cd311145098ade9ccf1a64055837f036e059c0ba816d001e15842ea882b0b411db658b8e3f0ed9398e20583da9c4f0abc1588047000e27f450089ff1406294452f81cf0d6a07e2712ca8b05611db63b68c071812389460780a7181a128c60d82770372398c3af86bf0e5a3934727824703ce389a731cc0f1812029c13a84550946006c0dc8c170ed203cc35e86c10da2073c1238a5114a627fc50189fd15da001c01e821508ea12ca63ac72d1c9a393c6ae87bc8edb301c7128c0f04ea306c731876d0ed618146038c0f182210bc60480a7181a11542518277003606e407486bd0d821b440e7824714a629540f38a03140e2bb451b810f017a12cc23a8517042a0aac02e8a8b036e28a43438b7918ea1efa731c27d04ea306c0788e630ed5399628f8c209cc730240538c0d08aa128c13b801b03721af436086d1039e091c52889ff13fa001c01e821508ea392a730ce230ed1397e262844c9c4b38946064e5d8d8e1c4c6c4cd89039d391e13e85491c8e36c272dcb791ca32ff45a04e4784fa152457f8a29151609dc00d86c7039e392c5288005017a27fc52e86ec9c4b1294604827508aa128c60d82770036389435f87690dca1cb43028e4d1c9e394472386c70f7a2de45148a8b055e0ac405e80471cb3043c72bc007146a2f844fe4e478036073c52889ff14ba2b545a684451c8e39565458a291ca72de43df4e5184fa09dc00d80f11c9615243638d209c9f147c6b84e4d8f0635c2725c1cf14a227fc4fe8a5d15aa2d3400384450a22390c6fb85489c932ff457f4e438a22390c723cc450d75391637981f88ddb0aac15886ed03f1390e3be81f5055d39063c1851f1c4f389c3df4e3f98120b346034e3d8f8638ee67f88e49c7333fc3e14e378a1a2782717ca1f177a23a258bce1b1c3e306c10d82290962303c7128c0b180e128c13b80e91c52308458b87651bba305c35f8c1d126632fc3e18b7916fe28a450f8a8b177a257c37e8e2f182210bc6b789a107ba277c4ed850d10ba0abc3f38781118e306271ac39d18252c5e10d8229094e12c46078225162d38ce5f08b86962f307c13b8c1b1c5230847128c0708aa128c00d86bf0ece1b94499860512be1ca460a87c316f22dec5be8a29142e286c5458bf1164a38cc0898a35146e27fc5038ad5162e295422281d10a221b2c15782ab0b721e040258dd49c6713fc6b788ff133a21ec60e8e31886a1a7c47e4dc59b8a3082717c93310fa23946b7888b1342276a62bc2ab18ae1f0a716c7c316f22df45148a1b15162c94155804b0b7138ae33b8c189c531e0c28f87bd1c4f315c1574e258946388e36886db12c1388605e82aa9c3f301c70ecc0b05a6302267cc08f19f1386e6058c070592303270cc89b11c9385e0b6800e9a8702446a14e0f8a261112701c38301cd37fe6d885489bf7288c5c087c29b9f0fec4728d9595922ff45db4c47988e30626b8cc211266257a69fc42b182534060cd83f914e7351452242779bfe097c13b8c0b017e092400d81b901d2380c60682930eba1d5c60f86bf0dca373c53984d10a3e145c6ca8d3f09f615346798e0e94e737ec12f8277181606e407482490526006c05f8dff1c0630343ae8c1f0eae1afc6e786e51ae23404539854a9a0337fc7018c0d04ee302c0dc80e904920a4c12f875d183e1d5c35f86e5003602fc6fd8dcf1ae2151c6808dda94e7132c22d8d3f03d62bfc5818a2914362a2c53682b30e9209845398a7713fe281c5288a0503a2001c363806d046535c66fd8277017e006c0a482970322001c2a589fd14122c0458189ff1416285c50d8a5116a62fc453682330d8e074427d8d709b9f1b9425384ad1a7e13bc2688dcf17e2285c70acb010a91384e47e8c1c9a032c0450b8bf115fe28a45458d009c23352c4794d0184ee02fc00d806d0322086400382b313fa28143a489ff140e294453b8d0104c1383e4cb899d0e9e21144bd82611c1b2fac705cb7514f53826043819a9c0f284c5e64e0582a2066a701c25f04ee0b2c6054e018d4230526ffc25f04ee302c6fec2d5181137ee12f82771bf3302c16b8c069bef2bfc6facbfd151537ce5148a449be32f444974def922626926f6c2611b7b36f435d4deb894237a6607832f1825379e1b08de58fda24326f1c88b1176193460c4de186320fca6efca05000d37766e286be9bb7066c68a85449bb3287c525819a9baf303c17d83e09bab17042dc880f0b0d374e45f88f49ba321144bd4dcf8886373a6ddc00704c235b66dd8a049acf23cc6aac8b1116e1f9a69ecd670f8129f65098a7c9a6b29dc1304d01888235b212fcd3d031e306c13b80bf1a02355410b82e1052a097c69a8c1f04ee302c05f8249037203a4265845b052609743b28a73182e27fc0808dcd95ee142a12fcb0714462e043df87c30e92097c6de8d7a9aff2f545a84d01803602fc13b8d3d031e355410b82e1052a306c6bf84cb08b6340412e844514e629dc25389ff140e294450281d1000e1c6c03681ef1a4f349c3e14d7f9a7a063c6aa821705c20a5460d8277017e006c69a8b0714462e046bf87c29aab37346aa4dcf89b236544cb4dcd84ee302c60482c7181a006c05f8d3d1836132c22d8d0103921114528851713fe072c4fe8a7316f2)) (q (ReplayFast.packedGroup 6 0x1db40e584b10452089460787c316fe2e0450f8a2314962c1c0cd81411d3618ec07e80ff04fa304460b85490ebe143435f8d6f122626846168c1308462c5c1ee8e6f0732102c381870109421132616c50d0a3614745d0cccd18192c5e211841f083a0cbc1cc844c8c77306c1128b1704521f0c5bf8a1f1496066c5c08a23160e2ef45be8a1b164a2de45148ba10962303c25180e918161d8c3b28c170d7e04046088d6f1226243c4d0863b0e52257c49d8709126e11343f383a107ba0f7c1b882fd0aea175a31dc229044a305c3728101131a02f446d818f08aa006c60a86b31c1e152431d86cb0c1a3a7c6cf463b8b8216e441a882f0096001c4fe8a01141a27fc5018a0f15ee2c645c7850b1baa1f7c61f84cd099230b431d88569b3f050422a84a303a2367c528893b13fe257c4fe86ff0dfa001c33e8e9d829a3062707c229044a1b9405e84a708aa006c74e86cb0c1a383c74fc88b11c93a762e085b9106a20bc0258007140228245068a031416283c58c8adb171e375422287df187e30b431d84d3099e215a707c50d094e11540e88d9f14a224ec4ff89dd15aa383c6104e9b98361db40e58225162e08a43e18b7f143e292c0cd8bbd16f6285c5f88b37094e085c0c78455183e39e47368e7b1d3309d41714e7b817a006c0e88ddd1c9e0442736ca35146e27fc5038ad5178e39b2727c4ff10f6365a6eec6cb0d9a1adc43c8d9711ca264c30784ef109618fc22285f515b22f545964b17983630746ee8b169c9b0bfc3f34ddd8962303c114821b094e115413b801b1bba302c07e80ff04fa03ac6088c170862389647a88fd0d2e1a143e18c1518322dfc5c08a1f1446292c5838e969bbb128c2588c0f1c4603a43b28ddd182e1afc61081011ade38a43e18c11121e30345bc843111ea0f7473d8a2911160e0c42e8c1315921f9c28e83f9116e054c60c476b84ea1daa58bcc1d183e12c460782250452129c22a8c1b0ecf006c3e18b7f1a7e287c2228a4b15b6066c50580bd1412001c0a6814b1832304c45f842b11e9072e60d876d162e1d9c60484a3037203a40e580fd01fe304460b875f0d7e1cb46b7895f1226243c49d870d126e1f9c226824707420f741b883de8397302422a84a304ee006c60581c90ec61d945288c170d7e27fc077872d058e072c4fe8c0d16f2001c7268e4f029228a47124e978a923a442228adb141628240038e9580e23a4e0a6819a9d23143c2898c5598aa304a747c68518313a3642e83dc9cd724cc61047679cd61d9a745c77f13813a262e085bf0d9615f46c84e6b84ea39aa743cb01160e285c5118bf117021f0c3df86c7039e294452d89ff14262f343738b4d1d0b33bc3a386ba9d071b1c3e14e63917222cc3f382ff1cc60de26c3c4771a7312cc2228d8715d51d9e60d8c0b0ece1d8435f801b04ee34e20e5cc0b1812072c4a34d3f89de2e045118b070a92143c69f8c749b4701c42df804b033534e622a81c914a6280c5768c0b068e3024251872d058e12cc4af8c0d08f611dc4998c210f060abc54a8d39039531d628785131b46304a3b3c4a31c461d9a58bc76d183609dc00d80e9181e2c5c13a80fd01fe09f40758e6b1812305c3af86bf0e5a304425181b91d0231d46068201048e35bc4af8913121e24ec49b844d0fce0e841ef802d06213a066078c090e5a1b94252818f08aa128c0dc86c7039e392c5288a53181a27fc501820113fa2b545a68bcf16c2091c00384450d761c8c035803d098a168c059802f1d0230647418c1d1ae233b6289877512ea15246768d0715fd3a0e7308d6f18a6243c3f34e81829a1dcc73fc19b1cfb35943df4e7994a229644ff8a0f15aa2f2c7364e778b8216fc0cd86cb009636466c881ce9cdb2fbc2224e6b894639aa730c6850bee18b258bc4a51812306c22a84a304ee006c60581c914a227fc4fe8ad5088a2c5c3b18765182e1afc077872d000e01bc1638c0d0a220524726819b1c4e35ae6fa8a44962f1154252801b039229444ff8ad5088a29645078bcb1836307c58b8c458f862fbe2778b7b1702285c5118bf1160e15242698d6b19dd2c5e22a84a50036072452889ff15aa111460f84ef183629645078bcb169a29746058c090d8e2c5c3b086bf0dca1aec4b78cef17de28a45458c45128d2c5e3638455094a006c0e48a5113fe2b542228c1f09de306c6058c0904ee305c0778e4b128f0b1c606476d88aa128c00d8c07162e09d413e876d042e129c2588229044a06fc60782dd183639b4730875f0d7e251c2148c131ade26843e18b8114462c1c2a4850d0a3a333661087ab199939ce73985be928f38c460e875f0d7e03a46b78913121e26843e18b7d16fe2e0450d8a1f14462c945de8b071cf2304473d8c130a92143473b851d12be308437e89469cf735bc1ee83e1121e244c737839d07321c0c38087e7089a310c29a84a09cf3181407480f10a92143473b895f0e061ca437e8c1513be308428e8513182611140b98ad515b60b144ff8a0b161a28240038e79036e1a1c60c88990afa239c47285b90fd6156a73cc09d1a8606cc2b980e30c5939de286893b0e1a1c1c49b8933089a1f9c61084c5108214742228c1315b605cc1d38a0b058a329c5c6826b11ce23946a187eb036e1f7c34c882f182939d62268535082d39ce47388e9102a21dc738c7df0ab62e1c5f08b0c9cc3) (ReplayFast.packedGroup 6 0x13146248e7586d20bec73a4ebb8a6a113275cc89d1d6d39b62178d4302ce02ac60a80911cda222c75b8c13118a232c3f382ff18913ade2a488e711ca143c41a882f10d23ad62228eb38fbe2b6c758cbb1171939b67338c1307360f5e20d836907ad399e2a4850d0a3a30843d6867d13c61c24413859e9c9b10d462488b3117239324d1c95913462084306885911b1381e5be8a1b164a2de45148b4115b62b745058a0f14122d540038c390afa191c30485b89b7317e42fb8c89188b1cd435f42d3980e09dc00d8c0b0592303428d854915fe28a454582ab017a056c72b810c859b0b346dc8c1d1836029c2588c0f0452129c10b8c4505a609d40df82dd183e1f0c5c08a23160e2dfc50f8bbd16f6285c5f8827d182e301c22a84a301d2381c43d8c11085e0dfc1c082fd062a301c608842f16f228a45648c17003603a4736810f017602f4060800f02da0cc40db8c130d0e0fdc44e8c189c0f26744cc89631c0e10a467288e5182614344d9888b113a30844f087ad1831381e47f8d6f1cce305467288e909a620d4703844485a7307c11484a700361f0c75884ff10f60b4a758c455003639b40894e4b98160b246034e499c922b22622c2cd1b72307460d8c1f014e12c46078229094e085c60381cb08aa128c6a180bb188a09f43e18eb11c95381e56f8e0712193ac600d887b1cda043a725cc0718361f0c5bd8a1717e202ac60b80e9133a23fc4b08d6f0e861b4c0d98632988b006c0868a35146e27fc5038ad5178e311422249d7943e2c9a166cdb9183a306c60f80a70962303c114821b094e301c13b801b10f21f0c5bc8b7b1452285c5458b3717e20b347258e33181a275c1698eab817a150c1554e4b88aa128c13e81bf021226744cc8c1111fe10bc4ac8d6f06fe0e0424e882905f60bfc4a1844d0fce26bc2628841088a2b5456c89ff140e2f145f3890d12f61fe43a5860e9c670b2460542cd9836307c0538db9183a21e42588c0f094e085c6038d4301760b344eb8d9784ea0b724ebc2290f86129c22a801b05a613fc736810a85a708a43e184a708aa365c73c81d0859b350c05d80ab182a024460d8229183a1f0c5be8a1b164a2dec50b8bf1166e21e4112821708aa128c00d81670592302c13e81bf133a266447f89591ade127c16681b313ad0b3643c8999133a0b3422282d312da20d44178e29921a1f7c7198bc493af02ec60c8e29184224c43d6859f0cee19f407189d7058938a64b4896712ca111456a8ad913fe281c5e28b2d121a17d43fc860e9b73029c2588c0f180e38c460b80a70962303c6038435183608a410d845504ee006c3e18b7914522a2c7258c0d1c5230846dc869318321e0415682af02ba18ec05e8c63800e318c56d4db991f636e462a8c190f020aba737c41d1825392e60d8c1f014e08a43e18b7d14362c945bd8a1717e212c46078c07086a089425384550946006c666837f070223f43528693182a30641648c0b04fa06fc0798109059a304422282fb05fe1314226849d12be256436a8920999b12c46078435036623f261fc7e705fe0f6a306c931126a0d1422682fb06f1127e24f821285a717042df860d0afa15e44cc896f19590b3656a8adb13fe282c5e28a09000e15f42dc85530c1a24344ce40a7839633340538c071812306c16684551cde30341698c0b04fa30fc723c4770c762b544ff8aeb096530fe00d8e8c93bb2274473493393ba3082166cc09180e1154251801b037203a47558c3f182e0b341698c0d181609f474f8e8d16fe143428f851b143e30846098bbd1266222c64788e7185e20ec60a49339b3224cc39686be9267257c4b082471266127c4988913121e017403187e7089a0e9c2104c3f894a302422a84a304ee006c0dc82cd05a63034605827d1c8e03cc31d851f1c962b6c61086c714162824003803d12661d0460a883b187d24ce4af8247093e24cc10a4c3f803603cc3e18b7d16fe286c50f8b25177a239c674860d0b8216dc03b8815000e30fc757ca0d16ea2e3a755c4a51812301c22a806b015233e460a80bb1076302416682d3181a3aac6054ead94aa2f5451b4eab84ee006c13e8e9f1c962df436386cb1d53286c59285c09d431ce448886e2988f311c60b40a7983a301c60d80a71d42305a649cc93181d3a8634f8c0908aa006c1668c0d11e631541698c0b04fa3a366ae8e9e9c4f35bc35f4e1d9ca22bfa6ccc73912222582053cc1d180e128c60d8277003603a47378c0d1c3a03cc0848c110866029c6cc8c0f06fe23d41c0882505fe3a343f34d99980e30740848c11086603cc22a8277003612946cc8c1511ea389c47e40a78866302422a80a9014e305460788f511fa1294713c69318321e0462a8ea11c4e001c54589fd145227fc5bc8a5118ee1b1c0e74c558a3e146c62a4ea795223a965df8b469d471b2c2dc4ea18d2630643c0815d0afa0ac45458a911452287c5bc8b4718ee19242ef8e5c999b333460d4e9f8f7e1f0c37387771d371b1c6c44ccd983e301c6668e1e9d0f38c46074e859c861112737c2cd1811333613e8c09003633342a48e6f059a3032737c4550c76147c2888ad515b227fc5038a5117ce073c35b86c70d9a1f0c5bd8a1717e2265c6e8899c9c1f2df46cfcbdd1649333622a8e868edb073c5288a5913fe283c5a68bcb1d0918ee23b85110889072e2518c1b01d2))) (q (q (ReplayFast.packedGroup 6 0x5240cd8a45149628a450f8a8b16fe3a0c742410b92be258449a89130899029e1eb82cd014e12c460782290436129c60381cb08aa306c07486a5183a042c60b8413181a2a5460c8687161e304c0868c11085e06dc0b8816b1b82003a086c51b021a0b4e13e8dfe821b146c13b801b05a613ac2228ad513fe28d408680bd18ad2c3e2148c7c8827305c2588c0f044a08a42538c0708aa128c00d81b901d2392c13e81bf0f862de45be8b811452286c5118b41164a2c1c2098c11085e36e460c8e07182605cc0db8699182a2c3c06180bd1c2e3884326877f184214ec58b8c8f05fe0e02710c88b11322c5c29d8c209c2f244c17d8472961f043c51a8a3713fe281c4fe8b0f000e15f42df85b9106a156a703c89d0a92143c2228ad515ba27fc5078a3516aa043c61c80c3017a19326dcc68702ea06da209c7c31702288c5838b7f143e2ef45be8a1b164a2dec50b8ac116f228a45a08c17181e03a407885490a1a104c609842902e60e040db82e50d0e1a6460c8c151d96222c447841d07060f1446e8e730b81104e2a4850f088a2b5456d8add13fe282c5078b9914122e345aa8007007a104c60c889d1d8a30e40af88e511ce193c3f5880f107d104e3438175082630546cbc62f0c1b36e42fc85f70e523222209c5a31cce222c47288e70fd621ac164c82f0fbd042e60d81cb180e029c16683d70d4a30742588c0f044a08a410d84a7042e0b246068a951832104c6cb8c07182210bc22a84a3037203a460582930c1a304c0bb81b70d1a30543e18b7914522a2c085851f18420dfc1c088cd0662385a085c2771c4209dc00d810b146a28dc4ff8a0713fa2954716460d980e304421784a304ee146c30680bd01820aac5488a1f159e0fcc18a837e8c1b09dc00d810b146a27fc4fe860c8827303422a8277003603d420984291826146c6d88e070a91104e07a8109181a11542518277003603a42098c1302ee06dc3468c151c6213ac2a1844515aa2b6c4ff8a0b14a22824716c1d1000e1b2c7164e31981a38c44668e651bfd38c60848c0b181a06e4074837f07020cc41498dff1c2f143428f841d184203842718cdf001d104e22a84a30a36104c703c4eb088a2b6c5058a090c1b001c0ad8c568827146c43e854915fe2c0458283811452285c50f82e515162b045de83c505560fac47242c9983630743068c19059210bc2148c11182621f444e8e3c8593306c60e860d18321154251801b0592302c13e80f302121f0c6088b7916fe2e045148a1f14462b245de8b0706fe0e0418a82fd05f60bfc0b38e0718260cc4199832f18ce003c3f3844d10b2102c209826b09d1381e44e854911ca143c434844515b22b6c5038a0b156e28241ca800702be0fda0b3c1671c2d183622a84a301d205d4719827d02121f0c6088b7f170210bc50f8a23036e2ef4583868d182a0dfc1c082fb05fe183444588251d6e1f9c666c8c5182518366338c131d6e18342a4889b066a0ce42868c21089a1f9c3d6898113c1319e1978b170a5e1132306c3e31d6e152444d850d18421eb44f189e112fe1832352c4b1181e306c21a88fd0d2630643528c0d152b1e04114821b08aa09dc00d8ec30f8202f45c282ad1347289454a46a58962303c251843511fa1a4c60c86a5182a0e041bf8e31182e089411484a708aa306c00d89a30592302c0df80f302121f0c60882fd05f623d4007888b066a381c22684c50889268e60c8c15062a12c46078e31182e10d41128229094e085c22a84a31836006c00680bb0592302c0df81090f8630445bc82ff145223d47268ac917f6222c4128c13068a381c3f3844b093a111445789a312be3a4461089110e861dfc4df86e509ae25d41fe86bb02be319a508c007142628421ebcc07014e12c46078d43017608a410d81cb08aa306c13b801b01d2333460e83d7182e3afc6068ec31cda306275fcc17180e12c46078d43044a08a42538455003603a41648167181609f43e18b7d16fe2e0450d8a1f14462c945de8b071d7e30640d98ec69d9b16e42df87ef0ab53b2e47288e70fd621ac41787df170e2e3c4ff8a0f161a28342ad8eca9d8f305c6038d43017602ac60a80e91d8e043c51a863313fe153c4fe8ecb8b7215f40034ec79a8602ec0558c150a9214347628c1308523b1c44588e511ce1fac435882f0c661f7c2a78b8f0b723b26507857d141a001a763c41d01ca18ba762c89d0a1e239447384450fd621ac759c82f1d653afe6a18e6d8d0e17e431743d79836072c60380a7199a30742588c0f1a8602ec114821b094e085c22a827700360f5c6068ec31832365c60381b3180e350c0b58e6d085e10a46088ebf18253b0e3c087c116f228a454582af055a18ec0ae8c629cdb302c6038d43037203a40b58e6d18223b0614980e107b9231e4638c209cdb09dc43e8ebf182639b444588cd11ca30845db87830a3e28a454582ae9cdb302c0dc80e91cda143420e80e105253afe43e851b1cda222c71e4ebd943e2dfc3e14eb994062c62736cc0b003606e40748db10a9213ac149844501c62b5433d867913fe1c1452886bf0d8207421ebc4b1181e089411484a708aa006c07482c9181609f40df81090f8630445bf8b81143e288c5de8b0707ae30640d98e6c87af2e045118b0716fe287c5de842f1a86059c05d80ab182a03a475c8c1307360f5c4458e07088a) (ReplayFast.packedGroup 6 0x115400d8c09015a30343528c0f012a028400780bb0dda09f47238e8c8ddb115413b801b0392399c5288a9513fe11ec23b89fd000e05240cd8d6b05551a96035845504ee006c25286ed0d4a001407580bd0392066c69e8a51148a1df44ff8a2914ba2b5454581f90c760aaa352c06b0dda12943528c1d1812305c22a801b01d22a54733827d0f863a345be8b7f1436287c5928a4b1c9638c254ac455003603f40e48a5113fe27f456a80070c7611140a484eb1ae51a96604806b182e115400d80e91ba6304454a8c0f012a028400780bb1cce09f43524a9588aa09dc00d84a5152a001407580bd0392066c5288a4513fe28a452e8ad5151618ec15882ab0efa07e254ac6ed094a305c60884550036399c13e8a951c5a109c6094e678036044475681c89c872f5452a46ed894a115413b801b0d8e073c52889ff13fa297456a8b4d0c76111437680070292399c72146ed800a02f43768e679ad6066a6e9c06b08aa09dc00d80e901fa03b40e48a5113fe27f456a80070c7600f40a4819b148a28a454582b10f020f5e7038c18815b302400d80e907ae0b1c60580fd04fa304460480950142003c05d80ad182a0d1c03584551ba61f0c5be8b7f1702286c50f8a23164a292c583819b0a9211dc732c4b315d62bb44ff8a0313fa294c00381cf00963a8a6e9cc09012a028400780bb068e01ac22a86c7039e294452989ff140627f45768007096611dc6b9814b1826108c1cd83dc8d4b302404a80a1001e02ec0568c1500d610c43528dd29c0f1a1461d4dd3886223d461f8ced9c5a304a61fc431073622cc45c8c3e8d4b0d1c22a86c7039e294452989ff140623f447a89fd169a2bb4342888b000e1a942598c1908f611e40a6857d00a6193c5158bdd16890f5e604806b031e115413b801b01d2303c25283d718220b1c605827d01d6374c60e8e07087633b43e18b7d16fe2e0450d8a1f14462c945258b071c961524718cc150e8201ac5bf8a1f1496066c5be8a1b164a129422a84a31c6230640a6800713fa28244ff8a0b178a2b6c22284c517de144c0854ced80d6063c36381cf14a227fc4fe8b4d000e00f472e8ced183139760a68c391cfd33b636381cf14a227fc56a8445098a2f3c604818518761a0460a80b30e263974005802f19da09c43188c210caa14ec11c82c49c0f374c60e8c0f181201ac22a84a31c0e1f0c5be8b7f1702286c50f8a23164a292c583819b0a9205042868e4b182a025c0518741001e399460981531c623062732c39b083a105c4128343093a257a718c6811c61392e41d8e769c67282c52b4e3180d618cc61d854f012e305441d85c09c0f115436381cf14a227fc4fe8007007a303c2528ad5088a29645078bcb14a6280c5b08c0900d6063c0dc8e07033635cc5238a4b09a6285c50f8bf116fe33bc3df8c1f0dce3a0439185a30d7e02cc0178ea09c0f00f40c7814d183230ec34080b3005a0f8261dc6330c5e00bc61d4dd380d6374c2138c131c0e38b63e18b7f1702287c5118a4b160e066c2a481530a3a389660c8c2111763772703cc0f094a01ac22a86c7039e29444ff89fd15aa001c222814b0a1e35ca085cc1f021630826eec68511e5374e60784a500d6115454a4dcb829a15f40cd85b91b3e292254aca951c4931f660a8e9718312a5636381cf14a227fc4fe8ad5169a001c22286a50f7e2dfc5c08a1f1446292c583819b0a9205347488c19128f1a1447c46a59872306434288fc87af302407e82c71815043660d80a7031e072c22a84a304ee006c0dc80e901fe03bc0808c0b182204341eb8217094e12c41148225181e315c60e8947183e385c14982e10d4a099463e8423182637043e18b7d16fe286c50f8b2514962a540a9819a9b83052c6b44da59d7a292a69fc9e3184131f61f082fd001e0cd41bf4c5788620dfc1c082fd05f60bfc62b86a505c1315e2188337066a1f9c00783a307b91a96226826705250f5e60584551812072452889ff13fa2b5400382c7181a18ec0a483d700820aac5458a2916f21f0c6068c0908aa128c0dc8711048e079c15582b7951628a45bc8e9e821b029c07f80ef031e072c60d801b021a1a9410b82e101fe302c0dc80e90202304400d845501de01ac60e86a5094e08a44a38c1f052632d425184b1181e385c15a82b70572099c132844d0f862dfc62b8a1f0c6a292c0cd81531826108c1978b17082e1284647839d1042233a62bc06b0202304407780ff0946006c5be8b7f1436287c5928a4b03362a5401e814b001e304c0168423065e0de254ac4550946001c4fe8a0113fe280c5288b1903a21ad436086cb0d7e375449d8da51829251e3e18b7b16fe39e450b8a1f03a22cdc5f88a4b177a37740cd46a580d6302c22a8c09039229444ff89fd000e251c1ebc4550292066c5258a1f16fe3a7a086c0a70202304407f8c0b01de063c0e584550946306c13b801b037203a40868217094e12c41148c0f05c2104c1eb8c1e882710c470b829311ea26a41ee83e1056e099c132885913160da46e583ae87af10c403586051836063c3e183d7182623f420986ab014a026400782650525104e2188dd287af2dfc50f8a4b033634fc0a582cd98c61112086c06b181611540dc8c09039229444ff89fd000e00f40868c0f08620284760800e821b11540e48a5113fe2d3456a8a5d1812302c25282c7181a)) (q (ReplayFast.packedGroup 6 0x306215bc1b901d2302c14982b50572099c05e8c0f08aa128c00d84ff07820adc60f88e50d8239b473986bf182624ec19784a086fb02f42588c0f094e305c22a801b037203a43528c1306fa30440888a3513fe27f420e8e9d000d0df622a84a70d4a304c28682290f862df450d8b25028212c46078225182e128c1d882b70d6a1b2c7278c1f0c7630640a680071412282c56d8445098a144c7368c21088e24d41978cbf06fa323c1898cdf084118ee31a8d97182a17042dc882f0096161c0038b1917ca280215bcc1703a2294452b89ff141627f45a68b11000e30e40258c191d9a365c60a41ff839212c460782250452043460b80a70946306c07481ff01fa09f4608843111ea38b467641ff839212c46078217015a043460d80a7031e072c25181b901d2302c62b8c1101da089454a41c9821a306c053818f03fe3894606845504ee006c0e48a5113fe297456a863b0d0a1bb400282b71c611bb634284550036072452889ff15aa09dc6d08e668d0b02f40c886ec83ff029c60480ad0396006c1638c0b04fa03ac34281ff183510760c2841c83ff302422a84a303722fbc28684771c962dec5bf8a17143e2fc4525819b1cee1114262851309a6143c6108c131406073c3668997183e398c22681ff126a091c2508741065e32ea501ca5114a627fc50189fd15da397273bcad515b627fc5058aeb14123976259806f000d392e23b8e7697df35cc2a48b0714462e043e187bf0d8e1b9c0e78a5114a627fc50189fd16c2001c03887228d0b029c07481cb015a30241638c0b01d609f43428c1d1836043460b801b032239742a484771cee306c72e854908ee2fba20ec4230a1a27f456a8007088a00f42898c210f5a23344f18b17083a107c17d839b073a20a400787e70ada00ea5f7cb7f143e292c5be8a1b164a302422a84a3037239e47258c150e82365c1238c1903fe053400389fd141227fc5058bc515b611142628bef1cf71134732ce63183d392e22a8e4b1cc9365e3408d969cf3302422a84a303721c443638247039e07fc5288e7913fe307c56a8445098a39b273bcc0908aa128c0dc87c30e221b1c12381cf040207fc52889ff0d7e2b5422284c5089a24644b04e5d9812115425181b916022c1c50b8a2317e22e043e187bf0e221b1c3738247039e36241008a590e8e283c35f8bcb19de391660f8c75922226b2342cc1b0396029c0868c170d0a063c63a8e2584ea0b7a63acc17181a3894608841308aa09dc00d81b901d207247338a51000a02ec06089ff14ba2b5431d8e311522287c5678c0d0c76302c25182931c8a111423c84a507e6303c609843118e9391626282729c630aac158847b1c89104e0a7815108253896606845504ee006c07e80ed039229444ff89fd15aa001c0a48da188aa18ec74f8e8d16f213ac5148445151611ec1554adf8112066a47cc1531826109c6d0468598120b1c60580fd182203ac13e845500361a1447c8b7f1702287c5118a4b160e2b7a63ace2d11e92b7e0cd854908ee2b7c0038a0914162b6c2228e910a1e304c21388f495bf01bc0388c0f182a10c434b88fc91f311543e187bf0d8e1b9c6c487730eea3892342c45500361a143e18b8114462c1c2a484770d4a304c2138767183205340038a0914162b6c63a84448d0b064405e8c0908aa006c36381cf058e294460589ff01fa27f45a68c11000e39740a584139832304c34288bf084e23e2056c10d1836029c0e5806b015a129c114841305a730341698d68928f2b7c35d8a1316ad0b4e22a801b017a052400389fd141227fc5058a3515b618ec222894705a604424a3c4eb1bfd1d9e45f89468827306c0e580a7021a02b410b818f1d32306c2098c1d04521154718806b0ece02f46b4476780d6006c0748111146a27fc4fe80070f862df45bf8a1b143e2c94525819b029a1d9c60c4e7382960fc40038549141213ac5058e3395b61112718c0ed1816306c2098c1d0452129c10b806b182e063c22a84a3003606e407487c316fa2dfc5c08a1b143e288c5928a4b160e066c718854909fe13ac1498c1f088a099c4d68adb1cda244450586bf141224ec003895f007a1d9c3948e329c6301ac2098c1d04521f0c5bf8a1f1496066c5de8b7d14362c945bd8a1717e22cdc14a84b1181e129c22a84a3003603a428686a5182638c40a6800713fa28244ff8a0b146a294456d81d11cf611143608c1f098a144c6108e6d126a0cbc4af84a10e061afa736c44d1cc7244c4d64e3381621ac401786329c6330643b38c7d800e05945008be5147d1d9e0358c17007a012c61d8681182a16fc41a85b90d96156c0e88e3316211a960a5850f0599104e2588c0f0452129c0358455094606e407486a501d603b46058c1108261d9c60f46a58962303c11484a700d6305c22a801b18fa09f43524e2d8862398a63ec4b1181e08a40358c1708aa006c63e8c11022210c451a8a3711fa27fc50386970d0a27f452a8c151832001c0e8857d0d961f0c70785b89ba710ac6d04c7d80d62a5261ccc39029a34f254acc0b0962303c11484a7182e1154251801b037203a43e1876716fe307c50f8a4b03361a942758293135a111413382b50572244c4888adb0d7e1134505893b14121284003832f0296304a352c7c31702288c5838b7f143e292c7168c13085623f447a86970d0a31f2056c06b182e) (q (ReplayFast.packedGroup 6 0x1a863268e670c9d15c64d38c1e816702e4605806b016630642b88c070e662aa435080b704860b3c60681510336292c50f8b0511ea109c609851b1b32339460f418780aa061a554c73311e518ce3198c1693fb1a8447e47338ae21ccc60380b3181e02e4605806b13fa30341678c09016e12c435087d70f4a31d460f8501152a2c1450f8a4b155215746264aa9984230645548d671d0a23626b3c8b31d02304a554c8230ba127f66038c190172302c035829502a2315416d82430ce6366460f47a381b2003a339c19b1496287c5828ce4883f107c609457183621a9c47e452f93fa001a16bce4907f102ce3478db50d1e1ccc3eb80b30ce623ca059c68f0e661f5c05982d70cce23ca16bcaa911e619b42e840b38d1e1ccc3eb80b30f4230843d18c0d0a3e301c34780b9181601ac16b8c75183e33945828a1f149614bc2b88c4d982e03fc0ce45719d3a199c6ee452f980e03a409b841303250b5e035802f005a00a43198c1701fe06745258a1f160a339460f89a907be139471240b38016003405940b985ae27e462680b90d1e325475643db982614bc75d40b987b60a342b880b91d3d15c660c8c4d13f20f6c0998c17005203a416b86c10ae21fa44028d6705963034603815111ea222c60a806b07b20e0c16a8e4b032a02dc6108a4518aa374c5148c1315920fe26fec4b9097e11326b3c4311d5931364fc83db01721af462686a10fae0b2c14686e30ac6359c70887b4949f289452743db93f20f6a29ac53518250f6e6fe82d707b61a8410b80b71d820dcc21883e09d8302e47604ec582a63582761c51b14aa3812760cca512c13afe0528099001d3af6223844b091a2c5c1d74eb78836304a750c4a312c10f6e75083da9d6327e44b04ea193f232521edc2d707b61ccc75081d703b61b7c05b800f1d5f016c2e84ea19d420b5c3998c0707b602e403586e3005e003c02c8eaf1d62306475b89f10fae0b2c3b88c0d02a238145228a2915160a4c12482730562137c271851b18aa10862108c129d6f1af44fc87d705961ed2758c56307b600bc007805b1d42355433e87cd11e53abe16b8ead85aa02da751c5dd0c991cce6268733016d3a861ed80b900aa003c017802b1d3f329437143db85ae046c16a800d001602bc1ed843101ba0f726b6c2b3056207a46dd4a0b9ada001a47dc1e905990f6e006800b017202c405783db074623ec3f382ff0ac6201a47dc00b001a02c40578c4d0d4202e447d882117dd23ee21888f687b710c43508c4d1416046c07383db0aba158c2e38e9f0bfe1f9c45b88fb0f9a30a274fc85b11ed0f6e21885d107b623dc17f882310b61f9a74ec69b0c5d2aa62b185c71aaa19e2505c0e10236003400582d705aa3a7405740b985aa02e24efc7a513e2277a342ca0b0d0902e655486e10daa302414982d705963a7c139800b001a02c435080b89d3f0b5c1498c0909c602e435080b71d3b10c41ee4c979ad60ac205cc9f90fae3a1460980b90962325a742c42711f902e63b882cb181a0b5c60382930492146c0a782b1151628a457f854b0a363a1205bc0b9001202da74cc1fb1d2f1aec52f8be5169d3a363ef8eaf000d3a161658c0c9d03054c28e8dda9c9f259c4cb4e4b82a21e447364aa98daa1b74014811b024e003c02c805b05aa2aa472783d107a6392a727caa905aa00a408d800f00b6015402c81270daa1b747408e4f18253a06213841b117222cc3f388031c970de47254e4f85aa00a408d800f00b6049c36a86dd1c9e392a73cc46f0621393e55480290236003c02c8127180e03a436a806b0862393c17f82cb181a146c0ce8a4514522fec4fc895f11fa23d449188210d1e222c3f38c19115e30843c889c09c9f10c41bc4aa985aa00a408d800f00b6015402c81270daa1b740358e4b06e6393a507ca0f0b7228342aa80069427284c5544e77888a07ec739cad717ca297a736c195148a28a45a0864f0c9a15ec733c57918ad393e2188e4f024e301c07482cb181a31442518e631826146c72e4e638732105a72eca550339393e235848d089a13741ec4e4b81721a842e84e318a360ac2712c861131537ce3268da9832e37cc5a04da1884e3072676c32d19bf11145508be515ad32ee014800e98cf0254050800e98af177c2f08c398d761f7c7588b5297df27e44ab4b4d913a238a592c9e118412a56280854c94bb381428f8a55949a36a42a54a5381d2040451bc3e1182128d640e88110b7d281e44285050799149e18b852707f5280e41c83628ddb0e1429183f88d4b186463f8a468d0b2e343ef463b97161f7a2fdc5db0ba2255c02d88270b4110763d18c1886fb15e432743338bbe178c65642d3862a20b215bc8e511d226744cc880b10961fb471441c98ebe1afa086c7830a3e0ac2056c0970146003a053cc1b014e04340e484a70452089405682d283ff07440e5ca0f14b102b60e484b1181e089411484a7015a043460b8c1b014e072c22a84a3003603a40ff8c1d056e03f413e80eb18221f0c5bf8b81143e288c5258b07033615240a086a51826108c1c0837f05fa0bec17f8333065e319c198840b001e1f9c22685fb04d6039a15bc225045235a405e8225045212c42538c1708aa006c07487c316fa2dfc5c08a1b143e288c5928bbd160e0df42a482b7022228d451b89ff140e27f452a800703a2053435a86cb0c76) (ReplayFast.packedGroup 6 0x180630286008c0718d430145ff8c6a18142ff45f9982e17e460c461b8c36305a09ec3b104ea181409e413584ea0ec40c7813482730ec4302818f027106261f18295031e18d40c442c5858a303233dc67b183115d6302857483cb09d40f241e3842e078a2b9c5a30ae51ca63948c148e4f1c9c60d420b84163032106c20d18190806606820118110f461e88c1087ab0f54608412d982204b46054127824e302a095cc17180e04ac608442f9822303c2178c068847304c6088423181d04c66088131182d048e6038123182110966088c07084a304a3dac635135e0a543da418d87c618d414a818c83170f8c14a8635031e062a21cc3e311b6063c1d88438886f0f8c1a3818f076210da21dc3e3068e063c46d843a836f06dc603412f982e04bc6054687982e301c3438c188d07305c60d86831831047e60b811f1821046660b8119180d049660b8125180d1a6660a8c070d32305a34ecc1718361a746034697983a305434b8c168d37305c60e869b18351a7e60e8c070d3e305a624cca518351d963b28c0a8c47188c60b46278c4e305a3aacc1b0eaa307a3b1cc1f0ec6302a3aecc0b183e1d7460d49fb983e334460d4761982e1d84605475f982e1d7c60f4753982e1d4c60d46258c4a305a148c29118151d6660b8c1b0eb2307a3b4c2750c0a1edc3b4476b8f6e26343b5475b982e302c3ad8c1a8fa71f4c60d47a798421e9c60c479b98321e6c60d479d98421e7460d47ab98421eac60646558caa30623e3c7c718351f163e28c1a8f931f2460d47af8f6e0a5431a87ae8f6718d43db89af052a1eca3d8c7b7135e0a543d847a9981a1ea460c47ad983230843d68c0c9393272461042bb85763032161c2c318191f363e68c1a8f4b306c61087a51819107660d841d18191e7e606879f18351f5e3eb8c1a93c7304c6038c49182123ce4798c1c91ef23dc60e48f591ea30723b7c98d04ea18143b749e1931a1edc46d89af13f51f2e33c87cb0cfd231646288cb0fcd049e603812718211b5e25184b1181e279c77e891313c2278c380897d12621f9c35f83030dae11ca77ec9e71226258277dc9690889276e4f0849913b53be643d887d0ecb307c3b28c169def1e0c3e04c4592fa311448789110fce1afc3948c52988b35bc6228cb29deb1d743d088cd19aa25fc6288537194a256c4e78ef28e7b1cf46044ef393c225fc628853712c13bc6043819c9ddf25f446089e09ddb3bb43d386be9ddb19f44f187090d7d3bae22f81ce9dd31cec39f8c15010e3022773c151033136a60a986ec949b36a43274a23949a0d845118ab09dcb0a0c1168a8117e629aa771c6bb16522d4c1908d8e9dc30c6c18c8e8c8cef17e433b4a25944a2b4a76fc627024a046400780930b22174a76ec51f1db705443c882b29db317dc33b4ed78b1219da76ac1991da72f04768cb8314993b3e142828301ee03ac0de82cc9977034c65d4ecb8ea61afa545c2850502141c536c1bf128f251c2224a29829e14ac6804a1b9b2a0fe212fcb7916fa28a450d8a8b14da0ab412f822e865f0cbc2238b1708323b1e02a80dd001d3b061bf8379005a0c4a75dc3c9079a0e141c482e705d63ad2757c55d0abe1afc3f3870710593ab631485c70cf1109e73e819c816702cc3e884269cc700a409b4c4d9cc6304a47eca2514e1109e4fc842711f92f3e126824b0599285e0f68c4c91772f845e7467396a61aea16cc2d9180d17ee2338310884f01ac2198c07084e304c059875718161af46688c1f0bf610c405b82cf181a146c0a786729167147c67245fb81661b643688eaf01661d4c60b8757181622cc60380ff0d7a334460f86d90da21b6c2fd8c1913f223f44798501084e304c45d8d5518421744403851d0ce2198c1e783d5005a33940078b0101ce285c1248a81050917ee2fd80b29b03360460448b3816610cc3e988fc8bf71af436c86d10db618d44fc85fa816727e4059439d91660e7274fc0ff1d3b357c0ce4e859af20672733ca4f033938de12782849c0f32ec7034e259416098a6b3c44d0fce34ce24c882c98eb002c63a4b6d96762efc5fa4b2992ca259c61c4ac994462ca250fc4451a66098a4ffc51d02a6106e6bc8194873b0e7420d49fd8d1e3252059cca5016518de28e89be81733084498882c816702cc21880b911e90f8671b8c208173359c34d8c170172302c3538c0701fe1a3c60c80b313fa305421886c100d6222c50f87e905fe18dc6098dd31842392c60682cf07c200a463a81368c6f02cc50f82ff0fc61f846b3888b0d36305c05c8c0b0d4e301c07f868f183227f460a843100d60f8c0a988d9032a26bc5228a29159218dc12182cf06f2303418a851b07f518de6058c0701fe054c0ca8a49143629b45238a17166e2a045228a2916821b043f48e6d05fe1edc1d888db18120b6c14a8b6d0c6e192c3a287970e2e1bcc11989151d4118de2bd85790c6e1f7c3cb8b870e9227fc30a8285174e14044434b6d8bc21854308886d0a9e307c48d88068f2f1aec3cb8b6d169d287e6b3869b182e02e460586a7180e03fc3478c1900d6352c6c28a1f1825384643f8ddd8aa618626dacc090486257a50fcc2102a614740ca8a4b143e2c146728e449acf32540594c75801a02c24fec43113f9313635d8b53176207a45048006955315ec2bc86a118ae2d0c4d3cc7f0c291cce127824b1959))))) (q (q (q (ReplayFast.packedGroup 6 0x10ce6088c07086630726d0cc111b42304a215cc13183a10ac6074435983a303c21a8c0691db23b460e442d982630742168c068863304460e8431181d18be3178c168c5318a460b462b8c56305a617cc15180e30bc60b4c87982e306c6438c149983306c6108c0719823062654cca918411cf660a873d183509061208c088e5730243958c148e5b1cb4604472598361c9460a45cf8b9e30522e6c5cd1829172e2e58c148e7f306c39f8c088e6b1cd460a47318e62306a2e2c5c518291cbe60d872f18291cee60a873b18351d0e3db82170b461d0a099cc0b182e04cc60841299816305c0948c0687a70f4c608411b9822046c60541179822045c603428d851a302a090cc0b0242301a0d0c1a1180d06b60d68c06822b302c08a8c06823b305c08e8c0a8cbf197c60c48ef91de3072346cc15180e1a3460c4689983630643448c148b93172460a465b8cb63062340cc17182a1a0460c4c77983a31dc6034695982e306c34a8c148d47306c60a86a3180d37e660d8e0118391a2e60e8c150d1630626d3cc1d1d1e305a347cc1d18361a3c60c46a7983a306c3538c068d23306c60c8691180d23c660e8da7180d1a4e60e8c070d26306246dc8f118391abe3db818f0c0a18d446d86ae859f303460482cf1835360671f8c0c8597303460582cb18350b1e6058c0d058e30223e7c7cf18350a2e1458c0a851f0a3c60542d198360b4460647d58faa306a11fc23f181108f611e8c08835306a4603419f833e301a121c24318110b566058c0905aa306a650cdf91835069e0d38c06835f06bc60347d18fa2306a0d9c1b3180d271e4e38c20938b271461048eb91d630724f6cc1d13da30824f7cc1b13de30824facc1f13ea306a4f5cc21183627ac60f49f9983a27e460d49f3983a27cc60f49e79842279c60f49e9983a30844f48c1e93e3307461089f1183527de60e8c1b13ee307a186c34707620c32189c3b1062504fe1d88275031e181409f413784ea18140c781369287304c6508c06887b0ec41a3818f11b610f209dc275076218140c7813a85bf09d43db8295031e0b7a170c2170f6e063c14a82e085c709d43db818f042e0b8a467c63511b626bc46748d3935e250a2cfc5a30b3d16762d186350b39168631a85a087c70f8c46d863511a5235e1f18635135e236c46b48d187c6236c4d788d0991f30846478c129243263449046798cf2306220cc4191825322660a8c89182d30a63028c29183126264c68988930b26344d78984985718d461548d987c618d44d788d891ab0f8c31a89af11b62352612cc07184a30624c5c9af131527964f28c20999f30846678c1a999330846098c191992306a138c27504e109be13a829504dd09b614a827504d9077e13a821703bd0b763db8275042e0a5416e4cb9983e308465c8c12997b304c60f8cbd18410a4e1498c0a874f0e9c60943ad87620eb21d0c3a11821337671a8c10881f103c60943cf879e3042206c40d182510062008c1287470e8c608439b98220e6c60943a5874a304a1d4c3a918250e7e1cf8c1087570f8c1d883aa875f0f8c1d749ab9356307a4d2c9a5183d105620a8c1288131024609440b8816304a203c40718250d9e1b38c0e86d30da460743ff87fe304a198cc130662303a1a1c34706850d961b28c0e880b1014609433f867e304a621cc0f1886304219cc339181d100e2018c12868b0f8c1a2433d867a304a19bc337181d0cd619a8c0e86770cec609436d86da303a1b5c36b181d085614a82148423085c14a82108427085c109420f842e0a5410741e1842e09d40f04cb7984232dc60944c3842e0d1c261439998260e646084cc59842307c6628c128a6330842988c128a7f26bc14a853e8823104460942bf857e303215cc2b9181915061f18295135e150229ec3e3052a14f229dcc21181a14ec60945358a6a3032299cc210a66303216dc275042e063c14a82da99a730846698c1a8ceb19d460c467d8cfa306233fc67f1831335660d8c21180e304c66e8c188adb15b460b455f982e157c60a4c3d982e306461e8c148ad315a460b45c38b8630522aecc170aba30522b5c56b182d15962b28c148ac3305c2b08c148ac7158c60a45678ace30522b7c6050b4615ba64fcc07193e304a653cc07194e304a1c0c381181d091e1238c0885b3302416c8c1a8baf175c60a4c5398a6307a2eac5d51829176e2ed8c148bb3176460a4ccb982a301c6658c1a8ba3174460a4cb3981e307c6598c2099a330846098cd5183d0f661ec8c1087bf0f7c60849ad935a307a4d4c9a9183d0f761ee8c10996b32d460f40b5842e168c1a380b48d5b18d446d85a30c0a063c35646a98f6e18d430288db0b461aa2358c7b7031e18d446d85a30d611aae3db818f0c0a168c31a86aa8d671edc46d85a30c0a063c35945c78b8e305204ccc150132303a055cc15180e02ac607437386e6303a051cc1501463022122c245181102a660a8c070152302204fc09f180d026e603809b1811029660a80a5181d028660780a1181106ae0d58c0686e30dc460741a38346301a652cd8118290276607809d180d02466038091181d06c60d88c06815f0d1c10b818f015d02de1a38217031e168c05b40b1831e085c2d180b086230d1c188430f868e0ec4187461f8c3e305a310c621182d187630e8c168cb3196460c45fd8bfa3062329c6531831) (ReplayFast.packedGroup 6 0x2e2e3ef8ba917aa2e2a76bc8bd11e93b065bd8b7f17e62efc59b8bbd1d81306e30c85511835328e0f3821900d215dc2df4c6398c6328a765c59719a93b0643488df109a185275fc85717722fcc5d14ebd950a2cee5df8b3a9d6335940ca4eaf98820cc43f3800f006a201a756c1231a86003c198837a9d2327a46e94e8f8212386a743c98b134939e628985190a3e39da56bcbe515ae111273ac5790afa39ce0fc8e730889398e198800e9cc334743e04c458f86316c1444c2186060e0260fc8610ae1306e30c86150aa6315a60cc7290e6a1afa609c5a311e511c623886e103c51f2e60d87cb1831231660c88c518251b5e60f86d71841305660f8efd1841276e4ed8c2098173be46054c0f982a303c60f8c45184137f66108c1f1816306c6078c131dea306260ecc211826303c60f8ef31835305e60c8c1f1dde3082608cc211dda3062603cee9183519de60b867718311ede6038c171dbe30521a3c3471cf117ee1a385fa8167307460880b31835097e3db825e9b0b30746c28c12981337f46044e07983a3ac460d4d55982a3afc6074d4b98323b5c60a4c75982e30647038c1c8c0b305460b8ead1831168e60c8d55183909d660b8eaf1829063e13a818f0c0a398a10bc217031e168c63a4c0d9842352c60e4bef98362fbc60e49df9842306c60e89df18190f6e1ed8c0c989b3134608432f981e304c1978c10992b30746078c95182127f660e8c11181e30644fe8c1a9c9b304475e8c0e873b3074608839d182502b660a80ad18110ec61d88ec1181d319e6048c67181d18d660b8ed918310a5660b8ecb1835061e0c782950c6a061a6ebcdd7182130fe6088c13183a30fc6074e3f980e303c60e8c111c9a304a716cc11182630747168c0e962f30446098b17181d385e6078c1f1c2e304247ccc1d184223e46084413982e30442098c1c98ab315460e4c3b983230ec60b43d7982e0f5c60e4d43980e350c6074cf9980e33e46044d97982e30546cb8c189c6b3a4460e40a78f6e029a710cc19183a398460b4db99832303460b8db9180d1d9e60e8c1318321d9c60b4d99983e3664604460d982e30543068c18893f085c24f4b0f9832303c6038b0f1825374e60e8c131842374c6074d9b983a366c6034e019822303c6068e21182537be6f78c1e9bc7307460b8e87180d37166078c13182239d460641c9982e072460f4167980e059c6064db7983a371460f4d8d9b1a3052686cc1d180e36dc60f4ce7982e339c60a498d984226346868c1a9b9330846f18c1c99ef33dc6044d2f983a37246104ce399c63082670c347042e3382666c7b70c0a26346974c99983a326460848c7918e3062465cc191196304a464cc211192304a45acc1d116a308245ccc1d1172304a648cccd1831230660c88c11841230e60988c31841317662e8c1c916330644588c1c915f30844578c1c9307260c61049819302307a4e8c9d1184125f660f897d184107660ec8c0a83b7076c60549cb9396308249ec93d184127364e68c2093ab275461049cf939e308249fc93f184124c64988c2084cf302c1338c0c9237246c60f49af9922303a48ec91d183d243e4878c1e9343268460f499f933e307a11bc23718110ad615a8c0c882f105c6094935926a3082104c2091819244e4898c1e923f247c60f4987931a26bc4c34273852a09ca0e9cc0903a6302a0ebcc0903ae302a0eacc0b03aa3022103c207181108ee11d8c08847308e460441fd981207f460644b5981e12d460446718ce23062336c66d1831197632e8c188b1f163c60a458b982a162c60c45958b2a3062661cc21183e330c60948cd9832304c4668c208a6f30846098c1b0a6e307a658cc211962304a4e9c9d3184127664ec8c2092ff30844bf8c1e8a73308429c8c0c896f12dc60744b98972302225ec4bd181d12ee60484bb181d12fe25f8c088983303c2608c08989f30546278c168e8330543a08c0886170c2c60842ff98220bfc6074305860a303a184c30918210c0e1818c0e860f0c1c608436f86de303a2e9c5d3182932fe65f8c1e86f30de4607437b86f6303a1bbc377181d0bee60782fb18210bf660882fd181d0dfe1bf8c0e86030c046074c5198a2303a678cc0919e2301a649cc1d1926301a316c62d182d18c63188c168407080c60445918b223052102c2051811164e2c98c148b33166460c4093982a024c6034097982a025c604409598120254607408f9812023c603426984d2302a135c26b181909966058265181919963328c188cdf19bc60c4169982605a4603416f982605bc6034171983205c4603416b983205ac60341839832060c609417d982605f460c4179982605e4606417f982605fc606416d980e05b4606418198320604606417b981a05ec60c42bd857a30320b9cc0d182605cc60342c1858230323abcc1b0eae302a488c911183d1cde60a873718111ce639c8c088f43306c61087a11831162660c8589182917de60c85f7182d198e3318c188cc3198460c46678cce3062334c669183119ae3358c188caf195c60c4c35983230d460a4c33983230cc60b458d982a163460c45978b2e30620bbcc19182605dc60348b7983222dc60e4d259a4a308245fcc19183a22fc60941859832304c0c28c0c82eb30646038175181922f66108c13117a30721bac375181d06960d28c068853304c6078429180d)) (q (ReplayFast.packedGroup 6 0x2d545c6cb751539094622782d11b023d1c09e812b023209440074ac19136329a540c233046a0d8418a8ca2941b1634502cc190bb1094627e84b10a9a2c1c5c18b8116062f745568b0117e62b04540803d01d20a2414281bb140a21ac43b8a0d04a2094c5f882271af62d545ba8b8f15ba1f7c222883117192fc627e8b5389623bfa506cb0117e62a0414481bb050a2c1c5c18b81000e28245068bb116ea2b6c5a98b8f0fbe20c45f88d7b0f852fc65838b8317022c0c5ee8aad0e9209543de8445044e2e3618f8360940b00f407483c909aa032c0038a0517aa29dc13187490f7d2c262c685d88aff03a4280854d16022c145f98bbf15022b045f88bbd05120a140dd81bf0afe04ac08c887b001e0f244cc803d09aa032c3a78e248aff21e415b413d9b023d1c0d682d1035206bc2278f411ed63db428084b101d204f42bf800f0176045c78888850a9a3cdc58087e917e62a045608bf105120a141e4899d133206fc26a890d12ce098c56acd83178915fe01e85010f862dec5c28bf316162a0459b8bf116120a2414281bb037e12c462585470a32111456a8adb15ba2f845d88b75161a2f145c68a0916aa33bc003896512ce26d406686bb0f7a2dfc5df8b270c223dc43ef85590afe20cc04585be9ee321fc3fc899c827b140425887110e2a1c7c38d85db0bb2153c09e8117001e16343bf8f6f9dfa1efa771cb0b1612153209ec501096203a409e88850a9a02ec5808aff16062fcc5fe8bdd15022b0459b8bf115ca2ab41448285079a0f2430b89990376087411382eb09aa1d3477183611652287c406851909153dae08c8f6b001d3db64f68e129ed71404258854d160e2e0c5c087c30e221c7c2ed85d90aba3da62c886be9ecf1dd43de4f658b1a19e2788c4fd027a153406c8b071e2239827b1c9e91c253d862ea85d90da615d27afc6210ba93d2e62883809e8f0b240d681a9097a0e02561c96713311b5e692830f8f5a19f2164cd8105a206a40d780e9089e0b941648501061e0bec36b887b079a2b045618bf3177e2ee45428bf5051206fc15b46d7835e06a41688d81035a0b2418783030a0211bc23386d70f862e145858b091c2627b47598ee89e8b1eb433d4eb38a3a152236bc4470e221c7c7098ef512ba17644f6882b1d650c3e280846f08ce113c22384b1061e3bfc388871f12c225747a289ed0e12209c469430f89621404074854d16022c145f98bbf15022fc45de8289037e0adc43c887b02550b2617281ad02ce360416881a9035e11247a082c911161b5c2588f531e8a208c7a3812b02320c3c00787e30b1a019c1d683e3119e14ec20b4f4791163d1c472887d022e3d2a7a3cbc3177a2c2c5df8b0916fe153427e8117001e3d1c7aec7110f853d564f389a49ea7022c41d836311ce3d365568bdd17753d162ec85d5100a1b4c187857502551b5e1648f41035a360416881a9035e1b5c2378467088e1c4438f8ef512ba30542ec88251d671c2446946d785f613f444582e501d23d4c08c87c305f613f417280e9089e2dec5c28b7f17e62c2c5df8ac116122ef41e683c30a9a1524473886b10ee129c2678f4b1d661112164c2d11e820b940d681671b0206a40d780e9089e3d1417d84fd1e9a1c7c36b886b10ee3d545f98ac107860e0c7ad8b8516fe2c2c5df8b09177a15342a484a70a1a133c2228e6f15b60fa45d888e7171a0b227adc71f0f853d662fb8f578b321f9a7aacb7b0f851b5e1e68ac117e62c045bd8bb90a9a15243e088e50a1a1dc44db86d69ea721f43e183cd1ea32dec7a7cbf315813d360d781a905a236040b381ad1e823d1417d84fd08de119c2238f4d0a92143477a8f4b001a035c73783450a3a24c44f389589e9b0bec17281a9035e03a45808bf315820f3443e81191e97003c60c8f469e8b3d14388871f1e960c3c40285da9e97045c0078f4788de119c223895d182a1764384859311a53d1625884671e8e20ec7a2830f07a61f0c5c28b0b1612152c2868e6f0a3a306460a4f4588de0b940748309100a13f42a685d50bb62c0458386ff17e62e0c5608b81079a21f43e081190392003c4d68f4513cd3d1e25882e501d23d1c27e830f0a9a1fa45808b0317e62f745608aad079a0f0c1b1835b10d60e0c03f83151d6e3d261c38ee09e8f0b941e987c3170a2dfc5858bbf15662c245de835b0a96239c18a83ef1d6d3d163bf858d1e1d3d0e4f98c729e8306b40d78ed89e7f1cfc4b04f3d8a9e186279dc4fd1dfd3ce65258235177e29ba79bc5a31e06361279ac31507f53cce2af88069e6304bc0074f2993e63ca2797c77f1cfd3cb617d83789e5728946024f29888e11244898c511ade256479488d3104223d2794c913089231444ac88f513962692793c50d0a361eb469f4f2598ae153c308456f805e15ba791c15303313c8617d8f0a9e3f0e0478ec05906893c6e3b186be9e331a2c7094f1788d611bc1bc4f1589fa1532789c50d0a3a147c0b9841e9e231dc43bf878302ea19ea787c77f0f0605d40904f0d8dfa30a2090c7710efe19f208ac1150242003a785ccdd07b13c262fb867a8c6f22ac31b4f0788d611bc1bb4f058a361522781c77f0a3a36ae6d587c09e03303447a4eff8f863bf668f854c9df3273c2b84ef586f6119c1bf4ef38c7a183a777c9f71c253bb66c288f49dd3361447b4edf917e23da76cc9f31c25) (q (ReplayFast.packedGroup 6 0x122e574848a94632b9c2454a2d95ca122a232cae108c928ae5718464888b2b6422240d194660342513ca3101a1014e5168052944328ac0294a15944e014a013ca15004d28765108026943328740134a019432009a003ca01000d062e2188f288313062c0068188993b14ac64e4d339bd234ca726c00d1c99303e6288c0e983b279c60e4ad38fc22b4a659c9e71965181634086049e7b10ac79e4dcb80e2372a6e2c4231b8940e60a890388a6f279c29b4dfd93de37f277cc9e71351329e19b8ca69d5b271c77c4da9915636a2661c9e7198531de63b86a699a3279c6684e0188523ab2197c423065d327e44e8e00968f327c0b945cf8b9e2d1a7ecc0c91fb13cb62118f2c9f831d147e0460d8d021832829c50119693c9e28e8f269a5f27b46974e8f82023a3a79dc50113493c862118f208f6f18943db4d0d91e2343278bcf171e7538c60a78e309937148464d4cc788b2331a2bfc2270afd334e3938cd2a0a33684709439d9b420e72827c42b1c25324e4f48c929bc727cc6f14e17897a385a667c9ef199d278e21289e29dd70084775449f8e1a127a826c6790cf61ea42cf504b815a3222824c17f001d411e39585d09e63047479850458ec21afa821c17b001d41067a883c8a07f17e433c503d87ca0d6a49ec79d127a3f3a81dcfbb1aca3bda81cc7811a7940de2ae86bea06b25fc2b84fdd89e23f72819c2e706c540c60f6877d056540be0fa82b2a05b0c4c1bd502b80d60652814c6ff0ba92ad65f28ab4a04f1cec2e95025850a0ac46fa8a7e97f72ff45fd502383760a22810c57d0b7d407e119823503d607a40de81bb05990cce30a83330c3140765fe892317f72fec4e04b478126027c2e6800f023218aa569cc4106f20dfc1d883011af529865ea8a6085a722ac5c28b7f16f22c2c5df8bfd15a62d1c5fd83fb0c9e0b4c4e0501b9cfa3b9a80cc17d001d405e04a901586620dfa809c7bf202335940cc500f92462702795c38912ca22844df8f2b07f140362b085d49d731f7c2c28eb91711402e18d83171d6940262bb85d496232ec45884fd982a205247ec85f4a00f02140ce42d38aee248c169500592c62662801c123001d2d565aa86baa0031e8433e4fff83d608ca7fec141083d2e3664c80871bf1296617c8b8d14b13fee30a86190bc2178c2a985551d193ec63fe8fb09ff30bec7a54efb873239ba56dc4a31246257a504c1eb03d207b40038a0114122f945d88bd115b63bec67a4f2d98823cb27fbcb7f0f7d3fd662c8a4694f729ec5ba8aba9fe724844ab4ff18d1e22fc6394fef810a064a7f6cb3f158f2c2c5634feb87923fa67a78a469fcf0c6c1b04f499e920fe27f2c79f0d7d3f8e2ef85e31bd93f8639d85da9fbf1b2c01181d089e713cc7eec3850791281e1738a0695bb2b742224fdb8ba2176c02d85a09fb328445994fd7949e2fe27eace7d1fa13f4e2c485d09fa304040ce4fcf98c234fc27089889f9b06f40df890c95532aa43274fcb89520d826cecbe11b3914be5f0852e9f9324c44ab4fc78f523f1660c86bf1f8715742e84fc18f021df47dfc5f51aff1aec6bf8b2c9f7b399c5c24fbb829e06627a4c3fb07123d227dcc17b0cf53ede4988c609f6b25644af89110e853eae2e88fab0bb13ece4bf89329f631fbc1b14faf8da21da27d6c0af0bb53eae01785749f531e0c295814f05613e9e34b8e129f4b0c547d1c4a306fd3e861b18b03155b2f74556420d8a1a146c10682c49f3f1a5c76c4f9d8bb2176c41188050fcd3e6e3b88e609f33201451b4f978dbe0a4a7cac8050ae53cce2d188f6959f2efc5674b818c9a2d062ee862e94970bfc79945ab82a61474455877f0a922bfc5828b0717fa2efc5c18b4114962e04327819b0b561f02780c9ed1e013e4e1728cd89f2317dc4324f8f93d23c027c6c37f0936091a7c5ca4b177e30027c4c13307b93e1e237880306253e1630086789f0735541bd4f81996a36127bfceb7083e13741d64f259e4a26b27becc5d11e93dee06e83dc9ef3218427283ae9eef33741ee4f759eea0bf47b5800e9eeb28dc7b9c11b025a003a7b5c11b1e213d1e0968dc29e8327cc47a4f3d8832105c6c282ff19b20dec65dc05519753cee1d8880306f13cde06984169e4b23d44878d849c9b0cc46c287e71a660154030837f092620b2699ceb71c9a34cc1e983789e27047c788c39b07b93bfe0988dc2868f200c1a34e979d2e07e2699ca3707ba0bec17e82ff073233741cd844d001e1f9c6f4837f1af6016c6994ec798623612712c70f0d7d360e19a8337001e0e8c3f34d7b88323b1c20f4ca790420dfc651c05709412ef60a8864c966f01ac04480850d162aca593c1d7048d2ace3a085d8950314ec2104a7185f612ec61b457f802a1b1c6c842c9833a094676988e6827b03a422781af03520b446c08167035a0b247a384b1027a15fc1288a71106e20ec41889131502045c0078ab30a9630642ec80670b1a164c1ec8bf10a3a3c4c66e88ce95672c045838bf317062cdc5c087c30e221c5438d85d90bb63c942c64a8189fa153443e8f3b16021c445f985db166e3cf2538c4b114e2003c08b84fd0a9a345c6134a7189622ef438f808b0f862e145bf8b0b177e2acc5388b2715012ef660c891317e2328c4738bbd177e2dfc3df877f1611328e44c8b0897e3279c4d687690db2176a5c7c6bb05f2) (ReplayFast.packedGroup 6 0x23dc05d888b1b0a26fc3f4896712ca25a42228e33165a1a142f990fd8af6191a870d0f702c21a7c86a878321c21efa87bc69f1dbe1a7c76c90f70d3e436c0db90d50f0644045838d1d21fa1ef2880d0d50a3e44046728e1ea203435428f869f11ee168c8718c30a1ef43dc87fc69f1db143de34f90db036e43dc87ec71f19f2023c70f85f9187643ee31690f98db21daa87bd0d509fe43d67598b071a3a3bda879cb29101a3f9a878ce1f1a423392877c8ff12b9437e26c8260a1b7436c86f814121aa1e0c34f87bf21c205a44a1869f07ba28dc66e803921db180c31650e1970a2dfc5bc89a31d4a341c87050e5946e0c2c2d150db8d3e437c841817702823b6486a80110f06439457f8b071bea351468e87bd0e3e436a875c4c10701439629590e51166387a874c4a321cf0bf41c050e585ba3d1c871c4b10a954386455852b0c9e19344df82b10af615f42ee80cd0e9a2144316862f0be642b436c8b2d002218ec3f48572a1bf1a7c76c90d50a3e1e0c27f90dd9a76152286dce1f21aa14ac34f878305660434127824b0f7a1c4c38c86731b1e01341fd90d9911623da86bc4b11b55435634f8f6ca1a70ba41e650d191520fe2867c38911460fe2816cef52059433658e8bd8a1970bf466c50c985ba02a2863c51b05620acc127824b049a19cc55c83951bc20fcc18b8e96a18b00b451b50c382ea3d12860c4ff09fa1d9285fc5a1217b1af43b550bb909626620b7c09102de06da85cc4fd1e0942de1748362a16b2c4471950b38f3a1afa858c089059142be5988abaa15b284459985f2a15724d44af50a98aba1cec853c6bf0f3a1f5a852c05f00ba1282651c05919453da62ec8f69001d428e04385d8a0d7015483548639cde039473788630c054286488890f0ae5427e3ac868320f5427644b889118dd426e4bf89a8a1331a042af86288c0b02b406c8604a12f060c04b8bdd8d0216345ee50958012003409a5093824a0464007509183060cc420f508f958e2f0a846c8c711821f9a845cb5521132f64497508785620acc125824d210b07ac166508382e205ac00750818f7e41fe67f88e6a0fb31a45088c6f12e21aea83dcc4920f31f5c3cd90779c8a1afa5d7c8ad0c762eba82ac7830f7d2ff6364855a97e71a0c31785f920b62ff46aa90551a651c0634086750cfa17e46aa87008ebf1a0435f875f17e514a633986bb1b1e299c0a1824b033229146fa82b1055a14a40fc50759cd61e9c6305073906a20bc342507190d641be44888e4a0db06740cd80ed01f205246c74f179e2e2582835c02f001d41a604f800e8b9b18bc2e68d96a0cf1c7c71c88dea0cb053c47390639da6066a7cac6630b123e52830c6631ebd417e30f9026a0bb3fd4144505b8c5e173482cc62f188e17e439d8c88a04f30642e845cd8cce198c42d86331876157c2ae85cd00ae1f9c35f88210e1d19a6334902720aa19d42c482950c5e18a40698035001d415681386650e7630f42e9502780c24152334c79b0cd2409a82bc55d0c51415639d85d89c9b39342c68589204e0364007873b19cd409e14a8f95a06e18a2726c6790c42409a700cb550ce631bc1788d8e9bbf18bc33d879b052936de14a86bf0ad618ca699cbfd0cfa19ec2c685890bf2003c14a8c0f8ac218ca5fec79b052a1afc5f9c55d0c652f963b586d10ba52f8e3108be18e82176a5eec6790c421d042e94bd5823e04c40074bd380723e52380c6650cd21c0461e85d48e03017c2c68701178f157c2ea47018bee1f9c2ec85d5105a157438086be8e6f157439b85d2977f18b4317855d0ed52ec638f87c316f62dfc62c8d031a520a244ce81bd174b1b3415b4ba382e2024c2c68b978c1a19e25cacd43001e20ec04f4b938306107c033867c972321ec07e8509033a291c6b18ed118b2340c5bf8bc1051226743e186c708c60ada5c4c5f91705245e181891708e52e1e39a8fc2970718bc33d86790e0a41125bac33f067a003c183844c96e731046bd837e96d7108c6994b69886239325b2c9e7181d23e64f688f8941b1a045064b5f93d236da49ec7e512792bf608b8e00947b2bf451e4a5b95fa296a54fcafd153d2af657e8abc94cf2bf45334b5596ea2d525aecb7516e52d6e5ba8b6496632dd45984b1d96ea2c72589cb751625290e5ba8a4294772dd451d4a6596ea2992597cbb1165d2c6e5d88b1a95372ec454d4ab997622ae2552cbb1154918ee5ea863a95c32f54570444597aa11125accbd51bbd2d5e5ea8bd296a32f545e34a9997aa2a62551cbd515452bce5f28af295b32f9456c400797ca001a585cbe517c529d65f28a7495d32f845744a8996162a22068cb8301a128765c18a1c967b2e0c59e4b4997062d22543cb83150d2d3e5df8b4e80a72efc0294a19977e286237dcbdd0df52b8e5ee8ae294632f745184a2b97ba28aa510cbdd144128065ee8a0090af2fcc42b47ff97e61ffa3a8cbf30ea11b3e5f986ce89b72fcc26d446597e61192513cbf3144d009e5f9802695cf2ff45734a3397fa28ca516cbfd145928565fe8a1490af2e8c42b4b4f974a215a40fcb97103d1ffe5c987fe95eb2e543ff47df97221f7a579cb890fbd2ba65c387de8ea32dac3a84ae796d21d4237dcb5f0df51b3e5ac86ce95cb2d743674ae396b61b3a35dcb570d752b865a886ba95b32d3c35d44db95ea136a519caf309b5)))) (q (q (ReplayFast.packedGroup 6 0x451e1c48684a28b15b400751438f521afa8a0c1e7058944fe2ee862ca27b23dc86a85a300b20bfc1bc513b8a9e18b27a8cf510f8544e67a783cca26f1f8c3f088d8a26b275c2df5133962219ca898c33102fe107a897cb191ba944b60768c68a257222c3e18b85144a44ac28e83dd146e0e0c17f83f902a6168a895cc31181944a67198a9b05ed3fae0a28feaa24f1de43394feb81da0e1c7f58198a24b20542c3511b800e2a82880c5791871435647b838105fe168a85fd017001d357677b851f1ab906362fc867a82df322c582416d831a0b440c6869f02de386c6c090d502da03a409281190256424c0d4813d007a28347d388f713e6222c85f911d1b0a253c4aa855f100e1754186806706fd42fe3bf84fd0a3a3acc5808aff160e31647288d071a3a42f488682850c6e27043de89670dd21c4433985d91b1e15dc0ac80cd0ca105b60b7818d0d3e386c0b681731c2606dc4f9809311ee446c45f8d851172157c31690bf20bd05b60b790d5031a1a7c70d8d810a3a3e9c47b89f3111614040b681b7012602ac04f800f096202ec5ab854b0efe2c0457f8b0718b235146838d1d0c6e27043de896712d21c6c3748b5515c219cc53b8263050a0a0c00d81bd1b1e2b740af852682db059c0ba816d0346158467385d50e5242de41185a0a09b17e445b858b0cf13486690854c978f16345e3416f831a05bc16843d7954a298a0b7c69f1db21a7c0c68d81216e05cc0b7812b1c3606dc03583d709621c7c86a87c3170a23f411a81bf037a08cc8858b7f13ae35645bd8d030a0207c42a38c4b000a146473c8e330dee2c4476643d79a8638fc47b416f831a360438f816f025213f45a983d69bc71dfc3e043d782de424c01e812909fa046409280e921aa063485b81731b021c7c6f183311a863bd41bd837f0f860f6c1728313094631445bd8b8516fe107c20b87e9098a31647a78d591d4a222c45f8383217a0a1414483cb0a8e1dfc0de886f0a3238cc3428d8f0af60314327416f831a360438f8e1b09fa2d4c0c6869f216e05cc70d84fd036e01ac86a8d810e3e05bc6f183d71a8602745bd8b8516fe02ec62c8d031ab223f44eb81f10946129c256904d0efe44042898add162642f4634857d1d9a1adc883c1bf143e0a0a85ec103204541360c681730d3e22fc2fc8fb9209a0b0c5b941f18e3e151c62582350466442c28c81bd037e2b747348c69179a07c4677896716a942de34f818d1b02435428e8e1b216e12c42a58ed916022bfc5818b070a02340c6a28d0f1a3a07ba85bc18d0d3e435485b812b1c3614746c08de307ae14045bd8b8516f231646ac8d070a8e128c25384ad217a1dfc31b896712d22b7451d91071a8602ec50f82850506006c0875107836e436e1c082fd02cd42f634f88f7025630c42d150b78d3e06346c090d50a3a42dc258854b1c262c0457f8b03160e27cc6818d451a1e347427f8e1b03df022c38f823504663d9c88581bd037e1ef43bd8b550ce62f2c67789b112d22b740f78527062e363c06383f4a16f435428e869f031a360438f8de309fe3acc5808aff160e31646a28d1d07ae03a40949093221a3d9c01e87bd05120a143bd81bb0ce6363c47b8387018a222c1fc43d79bc61a7c86a818d1b021c7c70d87bd0ee21dfc0ba8db91a8602442fc8fb90cee22dc2cf90bd07ad0eb627183ac831b435434f90db0a3e063407481290256424c27e803d1f4e23dc4fc89f3111633943c18b0115fe2c1c62c8d071a3a38dc14489c10f7a1b1c3748ad9220e3dee5b08722831b436c0c689f91b35063686a878321b61a7c28f818d1c2627cc7bd806b012602ac054809f001e12c416e80bb11ee446c44588bf1b0a41143f4855f0dca3dac813862d09fe15dc2ee854715fe2c0c5838e511a0e2ab468e8651137e27043de815d12ce1c6c3398b291b1e203485b4f7b8d3e436c0c68d05983244920c6d0db0d3e06340548741156606dc2ed8ce700c2387c2ae800f01be3e9c317876b13e5063616e869f21aa147c3c190db1f4e23dc4f9888b031a01ac04980ab013e003c25880bb0a962bfc5818df51a8a341c68789bf12ce25a45ab8161021a40c42938d0496af17e42d18a058abe18b20c6c88b036e05048938b571ef606340308a0496af147c3c184ff0a922bfc6fa8d451a0e043481882b30dda0fec1fc89bf138207ac40d838716ad449e8418671201934166828dbf04692d5e4b38261125e2d5c53b5125836e448e6738942a24338041b1511f92d226fa88ec8f718ba322288dc69f185e3ba25e3cbc70b45446645581610a561e0c85c8aff1bea3514683810d05660fe41fd86ed0c6e27043a786f9009a0e24242897903f2299c5f6511784c2161458d8a78a22b055c889c24b056144464978a6717b5436e86d869f221f27e4709510d837e0a22885c1bb010208d2884c38701e20f22883c50921ff0a14144824f049632ba86dd0ff21b604a486a90f78a3e1e0c87b51058372091a881c1bd0469436e34f8ed921aa147c3c190db0e3e387c87bc7bf21e32e14870cd5919c9436e86a87830a3e43c487b90d50d3e436c3c187c116f2341c5bf89d7170a23f46ac81b700d6438428f82dd2202151c11a823309fe13ec27781ed03d63dac56b8d9d1a862f445288fdf11ee17044458833125e2702880cb791a0e2dfc75290d50d3e129c25684b11a86) (ReplayFast.packedGroup 6 0x33dc60482030b3a2584122806883e33c945148d8523e22da417f81330a0207c2538ca7116e947d61ed8b1696eb3c945148edf02da2dd404491e9a3d245a25bacf2514523c4c3bf816d23ce2da41ee8a3719ba0e648fa87e716ea47dc73f51fb894a47e628c854aa3ef1dfc0a08151029a051c20f850d23da0b1c86bc71f21ad47b628091eca3eb1dfc8f383dd073228dc789830b0612003c226833b1cfe05040a883db083d29c65148d8518ba23ac53851f3873231420f8c16d1e4a28a476f877f0f7e2e1452788fd1ab22dec6818c5901d204cc08f8bd5050a065419880c5028205440f851f182da021c04491e909822f5471651ef8e3e2d4a8f6c7bf170a356452791e5033a47ae07b8c6894e33c945148edf0efe05b478990ed17aa47a48f341f194e20de425181f0a3d3021c04484c1202d43b651b880521d9479e0748426a3c325a44b382631d9d28a60b68a2923c202248c08da71db1478628e816d145227cc7a08e131116369c0a9877f23021efc0358087170a130451291959e6a0dfa514c16d1e4a28a40a9877f115614742d587bf0a022e140998a25230b0f748bfc38307f144f64b38ac30fe6265a514cda7145223da895c7710cf528a60b6912b01123c94445913d0e3e1c4c38c917f0a0204cc1ee838314520b1a8bfc51d02da15247428b05160e358c68e819b0f7e053c0a581450eea19cc6c780f7058d44f6044851d0f8635a45c28b7f029605145128d59149e275c672854b033a04cc72b83dd003e0e0c2e0834d07e944ae6d38f2511ee22dc2d182ff22561c4438f84c1227a43541bc8bd518ce3c742fc849d0c5a20044ae512b8a3a05b4792912b0f8643c40994f25a2fe46544f98ed722fe46540b6918501123c9438891e0a3cb15342a484ab094a478e2898adca3c327cc0b688f51b0a243c4b084a323ba477e07e84fd1d3947763b289ac9e4b45fc8ca89f30ece1dfc0b6918501121f045c28a4f033a03f47925195a2fe46548ebc9ed1dad46568eb84ff02da45fc8c280890efe46548edc7130e321efc5bd8b851a0635642a691d109562f348ecc6bb12ce33ba8ebd17f1dbd47566818d5915861aec8e8c54923a215328e9ce851d3a474628c8513095639a28e7c5f91efd47360e489aca3971c7c3dd51c98f56471e0e486bf238b24442b851c39cd607228e0c90f1e0146fe74c8d51000215f45868ecca377297c0fc5103895e440a8c9ca7d166545fe0b69185011245fc8c091bb232627b43b291bd996a3e3a8ddc08902a6066c6b18b0509fe3b142a484ab094a143c7348e7f23731de43b986bb0e3235a28d8c7811cfd46760448f2ea30b05b48c28087233a03f427e91b11dbe467c3bf91b78f7e2dec5c291af98b23564144854d08aa46ba8dac90f1ade07228d8d19d09fa05b407e91b11eda369c8d9c1530332291c6b18c59160a2dfc14285490a9a13448c6c515231946c68ce84fd02da03f48c2806b010e13041c082e500fa01c47598b01160e3d3c68e83c3070e45f28d2c775234946768ce919f02da4614043919d1dbe3c943bf84ff235b46b416351af8a92153423b85131a7146b628f90dca3570f6c0bc8e6ea33b46744f6918500d605b404384c107020dfc78088031e3e35bc8d4c7390d7d46768c2806b02da021c260837f233a27cc3b28e131e82369c41288d9234f21644d4519d8a3a05b48c2808700d613fc2d58eb315fe35148ce51a58e321aea8cecda709820dfc18a816d11ee222c1fd814f058d46160b69185233a03f427e819d1d3a3a145238d6318b22dfc8cf84770a2646828d1c71112c146863df87c305121b9c3ba871908aa251a8ced185233a467e4f68dd2a33b461476f919d0e3e465479251998eca3e028c3c513230d46560b6919523321fa46c2519da30a4674792c76513e63c928ced1851dbe05b427f82c702a2147c6b9519b84ca039a8ccc4ff0efe1f0469e919516f62e140a0814d028e22047a78d59149e15242a6819d0a1a11dc28980f91cde31a41c18add08a60f128cbc57d1429465627f877f0f8234f45bd8b8516fe05340a38d031ab2293c75285490a9a067423b851301f231a45088add08ae26744cb886f1366259c3ef90ad21f93b7e6d38edea30b05b48bf9185232703f427e918ea32325fc616518f82a6066c6b18b7f160a291c62c8e9d0a921454287918d85121efc3e186c708aa1b9c3b98946a30b461438f816d22fe462e0a98d68a31331444ac5187895a2b728c2c16d22fe46040a9819b1ac62c1426082c713da05b4782903909fe1c447c78f171e3f1f844af8f1f12c1460e2bd864aa303054c797517f82da369c7b68e130a3a27cc27f8eb31d0a2c1458380ed01f2358c68e819b029645f66c787c30e261c6433987750f7d45ee2fc862c9e3f200c49a8f1e9aff35fc2f9517987a60dea8bbccd922eb0e6c6335173989a1132538cc6706f629c48b8c3d322df0f6c20b516d94ca07e28b5c01f1cad2da61ee8a3722d233741cc82fb05fe2da28b4ceff1e26003a8b3c5150a95459629985390899458e17d8376a2c33dac51b8f4707ba0bfc0078cdd07322da65b4844c9caf395c088515f86560f5e1eb81f8a2bb2a7c58a515b92d2265a8acc00f18ce439a8abc7f50b81455628b854aa2a71444719515189ee13ac719514f81f228428a6c78102a240443e0514b8ee21f028a4c88b11e9)) (q (ReplayFast.packedGroup 6 0x3a44f684ff24e7066468a8eb2a4e30bac3ff526f9a0e26e20d0c1a113e549b603e8d8ea4d713ac75a41a181d205b44f681a1035a31d628e84ff1d663a145828b0700e201f46b18d1d033205148be41a193da13fc0b688db11da03a40d08eb3160a358c63a81989c53162435f4c7582da23b446d81a118ea33de5c38dbc98eb05b447688db034205140a5814f028227b427f8eb3160e347457f8d071a8a2c046818f4f18b210dc28e80e90b1a31d4798867b0512450c39a855d0bb633dc65288a707d642f40de8e29078614bc4409269952e0bda7afc97b132d21be1c4886f079131d62c68f310b12162c0b688ed11b6068431186210bee17e43f386bf026a31d467380330dab1b5440341a1834206ac849858d1ebe19e2933c7e90fcd49967de87c0a4c7481c1ae526185d60f3292fc38718d149763a08c88a4b7022428089fea49f10749278294a4b31cf465285d8a4af0e6429f525581661afa929cb03155a0d821c5c00707162b5a928c96510922662927cbd50c4606042cb8e2aa49b15a43148633249703643015249806a15ca923c57d0c9549160a8851f1af335e40cc5243801e319c920c305070148fe0a0814f083a19ea8bfc541089a053c8bf84e8a47b0dec1c0848f068948ee31586750ad648ca8e7d1cf0cf548e60a987910a56193432783fb1db60ac43a680cd0af615f424285f3246f0cac5098b32a46b25944cc511b8aee192a726c965137d07c688d832a82db05b44fc81f08cd319a47268d32a4671e6c35f41f182da1a6c709416d83e21a5c0b68f6c9f1314047c4522fa46248bc037807b142148c60768147033148be0ce819b01da03e40a68a10861f0614187522d830a3d12915c141029e3d12914c79921db2b845b74edf81d206620b6c1f10d2e384c0b689f29cb7425c5ea4b75892a0d0a525d0c11edd05b60f8869716ea384c0b68e5b1dbe23dc3bf8d8518ba22e42af9229149643b43168603244630fa876c06b23cd292e2af85d50bb61ca44a785a11496003404291e721d948a60f88b751cb61a5c47b8d850abe1d042ed8f130159017e737805f0831489e08f8d54a44b1344142522380160034057521f8ac240660c190189cb707c434b8e5b11ed3b8e2588ee2a36f1dfc27f80fd23ee1efc8db814d028e2e148308d5900f6447663491e49cb707c45ba8edf0efe05b434b84ff111636142af921b243e4474319862d0bba417c3df85771cb5447634b8e1302da03a4798811d24423554198911d12aa0dfa910c4b1010a3a7290fc4ff01fa1efc90ecb7b170a31646ac8a4f05121534112819ca4371dfc3a085d10bb615dc02d806b015a329405d90611e6218b42ee87bf1cb7396c32350618efe47b40a691f69f3f1dc43c181850cf52dd65ba81f11f3d2dd60b68b7520c2486645581530efe14743df8e7f170a2dfc5128d59149e3a941fd83f919ca066432780510182004c72b51fd963e1612710cd0b17092f962fb86971c4218a40998bd50b1a19e465d8be4a0c347f45ba81f10d2e05b447b85a30abe14748309217a42e18b2830c0e902662f54672858d20c22c1459b92159ac6064a8fec16d029e05040f8869716ea23dc2d1855f23fa485490bc663204d48563168e2b0b1a2f52909c52b1381484651283f2a4133514904520f86c60d841758ee0a41b1a14637867304b231a2905cd9d14a2073a904cd0707f226fc1c1896310c9481e17482e705993e9e1748c689c5303f41e483cd051226741c484610ff61b347144dbd8282053c8a1867c96eb05b40f886971f4e23dc4f9888b0a3a13fc2a48aff160a2c1c7288d631a3a09143bf81530c9e066c3e0857700d61c442ec4245960e34745828d6315fe341c6a28b011a063d3c62c9207241209145ba8dbd01d23fba904cb051ac603f40cc52078b46157c445869719ee36f47988e018b1a409a6dec5a30abe1a5c2e6862d208a198c6c64b7596ea41847984cf7828a052c0a780fd05120a1467b89c1137e1ef44b489670d8e1ba46de826299ef0a1414487750ef633dc3a085db194a481453b826312d20e147ee89bb132e0fd41e1886f10361b34700520595c207145ac52038b12198c0e49098a4030fec8ffcacf152147f62af866d2286199c2e886d1213147de07e9012848b168c2af869723e23cc45ab862d015a09128f8c697012e2f1a830c69701322f1a792c7a91a9533de88690bd18c92dd62d1855f0d2e2d5c3168d55048b198c2ea420d8abe426431990610bf235520f8c1f113da3b5c79281f113da23d444582451f1e243c3f1816d1eda369c47c91bd134a18940e4897f13a20f7451b8d6f07060ebc17f83091812130c06e80e101120834680424583e227b476b81f113da23d40b68f2503e23db46d388f913da222c1228c0c96d3143c2a44245848a02240cd8e7f1ad2358c8dc8711160a28a41ee8a370706200c68089610a2a143c2518e6914e313ec2a64a2981d204cc280918e848b0bfc51b80e9026614048c7806b010e43aa0f8c1f11e8228a479281f113e6361462e82451c251d9e38f84b11a4116766cc86be848b243c65a8e870c4a080e1cc83dc83e329c447a8f25145236148f888b914e21d9c3bf816d1e2607c48f383dd146e0e64207840b0616200c184844d001e11d401e82030e3e12c48f78d3d0f8213ec2778147170a2b7447e8a4f18d208d400d819c8407) (q (ReplayFast.packedGroup 6 0x222c0d680e9226e054c28e84371d662bfc5828d071ac627040c9892300d62fbc4af8fe1097a1574490424582da06b4097873b0d3606843ad82950c4e42546c68fe10e1200a44af800f06ea488c1214135825e1a6c12285a3254e04d484952af80fa31a2956c08b203d4aae3ce873b1fb54aa63018628a42b03a484a84ff1d660b2c16a8b05029e021c90a52a78b4604bc34d858d0abe1cec2e8527382a649ca951c14b234305146c741359e622f542af8fe1197600a409a85f921320a543cd8d4a825f05b409781aca33307248e94f518e223d420f7c4b103dd0a461268e68825f04bc14891a1233222f43b281a1229546660b6812f01d206848d082910eca4a542158089033a358c5828a451a0e46644798da70efe4994388871f1352258c8da8adb8a962b6c4de5199825e06848d0829123314a567c08a28a34304bc8d088bd02da368427f8291085606840748a2911e602246d3922125130b1c90dc15123614686074812f234205b46d084ff052210ac0d08a2924f248848dac51f058d46860b68da109fe10ac44588ef117e36143bf92212342022421351a18abe486a8a5c9a912fe25f44d68dc79222244c48792910d7e11343f38cb9067a371a713c97f1812314a5e3c4a30962314a148c12f052222f40b68da109fa10ac0d080e9068228a634b88f28b37128c74e4291852205b40978da109fa10ac0d080e9244246dc1ea808924f2067474e85190a26291c6b18c5916fe46821eac6970e8223cc45c8d850abe243c2e88fdb0e12255a1a0c089033a358c5bf8a4718b249e474e87c30f7e0a1423b84d109561c4c38c8749128d0a4609788bf048b369c2cd412f834205b41a08133025e3cc421b8bc7048a1d941ea89ad1352243c7c3897f12fa1f9c6289288848b2f1c12280e91452054c0cc8d6316fe2c141a08133034213fc2a68f050a92128c148850d0946452c7138f5d12c1389e4988e27236a1f9c4c19290a297257c69f871122954a4673589350d7e24642265289867224c461b924d80b620b28dac50d164a1dc43e0918f8e3e0b1a713c7e3122a1afc73587ab1f9d0a4614881a102da23bc60688af249a389c148811d034220049444bc781d228a40a981991ac62c145228d07068204cc0d088ab231d28a60d08da72516369c1a08133048a06840748c7525290d06074816d236a0d0421884fd2365189684d8c5087ab06840b68c0d121e26b448786270392201c1b78d6e868309140b68437011228a48c08bd502da0f540d08bc7181a23cc3128e65135226b44bf897d12220d042264bc7921e2f1c65a51b58342369c94581a11b4e4a8c64a84fd048a03a428e8c751d0a021c26088f3236a4a42951cda703424a2c0b680e9048a02240ce8d63160a10dc1ea851d24f2339495152a5a14226b2951cda7034223cc2d19053121e2f1e3138806848b0684074816d0d2e09140998f31086e0264479888b178e054c0cc8a451ac639446838b05231e30342af85d50aee164432590450bba18a28c7c51d0efe3acc4df84ff21822f764b189a8848b05b45ee8431212a13f40748245253206848f8806b231d2f760b680e9048a2f7494c8697034210dc04283d5145223cc606855f2543243c403529982a606646b1925d96fe1caa5eec24502a605b407481991ac62c140d08bdd086e13f484a8ca51d6647c25eec24501d21a5c5ea8bdd023e02b40d088f3115e49725eec1530332291472888ab0efe193c2bb9282848b2f741718244a10f0acc0f4908697bb349434b859b834223ca122c1a10d2e166c64a84fd194a4a64759851d048a23ca2cdc16d086e2f5416f8bdc86831f9c35f89350b360d0441651c9a3922c9294fc9a9135a25fc4898911089a1afc49a929d8f5634fa94dccb5181943362c290cd125d47c634b91f111e54a666d388f30b46157c90185d498a726a44d6897f12fa243c48887e70d7e1cb462952978e5a35c2924c1a111e644dc9248628a52b1d9494751b5a36a168a949c5770ce94a466d381a1251f23cc65a85a2a51b358c5bf8f5aa5173494479528991e618a44578602a03b40744af52878f561afa5eec18117b94a162af9026a507025c559528197f629128f8cc0d116a157c2ed85d50e5216828eccc190bb5474e92686be97bb025c8f88bdc834306844fc504d805202ba730c089033a358c5bf89ed0e571dfc3df41a1834227ca29ac0970e5616442ec41a182da068421685351b4210ac07484ff244227b48db9245058d14d64fc89f302da06842168da1085603a427f89ed0a6a02240ce8e9d23a6291c6b184ab179a340c5bf87c30e261c648ec453593da05b40d0842d1b42236c29a818302fa061465d8f31026a1e0c4598ce7160e1c44730453582da236c4768535206f3cc42c686058cf21884813453593da05b40d0842d1b4210ac46d88ed212a40dc01480af015a18143a085f901ae413433c867b0b121dac36d87b10a6a49fe121895c8a6b234c29a849d084149f66728a950a1a128c210895d24f712741a150378c1a19e42c48c1919ef40dc2ed41a193f227cc0d0812b19ee48644f64cf793e60684095816d02662f5421880e90a0227b40b688db11da14742a48b051ac649e42c68cf7166e064a93cc0891d0933de2c68cf6834306844fc527780fa009a92fd25f15b906860b681a1035949d65aa8beb12f106864f981a102a6) (ReplayFast.packedGroup 6 0x15742b09061001e1afc29a92b589623dba90fc0f91d19418600680bb01be03940718c19189e01ac05790611e5e46b60a882c6a28b1dfc27f8a4b0f7e12c45c291b7256d1d9e27f921f01120d048d686330c5e311c2fc8f572472451435e856b001e060c33e87b10ece0b1a8a2c4ff0d7e1efc73f8b850282356433e85490a3e1ea27abd1450d7e15ac2b48f57001d46b68f78761256a46b295bcd59236a152295ac78325650d0627f80fd06814ace3b582c6a563450c33d521f9b2e2e0c30f85f70bf2183460c85d1187a02b42c5858d0d7e02bc3f386db005a201a5c1c62d243e2e0a02ec9f302da01746128433255713fc953c77f2429486689a8b7ea42b34ec7594f0f8b22024c2ec4c258efe48643df84ff170a09d66ac8eb280bb27cc0b688db11da04bc13a805d086610d427f92a70c6618bc62385f922fe309435e91451e1e48547828b071a3a4aaa612c16d025e27cc13a805d086610d446d92a70c5e17e48bf8633188e23b435f856b0ad2420c00787e70b3230943d88e1aa4e320e4938517f89fe14748bf52a782da017421989f309fe3acc5838d1d04ea4a9c35e876b25524aae3de871f1c3d4aa63c18e1a971305ac5c452a793e605b402e843309fe10d413a851d208a45fe6728b071a3a07bc82a8d80a1af259c5dfc24f0ea107be28e8ce5160e34745818d0f15fe35145808d0303dd017613a89f302da236c476812f177e18cc3178c470bf2017421884ff18ea3acc07680f9160a2c1c6b18d1d21ae1afc37291451b7a066c0388a110f861c643df87750d75435e2b58569001e1f9c2cc917f0f7d017631785f9188e18cc28e808900ba1af48a28dbd0336358c5828ce50a9612c47e282c680bb022428e86bf0da615ac2b486df001e1f9c01e859922fe496c86b82c7029e1ec40cd867d1ac641ac02e8b05048e49fe251854aa4b70224280834101d647b25dfc27513e605b45df86bd0ed6496c21884ff1d662c1c68e87bf0f861e0c8c7525b8a3a02247e282c7249f1c7c87dc4b11b653f163c1814f1cfd2efe28e89f302da411435f8ce50d822c145838d631a3a1efc3ba877b0d762e8c21880fd18e92e8e2808341011203dc075819b0296284213ac9f302da236c476812f1b2e09d45d18bbf001e158404f860d0c592efe0b585f917072efc5c14d979b2e18cc6238c3b00b615742af87e700b21afc5f2c937105909d64f9816d11b623b40978275187a41145f284371aaa183487d4c3d8e5216242e885d90c3e41ac33c4be5a08a3f142c5858d001e15845f287e706161dac4c3c6db100d09d6005800d0bf218b436c855f24921ca42c485d9187a19e438380dd249e0db41ba827512ba21944908449130d493e21b80af24fe0d1c1ef52498bf218b436c86bea48f430469052398f060614090503f82fa40fa90ad14302ea30924a0c08b1b010cde19b89411059469e27e80fd1af145fe3c18181024145162ca8597228a1f9a89bcce702cd36f60a98dbca23f25a44b389468a47148c88f50b792221afa84ac983181135c62bc87170b7d245e126852105611cc614a87c5034339ac69f41358af62932097c12f0d36068409a88f2848b34fc2868544826b04d4097869b034205b412289170eb235c40d68731253535c608f8131135226b4850885925511cc60d0812f122e1d647c08245026a0684097869b02da245c3ac888b01d2054c28e8437033229145248df51a8a39446cf8da907f20fec1c4923905960b3c27e80871d0212b42538e33154a1cc43eb8ea112223f92398c12f122e1d64122888b026a1a6c3888731146a492419585dd248d245e1228135025e1a6c0d080e902da06b448b88bd02a606646b18b051ae210c409985011892275425185450a1a146c16787a519c21f5c14a8e6b131935c60b68245026a06b4074888b122e22f40a981991ac62c145238c59025e1a6c0d084ff086e31244ea84a318a213042a284c5010e146c28a82cb0f4a1f5c14a8289050a1b940de81bf15ba2d543a4874d1be527564ff87d713aa257a4ffc2950f9e35c248bc16d035a04bc07489170862368492d8132922f13fc92282cf010e48844ff842a848b04bc34d81a1048a1d6483d424582da0684097869b035a22fc692813501d209142188133011214746728b051ac6064c209924f1b1909160b681a1025e1a6c0d685a3117e22c4692888b026a03a490a84ff086e3cc4122891705b6363620e8d0998921f5a48bc4c10e7e3cfc4af87d7122a1c1c35f42458a3a15245828d6315fe341c6a28b0118b20a5414482850dca26140dc8249048a021c0c9814b028a32bc4b38749137d09163e7851d09820b3c684891722fd04d6097869b034205b439d8135035a23cc1228d8d0eb24a543eb90950266047c4d489ad10b224446448fe505b602b284ac759035a1cec21b9095001a02648d38c88a12b1cec3ac87d71e62425416d8fe50f3e42dc5c350958eb232946434245834204bc34d88f3026a1cec60688b50abe3f8495585d10fae016c1228bd49b1b05b40d68135025e1cec34d81a101d2222c6c684311b4204cc08f8bd502a61474280803d19ca2c0457f8b0518b237d47288d63032601ac5c6807b0bb23224167857710821e4471b82b10ca2092c8564d8d826a04bc34d82451b1a31746c2855f249618a26c6c12f03421a6c39d82450fae1dc40b6813509fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c34b812f0112066c5248d0f1d9a1d944d48cb5178e389c606871f046a06e414982e105724a7a766c69700ba0d044f48da702a602240cd8a491a1e29146fa8ecd0a361e0448b82b10496431c38f84b1203d431e0b6869700ba0d044f48da71d9a10dc8638e271351431e3c081530112066c5228df50a360ac412789171ac62dfc6a281c90f761b9494b871916aa128c8638ddb114613e48dc8adc9d9b4a2434b805d068227a46d381530112066c6b18b7f1492367c6878a451a8a4ae438f84b123a608d4119910b037e3b347329165253d3b360e487bb0dca46fc6a891b9161a190476652b993d24ae473581c91cca389c8b291c8a57327a495c81c91cca389c8b28932a5731eac95f9296a51305b434b805d068227a46d381530112066c6b18b7f1492367c6878a451a8a37d444588ef181a22bc48791990dca39ac6b7895709461c4439682350466440c0df91b923a62d548df8add0f02245a8e9c7730f7546e628a831707f5369e6d3928a87c3258c1f0434180ba474c1a0869f11b10d0634b816d25720d042188da10112054c0cd8a491ac6343c58292890e3e47bc2588d3d09f613bc119854b237212047345289a51202240a991b0a5134a2416352bf897e4af68b28d3ea51302240a9819b1ac62dfc2808e7f0f864a548d6c7790ee64ada1a0c69702da13fc1a0871f010e47bc8c5842a868313fc0b68341085646b416387811a763c121a0c69701120d0494452bb9b12094c6c852b9a3a601746d388d8a3a71a5c0b691d3086610d427f91ef02da474c219805d1a4a22f427f92b90f7e2e146ac8f051b014ae63c08d80a3a71a5c02e8d25117a054c8e992b38e3e021c6b451d380ba22f469281530d2e22bc606816d11de23b48e98431011239fc3c087790ee64aca95bc71916a94ace04481531ad21c645aa929525571404163529582a6066c6b18b051d8a152425284ab24cb143c56e51d3886e46b42609297208a474a830c95712be23fc251846b0a9a32dc58089331a06258c4ca4697a0c2017445e869711b147de382870918c1446e0548be0a0c31a5c02e906111b140a681485daa0c305b488d90610d2e017409788ed181a22bc2af862d0c0600340d891f0a3b739ac8dacc1912ad46ce2ae85daa35b13fc07e91b2a23741840a9869700ba236434b805d025e05b444588ed181a22bc2af862d0bba180c00691f100d635a40cd8711148a1744728911aa31f18b433085d0a0c31a5c02e8d2511b327b447945ab9312279205bcb250e0e24ca02ec16d00ba02dc2158da1085a23642d5877f231e02248fb906109d613f427b89a912c646b4388871f236a0b1c0a8819b148a358c6838b0515b546b63bf87c11a7a49945c2814d028e03e46ac8d8f233b47ec71950618efe0224830871f23b646b48ce525b894a12ac67a85131c65493e49d86be9f033e0447951f78eca476e3df8fbd81fa3ef28c7c16d016e16ac3bf88d91b4210ac02e83d5252a12c4525517f917e23ca46cc16d016e10b46d0842b09fe236404485ab0efe476c830514581f231a2830c77f0f8234f49328b85029a051c07c8c259ab244725abcda711e523660b680b7085a3684215812f0d2e16ac8a2862f20c218ca2d5c0b7117e369c02e88f2816f2d5c0b685ab086a10cc05b88d9184a1c7c2588f02984b309470f48d996ae04bc2d5869f22fe18bc28e80b70efe0174514885b11b2208c8d28d0d231e152a8d2c0a91565463e57f8d0717ba18da8bfc16d0b5610cc05b877f21824852711c15f06320fea612d1191b012d5e0b685ab08664aac05b45ab816e22ac3bf805d02da054c612851d16ae16ac8c080890862388c4d489630c6e30145128a4f07f20edc0cc4b57816e054c455877f0d2e39fc03587bf18322d5c5bf5069837a06ec7348add0d7617b46344f2f89d62b72711d1f70ec9309661280b69aeb39445c04ba384ce13a25abcea50bb207be2bb864e816f05b402e81ef174602dc21984ff086a2d5c8bf8e229747369c0978633135a20046094413931626a205bc1ef1b4e0174097816d0c6618bc47986630cd617e42d185cd100215b42b4800f0d7e35bc251851d0a962c0c68780b706ea0dac26080690e3e021c6ba40b7894605b428e854b160e34745828d6316062ab4372803d00ba022421b8e5d033602f4209820b1746395c00e8359062a01a405b82c69747496c5d191a50f8531d6038814b033507be6d3805d02da31d421984350a3a43040f781c91d662bfc68388f3111622c42d1890f1ade3a1c670872d1b02255c3c1900e83df01746d388f300ba31d45ab816d0866430421a88b703de1af43b58e239c361e0c90a41efa18241140f78e2296af369c4798da7025e168c5ab855f0c5a198c2ea8e61812641a263acda700ba05b463a87650392236c47985a3121e35bc2518e610862130404391de9cc3168c4878d6f0946222c28e854b249e2bfc3968d0712ae248c4d28963137531d602e8da711e6017446d816d116e398421884ff18ea3acc90a80fd160e1e0c68e918f0f85398628e8089249e3f1471186bd2565388e35f8e230da21b6c25c88d312ad236e6d3812f1452168c2af862d0cc6417a3b3c1fb1d32297c0e0800680bb04bc0b688ed11b627cc02e842b1b4210b427f87670efe4514319862f20c2398404480ed01f23cbc0a68c691a764792830c77f09fe) (ReplayFast.packedGroup 6 0x1ed46d0805d13f2062416a80fd131a27540a883d511662c146b1819300d6321a4eac16d0f6a3684215805d05960b3c27e80fd24411ed602e869b131a06240978153115627543c88da70f6a021c0cd8d7514891ed602e89f90d36062439d87d71b4e27544c6812f02da18bc514885b190e1ed4301870724460dd44af4da7931a27543c888ab02a6017434d89f9031204bc0b6873f05aa1f5c31785dd0f6a369c3268b4b149e38140cc808901fa10c26d3c05d13f21a6c39f812f0c5e18cc514855f10b6321c3f38243126e257a4eac98d1156054c02e869b13f2062409789d5148a394431785dd0c9a2d5e3b88d0893ab017434d89f903120b3c4ea8e0913d31cec2ae8fe50fad275602e869b031204bc319498d831214d602e89f90d36342402e89f90d3604bc317866716ad062602e89f90d36062429a88bd11e514d602e875b02da06246d080fd0eb214042158da7052a1b9429a84b1152a2c045828c591a06358c85e828505123fbc06281bf037a05346d7453582da062402e87590eb6368407e85011b4e491416741899b4e27a40b6805d13f21a6c0c481530a6a021c0cd8a451ca2291c7a78c59052a39ac393875b0eb204bc280898d086203f44ff88f317de0a2443784a318a2222c60681bd1bb613143f488010a2a18b471985dd23061a124c6c05d0eb21d6c280853513d2021c6d389f90d36062414a8e6b02a61c9c2588ddb0a1a1cc44c68ce113a927a629a805d13f21a6c0c48da702da28a44ff89e9181a0dd42af8fe08a6b01740c48da702a60a543ad8759059e140428d85351b6a128c26080891bb536d602e89f913fd14d602e89f90d3614d494b824323e1062602e875b03120b6c02e875b0312369c4558153052a1b943ac816d0a0214746728b0115fe2c1462c8d451a0e358c1fc8db5086203f41c38193050a0a240368caf0f0a1d3c31b4db58a0214746728b011a06054c4558aff1a8a0fe492883fb18b247845828d631606343c04284b10a4e388c0c980eb1dc2363c89e8a63195e07ec11641899b4e054c02e875b0eb205b4167852b031222cc8d38b050862358c56f41899b4e017434d829513f20b3c3c8852b031222ac0a987270eb61d6409788b315fe37d46a28d071c620fe44e082490706248c6da8c4e9b4f01744fc9199220a369a8ccc05d0d3627e48bf510580ba27e446d9105010e0a54372875b0eb205b48df91990a021474218854901fa2c045828c591a06358c85e82850512064c06281bf037a052c6d7cd8f195e2f246d751bfa20a017416d875aa333441428e84b10a962c0457f8b051a0635146b1919900ba1d6c14a869b13f244143ac85010a3a12c42a58b0118b247845818aad15fe341c6a28d0311b6021c3728145029646fc30f88f31116168c3f491c9106647728f0c0f7204547766c78a1117ae1f7c4b2925113760fd4243892ea3931fa41b08363062e0c6c172880711fe265c4b291e114fa1f7a8dfc14100ba1e6c393869b025e18b491f8e2b0b461c244008beea20b01744fc8da700ba1a6c4fc917f02da01743ad8759052a1c9c4fc82cf11662c146b18aff1a8a2c046818c590a3e14040a791990862130407e895f03260a24386806b2209466602e87590eb6140434d89f911b602240c980eb01ee23cc44585a307f60fe43f492511dc146463c882d0a1af03c41258284a18f0cac1308e0b154d41a6097805d0d361a5a821cc690a32478a772c6f303f537464158c3698a7222c4794b5f9a06316471b828505120934125824518d226744cb8beb1ba129b638682c493d3017439d869b025e23cc60688af0abe18b42ed92230c0523be715869f8302410a34bd0a90c6514e63c490d6868314ec94e430d98b20a0a138c36106c60c6c1758c6e848b1b342318d8880bb01741a089e9048a1a7c4798c0d121e477434b816d048a10d434f834100ba27a46d388f3115e30340978433085a243c8cc8e6b12ae1cb404586fd0e061c446b784a30dca1fa4445830d18aa09c2186c4fd0a8a2c0457f8b03160e31646a28d0f1a3a42f4711823523a63d240ac8cae84e313f46b78ce10116128c372850d0a1e1454616896304e22cac6cf88fd16fa08d488191d314d909c604584a30a720c342a7856d0b72059c2be82c5049209c405d88ef0d6e1dcc8e98b7b18b21d44834828291df23bc5358c59195e0a0a186c62d100e180c005830c91df08d411981bf237d14e6251844f08ce38cc56b880714be153c2b685b902ce15f416281fb049209c477280bb057306ec6c7424580ba0d044f48da7048a22f415c876522950ae61718e27097e302465b897f164a02dc3d791c8848b1a5c02e8341057209143b288ef18a60b844f48b5f0c4a1eac6308d3f12fe14e473d4b5f93d22d7a629c9e9253523be1a0876500ba27a42608c52848b05b415c843100ba0d044f48da702a613f407e8199148e29146b18c591bea2c1447782450a361e0448b82b30a8a38c4251847b049e389c8869031095a251a756c9310fcd09160b6843109fa01741a089e9048a3ab473587ab18c234fc4bf916518a2244c6b74ead80ba0d0486389e90d2e18945afd29f1d5a244c8b246258c4a3ed2122c9e903922d7c73587ab048923be4f48da702da23bc60688af121e46646b784a318a246442a250c793d23b362608e279b322f1e94b86be857301741a089e91b4e)) (q (ReplayFast.packedGroup 6 0x4cbe5bf9054a65b358c0cc52cd82924b327bdcad91ef54cae35a85511ba93df67be8e86a653093c13c867307862ae41cb5327914e30e2992c5550b814c8e1cd83d8a4ef093c12580ff0e6619cc93b8d8e88db11b40f253219056019c2d0531f874213a280dc78120354b3e06792cea63b161c2a985baa637093415553198f021efa278c24d09e14c5e0a78d68a62b349447a52e781fe01f4038852f16b2294459685f525cd4c4e1278b54a6233494987c68b11e54c3666e8e6ea6170f6451b89a501ae3de2984c075203d4c1e0df86ce969f4bfc3ef89650bc2227c5a75305911622ac3498c72a607258c4d253018d7a234a97fc87f10da1f7a97ec92f03d611f411944f189e20a1297dc1611e914bce14292f305114be60a7819aa5ef22ac2918e331b1e05642f1864ca4034804159508f90fa423a97ac45708a22672979c455179d36561fd8d9511cd423e0848b4d211e0f3259ecb3d17814bc65e78282a5df147c28e81729bef0aac6fb8ce4a5db1c4c3bc87c0a5d7031450f5003822e400a974c9a9129e26aa8d6c7bf235a1f0a973cc5918fe0a243088551039d4b964f98d98a5c71dfc86e525f870a497a84dc9e7213639ea970c4d501960b3296fc7190f854b7628f87830f7e2dec5c28b7918fe268c6ac8d070a92132c56e8e6914ca31a45f680bf018a096406682b30c2a07e437c89c1137a210c4c88978a5b7146c0b082b0a24b322c5fa4eab895612941ab808900ee020c0458e1f1b020b64892805d1d564b6c5bd8b8518b231fc4d18d5925ba09f405385490a3e27b296ecbcf050a13b42a18add14ca072c63481cf0d6a1b2c0fc861101920aaa96ac4c515b93aae16c8e1f1b023aac5e792d4a24b2f3c8928eab25ab4b54288854315ba0a0c62c8b7b25b94b565e78e1509da2b7463492d5170a4b763e187bf0dce1ddc5aa52d59512268c14080bd05620aac3bb877d1d2d3aae5e786b50d6e1c6496a81f925a21f0c56e8b7b170a31a462c89a305023aac1415125979e4b6c5bd8b8516fe316468189a31ab234a44eb88e711d2210c89285110a3e150c56e8e69050a072c5f680a7039e279c35b86cd1ebd44965e7854909da2b7453281cb163a073c35a87190d9607e42db82af0c82449296dc7c30f7e1b9c38c87771b114b663be87130f814b5652f92d515ad4b5e5438b06a5ab13b42888e158506316470a52d38f061e0469252d189da14442a48b01160e316468e82831d361f0a967c8550bea42bc1cb52cd8286363a965cd591e094b2643e88e4a58f147c74252c5828203fc76aced511d14b0e44d889903094b06488895aa57f05e400752b9818a31a20eec1dd08994a7643b929b906e23a2946c88d251321ac472523f8e361f0a8f8d28d1de1478e66789faa3bb1eac85b51cf8eb226a28e4c88b113246fe0c284209cef12140268e7699db08cc51a8485009a33b28d0c90f1d0d29b63838a6ca33339ac35f47358e6a24444b051919832257a89ec957105a243c3f351059f021afa834c94913493e0639a891112ad3cae48789a4948306640ce803f02ca01e448fcb59148111ce2c6800e841b1a0410641dd923e07742394f0980da01e463443ad9a1e292219dc0e107590c261cd839906120c2c226833b001d39d617f83d89ce702140cd4e099e12473a6dac1eb03d233b26d7c783029e3ea415984cb1ce5369e63a81011fa213ac0cc807d234238ca6bac7750ef62d526adc50d1cdd2d5e205837a945301ec1664a1d9b4223da4eac1792091236e27e8d5a915f15d42ed469b9a06264a2abc06f18d114d62c681ef813217620c4c88502023f4430c806b02db153c2ed412fa28619b43a085630ba1017602e869b13f223cc02e869b031207bc2ab82d902da10d4457808b05a210b429a8161025e18cc2a78433194213f428d84b10a8a2bfc6a28b071116303471183f923721fa41c383851e92481c08181bb143922be2ab81ef13a9155e02e869b03120b440b6842d0aae058445581ef2322146c21a8433025e18bc2ee82d9194212c427e854515fe2206728864c8aaf14d40f7c05d031227e434d81ef05b20a543ce8e6b0e4e1d640b6843513fe2fbc479846b19c2130c457898919c507be02e875b02da062416882950dca1d64216851b086a10cc0f788db116622ac0b0879116022bfc7958df51a8a341c1588e230a4e0fec4e0824f04960c6c497908b17a22bcc00388810aae240493848db80ba27e434d88f302da062421990c100ba0a5416c875b086a12c43ac8a951602316485e8b03155a2bfc6838d451a0607bc04582d1085a1474372888b0b461fa47a4815b02aa477463487dd106609c20f7c05d02da0624216875b086627e446d82d1115605843c890b915fe06c472881ef1995263645e87b593f223ca1eac4b106c5062602e869b13f223cc4c68a2900ba1a6c0c483d50f6a05446ba808703362914728812f0c5e17744fc8b571b9135d602e869b025e062431983d513f21cfc3eb879d0d7e15a460688f294530f540c489d580ba27e483447b580ba27e434d818907aa1e9468443d5831201744fc869b02da26343da842b1b4227540a8851f07aa12c40428ddb09fe3e021eac9d50a3e26343c8815102da1ed46d0842b00ba1a6c0c4812f05aa13f407e83d5011206746ed8a45094a12ac6fa8e510c5e3b7415885dd049a39d432443d582da) (ReplayFast.packedGroup 6 0x64c18c831b01f603bc6c78ee117ae214c4df89bb0f1e24ba5f0c58d015e2c4639d8c350bb51ed63da894f929e10cc02e84b1010a1a2c58880fb1cba147446c4b11886602143458b10929f10cc02e84b1010a349428e854b1cba2c1458380fb01de358c68e819b025b052c6c7808527061efc38d87150eea19ca059c68b00ba00449cb858b016604b49888a1d17c24e4c4a7843301fe02142588b111cba1474692494f825a1a2c70988f721ca168c01480350066201c4a785daa727002c0048d5508624dfe17e923c943b22fc50e4be1a72e16249ca868b00162f82988c12d0166002c004868b1ee643942189311015a074c9bf85a311e64b74163537f8ace0c2c01d5311825a1a2c0048f7321ca10c46d080b327364c449bf9392a73704b434580091ee6439421880b325ba4e4a872d0e511ed4e4e096939b1c3602149c9539b88623d1a9c9c0b30d16386c09693970b12004458885a30ace0c2c947c807122a1afa588c05d11ee23cc50e8431272612c438d871513da14742a58e5d160a2c1c0778d631a3a066c3df814b0eea319230bc4b10a9904b69cb812d0c2e386c58885891e364a3a797c4f71e5d4e060428e5ca51f27cc622c68b251d2c4662280b300ba2214008810127024e6c04290070e361c547ea8a471e9e31fc30c86150e8a19cc5888b2f0ab21f6c17585f5019e0f1a9cdd3810e224e5c2c4800b0d1602b49cd5381988a017408080b31ea204b430b82c697c302b45f04f519b4a401a622c0b3272e162c00580090d1635547a885db0e22311445f85a3060a48f49c08434988b002c6aa868b1ea2176c38880b3025a185c70d8c45270301740808885085613fc3e18b7b170a3d3c5278d590792066481dc3e70a913d469c09396988b01743458617025a386c08080b3001635542ed888518e613fc7a88955070104b630b80b3272e002c004868b274a1e0c28f812d1aaa40ec08a8435188a06da81dc00b01664e9428f8783025a35549cb85890d1640ec388939aa0770174080903b117e3fba9d2c9ed2621476628d814f1af1185e3458617013e4e5c2c4939523b144e68848fdd04c5311633888f68dab2c0417291388c2f02cc36a805d110a14240058617015a04ec08493970b121a2c9ca8c448dab1a2c9d38617001602b434585a30ace2f8230bd3a50016017409d80b302121a2c9d385a31162159c9d48d55060a176c36a8616a753159c8038d63121e2dfc40387c3005a1c447ce53a793e623ca9d2d3970b1201740598109110a4e54284800b02761a2c622939da4423552622cf510bb600ec38881b918893d461728039079a3d442ed4fef885623da39ec51b029e469a059c7b5117e02cc9ce814f0d16002c2d185670e7a349429587e9272e222c2c4801100ba4e946aa925502023d245398feea74b1ed434585a30ace3f82059c2d10d16002c3da85a30ace1cf405982ca8e7b02b439e85da81674e5c2c480b30d7d24764ab89610e5f124c4694617900e00ec48e81e08167017407f87b50b46159c3f493970cda22fc692888b0b120044005868b0d821cbc2ed8d55016612c427e851d0a8a2c0457f8f4f18fe340c6a28f49029605142978b59161a2cb42ac861713ee4e8e4fd87d68c2f13f4442886f0c2e2b0c2fa47b58d161ed29d0d1930be94e7e6798998a73b1cec34593970b12027c9cdd3950bb54e664fb88f2a6ff146c9bf53978d1630649ba53958aca1afa9c9c05d27071f0c5c28d5911fa293c25882350466152c2a68d69033a116c24084c7008e03bc16653758bb200bc2e8412d80224b743df8b85134628946ac93910a96152425284ab27264e24966814f270638cc275812d1b424dd29c9c0111c3e13f49c1843302460ac49ba83dd179e0e0c6f053918f7e2e146ac90e2a71301749c482b0a6ff1e0c72a937ea71f13f42a4538d909625e29c5c4ab09f2151a9bfc05d00221e0c9bf810d05664e2496e937d0a96152425284ab0962387c27e8bcf0f7e10cc091804d170a4dd4512930507f54e263df8b85149e35649c3854b0a92129425584cb1c654e1e0cc819b01de01bc6c7537fa6fe1e0c82a8011170a2de46ac8d070a96152425284ab2706387c9668bd71c66132c26682af270b26f437c8cf4a7070504008800b09fa13b456e8e33259a33e42198123036e1a4c0ae815718d14e062b28e28a6ff12c42a5937d960e4dee68e9054a6f31c7c6d553779ab2152a9baca3706163bb2864d0c9036d4dce0f581ed1be32b5c6f853718a024dbe09383dca6db191c326804b0b094dae3f18cdd1eee0f640918310a6d30e6c3005367867a39bc9b2c39908994d8e1b0835b00fe0be29b0c60f0c2a4d7e00f8558a6bb09345aa935b97d625ea96ec9ed0f0634ec96e535980ba26fc4cc888b110a10cc47b5357940e31ac48653558212387a9a9cadd240e31a408383cca5bb27b428f89f325ba22cc9a8c54b269f12c470f52dd80ba27cc4f6851f0f061efc5c28a4f134635649a2854b0a92129425584b109de38cc966810d1cfe01bc96e534da68a28429a5c4fb15b94d2627d82cca68f03bc634534580f603ec0ce5343949e401a9a0c68b11ed4cfe6f4837ea67b23d435588bea6771aac2d15339810a4be27ffc4a91ffd4cde73e8fbaa66b0d841ac87f105ce3ad2999c9351cd63c6c84d4ded819613546f6530f911622ac98753319ac6))) (q (q (ReplayFast.packedGroup 6 0x1f7c55b8a11029e01b40f4819b1a0229141ca8df526354fa60f481f0a7cf2a8419553e590ce23929f1c1bd045917c65ac8a11165a17c435d50598d06162414a9058a7c3219c44688e0a7bf2ffc4df40a38ac2028c2e945f18be214e29eec2f9153e1f7a699c68302fa34ca9edcdb7001d094644c82511c09499e02e888b1126223433d867d18de17dc2ca9266a0bf162482f53d9873233629ebcae91dc22a5c9db53d590ce3a329e9c19b27a33b4c474506580e241929e7c87310ce4edc1908684a79b0fcc1fd884f07294e6e0a7889d177a4e6c1fc53cb89ea141c56e53c989da13e456e53c79caa38c29e2c97b13314f0e31693c18abe4232022c80f008a3a3291ac86724694efe2118378a77b093c14150bb908642ea9ddc17d18ce003c17e83770813102466c53b98846375a9dbc36106ba114c17c53b5906e21cc47453b3926a24ca9a1c4ab0a99455e9a187130f822dfc69489d722ae23a29a1c5870f7e2dfc69489d726854ec672893af96f241529d6c5890bb1480e9019284a75705240378e7ea20b279c88253a982a2053c46653a7921e255a9cdc85507294e5e4248394974f211c85686b90a5e001c5d38b1911121f642c25393907642029a1c5bb0fea23a28b4c42322d147a6044842323d14d064bf844ca4fb108c260927ca6232df43e152e1884649f680b9168a4c311542a649878f021dc492485f70bf21a044c3867d0c1a41ac81349878f0216342c4858b1eae003c35f87e718660c2c4c352498d0219d42c685890c5a18bc2b09249001d48e62e3862ca3db07e415551bb87f60fe418b831925c20e2c8dd82aa8a4b0a24142824f0496093433981c7038a38cc770852507f5440644c87910c9d3d8e2188f62a1e71b2c0118d88a1cb12c439f4f8582a2469a7aec87724c138362bd9100981f41fc3e04be1824a1a6460741b5835a06d431946f18de2204c61c4b378f061e04466494f8cf619f42fe84728b97450c714867c831302cc96e869f0b96062496e85cb123a36044f984ff00ba221496e84b10a9a2c0462c8f4f1a06266470d8109050a253c7ee886f0e9e25ec7069138929f13fc258854d1602316402e8109221a22144a745cb81664b7434f868b00ba22fc59b8f5d1b42172c18792391f0a01ac7ea45cb966e3d7402e8da1020222fc05992dd0d3e1a2c2c685890b16003c5f0806b0b9602bc0ce8d63160a43947dc85fd01ca1f9c35f82c713e6245493e50e58ee23f525f0c0b30b1a003c2c58b371eba01746d08101117e4b7434f868b21ca0ea407287e70cf62f848a150e581661634007858b166e3d7402e8da1020222fc96e869f0d1643942018343093643cc33082bb01ce04fc163922109fe27ca879cfb901c60b12872c0b30b1a003c2c58589166e3d7402e8da1020222fc96e868b21ca3ee42fe87e70d7e2f862b18be10bb62e149a18740a1cb4b74059869f117e0b0c2104f858cfa2b548a14f5d917e4d02799c00d0b1a3e1259bc8bf0d1610b447b4189923a1a2c0c4843711ed06263458b37001a23b47998ed90d161d0402e891d1eba358c59d81889ebb349448e8b7f17ea1efc3e187750ef63dec02e88850d8a13fc4ce4f3380ba247408080b30d1602bc8038a471ac631fc5bf8f5d0bb6153c7998f93910a1862799c8ed1db12f862b18f5d0bb52cde96e80b30d16003c2c68b370b462f8471591430ac6409a5f0c05d166e22c43004b378d164b74059800f0b1a247447b867d22862b5421b8e6095ab176436985d4929f017496e81090a1212c454a8b0118b23d3c68182851586267489c8ad526ad247634587b5025a34ba097c00f015a2c22096c68b0f6a384c059805d13f227cc28e92dd025e12c42a58aff16062c145838d451a0e343c5568d631a3a24742c6800f017605ec47b888b0b461fa44a7808503364d14096494f8176045c70d81b700d6253c38d8715166e1dd45f08319062e32bc74c822c97c30fd41ac83831f252cde4e090f3137d253e3de8f67046a08cc3bd8caf0632011c1fd491d98321a2c3da8e1313f2147409792dd0bb21744799868b0ac620148a1891d1cc205d40d4894e923b01ac2588e5d01d228da097c68b0f6a384c4fc92dd0a3a27cc059805d0e82360448e9283166e1744872800f24aa168c097817b1ee620144a7ce2b01ca336248ec68b0f6a384c4fc805d25ba36043a0851d13e6162447b85a30d7e158c9c947b58f6a47b42d188ed123a253c3a0868b1566174440082431e7d24768f688ed116e168c3da8741274a1474219868b00ba2474487895712c2128c25c854b11a62c142c48d6317c124763da93a5086601748f688ed116e168c28e9397123a2cdc988491d8e82162435f891512394e5e0a787831f8a4e563df807b170a268c9c451ed8f6a1d049d2851d086602cc345805d11e627e496e89f321ca16342c4800f0d7e162c8f693938bb601ac988c2c724ab03fc2808e84a3db158c3f385fd1f721dc43df90f1058d4396059868b25062cdc00780bb02f6048473f814b23da0b1a5f0c5d900d6397497c8b1181fe0b1a4a7c68b0b12495458847b5886602cc345805d010a12c44a787b5111634942d188b10a3a1fa45f0931101fe152c8728b05083a358c0c981411c561cec2ec92230c014e0e6708e86a6231fa416590e5829e147425880850a962bfc5828d451a0e358c29383f907f6) (ReplayFast.packedGroup 6 0x47a642f88610c622f4c1ef4f9189ca139c1ef939b0525104e3b284129ca71ecc128876501d2426c99989e70896111c65a89a9135a25f448886bf174e394c6478dc6974f25f422389e7174e2dca729c43b146e0f74188800b1ef12e9e3f384b712be4a5c38886ff010e40e484683368f6709447c880e90eca17340a8851f0f6627d43c18ba72762416c06188510e9617cc5998b2f147a2fa40888979002613346b94d979ca2394a2e6c6810b9a365a5d3c51f02a222644df8c051802293c4d18ea51a52066c15882b32202416c4728013017e01045d347b384a203a460c8765135a24444d48cb51cca1ecc7f9cff30fce2604927844c8f673e443d98765135a24444d48cb51cca47a43f3895f0d7e262c2c784e509ce1c3c1ef8293047600dc23851e99302217c226862f0c621afc2e1870f0922257a3d9c765135a24444d48f910a3e1dc460c86bf0e0e47a49f9885f0c5e1a543d98680a7e71d944d6891113521afc3828707183232d47328f91131644f44af84e509ce0f741ef829306d64e6e01b8310a3d3258c445895f137e128c832d37718093e463b2909b2666279c65a89a9135a25f448887e718321afc4af858f091e124489e8ca393a21c3a642ce6513522dce4bf8c4918a242ac2264a2f90923a32464d0a10c61171666786be84a303fc02e82df01ee03f407580e91192171451793f9213e4e6c8f48250945f01747c8815116e61d645178c850a36277444e8bc320ca36546ac8c690a92152c23c93c8990b1d644f78e65196e108c1018c51089a37a449a837906fe0bf49f98ca3016128be517940896e73e440a8805d27ee50345b98adf28163b444478c8496e72dcca08cc8f281f0bfc47d4b7382a223ec9dc8cb708460bfc9f987e7010e2dcaa06c05d1082502c2118f76a817054456f8d631da22c145e0909591ce22546994f9193de0174341909f0f424fdc16d940b119a1cfc66e87d71f2242544ff540b8d0627bc3d088cd05b61cfc3eb8759052a39ac7e7540993de49364d491f392fe14dc4d64d338a0233949da854d0a22145c34284ab1c6528be0a8851b13ba22745e18d951ab20c6418b8c630a91171616f80ff0d2a232407b80fd01d603a42e29409140a053c517924d00ba226c28d873b0d2a1d6414a8d330a0216245808aff160a176462c8d031a8a341c694923507f6238443993eb1dc209342918ca5050637dc3c481bf142d28be39d869513de0b6c3d087d7052a27fc2c482430bb1232607f82df01d228bc46491f3140a50267028a451ac639445828d3327f71a5402e86330c5e177482d89ef2151416e44c93fa9a671d6428088b3187b15344f784a313fd281634a8c3d20b6231414a905f140930f634a8d971a6630f414a524da0b6365a84fc9f5213d47ce28d814f05be232439d80ff0d2a28bc97c8d73148a09ec2808df505621d644fa87710fad232651780ff00ba20bc41a88c923e6053c28d9408a3e703fc07e88c900ba20ec074842311f60bfc7bb87e6a0b312b42a648fb884628da464d05901fe017441d80fd119205040a8814f1196108c6208eb707323144796837f06f2113417e8939249a02c2464d05901fe017441d8a2f01ee03f407588fb0a1a147c28d88c908462dce6208b7323e6106247dc19b1ac62c145228df501ee03ac6b9854b04f613b427c84a711f60aaa5b9c19b1ac62c142118c4106fe0de417e80b1007a31a45b98d730a9645de25393c896e7143428f88c916e5416607f805d107628bc16f80fd098245dc8ba90590a364b8282cc19b1ac62c1439f8ce520b145d60a08151029e232c2118c411d6e45d41bf517781fe017441d84c1106a20bc51782df01ee03f407580e922ee50240a4814f1422108c80b87df10821f9c17f9243073633628bbc51f0a364fcc21191770701502607f819b1ac62c145228df505be35cc672854b04f613b427c875913ea0aac65a847b0fce39a442087de945f03fc02e82df01ee03f4075806b0322301c2e2882f107620d404380710982284463487df108228bc3f382ff186e0e0418a84230a3642741fd8d4515fe33943ac89f5196928be260805d145e0dfc211851b213a4164433940799ca501668b88e4a0b327d44af8d991fe724dc35f4a2f862a3104414851b213a0fec4af8d4513ea2bfc67245c585be301c0c8806b01fe017407486950bb215dc82c85c50a3e1e448808b4b13463564158827b0a911716603869500d6176c2af855d0bb227bc64382db0f8a27fc3ac85c5097e3fca046c52f145e0232a01ccb70831500617f87e6989f18cc3178561001e038c07280df189d4ffe0f4822ca7fb144428b8e32a7f71e445de53f38e7e4fca9fcc5010a3e22cc5828d2911ce23a49f0889310e631bc634814900e235ca9f9c42305fa0bec17f8cb7191e24fc007839b27e610645e98de906ce0da435e86df214b0854123493f996e323c58b842300be33741cc87e7089a24fc25a90a4a7ef14040a7851b19ca35cc58280711a5231a49fac8e711d221cc84e53f385f60bfc65b8c8f162e037c3e853f1950e2fdc4cb47d18c5a1f4431853ef83d20aca1c9c7df157a0e4a9f6c92312b52c8659085baa737226c295814f0f2209444ee8d9500862f0c5db8b59134628947288ab7122e4e6a9f5c3f907f60e5455b863b064e2d622e2c6950e120a543eb85c50c654c6e47288670c76)) (q (ReplayFast.packedGroup 6 0x226c97480e1033229146a283f909aa0fec9fc8cdf03c608f46fa8f911022291c63f8c331db63ea4906863b27d62cb443e85f50c293ea643a87ef0c3108f644d814f0a5606645228d4507f620441fc8e511bea291c63f8c33047a3ea43c4920d270a0aac26a826114ee29e431d8b2f10ea1fbc2fa8612a70b20440f481eb18d207c4996c83718dd483642488550c293ea640882b1056613540f481eb1ada3ea450881f10d6e1d343ed8b1510762a2e2ac8610847b30cc295814f0f22416c158885509aa3ea20f1c1d51516053c0708199148a39444fa8759047a483409981e327f6427a906c89b029e14ac0709384847b4fe444d814f0a56075454592e901c206645228d4507f60fe45248d0f1a0e37d466f8c33071248347c8823d0eb220444fa87710f1e1e449d78683010e20d483987d718de19cc3888c69037e0134117520d8a56053c44d81d515164ba40708199148a35141fc83890dda0fec6fa8cdf27f230cc7d48791275e021c96383b911c93ea640882b1056635b40f481ed03d61adc0f8883724190386545889b0a56053c7d48a451a8a0fe407083bb11c903860ea82510eba03827d4c1d5151609443ae89f525d24be403580871f5204040704fa98eba321a66fca8b113614ac0a78cdf07f22b44768819901de03b432b4cdf800a4fe454592e9113614ac0a780cb01824cb45828a910556152c10f819319be3ea2a05caf327cd4fe644d88e6a7ef06fc0de8946a7e728d42df8af31632161a9d7c75913ea1a5439d939b8fae1e6c919855d204e1cd47c0858b0e5d11ce31485d101b211ca98dcaf3173620fa603c73b17aa16345c385d90ba248cc65d86211c552a2e9748c3303aa226c0a788e711ca1fac43c886710f62a2c3ad8133263629140cc92f900d6021c603806d0d2a395c2ed8ce7017615747b4531b9866226c295814f1bea35141fc83fb10222bcc3ef8aa12736032c98d848505554e6e1fd83f914224fac02684d505554c6e408852b029e0014464832b0f2220ec2e64a8b9136239443d88e70fd630cc295814f04a206645238a4518b237d46a28f9107f20fec408931b1192326c065878f0556121454552e9829e14ac44d92e904a24e160cc8a451a8a0fe41fd81991da22f046b18b051af2152c47388e509da13e423c88110fd6212475a5365922248ca974c1d505a92cf64728b3d0c3147a607485cca15f25a44cc50a18f1209826f8c4871be13ea65228d631da235145828bc107f20fec2a5854908f211442648e331b3a2a9457b850b07722384408834d0655337e5228d631a8a2c141fd854b0a92204423c834d08a213b466f832a9f23093c3c482b09ad711e4242822c9867226c295814f174e29146b18ed11bea35145828bc107f20fec61982ab11ca21246b54e25838a0a026b5c4850002239c40887eb15e62a84195834d0a9530ce61987890f1e226c0a7852b174e29146a283fb07f23b445e08a4718b2000c26a88e711ca20443f588490c761a1453b8ab70ce609841ca80f7038a0ee41444c9790aa0e5485785f49867226c0a7852b174e29146a283fb07f23b445e08d071bea000c11ec2b109aa26fc47388e5047a1d3c42987eb0d0a18ec5f48ab712f221ec1ca4ba7829e066400992f8919303040658c9703311c9e37581f884832f04472423f9ad60aca11ec8111036239c4e081d79a0e2eda0eac783113614ac0a790551f8a42045c28b79149e268c5128d0703323ea415983fb1382004c05f8041069e204424381f081c303a40ea8249047a32d44d489ad09ce038413989111cf60f741ef800b0d7e0d1c49d8c510846257c3938c1903ae2e9a11ec1d50492195c07d80ef13ea279c82a87830a3e2e145bc89a31ab2341c08682af0a9615240a492cd08f611446348bd715ba13349c241d79f5237d49d741d58cae03ec077825101d20a4c7128f9113ce0b8428f81d5047e090411e81d3046e075c85089ab128a243c2ba88c91866053c44d937b17822b4458388e711ca0fe42a4883510d213249f54c3381d2360c1a38a5307be30cc9b24d838846493c1ee837f1b061132850c99f12c6279c3c1851f12ba248c4de937b18053fce0a891009f23389407482510526399465a89a9135a2444170823f0482394e7f9895e9c4b0944074829313ea0b544d489ad08e2002c01b83df10c213947bc898b0a6d138e27180e0986710041ff84a091930b84120823d0bae176c3578e288f6728945a540e181c209ca36fc4e51355195e128876501d21ecc729851f03c627d43c186df13564ba44a2890f1222389412488c909c61afc1ee83df05ca2f4c31986310d6217dc32b8c330caa1f9c387882d03ce0c541b282af107602245488aaf06b9389648882510eca03a414982e103a608dc85086330c621ac461986551c49232612887650dbe26ac07487b304e6002c07188c88dbf03a412887b31ca6078c4fa87651f22262c3f2885f10b247a431786310d7a1b7c35887b1052609cc00680db0b3e19fa7c8c9631ca603a412887b303c627d43c1851f0eca139427383dd07be0a4c172803705c2075c120823d046e1afc5e986330c621ac432c85f918661954007870f00d2248c18a8365137a20ec0448c050827342c1ae41e38eca399465a89a9135a24448f487e7082613942738f9107be0a4c35f83dd06de0bf449b895f03c61cb2927c4230405) (q (ReplayFast.packedGroup 6 0x2adc5308ae1088a2d640fc81c105da03ec50041f3825a078c038807d01c20174295814f03e61e0c86e8529170a293c4d18d5903320ac4159854b01de132c228847b059914a682a81f28837053c46480ef07f229cc0cc41f383e604b40f1808705a907ce09681e300e201f4070852b029e094420d8199148e29146b18c5918fe37d46a28e51160a3e442c182b10566092c6348aa70dda07cc29446ed9156193c1fd857b090a0caa294c0e1083604b40f1807100fa053c1288199148a37d42958a4718b231fc6b18b051f22160c159852903ee4bcc2a2452984a2038402e812d029e06645238c59051229146fa852b0562092c7c88c7f00e2021c03e85290e66071c30c8611108e4b9a2c1c05d0f1e1e440f9828504961ccc50886190c222ccc8f641f3916613f44fb89fc83c7053c0f182510336291c62c81f307af0934276828485e706fc14041f3829e14ac0f180e100ba04b40cd8a451bea3e445248d9f1a8a291c63f8c590836094437682f303e60f5c3c78583055607a40f58add14432c7499b45838f1e1dc402e852b04960a6c9fd8add165e154c399832314420fec2c188a118dd2cbe02e92050c310f5e15882b3049607ac0f693fb15b907ce07081e308360bcc376814f0a560174096819b148a37d47c88a491b3e35145238c7f18b209441eb8b2f05620acc12581f703e612149fd8cad07f60fcc55d88a1114e0e5463788830c312cbe02e8d9f07ae14ac7c887710f1e2cbc14d8485050a0a041f990f30c3218441dc9293819e325a597c05d1b3e0f5c2958f910556092c94986150c321544399867306462cbc1fd88a10be94a4e02e824b27f62aec902873321e60c8c14483f307724f32902c05d0c22211c34785dd0bea2cb4902832307f628844459292a40b2d649028289140227e41de89fca7f72cc45aa85510c3218448f6c8470be90f5e2958f9115ba39a47198b3114ca2a9455c83d70f1e2d542a886190c22211c2fa8005049647b21ebc52b1f220ac4159824b07ae0fec9e688a1114e17d43ef90c78aa6220c30943d7809a0cac0fc86eb14690bce0a7852b03c60384096819b148a37d47c88d450f2222ac76d82b107f60bcc24283d68ddb053c29581e301c204b40cd8a451bea3e4421f86ed0f2222ac76d83d705e60ac2376c0e103c6106c4fc89fd03c6053c29591a687af04b40a7819b148a39446a28df50a561e444558edb0c9e0fec027857b065615e41eb41e381c20174096852b029e066c5238a451492358c63f8df51a8a367c58290c71f8a1a3c4fc8c9505aa04049d786ed0f1e1e249fd81e315ba129c2a541e39c162c745aa85510e3a16e46ea8005009e078a9fdc4eb1af11bb629582b1056607a40f581ed272a2a9c56e83850dda0fcc453832aa75f12b427b8544a72b2c7412c933796aa1c74995425984b21d3463485550c2149de408881d0b75431e070805d025a053c0cd8a451ca235146fa852b0f2222ac76d8bbd0c9e0ac468083fb0bc6177c2be857b09aa121486342f380ba09440ca8a451ca2193c2bc857d049632b42bd8bbd0bc229246cf8a4703d632bc99b85c10e3a39b493b8a1716aa0bcc56e533798fe094402e92e90fd63fea974caf3173620f2906cc69157530ce4fc8c32a22f32bc850c015011941e644289989b5f140c1e6412d825a09440a781991ac62c14070841b1bf236bc3c89079123a325445989f6a0f3053c0968251033240766b18b0521713ea618b83e5240e0f0a6d7c14f025a09440cc8a451bea245c29582b31f22358c5828d071a8a106c07088b31af2152c4fb84f908f64c3c73483f9137e2fb44298978883709447d4412d81c214ac0a7812d0f0640746dd841b033235e45228d631bea2c145bf93890566152c77b800108f61bac2558dae8837106c80e80e100ba040448e441ba03a0384096805d0f0614ac0a788ab272a106a6a3c05d01d2040421883dd0f7e0e0c6a3501d81c204b402e87830a56053c7d480fb01de1efc7e28b8513463564159854b0082087c0464fa98f064cda096c0e11bf204b47d489f90e760384455879100ba14ac0a7901d00d617642bb864f16963a9452789a3144a3564600819905620acc1fc83fb0a961524077810109aa121402084511939407645587910a56053c0cd8a5d148a128c80e500fa01e257a7d4c12d11561e44070805d0a56106c04282d48837053c97c8d01148a23246fa8d451ca20ac41598e2307f62ef432784d50636177c37b9116825b03844fc812d083536ee99c84b114a9106e3ae80e11bf21cec83c412d85aa038402e852b029e36ec20d812d13f9106e08084ff083536ee39d8df900d602142ec8fe10b16162435f86dd19bf381c5f784b711a530ce4fe87b51e3108f638885be83c70aac85082b283ab0aac13b822c81c330cc44d852b029e4ba40708bc3149e28946ac83f907f6078c0f481eb03aa066499c92f901de04040f8821f0fb21f749f584c90a89075697481e303d607a444d814f0a5603845e18a2507f60fe45db8e51149e30cc0ea819901d20944060875b26724be40f88087103a44042e641e39136053c29580e1178628941fc89a3149e4ba461982ab056613540658789029e066497c825100da36ea070d2e91866226c295814f27f2337c0708199148e291463f8df51a8a0fe41fd81e31f5208f41554fa9a41a4e1211ec52b029e) (ReplayFast.packedGroup 6 0xf341e488e511d2117c42787f110163ad26c5c1090c32185436580231b1615242a6851108aa39a490584b11caa0f347a78bb911ca23a442687ef10161f7a6c5cb0116062c1462c8f4f155a34a427883cd079223a472a885506960d544188353266918fe084843f0a2e15245808aff160a31647a78c7f1bea34a414283cd0c321854472824b00421b2c31e863f210e362c6c84e558046117c3fe9128957f356459f458388563d020fbc51b1caa04243c08161204a093c1268abf0b06433c0848abf211e1e040b0902504960934a258319240e0c6c127918d03ed2afea2583190636423c55f81090f020584812824b049a1ad47c2828914fe2a1462c8e5119162deca248ebb1f521eec441864f0e323ae2a25d08f157e04243c08161204a093c126944b289e3e141448a7f150a31646a28c8b16020fec46488a91c663aec44186849f0b4b743c081c70d8e1b2c0e28f850f762f3c5c28b7f009e010451289d70b72388c4788c52a11f04243c08161204a093c1268317288a512c5808aff160e31646fa8d1d05120acc3dd86c7289d2afe084878102c24094125824f049a21f444e8abf062e0fec5658ad118b231fc54982890c320acc3658582957f227443e816102122afc6fa8d451ca20acc71183fb2892193c903831b0dee423c41d88371d712afe55f8bb71d7620c45a64e5582c21e0472a82b2a89f05843c081090532160c1fd88a903ee0bac8c6c883231a0f320fbc6850fbe19cc0fb86eb1cd21eec68f88c88b072b446a28d1d15fe1eec3758b550b0551362ef8614a8970e24a2487b307e551262f088a30c990f9e1f483e70c99511e2a88e0c9b931d243a68dc8a88b129428a8544a8870a241428263143e29dc0e38ae0a3472c045bd854d0f86128c8d1518d958a3d3c5438d1d160215248c6854ca88321547e0543f93ce15c2a1ed0731c6550ee2538e32a86f022c2a58b032866343c6cf82330dee16faa17c9e7286d35be4f38d6f285e255aa1cc39b023e33628e6c71f19fd35be4f38c4918323f146b791cca31320ec8c4543792fa26926abc2e71aad286e44e8a1a9aaf12bc8818d5706c533fe4748cff0f8150d64f38956a85f279c73591cc9adf39ac4f389570e3e50bc02e8e6b0dca279c37e8d6f011620eca19854b0a9a14342638d3f11163d4c4738c0f08b22f0c47e8d0b04660d841538e76a86720ec045871f16062c145838d0f155a367c6948d1d04660d8c1b085bf11ce23a43e0804d0fee210c32093f29adf1bf4a188c511add50c673589e712fe33146168db29adf279c6b7542f93ce128c6b7542d913a50ae71d87c0a853339c4b0895f0bb23e1c49a8931186e019c1a2542784460aca95ec7a52579509669488e6a847389458054218d0618aaa0fc825186d5076411859ea837345c473541991ce505e68b854aa82b39bc1b58420a82749b407c8d8ea4db06640ce803f24d950364d18a4f0292066c02082b2a7a301ec63453979126239a9cac74d050117be6c785ef0d094df60a4806d03294cde469895ca65706640ce807925994c763ef884f078e0f2422c82f6a5cf0a14902cc8d079947b61cb91a9957a1f7a019c0330c5543ce2848998a11300240068136974b2e944ce502f92c24a444af4fc58e5a46a276dc7e30fc20f8a74dc7770f7d3a5e44584189c4b31641444de1a7a2067268dc74b1325335e07d807b032d1d5e3ab86be992f3b4c4724b2f9a961afa530c8e9251a4a74507c83118dd280e96e89f8938725944dd473d8e7a270a09ac0890269280617485551401270e0a8851f020206646b18b05234e152c25882d48e7b1e440a8810126fa453428f8199248a469c2a58711148a13dc2528df51a0e11149c4810d15b629dc0018d1a8e671b242ac458391921514178c4a515b907ce45f868f11e507063478ed8825b14ac09681f301123f140e0873d1b760b520e0c1c1025a07cc04480e100ba053c0cd8d63160a29246cf8a451a8a37d45238c7f18b23f1429582f105aa094420d8abb0e66160c0028de106324f3426484d505091cce16a852b0f1e0acc48b81f71385160e295805d05aa106c55d8f910b061bb4399824d13874e2c56e48c989561512399c2ab03f23a5c52f8e25000d1bb622183172799160e295841b1f22000c12582ab0b061bb456c8e971632149c6ea88a1114e154c63746ed8aa24cac2e08611163220cc41c85e915e5160e142828109f23a6a20dcf91163a106c2c193fb16aa092c99586c70501160e3c782b10566092c37586f7141d106e7c8800527f61e3c81742ef895e0bbc1b142f183e614ac6dd4257838204b40f9808901c201740a7819b1492367c5568a451bea291c63f852b05620acc0f581e903da106c45088a705e214a40778257272a2b7463784af05de280a178c1ed03d2367c04480fb0aaa4e54637883905e2335c500452998d228446378b1f10724c7220dc52b029e04b40f9808901c201740cd8a451bea0acc0f681e903d60ac40e08a491b3e341c6a28a4718fe340420d83fb09aa0c6c17685290e9e270c2c193950c2a2aec9cb458381f631a4844452985620bb426a82b303da07a45108cad15760e54424861304a203ec6b642ed89aa1d3464b41c1825a07cc04480e100ba053c0cd8a451ca235146fa8a490a561e444558edb1c462ef432782b11a02106c29385df0bc215e426a8cad072a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c549831709162abc6878c032402249c1b08359045a26fc0ad948c92eb48cc9d6871b0d0e1e9c8a184df0dfa17442af88c50a5601742ec80ab00d625d4418831b1ecb0d845568b030a952b8e295805d055e2a445478a93155e343c601822d1b7e2b8a701c4b12759070e2ec80ab096201743de8b851a1623f42ec80ab00d608d40e18dbf90623f9a0e1cb791a0e17640558e610a562e14701806b0ba2153c0e18ae294d332243438e2b0f4e450c26f86fd0ba2157c462852b1e1e424c2ec8e61015601ac2a7805d24661c1c37293ad0ee2222c46888091eca070c6df90ef12ea0abc12480e70706137c462805d11a220249d691430ee2222c53484b1045929a62958a6f14d22b3c68383f5242626fc18b874f211525d63d3914309be1a1c37e85d10abe23142959233275a1dc44ba8b0516fe1ef4111854a92eb137c34386fd0ba2157c46285d9015601ac02e92330f4e1b949d691430ee2222c557918f0f7a2de46838974a31f2abc9d691430f4e137c34386fd0ba2157c462852b00ba1764055806b0dca1dc4445822320ca25d60f5852b242625d44df50ef91a2202429585d9015601ac4458a91151e2a4c5578d0f1806484c4df84b1045a07ac4bac92f21162f444b8897515e6463c9b94dbfa75a137c4458c890d0e38ac3b8923322861b943d386fd0e0e17442a785d900d602ac7308f0f2126157c462805d11a220247b281c30a5602ec8779213137e2b8c23e81eb062e380c5c287bd2402056c6df82af15222abc1ac8361291b008441b907ca1df1e9c8a184df0d0e1bf42e8855f118a14ac91993ad0ee230146018d591a3a1ef4114854a9b7f1d3c26c8dbe95c714ac90989bf125e422c5e8896712ea1d940de8ad6838714ac38d87bd170a2de45be88fd1c06341c90992fd17b6070c11a8ae3094643ba0e1c1bf03861d942918e689ecb1a1c6448e2b0dfa3c3c7b24e03944a268c0f58317055e0fd41248e029b7f32bc6df518f906e0bba26fcc8909be528434386790b1a3d96849862e991317e4730860c89bf52843438f651912523460c918e84df039c13784df0896528e1a1842099135284343867d0cf616242fb85f90d7e39843688c88a9431a1c841809f024a15842ea866f0cca4922a4fc905142d3d9634381252126188c8418f64a93b092c13f503d96022c0c5828f4f155a34a41e2903d11c1526e1748103240a42f2a4cc2af04f208c29aec24f26b9525e4ce8993099a25eaa4acb552139524e62d8284a92339a45e6548f9cd22fb29d6c0a90d0e1d04a47855d275a1afaa47c0a90d0e176aa46c55d0c3e1afc2c48678965f157430f8b2e9203091470a824d12f62f9c57089010c75522e43c87770efa1e0404d8cf1015233e48418ce917862f046ac8d1d0f861c6435d945f0a1a146c212839b166e39baa2fc54b28be1522a44c7710f024234630548793ce26944ad948592fe3022a41cc8f126552063c08dad21021efc3f5880f170a31bc4d18a65056611ec02786f703f151fe846866b28fb15b431654659c3e42fe85f87830a3e519443c886910ea51a482a8dad11262e145bc86850fbe268c6ac8d0717d22bbc2a4945b08a213b4259847d08f626f4a39c2af049e25e2a32d47328ea05dc85f868728f25194a3dc7830a3e20ec9c990551b5a22344498b8516fe3aac6858d5913ae516c58f87df0fee1fd48ab835d00a216eaa3cc687098210a46788b0f202e424aa3bc82f18dd51d644c90bf28d2387a85fd0bf1c3d514667492838b1a4a0a85fd4730f06147c36a90bf0d1a51ec82a84c1085233c45c28d590a9213f480b90c987020dfc17e82ff1882003c3f381171eed42fea3986d502ee1e0c85f947728a2222ca3d90c928f210940849474a8f720ec696547981521834a3c5465815251943068c9128f319e433d85890f6151de85f947301d21b5428f9451111651d4849812b212e13f441d8d770a9151d6a288893111a147c82a8b7b170a2dfc63f8d591a521864a2d88e90fde1f7a85fc6d528e6147c260842919e22c3c82a8b851ab2152427e8117024642fa36ac89928a10dde21480e9212604ac19884fd06ee1b542a4547391365144a368e1ea8e310bc09581b728df370c841546d913651a2a35c42f036d51a63c1851f20aa42046d68b8516f251ac3f58d591a0e11ec2a489c1137e13b427c9468a8d71e0c28f8b8516fe2de44d18d591a52341c15785490a96239c4e089bf09b211443f5847d28d320344228eb4a8b747442a5938b09da516aa33c48903f151968d2911b0b16157c3f3546386360c5c497546191fe255aa2fc4ef09f6516aa2ec8410fcd515e47288e7276a219ca2b545b894a39a2a2ccb8520a94dee9bd8bc0a8af20c43ef47b98d761c643dc4bdd97ba26fa93ac443125249d2a2ac95b28a7273c7aa54519c764152a27c855070e17caa25c4a1083e105c49c885d119d463643d887902560f72894c83b11cd433e0b0864ca11f20ec6074fed879a3fb430c4fa98f5644127c2c4ff1edd362e4f38f8086a70d4c22991288c7f042431f8289150a316459d8c8b1a522c0430c8615079a0f2447288e90a9215343fe885508a6133c40585171d6918fe0848d8b0886145c31f854916022c1462c8f4f18fe34a414283cd0792186430a88e5049e092c42787fd259e17d4598909c9b1704246c58b3f18fe2a245638bb909e2) (ReplayFast.packedGroup 6 0x19644581c300ba1c7c83f402f9116070c343805d005e023c0ba8e1b1e1e360438f8065058203a40929093025606b409e82bf1fce1bf410588c50fce40b4189851d0bee019c1c08e2b09461dc46d5420b8fc6082c19883db00d2105c336833b05890b0678781c3011e360438f802f1c36017444586871b720afc2178b0f09fa38e4472887b041642346d88eb2857f1c7c61d40659e1e070c0478d810e3e017444581e700ca20ec258808b12ea239a032c02f011e01946dc82c11e1e070c6c0871f00ba05d44458687085e2c3c71c88e510f6082c3f38c470c6a1c2c644420b80ba1f8c46890e080cb023c15f82c11e1e070c6c0871f1c3601740ba888b0d0e03a40929093025606b409e806500c608241058fe7089a18d435f8c890fce246c87088d10dbe105a787c08f05a114961fd83f90636451a047c08f0a4a070c02e802f11161a1c7878b0f119a2cdc41d94650e3e303a787c08f0a4a070c02e888b0d0e41ec3c188d128ca311c38f942b211e51a46058f0ea0f7146c047852500ba222c84690e120f6239c5e18d590a923f0c2a584ff1c3e12c417f842f146d41ee846802f1116070c02e883b20f623945e18d590a92152c27f84a305fe432e2178380a0f71a1c02e887b085e41ea292c1c300ba222c09581290a4a2c145838d291a3a239c472883b10f6432ca3686fca197070c59b91cb28f1149627e90b90a92147c466408fa13e3284047888b00ba1494095887b1aaf50144594525811e147c017888b03861a1c02e85011aae3c3c41d88b315fe2c0c5828d451b3e34a447093e110e642bc2928b00a15f05dc21281b68a4b31640e1805d1076222c34388d10fc617dc623862d0ea60a542a7857324661b9400885250282056c0aa8e2b0be20b642bb871d011616f2292c3fb07f20c6c770868501821492787c02f0d0e0174587842f11a206dc42e90cb2105355e280808f0a3e00bc44581c30d0e017443d88b316022bfc5828f4f1a06351469488e1106a20ec4178b0f215e234488488410fc617dc8398c6f0c5e18b43a982950ae626644ce86e500222ca4634890502b638cc19183fa811f00bc4458687211a23343f482d91942023c2808fc316022c0c5828c591a06343c5568d291aae3c3c83dc1b728fe420a787c7a103861a1c02e8f0f11c221ec433842f011612c49238361046a0c6c38e87170d0a4ef43394f0f80ba20ec62489ef085e1f5c43d8295133a39aca304d57911601740958b8f90f62392047c6870eb227ac83d402fa75a2e3c343802f0122015489d808f0962070c02e883b00b600f4035888b27ba355c31a87e70fd2523428d854b15fe2c0c5828d451a1e2ab469488e1035201ac0e1805d10760d8c172888b1e1e146c41d8ca122163d244358155241d523644588cd0a3e152c57f8b03160a341c6878aad1a5227044df8fff06c2238440d8845281f0cb450987de9aaf1a1c89d940e9527355c28f84fd0a962a4c5808aff160606ec62c8df51a1e421c119829705094f76343913b27ba503e33392330ea606a431753dd805e023c0e187170e3a1c445c786870122015489d84b100ba20ec02d805700d6222c31a940f0fce1fa428f854b15fe2c0c6838aad138226fc1b0881b1652427a5c7c02f012244ec04784b10386017441d805b00ae01ac3b893ad171e1c440d8940f03524f72a07cca913de0a5466053dd9116017428f854b16062c145568d2906c62384172909f10f628da9d6d13b05a12e3e343802f00b601543b88635012244ec04784b10386017441d806b111606c40d48ca1171e13f430b8fa1960a34a4470887b213d2e3e3f387e900ba20ec7d088cd0f121e3c28f854b1606343c55682352206442c1b181bf171d3e8651b851b05ca3e842a5524786c20d8c18d845f00424f72876d0ed0f2544ee02e81c3111600bc047871f012230ee41d907e805f30ec01785f919f2070c38f805d172a222c83fd07f0f8530ee8498687187600bc2fc8cf91a8612c402e800f005a2e54849888b0eb21d6c280854d160a34a4470887b1e1f06c451b402f805e33c416c81c300ba20ec4458d811c3e3c3c84087830dfb4384846402f8d0e424c03581c3005e1c7c3e18b7f13ae1bf489d85c08dfb00bc0e1871f00ba1a1c849806b034620ec04e86fc9003503c46246fd80ba18bc3e18b7f13ae18b42a786d917a615cc2dc86bf0fc620042bb8e2b0ee21e9c38386fd11a2257447d84a3248d00be0d18687212618bc0e18753052a48cc71586ff0e12424c31787530fa6424c017862d0ae620044ab402f805e18b29c9c05500b638aa8c7c67321df41cc47350e1921e35ba806c42906f53f9e43d850917613f0e28d8ce49e1f222c41d939311ce2cdc701cbc30a364382644c05d03922b8e3e18ad590f638ea26fcd2911c9070e34384df1912070c2c686710cda424c3178b2f0c592abe1a2849509360b12549c4b10c2e344411a4a69978a24324bac23311fa2f0a368cb55179619cc55c896912ca2ca4418839711c22ee47a78d03078a2674230890c8b9f214c4bd41c399121a1c4ba908303862b547e186d10b9d25d604f900c8387070c35f448b906e20c475a41c399121a1c7159233275a450c3b884df1116017437287a70dfa1c1c2e885d91e1e157c03580ab1cc2424c46280bb0a5629a442e8c4701ce09240e1871b1c0625d41578ae31522)) (q (ReplayFast.packedGroup 6 0x147c65084fd0a922c146948039171f2e3c3ac81b4904f019416883ab0a3e01746508141210605dc0d181a511360e0417e90b915fe35148ca43ab80ca00bc34387a10586209c841819f034a334c1d586750bee49043d082c3005e1f9c1c0803919f60a543ac87d3127933ee34386328757209c0d2819f02e2420c03287a10586070c343866528fa0eac3e786ff0c5600e47d043ab904e05dc0328ca10f420b0c1d584fd05a200bc3438fe70eb233ec6798fc29fcf27bc6604cd380ca0b4441381770a3606940cf8171210632843d082c3075613f416c802f0d0e128c2a28b011a062ec467d8db919a53e862cf8dd190560dea669c62f0cca334c6db4db98922083a67dc7a100ba0a543ac87d310f624f44cc87e712c617dc8fb867497631f84182923c904f01943d0816b19420b0c16c802f0d0e400433d85f71eae209c0929093035a188c2cc80670b2e1f9c35f837f06f62e4e233880303be3124371482780ca1e840b58687005e19ec2fb90011eae328416182d9038606dc413800f17262ec418287e70b2a36da5d8cdd10b3e1c240da87590fa63f3a5c9c7a102d6003c34381b7005e19ec2fb90011eae0dbc01d846903c21af46db48278d0e01943d082c3036e05ac017867b0bee40047ab83778b2e063614a81b482d700bc343816b03190b0e0178687034606346a1406583861a1c03283770e3e209c095842f17260b7416181c3005e1a1c03581a31a8617e433d86790ee21e9c2bb87c1208a2dfc31589d70a9e16e25c9c02f0d0e430c6dc8b6f8bf2350a413c1c306ee1c7c032805d005e1a1c4138b9305ba13f40ba8fa1106a33ec43d8bb10f86040c5bd8b8516fe2dbc7a78d591a52143c28a854d11ca0d4c1f483c49f43017467d8f0790f634aa67dcd6f13ce244c488916518212e4e413805d06ee01940e1802f1c36146c5c98f0711d22f0c6ac854909fe33ea783c51b00ba1c7c5b787c299f743846b78913122232c635f833793ce41d44be897f0fce11342ca83369727070c0328377104e386c28d8b9302520174017868710f616f46058b89188e3d5c33e90830ad615b435f87e7066e426a5c9c05d0e3e1dc43d387c10d7e2dbc8e6887b139324446b7482786ee01940178687104e0b740948b0f1712350a413c429005e1a1c86187ad0a7617e45c98d4321262c3a1bbc06500ba00bc0e1868719e2360470f8827130a2c3c0bb842921264244198850d196e382425d8f07196227241bb887b1349261685c8b05160e34a468e92d920e21f0c3df87190eee19cc5aa907311ce23a443b909c904f33c41d5c68728e10b0ea378f0e80cb01743ca802f03861a1c02e8065058619ec33e85f91a863c3c1d58b0f0852382403390928757226c1d587830eea1dec70d84fd1d662c145838d291a3a4a34473923f17f90b0e0e1871f00ba05d48418177034606949778783075643a46d5406583861c7c02e87710f822e145bc89a3144a341c032814102ea420c0bb92ef021a0acc008889b181e26fca1583fb07f22114065938480cb1dc40e1871f005e1a1c02e80651e1e0eac587842921260cc420f812905ba0b0a1d5c71f0f82226c28e8b6f181d01960e1805d0ee21f045bf89d7005e1a1c03581a91a8602442fc86790aee1c142dc859f0a9e209c3158cfb208a07243b589e10db6255a017c1c30d0e0174445802f1012232c463882300ca20d441d83ab130a3e846788d430e3e19dc3b887c1170a2de46ac8d070a3a50ac2a4854b137e211422884cd094e3ad27d0c98503860174032883b0d0e3c3c1d581c300ba00bc463806511961e5438f851d16de1f043ba877b1c7248fc8388bfda0e619ca5b7cb8516fe356469493af0a92152c83884eb094e50f24c2c1c300ba0eac032883b005e209446388cb02ea068c0d2852b0f060dfc335c4a31b59199e6ba8c6e8a8335d43e043ab96de070c02e8065107600bc41087e107561d4c3e987cf12be255c25e8920875732841688b6f03860174032883b005e208c4108825118e232c3f087e50d0e19ac62489850cce1f3433b8d4304da2ff478783ab0a822574a0f846f1241150625b8c510a8213a2787c12b28d52ff66a182d905a21af45fe895d096e0844034909327b52ff64a886dd036a0dfa333c02f10421a1c3eb89570cce48cc36e862896df00bc41086870eb227d462487d726ca255a335c1c300ba019441d802f104a1a1c841866b033e068c0d2862b12eb00e41bd491b9b02519416c406580ca0b6401788c700ca01743cad4651b011b7e3c18c0e8b7b0174605863280cb00bc46380651116070c02e8ca10e3e4aa4607408f90f613fc68c88e080cb00bc46388cb11160174032808f0a3a13f47d08548811f019401788c71196202444581c300ba023c38e8717213e1474105850116022bfc5828d031a0e34a447093e110e62ba45798b29178a2f444dd8cef087e24ba047c08f0256019401788c71196202444581c30d0e017428e909f041614045808aff16062c1462c8d031a8a341c6878d9f1a5223849f0887315d218ec6378af3161a2dbc58e8bd1058216f42a78633052a1b9436f891b0ab62ff435b81bf132e1e5470a822f12d20a9412593ea9237007c81146df93824bf416842c18582161c37786f513810b06028804b07f5082e28e8ce4811f04ac017882503861a1c035808b085e0dec0db82fd2105) (q (ReplayFast.packedGroup 6 0x1743d88d331add15ae35e87a90f4e15cc28f88930fd2516c3ef453983860174032883b02322dfc69488e909c607243d4947b0f4d138e032805d038620ec08c8b7f1a5223a45c28d590d0e21ec28091ef19f236047e190ae892b19e4316862f0e0a43e40e4416ba106070c0178687001e17e40b586790e0a167c3f0862d0ae61b6431743ab8e3e022c1b7d2190f8102d60178687016a2e2400740b58d0e386c70f81c300ba019441d81190e3e12c4a1b851b005e420c28680b5215e147c045800d06de10841d58f590cfa1f8c2bb8f570b7e16f46cf8bbb11d10eae02e87710f4e473452586bf09c63e5c2de436f862a019c1b0867d1f362ac205ac1b1016a016420f41f5a10600bc343816b03e9046608c8ca083eb003c02d867c82330b641b78687005e07d484f850100ba04640e18065107612c404586171606343c24383ab0ea60a54919867b0cfa17742fb87090b2a1f9c3f482d1092a27bc7e744958962140430b8b03155a0d8c1728361160a34a45808d0327c2147c29c8b55092a31bc047831b08d3109451b43ab83860194258808b00ba427c28086171606343c243883b155a0d841b18b051a522bfc6fa8b0118b20dbc16884690a3e4f841d58e371f22007405e80490be10eae84f850100ca185c5828d29038611a416884b101162c0c6878487155a2bfc6838b011a060dbc0fa81190755121e38e81bf04690eae02e81c300ca20ec9f0851f011612c41b0802f16aa0eac3b884951382121c40d908a892b12c41b0831506c6226c4498c6f10e60bbc17587fb084a265420f8eb7223e0e6423a853e875700bc343816b0cf60eac33e44698d0e00bc0fa81190f4240040b5867b075717dc7ab863286ef1e844f78d0886df0b4484f850100ca070c16c82c38962022c30b871703da344a0fad09f0a0201740e18065107605040ba908302ee06347e1801116022bfc5828c591a0637d46a28d2906d60dbc44d889706ee1ae40fa82c3049a092c5088bed0fbe25ec439899885870b0c6fb41f580ee0c640fa858100a50dde02e817700ca070c41d909f0a0205040ba9083031a3f0c5808c5915fe35145828d2906de225c44d836b16062ab46878d0300220ddc12583ab10f621cc84e93d700ee31a21d5c24b049e0934280899d13324d74480871d09624ab21bbc17700ba01940e1883b213e14040a08175210606347e18b0118b22bfc6a28b051a520dbc44d8df51a060ac470a8377133a2664366874721d90dde0ba805d213e05dc7e18b0118b21404142818d1c2a2bfc6fa8141056201940e1883b210635145828d2906de226c1b58d03002221ec439909d14762d74087879301821d1c1f98a33132e118c805436f80ba0dac00888e107f20fec4398ee104960304142436b9122219c470411980ba00bc03281c3107603a40958125210613f416c81ad01160dac3ac84b105a21a1c849803d023231244fa8cc10fae147c3b892330c2e1b044888b0115fe2c0c7a78df51a0e2ab47ae836306c20b9c1748315210e0dbc44d92130636055454989bf0dd241f21b7cf7f183e3ada1b5c4b110f6185c5808b03160a3d3c5568d2907920d844708383062a0f9475b42c38de60ac2108c495093a34fa0efc2f7078906d692f81f107e506960f48232831b05d428d817680cb00bc343805d00ca0b4416c83ab0a3e077c251818d0282420c0bb8171033e068c0d28bb1113636e42a58aff1a8a0fec18a81b50cca25d43e841b5836a1f9c2fb923b0f8a19d20dac315036a25d431941b5852a1f3c3e289370e1d06360ef806519420b640178687042206343e5867d0bee17e491987c51a863c3c0da81b7024a424c16187e7067240b2161cb9303c32454403418d8422077c0328ca105b20b0c0d681b106de06341bb81c30b3e1af43cd816b001e00ec23481e0831b0b0c10880650b2a0632161c21100ca1a1c16185990b2a424c14a81b716de5082161c2110d0e00bc03281df19420b641b587e70ad60b0c33d81b7024a424c31180670b2e0dec5c986be8ad71f14330862886d700bc0e186870fc617dc33d879b0f8a167ca10800900b6019c816812a8423077c032836b104e08421b5c065005e070c343800d0bf205ac33c92330f361f343e486dd1956167a108c687005e0b641688d431eae1f2c33e862124661e6c0db856b06d6003c03484910421209e032802f03861a1c3f187e50bee19ec33c92330f3615ac2cf805b00ce3c3c81681ad1bbd077e02e83ab00ca0b4428f8687104e3e847878ca109fa15245828d2915fe341c66987e3005e077c58781b711363f9c0b5867d1eae2e3a0efcca105b200bc3438125212606b41bf838100ce200c40283030f9619f40ef862324661f243714fa180ca06a46a182c30bf248cc3e287cd0f92508436e896099a7209c03282d10756147c02e8ca10d0e3c3c27e854915fe341c6698f591f422c3c44d8fe69eb300bc343816b0cf619f47ac800e9fcf1dc43e687c9201d3e863438f0f05b20b440179093035a3e841bf87e700ce17dc3e54fa18b320e0419c867d00d20c4c3cd84470421334e02e83ab00ca0b4428f8687104e3c3c65084fd0a922c146948aff1a8a070c0088125161e06dc44d8cd31f420c5461b4fa180ba0fec1fa815b02aa0e246348cfb011e23843ac8877188e31bc40487e699f720d4a3b4cd38756017444d806505a2) (ReplayFast.packedGroup 6 0x23d462a888b0f7e2de468389c112461f2e7e2895e8f9310cc3498e128f2b146c0b082b28ec721e401747398af224ba396c9f313da140495346e185120a0c05f8262873f50142a440639c3e018c6c0433993f20cd63538e1280c733c4260842f073e0e0417f82fd06fe1cb435e873900c6003c08b876312ba1b847c690a480c71ce435e84c107020bfc1bf833500c60ce412386e1266e3c02396ccf1098210bc1cf837f07020bf417d82ff03ca1cb47e282468ec7127441487e7068a3dda396c06309360854386872d12ba257c49089f28c4710bc34990d4873f1304678842f0c461d8c1cf8117024e360416c891b033e06bc1bf800f1f8a130418a833500c6019c19c8793048e0e0417f82fb08da1f9c846844d0dc219f44c1826d12ba276498f459d9b2a239c68b856b8a961524228847909da34e21cfc91b0ec6188c2608cf1085e0dfc1c0831505ca0bfc17d839f0fce210416c8e1f1b021e540db8793005e1a342ce8b05160e34a468e87c30f7e4b642b587190eee463a2ced08d0a36130467289e7066e16722b5c8970f861efc96c87110e321ddc2b58b5519f631bc43a88e91772380c3ff89e70f3723fc4b047938a3605843c947958a3605048418793913a1e041fd8d5315a10e7e3b1842f19e213041bf8339001e0e04621839f07b91d8e2608cf1085e439a311c4c119e210bc873842f19e2130416c8795202a250c00781170736188c65b8e6f191e1a1e17f8cd88c470bec311463f85f624fa311c4c119e2432a2f8c289050a0334657458190ea37722b8c5510e3a06fc57244e39116226480c8eb6857327cc2b842119136484c0eb88e483eb07d415c802f0422138c0fa85f10fc600bc15c82110d1a279c49a8581139625fc6148c19089a40bc61a859788ce201a2c0c02f057207d410894531cd6279c43e8b250bce222c466810909fa23948d1858117863d3c63f8597051235641e68fdd0c32185c2a6854908ee39522f8c02f057207d410885bd28a6138a2f3cf1b0ae1138e4f391b48423279c489890f122216f48b281c3266630641d741f5857200bc0fa84e31226243c10885bda11a279c69f8c171d59138e0fa89e7005e165c38f84e28b2f070c6c0458198b2468a2b5c5530aa252522b4cfdd191a13c2271c10910fa13f469587c31bfe468c41a8b8518b23d3c63f8d5905120a141e686190a9a008c268847706a50eae4bf8cfc8423070c8b241f58572279c1d58913121e244484693331a7e318465c916512fa25fc29e87e70d7e08440fa43afa11a34fc6308cb912fa25fc29e87e70d7e125c2b443ab805e0ae41d5887d23320ebc4f3897f23122564604871f1a550ebe4f38c610ae2222c78d895912ae128c388872d2862462483343ab93ce1d8c4d642b993ce00bc43e87710f5a1e9c35f891103863c6c15c94350e22306467f903523110ae64f389cd0ae1070e43e84fd0c7d06b6039815b03d20c6450a41258a0604660de8288816b3ec42ac409b85ce36ba032ce691c661aec9ca85e7057100be08c809b025202d4032805d025604948419093038620ec0178687092a26141d5867d00ce06b470443ab80ba1dc43d386bf139221ec69642078962185c1619432816b026c09290830232019401781c30d0e01741038d81011602d2103c1190b7a070a04dc1c300ba0464032802f0d0e026c0ba89411b021c7c05ac83b096250dc05a820706de1f042bb8b85061e23f46858d59046a08cc1b0861708b61bdc0268e78840f12c43b8867d0aee16fc59588fd1a16356411a823306c2185c22d86f3098e39da05ac4b10a3a143c3d6867d0aee0eac2df8b2b11fa342c6ac823504660d8430b845b0de639da04dc1c300ba0464032883b092a081c271809b016a022c2f8943706de33fc607851b102a219c4398bae816b026c1d78e1e8137138c103811900ba019405a81c30d0e1c6438f809b0b022c145838d291a3a4ed42b58e1e89c7081c08c8065016a004400581c3095612c4252859709c60ebc74d92d90e322d5456e824d25a1165e9a78064875f081c08c80b50016138c3e14207838600bc08c805d00ca125410385970be20eba2c0c54b0a9a146c2c08e1e8be304643be877100ba01940e1883b005e1a1c04584b12866152c0c682a70cfa08cc2bb913514dd165e0e1802f023201740328495040e20ec67f8c0f0f82210c5c28b7f11fa342c4eb83af011612c41d585c104660d843fa86f703d24fca2c0c4fd215d0ebe02e81c300ca046424a80b5001600bc34389e71ade27240d08e1f0d7e1e9c7359075197225f44bf89a1075e2614319803907bd081e388871f13ce272487081a10d7e1e9c73590751a7e32e44be897f0a7a1f9c10385698b2a1c3a24ac51f0f0612546d5871f28c91256258946483eb165441641a1922635ba0b5c7a7034102d605a9083005e1a1c0b5800d092a3d6433e81f50fd21f8c2cb8f570d7e1b042b4856b039218ca2b5c05d023201940e1883b0d0e14043e191ef0e26360474d8b55179615ac857887b11d22ee45e18d031ab226742a684ab121915ae84e8e0311cd15a6343863309c6072224ac1190ee212543df45398f4e42dc6b7449582d6003402e8119016a019484181c3107600bc3438b8516fe356469489d711d2239c42184950bee14e4319854f0ad61afc36e85690fce20242c089410b8216f638f8d808b03)))) (q (q (ReplayFast.packedGroup 6 0x29c447a888b1b0a22f4401877f081a3bb64d28c1912c61efc4ab8b79124649ba206cda111ae3c6447a88bd0efe1efc5c28d5909f64d0c20648d7a0a2368446b933d00b929c66d08eed1b423c6420688d711ea22f43bf8f0d0e820f641cc87bf18122e144b08d59095629c44874f0d810a479c51b440d9b42235c02e90511c4e361445f82ff0d563d64786840d07b13d6620583d89e1b368479e837b0736355208cc40b0662336407481191ee53bee2608ca507013b9e27d844f0a1a32dc1ed87830f7e2dec5c28d031ab24bd42a348d79b42058c47a8da11b0a0bfc71f8afd1a8633641cc8f4a827f09dc994413b8276002c09f48d591ae1f9446a4b8982ae2e22137c00d04dd3ab600093ce97e32fc46b74da789ee369a73cc6b7292d3226644829488e71a042394dc793ce371a713cda111e9382641d943699af335c9c34d8d8d063632701c9e7229537de4f3929e9bbf10c486a4ddd8cba3e52500cce71ed11cb639689f88107020c5004dbb8a3636ea603c683180d36be212936a96e727d45b949e98d2a27a21e8c3d122f127fe4f789fe8e6327bc3984d9593da46f25f1c6952151187630e8be296cb25fc5b24339886a0ce2085c9e7021534ce28490788dff1bfc7864d2391364c3a689c10126a934264e591048f6b1ed46d04cf989fe4dc2669c89b2609333644d91c898971dfc7cf4c1f82a648aa5d8c4ff1f11254e03590a28cd31a0c33447d184a23b9a1a9c7f106a5195e32b805c8e872334916430f919a0c3a09ec13d1c350bb606582ec84e7038c13944e789ce262a236c03708d90d7e2738272837313ec69141af8aa620e42e0416380c64144478808b02c6128c35381b90e3e01743e4842511ea22f43bf87bb170a23f4243910316f2341c5bf89d71ab2342c5bd8d03117236144458ce106be1d0c4ab8803035d1d0e3bf892309263a2c4dc88d3089a14644b186e5223e37ba1afc08b0946121c38f910b22061fa44a98faf135a414c2a38c4b0a3233b47348d9d179a2a5c48682f9133a0d7c41992fe8373058c25187c920a21a9c21288f5117a1dfc62e806311e21c7c0458bb119c21f045c288fd046a08cc0dc8c1f12ae3a1c47886a7117a1dfc38f87c116f2341c5c28d59111633343a186c10fa23a2c2a389bf0df2122427d911e999b049c02e8425199a3dac14982731c35307e0938d85084a200c51b4163884a23d46c2905102c625644018425035f06bc51b41639b0a1fa43e486a7117a1dfc445806311e21c7c02e892317621eec5bc8d0702c63154745416381161c7c3bf87bb170a23f48818b791a0e2dfc4eb8ea51a162dec63f84b12216121c1198e8b137212042898ced15ba39a46ce8a43152e0be41af88330d421f7c02388451ff603cc0b14bb192461a9c45e877f111623c438f87c116f2341c74587d198aa386a031c063034e360450181a708660cd470f81a7176236043c08c1f0fa12a4e445889d14670e6c737491b91d2239c43c889d005d138e44d84e2834f387c0d380a900c620ec60f82d91b02246c6558a330ec62a4c5e0802f1a3a522c3df4a9394662a4a655c9e71c4d32362f0861286d720ec1b593b52252225c3424c1f8486069e0d38d80947714746d64827933a265c436897a8cd7106402f89310685069e16c8a3b17621e0460f8433104e30240d3866b0a1a315428d8efa9887147c6d64c1f94760b6421980631b024b747094bb180c61f245018d80947728ec16c4b9390f223925c4c0f30bc6193432586110f0e511a5b7d41711d128ee4138a3b16de045c0938c090946360448d89e712fe2e244bf850d0a360e6413684e896df28ec4138e1f16de36025c7d06919f92dbe60484a3217e279c4bf8b6f1713152c5838d1d1e56279c4d2894929121efa5b7c51b084a080a5adc86920dd28ee51d8e1e95cb146c2a54a3b904e018c25185010a9a2c045828d031a5225043b18d8093b325049da88e911ca266441889b10e8e25b64bd868517d1250643390bb11c9209e0318e1f1b020b6441390bf1282279c280896d14761d8c5e18bc11ab23474672854d1d361f0c3df85110a2e12ac36289d88ec728ec5728a930ec623a2572d3b5107620c46998c6f160e2d6c68e87c30f7e1b143be872292db387c6c0882705b2018c85f894113ce219c519883b12da239444788910d1a514480190ae92db219c2808bb917862f046818d591a3a26744cc8ce50a9a3a6c4b687c29467219c2808d2b11d22ee45e18bc11a06356468e899d133233942a68e9b12db1efc362896d0a2e12ac4ecc77d128d250616c88271c3e360403190bf12822764572895f12c224c45194ae58f3628ea549c7810f7e42045c28b7f112a35646948d32947728ec43c802f0f021efc5c28b7f1ab234a46998a4b906225d251dc501133a2fe45fa8d591a5234cc41888e8946723fc280884110ce1f9c4ce880317f22fdc5448d591a3a33947e18425146e03a414282a10f7d2766388874113b220ec4338d2a93b31c443a0883b0f8634ac5c28b7f10f235646949095005d25d644a88e69283387c6c0882705b242fc713493f91163182413c2d91b02018c96e87c90f02209a480d29725ca1afa413c2d91b02387c3e8c43300c64b7402e87bf16fe3a945c28d59144a268c3e488f5111631549c587d1117a3c0496d81610fd20934a24900b07f51f4603192dd0866) (ReplayFast.packedGroup 6 0x19345a4cb49178114862908c6c895f12bc81952d38bbe1e1c32652d185d6402a956cd0318fe3d3c284887b02120f2430a8f891a66033c26b85df12f648b69168396a55325ec953c5f516622faa94fc70320890df63c6837ca50321443a58c38a48348ec1fb43fd94262af491d83fd00a30144195523b819e0e52916cabd17d948ae9c689c0a43321f4696520d90fa34aa8f5c781181d43ce43d90f2a3cf1a045ea8b82a397217c33a51c9871222441fc51bd8332067403d92cca36b16242c68bd50ebd4656998819ca31f05240a18c68a31320c49cb46778d0219da5cbc681207e02b40078183172d452e20f80dd0831451e6348cfa96c7226c84088e705921dd43bd8bc3178203dc5278d1d16c5450638c8672a277001c5088c69147e1f7c84e889502c944d607591eaa24b39a43dc51038eea1d2c4df50f990a225e2440c881148943ae7918d651bc543a607f8a83913623945dc8bc3178231fc5278d1d0c3206740cc87c30f7e0064361877b1505435643e8e3ca197054c0cb4131826200dc66c50bf871225ea854c9d90f7d42963bf88991a9d120e241892ea147222c26f5095a24a2672847c5df0bc6319276ac0ff10f23b52517c7bf210239fc5c28b7f106220dc037807b069e293c5128d2903320fdc47280eb145d41ee43c8d4ea0f3176c32f85d6910b222c44d8b2490f7221443d805ca0cf116456e5023a41a0e5a80cd3a1227140562fa900f85ee2a64596500189e20a14144824f27ed3a5e18a8e969f6748cc7d7c6890fad3e86463812d11953e7e44588cd11ca345c5724f9ba16e50fa7cbc6110782183a1dac231046a01040fd43b387660ed430c4f95870a143c1fc4f8d921e25827c4c8710bc218527bfca5b1cd23f7c254848104593ce6999890f1f8a255a761c6a10f1a2e363c38b548a07140c255854d02de026a410c42d1b351d9e2168c73117a1dfc45f4335a8461532014c767005210cc19a40298ece1f24207802910422e343b38c998866366a5c6c51b0f0212b49bc4821881e1d9c3e480291c3612b402e843309f220844788f6d0a3a1dfc69d854690431c7c2568441087e06f427c87c316f62e1462c88fd05120a0c11a8231221603cc03a800716b2297c53b81fb0d72098a3b3c821081e1d9c01484ad09f23ce42a64821881e1d9c02e80ff171a12b427c8e9c8ecf1d9c2078821171a00a42568ec31b7627f2410c029081e3264256851b1b762b942188f411e1a4b4c6d54767881e00a425682cb0ece326479c854b0a1a147478e93331efe208438f93a7181a3ea469f4f7f810a10c48e089569e732c1c68e87c31e1b2c1c68e8b051ac6017438d87150e3e3cf40a98f23033603ec077806d1b1e19cc77ec7730f7d326620784ad0052017427d854d160a2c1c6b18d1d0f861efc38d87150e3e3cf47628f230ee601e403680ef18c91d9e165840f095a1c4477e8f391e7a103c64c8711059612b4014843f089e017478e8f0d0a9639746d58b03160a03bc3bd87751a1e358c11a823318ea1d9a79ecf190f6b1ed42184c999932021c3454f398e220b2c20784ad00523c0c4108085010e1ca479c8efd8f8613ec77e4f39886247047a08f1f9a122692410c153095a3b140cd845b1e71103e410840f05a9398e73592bc881f2084014840f0956018c02e80ff09f215345828d631e4630cc167808925f12086014840f1f8a12ac0318e6310424d0c2a584fb09f2143428e9333290e24444878c0d250e34fa410c063081e208404480290956398c02e8b051ac62c440ce4f0d8f5a45947864f1d8a1a14743d68f0da666349469f4821904200a42078fc509564d0c2a584fb09f2143428e9333274e257c6068fb3181120865828b071ac634743df805d00c600a4207891d02a6066407f84ab1cc63f1422787710efe45944109333274e303469f4e6380ba053c28d8ae515fe2c146fa8d6325f24d1404493890f02247266fcae51a2a4be25b1c7c303361c64541d2a30ce529c64878827a74e272c7aa48218956110427d854d16022c145838d031ac6347466b87bf0f862fa45b187790ee61c8c3628826881f10c447a8c95111600a4206843100c604b428e84c100ba103c4af88210f8e0bfc2d1815314e20dfc65286ab059d29c6491831507f62b3c1678c011d151f1e1bc8381093a3c72207c029081a1474388873f0f862e146ac854908a2152a206c4c10862018c02e8f6d11ea3c0469282ff06f23bec78f86ab0e7d00a66d0840d14e2103c47a90510d4e37e46d08d8505fe1f1c01488b998a20e641ec40299b0a0bfc6d08e2d07020de410b80291cc51f1e6d090510d4e361417f87c713fa22f43c8888b02a21cfc2608c551c5a257c074892325020652207c40d14e241443538da11c4e361417f88bd081e1f1e0358b8d21d5103e713840d081e0b3a3cfcde90899103e20684ad14e24144353844f07b637e421f805d1b0a22e43cf82cb09f206f43e38a83082a103c79e4a8385fe201c02e90510d4e368407f83db146e0a2401a8a83026e343c06a914104591f1e07f88ff121e0a245418a85150e343c6b18bf7090e08d411681951c9e1c5c0238e988f3f3f9448a879f0f8e337a538c40d1b42058c7f890511bf2389c45e8a7100ba022478682ca9ed31ad438e8f5983f608ca786c4ab09f23a7a538c0890956297246bd367083d10366d088d71e32)) (q (ReplayFast.packedGroup 6 0x298458993851aea156464187be997721f438d8f8509fe185c5808b051a0634a415b89d988822762632c87d0d1a2c3c2ed854f18ca07d427f854d16022c1463f8d031a52183c4ce8999184e23943f6880b2501319628e889b188b50142a541878456089c03580550e3e1c6c38a8711020202140368079030e32ec27f8f970332311443e8c65167e31fc6ac8b7b1772152c3df88e50a1a222c4db905d13ce05ac78d4c6590fa319430c861516f62dfc0648f4f1a5231a45088c2711ca2a743f7880b2639417659f8c7f1ab22dec5dc854b0f7e23944db8cf6988b1a2c4f985d90b123c6c6224f9780aa1c7c38d87150e22291c6b18c7f16fe1efc7d0868b0166176c007854f01760cd47cb4fa19ac62dfc3df8ed11782291c63f887d184e186430a88e50fde1d144268ddd90164e1a67bcb651df132ee080854d16022c145838c7f1ac634740cc8c658f7e189c30a861110fa153c34585da8c4f032419ac74518c9061e08084fd0669015638f802f00aa061c3138b8709fa03f467b822704560cd2313ccbb0e3e061c2c68055005e1a0438880e91e6233dc0358ce70bb61a7c2ae86271bba172a67bc4fd23be0674114905c99771c4438f805d00aa061c2c4858d005e1a047d080e91e6213f467b806b19763a145c892c70a1a279c37e89c9182133de3408cf69f431c4438f8055030e16243408b871f4201ac67b4fa1805e01745c8875e970f162482285cc84af1634017860d0bf201ac6aa84b1209a477ca30418780aa1c7c3408711170e174412b86810ba2157c6de81870ce936f6017805d211a038446241878d021764035802f0cf205040c39223207e078c28d853909fe35ca5c3c71f0e2218824c3c51d2831188634085d126ea2e1c34f91431c56095e30f81e18c42173202ac71f0e22078412b80548c6b450c71542578aba157c340802f17aa18842c685d919764e4c33c87712286423412b88c480ab1c7c0f085610aba157c01786810e22173430f86350fce162c2ec895300aa35548bd8fa1130e40fc6de8e7ea2f705ec9ed463583c21c7c2e6855d1c52078430f871f0ac215742af802f0d021c442ec806b00aa355431a8771228639fc0a788c5207d18d62b0855f0d0200bc02e87010c6a4eb484680e10d3d015625880af272601543b891430cf236b428f908c83c31c7c34087110ba2176c0f0858d1aaa2f548bd41e18e3e1a0401787110ba2176c2c685890b16488c5ea800f0b9a18b401691b5208a17dc3b581e10fcd522622e890ca6d72c4c5aa936b0ab151fe43c88e5276a22544478c5715d218543078b0d020a15623d7cb25016e1ebaa3ece6b19f92b5656a87bea8f725fc78d93390f5633f2776c90f1dd951e63408f310b1a060c33c86210ba14ce64a49338a8ef243c9d393399cd6179a507d3391ac63b445bf8bc1141d51c6080887d1bc151be85f8adca8db22643bf9080a8d7030c2f9546981fe109aa30c6810b12171c8228632a8a700ac37147618d02450c2ae8761170e1984315545189361082a23c895111e31baa1bcf310b9950d67338bc2a65b20c49964a0fa76a3a6c85f909d11ca239c4338a0ea86303dc0ce542391ca4ed48c4886718dd50866a98c02a83f06dc7898e6083471a644a181a319cd479e340860d0bb2176c2c6855f118a479a9fbc78320aa4eac83d8e7f170a2dfc449888d27ed505e4189080890722643bf887310ce1a145948bd70ce63bf45bc8d071372120c4df506b9132054483188e4830f061c83586810ba14fde0a18a4f1a524d149da8e8ca4f7016493d53f399760f72990c37f2642175a9eec11f0c594f6e3408fc70ced4f5e9b3895ca79f26c44c953ad8fc623140be85fd0cfd4e8696880ed01f24e56951938d9b1e01b40cd52d1833a066403c92a2a57b1a2c60952af92be39ac7adc7350d7d12be257836325a20d826e4c5011d3d277e03892ae8e5b1cb427f805d0202054c6bc805d0e5a21ec08081530332291c63f86150bbe18642a885551c2213fc5248d0f1ac62c147a783cd09e60f245bf8d9f148a3944681851d0a2a0fa472a8aa913be46b42a692f515b9277e1678797010e35c438b835304691f561448e550c311cb60a9805d08623d6c280872d01fe06645238a451ac6316463f8e51160a0a24142820b1c261aac20681bd0faa128c25e8c510a8a131428a89df12923c0447a82ff100e37242a78a1f0bc618424efd16508624af44ef8c0d2717139473a47d580ba10c470986ab27120de41c0805926ce1f544af4f5b82a60b1c043819b1ac62dfc7ad82caa71310c417f8f00a70f42fc6375385820e03d463445058882141285fc71b0e2a2d52282c2e70a0a266485f83c4a6f3226c3c1907aa6e313344df536b83764e529b3c49d10520d129b2d23d0b1617529aac0ab269f0bfc1c0533d906220dc3ef532987f6133c1fb530f8e2a1c6c44e84b1260a2b643398b5525fa2c64819807300fe2f0c5db908f1b1e28946ac8e5102b2152c2a6864b2372143c2c28add063620c422c835aa60b22742ef87730f7e42045bf8831106e3a94694864d0c8e2d6c0af8eb8a5fb12c438a871b0ce62d548198bc311fa35642a5854d0a2a143c56e845b08b208b41ac804d15ca3a62819c8e511ce2d6c43a88310d0902d630a860f020e02d2605cea51a52193447285dd181618ba5c0cea5170131b6424885511ca) (q (ReplayFast.packedGroup 6 0x342c6ac92fd0a960fbc84e83610fe20d624d3c8e9106e2afa476c54b15ca269c28e87ac831b1c7c05a90030e2206ac02a818d10d221d443c88ed1db201ac04f8e6121063e8485f8c6f0d4a12c455f8f4d1b7d3e863b887110e3e1a343ba877713ce320c4d28957093e273c4e582c501c6430a76cc18d00aa21a443a8cbb90f223b405a90030e3e1a3485787710e2206ac25889a7160a34a455f87750eee320c5f88e1a9907244c48791650b792afe02a871b0e2a42fc339909d2065269e346854b15ca143428e85bd1c36243c5f848ed8e3e02d48018711035612c434687bf1b5a2e142868d0b1ab2061c3d190af1476146c70d87ad17e2243c2de47a3898e14340358e610d4a28ec6df851b0a2a279c3ef87ad1cd216f427c9333274d1a962128f10831b1c7c05a90030e2206ac258868d00aa1c6c38a818d0f7e36b45bd8b8516fe316463f88fd1a16356469486190c2a061c47488e50a9e131c41b8831109a176c3ef8ae918de01ac5098b0d26d615647bf8001004a10fc1ac83ef0659063638f80b50e2206ac258868d00aa1c6c38a8771031a186430a854f0bba1d1485f8d5115c22a9c5868b2d0d4a01ac04f8e61210602ec33d85f511161f743ed88e50ab22f0c0008025004623f4685835925fa35ac19646a58d1a176a0c6cb3f18fe35645dc818c8357400c34681aa831b02d4801871f0d1a1c44472818d035710bc0558b0f0bb206dc2c5937f2105063605a90030356222c3b8871f0d1a12c42a589b7031a42bc5728e1a831b1c7c34687110962152c0c6867d0b16162433d850d013e39844a780e301ca1f9c35f891504ea1a9436b895d093e49ec1628ae508411b5e4a58ce10b551a96592896119c2262213acf1b13ce32d20d5c71f0e2202d40c3888b0ee21a3428081ab0962152c286818d136e19f44f385bd1a7e243c7c68935186a201c23384c283571c7c34680b5085e02ac0db82dd02e9061e34686170a9210bc055818d036d02d6388871f00aa1c6c38a80b501d206ac43e81870d1a09d408a84fd038605d42458b0116f62ee430b87bf11ca31943b8888b006a1e8c33d448b98b23d3c63f8285217a0f3430c86150ffa15643a6913284eb1c7c0c3868d0e2207d60498b08830f015405a81f5030e0024006813883eb01540d580b501d23e847e841ab8e221c7c02a80b50e3606ac13a87110e3e015405a80b30e3606ac2c6800f01ae162c34581890916176c2a781f5086a045416e813d0c1246ac61a8313247918262d188bf100a48f20fac71f0e221c6c02a80b5035616340fa887b01d2061c352819c89171c7c0c489ed0e22015405a80b30e3606ac2c6800f01b207d427f80e900d602ac7428c830a3a22fa0d5c1f509fe02cc34585d90ba201ac2a781ab031202ac6aa80bb1f8106ae035868b01d24e944798e13117e06ac28e8e8483eb1a2c4f9872f0bb23b644798fef035610dc45f40b5957e015438f871b0e2a1c4436b887d0916153c476868d18ca12c465d81f5134e2c4c6ba87bf1b5a2dec5c28b7f0a26316463f88fd1a16356469480b51f62185c613928d0c124dac27b8f7f2679319605585da94c3129c8fc448b80aa1b5c55f88ed157e1b5c245805510fa1c7c38d87150e221a340558c65161e12b42538a6117722f0c5e08d031ab2347486981f51d6613ac56e93939aea1efa869c4ff1d66266478287bf0e8e48a2530c87d11ca222c44d81f509fe0adc5fc8bf51ab22cec782860f0bba430a245c05510fa1c6c2588cbb11da07d44d38d750f7e36b45c28b7f0a2614646ac8d290a9a309c94684f70915269e5308bc31ab215342a584eb09ee146456e48ed9fa204047d046d7957e015438f87110d1623b42ec85d10a9e269c9c984b10dae2cfc9ed81010e3e1c4434590d30bb11b5e059868b149e35647e8854b2106366c36b842ca7b71c7c34587110ba2153c02a8f9327b61f8c4878f8d27064e929edc71f25794e4e34585d90ba2153c4d380ab1fa204045238c7f1f263fbe3458ed9257a0dd47c64fc19fa2291c63f81011faa1864308877110e217747e088ee934f27cc0c4887b01563f4408086a491db1c7c059868b157e015438d87150e2216342c5800f04ea27b44f9818910f613fc7f789a7190623b445f8671242a3acc3ba8b050ce6358c9d09387815606da4d3c5dd186a176c0558fd10202269c5234c8389fe21ec38f80b30d161c6c38a93871906266425684a7223d3fbe34585a30fce17f47f792150ee21e0c7dc4fef8b461a2c7f7538797f22fdc6ac8d1d1d66312c3df531d91fe3f44911cfd71339320e27f8f850a9a1dc4582867b1ac605040cd908284eb1c4438f872f04ea2584641895684eb13fc43d868b11fe26749d288f317f209d445f4c838e3e162c2c48c828e5f16242c593a5257a3e3439793a6a1a706c46cd46d78a36147436b4f97820e434a641c49311a64e9255fc22b00d6015438f8711190600342c68f97020217642eb868b0a9e21f482e8abf0a9614347d08619033231fc0a08b7b17721efc4728771111626dc33f89e7182f305c300505d89fe153455fcabf0c313e5e38f8c830b1a01ac388868d0bb1320e035871f0e22061c3468c83016617642ed9083036e10d40c48c352579320e38f822b00d6015438d87150e223194039807f197607d46418bc31ab215342a584fd0a3e386a641c87d253a) (ReplayFast.packedGroup 6 0x1c443f188c11922217491e80e105f60bf400785750dba1ec413580e70d0f0b8c7b946098e3e171c2c58589016602e405a80550e2218243f3868705f60bf400785750bfa0e8c36e88650f62112c4c1898111a627844ab47b198a211341bf849d12b91a1e38f80b5017218243f3923d1e15182617f8567247a4c8c00740b3817202d438f87110d161ed40c380b303c717642ed858b0c1223da059c0b90e3e02cc00780b51e7a27cc0c3868b0f6a3db404f805500d61a1c2c585c7143a078c28e88f70d3e49542d1866d04ca0bfc557880712a20de2343c0b90e3e02cc0078055016a061c34587b51eda027c38885d10a9e1ec447787bf0ee21e0c0f7869f01b2039433e86870b4523be5bd8c7f0c2223dc2d182ff14a51ec6059868b0bba1ec42b18a1d0d7e078c34f8f248f63168c2ba86790cea1af43d8869e875b264ca44899883df1dc43c188ee817302d438f87110b1a02e4345818703dd02e638f858d007a027c05a871100aa1c6c38a80b90132175c2a78c5f075a21a45ad8fa197722f0463f8d1d1f3f0cd43df4c5f8846060c198837f06f6314417f8399118a3ada1d6c3ad0e221c7c05c858d0132175c2a7809f007a002402a871b0e2a305c62f8875197607d278fcc51021532ee04f80550e361c543ba8d75113614743398beb18de3924473941917862edc25684a71ab232ec6838add0a92206c26689ba9c931474408880d197630144dd8979099a135c2a48e4907e932ee5278a2525a20fec07d92a298bf153c01e8009066a31fc5dc8e1903e9305e04f871f00aa1c6c38a8879066a31fc59d8bf5177223945458b75913629a2545c8e511d2225c3f6931a94d3264c4ce8747099a23b685f935a866b186430780fb01de0cd21d6c7110e3e02e42c680990bae153c04f803d001202d402a871b0e2a1efc5bd8b8516fe2de463f8d031ab234a468383ad0cce07d443c88e511d21864307889701f603bc6348a1118de1aec3f68d1a83eb279c0fa86d90aea46649d3466794c2226c28e88e511ce152c2a489c1137e21d4256880d099a3ad21d6c42303060cc41bf84a318a236b42868c4c867f313462841f593ce32cc65a89110ae902e604f803d0e3e015438d8715096202140d580b9067e23b45c287bf134e07d443c89e72312199a0fac8ed167e269c4748831267a1a140fa87450ce50cfe4d3858d007a0034420886916b623940c1888b109a223442589e714d21efc3b88b7483eb2a2c30a80fb142102e602a87110e3e027c01e81ab134e02142c6871b03ea51a41d68b37108221a4472888b109a223442580b90fce0cfc73582750f7e29a65bd8b8518fe340c52786151332264c9a280ef09f614bc534433fa74e255c47f87bf18be264a05cc33f01712cde04f8055010a06ac25888ed147f2e143df48ed934e293c685819d268a2afc0778e8c875b015404f81ab134e02145ad87a30fbe1efc73f8b85028a293c9a641f580aa1c7c04f803d0356269c04284b10e361c540fa8b0116062c1463f8aad1ac62a2c55f819b268a363c0038a110ce628fc3ef877716b605920fac77100aa1c7c04f803d0356269c04284b10b1a003438d87150c2e152c28681f5167e2e144768183151632ec78f8879075a2cdc82a8c16875b269c65d8f1f10f2131c286877109623e7c4738831075a14644668c169f3f14343b8888b136e305e60b867e9e3f239447489b710622eba65dc771108221a4472888b16eb180433f4a8b934e000c077819d14922ab455f8a8b10d217a430a4abf90620d8440b88e695171a145748673161a1d1454548ed80aa1c7c04f84b1010a06ac2a581f5167e185c26389a70e361c546dd8515157e2d6c3a287a315d20eb4586800301de2a2a3d1c831112e239a1d6c0850d0a1f7c5318e33142207ec22d9345075a08b20fac9a7149e342c0cd819d268a02f41548007142228fc0b28dbf16b61f7a0d5c09f010a12c402a871b0e2a2f0c5e08a4f1a16356468e819b033a4d1430b854b017a363c26380070ce628fc3df877702ca14541f68e3308b20d6204fc7110e3e1a340fa80b50e3e1c440d5809f030f062479e409f8e221c7c05a81ab0962400c346809f215e1e8c70d8b75178635640c3850111d92dd6388871f016a06ac801868d013e42bc3d1817509623c7c5ba88e5111619f42ed85890b1630d435f87e70aca253a5bac0550e221c7c05a81ab2006269c346809f215e2d6c65d49a790ea4a6a3d1c4b100aa146c5728dad160a1ddc694818d957e21d44d3409f831a1c7c05a8711035612c4346806b013e398484180bb16ea3c7c3d1867d0cf6253c2c4858b01c61afc3f389150fd23e7c7d0851b15ca36b458287771a522afa7d0c05509623c7c05a82c50a1a386c2a58dad020a2c0c5828aad1a5236fc55f8b5b0eea1f7c7709165153e0d6422782f89f3f127c109849112b91e8e0d887a29e3f1dc46d68a3b0a361eb23d1c88b16ea1c7c04f90831cc201ac05a90030e2206ac258868d00aa1e8c3b88fa110ba03946a58e2b0b161f9c4688f1f10f23b644728f9f0e8e2ee470d8d030a02266278fc9e7121e3c7a3d1cb750e3e02d48018711035612c402a87bf1b5a42045c28b7f0a3620dc6858d591a52386c0c38b5b0a021e8a7d0c0b507b92dd638f8e61016a3d32415ce6f1d6e19f44158b749e9b400c3524ed9a17e12c402a89a71786))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc48fa8b170a1a3b9c65b89e10f0641546d68b8516f2129c6ac8d07223e2b6a1b8c4491ff1034602a80b310f21c7c0688b01160a2c1c6818d291a3a2d6c54588e516ea1efa068c055016621e438f8589013e1c4438d871506e212b4253822b0452296486187db196623a454588e50fde1fc444d80d10a9213bc719837502964a8c60b80fb14323fda1bac055016621e404f81d103363f5c53440d18e221c7c02a809f016621e438a871b0b1208ac52c90c31966239425384ad0a1e2b747348e3301a22d521b8c0b300aa21e404f871b0e2a152c2a6850f0a2a140427d8add1cd238cc5aa80d111ca2f0c52781dba5a203ec077939481a3015405988790e3e162404f87110e361c54448889707e20fa43ef81d10e8e1d143a480d1033632cc5238a8b0d35034602a809f0166074443c806d00f2363c60b80ef01a21fbc5e088e883a31efc73f8b8500da01e45278d8f01de066206ec09f016602d4388871f00aa1c6c38a80dd03a2108c0ed806b045601b403c85db0a9e0dc443c86611122305c6d687bf0a1e14545bd8b8518fe356430c854d01de4d221b8c37506e2076c11580b501ba0744211871f0b1202cc02a8f1b0cca2c146948b5b19ee147444d88e510ea32ec6d646658a962b94286851d1bed0dd6388871f03a2076c03585db0456089c05a80dd08461f8c583854b15ca1534286851d0a021eb461a85bc86e31c4438f8055013e02cc0ed822b016a03740e88423044e02e42c4858b00d6176c38a871b00da153c445866106e21f8c5838ae5180603fc59e88690cda1994343866719060dd23f1c055013e03fc38d87151da22a1c68e92d105021efc3a486728ccb02cc02a87110e3e027c0e881db00d6176c2a7888b016a02e42c4858b01ba108c38a871b00da19841b880ff167a21a45e08d1d0d0e1efa1b8cf7306e1198643c8fa111c90dc678d85cb0fce216442e89ab07be244417e857483b702d406e81d108461c7c2c58589016601543888bf10cca21e43308f1b03b6172c3f3885910ba26ac1ef891106e20bf445745cb8fc6234413a41db8166015433288790e3e16243308f1b016a2fc406e81d10846162c2e581db0fce0bfc48783df135619be0728f788cc302cc02a866510d2027c34394688b9702cc02a866510f22fc405a80dd03a2108c38f8589013e02e433085891e36162c33785cb0fce0bfc487827507be26ac272898a8b973c6c83b89e701c2172c48889ab10c20f7c17e919b001d19965f880b501ba0744211871f0b16162404f80b30e22015438d871514b2430c3f487e7196623a447287ef1116226c8628a47148a358c63f8df5160a2dfc7cf81db0cc21dc43d68ae50a36509a330c67b0d7e1c7c04f87110cc2176c6aa82e102f5198604f871f0aca0b8434f41db8b12199433085fd129e076c35f4f9f82963e7a862c19b25f2050460f85cb0f5a17f44a781db9aaa0bf42b281db007532ce5dc8bc3178231fc6818a4f1a3a066c0ce92f9028a052c07d8a110d761efc7cf87710e8e1dd43fc899319063c6c65950c39e162ee45e18bc118fe293c68e819b033a05140a580fb14222c54826c5591f3d3c2e5ad88e911ca225c98d4a59813e02cc38f80550e361c5407f819d1bc2291c7688c5918fe2f0452c4bf1816a03740e88423013e02cc05c871f00aa1c6c38a80e91ee60674a348a471da2316463f8bc116b61a1c4748a598c32185447287ef26d64272343c0b501ba0744211871f0b1202cc388805510ea21e465d90b706eb279c5f8837512c1074604f80b9016a1a1c05980dd013e10ec04284b10e3e02e405a871100aa1c6c55888371e1641344728bc30356293c47e8d0b1ab200040cd819d0c2e012402380ff06b208b422c8a5903a14136388871f013e02e405980dd0876222c0578fac9fdf2a745e58c6f05f224344258359132611fc9bb8bf89f83183c5b689929f5b1c7c2c4858b017202d41ef8cdd07361f9c0078567251d02be2c58589015e176c01c8805001e0d1c18885fb0fce17f40be844712c2257433d88d313893c2e2c5858910f21afc4888f0b07be3eb446280af0bb61b642b28e03062217ec2239336815f00b40574fad986a0c2c7d64f0b8b1633741e78f0b0fcd2ac638f8589013e0214258858b016602d402a895111ce23a443c8ab106c60b941ef8cdd0d7e1f9c4888f0b986a201a558c88b15622ab47688d1d160606742a580ff1e361efc4db8e0292a3027c04284b1178606ac5278d0b03361826024836081bb1c7c2c580b50e2218242ed806b12a2355406e83a31116027c05980b9016a01540748f7301ae0674a348ed117822394434887510f239d44628cbb2119037638f858b0e2218242ed895101ba3554035809f017202d402a83a3141f3dcc06c912b28d1276607483a387ba28dc1d19400938f0e6c75b836907b1037638f8d55016a03749f94951813e02e405a80af209a4312477c71b0e2a42fc914851715b91ed602a80b310f21c6c30b8b01160a2c1c6818d291a3a0adc4ec87be8c131c7c2c58589016602e404f80b50e2218243da87e711de00e41a38311001e17ec22385fd074625844ae834311a642344e28c15138e3ee4507841891df1c7c2c587b50fce02e405a83d90746003c01a8a368f6b1c7c61a46098e3e162c30487b5186a1f9a3dac6630ce21c7c2e3858b016602e404f80b500aa) (ReplayFast.packedGroup 6 0x293c6ac81db14c20a2c19eca610a92461c2a6428ba79207762118f748357063438a871b01ba19cc85f809f01660154258808503ba21a444688e5178606ac5278d0b1ab2335c53086170a960124289906706b107760c687150e36037433990bf0166015499689512312269c342418d80aa027c388871f016600dc06e90bf0e2a1c6c339818d03ba0b8c999420f996e16f20eec9e71b164e9c3f3897d01a21afa0c6c9e70fca231c498895f12ae44f424789130986063462040dd8e22037410781dd13ce3f220eec20f00aa00dc04f80b3017202d43ba85c90f7e232c5c28d5914c20a2c73f8141092e12c430b8dad0a1a144c19e882d083e108449b893907360f3c1cc86bf0cb60774007433d80aa027c05987750e22083c2e4828b1cfe050424b84b11b5a144c3df8b851ab2185c53080dd016a0cf4414865b12b9125e46580b9016a1c7c2118c41083e3adc286839b1b5a125c007428b9196027c05a806b045602146d684230a1a147c1b8818511ad083e06e8055013e02cc05a8711041e119c3ba85c9051601ac11580851b5a108c286851f06e2061458b87b127162312233c9e712fa25fc3f3810b12ae124c62884c31cd6399423386bf0db2201a145c20f016a037402a8037013e02cc05c87110eea17243df94691cfe2e145bc8f730282342c683828b0ca63ddc27384230a1a4e42329c98b12ba338492744e799ba32447bb842107be108c18a82e509620d62145c963124626f44dc850d0a3e222c14588d3089612744c58cdd19990a2e3838a6d0cfe217c273420f816a037402a809f01721c4438f8653041e26944f387750f7e2e14527865512ba127c2b384b1010a36b40cd94691356143428f814105161ea478d428b85160b122b3c4e108460bfc2b38381001e01ac4ec819c8cab015404f80b501ba26944f387750f7e2e146ac8a610ca6128c4a5854d1b5a144c28f89ab0caa196c21182ff1171196e04284c328d2113c32ccd9d1b99195601b809f0e22015425b8491010a51a478d87a90e1d194e06e80b300aa3d542e4c7750f7e2e145bf8b791ab234a468384e4841f1f9c06e88c51eaa1c7c05a8cdd10ca17f405c800f092e037402a8037013e1c443ba8dad0a1a147c0c289ab0842170c58b820f010a51a478d45c3888e0d0c7904497894612c42118d5521cd083e35e9143030a0f6c33e8421162e0d0c49d820e81bb037448886bf1226243c02a8037013e02cc05a8937092e03443ba87bf170a2dfc5bc8d591a52341c27288c5105a310419e84b1010a11346d694690732143428f8ba289cb2d6c333449792221afc49b87e51226243c05a8711133e394c24b87a7075e320a24bc4a30eea262c6d68ce10a3a147c462818523e903764888913121e015405987110fce210406e896310b225f44c08861133e1dd422687bf170a2dfc5bc8d591a52341c3338e5315b6123c246851f237d037648787e71082244435f8055006e02cc05c80b50e221c7c06887750f7e2e145bf8b79149e342c6ac8d291a0e199c46280dd19ba219449d85fd001e4dd4107c6590caa1c3c24b945081bb243c46287e712221afc4898037017202d402a871f0e2211341d0886501ba25147d586590caa1c3c10791f507b6528a06ec0b50742210404f80b3017201544d487691ee63ddc1ef842305ca12c40428b3706b201240cd40d1a11a279c83a40378e3e162406886bf1222015432d80b501ba197c38f85c90cba194c2c580d1006e170c27087e709ca210405986870f7e2e145bf8b791ab234a46838667285d1a1e3f38775285d196e05a80dd0cbe1c7c2e4865d0ca6162c06880370b8613843f384e50166027c38880550e361c5485f818d0ce5139621183710611138617f92a086132c5c2118cdd10ca3adc270879e831b2e745f581db1ac63b445828bc1031a226c47288e710ea2d6c724883e831b063425184ad094e4b54085418d93ce152c2a685151e4e4f249994037816602e405a8055006e42fc18484e51ee64cb44a8818d1561139685f809f010a12c402a80ff28d2488472e84ed09f24f2428c88ee861300dc04f80850e3e162c05a80d101ba194c2e1865f0b1202cc05c8055108221a43f38ed9121e201c185800f07360b8c4878f731e3609d407384e7135500de38f80b501a2162404f80b301721afc488803708760b8c7b98f1b07ba26b44d5886109ca262c4f34037813e0b8c068871f0b121afc48884b1016a037432985c30cba197c05c87111ee63c6c7d68e030dc61dd401b8dad001e147c1cd919a81a3027c05980b9016a015438d887901a212c404287b50a0213bc27d8f73061210ec76c83dd0706196c330883710624cf45748e69178a1454486854b1b5a2c043a3869a8cc302cc4a888e88cb721e44488b5b12d6179475f4309816a02e406887b50a023dcc27d84ef013e021425880dd0cba196c32f871f0b1602cc38880550e362ac441b88310cc20c242108343093a123c225847512be39a44f0933d13ca21044c44309816a02e438f858b01ba197c32e80d10f6a14047b9871b00aa027c05984b1010a13bc27d8ab1106e20c43308309079e3eb2330c8790a1a152c72e8dad16062c1407d8aad1ac634a40cd88e506ea35d48c7853a86eb3fbc56e43099cde107c66e87e7061228da068c055016621e406e865d0e3e172432f80b50e221c6c38a80d10846)) (q (ReplayFast.packedGroup 6 0x26e2089c0350962185c2a5850109de13ec32f8a3d1cd211fc33080b5022602f47394661802600741ac465f8fbe2254a2b41a381d200d438f849f0f02068c44a88e7101e193c0a081510cbb1a642179386834700d43c0871f01d21c4457487df173220fc473888b113a4ee465b8b170282197473f81a28cbb088400982ad017e02d224fc71f006a1c6c38a849f15d22e6441f88e71116227432ac53b0bcb108c273d13122d1127e07488950426239c407864b0c9e030c3b98d7e893703a401a871f0e361c5477e87bf217e1aec570877f0f022a746378b2d112a51ac24d88e717862edc5278d0b144a3564728849f017a02d4009801d07aa084a24fc0350e3e192c40e849f016a004c00e835d0759127e07480bb000603041fb845d0962185c1ad84fb05f1126e44a80e9265a204440782130c962d2c5278a25075a02d405d80c107ee117647d810f05fa41221d6c0110026066c34c83758156059c78742138282043c0a9869901563c3a087d3b911f647d417f8c8e816b28f408780b91421015601a871b0e2a02d477e90bf0ce62f2c1d68bf51a5223a4472880b00a902d65bf849b1a522f1447488e51016223c57440b3806a1c7c38d871510f202cc5898b550bbe3bf45bd8c7f093e183c9af944c816721e401a871b0e2a2f2c24d8efd0f7e19cc3c080b30fd202d44c9899908ba1fb43fd84ff0a0213bc56e88e9094e2f0c6858d590a96143428a847f06b606ac3958c8e8357108c071d13103b9037617e92be817301b474940b590f22fd45fb8b3b1a5234745c988e90f7e1fbc77940b390f20eb45fa8d291726027e44a8055911e1a1201bca471da2340c5e080e2806b1c6c38a8055013e02cc01a887901ba06ac5e580370ce6179447484e7016a291c68189930172266205ac71f00aa027c059803510f2179447288e9101603740d580370e2a1c6c33984e71aa22c345d98b9d016a076c45687db109a20fc10984b1010a1ed49a28aab09de13ec1ba45e58e2a1c6c01b867301ba015404f8bc31782293c68e87bf24524cac07d80ef259a4e32273cbb317d621e447488e51016212c4568c6f12f6076c3f684ef244500de0d58b9d00aa00d405988790e3e00dc3a3874b12d61efc5bd8b7f18fe34a430788e911ca1fbc405932d107d00de0d58bcb00aa00d405988790e3600dc24dcb7b16fe340c69480e39326266447480b988ba379201bc1ab1796037402a8035016621e401b80b9016a1c4438f871b0f7e3a6c3b8874509362c340718bb91a06127c1d640e3976621e447488e51016038c456932d0bca2ba224dc055006a1c4438f809f0f7e1dc40d58bb301ba02cc43c8037017202d438d8213177223a4472880b01c622b4996849a842731fc10941ab80aa00d40598879013e1c7c38d871516262d540d588e517722f0463f8d1d0f7e1d143a382138c2a183c24f84e683571c6c38a8b551626037402a8035006e02cc05c809f016a1c4438f888b03561efc74d87710e8a1d1c0718213093614ec0c284231cde19fc66e93688937015401a80b310f21c7c24d849f177223a42f2ca8b0fde3f0224fcc7f1a06183c3fc89928937015401a80b310f2027c38f871b0e2a3c2c8618bb900da01e463f904c8427037402a8035016621e438d87b50cc220dc418933d09de13ec3428af31cd22f245d6890d115a264c28a8bf91ab2517a071c88b1082224429d81850cfe1804071839b058a2a04737849f0936108c7e789e504260d0c36b89890d7a1f844ae8449124106ae43c8b7b170a2dfc63f8d03149e356469488e9079e06ac2f286150c1e139e07d8558879f1fbc3f68d1b0c1d06ae4058af30fbe2e6c5d6883f115a0214a2f83f10335037602a8035016621e438d871501ba06ac44983cf18de2ca43428b551aea2f243df8b7b1a062b0c4c984fb12190f3e0d58055006a02cc43c871b0e2a0f3c0c68b551aea259c3df849796f62dfc6818d2913261fb447443cf90f22c045828b071a0634a468e88e90f7e1fb49e741ab8166015401a88790e3641ec4728d75178635640c6ca61067a0466277934a81bb21e43ed888d12ca41ec4728d7517722f2c6818993291248d201ac09f016602e405a871f00aa1c6c38a80dd217e19cc5ce818d03560f3c5e180350fba1f6c434883f11d100d6388871f00aa027c05980dd217e063438a871b0ce602d405c81ab079e2f0c2738497067a2c146b18423006e046444986850fd2195422483990cba003c6aa82fd0bae00d466c465d9116108c00591ab09c64cac32dcc4113b119562118c510ca611346f4837f1aaa02941cd84e28ca73cb42b3cf210fcd046638f8055013e02cc06e90bf031a1c5438d8673016a02e40d583cf1786139c24b833d160a358c2118c05006e2394473887518de20244068119098a144c62889c10ace1dc43c187e7118a06149d691f51aaa0dc208cc71f00aa037485f8beb031a02d404f80b901661c5438d867303560f3c6028bc311ce239443a8c6f101a194c40484e7092e0cf45828d63160231642118add12f2113c4dc89bb0f0614340c28b17118a159c17f8c5102323132329c4430a3225e44dd44e797d6226c5ad88e511ce21d47248c6e892f015405a809f0172037485f87150e3619cc0c681ab079e2e1457c828b087e110c530850b16022c1407f8c591ac641540ce81991482089c0628280879f) (ReplayFast.packedGroup 6 0x2ce38f88f10165198621193b9089a0e645d84645911e4f9224fc4ad094e39a219ac80f11cd084e44e83f88227126c82c8e68806f00d438f871b0e2200dc10987810f7e2dec5c28b7f1a06268c6ac8d29066a044c4a086170a9a152425682230a3e134c15b88ed10f621e43a7805502a20ab2089c213006a1e043df8b851ab2126c19a8b7f1a523a945278b7b1a0631fc01b871f0e2a1c4427f84ef1322044c47288e90daa32dc4458895111e23b43a58667163e1f7c99e83cf162e01540a080b90b0a192224dc4a722a90cd601a82130f021efc5c28d59066a3c12109c037006a1c7c3888213113a0cd432288e5172621ec422887309363bf44b38b8516fe293c6ac8ea50c2e127c7918228893700d4109889d006e0cd432288e510e6211443d88e717261c7c38890bf265a08a424d8b8516fe293c6ac8ea51e46063424f449b806a054c85f8beb113a00dc19a864511ca21cc422887b17261efc24d877f1af2134c4bd4645806a1c6c38a8bc31782356468e854d0a923bf425684a709a6251a19ac035113a00dc27784fb132223945e18bc11ab2347477e90bf15ba129c8b34213806e00d438f871b0e2a198419a82130a02263c4c8811317722f0463f8d031a3a3bf43df8d510efe29a458687db10a24d840998e1b0c8a4ee2089c0371322263c2778501006a1c7c38d871511d223944058899111e1c1c4768efd16f62e1463f8d03149e342c43088af15d21f7c5cc8667107e129c3d481130cba1a1a457c3cf106e1f8a430cc6f265a0f3c3f1c13327711c1e5808b071a06347453487be8427198419a844f006e00d438f871b0e2a1fe45808b05160e31646818d631a52347415b89411dfa1efc43c8873217e1dfc24d8beb18de25ec52584d9050a084a330c037006a1c6c38a887b09fe1fe45808b05160e340c6948d1d056e26744a088e911ca3bf44818ddc866b0f6c01b83350846198443087070a022e4c44580e28cc30f6c4b180350e361c545e18bc11ab234743fc8efd0a0213bc27d90bf0cc22b72383c3350e0e00dc01a87e3026621844c888e51132327c0bc845c90c30cd421183db006e258c01a871b0e2a1c443fc8b01160e340c68e89411dfa1efc85f87710efe2fac4bd84c518a2113449a8de913ca25741bc8803191d1f8e01b871b0e2a14043fc8b011a0625043f1887311d221763f6899c8ff315342a484ad094e134c88f87e595ae2bec29647e38a022c045828b0718b2358c68e849b033a089c14443358e0e12c404283350a02372430b922116022c145838d031a5234744a093b509350cd63838037006a0cd432293b50fc6185c9108b01160e340c68e894109351f8e9da83db12c62644472888f0cbe199c330c475089a0e645d14645810a12c401a8bc31782293c47e8d0b1ab2347405c819b033a185c77e80bd1cae13bc27d90bf003619846b58adc866b021401b80350e3e1c6c38a86450f520cd43d8cee31785191659f8c7f149e2dec5dc819b0f7e19145c9433589f613bc43c8085096200dc01a871f0e361c543d48bc31782293c47e8d591a3a02e42a58efd0f7e0cd47bf86ba8f5321e45c993b51496223c5749281161a4d82383c0350e3e1c6c38a87070f6204ac3d481268f6305cc21287b10f6b3c4473047b1836e386c34c87a98a02185c5808b0518fe34a4a3f470782e610941ed80ab23ea125c371c3dd0d370e642058c5106fd0876141821d0559137e65b8b16892f400c57e833107a6105a059c71f01560dc405981b7024e400c57e82dd066245c2059c71f0156250c09182fd0812403202ac0ab0d32448c7874037806a1c7c38d87150166015443981a31dfa1efc85f86bb0efe1e045e58037092e13fc4cc8bf917ea2b1c6ac8d290a9a152447484ad094e1fc473484cf0789125e35d88730e22125c34d84a70456199c0cd89990c8a137c5fa469b81721aec43987e90d361b8c472889d0c8a066407483ad016a02ec22e46e397722f0c6818d591332152c333850d0a2a108c36bcc8f09cd1a6e43987db0fb220dc9da8085178637840cd8d0b017a448224bc22909624ed468b868684531a6405591371e1d068e439849680ab00d438d871500aa219c0d1822915d21a1463787df178a19cc77e8b7b170a340c5278d590cba1a1c25684a70cce33ba343c54d0a96140433385171c35197605c819d033201e4241c14718d108a638a871b006a015424181a310f602cc44a865d11ce42045e187730f02342c6ac90bf0d762a745e582290962185ca2f84fb0cce11fc9b1465d806a225438a871b00aa120c0d1886710f602cc38f8831101e19743b98781217e1aec5e5822916022c1462c8d031ac6084c2808289037a33ba109c1330426066470d42298452129c34d854d0a96140428a828782fe0772114c6670a921534256822b045239a467784d117f2293c544819d050e386a32ec0350e3e1c6c38a87bf16f62e145bf8c591a06293c6ac8ea50c9e191c0a080c91afe1d3434d8687179a19742a684ad19dd19760a0850109de13ec0998e3304264cac32e469b894e15342a585010a2a145c099810e8d0f199c2a4854d050a12b40998e690a22084a333c4ef09f639a2241c8990efe120c84087bf101a49bc5bc41a380aa219c43d80b3006a1c6c38a849b170a2dfc5bc8a4f1346342c6ac8ea51a52341c08981a311321dfc24188e7101a))) (q (q (ReplayFast.packedGroup 6 0x39fc6d08d851ff90f7e251803501661dfc01b89f312c6124c1ef8449122612f42cb8da11ef90f7e01a80b30efe128c4b1849307be00dc38884c308563d044f9888b1b0a4e9c4918665a84226e2249c51d20ca18da1efc4a3016600dc4f980090e2212dc24993a712ae26842cb83df1b0a1474786854a8b2f0024042803501661dfc7ea805c87bf00dc4f988f5001236847868664816700dc4f9871f0e2202cc9d38d8b12be255c606891307be25fc4be86bf089a1f9c2c7848f22790f7e01b89f30e2202cc4ab8913274e3034004893305c24592059c0371cd642dc01b8931126a39ac4f9871f0e222584059897f12fa165a059c03713e62692004c0370e3e02cc4f383df001223c447982299e563032004c0b3001239ac1ef8037045107d605586992851002601b80b30e3e362c35f80370166279c38889571226257c25183df03ea00d461680090e0a33f48b287811b59002638f8711006a00240fa80370166279c4af84a307be30b44a789571226176405584c319c6254646587aa929f23c434c889d10fa31121efc0370166279c38f871112fe25f408583df1b164e9c4ab86bf0fce244c2c7844d091e1244651882c87bf1c4401b80b312fe1c7c4be8f1f03ea00d44988e6b25221f9c35f8d6f0ac60f7c4788fda83eb00dc05989e70e3e1c440fa897f12fa042c2458dc712ae24c473589350b2f1f9c35f844d0ac6165a245c9e7191e272c9d341f58e3e00dc12e80b313ce1c442458c8f121e4e9c73581f489171c4401b80b300121c7c12e848b13ce32dc29d8913034230540e1933912ad122e38f803704ba02cc4f380b7045342dc0fac009006e02cc4f3871f0e361c546b785e710fa13f4084848b2345002601b80b30e22002421281f513ce08a4085866b12fa252c9d38957191e371a4a5c9311292119a335c9e71e56323c1d08cb7276611321d0c9e71bdd08a64f3844b19c20e642988f8d12be323c33541f58012109401b80b313ce00d438f871101560dc478f8cb712fe0e6473a8c8f1cde1ebc0b940098e3e00dc28280b313ce1c4411483df01563c7c4bf800903ea175c1d089459e3e25fc4f388ef92222692004c42f0012048c17e837b247a33649b3882509ba24ca1d0c0b3006e1c4438f850504520f7c78f842f0156235c0fa88ef19ee13843f383a10ed24dba477c58f0d7d235e00482fd1ba248f21efc035113a1c7c38d8715261e4c145568673177640ca114c0370166279c01a81a11ade08a425888cb22ca0f7c0e489a117410f7e05980371ade08a438f8be1068e272409586990c5e1c441ef8e6114010f7e09580e507bd232e3c0851b1b5908a609580370e3e1a6438880ab04523c3c2ec806105ba1d9462740b3806a1c7c38880b300ba1a6446588ef128a02ac11485d90aee235a4a2c035126f1dfc2588a3a91df02cc465812b006a017444c871f0d321dfc468814102e6250c9d8864d0ac244fa468c42502561a64a0f48cb806a02cc02e88990e3e1a643bf80370e2a1c4446889370a3e1b54477887710d6232c3b2812917c218bc4a185dd124e191c32684b102ba50644188eb8926f234405980350efe1c7c3888173124e386c27e92b4924f1a64055842918ca339c0db855f21260cc481648ef806a23b63bf8d9691af22643bf81612762193a468c51d0166017401a88990e3e1a643bf803711961d94094862f0bba386c0b093b10c99232e01a84fd25c521466378927279120862268c51267d02ce01a877f01661efa282c9f3193113960e88d1702c509764f9882083a32984797833c816700d43bf80370e3e2e146ac81d10a9a152c28f80b309fa386a0b1c899259102ce5c28d590e3e00d401b877f03a2152c977851f0a3a14345bf8d291d4a1c6c38a842504ba27cc0b180b284bb226447288e710d221d412e8a4b265a315c58e936c84bb109405584971bae0f7434d91f483a32de46838b7f1a522e146ac84a309623434055889909ca2394214870710fa432201bc0350e3e1c6c38a803704ba141421881d111e202cc7b6851d0efe1cac9718dad16f213ec2538d07223e18da0e8c035006e01740e8872b170a293c6ac80b9031a19743b3c0fb268d074612e80370a0a10c438889ed233e0744251895f271224c43e341d1806a00dc12e8505233e054c4f68f0d0052017438d87150a9a152c277851515ba38cc5aa877303a1141612e803700ba00d438f871b0e2a1c4443d84ff0a0a04043b3877f13da21442a68e9d160201e40368c7f211e1852428c4ff10f60174388822b263a3a823b3c7110e2a1c6c38f8035006e0974282805d1f0a08ac7ea450589fe017405588f1086a176c2a78f6d0efe4854428425d806e017401a871f0e361c54258825d10f613fc7c2854d0efe1dcc5808b03160a27b485f86bb1e9e340c5568d6317d62f2c7cb899d245e4d5c47880f50ece284428280730632379a12ec0370e3e097446588f108663db2465c03704ba22e44f68029096200d40428f0d02a63b142a58e7f09de14543b9946e917327b4457cda11dad0976258803700ba00d438d87150efe1cac6d68b8516f2147c2898519149e35640c68617152a382c5aa84fb12ce177c5738e3304ba031466b8e1a90c322f4639485189fe21ec3958b7b170a31fc68189a31f26183c4cc80e9021225a40db8fe325de2d1a3d4d11f19e91c1e198809906fd) (ReplayFast.packedGroup 6 0x114c22b845108aa11042518665081e10c44f6871f0a3a4b8c2a48b01160e31646818d1d1c9e1efc3e187710ef605ec47b868b0e321aec53e86e1058d05ee4f6851d086223ac45b85a31bbe0bfc0358c67012a0de492a817b04ca2aba38fc4ad08a2115c2298665081e27b4255843108aa113c25190170e2a1cac5bd8c590f2e38b438f479781d20a247b9471f8e2a0f6c21888f7162e1aac0bc8efb0e370bf40074715830a22fc8fa466590f6040484a83cc8bdb0f347f481988bd7154c3ff44e580ba04040ce8a491b3e343c5228e511a8a291c63f81531f2a39b427285550bd617b42ef87490c9615f42bd87df14220e1c51345ed9ca2351402e8e0d0c96178c2f68d710e2e1bcc11984ad0962129c71992e91b1e204450a45ed8f2e315c847851d064e0fea2f5c101033a291c63f8f8889cb16142728871191916162ef861089cb38342dc864b0b761c5c62b88110f2e14741fd448f9892255a238c05d02021cf4275924488cb367c556883324ee0d72041c1070105109e0818502877f316463f82850c221d341314341937e204c4de4335a3ca13bc27d919c857712942a5422b90f613fc0808199007e089c59f8b851f2618543df87c30d8600643738626844f00fc5638d59079a0f242a6854908a6005c0639042816705040cc8176806f06640ce8079231d00d60409324801300d4059834111321dfc004871f0e361c5415d8037010a01e40368a11173e1aec1138ea51a52239447387eb107e203c40686470e961992113c34124ba00d201bc037006a0d043bf8427001100de1a08009016608ac01a877f11320aec19a81911b5a14640a68151044e00dc38a83bf01ee03ec00d87651356258c3df9081170a2de447e8d07045a26e40fd880d22210efe0048335032200d40a6815106821dfc11587151b1e31a45318dad0a26146456e81fb117624ea19ac03501660d0444c877f00121c7c38d8715091e01e40368a11163e1aec19a864d0c9e17ac2c290810fb2011219ac03511da0d0215dc267006a02cc1a088990efe002438f871b0e2a051c247806b010a0aec5a58a4f24620664211837108e10aee0a380050c9a193c2f680c315b2066458c8ed10b0a2f0419a4267806a0d043bf822b1475089e01a83410efe08ac51d800904ce01b403c803501660d0444c877f0e361c5411382bb16aa31a432e85ed028e220215dc00904ce02140358037122600d41a0877f045636b428c8945077e0aec69d81d0857704cc15d43bf801202cc115803506821dfc6d68519128a00dc48886bf04ce0214487871f0e221abc2728fab0b220772113c00904ce01b403c8085044e01ac01b891311fe00d4059834111321dfc11580e908e231a46d685130a322b7415d81d109ee2c0458284651a520efc472447181d203b415dc423056b080c4104267806e2444489803506821dfc004871f0e22123c0a88147029a0aec63480110d7e11c421380e901ee03ec3b28293056a099a15dc009006a0d043bf822b1b5a14644a282bb084d25169e48f6e857700dc48886bf001200d4247814d028e05441a0877f04561c7c38a87110a26146456e88bb057624ee116845b1edd0aee074891303ce07ec52f8007002203ec23887650526099e13282bb04ce003c226859112761c3a45dc77f1a1e2df43df448f806a0d043bf8e7f00110d061158009006e00d438f871b0e2a1c444f38341217e123c9d3894512ae22ec489894f0336358c582854d0a964f24286851512d526060a9906313b922ee4f393a715f21aec4ab89131176253c0cd8a491ac6343c5568b050a9a152c263850b0a1a10fc22d8459045a25ac28d8fa91d3233f402689a106b22d924b5c9e7197a323c499897f1b8d253e4f3815102a63ea46478cb8917722ec5828d63017248c48a7819c9177279c2a6854b098e13dc56e84750936145445d844c928b1c4401b89e70e3e123c9d3871b0e2a0d0435d90bf045600240598035010a01e40368f1f142213144bf89452462358c582854d0a9613dc2868add126614546474945828e25fc4f385970a962bfc5828d451ac6066406080ef0cae084c45dcfa91989165e4f3895f274e14345c789331f52146c647448f9cd624c401b8711216e279c23389a48683002401b80350ee6123c04283411cd61afc4e4946926650d0601b871f220a1c4401b89e7274e00242478085006a1dcc73f815102a6323c1a0448f806a1dcc01b89e704561c4478f897f091e39ac9d38dad0b0739ac2868c2d2905123e01b8711128a1afa115c0370e3e1c44251822b13ce4aba115c0350efe508401a80b311321dfc11580090e3e1c6c38a848f1d1626e4289849f163e1aec3a587bf1cfe42045bf814d1d4a191c4078584891f00d40598899094e12c438f8715091e239447387eb101a20fc49788bb1731123e01a877f1a990f7e28e8e8a8167002401b80350e2227cc059877f07be3e344af8923091e12c424988ab0a3a054c6a389c11f160662249cd850b05123e059803713e601740048035091e1474382854b02023c32247c0370e2227cc1ef8f8d1b0a23d46d0859708550f7e1ef84a3006a02cc3bf805d001200dc247894f0e0a0404249494f88563d044f98f2b1b091c1628e8a551e45124e4f98f2b08623d0451d8d84891f0f7c251803501661dfc01b89f3001202142cb8def1e56130c247848d1476)) (q (ReplayFast.packedGroup 6 0x31a417782ab03da07ac65793c90a8a0c3458042ef8a360c6463486ed0a8a2bfc5828d451a520bbc84e83fb07f23b8442488e285df146c3768545160a358c4f58aff1a8a093418c8c6915760bbc515831706922f3c0de890710ee40f2515c35b05d64f32376c51b063231a455d84fd27921bb46a28aff0a950c6618c807306c127ae042825103250bbe1b082ef062e38ca483c4b10a361514581824d049601cc6348a1115761bb49e68bcf069228ac48386bb142e27ac15942678962099c7044b2993f641da58cc97d18c12c4627a824d05092bb684e8891231e05140a5913a95d74ed43d187df1122515a56dc50114522f0c9fc8ada945335649a18a2895b714045c28bc317f21f0c3df894113ba1e8c9da86e70d0a31bc5b88ac1148e358c62c8b05050a3f0c3a48798958306640ce814502964f42514ca4f1ab206640ce9445133e05140a58a289563128c55589e720ea42dc25189e712c12abe4fd8fae9557279c4bf902e95032dfc4eb8b851ab2342c47e883b0962382404582350c2e0d8422d84c707de33b2536cb03160a2c1c6cf8d291a3a16fc47386410f81016621182ff07020de447d805917a929a662c8f4f04fe0f340dd82f694b31e8434889e70fae0b444fd87551cd6255c4af846b121e0eba4f5c6e70de60a8452c824d0f1a00bc3be878f0d721b947348bed14d227ec4f58c49198129a66728a27160a25ec6948b5a94b313e40de84ad046234442a24a278a02339443c939e943321ec0848c591e9e340c1448285079a34cc4ce874f0d9a44e46758eea82df21ec7ee816f133d240626a80cb143d1e6e50c879b00ba04040ce8fbb0f2e128c51380870f862e146ac89011d6628f627e82c6944f28643cd805d0202067479187970f862e146ac8a27094e12b49688e330a1e13ac2a44a2780d61d0450a4a198f2e27ca3cdc79713e61e5c02e8101033a3c8c50c8b791a0e2e146ac8b7b18fe1c4403584a30f362854004871100ba04040cc8145033a00fc7dd8f230b621c4c38c94130c2219cc97289610e96450c641851d15b528663cb87bf13e61e6e388805d020206740358199028a3c8c3cb84a30f362856345872f0bb11e6e373800900ba04040ce8199007e1c64a09867325ca1dd45e3479780ba040443d84ff081e1c7c3cb8feb143206640ce803f142a1f0c3cd8665133a005c1a88bf5011a2cec2d886188f371c44251879a943313fc43d8a471ac63d3c6818b0516fe13cc4ce89990a921f0c3df86c50e8e11dc37389468f2f0d1427f8a191ac62c143cb4a19868a3f4411589ec942b2dec5c28f4f1ab240ec1e447f39b4a3c8a1a2c3450e3f002420784a70f862e145278d59133e2b7471992d101f61d9c95186af80da35a21a2c7f30d5e103c2518345170a1f0c3df87110dce2794252871f0a1e146c2a18e691396291c62c82c701fe0a2414286c714031d2435d471f89461abc3f98345170a1f0c38889e50f7e1b9c207871f09de267c5808b0518b2358c9a28a01058e1e0497c80891e79280607f828924aa0a146bc86c7007e4aea38fc4a30d5e1fcc1a28b850f861c444f284a50f7e103c4e58d63160a152428082c70dce1e0474d871e93cb10c49c4894512be0de404a9366868b1fcc20784a3149e35644cf89cb08ea1454252854908624e244a2850106f201ac04a8345033645d416349cb9c6634e49a292a319ad267e2778b68928b10c49c483808fe704b495587f2927731d43b388ed833206740a289de8fe71474357840f25c615245808aff160e31fc6818d451a0e34743e187bf0dce1dd44a287f3223e1c6479e47f38e22128c4cb87f311fe4fb2357c40f0d5e23b43e187bf0dce27b428e92e30eea15245808aff18fe340c6a28d07128a24ec0c387191aea447c4a7cbcb19dd2516373844308f211f43f9896513620fec1fa814502964a4c1ca8ab715c22d6436180fb0c211fce4cb899913761b143f9886d264d24ee2598aed15b22b5c362915a91db2e146ac87978a9214744f646af8d5e4aaa38fc4ef0cce367435d8aeb0e32061c25946af825a27b2207c45108ae114c256817b11da1994357812d1e0a2c04681899d10f227b420746af88a2115c229871f11da19940bd84ab095a11542518423202e263c1cd86af081e27b43c187bf16f631643cb83dc8d5f24ec25184ad0956114422b84530e3e23b4332898f129e1abc0be493b894612b4255845108ae114c38f88ed0cca263c211901702f6115449d894f1289263e211901722b12626873800e929f114422b84530e3e23b433284ab089e21e497a8ee717ea428c58b494588463db43c187bf16f631643cb89449277108c80b8141127601ac63391b102f9251661f88f69277108c1bf8381082a0bf4007817d0f021efc5bd8d03133a21e447b48ed895a114422a806310f64bd45fc8a891a260a2470f48eb8f021e0c3498d2e8e3f12b438f82d891771e448674881913610a4560471f8e3e12b416a887908a2115407f828918f64bd2409c2d501fe0a247fa87d08e3f12b438f82d48fff21ec08085ec8e3f12ac19c817b08a6114422a80ff05122a146b18c8b0e3e21ec1e6471f89560ce44fc87d113f905ee25682cf095612b422b845102f621e44ce8bf917ea2fdc5278b3b1a5234746c088e90f862c440cc819d0c32185406485b5007e099600c808c82f712b46c084ab095a) (q (ReplayFast.packedGroup 6 0x19e641d8c4110590786340867920be078481346798d023064017805d0d7a19e433a87a7228603840c1903f26ea003a5aecbe50fcd18163408604938b1e9c654459f926239ac2cf4919897e11243d386bf1f8a246481789c512b92d1e5a38c67119a108c4e34b5993da23d25a3c8cd09be0bec22484231e952cde2128d430736278c57dc3691d6d2bc643a88351a552a1e07f8ef094f3349459289b592fe253e604810a920f143428d85150a1e3c9c3d68add126a2c9422793408aff153414484550afd1e666a98bf68a5b2b5c57d8a8717ee2b7462c8b7b0f861efc483852d001239a45428d290f31241e6ba89b50d8a265a3cccaeb1a711ade1448283017e13443a48a1e86d711dc2808c5906d61344141436b8a0231646818289050602fc48342019f8614042a682cf06d6115c22a82011a0613d44ce887b00c5080602e850116f62ee43e187bf0e321c4c35b8b5504024fd235bc7470e92265c63d828286d70174280854d133e082c7e18ce50a2a0b3c56e8e331a722d741b58bb917862f045278d1d0f861efc8d68713005e1e6427a846315810806280805d0a9a267c672851515ba115c2568fc317d607f441a8cfb213a219c47287f9059d07f638885010a9a267c672851515ba12ac22a84ad089e128c7e1820b194a0b3c35b8ab319ce176c6c0855d0abe28ac27a81e51242291c123895d033207f4100893101fa168452b46b780ba14042a6899f19ca145456e84ad09563f0c167894f194a1c4422a845704161a643408a2b113a239443d84f5148e066c0cc80eb0d6d13d62808c591a0613d252bc681141a1eb467385db17aa1a7c59785cc9457054c340860d0bb64f0460f494f8a022fac5e187f91ab233942a6899f0a2a115c56e47f98a022ee45e18bc11a06356468e899d132e267c10587bf10ce1fe235bc50117d61adc4cb872312822b446a28d1d15fe1efc4cf820b0ff31d1c4bd46b78a022aec5fc8bf7149e2a245128d591a3a0664672854d133e082c7e187bf01ee14543738add08aa4d0c141808d0e92010c1318a7d16ee1e6444e86450d6d1c8e55d899d128221cc637909d11ce204499486b7872a0fda14bc2971ad1118e07b80eb01fe017435b87f90e4600243e18b7b1a062e1452781bd129e356407e825101d2185c23184a3014e089402c89e11ad2323c0a08a0ba77247d2391c7f90d6e1ae407f805d01d603f407b846308aa073c6c88a5714b6072c54d8b67179a2bc46778bf917ea2fdc6858d591a52347467287c308ee1c8c259883b00e23ab4474446384a2141c3b684631b591fe63a387bf170a356493087470f7e2e146ac896f0d6e03dc505800912de09dc5c28d5916f6316435b86b904a233942a687f908ee08946e08ece9417482c67284770a99118e35b874708c637fa4a7ca0b033601b4634894e94174a8c5e48cee88c703dc0048ce51602340c4cb8463039e296c505476d8a9a2c1c68e87c30f7e1b9c0048b051a52358c5808d0318b228ac14182850d8e03dc07f805d128229e43a3899708c61db253ccae11b1209145f38441132e26d44bd4a2b8dce0a843a484d114f209dc0758a2b0dc2287c4da8a77132e24145704a7983320314a2145078a9a2c1c68e87c30f7e1b9c5828d291ac62c046818c59087e110c28385190eda1d24515819905120674062803f0afd28ae07f827700ba1b844a08a7714fa2b845f686c51ebd1db62a68b071a3a1f0c3df86e700122c046818c590ed9141e221843f0a9a2c1c68e87c30f7e1b9c0048b011a063164283876d85060a1436380f70ed9282e5e68cee8a0f2c146b1850701d627ae06281988a0f2c1c68e87bf0e921f0c3738009160a34a45808d0318b2098c53b8a7914fa382c5708ab917da1b1c3628289133a265c07f80fd108a25ec02e8395136221cca11850689eb0a2407f805d01d603f414184f5088611dc25284a719ca2c145838d291a3a25043e187bf0dce1d243708a7714f229f45708ab917da1b141ca899d132e21cc4bd85078a0e18ea27ac28901fe017414180eb01fa03dc12a8441095612b497a845709ea219c43989971572363c34283950e9e00f43708a7d17da25ec283851d22d1141e02e889319ca4b8c57f8b05160e35146948d1d11ce1f0c83988110e2232941fa91e684ab241c268825509b233944cb8b071a3a1f0c3df86c50dce35442834907943e367435b874f0a0f2f146774297854a0a5c28087c316f62e145bf8c591a0635646948289050603dc12880eb0a921534268847709ea4a8c28344f594f213d471945078a020a0c144825101d6134423b850715f603fc02e89410a5a241c69c8e69276a46243ef49078946140414480eb01fa03fc12880f70282113c255845723ea01644cb88c512ce053450586e08a0f29d456b84f584c6115c3a78996854b343c9884297845e13d4152829718b61eea27ac22f008e08d423d84f501ee03ac6348b59000e2f2c9e58a770f86297c5bd81fb18b2340c35a86b905061b842208d7c89eb08bc11a847b09ea2a146b1819c89eb011c1408289018a13d428393cb143e299435c81fa852f094414b82808ddb14e487085bc869321d443e82f8861b146c6d942ef8a360c646348a9d05de093c15882ab0f0e1d140f593c90a8a2c045828c5918fe358c141828513d606f410c802f06c6042417c8fb110ea183a177c51b0632) (ReplayFast.packedGroup 6 0x35640cd8e9519ca1534527819d01ee140425284ab08c6031426882cc8ab72e145e191ad149619149da8c6e84df022402e883b04de0b1c3e18d691a562e145bf886710e6293c69489d71b46067447380eb01ee44ea137c08900ba09bc5c882c684df022402e883b058e1404137854d1d3a141c58185d301d603dc3b68aad142218246b9426f858e140438c871304de022402e883b094a12ac3cc8b2b170a2f0c5fc87bf11ce4ed44a092290e8e33bc5e28bcb17922ba45898a9b102e20542dd87d30ab6007c524819c8f3314045278a891ab2118c0cd819d19ca031413b82550d6e1e623e9caad1b3e4edc1ae80250b75118e5278a89033a0a0c07b84631b1109be02e89e1011209bc16382970f862e145278d59033a029c54a426f80ba20ec389871904de21ec27f88e9177247545e1426f80ba20ec43288ff058e1404137854d0a0e1db458094191b5a340c4d8899684df1c4c3e9887304dd2196389808900ba20ec43282c70a022a5474e850704de2c0c2e980eb01ee1db44398aad153e28449db80491ae52196388805d13c23a823e9c7190e2612ac252911f13c220ec280826f10ce1f4c47390b11772029c27a47d391262d9c3ef8bc923a233cc67747cf922e47fc29043ab92920eaa368c97f0f5d19de661853792fe14da316c0f9231d187e34187a1119a1cc43eb446f81da051c0cb4469970a2dfc52789d7033606746d185c1028645aa1a3c9691c650c2e18b8fca838f022444c90b111ce2f0c5278d5903363a540a880bd059e0b2c30b8a6101ee318a016c7590ea602d4183875b00ba071c017802d13361f3c3e9892312ad0c1e2378803124100b63ac8295016a071c3ce87d30f9e00b4183880308d10c1e3e982950f3a1d6c3ac8501191e1cc42868ce51602340c4cc89631cd63182016c87b084a0c1c0db802d05fe323c59b4307805e250c18583070072323c65b862d164a217c615402d805a0d1c234ce6b12ad0d0e4458899258619ea137c501107602244748de117722f0c07b8c591a0635644cc899d1586185c8f28969048a382c37040b58eb21d4c1378fe50eb6140414a8343016a03f41678401030a187c2a68617094e12b42088a471de211a230fc26f0eb61d642808343016a10040c282950ea63f9416780fd16022c0c5828c591a062ab46b18d2923c23bc430f84698b1219dc36840b584de0b3c1a187590eb614042348b0116062c1462c8d03155a358c69491e1016a187c47d46d18e7635545c7461f80ba0d0c3ac826f0eb6140404284b10c3e3bc441d8adf12824ed407588e706c2012489d461f830a1a0c3a98fe5052a417c6a545d3960a34a45818aad1602340c4a093b5157e1f7a05ac50100ba11a45808c5923c22c146948d631a06250447d9221276a03ac05a865e88d3140430b88fa880301743ac82950dca1d6c43d80fd059e4884200854d19ca129c256850d0822291c5dc865d11ca0cf44458730882321ec62c8f4f1a060a141e489990e9e2402200c0fd10f62c045828c591a06358c1428289133248c405c819d1de21d3c88b434385a209be0e3869d0eb61d64280829500ba1044368846910f609bc4f782d90c2e2c045828d031a5226644ce8ce90686258c47f873b173606c48fb85d2868701743ac887b19d227bc2af8c8f0c3e0a543ac82d9127a185c39887e716021004681900510c909be3ac81c708220a543ad86d108d221ec02e869d0a020b6430b8b01160a340c6948999133a258c47f8ce9173205a43e983430c3e157c647893d04de0ea43f34343801a1e7431680e517363adc49e89db06852e6e4038c8e97331cec017869d052a398448285d30c5a1f4c8fb88c30c0524167308561128606da368c05d005e140437284691132147c3c888b315fe341c4df896712d22c0468192351bea31644cd887b011e435c4ce933d106220dc36886850d9a241471982890912040c159815d1421104602e8759038e00bc3ad85010822350c4f1887b127e2d7e4598899280924fe3e287d300ba1d6414a8e6b187a2c045828d031a5226644728963127d266e459851f0f2222645fd8afe8823071c34e842905b21d64017875b0a0206dc0a08943002228dc43d900d082a104439888b30a3e1e445808aff18b2340c6fa90d7133a2b0c159949f210d071e0e28a851ac6316458081c6853b09440ce87d100d62e3a0e3c75b04a21d4c3ac8ce5116614340cc87d101664ea434189ef182107163ad82510eb2140414a86e516220a141448e37038a19cc5aa81c7053a4b3400a8e84838f06646bc8d630a2e2c149308adc838b1d6c3ac8251050a266c681805d1c6e0a2458882950dca071c0df86cd038a26744cb886717322d7c4bd814917ce111428b8d7897331d6402e875b04a20a144cd8d0305121b344ce8867037e1cfc1258753052a22cc9228b052466358c694819d0d0601740358b8f13be33ec47380b324cd2e3e34185890cd2174c5bbc55f1189266e1288a471602339414e81988ed73f344cd44a989520c741b047258d020a543928fd2825f17343a08681025e17dc2fc904a825f1d04340862d0aba15840978b770b122e1c0e4876b05292dde340802f0c4204b481f4b75801238e49464b71801206740cd822f01da011c0b24b6991ce0b245e18bbb01da293c6cf8da328252d9e44688930d090816102809500d12d763f38c4116b9))))) (q (q (q (ReplayFast.packedGroup 6 0x438c28f8d6f034209ba18ec2071782347405a804b005e059402e84950f02279c87081a10f82323c65b8711001226d43d74207816a012c017816500ba20ec473888b1132279c6b781a104de32dc3d789a11c0502d6025816500ba20ec05a891b0a362f0c6ac8fc326a102d618e804b005e059402e883b040e1a7416c808b0c2e2c0c5828aad1a520f5447482e510f6278c0958425016a33643178cdd0c05187e28f889906bb506c2a442079076081c3c0806310f623a467f8bc317821c4c6ac8d1d0a9a152415d8e9b09561444892431d8096017427f850100c61fd4650426f996e19da025c16501120c741378bc30096053c28d8d7284df0c741378165149e356456f854902a2143428f86ec80970c7413781650112012c6b781a1196e1bb40a8819b1ac62c145bf854d09464c648728aab1985012e02e883b11ce23a442180890a3e4b1c4498d730cae012c0a1929d243d0c7613781650112017441d835d1786239c474888b057e06746b18b05063a226c4c0851b1b76152c2dfcfc515610c7602e8165011209bc41d835d178623a415f819d1ac62c14473831d0eb227d44d689a9122214dc28f88990a961a0c91990e50fad0d765278d59033a0aec32b84f709d641b4719431d84de0594044805d107623a415f819d1ac62dfc82a81a1196e4c6437642bb8a2e0aea15fc3c10cad09be0b2808900ba20ec18e87a904de094428092c7033a0b246f08e8524423a74768887b10ce21cc286851109562f041ae8e690e7e27bc32f861e84df01740b28089063a1ea441d82bf04de488430b8b03160a2ab46b18d2907aa2b7c474801d0286052443d8e5684df01740b28089063a1ea4137875b057e20ec27784fb0cce38cc2df87b91786293c6858adf033a0f5400e92cc8f73017447493b510ce197c5b3868306ed1ea697c814f0a363b446b98bc10cce2baa15fc2d504df01740b2883b04de1ea415f88e68f532f0c5e08a4f1ab2347456f84658a920aa43df42bf80ba0c74044883b11d24ed443d8867057e14441ae84ab26863a745818b05155a358c1b18abf15be00748c78c6e86bb022441d8e331cd22a6c3428817102a1f4c5248b7d15be3a6c15487b90e260dba15fc05d107623a4433887b276a0c740448d730a923a140a181491606395c556801d003e0d74232940e84df0c7404484ef09f609bc71985bf24360afa2dfcaa5011220ec47390b117862eec5278d0b0b7e2b7a18ec0891076145c252854b1cba2c0c5828aad1ac634a41b1836115be23a49da8abf003a0c740a193d4857f13ec27784ff011220ec3338e3315ba2ed45528a9b057e2f0c5dd8a4f1a162b7c0ce85bf82924b3400e801f06ba119419642bf811220ec47493b510ce22b440b88150fa62df474d92d9256e1f0a137c83b0a3e1e0c6d684a52102223444984fb1076199c5ed87df10e64ed467f8bb70e261c6468387a882cb01741378165005e16fc16880090826378c15f889d10c916fe0b2802f04de1fdc04584b100ba20ec28086171606367c6b8943305a1071e2488ca882cb059413787f7011601743fe883b0b7e260484f416580ba09bc3fb87fd107621940b2875913ea071c6c647fd811612c441d85012442185c07580f716062c145568d631a520d8456f88e711d24ed43fe49019136261a133c08b096220ec004826718760fc41f78a2303351ff6024884322751fde137805d05961fd600487998f86104e004883b16fe2a04a12426f9b0209bc20982c7059e16fe044805d10762604231808910762d8a231c1a122ca1bb2209c26f058e0b3c0b2c8650112017441d841308c616fc4748de117862eec5e080eb149e35646cf8d1d0fea05922dfc05d011220ec3fb85bf02ca03ac93c82c91d3a146428989b709561e622dfc05d107616fc4738bc317762f045278d591b3e34743facda323ca1c649c945bf80ba1fd441d80891202223444985bf0a26012a3fac089107612ac9a18b03160a2ab46b1836100922b7a2dfce3315ba1fd45b3404b8002022402e883b1ae61524024804b16062ab46cf835d0b7616fc3fe86c31ce1240628c84a5063a494c2a44165811220ec0b2890111ce42c45e180f7184924062898519011220ec4db87991a764d0a3ccc8931c662c6c8ab8b6682cb35cc742816501ee247a209c05d107621943cc841311d22f0c5e08d591a3a34ac3df87130e321dd46ba86bb27921464a2d486593ce27248708d6f0a764a1c6478b25134237da3ccc83b28d9104e27c84ed00ba022441d87f708260014075819d0592292455687990a32129472e4799912638cc552879916cd1fde29d86ec8827022441d886508261464252831d1ec9104e00084f909da20ec9e48e330fea2d9c66388e7082638e23fac08910761fd43fb84130b822cac5278d0b15be01241ae441381121c646ba87bf1cfe2e14024841290cb219428c84a51cba152ca0c80f7160622344498c69155a31bc3fb836290cb13e427693c91c66290c6348aa502ca03dc0cd82c91492224c5b38aad0f330cb43fb835c84df09bc6c0460998d2481c08183cc8ba7031c05e83c88ab7030c06783c884df09bc16744639076226447390b1178603ac07b8a4f1ab23a5488e426f84de022402e883b08c629b41638501052e1f0c9a18d690ab62dfc0a38a4f13ae50c4744446384de022402e87130e320b1c280855b149e) (ReplayFast.packedGroup 6 0x29bc6878d291606239c472854d166f20d441788671637127c3ef4b13801237fa555ca6703f5038e0258423026602f402e82c727720f6c4c08a6d2822038a536c0090efe22640b28de3285620d44178b8510ce1f7c521cd59136315242a68513093d26060c2880123e902f605e82d1017a00bc025805d1486140427684f909fa10bc0958c311bae3bfc1ee8a6d1b0226c48b289e7139235bc9438573130219be4d4866f0c6129b627e842f1dfe059c0958dd7186245a41018f7723ea0244198844d0fce208c1048068948702f470d49b180123c0c28e84a7148638ca4c0c1c9134251f2381cef912fa25fc6fb87e70d7e3c7c2269291104a1c0a25ad18b08c50cfe6d28ef0817b12d428080bd0eb2012c4fa90531cca26a41678087213e260419f81530336358c582854b0a3a2dca19fc4fd22d2108c1ed89b1066205fc19f4981817a12d4280875913ea427c167808713523994829805d0096128c4d88153113a26040cd8849192d26c627e916908460f6c198817f2262313442c844d194e1f9a424c08708a2150c2538d0109922124a1e44b5817a0b2a1e0c4810fc9081e6b18d29033a0f0447440c7896a12ec22640bd817a031c10385011556021c0048a6d0012021c3bf89b11bc634f49e48b85028e053447e910b18d12aae1038501017a012c2608aab15ef279c4e48bc69557012c26084fd09f213b42808aab25c12b7e2119016840f031c05e805d0096081c3b282c7010e29544f389c903422194943916526663be469f897d12fe0f8c41286bf18a23c7c3818e7a94ab002402e88990efe378ca158d3d170a051c0a68a4f11fa067411a83c10cc3006c72b4207818e02f402e84ff09de13ec09982c7010e002433086671c662b5c56e8a5f040e41cc4338645111e2f0ca158a4f11fa1dcc3bc8e951ed21aea330c0bd018e021c02584750cc2054c28a87f594aa066a330c4ff0cc1031e05e804b018e140427684f909fa118c55591690f5200f407487f5010e00244d88ef1279229246b18a651a1e2dfc7b485409557017428e889b0a96506457f8b05106a20bc6a28d071a52239405a8849108a0fd44df89bb0ef637c2063c0bd00ba012c0638463058e26c4553898709ee13ac7198add15562b265ba9072955700240438206954f002449ec51d1b651ea60c2893c818f02f402e804b09fe13bc27d80c7058e021c00487a91502199c7198ad715ba297c103883520e61be443388e528562f0c52788fd18ea3b941194a81801214546d947a982661ea2063c4fb09de02f402e82c7001226c4719831d20e6031a4d8c0090a3236ca37cc891112e1f7a063c7c316fe34a447388e910e62d9a05ec54308a2017405e80c70df2021c2538009136213b47198a4314db462c4324a4391321dfc0b28de3285641cc5bc88451a9126c637c80c7017a128c02e87650f72279c4e481a110ca4a1c8b293331df234fc4be897f07c620944af8fb5089a1c0e38184a08f7300242a188990efe05946f1942b105e2dfc5bc8d291a0e4dc445646f9818e02f42a1845100ba012c16384ed1a7211d423e86f913ce27240d0928722ca11344bf89a9238633f237cc8990efe508474540c7817a114402e850109de0b1c04384a7001238cc56e820720e638e432240bd8a86114402e804b0f72118c0638087094e002405e8835105e26c444d86f909da4f2424f8e330fbe290c424942b11ca35d45e08d1d247d290e5528d0102964a8c19580f707ea29cc0ce46f98f72118c02e804b018e02f441a882f1362129c2a184510df2127c6ce87df15ee2dd428546f9801213ac26484cd0df2288e5c287c28df30174043889b1a0205140a5804b149e23f4512819d07ea395c195801b003e2a9c1178a6503f61be437b89bb0b722b2460149b1894606144d884fd00b2231432991f49363118c02e898709d6127c5ba87de930f0614099893d9002282a456c4a708a236742ce8af7251a142a05ec00900ba02f444d907e817b017405e8009115a41fa05ec009094e021c9e480bd0f7e48fc6ba48ad830a002402e804b1116224c4468d2b00ba167427588438266282a3fbcdd723e916762538451093e36743ef8af710ee142a063c7b908c6150c228805d00961fd444d859d0fee0b1c27684fd1a7211e423e80c7285623943ba8bc3176e289468383f51376214c4bc907317d1031e417883511361ff41fa83fb018e21248d483948ffb37ec56847f780ba167441788350f72118c02587f51136150c22887130b6a1c6416384ed1a7211e423e87f711ca2f0c5db8a4f1a0e31d40cd819d1376051407b907c8fef226c3fb8c05137627043a3884517f91fde5278a2518ea066c0ce83f5028a03dc42491468b3b1ee4231805d00961fd444d88e7178234743e1805d0f72118c02587f51136239c5db8d0717863564512854308a21c6416384ed09fa16742b58d39028a0fd423e89bb1382214c6ba8abb07291fd616384fd22d21f4e04a8c5e8f73114402e804b09fe14042778133058e021c25380091c662b74103907310ce0c743d488911c791ea60c288cd2772137a18ec8670f86223471d42078f8602f65c28b7f149e275c0cd819d1b46170405e801f18d105963bf8899181d02d65c588888097012c017816500ba20ec05a851b113a506425881a705b2261470f40b5816a012c0b282071786356418e867785b2)) (q (ReplayFast.packedGroup 6 0x1f0c5bd8b8516fe340c6ac8d291282267c58d854c8adb002471c891a821f015c08782d0852f0a5c8b483dd0d3644c214bd3b907b5043e02e8057017a012c14b810f10f60a94004856d0f862dec5c28b7f1a0635646948999128215342a49073094e12b42698e328adb0024783805c854b015c6c0410f82e604ac087429780ba015c01780bd14da3602071c03b0ada1f9a02bc04b017a0a5c071805704021d64167808713ea3994152850d0a3a27245b985c4854b35cc0a9909e840301742cd8b05133e15242a682010a2a12b424f8e3315ba0a947688bc111db195441a90730df24f9232ac8e711d221cc37c459b9ac634a415293f519f6219c83742a598ea44d4476405781c6017414b80bd15da015c07e91df033a3a1423b8a471da23d3c5e083bb10f621dc4328513059e0a942568b671c650eee23b88e511d20f241e6884f099e114ca1e405795da017405e804b08462d8c1dd886515922c7c44c83db00ae3a7474282c90946129c2568513106a20bc02c8e330d0a21043f38c4106f20dfc17e80b11af605fc653917280af012c1dd8b1f07b62d8c02e88651592108c074820318a211346f493bf05fa2084058805702fe512a1ddcb6315da038c02e80bd00962bdc1dd8655191e504402c80e90b350eee44c83bb01d603dc5b48bc30c8a23944738cfb10e620bc63487df01722dc668a89b0877722647788e9d1d0a0b2476884a7095a144c41a882f178239a41dd4b69949e356474a8c6903192d8e025842315da02f40c287a901d22f5474e8e850662128c286841f00b2231257bc297059d2bb614b8981810e0b3a25acb6911c90a5e4c0829701c602f4576808700122d8c25a4aed809613044c0829701c602f45768af716c714742a48d731d0a2c1c0a5814501ee34748be4aed809613044c08297017a2bdc02e851d06ba15242da8db093030a5c07180bd10ca2bb45b180fd13012d8e00480871de23a742a0ce85148e358c25384ad0a2631645bf8add221a15024c0c04b052e2c7c5768009010e219407180bd01d203ac07b89810efe378c69e8b85029a3564634833c963f12f402c865295db0a5c432805d01c602f40258ac901fa094c8ef819d1d0a11dc523851318b22bb2129c0fd00e201f41298b1f16c633ec946886b16d12d8e07e89eb13bd2c7e07e8b1f16c623a45b4c6b117852c7e58f88e696c721ac43b80fd11261f7c50889eb8f862dec5c28c59149e27ac142425380fa01c407e87130e3216d458f928d11ce23a443b8252963f03f45dc91af17852bb669c84550511094e4498b670fbe31bc3398a111aea094ca4987be9593012c21184e7012a319c5ea8179073650e41018dc489cf108c2608adf17aa375c15a429780ba038c05e829709ce33944cf854d040214542568087001214b47198d6923c24a8a273cb01160a2c1c6818d631a5234744a08c750f86139c0cd819d028a03dc6348cfb27e9139e03e85b511d24fd4473887313be2bb40758198852f0a5c29d80e300ba02f4025857f08461b5c00487c3170a293c77880e92822139a36bc4230a76130402c86d695572f549dc80dd884647d406e8a368aff2e4407e887b00e215fc2da87c316f62dfc553cc591a0634a4330c28903722e922bfc87b01fa2e4478388e917722f0c62c8a4f1ab20a140cc80c50afd0a5e071805d017a278414b866104020d745808b071a06347491a87c30f7e33ec38c8d748cc3017405e80e313c20a5c330498788aa13d214bc08700121f0c14b8b85149e356477880a70a991986071804b098219848db92e08cc3012c26080e300ba06144c38b9100b21984462809507e247d24c3c05d01c602f4025806b0cc203f443d86b1170a2f0c48fc7c30b6a23a2358ca4f044e0662330c18500b223148fa8c5f07e32f549dc43bb8c8a1f7a152cd631da22c145e089b111ca4a344738877105e1f7a071c2cb01c61d9405e804b00ba0a94163808707e20eec23181a121c227246b78ec522ca128c38143bb810e3acc553851d11360d742378aff094e35cc742882f077635140a5814501f207c41fa43f1858e002404382a501c61d9405e804b07e2054c7628d3d1ae6128c3bf850d034243844e487031add0fc60048087017a118c553851d094e15246b98e8516062c1c0a581451a1e367c68e8e570f82007c00d877b1baa08bc5558b1e854b038c16382a510ca002402e80bd07e236c400485490a9a298428984ad1c661984564907e8cc322344db907323990fc6004805d017a36c443588770012021c2a4854d14c226c428984ad0fbe38cc449882f16d10a963b2804b00ba04cc4c384231e263ddc35886030c5d038e16580e3054a0b1c02e80bd10f63fac33085150a1e4acc0a583f116ea239468b854c88df3acc44d9404854b038c02e82c7010e00247838835054a1f0c43d8b8516fe293c6948e9503360674237864511ca03e489d42a5817a002404382a5123e1f0c43d805d16f62e145bf8d031ab234a42a684ad1749247e004887b0f8600241178b7b170a3d3c527819b033a2dc402385d301f2247a330c0bd16250a9600482a4863b0c743ef40e38596038c33082c686bb147444d835c8cc302f40438009162635a428785150012021c02e814b028a0fc45b18b751d3a198411a4b758012021c2568add1c6631a45ba907310ce38f25bac8e705922eec00f8ea896c7) (q (ReplayFast.packedGroup 6 0x2374103932e847f015c9bd807d00e2015c3c180e309d613dc02e804b251a08fc474883519f616d46348ef701da3474087423f80ba038c946807d00ae1e0c27584f7012a012c15f8877021e3b4468e81991dee463c2da939718dd043e28f8c03160e152c69c847d08f627044498c6f231e08fc0cc40e38096025458f80570cae0174071810f06da0ffc1bb826f1add0dde0a881991ac62c145228d071ca237d41bb924487ff00248a643778a3e1e4444c8edd1fe6152c4df89c10af61144266937286db012c2608ade821f012c8b440e380962c7c087808706da038c8b4420f8a72083a1b6c09500ae012c02c90e10553147c15440e38306012c198842300ae36f475b8c5f19ba0e6402d87e7089a24e4416409580ba015c07184ff10f60ddc043809502a235cc0cd85170a22358c7688b051782153432288e9095a50f204ac09518920db21bbc09500ba015c07184ff10f61cfc1b68377148e358c7688f4f160a2f042a4854d0776094416a437780ae1f4416a436d812a017402b80e309fe21ec1b289ef0d061e8449f87d686cb147c2a48b051a524a344748cfb0677077c963862d1ae5077e03e89df231e03b46bc40e380ba015c0ef808701c605440cd8d631da22c145e0849b0c8a0cec4748835105e0cfe3ef86670227044c28885488677017402b81df010e038c189815103363b445e086451ac62c1424d804b10e60c742a4854d0a2212b40898e330fbe41cc4ba431d884614045d88eff22d204cc3f183990662504465b8d7b10410c4e0a8819b148a341c28f8791113241ac6b98991137d038e0ef8095063a015c0ef851f012a1a0c043804b0552038c02c82171b7a0c4c6b98e850286052407482511cae00b400886330ae61b740a08683188e18cc02b804b00b236f46248f570cfa1f344b0431388460c4a00fc51f010e23a46f08bc3176e2eec5278d591a0e367c0cd849b031a15240a4918f163a13ec00f85c10b761c5c38e8587223e224c40c89ba863b1a0c02b82db0eb60dda189c50122d21f8c8488423176245a466e8399080e016c6b342a98846128c6288e5d073203a41ee41df809649f2087c04b0982016402b8dbd0846043c071c04b18be45a204ac05d00ae012c18e84ff10f60cfc04a8087001240e4783883501c60aa442783ff01f2077c22084ad0626153411a8b0108be0cea0efc1df0a2e14446ce8e33152e41b417b833b148d0aa6a1588e51786293c6ac819b05521522189ca6b1a1e3d3c58183c509360d4c2a642699a82250211cc4bd1dea0e0462083030fcd038e4178835175e38f204ac05d00ae0c7419f887b0096114c47488e5106a0254a23921b0b6a277c076914c812b017418e887b0096015c19f845311d220bc41a88e5098213fc4668baf1082213c1ff80f901c601ac04a8c6702fa17e4134836d0472113c0ef85170a2234e4719854d1a2a41b211cccb708420e94226893504721282134c17d119a21ec27f81d30892113c48c867f0b3e077c28685aa83bf15246b98b01231e3d3c54e81de83a732dc737841f074a1e7a071c31d00ba015c27f887b00960cfc22988e911ca20d44178baf109e0ffc0748841098215fc5c5831306ca038c20281d281c7012c5c588cd04d22464201867f0bf2038a201c4490b3e16aa1b2c50d0806152461b8b0105ca0cee7a783c484d32e2c46684c1196e09a4071c0e3001d0c4e43d88e5109e13fc19881d3986e0b941e28c8b17ea2502071c4c103a6038c2108c3706760c1414987e7208a16545ae40e398820d940714269996e233400585f904d2108461b83a506263e1c402844d126a18c46f5929f12b90ffe1e48ac51e9e3b4468e8b01033a06642a485b505521f02134cde907fe113413480e697172334260901706fe0e0462087e70606490c0be84c106fe310480b8cb7104239bc4cac3a5074e490c3f3445390f613fc5dc8bc317823d3c6818d591a3a15342a48e9b0a2e144469c845308ae0f141e689950b9e03b4564c85324590cfe43d84ff0a3e35742a487130e322c045828d031a522b0c9468bfd11d10c7602b8ac900120c74128833e96c73594778431d80ae2b2404380092072012c18e88cd0fc62d8c26f4469919a108c25e8c5109be0e640c1817d0e36336218ec009010e017402b851f0f06357477b8dab09de11a424f8835105e0c72564cac900962dd62608b698846405c0ee4b638306077257bcc5f03b92bb638882469593015c02590f7054a1e04412ce7d0fa10a962608b4702fa263a087cc6702fa271a05ecc411d6d015e02b82d1054a043c02b802f017a012c02e873910ca27248708d6f0342279c943916515922bb4217812b104a02742b9866f233233f2337c9a10cde0f72576c0091b6200242a490590a2a143c71990731c7241c2412c04b1ade0eac4f390e1139210bc095838106fe2f4c41287e712fa2c9467e885b1cd6072431848259262209469f43ab93ce0eac6284703834245944e4928713ce35bc8708765266633f44bf8c510e052b2644e800920fd29b69998cfc8e7300243bf889902ca378ca158835105e2e145bf8b791ab23a946838a6113622f6c3ef8845108e26e439c864692373acc68f8de28b8b010c1fd456d80ea4082087c05705a2015c017805d021e22742b6887b11ca2f0468e82a50b3700243e1456d80ba043c02b80bd00c600242b68835105e) (ReplayFast.packedGroup 6 0x1c742d48b550c96215467d409587060f62029c0bf1cad012e025819f01e206844f3805301c5015ea0290b880a7025402b802f00ba014c44e851b02c21e040e9854915fe2c145838e511a52347432788e70b521f020e9c05300ba015c19d8985012a00bc3c0819f113a146c2758e1f001247aca158dab105e21ac2ce40f1812a015c078819f812a00bc02e8053113a0cec02b84ff10f623949658bc280a7014c103809500ae014c078c05d067600bc28f88990f2203c43ac89f5194213f42a48aff0207341c5ee40f18f22147ca328739001213f43dc8daa80a7012c04a842900ba0cec27f887b00a603a4849819f03520cc40788fa30a9903c65808b051e9e34a41e488e50706222c75b40538762025402e833b10f60db434e82d900ae328427f802f00960edc28b851102062c045828c591a52191447288e919f6222c44a8421106a38cc3ef844f037a284c19481d30282250c008805318d203c4a4e405383d201d42be805283a710a40db81d31a85040e02b805d00960254017833b10f60db41d8869d19420b641db85110a2e13fc214854d022612b45998e3315ba2a6c21088e517722edc62c8f4f1a0639441e28103036e05044a1801108ae435c764445780ae193c32587870ab617ca081cd430176040a1e2c7db10f642f44cc82f710a60f12081ca9b157221ec1cb83c9078a040c4ce87fb05ed108602e804b00ae0254017833b10f60db41d8869d19420b641db850d09fe24fc445888f112a1a143f48421128605a402e804b00ae0254017833b10f60db41d8869d19420b641db84ff127e27bc317860310be160c6db4421885200bc431862e876f21ec27f854916022bfc5828d031bea34a432288e511d241cc67d888b112a20d45f487df153e0edc3c3878d0ce606fc4cc8e15080b09344bd43b7876e05044a182b10566004412581e918d10ede681887b085206dc6a180bb03a6113c1db824f049a4f121dbca690562040c0ae8c6887630cec43d84ff00ba025401780570f020ec48e68009057e20d4417942b170a223c6ac81130fbd0ec604a802f00ae1e0419d887b09fe012c1c9c7bf16f62e146818d59133a15242a684571c8d0db604a802f00ae017444c86d51aae32821b2c83520e60e4c719824d12d2136c9ef433b812a0cec02b851b06ca015c017816100c604ac025842f00ba0f7477f838304262b4468e82bf0d3a1d644fa92a50c650d9604a802f00ba0cec44e80570a360584031804b085e0d942a48aff160a3514694821311ca0e0c8c64365812a00bc02e889d00ae146c28084ef19421e0400491eb1b562cdca15433b812a04ac025842f163e080c628844d00b237a49df82fd085e080c62886a51a86360a15fc78100121f02100c51f0675077e8c7819881db12ec8b140e396e6473a04ac057012a146c0a7805d01c608048ec85491ae603e40768aff160a01c40ef8a111a8a34a48e48cfb11d2239c43b86f88403017402b809501c6080428d814f234e13ac15f8087033629146b18ed11a8a2c145e091c90a96101447488e7112e167215fc05d00ae025407080e304020684870851b029e469c21c804b09820d9444e82bf1f7629146a28f3507610afe02e889d00ae053c15f83b7143623921b2c9e7034243844e485391f8a083e99983ae8403146c0a784ff0a9235cc57f8b0503be351469493f5239233ea071c057012a146c0a7805d0096080444e80e30cae47647dd8a451ac63b446a28b051782084c1fd854b13ba2394264847908a2212469c420180ae025428d805d01c2012c07189c921c206844f386570a721bb437e909f1f76358c582854b094608041d78fc5066e3ed2100c9e71cd6273c8e340e380ae025428d814f00ba038c0438d73033613bc27d8d631da22c145e0854b0936127c4768e3281c7015c04a851b029e017402580e3040247642a48d7305aa2bfc038807d1bea351472b80c1017e0fe41f98e310556225c3be848522bd038e02b80950a36053c025850109de13ec16a80e3033629146b18df51a8a2c145bf8ae51d3634e423c847b07e60acc155877d25be37b2071c4fb09de140404a805d041e2e145e180e3123d083e03e807100ae025428d814f0096293c5128d5903322b9472b8d3908f203041f940e380ba015c0718fbb1ac62dfc74d87c325b21c642da8b5527e9038e03e80710a02015c28d814f00ba395c06080bf278e1ddc3be80e311ba16d43fe83f881c7146c0a7865527ea199c5aa87190f860c345c284792421025604a80e3040f27248708d6f034232dc35f8e6b12d5038e10780e3012a017402b8365040e021c1bb82bf20d50d9628f81510c3e0d946b98835105e21ac0ef8c6e841f015c04a820f0a3e038c02e836d010e12845e1928d08420d949638d7310ee03e42b9d18f047d12865278d590336067431681d0884313ac27e808700ae147c02e928d080a23a447382bf112622b472e440589d613dc0438835105e41cc67d87df1c66127c24d8e5d160a03e46b18403a31e066a107d0e10342083a1b6c0e300ba015c28f8207067715241b28b0510ee21ac694833b047f31bc67d9396840f038c27e82d500ae4dec11f80e3012a017402b804b251a081c768819b033a050c0a482bf01f2451c4744207a51a1e0c27584f70a3e300c583854b1a7211f423d89c1137a081c474907317d225e43a78e40840f)))) (q (q (ReplayFast.packedGroup 6 0x504402c831d0266128c6d9830f8a0e1db2143c009010a36c4143429780ba03c444580af00961dfc1878009181e378c22b87eb170a35645308297173a2eac0c6833d11124f243ee833b107d0a5e057830f0012378c5c28a4f0172197407491350676108c025916901320a5a187c0af0efe0174078888b061e0b1c28087bf25c62dec2ca85130a321db44c38d388b2b2e145bf8d591a524744a2b458789f613bc5c28b7f1ab234a4a2b945f0a3239a22a0cb8516fe293c694922f07e1115e44c877f285503c607884570012134c26d84fd1b6205cc02586990c2e152405584290a1a44c4273d093036d136e70d84d380120174057845d10ca13fc6d284bb90f6002491880b9094231a469587c316f62dfc6818d29133a23943f69446894301e407c819c890b31e43e1445d8012378c5c28a4f1ab248c405c81d1228a197222bc0f1058e360400dc45703a6219443d84fd01fa006c2818b0108221294283445783a621940258741015e115c43d84fd00ba012c07e8b91084211745238d631da231646818b0517820a242a68455174911769188199029a0232210c015002e481414441d3815e10846c0805d09fa074c07e845d1ac63b445828bc1251a078222ec899245e067499e886b0969108602587410842115e0b98926884302bc3bf8e7d01fa02bc3bf84fd009648c40cc819d029a023400a8e251a610fc694e86450cbd0f165c28b7f149e34a4917929d251a292c3ef43b7810a191452593b50172067489a8c6e81e303c443283b7028205fc0bc817317aa0dac22e808503363454143436b86d60b1a1dbc0f10a7621941db850106d600243e18b851ab2185c21191f522620fc21b5c8650a02017405786d700362c045828b0718b2340c6948d1d1282292c9da865f1dfa1f0c3df868514fa1de433986c70d8a0a0c6c986e0803701744328501015e33942a6934308ee1f9426884d3078a2dec5bf81a318b2340c1b58d29050a25044cb801b0cbe1b3452d81ce878b1f0c0258efd0f7e1de47bd86c70d8a4fc435b43b781e2219402e80af058e386c4218343801212c4042828716062c146878d631a5208d405c819b033a4ed4322865f0036051c50842878962002430b854b09de13ec3f284811a4d03c605780f10012378c5c28a4f11fa3564143834302fe05cc1d8916886870a1c05780f10012378c5c28d5911fa293c025834311a20ec62588009010a185c11a827d03390d0e58f91f4850f03c40578e1b06760a1c421433b8012378c5c28d590962021452a861681e302bc3bf805d11320c3c078817f058e140485287bf2102219c5c28aab1ab20782187c0af0096048465284e6824301743bf88991a9e018c0e9805d106220dc05a8847108a01743bf889900961efc0908b7f16f23a94683864d137226fc0a686f50a3243320e9d46d00b904863bf805d11321efc8408b7f106e20c47528d290c8e239442380b481e3017403180af0efe226402580f101d204cc5ea8501214a1efc01e908110ce2dec5c28c59149e35641428289033a06640f080c5214103c6163805d015e1dfc44c8501214a1efc8408867170a35640f08a0a815f012c0c280af0e76107407888c50abe1c943108663213103c6025873b0d0219ec33e85f70c1a17e42c4858b0b1a3d5c14a86bf0fce003c48a9452815f01740c2804b0d0202bc078812103a60c3c19d920311890cee02e802f061e002419d80e9090a13f41a1804b0d0201ac3068f250cf6322482b914286770174017830f0012121407e84fd06760d0e0ce854123bd0cee025868100d61834792875e861f002457141d3824203c400480af005e061422b81d30ee21f047de804b030a02bc078812103a6306444594790ec1074e445804b0d0201741a182570cf904860258681024223142af819f1c022f520cfc04b0d02485a090c18500961a0409091b51f8e19f2090c0f1005e012c09080e902662f5408f8501273a2832090c0f100121ea425883c51b622a52078c0af02420174017818500961d04078833b0c4216240cf83b7033a358c7688b0517824a34472887b0ebe0b1c0e484fd03c2329430e81d3213223120f0d1d12679074e0258681194a18741d885da833f012c05787410c42163419d80f100ba00bc0c2888b025e3cc427e819f00d632940568e85087a035c6ad419f80961a040cf805c815f00bc0258681061e1d0c46685890b1616342fb860d0bf21f9c7ab8c190d7e02b46aa8915015e201a090c05d03a6002483f81d3001201740c2804b0d02222c449888d03c2108422b84a119fe048412b8c4a8943017401788770fbe121407e84fd16e20672242c04b0d021d9481b85cc88af012c340805d00d618341a19143183246ca210c4ff10f633fc47489b71a3107864458185009610848da81e10c0a1d7a210c1d300120174695805d111a224c445800910e61f7c1e287c30a02290c5c243c580961a040998b830b9a417c82241d380ba00bc0e9833b05920ede19d80f1005e01740c2804b0d0201ac3068f2506da072484c8629118a0ec62ae92b086db13fc43d84b4867703c4017832981fa0b1a0e9c0f1005e012c445812f01d2425c79884fd03a63a140ce89b71cf9074e02e804b0e821a04035819f8c1a0d0c8d9914281e3012c3a0868101e23244462855f0c42412c33193dc81e3012c72d812e81c719341be9280817f) (ReplayFast.packedGroup 6 0x1cec00d80a301be040c08e8295038a3fd414e411d90f6094428189ef0fae1e840a887d1234e3b4428b8511178239a41f8410381be028c27f803b00961a5402a89ef0e76006c3ad82d50fae021430b87a1160a05446ec40df8076012c02a89ef0036037c16d8ca5098227fc64340df809600ec34a89ef0e76006c3ad836d0fae321c0a8877100d635545f1819b023a18ac2e88a450bba15dc72886488147017401d8055003604a405180df0fa214046b18ed1160a2f0419e864514964ed434240df93de012c34a875b02661a5a051c03b0096015400d80a305b63294260833a8147012c01d89ef0d2a1d6c09987e3190e504426f8d5501be2f8c315405580ba006c28f8103005e1e4444c803b01460154098867715fe341c4df89630eb227d44d44055807627d43ac804b0d2a04ac2128055185e2f843198e65120a0c44a1c40a389a6040c051887b00ba00bc44c8d570035134e081803b194104c6025803b0e761a5405581308147040c02e801b034e015428f90e315fe3944212812b00961ed40514055809600ec39d80548207017400d851f009600ec39d86950206134c0a887911132469c3ad839f13ea1f5c273805d1ac63b7c60544e798022c1493f8fe6873f13fc43d839e89a7012c01d873b0d2a134c3ac89f52735134e081805d0036147c27f887b0a922c045828f4f1a06358c26984e701d20f347ae82e90a823cc42c3883106aa064c8c7923518dd161e43d851f09fe15245808f4f079a0ba47ae8b051a52358c62c808f27c2224c3ef8c6f231e064c03790d714211506025803b0d2a16340c18605250a2312273c01b009600ec34a802d0b99134e00d804b00760db426982db1949136e55b839689a7012c01d86951fc22ddc025866886db012c34a873b0a6a1d6c798831380962fca081c05d0036147c01d812902a21e4444c83130eb227d432b819902062912189c05d0252226400d851f009600ec34a836d062601ac04284d31fe615dc55944d3969639446ac8bb728be515a094c04b007604a21b6c03b0036012c02e812906da01ac189436d8076012c094805d0036147c39d86950676176425185770a9638747f94129980e2812051c04b0d3200bc02e81b7028205a48808905201100ee00d803b05ba0174094803b014600bc00d804b0e82519426984db13ce43840d0836c89b71e043df8ad516fe223c694876289a7012c05487410d3204c68918926825300ec051801b00ba0b740d3403b8036028c017805d1c3e0afc5c28b7f1ab234a401d849b0252185c94e8a4b09ee13ac719809f25121a12094c12900961a6405584291a0900ee0518e1f007612c4212801b005e0afc5c28d59001204a4025869921c603c428681310eca43840d08c8f0c5e36bc615886282632dfc6948b851ab200bc02e8645276a1a1c32f403b884a04a4025869901563c3c3f1882102d2250c1cc890505fa04c401d44a18012140490e87c2880308942a640a381460b8400d43b786ce10621c9c0090a3e1e0c6ae8ef701e213dc2758b85094e38cc56e8a4f281a4cac250912c86d7128c23480f18a3e1e0c6d540a38036028c3c088250036028c078836b040d0db664789b5196e1eba1b5c36b0036028c3c0805d06da15043df436d86d6006c051878110f613fc1c9436b8036028c078804b0e822dd4088876513ce047e4da89a882231e0402e811f0222353c3c08d3b00ba1e0419e809f1a9a4ed2088c05d0f0205441b684ef09f6199c719836b28ae28e45e18bb7149e39440cc819b177a004c061811086db145c2528dac86d70174447811f0f02199c99e8d2c823f05443c0805d10e6219c08f836b06da1a14637833d16622bfc5828b071ca2358c68e8bbd03323a6ca35436da82e01721b5c05d023e21cc3c0809f1a760cf615d85492686454a08fc86710e61e0427784fb0f7e2e145bf8d591a520aec734865e81e3054402e851f11321b549d8905b1fe6211ca4040a380360b7c02586810e82028c64888c52096157c08e819e8147012c05190971e61028e0258741170e012c34080a3172d02be0258681194a2e1c559401b80360b44057804b00361cec34a805d01e20b2c27e80fd0802074c08f89f513d21f5c7f08fe500d61cd425191de83a71e944f787d6823f21ec44c836d286a2392078c05d015e012c00d873b0d2a03c40e9811f00b21d644fa89e90fae18cc3148fe501d2492c42f89111e76488202cc5010c2e2c146b18058823f012c00d8695023e3f841b5833d0eb227d44f4436b8096006c34a8fe10abe14ec4f78c8f0e62321a08fc4230096355408f817907364ee41ed841706d223ea19ec0af00ba108c025801b0e761a542ec833b097a31441ed85e51046233c42d833d17aa05fc1988c4c867b012c00d873b0d2a17646288399097a0f6c673842311f618bc1b38295082e164495f433b80961a547f0855d0e761764211870707022f546278307052a1c244ae41d380360b2a078c01b059d016669483b6803703c4445805d0096016400d869903a62194647887b0abe239488d831d97820a5e0048dfa83a7006c0b9805901e2222c05781d30012136c27e877f00961a6402e942b0f8205944358b851ab215340f084a3015610a438384e683a701640e982c680370164269801b058d016602c817300962342143c5870b290166078829710ca0dac6478009050e)) (q (ReplayFast.packedGroup 6 0xcc16f80ae80ab00cc00d802d0096025c6dd805500c233da04bc04b0d0201549418bd480c303a4099804d8a024762019c04b0d0200b43d680330e76074c14a8e6b20be162438782bd1e4900ce016846300960184026811d006641140818740806700b4231804d10f60184860803300ba006c025811d208a03f45c88adb00d60d5451585ec809b00cc00d804d001212c404287c31ad236cc5c2814b028a0fb452788fd1a1635641ac819d0762007472b404d80961a0404b8bd50e8200b43108a57009a02b2030c033005a118c00d806109fe026400484b1010a185c5408b03160a2c1c6878d631a3a08cc9d0819b0f82011c3798a6303f50266016846300c221ec27f803300ba012c340801b012e01540748f31145205bc5c28bc317f242a2030c02d08c6018402a80e9094204ca030c04b0d0204c2019c02d08c6012c340801b00ba026408e8033208a018421c8129020703f42504061805a1eb404c804b0d022f54030860d27864922019c02d0096026402e801b020610e4019820d211900ce0258681013200b43d681030252006c380812f1e8a3ee434f85611aaa00cc9b2412f8096095a06fc0ab1995018602586811aaa45ec026c5f9247100b6016801b00ba226c28e8061005e037c0b08791025e0a543ad87590dca14044cd88b316022bfc62c8d031bea351491a8795222a245c10983fb0912013440d892f17a22f6455a800714ca0e5485e81f8825f018401780df0f22006c0b0805d0a3a226c36a94751b5a4ec415f89370c9e19348408165094e2e1440788470fd628946ac87df016a267c1fe40df80c20b44030802f0036037c49b8d8081bf017402580610d3200bc00d80ab1b0205942178f0f1dfe059a030c05d003600b4096806101be1d6c3ac81c5059d037e00d806102a6017428e889b0efe46048408dad0f7e0d5c5c28b7f16f2037c5278a251d4a341c03c806d1e46084c32680c118da440c8564061803604b40168061023a0a52030c01b025a017428e802d113601841cf811d0391018600d851d00c204bc0cfc00921f504be0258681005a025c5ea812f033e15742b091430d3e2cba030c01b005a02645ea806100121f0c5c28d59023a07241059044823b012c39485890c4101860258681005a04bc6528ab3033e19c43368b2e805b00b401781a70f22006c0b0852b00ba226c1038061023a438c57f8df51a8a341c96d87950a42388c10983fb2392484c31b80cb0e9e07b418d946326e62f445858a75000e2bcc4bc826110e6109a08ec061040e069c08e802d005e006c02580ab199615dc650805d0f220584295889b21722bfc6fa8d451ca2341c3ca8f9104260fec328921303d607a4a27881b246d01860d3820700ba006c016802f0f220584295889b00c2438c57f8df51a8a341c96d879504260fec909863709aa032c0f6946310a62f4455a839480c300b4095804b023a1cec34c80ab1e1e332c0308c4e840f047401682d8834f047401682d0823b0174025802d0d3200bc00d889b023a51d40b293b102562d0445d411d805a00bc00d805d023a36040b2c51d1136002422b81651bc63c0c1cf891b10d62e1427e84eb07721674512812190220fd208ec01b00ba012c0168699005e069c0048f0309622f841ba405580961732016c01b025a147402a811d02a6081c09091a70059081e00d8153059e021425887f4805b047402a802d003604b4025805d059e04840e289f513d218cc9138fe0838b054c28e889b19ca140457f8b0506ba35cc6bc8d451a5201e403680eb07f619144728a1110221fac3ef4121803604b402a82ca823b012c02a873b00361474016812d00ba226c167841d0fae0b2c4fa8ce50a022c045828f4f1ac60484042811d01fa21bc047887b03264cb41e6910902963e9a090c01b025a0154025873b0596017428e802d083a1f5c4fa8ce516023d3c28080990c42162c08e8439062603f443d83cd05ca48f405285c708e504760258c070b99015602e801b005a04743bf81c50012037c02a8121078a1efa0e2c77f02a6017444d90eb1bc603a45c08b7e81bf006c0a9812d01be0b1a08ec05d00361474016812d0096047410385cd038a03a404b8f31234e13f40a581451d0a11bc1ae807b10d631a499640978096025a103c04b010a12c48f48e5c838b00b400d812d009604c62e68bd5012f060404b858d0c1a1cdc31a411d80ba006c28e802d0132047421c8129001204c427e8dfe8263026402594368253012c00d8741194a130477d8ce706fe3e1c9eb411d8132040e0258bd50b99026602580991419028e87887c2805b006c096804b0d2a1a040a9851d005a11748d382c6805b012c34a86810efe006c28e802d2722012c34086950242015600d877f00ba226c14387be805b006c28e804b0d02054c02e88d50d2a1dfc44d80a301be00248758de316f20b4c02a80e90059037e00d851d0efe017444d8a3f144a35642b583fa8147012c00d851d0d02054c02e88d50d2a1dfc096889b058e00246f18b7905a60154099802c80ab0174025868111aa1a543bf889b0abe186c90487e680771404971402d8efe378c5bf86311d4a3a8a013c1bb004d006e025803b0e76015410380a3003600b43db8294805b0154103803b0146012c00d81a913de321a00dc055007627bc0258695003600b434b40a380ba00ec025869500aa) (q (ReplayFast.packedGroup 6 0x4b40c04013805a012c0198699008a1cec4f7801313920182009c033008a328400984fd00360b4428d802f02c2017444e8fc310f6023c0578b0115fe0e241c383851e9e351400e91b91c461824996401d80360174019804505a2146c009804b005e2274047816119423f0c57f8d4507f620445808d0309fa02bc1c4887b10ba4c6a009c02d008a27bc02580330d3204ac00987590d2d004e00d8033008a0b4428d802f02c20b64650805d113a3f0c2808b0115fe2c0c0578c591bea35146878aad07f6014c2588e230026445448b801d203e01fc1a78d8f05dd004e280802f0f0e1e3487f80c11cb232bc0098e15053608b200ec02d0066011465082d100363f0c57f8df500960b6401792db0f2a093c0f68221003a1e7435f86c115b22d84390401d808a00cc016804b0d320b644f782d1003601746508fc315fe37d4017879503da079c0b089170a36445444e8d4500a6388c5818aad1ca22c0462c8501015e1cec3eb829521fe32a472c8577003a19441ea885524762af499e405380360174019802f113a011416881610a36328428080af070604ac21783dc808b006c02e8033005e227402580450012014c0b0851b0f020afc8f5942b170a2dfc3f589a3144a3a94818879507f20fec32781e918da204475c4053808a002402e801b006600bc44e802d00a6016427e8ae3139206849439165012e185c5828b071a5234748388a4b253a1f0491f91d30d0a449a04bc04b005a35bc60c89e700360eac0fa405980a60114004805d003600cc017889d005a012c04b89e7139243840d0928722ca01643e18b7f1a52239c4728a4b106e02d442087e7126233f469f897f1a12208c60c844d038e042a02cc02d034245944e492871ade012c34c80ab085e0eac02c40978012012c34c85010f862e146ac86170a9a02ac21784a300b3436c78740538066386a022c01b006600bc031804500a61e0469d90b880a700cc6c040459c3e00ce022805305b600b402e801b00660114029805913de012c39d86950a3622743ad87d70f3a1afc5f189c9073e04cc31940598a361e0400482bf207236ac5c2821f13461e52029c0450066006c02e805900a501863ac90a680b3146c44e81530fa229146a283fb1da22f046b18b0515ca27741a6856a80a70b540298765005a279c0258741023d014e02e801b008a146c019889d073e054c3c0811100b247646b980af0026030402940598a3613bc27d8dad00ab34e423c847b2401011600d803302a601640228055001201848d384fd01fa143c7918a471ac631645828b7f221a15343e091d3093e030a030c02d00c206848b289c9250e279c02e80330036012c3b2933319fa34fc4be897f1a120f8c60c810b1cf6163c0e34055805a01844e489e700b2011400d803300aa13f407e8f231ac62c142a684a3178d01560258741005a06848b289c9250e279c999805480c30164022805d003600cc44e84ff10f623945e18a4f1e4612ec1944059806600b400d804b00ba1a5439d89ef03a60b2c16782950ea61d64735805913fe255c25e89211db6398a022c02d01d601840228033003602b404b40eb808a0b8c07540ad801214043e180a3015a2dec28a876d044a13d2075c02d0036012c02e8133012e279c8708d6f0e06426c4d4843b183242ac3378a370ac217ea04bc0450012006c0198153012e02660428d68812f0114004801b0066026404b87f281871de435d409780ba006c01980ad00da01e40a9889d0096025c06080c3015e143c0758bc3176e28946ac8e5107ee1534325864d093e1bbc40e91fc81d7006c0a9805d113a012c4ee864511ca21cc98d8811101e0fdc3d9864a815f0b5c2a440ad8012462a04cc0090fe6017444e80090ffa13ec27781530132025c00280c10186084c1fb851515ae2a841958811103a27745a4864a8133002403c8d68812f00243578e5680c3279c4e48d6f0342072494389a122ca51f2022c04b0e8200b4163804513ce27240d0928722ca1afc7358055936a33f2022c0450a02017400d803302a6227451787790ee601847918d791452291c28a876d00aa2fe462c84ab0006095414240618066006c0a9805d113a28bc3b987790a02012c07b80eb00aa15246b980a316022bfc582806f1ef6340c6a28d2918d21b1439140558a021454287876d095614b473486b717da2bac12287f8808b140402e801b0066054c44e804b00aa1454287876d1a72115427a8a4716022d0c5bd8bb91e46066c1d68efd0f86277432288e501d607f44398b31008a17cc32540559ae635e400980eb00a7012c2a48d7315fe02346a285c4806700b400d804b0066146c0a7805500a6469c0308dbb012e279c29c86fd266631843b28b64812f002427f8db11e09018600d8033029e146c02a8053234e00b4025874100c2279c4e490e1034214e4107406180aa014c02e801b0066053c28d84ff10f63c148ec8d731fd62c1407480f91a52025c575806f14210156019804b0d0200b439d89ef0f421f5c14a875b0b1232a416d823b252d014e00d8033029e146c02a80091b661f0c6b484a7095a2e1403c806d043e293c4d182ab1f762f3c029405580961d0402a8033005a01844f389c921c235bc0d081c90a724a5c4a483ae80c30154019804b0d02006c0168061009a411482f8589208e157c6de87a724910136128804c812f) (ReplayFast.packedGroup 6 0x3144a3d909a8413030c106851d0302143c28a824504a20b1c00989ed010e04a40998a4714921c7c2568f4f1b3e0822128c01313da00a40e28add068a357c49d4245802627b407780fb020200a40e28add1c660d144ef92a31ac108ee23083cc841b0834163422180261f0c3df87130e3216c43138610841f004c26080ef01f604046c787c30f7e1c4438987190ce61dd44f689e4841b2c4c0c042098026129c2518009093e07f4438888326661f7c65f8fb5101230343f387ab163107f60098e3315360f341e4838903fa170401a855305ed07f600987f106a64ba42aa880f0b7107162188c311f1d060600980c303020b2c07f82090a2a143c0fc84f9059e38cc734808703fa07120fcc2cf0026143c28a80ff1de23b445e08013010e04cc5ad84ad093e071c719887503f1082600982cb01fe060406181c909f213b416782078026021c72e84a7093e071c71981fd90ea21a40fcc6f920e60b220e4c01301fe07220fac4a7095a127c71987df157215ec91d864a83a7004c47185810df107260098d7903423a142a48145029621d4434807d13be2c1450886f919f650920e3c1c52875062e0c58012838b004c0ed8ed1178223a45ad90728343004c2a48b050317358c694893b11d22d6c67d4181818606044fb818b0d1e0b3c16581a10a3a4a2a0d0c9f713fa04a46b18b0509fa15142518c490d1e27dc7c68c128317060406182cb0342143428e818b09fa071425181a70981071662489f712be3e3460681c4834f004c07f8132831710c40c58b732382478c15c41a181860b2c0c081a7059e004c07f8f231ac62c1427e8545094627dc25381c711fe243c48989110ae23f940d08c0d22ca34fc0e2ce6b13f637da0d0c0131e46358c58293af010e29246cf8a451a8a291c63f88ab1b52068427281c515b9071e6248e06838b1c5c86385df16a9069e00980c3059603fc7918a451a8a054c0c084311e82222c8c241a18026054c4558da907f20fec56b8e3307122a8451a86850656154c6e541818026030c39689f913fa0b2c080887b09fe3fac4c08fd1148e31647a78c7f050a21bc30a874d203104c61fc83fb07164f9a097c0130aa6154461c411f802623d445f86ab209d03f629d87a5191e04ba063ce6f083e0e9c3cf40c3818e10ac07e84c1018604c40d0811e8263031c21580fd018613fc08f857f058d047e16780fd8186031c21581291da22f0408f40c78186031c07e8131098206040d0c2c71956004c27e887d0202094ca348fd11d0a3b444db8240830303f416741658e7e27d448989608263004c0638f2901fa030c09882cf02ca22fc35589f3209d0596009901707b62b4c47b86ab030a39bc20f8de9132a1132098c0fd098104be6248c1c8257004c3d2853b097a31445b98cc5199e33244a689fb0d5a074a07ec0c302523b445e080fd023f358c5bf8b05148e3d3c043811d09fa166c165411d802621f40808e850776153207ec01301fa031c7a08d85117e27cc8278f8d0d56312207ec0c3094603f445e88bf0252358c5bf808723be0b2c0048de281fb3d04063c0c70026030c27f887b0202047444588e517722f0c7a78a4f1ab20f34172811101f9047600980c3020613fc43d8101023a04bc095838105ca0f347a78b01023e004c17284ff02821ffa095c06b18ce05e40b24103802613fc43d8101010e04a40998e85148e3b447a78bc1077503f607e8380818f004c06184ff10f6040408e812b1bd20cc406382e506ce0f345628f4f1da22c0409481031b0a22fc62e84150606490c0c0844c8207040c18089d5023f047c737410387b6040c73740c78026030c08084ff023a04ac1988de9018e361445f8c5d082a1fa4097838100d60684226844f0262319c05d80131b0a1fa445f84ff10f6040474e8fd11d0a11dc5238e351c663d3c63f8ab915360f241e6839705ee17842aa86128263004c03584ff020204c471a8e848343004c262813118ce060613585ff01cd04c6009806b09fe21ec08080b1025204cc7428011148e05ec23b8f4f1b3a49a41e6412f8186004c08084ff094604cc26040c78026030c08084ff023a23d447b81310892031c1c0806b025e0596737850d1d0904be0978012818f128c0638133810e3a72098c01307b639bc097c1850d5627e2095c12b025e3614182830313aa45ba097c4191d6e0f6c18089d482570de41bd84a300d63a7208ec013018613fc43d810107060f245628f4f1da22c0408e8de906623104094812b018e1134097838106060c043f383a9001d04be07e801282570e9c1d287e70222490a094c013010e3f4208fc50d0a91047600980c310f6040427f838307922b147688f4f1602044407e837e8223128c2a641038282066207ec06b1fa103e621182fb05fa03dc1ed89d522e5030e06184231bae080c2268a3701ef37a41ed842305fe0bf44ea91f5082e323c462839b19ba233c00788230412329c1b980688187030c075c4231d8e23da06ec9f920a1030e00993b90e2a1aac21189f91d8e23d2060c2ff100d02d62b78012812f4ee404b80ad8846361417f8b5719b1025e1ed842322620372047c4b528690186126824b2045017671b8c7b1585016627684f915ad014e753864c80970cc462085a0808b3e7429a923c8067144c734402f9e463b4c4ee402d88460f6c8bc8416803b108ca01401b8306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ec2808f2302a6291c33f8d7918b231fc28a86328eb337e44f88c948ea721ec27f81010f2e15345808b0518fe358c1a78f23033217743458d25183d1d3617c83588e87235c189473d8862303445a82ff24791ce66fc875d13521cec3eb89d111e51cde345904e82ff00240428234805b36846aa81dd066205fc898802d01591cc600482328e5310ac47a472587860e9c1cb4041829e0aac7dd92f9174e0104077808c81f3108c8fa826b01f20dea391c4f71cd11c863e18c81069d1c7e21188c50d360dfa381c84d069d1c0647286ff875a0e9463746fd98fe0d52379c3a5069d1bb60ce8de10592292476883ad074a2ab45e08abf175d1b5e1f1834e8d670e2c175944711c51abe2a783548d5b1e0c62146ab917e1aa66fc93988d4b30c473a839b026d1a863df8b850d6214e22fbcdf90b8727dc8274567917e1a2c639440b913617dc47287751a99034e211909101a6452c00782fd0d0d09ae2118de906623104205869b0fce0f6442c85c305fa1134007826b263d11ae211913101a603e434340d38846034c23582fb26463552235cc410846034c2b385c305f6375c23583d907363aba047c38b02c62264047469b88461a6a34ec8e711d20eb437c469b881639d234cc423080e0f622b3c4231882034c610856681a737a4211844d0406108c2268b170732034c1ec82fd026d1a5e7198bc116ce239234ac89d192e3c8a343d14b1f051a0e17e83671e6e04da340c589155d19967138d85042f1a6c73a418f842e063a009c665002519fe3ff80128cef286400943cf879e004a338cb3d002519be5788012881f103c009417b82f6004a336d469002519a638f8012868b0d140094663934e004a0edc1db002508ae11580128b931724009465fa6f2004a32bca2700250d261a480128cab1d9c0094651a70a004a31ac9cb002518ce3ea80128c63283c00943bf877e004a317cf93002518b640980128107020c00945eb8bd6004a315cf0b002518a682e801282c7058c0094627a55a004a2c2c585002518869698012806b00d4009461da8e2004a30dca87002518667cb80128c2b4fdc00943b38766004a309d0d5002518469068012835f06bc00945818b02004a307cb5b002515c62b880128c1b423c009460b9d86004a032c0650025181e54180128c0b3e240094603a432004a300d089002504ee09d80128bff2e2400945fb9726004a2fcced5002517de87480128387070c009425984b2004a2f9d07b002517b6a2680128bd3288400945e5a18e004a294c5290025178ea2480128bc33d84009441b8836004a2efd3fb002517367f6801283ef07dc00945c78e7a004a2e2cf33002516c637f80128b574d5c00945a1a6a6004a2cecb4f002516569a280128b1f344c00945879c22004a2bfccd7002515d692a80128adf4bdc0094561a5fe004a2afd2c50025157650380128aab3f4400943338666004a2a9cfab0025154655480128a833fec00945399faa004a296c6010025141e7478012826f04dc00944f59ee2004a273cec10025063e0c7801289cb1acc00944d38d52004a25dc6ab002512d63b780128943306c00941398272004a239cc57002511be350801288c7294c00944619d3e004a21dce4b002503fe07f80128203040400944398aa2004a213c607002510663058012882b177c00940f581ea004a079c0f300250ff62f1801281df03bc00943f78aa6004a1f8c5e900250f8e2f08012820f041c0094105820a004a07dc0fb00250f162aa80128213042400943b19106004a1d6c87500250ea64368012874f21c400943a590d2004a1c5c87d00250dd6307801286e71844009436d8c26004a1aac61900250d4e6148012869f1854009433b995a004a194cc2700250c4e2ba8012862321fc009430590f2004a181c76900250c06009813b086223d4009813b0862361473a839b0816063c1e842ef8f0a1d3c4df429b8026177c3c28df2832f05340cb42098af21e2c526418185ee2a6453b40c38026030c0c0820903162a146008b0516fe0a6c07f87c30f7e002438c84c10572140427c84ed05a70af42a58d3908fa0b4c65542d7913a054c7918a7307f50b4e009889b1aea26ec3ba8beb21d221a44bc42bd8a02130428e8caa857315242a682890a2a143c22a8d38853b021c00482348537030c0c0820903160a565bf82578f86091600482c68317004c6b18d29031624ec5ad8875213a33ec47342098026060410480ff0186091427e82550f36291c6b18c59160a2dfc14482850a921f0c22a84d10012361a12ac01309fa03fc2a691df16022c14583807100fa31fc6b182219a3a08840cc42458302082412a8501048909560c082090186083c1224253916e168c17f87c7197d083e00980ff068a141c2a6876d1d3a2c045838d7900e201f463f8d1d044108360048235046608347ef81fb009e16e2106c23504663f7c37b85b8841308240c080c3041e094c27f820c84a7030c28e89ed030210c4122872d2629083e00982090302030c107810104a2094c25382c684a7397404382c684a3004c27584f71b4e358c5828b7f0a96166c69c420f802609141a2854b16022c14583820f18fe358c68e8e5d18ea066403e8220848b004c21889f318623d0499d8e12841f2c145838d631a3a31d43e18009041d0836009851d13da143478e93330d5623cc6068cbf096e) (ReplayFast.packedGroup 6 0x4cf415d866706790d9e00982cb0e7601bc182801302a21a540cc8a471da23d3c5e085fb0c8a23a44458899112a4c6c4f787f1072e108c02f896112be1c1c7358f7303c2375c6aa8a37196e0da48a5405f884612f46288cb70732007402f83671ee633621cbc4ff079907864d786dd264101be009806f03c2082c1cb82c68b57082c163455f948e358c7688c7f16fe2f041aa834f0f861efc47288e9109a1b0c6ba932c872f01bc0f0820b060a0c3c59f8b8506aa1f0c3df8e9b0d861df47bd430f949e35643e691bd057613bc27d8e3285bf0c1430a90550d5a2dfc1ab8e2e841700247a841e180de0c1400982d50d121cec2588085033a3974768850d17822394445816f0a3e0b2a0b7c9ef0f4205ac3ab87d680df004c037817b001205bc1638009060a3eec0a78a47202631fc3be877706aa1b0c7bd416f80de05ec0048ca50e2205bc1828013058e07842a79079168e114c27f83290f3623920f0c30506aa19c459f8c7f149e2ee405988e9168e13fc3cd417b860a1f0c3c5872116f62dfc63f8d2906aa23943f7884d02f3202c98d416f860a004c0b682c70f0641542f98b7b16fe224c4468c7f1a520d543db88e882db00243e18721170a293c6ac8199033a06340648f0880df0c14009873b0d1201bc06389ef0f420b2c3eb8fbb0eae291c2c48c7f0d5e1742063c12d059501be009873b0d1201bc46689ef0f421f5c3ab858920ea19d442f835280df004c16580c709fe01ba063c51f060a15245828d290fa901be009873b0d1214d40ee403ba4a20e5c36685ab16a22ada009c0c703c205b42809221002601347918a471ac619dc582854d068a0b3a009c1e1007627b4063850102da01bc45c8627148e2c048d1819d0a9a23fc1a8801280df00ec0638501244207843fc816f059d00ee0638501244205b492282cf0a02491401d872b0efe144c28c876d16f62e14336817b18b2293c03d806f15ba0a1495c819882db031c0f08501244205b4026891d059e19dc3a98a47045505b60f0816d274905be28085cf148e2c042af416d83c2031c280922102de21ec45f868b02da0b3c350822b1896291c2ee8c7f069d05b69108741258e1f340358b3f02d905be0c38764818f0784105874109823294280816f10f610c477d837f05fe3c040bc924524e6310406341798d16078a0b7c20b0a023294260874103c20b7c0bc89ed128a4a5c4b0816f08563bec99080391f0d05e60f0820b0a020b7c65284c1248a49cc2158efb06fe0b9462080c7236e17346fc854f1fc1031e215898f05fe0bec0bc80c685bf32943a0868b03c6176c2a783550b9a2cfc1728a891ab23bec15c842a8417078428087f510f6082c3b489ed1ba61d6447c82df0cd20c3c6bc420ba74a0904619820b001236c23fac50103c21fd43b487ff02a605bc6bc87590a2a19a43b647ff83c21fd48cf87698a020784939842b0ed21ff66fc910e8ed3140401d872b0efe14645bd8b850eda316452787688ff337e406e47f583c24e9428081e10ace082c28e8b011d0a35e462c8c7f1a0601e4951828906aa13d44ce8bc91f99159e345842b117e159c12089f90d42002462585dd0e411fae4fc87e388563fc2063cd850fce0f6c06347db8a0200243e18b7b170a31645278d5923c20a24142937d037a2f3c28b84a70a8d09063458a1c83c30c140f082410fb614043a788e511d24ed43da8831265a1a145f487e3175e1fac0cc8595032e051c89d47eb8a020c145238d6318b2340c582828926862e923f1c501158228a46b18b3f17f22c141a78999133e1d2c4bd47db84820c14280874f0fab23943cd88e88e9f14041828bb91786316463f8d031ab20a24142834f133233942a681b9019a13643a787d488031004144424183c20c14026850104821f345e18bf911ca23a49da894110161a145d7833d1a2a1f423e6ca4f1ab2157e8de833c84831404182855f02a21f442fc8ed10f3609022afc2db0a0201340f083050fb61e6c474855f0f9a2ee23cdc7b510161e6a3dac84d0f6a42ea3edcca50a021d04182867111ca153c5dc90790f9b173c5a341e1860a1f3428087db11ca23a4449888d0f3607845808c591a0619823cdc7b726360d543f6879a8fb714041828bb91786316463f8d031ab20a24142834f1586266454a8ce50372033426c87d588ee287a3e6c3050a0222cc3e3cb01154e2c123dcca4f20551ede3f7931a8f6b2fd459d834e8dbb1b74183467d801e0cc4271440982fa28ca00dc17d0036003a072c0e50a5909ce211840883b31e843448423119a19ec33e84df0b12163422482fb0eae09cc66c82930736076400742f384960bca36cc8990bf62f0c32eca4f1ab212d60c680b98172195432e42658db212d20a6c14d04c91ece44783e30c951e96277899c8f372db44ce478b860a34aa190c60d064211ca3c2c65509de13ec23f8adc832f01bc0cb476f92ca259c2fa47698cda197411293cb051105b60b6835489b721ec7a78c7f0aba0f241b684450ab60f8c26d41e38a6a10c40f147678d7a0c4a016c75f07b600b23b2cdf914391d8e0a887910a3e37d47288edd056219240f5841507fa34da3b0c65515b91d7e2188ef527720cc47b9402d886207747b583311dea00b2115c22b0aa91d6e2f6834f07fa09822e7c87b18b23d3c6818e3721ae2c441e490f31592173a0b7c0ff02de)) (q (ReplayFast.packedGroup 6 0x76c0a28f090a3a226c2e480090f8636cc3038b8516fe129c25686ff144a35646948e330a92239c2648120809f023c0528009033a01ac0cc8017148202ec064804f01cf317c2118988811f029400484a3127a314425e80a5001206640a080171482032400c804f87161c8200cc3db084647d41358c4c802b029400b80150efe013c3df866d170a01ac5278f230332108c0a0806901ce023a00ac0a5002e00545238d6318b231fc5bf87c30f7e00243bd87751ef61b0c363835506e60a2414083a5019a17d4276919304c500560528017002606640ce8141007e01ac09c84c1040a064c44d851d028a102c04683ad074a005400c8227042a1522113cb0115fe2c1462c8c7f1a8a34a4140837311ce0bb4090931a842b13e42768199028a14742a5856b0c6a11f410a8b3f180a0dcc4dd9103254e25e210aca89144a0a041fa82ed072a0dcc55d8b351c16341c13189bb0e8e2702102c03f071613f421086b1011a2cfc064834e827302940ce8199002e00243e18b851ab2298409c82050a3a05142a48f0927910816004819d00d606640a08a4113d613f40c941398946152c2a6851d09fa039a052c0170596029400b8139059d065e0cc8595032e120a037c1df178635648f2806f028d077e8c48700828f152c2a68519279104e604284b12442067472e84ed09f2292476885191c662ab45e08abf01f3198c3428b6701c30e9447240a5802e0b2c39d801313ea005c0708a47148a3b4463f8d45178200b444c804f11ca239c1d683a52636202440880a50a3a054c1fd40a58e7627d421180e712c23e3448987e707b6337407c846b014a09ac4ea841681f3108c1c082fd13aa01a2073c423097a31441ed839904061a0c1ec402d8d1210740168aaf014a162434f85d11c56153c2ee837281c31cec00989f5002e06640ce814100d600b40a9804f0167108c03484bd011f3084329406987b603e2027c4fd011d00b6344841d0d02176200bc02d266200b400b851f0f0606748de81470d5a129425583571c66013c37f918917862edc3e68d07099a0d02027c4a5095638cc5eb851f0f0623a467f8bc3176e268c3e68d070996133415786eb24b500de00484b101e1005e016933101c200b402780370982077c3c18199033a02cc0a48143011a00645b4838b002e2cfc1aa4017802613045b481490286023400b80190022329428f8ac71346356411383c70a9613dc27583831a7211d423d847d055e0924073800d06621634102813900d23c6c11b829281cf1d0400782150d7a162411585d7048e0c4c146828f121e039c4d585dd12c60db44de8d071669085610a8b270d7d08ae2c4870d0bae25744878312806f00241c98ef701e235742118b850946129c3838a4f006e0a2a0efc04f0a3e00b43c180e1038619b482a86ad00d62e142518a4f1ab202cc2a484ed09f2064c8de82bb1c65064e2118c5f0e3e0dfc1c080d31882101c17f82fb05fa0f743f3800f01b20c22016c51f005a064c16a84b12701064e027801305b601120a3c59503bd01be25293c8808b1cec34489f5008a2acc12187351f1a154a022c9f50b12162c35f8f810e6a12e4469402d809e00b4022404f82a222640cc8a451da237d47288bc11dba3fcc82d88e711ca013c37b880f07c60eb475c404580261d7428f873b13ea1a2416a8fb30d7a3e0439a84a3096e3974469858b12a500b628f8013005a1e4492288990fa213b427c8a451ac63b446fa8e511a0e2c145e08edd1fe627042a588e7101e12249b98d38805b27d434482db098249646cc8e288027004c037802d008a27b40a3819305961d4c48e83450052082c0a98f23148e29146b18c7f1a8a2c145bf899f0a961f0c3df8efd0a2a1de47198f7b15721b0c1aa837306220ea431e900b2481064e0168147008a01bc0c9901b0ea624720c9c147029e00b400982d5010a064c0c4cd63160a146c8714147805a004c0a385ab059505b627f887b06aa17343148b3f06a2399a0a3c06f008a051c80d93a4828f00b403780130ff20b5427f9220808b01140a39299061d051e022812d005a01bc009868b123a0b2c21b81891c2501160168045061e1cac0a38b84808b0114016801300de1a2c45f82cb030e08ac43d84ff148e1a8463f8c4b0bba0d3a022c04520360c3a022c02d00de280c345917e805b004c0228367005a3c8c80d814d9ac60a52016c02d00de467a016c367008a1cac5c28a4f1e460d9c022872b170a293c03780130ace053443d819d00d600b20a6c367008a1cac5c28a4f16f631fc1aa834f07fa06640ce816d0299159e1b3901b00890d9e022806f002637e44fc82cb061e1d6427f91d908562182187c06f00260b2c096924509fe1fe2022c06f002605ec02289ed1e7a1d4c39b4045802601bc0bd868b061e14741b3887b08623cf41a288f71cba22dc458806b008a25546ef436780de1a2c187801302f605b43a08ca503c6176c3cb854f0c510c3e187801300de090443d84ff0ace0b1a187c01300de05ec0968783048221ec27f86a082f71a2c39d89f91e7a1cdc165887b09fe04b478287a11a4a2c043eb8d030eae26644b1907480df004c037830f203616ac037830f2036004c122817a861f01bc0098367061e0b2a0a3ca4f1ab2065c0cc8595028e363c6348334861f0c140a8830f03322f0c6b185fb276a19144748b05013e) (q (ReplayFast.packedGroup 6 0x14d400980b7820203fc0ee402f884610246aa800f01ce0bf425e868704e62c5a016c6890a6a355400785db0bb215942c487571f65005607d80ef149e35640c68f090805004e009801513ce00b401780b70272065c7918d6316fe01e43a0894f046e279c3df87710f0214cc1148b24832f3cf421b8f18827302dc0098015005e00b43a089e7274a13042068f2312be291c6b18c59160a4ccc27e82b8816f004c00a802f005a1d044a784c5046e01e44f388bd0a62389c59289331d221dc49d2933309fa1efc5c28a4f1ab2065c2a6934305e100be0098015005a01e4004802f0fe64e9203cc9e70e761aa45388c0c805f004c016801513ce22f47138e91096202140179221200e397427b84eb1492343c35483ff07821cc2017c013005a0054748820b002d00b600a801300f2081409c8741046e00b40a9889d1e4600bc5228d631da220c441b8d45160a2f044a791b9098a013c25593430a9613e49998596805b004c00a8139046e1d044f38243005a14eca3b8c8f016e2c948ee85e6805b081480d802c8487004c00a8139040a01e40e082158a7608dc3a089e7042a2c944779286846f1d044da422b8e82279c10a894f12fe50fc05b90b6842b279c647848b1e5504e61028079005a00242589221010a067472e8a4714923b4463f8d0f155a2f0411a845b0271081603c802d002a004c1058741040a038410a82c7044f3eec68a8ae4842b279c2518ab11f1a4232070c8cd01c23c6c0694205802a00b403c820b0e82004c4f38205044e1eb4641822b042a209c2de422b8e82279c2998c0912c1089e7dd91d91ac63b4427c84ed160a2f0415d86630f46183c75a420581a623343a08205196e12fc60a420593ce081410a8303139a23ba10ac74113ce16f459294851f1908166c5830281c31d044f389b520e9034e4668e0280f3004c00a89e700f2130494b8f5a80f300b400a8013001201e407083ff0fe6279c67b8f1b183239ac3d580d281c301e4009801513ce051407087ad190607fc25e8c5122ca51ec81a41ff93ce1cd48cc895881c300b400480e0828b279c67b8f1b183239ac3d380d3998a3c7a03cc02d001200543e18b7b170a31645278d59033a066403580d300f20ffc29d840109fa108c2358217191d034e00487c3170a356452781db028a3c24069850f0a2a38cc9e4905881a700246d991770a9101e601680090f862e14527819d00f2066400a88cd01a6290429d846b09fa27aa069c0090f862e146ac81c30936463c06993c90a1a37fa070cda51f7500b6009801501c20b540168017059e07063e881511ac63b445828bc10576198c5258193268635e4288804e832713e4276804e81c300b40098015002e02142589221033a39745238a491da231fc6878aad178204e427c80e1029b36ec16541398cc612c455f84c7009e120423f8233045a0d64363802102720d2417c88e509fa07fca234139952e2ba4090c3a50dad038639d89e7089e13e43ae8cd104de023e7e48466809f39a471987df013e0382016c013002a1cec78f897f0892005c4f3802d02a62274791802f0d2a29141d683a51a8a4c6c67b881113f630b41fd402d996e333c4fd8cd0802f1cec4f387a10d122abc2c48e6b274e4234068897d06a5005600b8013002a00b40278d6316fe1cac04740c98e6a0c4a03dc07b0aad02961fe8648811f27cc3458f3d1e3210dc8bf404f802e00b40098015033a01ac0428741008a1dfc0cb8f23009e34ec037d1e523f63cba027c9f31c4e222c7768d84808b27cc50a402d802e004c00a89f3005a358c5828045009e0b3c09684710ff1013e00b8013002a011404284b10c2e297438282cb09fa1fe2022c9f303823cf421b86aa805b00b40cc819d02a20214167402da00e011200bc0171ac62dfc0098015005a1cac4f9868b0b361d04652872f156500fe7c68492805b005c5238c7f002600544f98df90e7617dc09682cb005a14740a991a71929005e009801513e6005c3a084c11f1a124c79192bc802f004c00a819d00d6005c0cc89f3001200fc79181451e7a3c246d881d0807f004c00a819d00d6005c0048199028227cc21587371e520ffc05c877f10421f0400c8b851ab2074200bc9f31bf21cec2fb85d91e461cba00ac0a5002e1dfc73e8017113202943bf8015032e35340ef4017802a029400b803f04160b1c7688bc12312198c6b18b7f160a291c63f8c590f7e1f0c2af877b0eea0e947bd87df0d8e1b0c8e8945b05020dcc27684f90a32033450f403f802a029400b8199033a165401f8085009e226c0a28c6900de0b1a027c03f18fa0b1c06280c9009e2c045828b0718b234a468e828123121efc3e186c70165013e06483a5075a0314027828523a22a143ef8d292311013e06483a5075a031427684f9009e150c252835728b64f2471987df16ce023a064c0c9018a0d3c59f8c7f15122ee414288e909da0d5c027c0c50192013c5808b05160e316463f8d291a3a0a041b9834f23121efc36580b39aea1bfa027c1470a96153428c84f91c6639a402783ad074a2d9c3ef933d011f46248408bb9178235d462c8d1d1d060a02027c721069e2cfc54482810d8e482a00ac0a5002e0054027808f1ac62dfc1228de2811f02940278015002e3c8c0cc819d028201ac059845d058d013e00a80a5002e053400a8017058e02940ce8199009e) (ReplayFast.packedGroup 6 0x1e0c28f817b094a12ac0c381d7a8b206464d18d59281a15246c7865914c6132c39382ae830f03fc08080fb01de02f45118d5d0322268c32c84cb021905ee356820480db00b4006801301fe040403680090962288c47e8d5902fe2984871861708b6144c32c40f78962021452788fd1ce6036e398804718f902f63c18ef71a7a2dfc0a4918f1a5228448c4866303be22343ef406d802603fc00689f50e761d7472280bd1f6500b60068013020203a4016806d01b627cc0e28f3d1a4614743bf81531a8d036e00980ff001a036c4f3813901ee1d04260933312bd04e64f381392666464209cc9e7097a31448b2947b19ed03de170802c81b701b4016801301fe04b4163851d113603ec07780091b6612b42538a23149e28946ac81db0a9238cc26484cd07f20fd40a581f11022206c47381d7137501b60098101001a03a42118c3100da27cc6c28e2680db004c08080e901fe108c618806d191e05ec38381dc80db036c0098101084603a40368dd708c6080c07b844c81b7004c0808423098232944c7865b06fd01b600981010846147c016878301d200240178d5d1dee03c41b58b85094e1c1ca068655051500b6006801301fe00b403c80c70bed00b600980ff001a1d7401680c719ed00b6006801301fe1d740168b6519a100b6036802d002603fc05ec02f059501b6009810108461cec00689f5098232944c7895f06fe20a44ec402f913200bc5a58bc320b6010620c88e4805f147c52789a31ab2381476e821f0a9500b6009810108461cec00689f501fe03a4400802d13b205f400ec39b0179003600980ff020203ec0778139001a27b479e8029003a054c01783450082232c163402f80da00bc00e406d801a004c080813913da3cf400e8153005203ec0778759068a01043a084c113c9010600487c31ad22e140368d591b1e267c2a585151c65007609c8013020222e4006c01301fe0074020808d058e00740208013001a0234182813901de053c0c38b8517862fe474d87bf0f864ed430787a30efa3dec34286c517d239e2046c0091b62036a020c00d003a00be00980ff059636ec16a400d803a0c1400980ff01f603bc0068041113a23945e18a4f144a356401781e0808304e400e800d002603fc077808d0082078616380db933e002433487c30a9615345c2851509f6293c0ed8e32811b0c145808b051ab2340c694860f15161e9406d4041803a003409c8043029e146c182801301f603bc4cf8ae5081e34e423c8dcf1122036c5278041011a066a06dcbc317f22cfc182862b11d22a2c3f783cf06ea4aa44c94041829e03fc08080ef13462894a068041279a1ddc53d826080870024334830c801b00741828139002603fc07d80ef001a22744728bc3149e28946ac82cb005f054c28d8e05133e0fec2a58043081e11e4166400d93de1cec01687a10d120b54165800d0fae1d5c2c48e6b138a36e44af401d8272004c07f80ef003a00bc06d81e106860b1a0f0c1512632061c5c240db805e007400980ff0596036c16a4187949e35640f040db82a20c1425880851c0a35849e98d631da213bc27d8831106e2c145e0849b009d00be00e8139002603fc07d80ef119a00bc12480130272007446680ff005e0c1407d80ef00be061c0ec81e1148e358c7688c7f16fe2f0406d41e1857615fc0cd833d00f604620ecc2bb231e4b3408c833c835725844af89310fce200c2314187860a2c045828b0718fe34a468e80dba76a23944748e9b0f861efc40586e7175e3dec42686c306e9017e2588085001236cc6b487c30546090a017c73b13de1e8434487d70eae1624735907523963f3a00ec139002603fc080801d005e0b1c29d80090f862dfc69485fb111606aa017c01301d2040407f8139005e007421181510f024c6473f8b7f00d634a402f85fb0e0e0dfc1c0888b18820bfc17d82fd0fce32dc26f8821001e260c06d931e805f108c46684690e0e00bc65b82fb19b2101c1bc401d802603fc00e82ca82f7108c25e8c51196e0e641db8cd8803b004c074810101fe04e439d89ef02f6108c0c3806b1aaa38141cd8ed1178217ec4458dd719b20da400e4187802603a408080ff02721cec4f7817b0846017c4b0895f1cd6078202fc4230dc6017a0bdc2cb005a05f40ec4139802603fc0808139030e04b4165834502f624743bf8a3a82f7061c09c8013020203fc09682cb068a14740bd877f1b5905ee0c3801301fe04e428e81010d1605ec1a2854b160e34743e18711001232940f141878272004c07f81010ff209040c3872b170a293c6ac84b5058e1cac5c28d59149e1dfc0a893ab0afe195419a42418272004c0808da101d209042608ca5131e0dfc62083a2848304e400981010ff20904395865d170908a649789ba82730c1409c889b11ca2f0468e812d002603fc12b82ca827304e411482730e5622641434273827208a416f801301fe03ec0778249858e09162588085001235a43e18c7d008e090e5c288fd0e6108a609c89e10026040421182430db208a2121c7410982329477d896112be0dfc183849d10524c02114c0130202108c09c830501d200243e18b8516fe0054694818511ca222c3fb413982720816009819781fe0b5209cc139002603fc1658085060a03ec28f801521c62f0c58288e511d2358c446819b231e4cb209cc01301fe0b5439d86d90d12)))) (q (q (ReplayFast.packedGroup 6 0x53c28d818b1ae62c1427784fb038e152a007c01101fe002c0748469119a108c4f7804d196e4244664840902d6039c007835f0eae00ac149404d88460bec2314011801a0134044883b033a358c5bf80f7016e42c4008914d1dfa4bb404f914080230134006883b2162222c044819d1da22f041158011001607042df822683830034044883b1bc20e94858888b016e06747688bc1045629246cf8baf0dda205411e8ab081ef01340068089033a3b445e0822b0022358c5828a49155a002c07b851b04de22740e0426fa25200320e0c1e50f421cfc4f7800d10760224445889115620d841b1854508b207043f48cb5201613b43ae41c18e7e27bc4da8fb70fcd03de008800b009a0034044819d1da22f0411580f703820b5207bc9ef119a095c0b589fb01ed095e39f89ef196e12fc489945481ef1e844f780f6845708ac0064011809a082c0268dbb001600444f382db0eba4932123c00d06da08fe31c85ba80b714dc247404d8016016c0268237898232aa026c05b009a002c006830520360a947dd818b148e3b445bf8c7f17821f0c1aa85af11d1016e02691f100190136005805b098201340eb41e592fa27bc46090751651075e39f89ef129e4a5c4bf816593f626a20a5c73f13de3cfc60a826e809b016c16a830500b6002c0068501009a0a940a887d10c5a35e42fc8a470a22145c41a882f18fe340c0dc817a817b13e427680b18c761a1455b8e33072a07ac12582aa80b7002c00882db005f1d744f78c84804f13b424f4011801a021c0ce8ed11782358c582830511d2239405b849b105e0cfc0068087033a291c63f87028017003428f800b0f06009c07780fb01fe004404480370c2a02f435684a50956075a008c02701fe04b45ba8011004f002c00691950112002c11b812d001a01f400f801b801a41545bd8b8516fe139c63f8a4f1a5216042b981988017002c00a80fb01fe0b54006883b0a3e438c2588b050296358c69483ad074a15cc7394015801a20ec044851f258e397405b90b108a212942588b671c6613b416a400b801603fc16a8011825a108c0748c311eee1f9c620800d010e00bc4628011249e194c410844d06f224e417e882d0b3202c2008c12d0551002e00d82d50036005409684230a3e003402d819d258e397405b8a47148a2924768845109da316463f8df51b3e2f0469c847b1dba002c1d2823f083605048c780110d4a23143e9800f138e009a005c19d1da22f04260842311ca222c4c7802700160e6c20484e306d21a6202dc01b002a04b4035802789821cfc4fa8423131e05946cc882106fe257c00581e508963104469870d048d007e260801f0176263a00dc01513ea04b4211851f001a021c1bb819d258e39745238a451492114425184a71bea367c05b80270eba196465a84c500360b244d48f6b1e8e19f466e898a80372314211800d0ca620842268de906f20bf400d80b1065e3adc02d849919ba19e43f3402798fe316400680870a3e13b49e48e3308362a6c8c782f5078a009a05bc00d075a20d46f04015825a095c00a84c10846405c05b42738846336200fc423001a01ac4ef838106fe33ec17f8c4128b9005607d83050a3e0034043802f003e005441a882f178623944468cfb0fbe463c0cd8d731ac6199c582849a84af095c16a83050a3e00340438377003e06749638e5d106a3b4427784fb094e1a5a12bc3050a3e003407f8ce50cae14042ba8b0112ca259c6bc807d18fe3f641a74249810e15546b18b7f0b35090e63787df16aa39a438b8ffe848320ec30e4237801200345b18ef683f70e941d6883b061636fc18c92470dfe08d41168a650e2e07ea115c30519d1085607f8e5c840b49dc19541f181fe040423181dd05fe18fa003c0fb01de0034003833b225d078e0808da11b0a0bfc23141e1878a0d520efc12f0b81076e4fb87e2833f003421c83c50a022b74905918f05123fd40ca41919b423ca48b04187849a0ac20bfc51109de151a0bdce331cd21a142b086d6829b00340cc814324d9052e28f8b6e81c341a463040d19226255a063c3a119c6113204cd3a712963caa042c9a50db60c0a036cc7f077e01061fe8372805b1d744d4401393f63be2006c013020203fc006802d008227cc79e806d0e724ccc457807b0e8208dc79c895f135230342518f1b12a2318203dc8f9013101b6006804113e6004c0808f3d005a03fc036812d018e24dc163406d820203a46d08e271eee080c2318d8510063a1a020c02d002603fc006806d13ce021416a82371e5601ec04782c7113a146c020408f81a23c6c7cd407b801a01b400980ff010a0b54016810101f603bc07082150f02023c03d8dad094a12ac0c88a3e808303bc03d878101fe040407d8dad094a12ac0c88b4b178601045de407b8f0240e46d5807b06ae303c67f83ad288d023e4f382371e5614342c18f1b04550216036802d002603fc006808f029a021404c814b0caa067c0a987ad1906279c28689070b7a231c8ed85ca810b00240429316829b023c016801301fe0532047c00d00da00b400980ff020203ec077808f0173002402f80b9144503de65a85bc817312c452788fd1ab203dc05c817f21c6185c57c845b098e142a04cc0090131023e4f3873b0eba334429b808e818f004c07f80c680db004c07f806d058e0814016800d002603fc08080fb01de) (ReplayFast.packedGroup 6 0x40428f8e5c801f003c00584ff02024762007c00f001613fc43d8101001a016c044819d148e358c62c8f4f18fe2c141cb83c90aba02542a284a505aa002c0808b1100c1025602d800f05aa145c288800b02020034044819d148e3d3c2ae887b09fe0f241cb8c7f00c3067c1d9405b801e130439f800b09fe21ec080800d00b6103c07089f908563fc478b8151062a19fc0cc82e5148e29141c08c591e9e31fc03583c905aa025414482850c0a11ec010919700c10386007800b09fe0404006820105aa173c5238b01029a4ff4672405b801e002c27f887b0202016c4fc842b1fe2054433f8199148e358c62c8c7f160a151428885170c660b5202dc00f001613fc080800d0402153458085cf05a9003e00584ff10f604040068087020604a45238a451492358c7a78df51b3e2c14007814f0a3613cc6ed93af093e129c25881fd04461c7438b82b314020aaa007c05b001621ec080800d0252291c7a783971ac62c145248d0f148a394404384ff0962157430c82eb0a8a144428b93fd1b3a11149668a51178a2f9c07584db0872003c7ef822d046a07a40f682a70b4a1834324400f801a021c007800b0252291c6818c7f18b213fc43d81011c6e0384302897a81d7002c080800d0252291c7a7855d1ac62c1427f84b10a8a145c2888d9d178a143443d839705d6040c043800f117a340c62c89f90d1e33244b180e1189205ba070c76b05110256588863280b7002c0068103010e467c007c00b09fe0404963400b8016128c0c1809500b632aa005c00d001e02240058a0300b6337c4574095812a016c005800f1406003404488af068a337a04ac05b0016003c50180e101fe0254999875d196a426c4d68c0d122242cc6248d3f091a257a04ac0e101fe0b54070800f001a02240758e051492343c5228df502a212c409a851b0129038602d800b001e280c0c1817b0e7e075c4a7897f134a243c4888c0d216603820bdc00f031a12ac25284a3026a060c39f800d011203ac7028a4718fe3164768800b14060b544af8b111246161c0bd8833063622a42bd881e831b04d428d8183001e003404480eb02a2376c28082d48307003c6dd813580b6002c6d088bd001e280c47a40959bb613ec277809481d7002c0078a0300b6023e347928a80b7003c006808900b605443c88e7f01d603fc04782d481d7003c04780eb0016003c006808900b638145228e51148e31fc3c88151025a280c713888b1b0a04d41048df30c421fa41f1863b025e2ea4443835482fb389c7c68d8481d70034044851f0aea0b52047c05b001e00340448e051ac62c1428f90e280b7002c0078a03025a22fc713400f80160034218800f02a2016c260808f09763db4096872b170a293c07b806b032a03a407540f788620e0417f8ee8811f016c260800b13f21cfc04789e502f9023e00589f900b6130439f895f1246003c0a8851f025a1e440cb89f9086223d4218888b1b0a270417f8c050f720e0202dc00f02a2002c218800d010e023c3c084bb00123db43e0805b1d61025607b81d4811f002c007808f02fa146c4fc800d010e054421888f50862222c6068d0105fe02520bec9f9115d023e00589f9086204b404781e311e903de0f581e90ec1023e096800d010e003c0058431011e389c4458d850d361fa417f84e108760dec36080b4811f003c0a8800d010e0654522800b086200a48a4851f0f2205446fa82b31a0e394400689bf0c9e27044b4805f8af64dca008c50121fd003e0058431009a003c260800b086204b445f898f073605f42048eb71bd2310429f844907ba0f6406c82ff06121f9a007c00b001e004402d8d2508622d6202dc0ff01f603a4004800b025a3bdc0c88b851ab2016c8c7818c80b700240068ef716f2341c5c289a311fa1e0c28f80fb01de021c086825f04ee2824207829c8023002c2188011009b27b498a4011801604b445f8011005727cc7134011801a021c005800f00123bdc5c28a4f032a050409687db117e10c40ee8f6b066242441ce8eb716d6495a007c9f913f9002e006800f011201340a891b1001a003c044804d1c0a3b445e08a49155a004407f80fb0056002c41d875d05aa12c4a048dbf06322d3432a86fe809b004407f80fb001e002c026805f00563f149999487121e26d4047404d802203fc07d800f0056002c4f387a10eba079465a908d0fce16f44988c6112fe3124026853d088e123496083ae809b279c3d0893100b63182015c00d10760224182822b27a62f0c6ac81d8801f004407f800b001a003c01587810086013407b851b031636b45828a911e0a1e54718845108f6132c32c40f7884607c2026c00f0056010c3c08151002203fc07783052632013473f8b7f003e38ba021c00d010e002481c402b801e004407f80ef01d2002c0158043046e0136006818b160a2b945bf8a910a36053c18281a109de13ec3e18e9b25b234e438c847b15c234d415540438982108c5a38183277500ae006800f09ca00440058087001200ac98b89e701d2003421188cd08d23ddc61881ab0fce16c44988fb48057003c004800d010e00440058043119a35a40a0804d09bd003e00880ff05aa003c005801101fe00ac01740e783d64fa2015c00d010e38147688bc11ac62c140a883050c8a17ec9e9849b112a20d419f400f8016004407f802f05aa00340438305001e)) (q (ReplayFast.packedGroup 6 0x151423f82850512134422f87e480c3003441d808901fe3bc45248aad07aa12c41b08d9f1a1e291c63f800b09f213b467687171cee08b40dd858105f2331c54b8a9f09520c7c29787df07e21bca00dc00b00360b3a017c00d0016030c07483050e9e23943da88e9111641cc00f91f515de15d474e844f08ee12ca00dc00b0596006c4fc89fd08620034043802f0016030c074818f0c0201840a9872d219629147a08d4511161cf428e8e811f4a0fea030c9f90862199200dc00b0596003400580c301d200bc00a8087033a3b445e08a471a0631640c78061003607e40e44015801a021c0ce8ed11782358c5828e85026602dc28984ad002901861828660805f002c167800b0596003400580c301d2021c017819d1492343c5228d450a0213e40c7860109da27d4030843113fa054c7a0888b0e7a082414d851d1a020fec1c183151cee0f641bf82fd094604dc243822d01761aec65783231cd1018627684f9001a002c06180e9005e0034043819d1da22f04307820700b714547198e69008741cc34e402f80160b2c006800b0186140427c818f09da27d4180800d0016030c0748087033a3b445e08d63160a006c05b8014803727d4211800b001a03f4095934e802b00345308e3316ce003e47288e7074a41ca005c015001604048ec800b09fa006c007802f020200547dd8d63160a04b457284a32666279c3e5402d871633a200dc0150016003c08081891f75003e0058101002a476400a812d001613fc4f38ecd0016040400a91d90016003408080151f76358c582851b001e126c1284015801e005400d92dd005a00bc03080430016005400d800f25ba04040068089033a00b4017806100b6358c5bf8b05148e31fc62c8e3709e2435c96c80e10a8a23242528add16aa177c38c8c7081c3002c080801b001a02240ce8a4718b2005400792dd005a00bc030805b050a358c5bf92d90512435c2788e371e9e145c15087bb0e32354435d8a511cd23bac04d83a7027d0186005801b02020034044819d1ac62dfc5828a491a1e003c00484b1046601842a282a70f750186006801b011212c40058101033a2924687800f001208cc0f681e9046a367c0d78fff155a291c63f84fd09d613dc7978e3319da072c58e836106b23f7c41983bd05d237542f7836c80b713f4021d333008632dc25f8caa808722f4499897f1f8a253a017c00b02020034044819d148e31fc7a7800f10f613fc0b683c90a720d3c21c855b288100b60058101001a02240ce8d6316fe4154007401b801e002c080801b10f613fc80d802d1e9e31fc68183c9069e26643a584d7259d00b6007800b0202291c5808b7b08ca066200dc0150856003c00689f3023d0056005800d002a02241204015802a130400d8cab002a006c007800b0716040400684ff2036114c19488e5106a20bc3da8bae8037003c0058101001a465403e802d0b6a006a016c00d001e002c080919500fa080427b84eb0f060e2c77b8cff2856347441a888d021d0056007800b071604040068087072604a4021861d016e291c768882f18fe2f044728703175d003e007802d05a9003e00a800b005e10dc006808902023eec6b18b0514922ab45228d450a36053c096800f0962151427e84eb0eba365441d91c9095d00be00a812d001e00b4017403f9892257a016c00b0202005480e8fba802b00b416a800f13ea00fc00a805b00c2002c01680e10946052a070c00d0112477a030c151001604040068089033a29146fa851f0b8e1e440c3405b802a00b439f800f13ea016c3d0825714f1016e02d800b007e04040068089033a291c62c84f1001604040068089033a358c582851f0a8a12944648a491b3e29146fa8a4718fe3d3c62c844515ba2adc20d814902861824903872480b700b400584fd05a90056005803f02020034044819d1da22f046b18b051492367c5568a4718fe3d3c62c802d0e7e003c1c580151076238c16a84fd01360f341e48f5d109e016c3598895048e027c0e587df08724ff4775854504fe1294148405b91162ac45d7881706c100fe016873f001e002c260803f05aa13f40a5800b0402003201fc9f5007d00b600789f5001600340438129148e29246b18ed11e9e2ab45828bc100b612c401685450a1a147c0308c551892069c99989330a6e2fba030c101001a0e2c41d843d07920d8447183831d2d00b602d800f13ea002c27e84eb0eba018407085c700590386030800f012b27d40f94061801e002c27e875d00b627d40808015005b47cc016405b801a002c0948d63160a29146fa8a471e9e003c080805b05b60184748842b1e52076c28f879102a2151415884a3012a131426a844d078637a41728378812b147c006800b025229146fa81510f220ac476e822303da07a40f58d63160a4ebc5248d9f148e31fc0438101093e1d8c2228add173e15ec53b825904c21aec1fe84390bca20f42e0406180b6003400581291da22f046b18b05148e3d3c043811c80b700340058129148a341c6fa8a4718fe003c08084fd09d613dc02d84a70a86127c7978bed17b6018474881db1dba1e443b1815103d207b4158857b125e33d412c922a80c3002c27b84eb00b6129c71984fd001a04a47688bc1010e003c080838b016e239404f8b671bf9016e0068087001613f400789f500b600b45b9897f097a3124817405b8016) (q (ReplayFast.packedGroup 6 0x20bc280851f1c9a0d92007c0070a02018c28f83050a8e2c045818b0518fe340c6878d29158648d44cc848712d2407c38b8fbf0ce60dd483983f716ce237a006c00700c60c1428f850100fa109408b90031a860cc403d8899001a3e8c2a3400d800e1e44280851f00c62c0457f8c5918fe341c007800d124a270203ec4b1107635dc2a3407b800e400c08b8d4318bd01c6003873b0d46400c0d48b0880c3001c351830500c22d7c00390af01263d347304061800e0c1480181a916be001c39d86a3161100c60038d80805f0c1428e889b280d007e0038ca0802b4c6c4069212801f001c0749003007a43fa006c00701d2400c01e8540801703cc6344007800e002c1638031005e007c0078101002a002c006813b04aa030c255808900f612942aa8e85148e1f9462c92248063003c003800b147900be038800f0016003409d80310185007e003800b058e003c080801509fa0034005813b018602242aa8a4718b20a146b18b0504aa00c47429343094a018426887e4801f007c003800b001e00bc163807b802a003404481530336358c582807b16fe46b49e4929480f712948b3402f803e003c017807100c300340448007002a002c07f866d033a291c6b18c5918fe2dfc3e187130e3248a43a48745050a0a041b984f909da0f1490584a500c100be00f8007001600c4163400f80e20054006802f0976007c04480ff0062003c6d08f6c805f001c005802f058d01c60058007058d00be00f802f117200c600a800d011203fc0ce8d6316fe1f0c38c8713160a19b43ba8d750d76051c8f2854328b500be00a800d011203fc0ce8d6316fe1f0c38c8ed1178219b40e08ce9231202ca00fc00b000e0b1c00a801f001a002c06180e9005e3c8c6b18b7f160a291c62c84bb000e0ae43df85010efe0af47b1856b05ad00be003800b058e007c00384c1002a002c006802f006214041074031886227cc1298f40805f005400f800d0016030c07480070982062c5428c01160a2dfc15c87c30f7e140427c84ed0e320b4a00fc00700160b1c0178423002a003403d84bb1eda002c06180e9000e003c00f807100620c14474400f802a0034336819d016e1de43b98d631da22dfc5e087c3235a1c64a23800f0ce500c600a802f0846003403d84bb1eda002c29d80c301d2001c00f807111d2239c1d68031288e050480891ac80e3003403e8071002a2ee45e18bc118fe293c1104031801a002c0618c9f1526385c018813680f7001c0058185168d00be00384c1001a002c0618015005e01ec4c784bb0efe046c07b806b0cd900be003800b058e005400684e5017202340058185018603a40038601005e021c0358c67014219b474280d501b218c43b881ef0a1a0b14385941c8173001c260800d0016030c05c8adf1ee502e600a877f000e19b400f946c811b001c00582c700160614211800d0186001c00a85010c02021c0358c67014218c435288c4810f002c0c28423000e130400680c30e3e47d470b82fb01da00c434c8409026d01ee006800b0186001c260898f01ae108c38a82fb07b1018628a8e5c800f0054004800d000e36940944007800e021c4f381030962018400a800900160034070826700f63c746d9408780c2023400a4061801a01840948d6316fe166c00a4061800e0054004800d020601844f38799115d0186003810309620054004800d010e002c6b491ef0f86082c0308b8501de03ec6d08f6d11fa12ec06d4007802a00240068087021e02e428e81030962047449b90e31b562c0c58287750ef6367c6b18c75000d043e00a8249001902e60878103023a03ec077801501c202e208ec20b0029040e00a8009001a021c6d28102821f0054004800d010e002c3e18b85149e3564081820b096a165407782448207002c00680c301d20672070c2e3002b002c00a82ce811f21ec1cb4065881e26fc4e0896908fa34e200ac00b002a0b2a00dc4ff0c2d005600a84fd001a04a46b18b05001604ec30b80c2802b002c167800b0596006c258800d034e005400d84b1001a022407f8ef11492343c2438d9f155a29147288a4718fe316407089f9001613e42768103011e23e408793c91c66299410a811d06320d846b8806507de39dc5aa864b046616942c2411d9492343c5228e5109620034044800b106620e434288a30bc60f8c32586ef0afa16a47ac410f81fe006c0068ef11ac62c14070851521c5040e27684f9003612c4006808901fe3bc45248d0f090e29146a280e10206054c45591b9053608244a3410398920054081801b13f21a3c47985a31162243c9c18f8c8207006c258800d01fe3bc46b18b051529038600582cf0016038416540eb906620e407592510fbd0386070801b09620034044846081fb11cc32340e18016038416540eb906620e42ce40e1802a27e400d8501189222bc0be8e2719c2361462e91a0802b002c167801b001a002c00a80e101d6186c16540eb8962003441d8089001629246b18ed11a1e2ab45828bc103f60d842a283ef11c5038600a801b00160b2c258800d1076022400580ff1de213e42768a4714923b4463f8d0f155a2f040fd830b1cd2074a00ac00b002a0b2a030c4b1001a20ec044830504564f4c6f08bc31a1635641b090e300921e1200ac01b0962003441d8089001603fc7788a471492358c62c8aad160a0d841ea8061002a) (ReplayFast.packedGroup 6 0x1f0c390848516f6259c4b48c591e9e31fc68192cf05120a1485e862f09ea0f2c0dc80cd0302098a011c021001a0424030887b0f06017490a87bf16f631647a78c7f1a060a2486b84f10c5e0d3c87981b9004613d4967876f201e0f2a010c153003e0184006887b021201740438eb3160231647a78c7f1a060a2486b808f10de0d3c4ce81b90ff6008480a40878a3e01843f5800d021221ec3e38ce480c313fc006400f9a0631648868289037606f47348add162a382c03684f50ab10036031800f0962046400680090f862e146ac8a9501fd003e08c800f00c6003400481b7010e1dfc3958b8516fe2de46ac89d71a0e025c28e88ab0c6e0f7c2a38523093e2f6c05a806b01560184406816e80c3129c030892f07ee1bd42dc40b5816a018c00680870e562e146ac81b7001e046404b851d0a8e129c256877f16f2341c455852315ba382c251863712ce2dfc7528b7b18b203bc1bf8381062a0bf40b380a101fe04ec37081bb043608942b7815f232d02d6031800d010e1cac5c28d59036e003c08c80970a3a151c25684a716f2341c5bf8ea516f631643bf80e9024e065c144803d037615ba04bc09707b6028e17d80db2771025e06b80ef0342025c091839b01aa39ba043c00f026e03bc86c800f01461474031800d036e00243e18b851ab2151c2518191024602ec25684a716f6316408c80ff030e1dec3ba8087001e028c28e8063001a06dc00487c3170a35642a384a3032202ac5bc8d0716f6340c09b80ef1376265c49188ff11ee25742d180c10da602d20c3c00f01461474031800d036e00243e18b851ab2151c2518191024602ec055806b095a129c5bc8d0716fe275c5bd8d0318b2046409b80ff030e148c4e08967143e0a0c0df911f124a1bd403083f70b7106de08c81838a0203fa08cc063001a00dc08c416f8af60dba08cc00d00c600243c187bd170a356428f8549001a046403180090f061ef45bc8d0716fe3a945c289a3001e13ec277816f02c21e5445583df0c9e20649b9416f8a0203bc0b7839b0732048c3af882082df03bc0c14119801a018c00487830f7a2de46838b7f13ae2e146ac8b7b1a06147c0078195026e280c08c81870a8e259c4b484a3094e12b40c88add00d6048c0558e0b01760b741308e4103d207b42f44119801e04dc07790d9001e06545018501024e028c27784fb026e003403180090f061ef45bc8d0716fe275c5c289a311fa147c07789c1137e259c0b7806b024602ac05d81b70e62390425382611c1604620dbc1eb03d207b42f4811882df018c050814102de05c415982fd26e6202491e40a3826e2872007c063001a0024007830508ad003e05180ff001a018c01b8063001a00243e18b851ab2147c2a4800d0cbe028c0078af68147018c00683050012140424287c316fe34a447289b3014506b64e083fb10364dca006c00d027a27e4017c0ef1c25003600f802f0019037e0d6824b18d103760a880ab000e14d446b819702e20282006c00d027a0372006c00d02a5001e00380de8367001c52c41b1800e31920d5c0070a0906a6003825c834f001c9aa41a1800e125a0cfc00726dd067600388808337001c4754199800e0ce20cbc0072005065600387c880c7001c0314191800e188a0c7c0070929063600390ae8317001ca3a4189800e51920c3c00726b106160038e608307001c67c417d800e334a0bdc007234905de003911a82eb001c9774173800e2e520b8c007210505be003817082db001c16c4169800e05d20b3c00702cd054e00382d0824f001c0934151800e10ba0a7c007084905360038d0c8123001c04840a9800e02a2055c0070155052e00381b08293001c0d44115800e04520a3c0070d21050e00386a2827f001c346413d800e1a9a09dc00711e104de0038692826b001c0d94133800e3352096c007199504ae0038b0e8253001c6784123800e350a08fc0070851047600384348237001c4a14117800e04f2087c0071981040e0038d9a8203001c70f40ff800e386a07dc007085903de0038c7681df001c21940ed800e324a070c0071d95036e0038afc81b3001c0bb40d7800e05ca06ac0071c7d030e00381688173001c08b40b7800e048a050c007036d023600389e2810f25a4883911e80fb001c6a1839b084a028420b400d800e0034650406192ca25a458d400f800e350c1cd842519f1003600380630a3e0c14280806100fa003444c800f094e12b405b8087011a02ec6a140b791321e4418288df17722f0c5dd8d031346367c4cc911512d22b7404e8d71223e02ce21c871d0b810276040809380ea31a2046c0070946018c182851f0a0201f4212808706fe0e0405d83310e35003e00388990f221404031851f060a151c5808aff16062c1462c8d031bea343c6949235133a445446f9073105e20d45e487df1f9a0a240828a1100ea4ffa006c00700c2003403183050a3e140403e84250d2242bc0358d43013a02ec1cd800f011a2ee404984e301430da44f14093860a021c46f408d800e018c2568501060a31fc6818ac3246a26644ce8969093e2ccc5e685f506ea0fdc044c4391219021e0038063095a129c2808305010e2ffc6819235133241cc1a34087800e20d44178063095a129c280851f060a021c3c4878f0112127c4b4824d137626648458bf9037e2a24141408997b61f7c49789c2810f))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc5818b0518b237d47288d071a1e367c69489c1137e1e4444c80530072237c04480690af6191c327841508320574657828880d30e941d688990f22014c37f8af3013a2f44243892f16aa10fc2218068811335c4492809d0dfd00e63c88899106a20bc01c848701c60574044910b046607b483e40898dd216a49408646803b003400d89f5001e047c0a180ab02ce001c7f085470aee208457f844b0732394473a864f003a0504050407d95ba11145aa8be7087243e41ba406598d21bfa01dc15300fa006c007801f00c61e4444c800d09da13e4029803b094e127c9e4844517da2f345ed809d156e0e4403288e717862edc5dd89a31a0e367c4e089bf1ae201a449787dd12f101967198899001a20d44179073009e24241d283e317722edc694857110ae394468389710c8e27042bc908a807713e4276879111320034a0c854b00ca20bc01d8aff074a27044df8df520e64dcc5f4947280fb006c44c800f02a6059c00387910aee50642a58aff160a39446838d290c8e270447283e3101a0eb498d4069882a093c3c88053013a3e44157815d26e631a42bd83c51642191a029c3fd222a055c02940658f22226427684f900ca237c5dc8bc3176e2eec63f88fd134639446838d9f222a270403486e90e3a02243ec937300fa0aca044c4f909da1e4404487dd0af62144323841516a902269b9846f00fb0abc0ae827b066501a63c8856d221631a49e481eb125201f2032c4f909da1e4444c800d106a20bc01d89c1137e4dcc034806500fb01f45468a8f18fe343c119823100ea09f4199407d85660abc0ae827904f60ccc11888fd167d01a637485af0b521c74239864716862d2c63f89a306da09ec157406589f213b43c886b90af224a49e4844517ce43e43238b4b11fa268c8858233222a024a01dc82f106a301460088fd13463a9488a8039203e121c2d4871701f900e62d6809d0c8e00961f18cfa8047035c1ed807d00d1008617e811a803b065c05b85910b260c4c4698f808037051c03d80d9023e20040c68c311eee048c00e87e6801f147c0a9400d801a008427f800f0a3a4b8c006800f0a3a008445584ff10f6009400d802300763d3c681861901d226644ce896512d200e457f8b03160a35145568e230b422844903840f120603ac770835a8047006c0108025001a003c28e88ab09fe21ec21f84a5288a0c5c5808aff16062c147a78c7f1a063514556861901d226644ce8e2312ca259c6c78c6914222f24075827106b6022c01182eb0d6a243200dc00f001a21ec01c8b051a52006a01cc00d001e13fc7594025801a13fc43d802500763d3c63f8d03133226744b48089007221ec30c855d216a0192044c00d09fe009400780211156511457f8d450a4e05840a9406586aa31ac3994025801a13fc43d803b1e9e31fc681899d007208ec012403b801a003c27f8b011d6500e6084801e804b0f341aa87fb0d920094060401b9c320662007c01b001a13fc01c803b0062022401d802100361dfc007800d09fe21ec3df8b7b170a2de463f8d031346356468389990a8e25a420780651a72229423d82b302ba163c2a040898076147c018403b8042006c3bf800f001a13fc43d80090f7e12145bd8b8516fe25a463f8d031ab2275c4ce81150a8e103c24f84a715ba2f3401d80f50ca202742be856d0b721fbc0444115822a003443d84ff001e008400d8009090a259c3bf87bf16f62dfc7528c7f18b225a428c89b301fe21ec084910d05120a142c38551037a4baa08ac00d10f613fc00780210036002424289670efe1efc5bd8d03133a2e146ac89a318fe31644b4851f0a8e103c24f84a7179a2b74067803b01ea041c328815d1ad900ee31785870111006e0b6803b0036007a019c519006500ee01d813d13f2413a01dc153001a008444c851f073d003e00684ff0076003c01cc0cd017600c2007c02100761dfc00684ff10f6047c055811902761efc5bd8d03133a23fc007874109822acc4ae837f0e12012a007c00d10f613fc01d80210efe047c08c813b0f7e2dec681899912d22e146ac8c7f18b202ac00785470946127c1c0837f0e0e2f3406781150142046c01c902900961752067c87b133a042406784f50c5d003e006887b09fe00843bf87bf16f6340c4cc89690a3e1464283800f01fd0466010803b0efe22642f9403b8232007c0b6801b801a042427f887b00362c0462c8f4f1a060a1414483c9133a1354065803a8233008408f816702321ff20b3c0ab023e050c25180071fc20dfc1c08805009600e43b341198042226400685fb1786356427f854c81d303d41c383c8819f04247e6828881830bdc8ae855880ef055c326405d83d628b2011c0770b1e0f241aa838706750086010805d001a13fc0668023018200c2066c00916a5030601b8100816b0f241a780cf23d901861e28c6880bb007c011c00d0a12018402e80b50042003402e80231602006c018406182a6017600685090212008443d88b31602140c02e8c591e9e31fc681802321ae0a2430c886f06aa0d3c4ce84f50d9a17d45968e4316a23f340e74023801a1424084887b1e9e31fc68183c9069e2b0c8798969259d008601180ff0042018405dc51f0f064372043c11f02560dfc198811480470084030800d0046021c05aceb316022c1c14b8676810f008c010800d0212018443d80310012) (ReplayFast.packedGroup 6 0xe2c1e48003013618647ae89c1210e26f444685d309ae47b2074c00d13ea03a491987c51c8903a64fa873b155e16240a387d70eaa04b42a985d1029605247cc40e38e76051c4fa93a71f0248cc340855280bf1d4450b403b81f6384a00ec10909e2435c8f64015888225e2001c01501fe003400e80150006054c4f9805f0efe1efc5bc8d07007618da06ec01b21fa24ba06ac97924ea523a057c159072901f630790ee804f06fc1da401d802a00c400a80ff001a00540a980030b921474004889b1bfe1f0c6d984ed09f22dfc5bc84a7093e38cc6948d0717da1a743078e1912f241cc1d689bb101a4c6a00ac003001a005401389f300be007403e8100803b000c006801513e6017c0b087911156009c295801d003e002407887c1095a2e145bc89a3144a341c3ca8f9503590076001800d002a27cc02f81610f2222ac013852b09fa42e43e780af15fe0e246fa8d451a0e021c3ca8f9107f618dc90981eb12f2206c00e405f823a017a03ec00d223205b202fc1371c25009e0318027001a005408e800300fa1e0c00487c1170a2dfc5bc89a31d4a341c4f98195005205f40b092db0f2a0f7c31b864f09b2017a056c0872216030ca4c84ed09f2421203ec00d002a047409e8eee804f00340d58015804e04040138003113614ac00a801f0f06002436f80c10f8250ac4178835170a2de41d287df1ab2341c24f93711e09005601380031136007c3c180090dbe1f04a158b79075a0e946838014804f070c03180031136009c1c58056804f000c44d800d004e1e0c3c8878f0f1200fc05684ad094e01f4473835d17722eec27693c91b3e127c58e8b55179a1c740df84390d9e308c3ec890880fb02b425384ad113614ac006882f106a038c06a83a50c1e2ee45e18c7f1ab21524276805900fa2f4411440d5906a20bc67d87df16aa127c0df84ed049a3852056c52b0a9624045808b03160a31646878d290c1e33ec5aa8487013a03cc179403f828e1cec06e40278006226c295800d015a128c064803f105e20d40138009285637fc1d280d4807f003400180ad0946032425384ad113614ac473835d17862edc5dd84ed2792268c5128d071b3e38cc04380c31b1e327401a82af0e3a1c5c9894027801a27d400180ad094603244178835004e248c01f40e3980a30046ac8d290a92183c06ac4ed1635009e44d852b1382084460283a51ab21f7c01385488193054405581a707020bf416e89f5028603247f040ad8006226c295854b15fe37d46838087242626fc4b180c31202000c06089230a56152c5828d291606343c006880d015a20d470c860f0dfe1a145eb809d18d206ec885822d0e2e07ac49740c382aa444a060c00901e102b60558151028627d40968fe11e563e043a140a38b1a065a044c9d714dd021e0ad93ee8077258c01d4085800a4c2201dc085135100761958aa317cd000e0438031010e03fc001800d023e007401d877f00121f045bc8d07170a35647948087011213f40198547094627cc060872880671dfc00487c116f631fc084860509fa3164142802316fe3a9400685190a2600cc56e8e0b00da06a41fb87df114a15ec32383fd082a287a044c3db01ae047c8fa80a304d6048c20b83d10159021e0438089020103064458d851382248c65f40898076000c15f8b791a0e147c00e800d13e6000c01d877f023e3d044458d85137e243c9814087810e003408f8003003a147c01d877f021213f43df8b7b170a2de462c89a31ab2341c27882890a8e11540448d3908fa3a2c05cc88b1e81022627e81090512115485e84a70112421a043c00d003a021a051c11f0172030c1cd8c3f04061e7c75b4087823e3d0406a8d850246085a01dc11f003a22fc09b88f6803b00ec00e80fe80ef00241c587c128562e144468b671ab21f7c53091511361007600e838b00061b540018783007600741c5851f031200243e080f1285633fc5c284a3094e12b44468d590a9213ac7199073027e02ac043403b8006007401d8077001200c203bc4fd02120e2c3e18dff16f614642898c591e9e31fc31983cc8077070c00e40238212049200ec003003a049c011811f18623ddc3f38c410076134c010809103b9008608f837b0042028201dc01d024e047c05180ab0569008e08f8c311eee1f9c62080a301b220040118eb70732208200ec03b0039018603d87a88077000c16e80628047048c1cd80d9023e200457d808c803b028c011401b882a43e2001c00d00060072007c1092001000e00d800302c62f0c6ac800f0a92006c27e801e80730ff403b400380360e2c007811f01b2007c27e81090a922c045828c591e9e34a41e683c9251a0ca447287f10706222c449819d1d6e37a40a987df153e007c08484fd07160f241e6853f098a47b4001824b05ee09fc0de816c8037003400d801d827a170a00dc1530076003400d8899003a27d4031800f0f22152430f8aff1a0e028c4e089bf003e248c01c84a3094e12b44af871100c1007600d81530f22028c00e4061905e20d4030892f17a22b5c4b98af280c320bc41a88990f22014c08f857903da024c262824d12e620841578cfb00d62a4475289d706fa16e40ae8060812707b42bc80531c662b74342809d07c6191c5a18b4b18b223f44d1822f05660abc0dd82770113057497940698af21c5c0f686fa80731e4444c85471602)) (q (ReplayFast.packedGroup 6 0x21c001920e801f06ec041400d811612c40f58fff061646e41168717106605540ad81bb0a51000e41c88331d190006006800100361dfc0019391001d0036000801b0efe000c006850d0a3a05d428c8513002a222c44f8899114a06a407d841f062a00ac00784b10012022c99a8e210f81005600a800f801e00c200ac037003a144c28c851d0002006c3bf800f000612c4004801501161f040198b8516fe23f46ac89d7046a185c0e8845b14ca072c1064037803a1474000801b001e00340d48163063a00c200ec5130a321474000801b0efe000c0068063096200243e08b8516fe23f46858d5913ae185c00e8413011627cc04d80290cb238cc676910b15361d3200ec0030036018c000877f00121f045c28d590c2e2dfc694851d0a32003c00681a92312198c0c980fe8037003c0a940159076239c5dd8d9f176e39445e18d0b09623d4c04580b306c20ba417582e71ae20c84719864d0c8e2a94024857b0659003e0008003001a147c3c8800f0036018c0c5801d1156227c45281a9006e01145808aff160e341c68e8efd1dee04bc38c8b5517d62f2c5ec8c6f076249c4485843f0029011600180010a3e1e44007801b00c6007444f88a50316003445581a9006e152403782bb0a9613dc2758eab1cd22f343ef83b110720bac1fb809b0e322d544858efd1a3a2bd201bd2ed0e262e145bf8dab1ab2275c25584a51d5615240d7926a803b007400780010f22147c01b804500ee2bfc5838e511a0e347401c89bf1dfa3bdc38c86bb14fa437c01b8001001e01dc5838d1d1dfa011477b87190d76299c28f8aff1a0e3a2c6fa801b0f220434157815d28cd01de02280370006006c031800f000201bc03b8b791dfa4adc77b40778006006c031800f0576147c2a484eb09ee39a45ed8bed008a00dc0008791001a39446838e8b01ba26fa022c0370036003c000800300c6062c3c8851f001a06a409d816102f615dc3278b4b134628946ac87952372388c8b6806e806f006c00780010006018c0c587910a3e003435a86b9006e4bb42bc8713170a2dfc5bc8dab1ab23a9468384ab0a92191c74589bf09d60f8c06a4037835204ec0b0817b0aee193c5a58e5113462de43ca86eb0f81007600d806300ee003a00dc00f006e000a007c16d001a27d400087910a3e000c007813d007605848718aff1bea351468392db11561e541fc83fb138226fc17784d903da214ca31897916162f42007c003096200344fa80010f22147c44c90e328322c0457f8b05107620c441b8c591ca2341c694801f0e76050c4e089bf11ca248c1d28f81274e18ec2a98be70aee191c20c83d700350006007803100021e0c69d801c802b005467a401d808a025445388a100021e0c001800f00c600740068f0515ca0aec27b84eb1d5638cc6ce8685178a0ec441c82eb01361c6448585eb1a61026e3e08e0f035d025600080bb00021e0c69d800f00c613ac27b809500021e0c022851d00060074572806f05763aac0e58b1d1cd22f6c04d80a90e261c640e687bf170a2de45be89a31a1628946838083138246eca31815502b6498a054c0450a3a000400e87c106de2e145bc8a251a0e0b0440c89c081372f6c0008783008a1474001800f00c6007441c8833069a1f7c1c483f515a22b3c68e8c011dee2704389892e812b003c031800100ef13f405d40458006003c00e8001001a01140c78030801f000400184b1001224f4006800f00ee011609b80fb117e3d0a007c001000600740068045031e003a022c9f303290076006809b003a1d040548044803b007407f8003006e000200ec003003a000404a851d0962152c5838d1d15fe35145808f4f18b20024006809b13e613f40848f67050a1ef487a910d00ba1dec6ba86bb0ce629f489c83b11a4631bc292831b018a0fd41c28262813700740008077031200c204ac003003a000400681a9071601dc0c482c70b1e13f404a854916022c1462c8f4f1a520a147ae83c9251a462406584d523d9025600680010352000c00e807703120b1c1c5813f0b1e140c28c851315ba38cc04a86110c0626dc6ba86c30ce10256001883702ee2d9c2a7867080ef00041c580030962002418e91890cc6239403b89b71b6500760008003001a018c0d584b10182003e07f80010006002425887c3019a36cc5bf84ed09f214646948e33231203e2000c003001a27d40a981470a3e003c000816d0962438c0458b0115fe2c0c5828c591e9e37d46838d0f155a34a4016801f012a121c27e8109058600741859000803b042402e8003107220cc00e8c6f0f122d5202ec389074e0f2200ec0030186021c00e8c53137d00764198839021238dc83e8caf01050006007800d02a6147c4fa8003032a018c41d84b121c6022ca0c890116062c14445888d1126036400f814f1a1e2ab4694836306c2198c18a87df083e3adc54f84dd0a7e11d4a07800103d24f8c17c400f801e003400f80e9021213f40a980030a3e05b48718aff1a0e35145808c5901c6248c00e89c10f1e0a14800829f23710076445889b0d51003e006801f01d2042427e81530006147c0b690e3160a34a45808f4f18b206a41c58f5d0792003c470888d11260072007c00d02a6000c28f816d21c62c047a7801f01d2042427e81a907160f3457f8d071bea316425888310696038c491809b0f1e0174007409b8212) (q (ReplayFast.packedGroup 6 0x13f4084800713de12c404280790076022c28d81610a8a2c0457f8b031e9e3514556800f00ba01442908839095d021604184ff10f612c4084949b010a146c0b0854516022bfc62c8d4500460a1471191b9179d021600080fb1ed9020e00080ef1ed9004e009816c80df00040a780d9119a3adc33d839b0a59014e0b9818c8027004c00f40518a364bea009c0010026001c02880530f3a42cc4e989fb122250fa029c0010026001c02889ef1892014c670848d018e130c4e780d080a700044f7895f1cd6273c0b24013800e01440098ce100a5015e3c3824f082a1d42029c001189227bc029879d216627ec4888957139a3be2029c001189227bc063897d00ae39ac4fd805280af000469f8957121e244c48887e7089a1afc41184910e1d014e000897d126232d43f34013800231244f7895f021639ac4bf801280a30c1428087b111c9001e003815280970004461930c800f00040038025827a04747b64007800e007a00ec00102861cec4f7873512be42cc73593a2800f001c1c5805700dd001e000806f0a3627bc03181510106007439d8143000e02ac06481b11e3e235c04c831312fe1d548e2401d80de146c0418035003a009201ac00100690096031851b02c200941d683a50096110c22084ed0a8a2c0457f8c590146394405d9182809700941d283ad02c2018c28d805109f202145a58b451d4a268c51283f907f602c4192881b1c663674734804b15722f141ca890900a615c43c386ba810b0e941d6816100c60df40428093105e15ec3258427012a2b346cf85b70b761c7404080750c1902561fc80c107f5024e3428092810b05845468acb07f20fec06080b080a3058428d854516022bfc5818c591bea35147288d0f07f20fec310837d00a215ec193864b083217c2028c3a5075a1bfc0588af316aa10fc550871d010a0caa012c16100c6146c012844308820934276854515fe2c0c5828df51a8a39446878d2905560fe4310837d11c607a405f882f221604c2012c16100c6146c04a8c7f004a2d345e18bb7134628946ac8e5107f20fec2a2862106fa13e402880c1025e0d5408280f304f6039c15540c1864a15ec719864b157248ea028c3e30f660e3c2be833b06e90096031809518fe058428d882f106a01442a284f901822d2c47e89a3144a0fe4058838f0049030641a882f18fe0304839809381262f2448440c187c61ecc2d3837480a320d40b08aff160635147288d0f07f218841be80bf221601442ff93ea80a30584028409582c2146c5358a8d15962c045a18bb907f21514310837d11c613e44178835017e02c4028c7b3071e16b480f401d800201bc28d8083003a00d662481b2803b018c25384ad00de146c041801d075a0e940288e3320e600d2028c161094e12b428d824d00a23164051857b0176192c5a58b45134628946cf891705560fec64d878d0f0e025205dc41907ad028e000816118de1a145e48bd7121224b40498b4b168a3a944d1804b0ae22e3448b409398de18841be860b025e024a028c161151a2b2c5918b4300a20aac1fd8c9b0c420df404ac1e9043e0cec93b40358002058403184ad0a36127c5f68bcd0fbe25dc484857b006a12b42538e3315722b740b0851b01462d2c5a28ea5144a367c2b883f9012a48ec3c38bbe814718841be864b16aa109c049c71d260d00d65658b4303ea0fe200ec06f02c2018c25384ad0a36007427693c911ca38cc5dc8bc3176e2ae463f8a251ca20fe4310837d16aa10e41ba83e324750076037816100c6129c256851b003a2d345dc8bc3176e2eec62c89a3144a39446cf83fb0c420df401a80950d76093464d8a13055607a410f833b040900d638e81bf0ada00d4978401d800201bc031851b0106024c00e4051951a2b2c15583f9265207a41c6940a803b20d44178161094e12b428d849f1c661f7c55283e300a231fc41a882f093e1f7c1f184ad094e2b740b0851b02420dd408280f3087231a4305801d16961e1c4d1808680a32b2c5a183fb00a2192a041c305280d01be00f808300de028c03b40a9821213f428884f125ae1512051c38b11ca345c78a408382da129c0414095894e12b424f8add0d761e346b880530139024e2628c491e3d007625384ad093e1aec38b801c811b129c256810909fa0e2c4178835011a2a7c24f824d09e24b9c54282f716760782046c00102122f6c3ef892d0c0a2cfc59c8a8900964002041c06f00ee042427e838b11ca2ee45e18c591e9e31fc6ac83cd07924e3c267863280ef00044f7802100563144298839912fe13a40468ccf198609b42f3406f803e01bc182801b17722392037c02101b623ea034d3d918a1009641a882f00d216cc04e802506e901a680f8717094203cc243901f08e616bc1ba404b8f1a01a2002c00501e60a2475e8540809314044ce81b929223f32022c09d19f500de2438037203e08cc04280f303da43fa01bc7170b5e4a041ba4033894600ae010811f07020234091402180020bf417f82fb0236323c26f401d8f1a024a00ac001023e27bc39d8143000e02ac0d8801506e232da00ac001002a007c0558143023e00743ce90b3009615942b1837b06fe008408d8c8f07a6505200ec14304ca1f5a00dc00109fe04242e74015800202ac0a18133014604aa001c4b109fa04242a28b0115fe2c0c7a78df5155a003c02e808b0186) (ReplayFast.packedGroup 6 0x7a47348e330396002c7ef85c110661a142b083e306e9003e001800d09620024182800f019a1f0c6d98d2b029e140427784fb16fe104c286851727fa20c441b81271cd234a43429457009e210444580d9027e10242e28052801b05440068005024e004c055813f0142370c0b8401380060004006801302a2279c0028127186242349998dd7066e3c6c312400d80020544009800d002e049c0e2800302c2146c15f8b85144a067c1c18212802f000c0008781001a05840a880130a3600243dd8b8516fe268c75289d7010e40c42f180171ec604ec0088f40802f000c0b0878100121eec5bf8ea50bc634a45c28d59144a268c28d889d1e0a1e4c10988e511ce20441d680bc8027000c00081510012003428d800f1eda27b40ca819b027603dc0b08b8516fe268c75289d7010e40c42f188f50023000c000800911163034310864f00721fa419d857b18de4ba404e85c0801f000c00080090f862dfc6948b851ab22dec6818c7f060a146c4728db31a56126c307899f112e12b47198e690d0a2fb41e7897b0345002e0058010801b05440108005024e001c13983810736048a003c12700420544034400585ba000e0a9816d003e000c00b800d0025000e000800f002e001409e800d01da001c03c88a9021213f4258851b0a8a2c047a7805d1606343c63f8003011618f43c68787090e179461c400d803e000400784ff10f6005c28d80070212006c2b4949b003a12c42a28b0115fe2c0c62c8f4f1bea38dc011828921ae01741e483cd037e285c1f283eb05d60acc37890ed0dde28c40068adc803b21ec284949b0212058445488a30a3612c42a28b0115fe31647a78df51c6e008c14490d707920f3475d9087037e285c1f282eb0de228b200dc001000a009200bc001000a04f44c6400f8002001409e89f1005d00160b6800502a5003614482850376037a005c1050015001600f8005001a003c009cc49000227bc003888b021e27ec735816b20ea25fc4d0853d091a256a007c001000a003400b81470f42003c4f7800711160364099867b0bba007400084fd02120e2c258888b0152004c1a7850d0a2e2cfc69f801b007a167a00ec00101b2051c3d089ef000e222c0f28c49029e043c4fd806f02d60384203882a80372a2456390d70046168200ac24f0bda3af4142400d800e22740078005001a000439d89ef003a338433585371296255a006c00f000a001c00084b11076022c00d8895111e005427684f9001a0eb404f8be927fa25dc8718b011606343c02b8242801b000400a84f909da12c4447803718fe00343c3824f082a1d441ba897707ee027c5f4400d9076022c00d8895111e227401a8b2b11fa342c12183610b0236d40064037977233a200ac895111e005201acd71025e08fc1ba401b890e02240594015811620ec258861705862c045818b0518b2343c5568d29090e0d8c67486630dfe1f7c5aa8a9f049e0a141418105037a0d22007c005001e00d2009c10907160d3c46d8b3e801f0014003889d00ee13f4084838b112a223c007873b0286059c0d8854d0a9e1bf4580400f89fa0e2c0078b011772153404688e8801f04241c58c591e9e31fc27885810169001600089ef000e222c18280050f421404007861700762c046748d030e7626744cc88ff12c62c944ed80130a7a33844b040138002001c44589ef0f420c1401d8ce9028e0364099801b00e216340a7818d10560e6c0c2400f800227bc003888b000a14043d08305001e225c448851b1f8600ec32b8b0112c631647a78d03110a276c4ce853d098a004c01f81091c6e31ac4b64013800223a441a907317d22f244bd8fcd2779003e00089ef000e222c0a387a101b2047c33d800f00362c049c7850d199239bc42f80e4801f00043d08147000e222c06c867b026627bc00a807b031a0244091859f0bfa3f3a002c007000a000444783050a02185c5808b0518b2340c694899d1332198c04f8be917923f34141824f08090016003889d060a1404002801b16022ee42a688e9011a059a002c0010a02001c44a888f113a0c144f78015189201443b890b30d82003c002854d15fe2c146fa8d2900260114474400580ea020425684a7044a2f3c0028e151b1e4ff2009c24b02ae001410c82ac801f140444a8305001e15345808b03160a316463f8d031a1e34a44ce899911d20adc4818441006d003e0008501112a223c44e8305111612b4253801311d22ee45dd8d031b3e26646b8800f12de4d7420a850118b231fc681828306ea0fdc024405180023124003889d002a225444789ef111600042808305007623a441a87df02262c04681899d133223fc4b18961164a14c4628403b800214041828bb91786340c6ac899907c23392009c0010042047c182907320c2036c71989351bae397a007c0011ae202cc007812f0b7618e4320864306ea2cfc59d8a8913462fd410e935d1331003e6b881de800f001c0a9400d84fa08b2003c16d0002004c007803b0a361e8409e8083003e13f4084800713de12c42a28b0115fe2c0c62c8f4f1a8a343c5568d9f00ba014400b800d18921f5c4fd86e52001014627e81090962146c2a28b011e9e017457f8d4518b22c0c43d8e37011e1574279861922120a241758ee1037e3d2450b815b002231a42d08c6f125628c201dc00113de07ca007c16d0002004c09e8083003e)))) (q (q (ReplayFast.packedGroup 6 0x1400b80ff000e00142518c510a8e131428a8e6900250066001800b0ef21dcc00380050012227407f80190f86140427684f916f62e145bf88fd144a356469488e50c1e239c1d6802126362044017854b0a2a01649e48a5f004e2d52017c4a70a8638cc1fa83fb157202ba015c0010156279c0a880a1032e02dc08b9165004a31441d5897f134900960558151034e0dfc03385e08043000c47283ad11ce183c0048cfb00fa20bc5aa8bc9025e06fc48486ce8033000c00280091bfe1f0c287851516f62e1462c8d590a9a12b424f801380261ada005c007000a002c00e81830031007e00280fe803b00044f6815123823c0417f930a8033002c00b800300121eec5c28d590221005e00089ed02a2384c09a89448017001c002800b01fe000c00487c116fe34a47528b7b18b22274a1583ad181e001427684f9002e36ac28a81932792203c323864f08320ff420a815f143e31a40dd8280802f000c27c84ed00121f045bf8d291d4a2e14512889d28560e941d68c0f094e150c71981931572204440783f52476191a005c00300020024003889d28560c144f387c116fe34a47528b851ab20eb46078b7b02a200142a68549094612b4253850d0a1e38cc222804f00fa29dc404880f0e6a069c32392870fce109c20c83fd12fa0efc53640078002000c00280090a76035c08f80ff000e2334030801b1cde042427e838b070641043e1400780060004002800b01fe00243b98779000e042427e87c316f6316463f8d03221a2d545e580cf1d22000c1c580090212184c31e8720800f001407f8001000600cc002853b01ae047c02581a1012e001c010800b0ef21dcc00487c3170a2dfc47e8d591d4a275c2a380170006001400484d3014201ac119848709023a64339857d008e15b43d9907280170004001811f000a035c29d800900162334737838300c2141c00d80110031006e000804c8033000c1c590410f81002e000800501ae14ec0058011000f047c010802b18a2001c0d0839919b5002e001800b0012348200bc0ab070208e400c8c5080170014251800b0056004627e80fe8017000c2518005001200ac3e08b7b16fe31fc694801107160ca4005942b1016223c28387b706a90046000919e8017000c00487c116fe34a45c28d5916f63d3c002838b0a92141c1dd40058002002c002800f9a4a04dc46c40058006005c0b08781002212c4002851b00121eec5bd8b8516fe31fc47e89a3144a3564752800f05620acc9d785450bc607ac27e84eb1e5e382c328875b07620ee480583f280230004005811d009a000c000800b023a00247b680f70006001400e801b10f6002c08e8f41074e005c0b0819b0a362e145bf89a31d4a275c043903100210076000800b023a27b4081401b8006005c005811d0336000c0b080050a3600243dd8b7b170a31fc4d18a251ab20acc0439031275e07ac19980f5020e06d492f90d0802f000400589ed0002002c45e80fb11e9004e0df86ba801b2f7c5e2400b80020034002838b001620c441b84b10026006c5bd8b8516fe31fc47e8d591a52003c30b849b15ca23947978baf0ca21c0a009c003001a20dc41880050f020afc9c88b8516fe144428b8d591a52013c27b861680170004001800d000a070c1c580090016004c4f38017028a007431587ed0fde007c3bb877d00362dec5c28c7f1ab22b940128b550d9e029c1aa4025800a126c7978f04803f000c000800d000a0e2c004800b0026070c00b8145003a18ac3f488e51116146c4f38dab094607fc39a89131961007618e8002802f000c00089e70f0250ac445889d111e202c98d87e9002e314429886d0802f000c000811f13ce02ac1bf81ff1882244c3f38cb712fa1eba009c003071613fc3e18b7b16fe340c694899d128223943f68178801b000c002838b001234aa005c005071620d400d8b8516fe356469488e500163c1457286f909d6127a005c001000600141c5801b16fe34a44728b851ab2126c47e8b7b18fe2de44178835001a002c4f381c3175e212c42680131e360dd400b86e508721ddc5aa86bb1e5e044a00bc00318fe00141c5800906ea1c8421c83c50b6603d400b8db304660a6402f40178006001407a8009095a029c11781e9142e1944573825b15b9004e00080d2801b000c002838b00121e0415f8cff28562e1441a882f111e35643ef849b022613ac391400b800600141c5800909fe1f0c695866f170a2dfc4178d591a52044c13487de800b000c000800b001a00244f3800501de3db40ca81ab115e12c43c0808b0a3605840098127146e0b9407b8b8516fe23f44d18d0b1ab23a944eb823525b60d642a285e3035e116c265900a8027000c28d80090f762e1447e89a31ab202b42a24005800200342588005024e004c00b813f00362e146ac854b15ca14340a788cd031a10240c2401b8b36000a00bc003000a0034258800b00121e0415f9391170a2dfc288851711fa35647528d29001e185c3318a4b0cb2116c118823503da0a8c03f801711ca00e40324017911e511c75c80a518d1004e00180010016001400684b113ce002470484130a1a146c15f87c1119a05ac3b882750b79003e001800900e60692005c0010006003c077800d096200245018f6d032a04ec01480f70f02022c5bd8b8516fe026c62c8c7f11fa35644eb8fff046a08cc0bf8add03da) (ReplayFast.packedGroup 4 0x4c2a6854b0a0213f427684f90a2a06ac719808b22162a6c0d7848704660be41ac83ef063639dc1f6877908dd004e0058001002303ec8eb400b8006001c25880090f8603346d98b7b170a2dfc20984ed09f231fc47e8d291496198c02784810e6208c403f8073037e09f40908ae90fbe2c3450885590081001e0008005000e002c0088019002e13f427f84eb09ee004c09c4017801600640088007000a005c07f401980020474026401780060424004838b0c2637fc3e183e9208100460008005001605a43d6800702a2006c00f80110a0213b427c8013027e00aa009c00300121f0c5bf8d290c1e004c02d8db28027183c253849f008638ca008c003000e002c0a8801b000a05a40048dff0f86143c28a8b8516fe3564694854d0c1e128c256849f1c661a7483980ab027e0e0405082fd004a065a005c00b002213f400f4011800a03fc0018007001600443bc87730006042400487c316f62e1462c8d59004644342a6854916aa129c932401180160014008800501fe000c005810900121eec5bd8c590512008c5bf89d71d4a2e146ac8f4f000e004c00284010a9a1524253850f088a104453b814d00da07f42138e5507ce0f0a009c003071650b2005c003000e0014004800b0ee61de400c801d0f862dec5c28c591ab2060c00089ed0052)) (q (ReplayFast.packedGroup 3 0x440fb84c1000e04740948381001a4b9423680130512146c3c08161204a093422a80b900a9004e0018005001613f40fb81290f0229fc62c8df516f61e543dd81e715d9004600080070021003600180010016042427e887b263200545bd8c5918fe340c14483d70c5e1814879899d03721b3427a897b001a2432005c00500c500260028100800f0014080800500c6070c0184005800a03fc0018001000a002c3d6800709620024009850109fa279c64180170f8636cc209850d0b7a1f844d28c1908cd004e0098002802f04dc0414013819a001a005c0030016001c258800500121f0c5c28b7f11fa342c6ac8ea513ae) (q (ReplayFast.packedGroup 2 0x22001c0050061000600280030002018c00393a503860022003c0050006000400880631e0a2c146948007005a003a003c003000a018c00c81c30201000e0028101000a00c40018005001613f4003800d0022058428d81f70252130408e837f062a004c2a28aff1a8a02e41fd401380060014005810909fa) (ReplayFast.packedGroup 0 0x2c001800109fa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok698907 : (runProg 6 (evenMask 217) (s698907,get4 s698907 0) p698907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  intro h24 h32 h40 h46 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s698907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2556 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z545,Z3319,Z545,Z545⟩,⟨Z1176,Z3884,Z1176,Z1176⟩,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨Z156,Z2752,Z156,Z156⟩,⟨(R (R Z693 u16 16) u46 46),Z3452,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R u25 Z1353 25),Z2057⟩,⟨⟨Z263,Z2963,Z263,Z263⟩,⟨Z923,Z3615,Z923,Z923⟩,(R u32 Z1516 32),(R u105 Z2199 105)⟩,⟨⟨Z344,Z3140,Z344,Z344⟩,⟨(R Z1041 u116 116),Z3762,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1774,Z2391⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2612 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z574,Z3336,Z574,Z574⟩,⟨Z1200,Z3916,Z1200,Z1200⟩,Z1957⟩,⟨⟨Z181,Z2802,Z181,Z181⟩,⟨Z740,Z3500,Z740,Z740⟩,Z1392,Z2073⟩,⟨⟨Z284,(R Z2997 u121 121),Z284,Z284⟩,⟨Z946,Z3652,Z946,Z946⟩,Z1567,(R Z2244 u60 60)⟩,⟨⟨Z382,Z3190,Z382,Z382⟩,⟨Z1077,Z3801,Z1077,Z1077⟩,(R Z1817 u97 97),Z2416⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2681,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u80 Z604 80),Z3385,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u25 Z1257 25),Z1994⟩,⟨⟨(R u1 Z200 1),Z2827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z757 80),Z3528,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u124 Z1440 124),Z2117⟩,⟨⟨Z300,Z3045,Z300,Z300⟩,⟨Z982,Z3680,Z982,Z982⟩,(R Z1604 u96 96),(R u124 Z2269 124)⟩,⟨⟨Z474,(R Z3236 u64 64),Z474,Z474⟩,⟨Z1115,Z3831,Z1115,Z1115⟩,(R Z1844 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u113 Z2725 113),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z643 u9 9),Z3425,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1297 25),Z2014⟩,⟨⟨(R u65 Z237 65),(R (R Z2862 u24 24) u64 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u80 Z828 80) u96 96),Z3564,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,(R u89 Z1486 89),(R u105 Z2153 105)⟩,⟨⟨Z320,(R u124 (R Z3104 u116 116) 124),Z320,Z320⟩,⟨(R Z1014 u24 24),Z3726,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1751,Z2373⟩,⟨⟨(R Z508 u73 73),Z3261,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3866,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1874,(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z555,Z3323,Z555,Z555⟩,⟨Z1186,Z3896,Z1186,Z1186⟩,Z1931⟩,⟨⟨Z160,Z2759,Z160,Z160⟩,⟨(R (R Z697 u16 16) u46 46),Z3458,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R u25 Z1357 25),Z2061⟩,⟨⟨Z267,(R (R Z2968 u57 57) u60 60),Z267,Z267⟩,⟨Z927,Z3619,Z927,Z927⟩,Z1520,(R u105 Z2210 105)⟩,⟨⟨Z350,(R (R Z3156 u109 109) u121 121),Z350,Z350⟩,⟨Z1046,Z3767,Z1046,Z1046⟩,Z1796,Z2398⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2616 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z581,Z3341,Z581,Z581⟩,Z1233,(R Z1971 u118 118)⟩,⟨⟨Z185,Z2806,Z185,Z185⟩,⟨Z744,Z3506,Z744,Z744⟩,Z1402,Z2077⟩,⟨⟨Z288,Z3018,Z288,Z288⟩,⟨(R Z958 u17 17),Z3658,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1572,(R u124 Z2257 124)⟩,⟨⟨(R u80 Z390 80),(R (R Z3208 u94 94) u118 118),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1084,Z3813,Z1084,Z1084⟩,Z1826,Z2426⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2688 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z618,Z3394,Z618,Z618⟩,(R u89 Z1273 89),(R Z1999 u40 40)⟩,⟨⟨(R u1 Z207 1),Z2831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z805 80),Z3536,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u25 Z1452 25),(R u41 Z2125 41)⟩,⟨⟨Z305,(R u124 Z3082 124),Z305,Z305⟩,⟨Z992,Z3686,Z992,Z992⟩,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R u41 Z2289 41)⟩,⟨⟨(R Z480 u9 9),Z3247,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1119 u24 24),Z3847,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1851,(R u80 Z2468 80)⟩⟩,⟨⟨⟨Z139,Z2737,Z139,Z139⟩,⟨Z652,Z3432,Z652,Z652⟩,(R u89 Z1317 89),Z2018⟩,⟨⟨Z247,(R (R (R Z2866 u24 24) u40 40) u64 64),Z247,Z247⟩,⟨Z895,Z3578,Z895,Z895⟩,(R Z1497 u94 94),(R u41 Z2173 41)⟩,⟨⟨Z329,Z3109,Z329,Z329⟩,⟨Z1018,Z3733,Z1018,Z1018⟩,Z1755,(R Z2377 u109 109)⟩,⟨⟨Z517,Z3292,Z517,Z517⟩,⟨Z1163,Z3870,Z1163,Z1163⟩,Z1881,Z2522⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2579 49),Z35,Z35⟩,⟨(R Z561 u73 73),Z3327,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1191,Z3902,Z1191,Z1191⟩,(R (R Z1946 u40 40) u46 46)⟩,⟨⟨Z173,Z2791,Z173,Z173⟩,⟨(R u80 Z712 80),Z3464,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u89 Z1370 89),Z2065⟩,⟨⟨Z272,(R u124 Z2984 124),Z272,Z272⟩,⟨(R Z933 u81 81),Z3637,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u32 Z1556 32),Z2223⟩,⟨⟨Z354,Z3167,Z354,Z354⟩,⟨(R Z1063 u17 17),Z3774,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1800,Z2402⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z588 u16 16),Z3363,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1240,(R Z1975 u118 118)⟩,⟨⟨Z189,Z2816,Z189,Z189⟩,⟨(R Z748 u16 16),Z3514,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u32 Z1411 32),Z2081⟩,⟨⟨Z292,(R u124 Z3030 124),Z292,Z292⟩,⟨Z968,Z3668,Z968,Z968⟩,Z1594,(R u124 Z2261 124)⟩,⟨⟨(R u80 Z396 80),Z3225,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1095,Z3823,Z1095,Z1095⟩,Z1833,(R Z2431 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2698 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z626,Z3412,Z626,Z626⟩,(R u25 Z1289 25),Z2003⟩,⟨⟨Z218,Z2835,Z218,Z218⟩,⟨(R u80 Z812 80),Z3542,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u25 Z1459 25),(R u105 Z2144 105)⟩,⟨⟨Z309,(R u124 Z3091 124),Z309,Z309⟩,⟨Z1003,Z3701,Z1003,Z1003⟩,Z1723,(R Z2300 u46 46)⟩,⟨⟨(R Z484 u9 9),Z3251,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1124,Z3852,Z1124,Z1124⟩,(R Z1865 u116 116),(R u80 Z2476 80)⟩⟩,⟨⟨⟨Z148,Z2744,Z148,Z148⟩,⟨(R (R Z669 u73 73) u109 109),Z3439,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u89 Z1324 89),Z2022⟩,⟨⟨Z255,Z2886,Z255,Z255⟩,⟨Z899,Z3586,Z899,Z899⟩,Z1508,(R u41 Z2182 41)⟩,⟨⟨Z333,Z3119,Z333,Z333⟩,⟨Z1027,Z3754,Z1027,Z1027⟩,(R Z1761 u97 97),Z2382⟩,⟨⟨Z521,Z3298,Z521,Z521⟩,⟨Z1168,Z3874,Z1168,Z1168⟩,(R Z1894 u33 33),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2589 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z567,Z3332,Z567,Z567⟩,⟨Z1196,Z3909,Z1196,Z1196⟩,(R (R Z1950 u40 40) u46 46)⟩,⟨⟨Z177,Z2795,Z177,Z177⟩,⟨Z736,Z3491,Z736,Z736⟩,(R u89 Z1380 89),Z2069⟩,⟨⟨Z277,(R u124 Z2988 124),Z277,Z277⟩,⟨Z942,Z3644,Z942,Z942⟩,(R u32 Z1560 32),Z2234⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z3182 u46 46) u64 64),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1070,Z3793,Z1070,Z1070⟩,Z1810,Z2408⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u80 Z596 80),Z3376,(R u80 Z596 80),(R u80 Z596 80)⟩,(R Z1251 u96 96),Z1989⟩,⟨⟨Z193,Z2820,Z193,Z193⟩,⟨(R u80 Z753 80),Z3522,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u124 Z1430 124),(R u41 Z2090 41)⟩,⟨⟨Z296,(R u124 Z3034 124),Z296,Z296⟩,⟨Z972,Z3674,Z972,Z972⟩,Z1598,(R u124 Z2265 124)⟩,⟨⟨Z459,(R Z3232 u64 64),Z459,Z459⟩,⟨Z1104,Z3827,Z1104,Z1104⟩,(R Z1840 u40 40),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2718 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z633,Z3418,Z633,Z633⟩,(R u25 Z1293 25),Z2007⟩,⟨⟨(R u65 Z227 65),Z2839,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u80 Z821 80),Z3557,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u25 Z1466 25),(R u105 Z2148 105)⟩,⟨⟨Z316,(R u124 (R Z3100 u116 116) 124),Z316,Z316⟩,⟨(R Z1010 u24 24),Z3708,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z1736 u33 33),Z2369⟩,⟨⟨Z502,Z3256,Z502,Z502⟩,⟨(R (R Z1143 u94 94) u118 118),Z3856,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R Z1869 u116 116),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z152,Z2748,Z152,Z152⟩,⟨Z677,Z3446,Z677,Z677⟩,(R u25 Z1343 25),Z2026⟩,⟨⟨Z259,(R Z2890 u118 118),Z259,Z259⟩,⟨(R Z908 u17 17),Z3603,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u32 Z1512 32),(R u41 Z2186 41)⟩,⟨⟨Z340,(R Z3130 u57 57),Z340,Z340⟩,⟨(R Z1037 u116 116),Z3758,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1770,Z2387⟩,⟨⟨(R Z536 u9 9),(R u124 Z3307 124),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1172 u24 24),Z3879,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1901,(R u49 Z2530 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2557 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z546,Z3320,Z546,Z546⟩,⟨Z1179,Z3885,Z1179,Z1179⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨Z157,Z2753,Z157,Z157⟩,⟨(R (R Z694 u16 16) u46 46),Z3454,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R u25 Z1354 25),Z2058⟩,⟨⟨Z264,Z2964,Z264,Z264⟩,⟨Z924,Z3616,Z924,Z924⟩,Z1517,(R u105 Z2200 105)⟩,⟨⟨Z345,Z3146,Z345,Z345⟩,⟨Z1042,Z3763,Z1042,Z1042⟩,Z1775,Z2392⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2613 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z575,Z3337,Z575,Z575⟩,Z1228,Z1959⟩,⟨⟨Z182,Z2803,Z182,Z182⟩,⟨Z741,Z3501,Z741,Z741⟩,Z1394,Z2074⟩,⟨⟨Z285,Z2999,Z285,Z285⟩,⟨Z953,Z3653,Z953,Z953⟩,Z1568,(R Z2247 u60 60)⟩,⟨⟨(R u80 Z384 80),(R Z3205 u118 118),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1078,Z3803,Z1078,Z1078⟩,Z1818,Z2417⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2682 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u80 Z608 80),Z3388,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u25 Z1261 25),Z1996⟩,⟨⟨(R u1 Z201 1),Z2828,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z760 80),Z3531,(R u80 Z760 80),(R u80 Z760 80)⟩,(R Z1441 u96 96),(R u41 Z2119 41)⟩,⟨⟨Z302,(R Z3051 u121 121),Z302,Z302⟩,⟨(R Z986 u81 81),Z3682,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u32 Z1607 32),Z2271⟩,⟨⟨Z475,Z3237,Z475,Z475⟩,⟨(R Z1116 u24 24),Z3832,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1845,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2726 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z644 u9 9),Z3427,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1298 25),Z2015⟩,⟨⟨(R u65 Z238 65),(R (R Z2863 u24 24) u40 40),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u80 Z829 80) u96 96),Z3566,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,(R u89 Z1490 89),Z2169⟩,⟨⟨Z321,Z3105,Z321,Z321⟩,⟨(R Z1015 u24 24),Z3729,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1752,Z2374⟩,⟨⟨(R Z509 u73 73),Z3262,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1148,Z3867,Z1148,Z1148⟩,Z1875,(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2576 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z556,Z3324,Z556,Z556⟩,⟨Z1187,Z3897,Z1187,Z1187⟩,Z1934⟩,⟨⟨Z161,Z2787,Z161,Z161⟩,⟨(R u80 Z701 80),Z3460,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1366,Z2062⟩,⟨⟨Z268,(R (R Z2969 u57 57) u60 60),Z268,Z268⟩,⟨Z928,Z3620,Z928,Z928⟩,Z1525,(R u105 Z2211 105)⟩,⟨⟨Z351,(R (R Z3157 u109 109) u121 121),Z351,Z351⟩,⟨Z1056,Z3769,Z1056,Z1056⟩,Z1797,Z2399⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2617 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z585,Z3343,Z585,Z585⟩,Z1234,Z1972⟩,⟨⟨Z186,Z2807,Z186,Z186⟩,⟨(R Z745 u16 16),Z3509,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u32 Z1405 32),Z2078⟩,⟨⟨Z289,Z3019,Z289,Z289⟩,⟨(R Z960 u17 17),Z3660,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1573,Z2258⟩,⟨⟨Z391,(R (R Z3209 u94 94) u118 118),Z391,Z391⟩,⟨(R Z1091 u81 81),Z3816,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1827,Z2427⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2692 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z620,Z3395,Z620,Z620⟩,(R u89 Z1277 89),(R Z2000 u40 40)⟩,⟨⟨(R u1 Z211 1),Z2832,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z807 80),Z3538,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u25 Z1453 25),(R u41 Z2126 41)⟩,⟨⟨Z306,(R u124 Z3085 124),Z306,Z306⟩,⟨Z993,Z3688,Z993,Z993⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u41 Z2293 41)⟩,⟨⟨(R Z481 u9 9),Z3248,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1120,Z3848,Z1120,Z1120⟩,Z1853,(R u80 Z2470 80)⟩⟩,⟨⟨⟨Z141,Z2738,Z141,Z141⟩,⟨Z658,Z3433,Z658,Z658⟩,(R u89 Z1318 89),Z2019⟩,⟨⟨Z249,Z2874,Z249,Z249⟩,⟨Z896,Z3581,Z896,Z896⟩,(R u32 Z1502 32),(R u41 Z2174 41)⟩,⟨⟨Z330,Z3113,Z330,Z330⟩,⟨Z1020,Z3735,Z1020,Z1020⟩,Z1756,(R Z2378 u109 109)⟩,⟨⟨Z518,Z3293,Z518,Z518⟩,⟨Z1164,Z3871,Z1164,Z1164⟩,Z1885,(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2586 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z562 u73 73),Z3328,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1192,Z3903,Z1192,Z1192⟩,(R Z1947 u40 40)⟩,⟨⟨Z174,Z2792,Z174,Z174⟩,⟨(R Z722 u94 94),Z3465,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1371 89),Z2066⟩,⟨⟨Z273,(R u124 Z2985 124),Z273,Z273⟩,⟨(R Z934 u81 81),Z3639,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u32 Z1557 32),Z2228⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z3179 u46 46) u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1065 u17 17),Z3776,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1801,Z2403⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2638,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z590 u16 16),Z3368,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1243,(R Z1976 u118 118)⟩,⟨⟨Z190,Z2817,Z190,Z190⟩,⟨(R Z749 u16 16),Z3515,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1418 u60 60),Z2082⟩,⟨⟨Z293,(R u124 Z3031 124),Z293,Z293⟩,⟨Z969,Z3670,Z969,Z969⟩,Z1595,Z2262⟩,⟨⟨(R u80 Z397 80),Z3226,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1101,Z3824,Z1101,Z1101⟩,Z1834,(R Z2432 u109 109)⟩⟩,⟨⟨⟨Z113,(R u49 Z2699 49),Z113,Z113⟩,⟨Z627,Z3413,Z627,Z627⟩,(R u25 Z1290 25),Z2004⟩,⟨⟨(R u65 Z221 65),Z2836,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z814 80),Z3543,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u25 Z1460 25),(R u105 Z2145 105)⟩,⟨⟨Z310,(R u124 Z3094 124),Z310,Z310⟩,⟨Z1004,Z3703,Z1004,Z1004⟩,Z1724,Z2366⟩,⟨⟨Z496,Z3253,Z496,Z496⟩,⟨Z1127,Z3853,Z1127,Z1127⟩,Z1866,(R u80 Z2477 80)⟩⟩,⟨⟨⟨Z149,Z2745,Z149,Z149⟩,⟨(R (R Z670 u73 73) u109 109),Z3441,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R Z1340 u94 94),Z2023⟩,⟨⟨Z256,(R (R Z2887 u116 116) u118 118),Z256,Z256⟩,⟨Z903,Z3589,Z903,Z903⟩,Z1509,(R u41 Z2183 41)⟩,⟨⟨Z334,Z3120,Z334,Z334⟩,⟨Z1029,Z3755,Z1029,Z1029⟩,(R Z1762 u97 97),Z2384⟩,⟨⟨Z529,(R u124 Z3301 124),Z529,Z529⟩,⟨(R Z1169 u24 24),Z3875,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1896 u33 33),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2590 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z568,Z3333,Z568,Z568⟩,⟨Z1197,Z3910,Z1197,Z1197⟩,Z1951⟩,⟨⟨Z178,Z2796,Z178,Z178⟩,⟨Z737,Z3493,Z737,Z737⟩,(R u89 Z1381 89),Z2070⟩,⟨⟨Z281,Z2989,Z281,Z281⟩,⟨Z943,Z3647,Z943,Z943⟩,(R u32 Z1561 32),Z2236⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3183 u46 46),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1071,Z3794,Z1071,Z1071⟩,Z1811,Z2413⟩⟩,⟨⟨⟨Z87,Z2647,Z87,Z87⟩,⟨(R u80 Z597 80),Z3378,(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1252 u96 96),Z1990⟩,⟨⟨Z194,Z2821,Z194,Z194⟩,⟨(R u80 Z754 80),Z3524,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1434,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z297,(R u124 Z3035 124),Z297,Z297⟩,⟨Z979,Z3675,Z979,Z979⟩,Z1599,(R u124 Z2266 124)⟩,⟨⟨Z470,(R Z3233 u64 64),Z470,Z470⟩,⟨Z1105,Z3828,Z1105,Z1105⟩,(R Z1841 u40 40),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2719 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z634,Z3420,Z634,Z634⟩,(R u25 Z1294 25),Z2008⟩,⟨⟨(R u65 Z231 65),Z2840,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u80 Z824 80) u96 96),Z3559,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,Z1471,(R u105 Z2149 105)⟩,⟨⟨Z317,(R u124 Z3101 124),Z317,Z317⟩,⟨(R Z1011 u24 24),Z3710,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z1737 u33 33),Z2370⟩,⟨⟨Z503,Z3258,Z503,Z503⟩,⟨(R Z1144 u118 118),Z3857,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z1870 u116 116),(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z153,Z2749,Z153,Z153⟩,⟨Z679,Z3447,Z679,Z679⟩,(R u25 Z1344 25),Z2027⟩,⟨⟨Z260,(R Z2891 u116 116),Z260,Z260⟩,⟨Z920,Z3608,Z920,Z920⟩,(R u32 Z1513 32),Z2195⟩,⟨⟨Z341,(R Z3131 u57 57),Z341,Z341⟩,⟨(R Z1038 u116 116),Z3759,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1771,Z2388⟩,⟨⟨(R Z538 u9 9),(R Z3314 u96 96),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1173 u24 24),Z3880,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1907,(R u49 Z2531 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2558 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z547,Z3321,Z547,Z547⟩,⟨Z1180,Z3886,Z1180,Z1180⟩,Z1924⟩,⟨⟨Z158,Z2754,Z158,Z158⟩,⟨(R (R Z695 u16 16) u46 46),Z3455,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u25 Z1355 25),Z2059⟩,⟨⟨Z265,Z2965,Z265,Z265⟩,⟨Z925,Z3617,Z925,Z925⟩,Z1518,(R u105 Z2207 105)⟩,⟨⟨Z346,(R (R Z3152 u109 109) u121 121),Z346,Z346⟩,⟨Z1044,Z3764,Z1044,Z1044⟩,(R Z1789 u33 33),Z2396⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2614 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z579,Z3339,Z579,Z579⟩,Z1230,Z1965⟩,⟨⟨Z183,Z2804,Z183,Z183⟩,⟨Z742,Z3503,Z742,Z742⟩,(R u32 Z1399 32),Z2075⟩,⟨⟨Z286,Z3016,Z286,Z286⟩,⟨Z954,Z3654,Z954,Z954⟩,Z1570,Z2254⟩,⟨⟨(R u80 Z387 80),(R (R Z3206 u94 94) u118 118),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1082,Z3806,Z1082,Z1082⟩,Z1820,Z2418⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2686 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u80 Z609 80),Z3392,(R u80 Z609 80),(R u80 Z609 80)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1997⟩,⟨⟨(R u1 Z205 1),Z2829,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z776,Z3533,Z776,Z776⟩,Z1447,(R u41 Z2120 41)⟩,⟨⟨Z303,(R u124 Z3079 124),Z303,Z303⟩,⟨(R Z988 u81 81),Z3683,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u41 Z2287 41)⟩,⟨⟨Z477,Z3243,Z477,Z477⟩,⟨(R Z1117 u24 24),Z3842,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1846,(R u80 Z2465 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2731 u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z646,Z3428,Z646,Z646⟩,Z1314,Z2016⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z883,Z3572,Z883,Z883⟩,(R u89 Z1491 89),Z2170⟩,⟨⟨Z326,Z3107,Z326,Z326⟩,⟨Z1016,Z3730,Z1016,Z1016⟩,Z1753,Z2375⟩,⟨⟨(R Z510 u73 73),Z3263,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1161,Z3868,Z1161,Z1161⟩,Z1879,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2577 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z557,Z3325,Z557,Z557⟩,⟨Z1189,Z3898,Z1189,Z1189⟩,Z1943⟩,⟨⟨Z165,Z2789,Z165,Z165⟩,⟨(R u80 Z708 80),Z3462,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u89 Z1368 89),Z2063⟩,⟨⟨Z269,(R (R Z2970 u57 57) u60 60),Z269,Z269⟩,⟨(R Z930 u81 81),Z3632,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1553,(R u105 Z2212 105)⟩,⟨⟨Z352,Z3158,Z352,Z352⟩,⟨Z1057,Z3771,Z1057,Z1057⟩,Z1798,Z2400⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2626 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z586 u16 16),Z3345,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1237,(R Z1973 u118 118)⟩,⟨⟨Z187,Z2813,Z187,Z187⟩,⟨(R Z746 u16 16),Z3510,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u32 Z1406 32),Z2079⟩,⟨⟨Z290,(R (R Z3021 u57 57) u60 60),Z290,Z290⟩,⟨(R Z962 u17 17),Z3665,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1579,(R u124 Z2259 124)⟩,⟨⟨(R u80 Z393 80),(R (R Z3210 u94 94) u118 118),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1093 u81 81),Z3820,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1828,Z2428⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2693 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z621,Z3397,Z621,Z621⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z2001 u40 40)⟩,⟨⟨(R u1 Z212 1),Z2833,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z808 80),Z3539,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u25 Z1454 25),(R u41 Z2127 41)⟩,⟨⟨Z307,(R u124 Z3088 124),Z307,Z307⟩,⟨Z998,Z3697,Z998,Z998⟩,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R u41 Z2294 41)⟩,⟨⟨(R Z482 u9 9),Z3249,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1121 u24 24),Z3849,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1859,(R u80 Z2471 80)⟩⟩,⟨⟨⟨Z146,Z2742,Z146,Z146⟩,⟨(R (R Z666 u73 73) u109 109),Z3434,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u89 Z1322 89),Z2020⟩,⟨⟨Z250,Z2875,Z250,Z250⟩,⟨Z897,Z3582,Z897,Z897⟩,(R u32 Z1503 32),Z2177⟩,⟨⟨Z331,Z3114,Z331,Z331⟩,⟨Z1021,Z3752,Z1021,Z1021⟩,Z1757,(R Z2379 u109 109)⟩,⟨⟨Z519,(R u124 Z3295 124),Z519,Z519⟩,⟨Z1165,Z3872,Z1165,Z1165⟩,Z1886,(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2587 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z564 u73 73),Z3330,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1193,Z3907,Z1193,Z1193⟩,(R (R Z1948 u40 40) u46 46)⟩,⟨⟨Z175,Z2793,Z175,Z175⟩,⟨Z724,Z3467,Z724,Z724⟩,(R u89 Z1378 89),Z2067⟩,⟨⟨Z275,(R u124 Z2986 124),Z275,Z275⟩,⟨Z936,Z3641,Z936,Z936⟩,(R u32 Z1558 32),Z2230⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3180 u64 64),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1067 u17 17),Z3782,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1808,Z2404⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2640,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z591 u16 16),Z3372,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1246,Z1977⟩,⟨⟨Z191,Z2818,Z191,Z191⟩,⟨(R u80 Z751 80),Z3519,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1428,(R u41 Z2085 41)⟩,⟨⟨Z294,(R u124 Z3032 124),Z294,Z294⟩,⟨Z970,Z3671,Z970,Z970⟩,Z1596,(R u124 Z2263 124)⟩,⟨⟨(R u80 Z399 80),Z3227,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1102,Z3825,Z1102,Z1102⟩,Z1838,(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2700 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z628,Z3415,Z628,Z628⟩,(R u25 Z1291 25),Z2005⟩,⟨⟨(R u65 Z225 65),Z2837,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u80 Z816 80),Z3553,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u25 Z1464 25),(R u105 Z2146 105)⟩,⟨⟨Z314,(R u124 Z3097 124),Z314,Z314⟩,⟨Z1005,Z3704,Z1005,Z1005⟩,Z1725,Z2367⟩,⟨⟨Z497,Z3254,Z497,Z497⟩,⟨Z1133,Z3854,Z1133,Z1133⟩,(R Z1867 u116 116),(R u80 Z2479 80)⟩⟩,⟨⟨⟨Z150,Z2746,Z150,Z150⟩,⟨Z671,Z3443,Z671,Z671⟩,Z1341,Z2024⟩,⟨⟨Z257,(R (R Z2888 u116 116) u118 118),Z257,Z257⟩,⟨(R Z905 u17 17),Z3591,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1510,(R u41 Z2184 41)⟩,⟨⟨Z335,Z3121,Z335,Z335⟩,⟨Z1032,Z3756,Z1032,Z1032⟩,(R Z1763 u97 97),Z2385⟩,⟨⟨Z530,(R u124 Z3302 124),Z530,Z530⟩,⟨(R Z1170 u24 24),Z3877,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1897 u33 33),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2591 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z569,Z3334,Z569,Z569⟩,⟨Z1198,Z3911,Z1198,Z1198⟩,Z1954⟩,⟨⟨Z179,Z2797,Z179,Z179⟩,⟨Z738,Z3495,Z738,Z738⟩,(R u89 Z1382 89),Z2071⟩,⟨⟨Z282,Z2990,Z282,Z282⟩,⟨Z944,Z3649,Z944,Z944⟩,(R u32 Z1562 32),Z2238⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z3184 u46 46) u64 64),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1072,Z3799,Z1072,Z1072⟩,(R Z1812 u97 97),Z2414⟩⟩,⟨⟨⟨Z88,(R Z2650 u60 60),Z88,Z88⟩,⟨(R u80 Z602 80),Z3380,(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z1253 u96 96),Z1991⟩,⟨⟨(R u1 Z195 1),Z2822,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z755 80),Z3525,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u124 Z1435 124),(R u105 Z2101 105)⟩,⟨⟨Z298,Z3042,Z298,Z298⟩,⟨Z980,Z3677,Z980,Z980⟩,(R Z1600 u96 96),Z2267⟩,⟨⟨Z471,(R Z3234 u64 64),Z471,Z471⟩,⟨Z1113,Z3829,Z1113,Z1113⟩,Z1842,(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2720 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z639 u9 9),Z3422,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1295 25),Z2009⟩,⟨⟨(R u65 Z232 65),Z2841,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u80 Z826 80) u96 96),Z3560,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,(R u89 Z1484 89),(R u105 Z2151 105)⟩,⟨⟨Z318,(R u124 (R Z3102 u116 116) 124),Z318,Z318⟩,⟨(R Z1012 u24 24),Z3712,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1749,Z2371⟩,⟨⟨Z505,Z3259,Z505,Z505⟩,⟨(R (R Z1145 u94 94) u118 118),Z3861,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1871,(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z154,Z2750,Z154,Z154⟩,⟨Z688,Z3449,Z688,Z688⟩,(R u25 Z1345 25),Z2028⟩,⟨⟨Z261,(R (R Z2892 u116 116) u118 118),Z261,Z261⟩,⟨Z921,Z3613,Z921,Z921⟩,(R u32 Z1514 32),(R u105 Z2197 105)⟩,⟨⟨Z342,Z3133,Z342,Z342⟩,⟨(R Z1039 u116 116),Z3760,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1772,Z2389⟩,⟨⟨Z543,Z3317,Z543,Z543⟩,⟨Z1174,Z3881,Z1174,Z1174⟩,Z1913,(R u49 Z2532 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z2574 u116 116) u118 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z548,Z3322,Z548,Z548⟩,⟨Z1185,Z3893,Z1185,Z1185⟩,Z1930⟩,⟨⟨Z159,Z2756,Z159,Z159⟩,⟨(R Z696 u46 46),Z3456,(R Z696 u46 46),(R Z696 u46 46)⟩,(R u25 Z1356 25),Z2060⟩,⟨⟨Z266,Z2966,Z266,Z266⟩,⟨Z926,Z3618,Z926,Z926⟩,Z1519,(R u105 Z2208 105)⟩,⟨⟨Z348,(R (R Z3154 u109 109) u121 121),Z348,Z348⟩,⟨Z1045,Z3765,Z1045,Z1045⟩,(R Z1791 u33 33),Z2397⟩⟩,⟨⟨⟨Z61,(R u113 Z2615 113),Z61,Z61⟩,⟨Z580,Z3340,Z580,Z580⟩,Z1231,Z1968⟩,⟨⟨Z184,Z2805,Z184,Z184⟩,⟨Z743,Z3505,Z743,Z743⟩,(R u32 Z1400 32),Z2076⟩,⟨⟨Z287,Z3017,Z287,Z287⟩,⟨Z955,Z3656,Z955,Z955⟩,Z1571,(R u124 Z2255 124)⟩,⟨⟨(R u80 Z388 80),(R Z3207 u94 94),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1083,Z3810,Z1083,Z1083⟩,Z1821,Z2425⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2687 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z615,Z3393,Z615,Z615⟩,(R u89 Z1272 89),(R Z1998 u40 40)⟩,⟨⟨(R u1 Z206 1),Z2830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z804 80),Z3534,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u25 Z1448 25),(R u41 Z2121 41)⟩,⟨⟨Z304,(R u124 Z3081 124),Z304,Z304⟩,⟨Z989,Z3684,Z989,Z989⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R u41 Z2288 41)⟩,⟨⟨Z478,Z3244,Z478,Z478⟩,⟨(R Z1118 u24 24),Z3845,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1848,Z2466⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z647,Z3430,Z647,Z647⟩,(R u89 Z1316 89),Z2017⟩,⟨⟨Z244,(R (R (R Z2865 u24 24) u40 40) u64 64),Z244,Z244⟩,⟨Z894,Z3575,Z894,Z894⟩,(R u89 Z1492 89),(R u41 Z2171 41)⟩,⟨⟨Z328,Z3108,Z328,Z328⟩,⟨Z1017,Z3732,Z1017,Z1017⟩,Z1754,(R Z2376 u109 109)⟩,⟨⟨Z512,(R u124 Z3291 124),Z512,Z512⟩,⟨Z1162,Z3869,Z1162,Z1162⟩,Z1880,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2578 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z559 u73 73),Z3326,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1190,Z3901,Z1190,Z1190⟩,(R (R Z1945 u40 40) u46 46)⟩,⟨⟨Z172,Z2790,Z172,Z172⟩,⟨(R u80 Z710 80),Z3463,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u89 Z1369 89),Z2064⟩,⟨⟨Z270,(R u124 Z2983 124),Z270,Z270⟩,⟨(R Z932 u81 81),Z3635,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u32 Z1555 32),Z2221⟩,⟨⟨Z353,Z3165,Z353,Z353⟩,⟨Z1058,Z3773,Z1058,Z1058⟩,Z1799,Z2401⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2634,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z587 u16 16),Z3351,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1239,(R Z1974 u118 118)⟩,⟨⟨Z188,Z2815,Z188,Z188⟩,⟨(R Z747 u16 16),Z3512,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1408,Z2080⟩,⟨⟨Z291,(R (R Z3023 u57 57) u60 60),Z291,Z291⟩,⟨Z967,Z3666,Z967,Z967⟩,Z1593,Z2260⟩,⟨⟨(R u80 Z394 80),Z3211,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1094 u81 81),Z3821,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1832,(R Z2430 u109 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2694 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z622,Z3399,Z622,Z622⟩,Z1288,(R Z2002 u40 40)⟩,⟨⟨(R u1 Z213 1),Z2834,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z810 80),Z3540,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u25 Z1458 25),(R Z2143 u46 46)⟩,⟨⟨Z308,(R u124 Z3090 124),Z308,Z308⟩,⟨Z999,Z3699,Z999,Z999⟩,Z1712,(R u41 Z2295 41)⟩,⟨⟨(R Z483 u9 9),Z3250,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1122,Z3850,Z1122,Z1122⟩,Z1862,(R u80 Z2474 80)⟩⟩,⟨⟨⟨Z147,Z2743,Z147,Z147⟩,⟨(R (R Z667 u73 73) u109 109),Z3436,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u89 Z1323 89),Z2021⟩,⟨⟨Z251,Z2876,Z251,Z251⟩,⟨Z898,Z3585,Z898,Z898⟩,(R u32 Z1504 32),(R u41 Z2181 41)⟩,⟨⟨Z332,Z3115,Z332,Z332⟩,⟨Z1026,Z3753,Z1026,Z1026⟩,(R Z1760 u97 97),(R Z2380 u109 109)⟩,⟨⟨Z520,(R u124 Z3296 124),Z520,Z520⟩,⟨Z1166,Z3873,Z1166,Z1166⟩,Z1887,(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2588 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z565,Z3331,Z565,Z565⟩,⟨Z1195,Z3908,Z1195,Z1195⟩,(R Z1949 u46 46)⟩,⟨⟨Z176,Z2794,Z176,Z176⟩,⟨Z735,Z3488,Z735,Z735⟩,(R u89 Z1379 89),Z2068⟩,⟨⟨Z276,(R u124 Z2987 124),Z276,Z276⟩,⟨Z941,Z3642,Z941,Z941⟩,(R u32 Z1559 32),Z2232⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3181 u46 46) u64 64),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1068 u17 17),Z3791,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1809,Z2405⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u80 Z592 80),Z3375,(R u80 Z592 80),(R u80 Z592 80)⟩,(R Z1248 u96 96),Z1988⟩,⟨⟨Z192,Z2819,Z192,Z192⟩,⟨(R u80 Z752 80),Z3521,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u124 Z1429 124),(R u41 Z2086 41)⟩,⟨⟨Z295,(R u124 Z3033 124),Z295,Z295⟩,⟨Z971,Z3672,Z971,Z971⟩,Z1597,Z2264⟩,⟨⟨Z402,Z3231,Z402,Z402⟩,⟨Z1103,Z3826,Z1103,Z1103⟩,(R Z1839 u40 40),Z2435⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2705,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z632,Z3417,Z632,Z632⟩,(R u25 Z1292 25),Z2006⟩,⟨⟨(R u65 Z226 65),Z2838,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u80 Z818 80),Z3555,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u25 Z1465 25),(R u105 Z2147 105)⟩,⟨⟨Z315,(R u124 (R Z3099 u116 116) 124),Z315,Z315⟩,⟨Z1009,Z3706,Z1009,Z1009⟩,Z1728,Z2368⟩,⟨⟨Z498,Z3255,Z498,Z498⟩,⟨(R Z1142 u94 94),Z3855,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z1868 u116 116),Z2482⟩⟩,⟨⟨⟨Z151,Z2747,Z151,Z151⟩,⟨Z676,Z3445,Z676,Z676⟩,(R u25 Z1342 25),Z2025⟩,⟨⟨Z258,(R (R Z2889 u116 116) u118 118),Z258,Z258⟩,⟨(R Z907 u17 17),Z3598,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u32 Z1511 32),(R u41 Z2185 41)⟩,⟨⟨Z336,(R Z3127 u57 57),Z336,Z336⟩,⟨Z1036,Z3757,Z1036,Z1036⟩,Z1765,Z2386⟩,⟨⟨Z531,Z3304,Z531,Z531⟩,⟨(R Z1171 u24 24),Z3878,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1900,(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2600,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z573,Z3335,Z573,Z573⟩,⟨Z1199,Z3915,Z1199,Z1199⟩,Z1955⟩,⟨⟨Z180,Z2801,Z180,Z180⟩,⟨Z739,Z3496,Z739,Z739⟩,(R u89 Z1383 89),Z2072⟩,⟨⟨Z283,Z2991,Z283,Z283⟩,⟨Z945,Z3651,Z945,Z945⟩,(R u32 Z1563 32),Z2241⟩,⟨⟨(R u80 Z381 80),Z3185,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1076,Z3800,Z1076,Z1076⟩,(R Z1815 u97 97),Z2415⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2652 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u80 Z603 80),Z3384,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u25 Z1256 25),Z1993⟩,⟨⟨(R u1 Z199 1),Z2823,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z756 80),Z3527,(R u80 Z756 80),(R u80 Z756 80)⟩,(R u124 Z1436 124),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z299,Z3043,Z299,Z299⟩,⟨Z981,Z3679,Z981,Z981⟩,(R Z1602 u96 96),(R u124 Z2268 124)⟩,⟨⟨Z472,(R Z3235 u64 64),Z472,Z472⟩,⟨Z1114,Z3830,Z1114,Z1114⟩,(R Z1843 u40 40),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2724 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z640 u9 9),Z3424,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1296 25),Z2010⟩,⟨⟨(R u65 Z233 65),(R (R Z2861 u40 40) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u80 Z827 80) u96 96),Z3561,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,(R u89 Z1485 89),(R u105 Z2152 105)⟩,⟨⟨Z319,(R u124 (R Z3103 u116 116) 124),Z319,Z319⟩,⟨Z1013,Z3719,Z1013,Z1013⟩,Z1750,Z2372⟩,⟨⟨(R Z506 u73 73),Z3260,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3865,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1873,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z155,Z2751,Z155,Z155⟩,⟨(R Z692 u16 16),Z3451,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1352 25),Z2029⟩,⟨⟨Z262,Z2946,Z262,Z262⟩,⟨Z922,Z3614,Z922,Z922⟩,(R u32 Z1515 32),(R u105 Z2198 105)⟩,⟨⟨Z343,Z3135,Z343,Z343⟩,⟨(R Z1040 u116 116),Z3761,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1773,Z2390⟩,⟨⟨Z544,Z3318,Z544,Z544⟩,⟨Z1175,Z3882,Z1175,Z1175⟩,(R (R Z1918 u97 97) u109 109),Z2548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p698907 ok698907)
