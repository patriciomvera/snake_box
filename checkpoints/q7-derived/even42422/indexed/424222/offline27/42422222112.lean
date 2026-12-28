import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700452 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 32409245391) (lf 3589) (lf 3589)) (node (lf 24870465161) (lf 200999) (lf 24870465161) (lf 24870465161)) (lf 24878338713) (lf 64859847)) (node (node (lf 20573393543) (lf 17075642412214) (lf 20573393543) (lf 20573393543)) (node (lf 12758824471) (lf 216399) (lf 12758824471) (lf 12758824471)) (lf 17062196783) (lf 16801642013)) (node (node (lf 23257750155) (lf 17077952063) (lf 23257750155) (lf 23257750155)) (node (lf 12667110115464) (lf 214393) (lf 12667110115464) (lf 12667110115464)) (lf 11546531175368712) (lf 8952253661162702)) (node (node (lf 76309) (lf 215971) (lf 76309) (lf 76309)) (lf 28213) (lf 7825252091006094) (lf 16267923017))) (node (node (node (lf 18098693) (lf 8953285932850350) (lf 18098693) (lf 18098693)) (node (lf 12229295643) (lf 202035) (lf 12229295643) (lf 12229295643)) (lf 50166459) (lf 16265818697)) (node (node (lf 5921439234722948) (lf 33485089465) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 29980704411) (lf 218459) (lf 29980704411) (lf 29980704411)) (lf 16546361) (lf 30257031885)) (node (node (lf 73231) (lf 9024756338244798) (lf 73231) (lf 73231)) (node (lf 16105367230090) (lf 217469) (lf 16105367230090) (lf 16105367230090)) (lf 10623424011) (lf 34553052889)) (node (node (lf 24333593221) (lf 206093) (lf 24333593221) (lf 24333593221)) (lf 49640117) (lf 30253879953) (lf 32298571))) (node (node (node (lf 10228231) (lf 13096848483985460) (lf 10228231) (lf 10228231)) (node (lf 15005851399818) (lf 211265) (lf 15005851399818) (lf 15005851399818)) (lf 16017965) (lf 33479307977)) (node (node (lf 4794436536768141323) (lf 16809506363) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 23264053893) (lf 219493) (lf 23264053893) (lf 23264053893)) (lf 15696548434117) (lf 13044069967)) (node (node (lf 23526186635) (lf 33880689) (lf 23526186635) (lf 23526186635)) (node (lf 16539175) (lf 89134) (lf 16539175) (lf 16539175)) (lf 22827234530372) (lf 118501)) (node (node (lf 11685080583) (lf 202007) (lf 11685080583) (lf 11685080583)) (lf 16543255) (lf 24422933) (lf 66446053))) (node (node (node (lf 6977933276680327) (lf 16271593015) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5119330265992800268) (lf 211273) (lf 5119330265992800268) (lf 5119330265992800268)) (lf 34006719133) (lf 58571483)) (node (node (lf 10346568203) (lf 13378874296035420) (lf 10346568203) (lf 10346568203)) (node (lf 31048683143) (lf 216433) (lf 31048683143) (lf 31048683143)) (lf 31058660999) (lf 30257559247)) (node (node (lf 7258857692533894) (lf 17695063011552) (lf 7258857692533894) (lf 7258857692533894)) (lf 16380782791822) (lf 14923112011) (lf 31248999)) (node (node (lf 14730437144198) (lf 212253) (lf 14730437144198) (lf 14730437144198)) (lf 94777) (lf 110167) (lf 17075330663)))) (node (node (node (node (lf 69253) (lf 32409243311) (lf 69253) (lf 69253)) (node (lf 14863981684872) (lf 220457) (lf 14863981684872) (lf 14863981684872)) (lf 33468803753) (lf 13042495049)) (node (node (lf 27017941639) (lf 16271600185) (lf 27017941639) (lf 27017941639)) (node (lf 12758822415) (lf 200019) (lf 12758822415) (lf 12758822415)) (lf 25684696735) (lf 16802691661)) (node (node (lf 23257750149) (lf 6886012574028586078) (lf 23257750149) (lf 23257750149)) (node (lf 7931189803) (lf 221561) (lf 7931189803) (lf 7931189803)) (lf 27030030985) (lf 8952253660109982)) (node (node (lf 11415071237) (lf 222127) (lf 11415071237) (lf 11415071237)) (lf 93877) (lf 8389164117101710) (lf 16267921993))) (node (node (node (lf 43324037) (lf 67494639) (lf 43324037) (lf 43324037)) (node (lf 9928185474463242) (lf 220469) (lf 9928185474463242) (lf 9928185474463242)) (lf 50165403) (lf 30255984329)) (node (node (lf 7048439728771718) (lf 17625670871256) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 15281266963606) (lf 215393) (lf 15281266963606) (lf 15281266963606)) (lf 66105) (lf 34016180893)) (node (node (lf 10607664647) (lf 17347443321) (lf 10607664647) (lf 10607664647)) (node (lf 10559440846080012) (lf 211867) (lf 10559440846080012) (lf 10559440846080012)) (lf 11618139153929738) (lf 34553051857)) (node (node (lf 28635904661) (lf 213265) (lf 28635904661) (lf 28635904661)) (lf 49638053) (lf 7895689420968080) (lf 128747))) (node (node (node (lf 10235399) (lf 34022484661) (lf 10235399) (lf 10235399)) (node (lf 8194897429) (lf 219457) (lf 8194897429) (lf 8194897429)) (lf 32799277) (lf 8741146622273736)) (node (node (lf 53287563) (lf 13308230401307706) (lf 53287563) (lf 53287563)) (node (lf 30781295237) (lf 201065) (lf 30781295237) (lf 30781295237)) (lf 11697689159) (lf 17071128151)) (node (node (lf 27821153927) (lf 33874529) (lf 27821153927) (lf 27821153927)) (node (lf 14914706983) (lf 114784) (lf 14914706983) (lf 14914706983)) (lf 11687544079550476) (lf 117349)) (node (node (lf 9787172569755142) (lf 213273) (lf 9787172569755142) (lf 9787172569755142)) (lf 5588619561984085014) (lf 6128983214411515924) (lf 66445997))) (node (node (node (lf 9804452359) (lf 17076891191) (lf 9804452359) (lf 9804452359)) (node (lf 29703353997) (lf 221513) (lf 29703353997) (lf 29703353997)) (lf 17342722562204) (lf 58570443)) (node (node (lf 10342375949) (lf 13378874294450236) (lf 10342375949) (lf 10342375949)) (node (lf 15829952974470) (lf 199029) (lf 15829952974470) (lf 15829952974470)) (lf 102985) (lf 34284617431)) (node (node (lf 4464141) (lf 199555) (lf 4464141) (lf 4464141)) (lf 12341777) (lf 14918913551) (lf 31247943)) (node (node (lf 11951943189) (lf 220445) (lf 11951943189) (lf 11951943189)) (lf 7664849433) (lf 24948247) (lf 15195741743)))) (node (node (node (node (lf 68101) (lf 34288293583) (lf 68101) (lf 68101)) (node (lf 14868143220872) (lf 208171) (lf 14868143220872) (lf 14868143220872)) (lf 95803) (lf 11968221721)) (node (node (lf 27015844485) (lf 16271069753) (lf 27015844485) (lf 27015844485)) (node (lf 10069194215795726) (lf 209235) (lf 10069194215795726) (lf 10069194215795726)) (lf 34275684015) (lf 12504570397)) (node (node (lf 27560059533) (lf 6886012573489609790) (lf 27560059533) (lf 27560059533)) (node (lf 10492234943190538) (lf 203131) (lf 10492234943190538) (lf 10492234943190538)) (lf 7614145052117128) (lf 24202299619416)) (node (node (lf 9714463873706500) (lf 214279) (lf 9714463873706500) (lf 9714463873706500)) (lf 92725) (lf 32405562063) (lf 16270021161))) (node (node (node (lf 51714693) (lf 34423037136) (lf 51714693) (lf 51714693)) (node (lf 25139951243) (lf 201017) (lf 25139951243) (lf 25139951243)) (lf 65894043) (lf 29181711001)) (node (node (lf 7084555) (lf 17625670856888) (lf 7084555) (lf 7084555)) (node (lf 84517) (lf 221537) (lf 84517) (lf 84517)) (lf 13576213061) (lf 34015124125)) (node (node (lf 10611334667) (lf 33881721) (lf 10611334667) (lf 10611334667)) (node (lf 25412589197) (lf 219519) (lf 25412589197) (lf 25412589197)) (lf 16109671127243) (lf 17622443342040)) (node (node (lf 77335) (lf 198933) (lf 77335) (lf 77335)) (lf 64318117) (lf 45389229140) (lf 62772939))) (node (node (node (lf 39654023) (lf 17350658468020) (lf 39654023) (lf 39654023)) (node (lf 12498254363) (lf 202053) (lf 12498254363) (lf 12498254363)) (lf 16793229853) (lf 112219)) (node (node (lf 44906123) (lf 34291971771) (lf 44906123) (lf 44906123)) (node (lf 10347922430381574) (lf 219499) (lf 10347922430381574) (lf 10347922430381574)) (lf 11477126249221638) (lf 17071128095)) (node (node (lf 23529856651) (lf 34560930545) (lf 23529856651) (lf 23529856651)) (node (lf 32123999911) (lf 130174) (lf 32123999911) (lf 32123999911)) (lf 29717011141) (lf 12533621908080676)) (node (node (lf 28898570903) (lf 220441) (lf 28898570903) (lf 28898570903)) (lf 64844471) (lf 56994453) (lf 66427565))) (node (node (node (lf 5509485061) (lf 34290921175) (lf 5509485061) (lf 5509485061)) (node (lf 15139397511308) (lf 211277) (lf 15139397511308) (lf 15139397511308)) (lf 33324603) (lf 65910427)) (node (node (lf 10346568197) (lf 34022996669) (lf 10346568197) (lf 10346568197)) (node (lf 27546121) (lf 209269) (lf 27546121) (lf 27546121)) (lf 14116229703) (lf 34284617375)) (node (node (lf 19499129481) (lf 203659) (lf 19499129481) (lf 19499129481)) (lf 23081) (lf 11759150042745870) (lf 62770887)) (node (node (lf 11960332821) (lf 217375) (lf 11960332821) (lf 11960332821)) (lf 31748661) (lf 6165082517614136342) (lf 17074802255)))) (node (node (node (node (lf 18092549) (lf 34288291503) (lf 18092549) (lf 18092549)) (node (lf 12221954587) (lf 201009) (lf 12221954587) (lf 12221954587)) (lf 32276027) (lf 13042493977)) (node (node (lf 22722978441) (lf 6777925770117427256) (lf 22722978441) (lf 22722978441)) (node (lf 21381328527) (lf 221527) (lf 21381328527) (lf 21381328527)) (lf 17480431529134) (lf 30257034909)) (node (node (lf 7188351508878468) (lf 34290384575) (lf 7188351508878468) (lf 7188351508878468)) (node (lf 31587130027) (lf 211325) (lf 31587130027) (lf 31587130027)) (lf 14871377053832) (lf 24206461155416)) (node (node (lf 9716666119236100) (lf 216331) (lf 9716666119236100) (lf 9716666119236100)) (lf 16017941) (lf 32405562061) (lf 6489412817325690920))) (node (node (node (lf 6907426824589445) (lf 16808995381) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 29435442827) (lf 201023) (lf 29435442827) (lf 29435442827)) (lf 16021021) (lf 30255983257)) (node (node (lf 19668491) (lf 17078482523) (lf 19668491) (lf 19668491)) (node (lf 10280714513697284) (lf 207203) (lf 10280714513697284) (lf 10280714513697284)) (lf 27567426181) (lf 8881884648544412)) (node (node (lf 10615537167) (lf 17346916977) (lf 10615537167) (lf 10615537167)) (node (lf 49633957) (lf 79900) (lf 49633957) (lf 49633957)) (lf 12502472261) (lf 52837)) (node (node (lf 7388540423) (lf 206101) (lf 7388540423) (lf 7388540423)) (lf 16544311) (lf 57257172) (lf 63297229))) (node (node (node (lf 43851399) (lf 17077431911) (lf 43851399) (lf 43851399)) (node (lf 9996488740972556) (lf 201031) (lf 9996488740972556) (lf 9996488740972556)) (lf 34006726301) (lf 32290379)) (node (node (lf 72205) (lf 129661) (lf 72205) (lf 72205)) (node (lf 24607806119) (lf 205711) (lf 24607806119) (lf 24607806119)) (lf 27835862663) (lf 17070599759)) (node (node (lf 27824823943) (lf 34560406241) (lf 27824823943) (lf 27824823943)) (lf 13080233331854) (lf 106063) (lf 64342693)) (node (node (lf 24603602567) (lf 205083) (lf 24603602567) (lf 24603602567)) (lf 48058007) (lf 64334533) (lf 17349580265644))) (node (node (node (lf 9808650761) (lf 33485074103) (lf 9808650761) (lf 9808650761)) (node (lf 15143559047308) (lf 221517) (lf 15143559047308) (lf 15143559047308)) (lf 16539167) (lf 16802691675)) (node (node (lf 4830535838627795972) (lf 9024618900863164) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 24874666633) (lf 207223) (lf 24874666633) (lf 24874666633)) (lf 11964549641) (lf 34284089039)) (node (node (lf 14313150027912) (lf 207763) (lf 14313150027912) (lf 14313150027912)) (lf 21009) (lf 32132931275) (lf 60657319)) (node (node (lf 9857679021583368) (lf 202021) (lf 9857679021583368) (lf 9857679021583368)) (lf 14963225) (lf 56995479) (lf 6597710796861000750))))) (node (node (node (node (node (lf 5637) (lf 32409245359) (lf 5637) (lf 5637)) (node (lf 29165432457) (lf 204071) (lf 29165432457) (lf 29165432457)) (lf 33468804777) (lf 56462999)) (node (node (lf 22720877191) (lf 17487959272630) (lf 22720877191) (lf 22720877191)) (node (lf 8463857167) (lf 218447) (lf 8463857167) (lf 8463857167)) (lf 17062194719) (lf 13043542605)) (node (node (lf 27552717451) (lf 17077943871) (lf 27552717451) (lf 27552717451)) (node (lf 24740449416) (lf 215971) (lf 24740449416) (lf 24740449416)) (lf 11547630686996488) (lf 7896653106879646)) (node (node (lf 3898878469) (lf 216325) (lf 3898878469) (lf 3898878469)) (lf 30261) (lf 8388202044427406) (lf 14119899689))) (node (node (node (lf 4686138626356023301) (lf 123505) (lf 4686138626356023301) (lf 4686138626356023301)) (node (lf 9925982692587018) (lf 205107) (lf 9925982692587018) (lf 9925982692587018)) (lf 49641115) (lf 13042487833)) (node (node (lf 7047339141565572) (lf 34559356601) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 29980704407) (lf 207763) (lf 29980704407) (lf 29980704407)) (lf 32317) (lf 34016180949)) (node (node (lf 4165213707) (lf 9024755801373886) (lf 4165213707) (lf 4165213707)) (node (lf 16105367754378) (lf 219517) (lf 16105367754378) (lf 16105367754378)) (lf 14385191499) (lf 34553052881)) (node (node (lf 28635902613) (lf 203023) (lf 28635902613) (lf 28635902613)) (lf 48589477) (lf 32401363601) (lf 28087851))) (node (node (node (lf 18616839) (lf 13097123361892404) (lf 18616839) (lf 18616839)) (node (lf 15005851924106) (lf 213313) (lf 15005851924106) (lf 15005851924106)) (lf 16017949) (lf 30255977113)) (node (node (lf 37558923) (lf 17077950043) (lf 37558923) (lf 37558923)) (node (lf 30781297317) (lf 210279) (lf 30781297317) (lf 30781297317)) (lf 15695473642116) (lf 17071128155)) (node (node (lf 27821153931) (lf 33880673) (lf 27821153931) (lf 27821153931)) (node (lf 16539151) (lf 102472) (lf 16539151) (lf 16539151)) (lf 11687544079550476) (lf 120549)) (node (node (lf 11691376151) (lf 205079) (lf 11691376151) (lf 11691376151)) (lf 31227447) (lf 30714437) (lf 63294157))) (node (node (node (lf 70153) (lf 16271584823) (lf 70153) (lf 70153)) (node (lf 9998691925764108) (lf 213321) (lf 9998691925764108) (lf 9998691925764108)) (lf 17342724139180) (lf 58046155)) (node (node (lf 3896777221) (lf 13378874296035388) (lf 3896777221) (lf 3896777221)) (node (lf 31052357287) (lf 218023) (lf 31052357287) (lf 31052357287)) (lf 14733669404294) (lf 34284617435)) (node (node (lf 7259957204161670) (lf 17695063007456) (lf 7259957204161670) (lf 7259957204161670)) (lf 24109) (lf 12771431951) (lf 27577927)) (node (node (lf 78361) (lf 215325) (lf 78361) (lf 78361)) (lf 14970409) (lf 24949335) (lf 15195754063)))) (node (node (node (node (lf 71301) (lf 34288819919) (lf 71301) (lf 71301)) (node (lf 14868143221908) (lf 203051) (lf 14868143221908) (lf 14868143221908)) (lf 33468803737) (lf 16265818711)) (node (node (lf 27022135943) (lf 16271594041) (lf 27022135943) (lf 27022135943)) (node (lf 12767215127) (lf 202067) (lf 12767215127) (lf 12767215127)) (lf 34275686063) (lf 13043538461)) (node (node (lf 27552717445) (lf 6886012574028586046) (lf 27552717445) (lf 27552717445)) (node (lf 7930664459) (lf 198011) (lf 7930664459) (lf 7930664459)) (lf 29178039945) (lf 8952184269544606)) (node (node (lf 11422413333) (lf 210183) (lf 11422413333) (lf 11422413333)) (lf 95925) (lf 28105874065) (lf 16267921961))) (node (node (node (lf 51712645) (lf 63299281) (lf 51712645) (lf 51712645)) (node (lf 21381854859) (lf 210231) (lf 21381854859) (lf 21381854859)) (lf 65896123) (lf 33479307991)) (node (node (lf 7048439728771716) (lf 17625670871224) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 15281266963598) (lf 217441) (lf 15281266963598) (lf 15281266963598)) (lf 22007428708408) (lf 34015128269)) (node (node (lf 6316368399) (lf 17347443313) (lf 6316368399) (lf 6316368399)) (node (lf 25412589221) (lf 213375) (lf 25412589221) (lf 25412589221)) (lf 31598681803) (lf 34553049809)) (node (node (lf 14592729231509) (lf 215313) (lf 14592729231509) (lf 14592729231509)) (lf 49638037) (lf 44629) (lf 120523))) (node (node (node (lf 18624007) (lf 33484556981) (lf 18624007) (lf 18624007)) (node (lf 12489864725) (lf 220481) (lf 12489864725) (lf 12489864725)) (lf 32799261) (lf 7896240252620952)) (node (node (lf 40705675) (lf 13308367840261178) (lf 40705675) (lf 40705675)) (node (lf 15692244011652) (lf 210283) (lf 15692244011652) (lf 15692244011652)) (lf 13845172807) (lf 13044067871)) (node (node (lf 23529857679) (lf 34560932601) (lf 23529857679) (lf 23529857679)) (node (lf 5444222897720151054) (lf 122992) (lf 5444222897720151054) (lf 5444222897720151054)) (lf 22827234527244) (lf 30724709)) (node (node (lf 9787172571328006) (lf 214297) (lf 9787172571328006) (lf 9787172571328006)) (lf 50164407) (lf 58045141) (lf 63281837))) (node (node (node (lf 9808646663) (lf 13167217497123894) (lf 9808646663) (lf 9808646663)) (node (lf 29711743643) (lf 203083) (lf 29711743643) (lf 29711743643)) (lf 97855) (lf 65912539)) (node (node (lf 10346570253) (lf 66451189) (lf 10346570253) (lf 10346570253)) (node (lf 86569) (lf 202101) (lf 86569) (lf 86569)) (lf 11964550725) (lf 30257557151)) (node (node (lf 4464137) (lf 199939) (lf 4464137) (lf 4464137)) (lf 29646377) (lf 14923111951) (lf 27037223)) (node (node (lf 7656975881) (lf 210207) (lf 7656975881) (lf 7656975881)) (lf 16255315481) (lf 31239751) (lf 17074804303)))) (node (node (node (node (lf 3412485) (lf 34288293551) (lf 3412485) (lf 3412485)) (node (lf 79387) (lf 212269) (lf 79387) (lf 79387)) (lf 16021019) (lf 16263720473)) (node (node (lf 22722974341) (lf 16271061561) (lf 22722974341) (lf 22722974341)) (node (lf 10069198377858070) (lf 212309) (lf 10069198377858070) (lf 10069198377858070)) (lf 34275683999) (lf 16801638941)) (node (node (lf 23260895877) (lf 34560929471) (lf 23260895877) (lf 23260895877)) (node (lf 10492234943714826) (lf 205179) (lf 10492234943714826) (lf 10492234943714826)) (lf 14320680929416) (lf 12393708112099416)) (node (node (lf 9716662896962052) (lf 216327) (lf 9716662896962052) (lf 9716662896962052)) (lf 16020021) (lf 30253883025) (lf 16267907625))) (node (node (node (lf 43330181) (lf 125557) (lf 43330181) (lf 43330181)) (node (lf 29434918539) (lf 210235) (lf 29434918539) (lf 29434918539)) (lf 8809175004828826) (lf 33477209753)) (node (node (lf 11278859) (lf 17625670332600) (lf 11278859) (lf 11278859)) (node (lf 13569905189) (lf 197987) (lf 13569905189) (lf 13569905189)) (lf 10353936901) (lf 8881884648548556)) (node (node (lf 10615528971) (lf 17347437153) (lf 10615528971) (lf 10615528971)) (node (lf 49633963) (lf 221567) (lf 49633963) (lf 49633963)) (lf 16109670602378) (lf 17622443342032)) (node (node (lf 4167314951) (lf 199957) (lf 4167314951) (lf 4167314951)) (lf 64318101) (lf 110293) (lf 65918635))) (node (node (node (lf 43848327) (lf 17075373451444) (lf 43848327) (lf 43848327)) (node (lf 8194894349) (lf 204101) (lf 8194894349) (lf 8194894349)) (lf 5696916990821685276) (lf 32291419)) (node (node (lf 53294731) (lf 34291431099) (lf 53294731) (lf 53294731)) (node (lf 10351222040580135) (lf 197999) (lf 10351222040580135) (lf 10351222040580135)) (lf 11477126250794502) (lf 17070601807)) (node (node (lf 27824823947) (lf 34560930529) (lf 27824823947) (lf 27824823947)) (lf 25681546895) (lf 58041037) (lf 125669)) (node (node (lf 24602029703) (lf 197915) (lf 24602029703) (lf 24602029703)) (lf 50163367) (lf 58043077) (lf 17349581850828))) (node (node (node (lf 9804452357) (lf 34290921143) (lf 9804452357) (lf 9804452357)) (node (lf 15143559050388) (lf 212301) (lf 15143559050388) (lf 15143559050388)) (lf 16543279) (lf 8811378331456666)) (node (node (lf 10346576397) (lf 34560391869) (lf 10346576397) (lf 10346576397)) (node (lf 5335924987307509768) (lf 201079) (lf 5335924987307509768) (lf 5335924987307509768)) (lf 11964550665) (lf 34284091087)) (node (node (lf 28089589389) (lf 204035) (lf 28089589389) (lf 28089589389)) (lf 29645353) (lf 11759152057324558) (lf 62770855)) (node (node (lf 9855475836790792) (lf 218399) (lf 9855475836790792) (lf 9855475836790792)) (lf 7664325145) (lf 58569431) (lf 17074802223)))) (node (node (node (node (lf 5511685) (lf 32138698415) (lf 5511685) (lf 5511685)) (node (lf 12221429259) (lf 204081) (lf 12221429259) (lf 12221429259)) (lf 15488539) (lf 16263719497)) (node (node (lf 27017945737) (lf 6777925770114281528) (lf 27017945737) (lf 27017945737)) (node (lf 29972313751) (lf 210267) (lf 29972313751) (lf 29972313751)) (lf 17480431529118) (lf 34015131341)) (node (node (lf 7189452631906954) (lf 9024756340350174) (lf 7189452631906954) (lf 7189452631906954)) (node (lf 25144153739) (lf 212349) (lf 25144153739) (lf 25144153739)) (lf 104011) (lf 30257560273)) (node (node (lf 21112367749) (lf 198925) (lf 21112367749) (lf 21112367749)) (lf 30702133) (lf 30253882001) (lf 120427))) (node (node (node (lf 69127) (lf 16271067701) (lf 69127) (lf 69127)) (node (lf 29442784923) (lf 203071) (lf 29442784923) (lf 29442784923)) (lf 32799291) (lf 33477208777)) (node (node (lf 11286027) (lf 17078482491) (lf 11286027) (lf 11286027)) (node (lf 10280715587439108) (lf 209251) (lf 10280715587439108) (lf 10280715587439108)) (lf 30791799493) (lf 8881678085888156)) (node (node (lf 4865508142411944966) (lf 17346916961) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 45435533) (lf 80926) (lf 45435533) (lf 45435533)) (lf 10354461197) (lf 54885)) (node (node (lf 11683507719) (lf 208149) (lf 11683507719) (lf 11683507719)) (lf 14970391) (lf 109141) (lf 63297197))) (node (node (node (lf 52240007) (lf 17077431895) (lf 52240007) (lf 52240007)) (node (lf 9998687764228108) (lf 204103) (lf 9998687764228108) (lf 9998687764228108)) (lf 25414687389) (lf 23893531)) (node (node (lf 10339228171) (lf 16809519677) (lf 10339228171) (lf 10339228171)) (node (lf 23532490375) (lf 211313) (lf 23532490375) (lf 23532490375)) (lf 28909604487) (lf 12773531167)) (node (node (lf 27829018247) (lf 34560402145) (lf 27829018247) (lf 27829018247)) (lf 16380782793894) (lf 12771432007) (lf 60132005)) (node (node (lf 28898569863) (lf 206107) (lf 28898569863) (lf 28898569863)) (lf 64843431) (lf 55937685) (lf 122479))) (node (node (node (lf 9808654857) (lf 34290388695) (lf 9808654857) (lf 9808654857)) (node (lf 81439) (lf 210255) (lf 81439) (lf 81439)) (lf 33324591) (lf 13043545629)) (node (node (lf 4830535840238408708) (lf 130687) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 12667110115464) (lf 209271) (lf 12667110115464) (lf 12667110115464)) (lf 14112033289) (lf 29987020447)) (node (node (lf 27955371148) (lf 208131) (lf 27955371148) (lf 27955371148)) (lf 57897) (lf 29984919183) (lf 16936995753126)) (node (node (lf 9857679021582344) (lf 204069) (lf 9857679021582344) (lf 9857679021582344)) (lf 31748649) (lf 58568391) (lf 6597218146260130862))))) (node (node (node (node (node (lf 5639) (lf 34288819943) (lf 5639) (lf 5639)) (node (lf 24870464137) (lf 207143) (lf 24870464137) (lf 24870464137)) (lf 33468804761) (lf 64859799)) (node (node (lf 27015844487) (lf 127609) (lf 27015844487) (lf 27015844487)) (node (lf 12767215131) (lf 221519) (lf 12767215131) (lf 12767215131)) (lf 17062190623) (lf 16802691669)) (node (node (lf 23260895883) (lf 17076903519) (lf 23260895883) (lf 23260895883)) (node (lf 24740448392) (lf 217465) (lf 24740448392) (lf 24740448392)) (lf 11547632701049864) (lf 8952253661162654)) (node (node (lf 7121154581) (lf 218023) (lf 7121154581) (lf 7121154581)) (lf 30263) (lf 8389164252632206) (lf 16270021221))) (node (node (node (lf 37032581) (lf 29679209) (lf 37032581) (lf 37032581)) (node (lf 9928181715842570) (lf 207155) (lf 9928181715842570) (lf 9928181715842570)) (lf 65895099) (lf 16265818649)) (node (node (lf 7048438653193348) (lf 33485075129) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 13078081645710) (lf 211297) (lf 13078081645710) (lf 13078081645710)) (lf 32313) (lf 30257031837)) (node (node (lf 10607664651) (lf 8989227831901374) (lf 10607664651) (lf 10607664651)) (node (lf 88621) (lf 221565) (lf 88621) (lf 88621)) (lf 12234036747) (lf 30257033937)) (node (node (lf 24334641797) (lf 206095) (lf 24334641797) (lf 24334641797)) (lf 48589461) (lf 32405562001) (lf 12745141264356394))) (node (node (node (lf 6036999) (lf 34022484709) (lf 6036999) (lf 6036999)) (node (lf 80413) (lf 215361) (lf 80413) (lf 80413)) (lf 32799285) (lf 33479307929)) (node (node (lf 40704651) (lf 17077950011) (lf 40704651) (lf 40704651)) (node (lf 24337795717) (lf 221543) (lf 24337795717) (lf 24337795717)) (lf 15696548432516) (lf 13044069919)) (node (node (lf 21378702983) (lf 33878641) (lf 21378702983) (lf 21378702983)) (node (lf 29130287) (lf 104524) (lf 29130287) (lf 29130287)) (lf 22825220474892) (lf 120551)) (node (node (lf 11691372039) (lf 206103) (lf 11691372039) (lf 11691372039)) (lf 14437911) (lf 22317589) (lf 63294125))) (node (node (node (lf 3359904263) (lf 17076899415) (lf 3359904263) (lf 3359904263)) (node (lf 21112892045) (lf 214345) (lf 21112892045) (lf 21112892045)) (lf 17342724139164) (lf 65911515)) (node (node (lf 10339228165) (lf 6849983639570135100) (lf 10339228165) (lf 10339228165)) (node (lf 31050256007) (lf 219505) (lf 31050256007) (lf 31050256007)) (lf 15834254773894) (lf 30257559199)) (node (node (lf 7259959083209862) (lf 17694793523424) (lf 7259959083209862) (lf 7259959083209862)) (lf 12343825) (lf 14918915599) (lf 27577895)) (node (node (lf 3361483273) (lf 217373) (lf 3361483273) (lf 3361483273)) (lf 14970393) (lf 31240791) (lf 17075330639)))) (node (node (node (node (lf 71303) (lf 34288819887) (lf 71303) (lf 71303)) (node (lf 7612489329617032) (lf 204075) (lf 7612489329617032) (lf 7612489329617032)) (lf 33468797593) (lf 13042495001)) (node (node (lf 20573393541) (lf 16271585849) (lf 20573393541) (lf 20573393541)) (node (lf 12767215119) (lf 205139) (lf 12767215119) (lf 12767215119)) (lf 34275686047) (lf 16802691613)) (node (node (lf 23260897933) (lf 6886012574028577854) (lf 23260897933) (lf 23260897933)) (node (lf 10488934797694474) (lf 199555) (lf 10488934797694474) (lf 10488934797694474)) (lf 29180138121) (lf 115297)) (node (node (lf 7121152517) (lf 211867) (lf 7121152517) (lf 7121152517)) (lf 95927) (lf 32401366729) (lf 14119375401))) (node (node (node (lf 39131781) (lf 34557255377) (lf 39131781) (lf 39131781)) (node (lf 25140476571) (lf 214327) (lf 25140476571) (lf 25140476571)) (lf 49108635) (lf 30255984281)) (node (node (lf 71179) (lf 9024343486083256) (lf 71179) (lf 71179)) (node (lf 15281266961550) (lf 218465) (lf 15281266961550) (lf 15281266961550)) (lf 100933) (lf 29718059677)) (node (node (lf 10611335695) (lf 17347443297) (lf 10611335695) (lf 10611335695)) (node (lf 23264578189) (lf 215423) (lf 23264578189) (lf 23264578189)) (lf 29448050315) (lf 9022690991124688)) (node (node (lf 14592728181380) (lf 216337) (lf 14592728181380) (lf 14592728181380)) (lf 64322229) (lf 46677) (lf 120491))) (node (node (node (lf 4722237929827078151) (lf 33484548789) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 8194897421) (lf 222127) (lf 8194897421) (lf 8194897421)) (lf 8201198109) (lf 8741146622273688)) (node (node (lf 44899979) (lf 34291971819) (lf 44899979) (lf 44899979)) (node (lf 15692245060228) (lf 212331) (lf 15692245060228) (lf 15692245060228)) (lf 10622373383) (lf 17071128143)) (node (node (lf 27824824975) (lf 34560932593) (lf 27824824975) (lf 27824824975)) (node (lf 25681548967) (lf 127096) (lf 25681548967) (lf 25681548967)) (lf 54893259) (lf 27576901)) (node (node (lf 21380804231) (lf 217369) (lf 21380804231) (lf 21380804231)) (lf 48590503) (lf 56994501) (lf 66439853))) (node (node (node (lf 3359904261) (lf 13167629813984310) (lf 3359904261) (lf 3359904261)) (node (lf 25408383629) (lf 206155) (lf 25408383629) (lf 25408383629)) (lf 16545327) (lf 58570395)) (node (node (lf 6047406597) (lf 34023008989) (lf 6047406597) (lf 6047406597)) (node (lf 14963209) (lf 205173) (lf 14963209) (lf 14963209)) (lf 14112034373) (lf 34284617423)) (node (node (lf 4463113) (lf 201607) (lf 4463113) (lf 4463113)) (lf 24081) (lf 11759152057324614) (lf 6453313995429153830)) (node (node (lf 11960332823) (lf 213279) (lf 11960332823) (lf 11960332823)) (lf 14969385) (lf 22842903) (lf 17074804271)))) (node (node (node (node (lf 5509637) (lf 32139746991) (lf 5509637) (lf 5509637)) (node (lf 4168365579) (lf 220463) (lf 4168365579) (lf 4168365579)) (lf 32275003) (lf 13042494025)) (node (node (lf 27017941637) (lf 6777925770117435480) (lf 27017941637) (lf 27017941637)) (node (lf 10069198377858062) (lf 210263) (lf 10069198377858062) (lf 10069198377858062)) (lf 34275679903) (lf 16801634845)) (node (node (lf 27560065677) (lf 34560917183) (lf 27560065677) (lf 27560065677)) (node (lf 25144679083) (lf 207227) (lf 25144679083) (lf 25144679083)) (lf 14870436743304) (lf 24206461156444)) (node (node (lf 9716666119237653) (lf 198921) (lf 9716666119237653) (lf 9716666119237653)) (lf 14969365) (lf 32401366673) (lf 6489413298765219880))) (node (node (node (lf 51718789) (lf 16808995429) (lf 51718789) (lf 51718789)) (node (lf 29442783899) (lf 212283) (lf 29442783899) (lf 29442783899)) (lf 96829) (lf 30255983305)) (node (node (lf 19667467) (lf 128635) (lf 19667467) (lf 19667467)) (node (lf 10277415978813956) (lf 200035) (lf 10277415978813956) (lf 10277415978813956)) (lf 11406619797654020) (lf 7896515667400860)) (node (node (lf 6316367367) (lf 33881713) (lf 6316367367) (lf 6316367367)) (node (lf 45438605) (lf 73744) (lf 45438605) (lf 45438605)) (lf 16109671126666) (lf 17622443339984)) (node (node (lf 7390114327) (lf 202005) (lf 7390114327) (lf 7390114327)) (lf 8597930794895508) (lf 112341) (lf 61707947))) (node (node (node (lf 52236935) (lf 17350251358388) (lf 52236935) (lf 52236935)) (node (lf 12489861645) (lf 206149) (lf 12489861645) (lf 12489861645)) (lf 25416260253) (lf 24426011)) (node (node (lf 53302923) (lf 17351058240698) (lf 53302923) (lf 53302923)) (node (lf 10351220965264902) (lf 201071) (lf 10351220965264902) (lf 10351220965264902)) (lf 28911178439) (lf 12774579743)) (node (node (lf 27829018251) (lf 34560926433) (lf 27829018251) (lf 27829018251)) (lf 32128196263) (lf 53840525) (lf 117445)) (node (node (lf 28896996999) (lf 199963) (lf 28896996999) (lf 28896996999)) (lf 50163351) (lf 64338645) (lf 17349581838508))) (node (node (node (lf 9808646661) (lf 33485082327) (lf 9808646661) (lf 9808646661)) (node (lf 15143559050380) (lf 215373) (lf 15143559050380) (lf 15143559050380)) (lf 16543263) (lf 113245)) (node (node (lf 4829408839209325572) (lf 66448093) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 22726658697) (lf 203659) (lf 22726658697) (lf 22726658697)) (lf 14112034313) (lf 29988069023)) (node (node (lf 28089589385) (lf 205711) (lf 28089589385) (lf 28089589385)) (lf 23057) (lf 11759152057322510) (lf 64868039)) (node (node (lf 9857674860046344) (lf 220447) (lf 9857674860046344) (lf 9857674860046344)) (lf 16255314473) (lf 56995527) (lf 14925209135)))) (node (node (node (node (lf 18094597) (lf 34288279215) (lf 18094597) (lf 18094597)) (node (lf 7926986251) (lf 197939) (lf 7926986251) (lf 7926986251)) (lf 32273947) (lf 11967697433)) (node (node (lf 27022140041) (lf 6777925769845846072) (lf 27022140041) (lf 27022140041)) (node (lf 25677346447) (lf 212315) (lf 25677346447) (lf 25677346447)) (lf 17480431525022) (lf 29719632541)) (node (node (lf 7189452631118980) (lf 9024756340350142) (lf 7189452631118980) (lf 7189452631118980)) (node (lf 31586604683) (lf 213919) (lf 31586604683) (lf 31586604683)) (lf 12234562123) (lf 34553052893)) (node (node (lf 24334643861) (lf 199949) (lf 24334643861) (lf 24334643861)) (lf 30698005) (lf 32401365649) (lf 32300651))) (node (node (node (lf 3936775) (lf 16807938645) (lf 3936775) (lf 3936775)) (node (lf 15002093303434) (lf 205119) (lf 15002093303434) (lf 15002093303434)) (lf 8202770973) (lf 29181186713)) (node (node (lf 19674635) (lf 16809514587) (lf 19674635) (lf 19674635)) (node (lf 10280715588487684) (lf 212325) (lf 10280715588487684) (lf 10280715588487684)) (lf 28641168005) (lf 8881884646971548)) (node (node (lf 4866635141830415366) (lf 33880697) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 12942525941900) (lf 86056) (lf 12942525941900) (lf 12942525941900)) (lf 12502472205) (lf 54887)) (node (node (lf 11691373079) (lf 197911) (lf 11691373079) (lf 11691373079)) (lf 31224375) (lf 23374357) (lf 66442925))) (node (node (node (lf 43855495) (lf 17077431863) (lf 43855495) (lf 43855495)) (node (lf 9998691925767188) (lf 206151) (lf 9998691925767188) (lf 9998691925767188)) (lf 34006723245) (lf 32290331)) (node (node (lf 6047406603) (lf 16809507389) (lf 6047406603) (lf 6047406603)) (node (lf 31050257063) (lf 213361) (lf 31050257063) (lf 31050257063)) (lf 31057088135) (lf 17070599711)) (node (node (lf 27829026447) (lf 34559353569) (lf 27829026447) (lf 27829026447)) (lf 16378768215182) (lf 14918915655) (lf 118375)) (node (node (lf 28904865431) (lf 208155) (lf 28904865431) (lf 28904865431)) (lf 64843415) (lf 64334485) (lf 17075330667))) (node (node (node (lf 4757210232804084740) (lf 34290380471) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 4167839247) (lf 213327) (lf 4167839247) (lf 4167839247)) (lf 33324575) (lf 16801642061)) (node (node (lf 4830535840239196676) (lf 17077956207) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 24740449444) (lf 211321) (lf 24740449444) (lf 24740449444)) (lf 14116229641) (lf 34284088991)) (node (node (lf 27955371144) (lf 209815) (lf 27955371144) (lf 27955371144)) (lf 57873) (lf 32132402831) (lf 16270021223)) (node (node (lf 20574972553) (lf 207141) (lf 20574972553) (lf 20574972553)) (lf 31748633) (lf 64863959) (lf 6597710727469374510))))) (node (node (node (node (node (lf 34630798340) (lf 32409243343) (lf 34630798340) (lf 34630798340)) (node (lf 12664958429320) (lf 208167) (lf 12664958429320) (lf 12664958429320)) (lf 24877814425) (lf 111193)) (node (node (lf 22722974343) (lf 16271600233) (lf 22722974343) (lf 22722974343)) (node (lf 8463855119) (lf 197971) (lf 8463855119) (lf 8463855119)) (lf 5733016294024305694) (lf 13043542557)) (node (node (lf 21110266501) (lf 17076903487) (lf 21110266501) (lf 21110266501)) (node (lf 87595) (lf 219513) (lf 87595) (lf 87595)) (lf 11547632701048840) (lf 8952253661158558)) (node (node (lf 11416121877) (lf 220075) (lf 11416121877) (lf 11416121877)) (lf 41085856820) (lf 8389164252630158) (lf 15194180169))) (node (node (node (lf 39129733) (lf 25305976986728) (lf 39129733) (lf 39129733)) (node (lf 9928185473938954) (lf 208179) (lf 9928185473938954) (lf 9928185473938954)) (lf 50165419) (lf 16263713305)) (node (node (lf 7048439726935172) (lf 34559341241) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 15277104901262) (lf 213345) (lf 15277104901262) (lf 15277104901262)) (lf 31289) (lf 30257027741)) (node (node (lf 4165213703) (lf 131713) (lf 4165213703) (lf 4165213703)) (node (lf 16013837) (lf 210303) (lf 16013837) (lf 16013837)) (lf 11618139153405450) (lf 34553051865)) (node (node (lf 28629609093) (lf 211217) (lf 28629609093) (lf 28629609093)) (lf 64320181) (lf 8459670569720008) (lf 122603))) (node (node (node (lf 18619911) (lf 34022484693) (lf 18619911) (lf 18619911)) (node (lf 3899402765) (lf 217409) (lf 3899402765) (lf 3899402765)) (lf 16013853) (lf 33477202585)) (node (node (lf 44898955) (lf 17077941819) (lf 44898955) (lf 44898955)) (node (lf 30783394469) (lf 199017) (lf 30783394469) (lf 30783394469)) (lf 101959) (lf 13044067919)) (node (node (lf 23526186631) (lf 33878625) (lf 23526186631) (lf 23526186631)) (node (lf 29122063) (lf 105550) (lf 29122063) (lf 29122063)) (lf 22827234530316) (lf 61459684)) (node (node (lf 9784970325274118) (lf 211225) (lf 9784970325274118) (lf 9784970325274118)) (lf 31223319) (lf 30714389) (lf 66446029))) (node (node (node (lf 9802355207) (lf 17076899383) (lf 9802355207) (lf 9802355207)) (node (lf 25408386709) (lf 216393) (lf 25408386709) (lf 25408386709)) (lf 17342724135068) (lf 58046107)) (node (node (lf 6047408653) (lf 13378874296023100) (lf 6047408653) (lf 6047408653)) (node (lf 15829951401606) (lf 221553) (lf 15829951401606) (lf 15829951401606)) (lf 15834256346758) (lf 30257557199)) (node (node (lf 74257) (lf 197891) (lf 74257) (lf 74257)) (lf 24105) (lf 14923112007) (lf 31252071)) (node (node (lf 7656975893) (lf 218397) (lf 7656975893) (lf 7656975893)) (lf 31748663) (lf 23375383) (lf 17075330607)))) (node (node (node (node (lf 36244612) (lf 32409231023) (lf 36244612) (lf 36244612)) (node (lf 14868143221896) (lf 207147) (lf 14868143221896) (lf 14868143221896)) (lf 17067308312728) (lf 16263720521)) (node (node (lf 22720877189) (lf 16271069785) (lf 22720877189) (lf 22720877189)) (node (lf 10066995192540174) (lf 206163) (lf 10066995192540174) (lf 10066995192540174)) (lf 25683648159) (lf 16801638989)) (node (node (lf 27555865229) (lf 6886012574026480702) (lf 27555865229) (lf 27555865229)) (node (lf 10492233332577802) (lf 201607) (lf 10492233332577802) (lf 10492233332577802)) (lf 14871377054916) (lf 12393708112099416)) (node (node (lf 11422415381) (lf 213255) (lf 11422415381) (lf 11422415381)) (lf 48852148) (lf 28105872017) (lf 16270021193))) (node (node (node (lf 43326085) (lf 67494609) (lf 43326085) (lf 43326085)) (node (lf 29435443867) (lf 198969) (lf 29435443867) (lf 29435443867)) (lf 65894059) (lf 33477209801)) (node (node (lf 3938827) (lf 17144231342264) (lf 3938827) (lf 3938827)) (node (lf 7824008685366414) (lf 220075) (lf 7824008685366414) (lf 7824008685366414)) (lf 11428729413) (lf 34015128221)) (node (node (lf 10615529999) (lf 33881725) (lf 10615529999) (lf 10615529999)) (node (lf 45438629) (lf 217471) (lf 45438629) (lf 45438629)) (lf 31595533963) (lf 15491736383696)) (node (node (lf 14592729229956) (lf 220433) (lf 14592729229956) (lf 14592729229956)) (lf 47532693) (lf 46679) (lf 65920747))) (node (node (node (lf 37556871) (lf 17350658476212) (lf 37556871) (lf 37556871)) (node (lf 12489864717) (lf 198981) (lf 12489864717) (lf 12489864717)) (lf 16793233949) (lf 8740665182752920)) (node (node (lf 53288587) (lf 34291971803) (lf 53288587) (lf 53288587)) (node (lf 85543) (lf 216427) (lf 85543) (lf 85543)) (lf 11696115207) (lf 13044063775)) (node (node (lf 27829019279) (lf 34560932577) (lf 27829019279) (lf 27829019279)) (node (lf 23533014671) (lf 129148) (lf 23533014671) (lf 23533014671)) (lf 53843597) (lf 30722629)) (node (node (lf 24603603607) (lf 218393) (lf 24603603607) (lf 24603603607)) (lf 48590487) (lf 64336597) (lf 60136109))) (node (node (node (lf 9802355205) (lf 34290921191) (lf 9802355205) (lf 9802355205)) (node (lf 12940374255756) (lf 209227) (lf 12940374255756) (lf 12940374255756)) (lf 16545311) (lf 57513627)) (node (node (lf 10342373893) (lf 66451165) (lf 10342373893) (lf 10342373893)) (node (lf 27554345) (lf 207221) (lf 27554345) (lf 27554345)) (lf 9816541705) (lf 30257553055)) (node (node (lf 18693983049736) (lf 201987) (lf 18693983049736) (lf 18693983049736)) (lf 57903) (lf 11758050531118094) (lf 64872167)) (node (node (lf 7656974857) (lf 215327) (lf 7656974857) (lf 7656974857)) (lf 14969369) (lf 31239703) (lf 14926257711)))) (node (node (node (node (lf 9703941) (lf 34288291535) (lf 9703941) (lf 9703941)) (node (lf 7926987291) (lf 198961) (lf 7926987291) (lf 7926987291)) (lf 16545307) (lf 16265818709)) (node (node (lf 27022135941) (lf 6777925770117435448) (lf 27022135941) (lf 27022135941)) (node (lf 10069198377856014) (lf 214359) (lf 10069198377856014) (lf 10069198377856014)) (lf 13150432353438) (lf 34016180955)) (node (node (lf 6062451602035844) (lf 34291445471) (lf 6062451602035844) (lf 6062451602035844)) (node (lf 23533541003) (lf 209275) (lf 23533541003) (lf 23533541003)) (lf 14871377054856) (lf 24206461156440)) (node (node (lf 9716666118187524) (lf 215307) (lf 9716666118187524) (lf 9716666118187524)) (lf 30700085) (lf 28105347729) (lf 6489131342348980264))) (node (node (node (lf 51726981) (lf 16808995413) (lf 51726981) (lf 51726981)) (node (lf 25140475531) (lf 198973) (lf 25140475531) (lf 25140475531)) (lf 16021037) (lf 33479307989)) (node (node (lf 7085579) (lf 17078482539) (lf 7085579) (lf 7085579)) (node (lf 10280715588489253) (lf 204131) (lf 10280715588489253) (lf 10280715588489253)) (lf 11406619798702596) (lf 8881884648548508)) (node (node (lf 10611334663) (lf 33881697) (lf 10611334663) (lf 10611334663)) (node (lf 25412586125) (lf 77848) (lf 25412586125) (lf 25412586125)) (lf 105037) (lf 17622442815696)) (node (node (lf 11685081623) (lf 205077) (lf 11685081623) (lf 11685081623)) (lf 93751) (lf 112343) (lf 66446059))) (node (node (node (lf 39657095) (lf 126583) (lf 39657095) (lf 39657095)) (node (lf 12498254357) (lf 209221) (lf 12498254357) (lf 12498254357)) (lf 34006726317) (lf 24950299)) (node (node (lf 7118946179815563) (lf 17488497194170) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10351222040579590) (lf 204143) (lf 10351222040579590) (lf 10351222040579590)) (lf 31058662087) (lf 17070601759)) (node (node (lf 23529856647) (lf 34560406257) (lf 23529856647) (lf 23529856647)) (lf 32123997839) (lf 7754883078391948) (lf 117413)) (node (node (lf 28904862359) (lf 203035) (lf 28904862359) (lf 28904862359)) (lf 64847543) (lf 58043029) (lf 17348774959276))) (node (node (node (lf 9804456457) (lf 33485082295) (lf 9804456457) (lf 9804456457)) (node (lf 7753502233798796) (lf 216397) (lf 7753502233798796) (lf 7753502233798796)) (lf 33324599) (lf 13043545677)) (node (node (lf 4830534739116168196) (lf 34021423805) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 24874667657) (lf 205175) (lf 24874667657) (lf 24874667657)) (lf 14116229701) (lf 34284091039)) (node (node (lf 19498866824) (lf 206083) (lf 19498866824) (lf 19498866824)) (lf 57901) (lf 29985447627) (lf 64868007)) (node (node (lf 9857679021583380) (lf 198949) (lf 9857679021583380) (lf 9857679021583380)) (lf 16255314457) (lf 64860887) (lf 17074789935)))) (node (node (node (node (lf 9710085) (lf 8953355324476622) (lf 9710085) (lf 9710085)) (node (lf 12221953547) (lf 199987) (lf 12221953547) (lf 12221953547)) (lf 5660817894048289818) (lf 16263719449)) (node (node (lf 27022144137) (lf 33485089497) (lf 27022144137) (lf 27022144137)) (node (lf 29972313743) (lf 217435) (lf 29972313743) (lf 29972313743)) (lf 17480430476446) (lf 34015131293)) (node (node (lf 7189452631906948) (lf 9024756340341950) (lf 7189452631906948) (lf 7189452631906948)) (node (lf 25144678027) (lf 215421) (lf 25144678027) (lf 25144678027)) (lf 14382045771) (lf 30257558225)) (node (node (lf 28629611157) (lf 203021) (lf 28629611157) (lf 28629611157)) (lf 5552520258781464596) (lf 32405562057) (lf 29152843))) (node (node (node (lf 6033927) (lf 16807930421) (lf 6033927) (lf 6033927)) (node (lf 15005851924635) (lf 209815) (lf 15005851924635) (lf 15005851924635)) (lf 16793237021) (lf 33477208729)) (node (node (lf 19682827) (lf 16809514555) (lf 19682827) (lf 19682827)) (node (lf 24338846373) (lf 214373) (lf 24338846373) (lf 24338846373)) (lf 30788651653) (lf 114271)) (node (node (lf 21378702987) (lf 17346912865) (lf 21378702987) (lf 21378702987)) (node (lf 89647) (lf 88108) (lf 89647) (lf 89647)) (lf 12502469133) (lf 47540915300)) (node (node (lf 7390113287) (lf 200983) (lf 7390113287) (lf 7390113287)) (lf 16543271) (lf 30718549) (lf 61708973))) (node (node (node (lf 52252295) (lf 16271593047) (lf 52252295) (lf 52252295)) (node (lf 9998691925767180) (lf 209223) (lf 9998691925767180) (lf 9998691925767180)) (lf 34006723229) (lf 6237280849678341146)) (node (node (lf 10342373899) (lf 16807934525) (lf 10342373899) (lf 10342373899)) (node (lf 31052354215) (lf 215409) (lf 31052354215) (lf 31052354215)) (lf 31060762311) (lf 17070595615)) (node (node (lf 6132957785691270) (lf 17695063011568) (lf 6132957785691270) (lf 6132957785691270)) (lf 16380782793870) (lf 10622897679) (lf 29151847)) (node (node (lf 14730435571334) (lf 211229) (lf 14730435571334) (lf 14730435571334)) (lf 8668436978551958) (lf 8600134121523348) (lf 15195756111))) (node (node (node (lf 4758337233296296964) (lf 17488097946806) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8463857175) (lf 215375) (lf 8463857175) (lf 8463857175)) (lf 8471207455) (lf 12506143261)) (node (node (lf 21110266507) (lf 17077956159) (lf 21110266507) (lf 21110266507)) (node (lf 22726396040) (lf 213369) (lf 22726396040) (lf 22726396040)) (lf 11547632701049924) (lf 34284084895)) (node (node (lf 27955370120) (lf 213919) (lf 27955370120) (lf 27955370120)) (lf 10703751881969680) (lf 8389164252632262) (lf 15194181193)) (node (node (lf 29165432469) (lf 208165) (lf 29165432469) (lf 29165432469)) (lf 5624718383880622104) (lf 58568343) (lf 34288819947))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61084f662c8c0e2e58b7232898c620b850a1138e264e9954e4b492fe4d896360c898e31ce91d1631d8c6607c72a1ce895660791d162cc41610880a20f0492f5a4830206c848e59c842613788be5a7928621a84e233a816200d88d6210871e1c888b659f892e1bb969662c8b662db8d6629b81ee4cd933e61d92d24b893a64da83322d6844a13d98e224d58c34a8969962cc48e0c081b259c84261388cea137886a22f969e5a4928623588421c788b659f86ee5a5892e62c84f624d98c2638d2a2637d8d65a657fb32e97f9630c30206c848e59c842613788421c788b659f872259a816200d98c524bc30206c848e59c842613788421c7875a1c888d65a488be5a7928621a84e233a816200d892e2d98b6e3598a6e07b93364cf98764b492e24e9936a0cc8b5a11284f624d98d65a690e2455492f0c081b2123967210984de210871e22d967e1d68722235969222f969e4a1966a21a84e233a816200d98b213d893624b98c22dc8cc233198c60f18502635969a4598c966368d9e5a3829e2c7903a2c258db3038e26552931a4f5852e09082f628682ed635c7fa31298d325594924c3955a38c450314083ce0f498cf2558e2652498cb5579559631c30259b83224d892d24b3982b00380760f0982a10358c313d830206c848e59c842613788421c7875a1c888d622f969e4a1886a1388cea05880362dd8b960cc93624b492ce4e9800e01d83c2105966e459969a1fe895652192fe58d91ce20e8cba11358bf571948d62ed48a62dd6064e558b30c081b2123967210984de210871e22d967e1c888d622f969e59a84e2058803659d98322dc8ca2330844a4e993ae4b492e24cd92de610800e0f180760ef983e15358335a4928621a8cea59c83022dd8d5a0cc968a4d892d24e99832111844a20e8cae47398af58d92fe521954e25583e238958ab37498a748f92463d791a9628d69a627d78662554134c49411626d312592589743c9161624d1ce4879632623d652593588b45d8cba11393ae4b89442545870e0c58b61621cc5a10558833038c42108987f04d968561ed63a58d58774cd933e4b492e24e9936a0c883261c198732d6844d61bcd323528b720ee8dd615457f35fc844561ad2fe58d97fd619c1225a1586357095c6555585f48f96a15c2d70a58d585b1ee90e6154854a330829a38058572f98b71613c39e61381020a284122f9854d613c39e6138be6154854e1e5827e1039853046801d613c39e10584121e5811a152827e007584b1f087f6603840d611d0f22028c66456584359a967646c830206c848e59c842613784e2058803607b81ea29b864a60c92d24d883220c987222dd88c63598842330855660fc29660ec6c65a05837181967960cc64a29b966e46c93a6111844a2088ca22318d661d08b9660bc42260ac1321b89679609d21a4878ece43558232358551607d63658e9485606d2fe58d91cd605c7961c758131f087c6108980f04c9679602d0e2458580759e811e5df58031bb86fa07a57ff47391d245d91721ce97fb2e397f711397f30cc93a658693615fbc8d623e96760a585595fac97228c57e71e8879648f4d2f5f98e6a3998d2e5e157e73728dd65e18d4639b57e3376903a0a78b262c357df21a888e5f6c67a59f578f3ed8fca5e386bd5f5c3ca0f48a0d5f4c63218a8e8e5b990de45557a324597a15edd19e5ed4d473518d2e2dc57cf37490e248f57bb42297ba40c90e248e57cb2d08c8228b57c7376903a49057c33e6967d5efc916468923d5eed08e4228b7240c97b7371924122fc8be22c871d5ecc3620c083ca5ebc40e59b57ab42291555e9d02646692395e1cc565e157a3248871d5e7d1f245991a25b9579b0c1830e5c7579711984e15e4c966257971f003971e2d8578f0a7968d5e2ce6639b8be6371978731b8b715e0c88621c870d5dfc28e0a0801d5dec2420a7852a36f968d5ddcf823db8e8d40cd02640c8e8d5ccd24e49797325a8577341a91395dbd1d244e976b58d963a57f57673d38a3228b8eaa5d8cee23a3575f553975b58e94e55d5c29e0bc57534f3974f55796455d2cb2a3889747367968d5d0d176473573f5a7973b3e396895cdd6965ccd01a418572f55c8e7d5cad712418572700392f24bb572338b8e323678d165a38b165a2571f546971b56c92e55c5d2365a857133d3860a1818eae5c3cee63a356ff5bf8e315c2d63a55357073db8f823a3970340290615bfd54e5bed63a4f056f738b96f34f5965255256ef40696a15bad166458909243b871d5b9c812201871d5b7cf1e5b756e34a28f2244e56df4a291395b6cc5231a8b715b5cd1a38c56d338c8e2e34396b55b3c8e249b89555b2cece1e38bde2d8951254692da4ba95e655b90da3ee8e7d2dfcb7e42156c72378d8a110852614a808a0e456c31ee83a244050a72ee876642956bf1bd86de5aed67a16e96815adcd823638b61180c60259e56b33c78c4227f56af2bf8b0e0678a655aad13a44a877a43656a728389fe02189a5) (ReplayFast.packedGroup 6 0x6c84261378502075967e63a880a1b686f25a0967a16c93ab19c85f94e9d0124018e8d112c13e59e44475a4848e59c830206c842613884de140991a5a7928621a816200d96765fd98ae11284465a6444b5a4848e59c830206c842613884de140991a5a7928662b803605897f663798d659d969212396720c081b210984e21378502646969e4a1886a33a816200d8a6e0758d6659f8ca263a844a1db93a64eb92d24b89362510951663e93aa38c87de55383321c392fe2e3883a58d91c963ecc1a30c8b61637c48e59c830206c842613884de14096762d98b6a2e58baa356968a075967e22a98ea63798fa457591b2308d6259f81d65a244471fe8c4a11198d64eaccea5a48a6e3598e32330955255693024c39396524895623582da15483620fc444759d886a33a969259c81621098b662da8d5a5a281d638c967e554955a63a93024c3876e4e5949225588d620b86da0b684465a083f24ea83624b6855215294720ae890e645d1f638058af1408036058848e5fd98d65a48502645966e59d830206c848e59c842613898ae137591759b96760c081b2123967210984de21a84e233a816200d8b762e58d5a0c9968a4d881d64b4967e4e998ea111844a0e7882e32b841638a87c2644d562643d83e255590b3028bfa15459074558bee459590355598ff571935963ed6e663cc6f259e58bf62f9359637c7ba43987ae154854a38082ba61658d71ba81f562bca6e0758d6659f8cc263a839e154989b247985b1b6968160fd31252557e74748da262b574f45896995b8d2d25438b61479d55a5d391cd478d85a458450359a830206c848e59c842613784e25a4803614087121c6876e626969e35788c24798d3e47891ee59f8b7260f97e65b888d623e88f25a8968243e923a406987f1bb96955f9d28e49b969a5a890f245597e62f991513ffcffe3a356e30c0967210984e233a84de21a983e5b8987e1f087a225594924c3955a38c8c0e31298c7454969961fd87e524930e5568e323038c4a620d1665a6587f25587fa5a6984743c91555b8cbc20c0966e0eb98465a6928e612895652294924c0930e580955a62088021e5967a5b883264d892d25438b623628e263038c4261f84115b8d28e2de8b8e38996e235f98f65a558836208e3160fc42659d83ba60f891e60e589b0c081b2123967210984de21a84e233a816200d91b2231864a07a93364cf98765fd90a34b492e24e9943a4da90a1610d84225552a3047801d428d286428882e63150a34a190a21c3833220e8c322e391ca5c28e31428c7061ca844e2558d8a5258e2a4c49561140c30206c848e59c8426137969222f98ea140874223188424a890a1610d49662691c94a8c30206c848e59c842613788be63a874223188221f0969e21a84e233a816200d92865fe88ea14292a24bf963647391d232e873a60cc44e1c3981f4eb95ea51052a34a192a15fec95660794864bf963647397fa47450a30c081b2123967210984de22f969e59a84e205880365fd81ee6108a6e0f1983224bcb662db8d65140d6920c081b2123967210984de22f969e4a1886a1388cea058803624b85022d98b6e3598a6e07b93364b493a650e97f6428882e23a98c7142844e1c38cba1ce91ca62bd6364bf92a35538e29428c16200d848e29b81ee4cd92d261d97f64cf92e24da93a659c830206c842613798ea59f88be5a7928621a84e233a98d65a698ae5fd987642886ee5a892a25a558af12396720c081b210984de1388cea058803659c88be5a7928621a981e42883325a88b5a438844e45588221d6871d5fdd33e4b8936a4cd92d24e9844611287062d68331140c48e59c830206c8426137969222f969e4a1966a21a84e233a816200d98c60f19832140882e23a850a5fd8b72328844e4eb92e251095161c3873a0c591d22d8963630692fe5538e255fdd28633a8b7638a954e4bf963647391d232e873a5fd4ff757195c1140c30259c842613884de0f1983263a967e5a488be5a7928621a8cea3fd8b72328981e1bb969614090a25a892a25a687fa25594864bf963647391d220e906e5fd50a34a197fe36898ad140c30259c84261388cea137886a22f969e5a4928663a967e0f198323fd8b721bb96963328cc214098f642898da32550a359c88be5a7886a63c98de1d690a163dcda236796a25a3901649058df21a967222f969e63a967e1bb969663c91621d690aa3a09106490901a60e4ff70c0967210984e233a84de21a88be5a7928663a967e2dd8b962ea98f260798de4a185021bb83325a593624a892d25a8915e4b395a65ff8da242b910600396323ae931a4f5964e14b921a488826a09b916e3fd58f34a1916663758ef5a390165a5583359c98ea59f88be5a7842659d98e63308b7260c882e11193ae4b892de00380760ef983f60f854963ac8b622a871d639c552155828a0ef58335a4928621a8cea6079831631d6920c081b2123967210984de22f969e4a1966a21a84e233a816200d966e61d81ea)) (q (ReplayFast.packedGroup 6 0x61087c262850fb12396720c081b210984de2fb81f61388d4e5a281d659f98ea3528d322dc8bc2354969e21a8cea60196765fd816200d995e43e98aa5a688d61fe97f9601cbee07d848e59c84260c081b213884de353968a075967e63a989a61b57ff2cf96855fdcbee07d848e59c816210980360c081b259b84e21378cea34c8d523538d4a21a8b725a7968a2f081d659f98ea0eb98861f0880a1e887965a6986e62a927a59d96a223e97f92fbc1f61239672058842600d830206c966a1388bee4938e525ff97f660196a223e981a1fe87f25a6967a4ae96960bf82f61b7811e5df9681606c48e59c81f60c081b210984e23528d322dc8bc2354969e137886a33a816200d97f9601c30259c84261388e524938d4a34c8b722f08d525a784de21a8cea4a992aa5a696961fe97fa23c96821bd82fe60182f55fdc48e06c966a058803659d97f607a86c60bd82965a057f347491ce1ce8b8e20e97f15ffc30206c848e59c842607d966a1388e4e38e924e3528d322dc8bc2354969e137886a33a816200d966e61d81ea5ff967660696a223e97fa1f0982d606c036058848e61d81f64aa98025a557ff61383a262185521d088421c74bef123967207d830206c84261388d525a78d4a34c8b72137886a33a816200d99ae2fb96964a0986a5a897fe58d92fe521981a23e89561f086ee59f98ea628c7fa628581b123981961ac48e59c81f60c081b2109966a1388d525a78bee5a592823528d322dc8bc2137886a33a816200d8dd261a995e5a687fa65997fa23588ea62a879e42b91d25da9131659cc0e3138e6a2d09685657d786438916262a98171d08842605586b1238bee5a5981b05880365fd98012fbc1f612396720c081b2109966a1388d525a78d4a34c8b722d28bee497927a5a8969a374978639a4bef07d966a2d2848e59c830206c84261388d525a784de21a8cea0588036657969a1fe981a2fb96a223e895661a94852fbc1f62d2848e59c830206c84261388d4a34c8b722f08d525a784de21a8cea05880363748e6a2fb98aa23597fb25594864bf963665997f962acdd248f884a62a581b123967207d830206c84261388d525a78d4a34c8b72137886a33a816200d96763758e6a2fc855223589565fe948620e9819657cb4a59c830210984e23528d322dc8bc2354969e137886a33a978639a8d7e3758dd22fe96765a888fa66c91621f0895652099ba4c683ca65759bb23e99ba520948a4c693024f5939614b946e0f3879e61059bb0f883d2524d49225559b759493d566cc2420bd59af123967207d830206c842659a84e23548d4a34c8b721378cea058803659b987631681ea19299ae39a8b4a61f59af5a7886a0c08dd63748bfe59d96a2621925e23e87c21d097fa20888c566ad09264159a7358968a0759931668d5e6435593f113993e2d8599f59e85b25a059974188aa65a28d660758cca59f999648d599b388954a554931a4c093d64e5946d665d0de649cf766495993405968d661d696661969d663d2de003598b3578d3e6508b71661c6ea64c59832838a023b189a565fcf925a5596b4b4936265a59671c2996565ec00e113993b64e92dd400d0024038e8d4eed2fa4ee546f0da852e1dc83f1229d46e22959775a786fa1ba99325a5597357a951565bc3760fc596b6488331659c83a1e791c9658d01a5e886b5195c65617e595f4f5852d0c9c3263658e29647d91e0cc595b5e8901a1b059574a69705654cc4631296865a68b4604e92ae5b99729653cf863a3584323e988a610594b1b39681651c0f60fc594343887c25ea91624558be647692363ffd00a3ff58fb63e844e64fd51664ed5ea4eb50174059061585d61a58559372d1968564ccf9259f592f47a990564ad43a1c358731c3943a51092d24b893624eb98720cc592330c8b8e646ce32428d70a474479f1ce8b8e0cc93624b4943a543870e1108b61140d36e111d71a00341f712396720c081b210984e21378502646969e21a8cea5a4816200d84461e799221ba967e07d98ea4cd933e1db90a1524d49214b93e74c393e5648d6920c081b2123967210984e21378502111879e646969e4a1886a33a81d659f86da0b686f222a98ea5a0967a64885b25b993a9648d69a1fe8c4a38c955255693024c3939652498d70fc84fe255479f1238502058803661d879e635437f23a837e14b432738c8e2a2de8d8a0c998af2d89362586950d1e7d8ae5a6966e111969212396720c081b210984e21378502646969e4a1816200d8a6e075967e63a99223598b6e1be86da1bc96965a0967a20085b21e78c9204f86051e7c5b2200879e105810e04987aa007862e1ad90074049006649cf8a3a3592359b8cea0c08b762e583264d892d24b3800e01d824e1e786da1bc968259e880216c813e04984165a1801e1ea8c4218b8e321ac86b655282aa3ed931a5a394f6367899a2ba479f104879e10858af00d8162123987614098ae635591f1c39362637d61a50e58af59b848e59c8302) (ReplayFast.packedGroup 6 0x13d8cea1f0848e0c081b243c899e36888fa0eb8b6e34e8d3e333968a5a784de21a8aa21c4871a1db88c61c3864a45d81ea057816614a883e4f6963a51a4aa313d848e00d830262c98ea303967e38981c2552800e4c693d614a808a14943af59b87c20c08aa20eb8b9667287ba1054aa31ca80360c8936a4b8933e4d892d250e966a59b87c20c08982319841610898120ea8c0a046870e2a8915943cd69233a87c25a687f61f3984a59e870e0d8813223784222e58bf232498da367968e2c782fd267d6a259c966e0ee84f61f0830206c899e1378cce43c90e667283af2dc8c660eb841543cc72a00d83224da92e24cf93624b4943a59a966e1f083022608c664388416108981245683aa046870e2a8c01e208815a1c781ee4248a6e24b499f5a8872a00d83224da92e24cf966a59c966e13d87c20c0899e2db8cc234e8d3e332968a2a887121c690e6231923e19287aa07a840e0568d6304098512a8c72a00d83224d892d24b3967259b84f61f0830263a967e0709829267c99e2dc89822e590e6458499f3199809260d8a662c43bb59c96920ee92924a1928e49b96965a7969a66296a117dd95e59b43bb59a967259d87c20c081b260e83ba137845633399c65a699c259b87f259e84d617d899e3578d622dc90f25ea916231789822a882960a29682007807216086c659f4aa306c82ed267d66a59c84560c087c233399c65a699c259b87f259e84d606c90fa35982ee0a596821b782fe2ce969517dc4de115845a333871e1e78b7266a85f5184c28a00745f71c784d635982ee135828a007858a01c8aa20bf44d704192a10eed67233a872a12380360c081b221a83ba1fe87f61f399c659b832259e8d3e612936204c969e0e792d20bb98ea50e829659f870e5a088e245d861262143bb59c84d647d87c25a481b25a6899e0f187f259e83ba2da8b6e3308d3e17d87121c691e22318c9604e8d5b0bb860a09f828a24cc58200745f7639884224c829615382ee02883bd0eec4d635683ba35791ee6118b710eec71a1c488c64788b962dc83ba2f9855215387a609f828a007858204785f5478d89645887ae4784d5b13588be35699ce4588bf22f9984215459cf6428c0a2fe984321089320a5854d267d69a59c84d633a872a1f080360c0966e0c893624dc92d24bc92ce50e950e577984e3288cc23318d3a34f968a5a7899e0e7840e1538102610499f59b969a21a872a12380360c081b263a967e070800e01d99ce3038c8e5a18e3255395524bf930258d94ca4748b8e4208b623a58e9e26789fd673d81267388e21c344075a0829615384060bb59cf1f08422604811a1c3801e45d988609f860e06b584f657879e2dc583b59c96761f0830206c96a261384de1158cce11699c65a699c260e966e1c787f224990e659e99ca2dc8dfa0ee923e49187be3d785be46a97aa3a359cb2e59161671c7c21fe87f659b967a61281320e88422629cb962dc583b0c084de1168cce11587c2670966e1fc967a1e78b726298d6660e967e15f867a2a98f7e0bd829619158a71378cce1f0879e66a8b7160ed0e237e983a62959c36578b722e58416108839a614584f5a8967259d87c2135984e1fe969a670892643991622e599c62dc8cc2332923d671c92637e83ba15459c313588be63a967e67299c6356d9c22dc8d5a5a259cb37e90e24588bf2154983b24a9839670ca6e1e78d65613d67213596a259d872a1f080360c0966e0c893664b6946261398ea59f99c261287f60e8967a04c84222e599c9670c3021f096a2135966e61398ea59f969a65799c2672cb72671ccc233286ee1b196965a0901a24a9241670c3021f096a2135966e61398ea59f872a2e598121b887fd613d84e0e7892610585522e58dee2dc595f31983a21055887473883e58c9652519586f0bd82fe610c27e61457f35a690fb1f0879f2e58baa459448f6218302109848e59c81f62fb90fa657969a670924e058803606c84e21378cea34c8d523538d4a21a969e5a28b720758bc259f98ea1db97f21e798425a892aa5fd57f312396720c081b210984de2fb81f61388d4e5a281d659f98ea354969e21a90fa33a995e5a699c2493816200d967661b88d625594864bf96365fc58870c08426123967207d8bee06c966e13884de34c8d4e352968a2dc81d659f98ea0eb988620098f1670c1b21f087fa59b84e21378d323538d4a393968a2dc841607583ae66fd8ea59f595f43e8bee07d92ba5fd50fb07d848e59c84260c081b265790f966ec84a210923966bd80a5a8594f3dc994d657c4e21378d323548d4a5a78b72497927a5a8995e5a6596759f98ab1be86da5a598a35a09007401906161dcf763a3586b583939f557939d60bc36e2559482522931a4c093d64e5852e2f183f14edd5464ed581b5a298075fd86ea5fecf9659f57f71be969543ed80659d97f62fb81f61239672058842600d830206c84e21378cea34c8d523538d4a21a8b725a7968a2f081d659f98ea1db879e43e96a2))) (q (q (ReplayFast.packedGroup 6 0x17e8b961d890a9059c3ae59a87c25a4966e10196c659e813205992924a196965a7997e625416759a966e5b1967a04c967633a87c20598a222db8ca23308cc63328d365a2892223588fa5a89712490492359e81e659f81be59b813259d872a5a4848e00d8f925a58d7a44287ce4788e321b7954a5a0931a4f596d23688d9e5a8968e0a7903a48d92422c489223ba91015b4c52614a808a00392ce4b592d24b693624df832e2d5839135ed67a59d872a1f08aa238c954a4c693d61b7968235e8da236796a25a3903a49097a215f860935ec52614a877602287fe00399ae5174aa359b87c20c08c0e5b498a61064a23059966a59b96c659e813259d8cea1f09692123830261f8d7a355997e2dc96962a8969a2528a6e59a966e04c87c212380360c081b21b796822888e32552931a4f59746670852a367968e2c59755288cc0e310841a5a18c062cb8a220bc89725df4aa333a8c6666299aa10683622a84d7b59e966e04c848a1ca87c200d83025a28d6a06f995d059d66a59b96c659e813259d84a61228cea5a4848e06c969e61f8d720598d6e2db8ca23308cca35e876e23a87765b48e32552931a4f59747149851e36782425a38b160bc56d359b87c20c08c0e10683c202e860535ed69229b84a61ca80365b48d7a1ff91e238c954a553931a4bf93d658d980a12380360cb93624da92d24b8950e4cf8b6207c933b365815e14a51e32de8c166714d7b123803651794624b492da4de933a4d981f20cb800a0578b562de8392478416729b966a59e966e04c967633a872a1f0848e00d830206c8b662dd8b960cb841a4d893664da83624b492da4b8943a54394624cf81f2057816635e876e23a83c214780ae4f582f24c68b16552974638a4d7b1c387fe237851e4f593da4c692fe552946a20f918238c8c162d84d7335e8b6a35c587f59b81321f081e65a2987e65fcb3a5ca595f2d98b762e5832e10693624b492ce00380760f098a71ec86055b1d6921fd96c65a692924a196965a798a612287c23e3879e35a56c759d96c66578d365a281e659f86f665f59cb2de8c12671d8ae0cb595f5b18b6a122995e35e56d300d88d623788fa23c870e5a8968250e944a49092d24bc8fb640e93364d8951e5a381f20cb8d9e05a815e2de96d22b9954a5fcd65253d56c71fd969a1f1966e1228cea1ca87c25a4848e00d97f22dc8d6a2f08c6629b998a66a86e25b18b7a389954a4c693d6149852a670c15e02281f2003933666bd61a4b356c700d832e4d892d24de943a543870e5b193d64c6954a38a59ab23e99ad662cda266b57f31fd97f164bc8de64b96c75b18b61657c6e259f86f6650cf965a5592f3658382149591b36888fa2a8caa238a58db1ee9161629cd36625d68a613c1e664c440759b966a0eb848a1f0830206c84065a687f6671984a59e8b6a2db839a04c8422324984e34d968a621c1e659f82ee09f8932182584f35e8b2e234440759b966a1f0830206c840604c840e0e682ee0a5827e5a0801e1b1967e1608609101d66e59a83ae1f0830206c967a621984e3308cc63338d365a281e659f98961b38405625c416108839a046801e09f81ae18b9949621d67a59b966a0eb848a06c984e2da8d7a62188d1618d86238c58872ce86f65a5586f2359241614c6e259f48d361b81020bf48cf2348716233584f0c087c2613966d611cd3e610d92e2dc583b18c968160ad72a5a552a3552954e4c692fe4f596364748b8e0cc93624b4943a543870e2d888de365852547bc57e425867a43ecf5a3a3499f58695650eed06647443af5a483ba0eb87ca0f383e21fe969a1fc967a43e83c659c966a33a87c212380360c081b22678b6e3308d3e3328cce5a784de4a18d3a5a891ee325813a4a890e648f87a618152a321a92861ca87c24a888221c38e3250e954e4b492fe4d896360cc980b2e391d14a8c71e1d4860947bc86a5a7928633a90f34599066646499f5a483ae1fe969a43e8b7226792924a1926e5a5969e65096a1267c3ae1fe969a43e8b721f0992e0ee83ae267871a1c496921f283ce0f887fa5a687f259e90fa2dc83de13d967233a872a1f0830206c892e6258a6e317968643c88c613791ee12150f359a848e00d81b219281fa4cd933e4b492e24b3943a4da870e0cc88de2e290f213582ee09091e314796f238c50f305691e2003499f5a487ca0f383e21fe969a43e8b721238cea34e96a243883de59c87c20c081b226788be13791622f999aa4a8871d267d69243e8b721238cea34e96a243884f659c872a1f0830206c892e29b899e3178be65a190f213791ee12192a3218885248f51ef123803605681ee4cd933e4b492e24b3943a4da800e1c383322378b8a478ce3255295524c693024f594ca147808e280515b2c0968d43cd0e2641875a1c7884a210923d34ecda223e8e262a8d6f2149499f1f091610ebc3ba13d96725a4899e4a1928e5a7969a34f83ad267c72a00d83224da92e24cf93624b4943a4b3966a59c966e5a483ba) (ReplayFast.packedGroup 6 0x55c40fb5a5807a05980fa5ce537b66e96a103ed69659a984e03e51db23e88f25bb40fb476967659b872a1f0969200d830206c96720c884e213c936222f88c24b4876e59f92ce4de943a54381c20038d6a03e840e1ec86e260d40fb59b848e00d81b204d8d625a181960bd8b2a569968e2e08a7a367826e26680fa2b796f34f895035719501570cb8a28055a72ca968e367826e266852a4f593e24c6930a55295025d28ade28e99c9476d66e1f0830206c81fa34dd84e59c41fb13891da13c407b05996925a7807a5a481fa12984aa4a1966e59a872a123803606c86f625286ee1b7967a5a081320c9967635682f22f1954a553931a4bf93d658d933a34d91d22e391223a5832e420937255195dd4ced66a123803606c968a5d18b16670968e367852934dc0361ca928612a8bc6555930a570954e4bf9636552931a4f584a612381be47491ce4138b8e3ce832e4d893724b492f24b3937a50e950e56995de00380fa1dd87ce1478526420826e3688d352f1ce2a38c8bc63628b7a6714d5b090829e5a38d9e38a96f214a43270a582ed07ed28659b966a1ca87c212380360c081b259c83224da84e213c92e2211886a476933e59d86f660086ee59e815a59f81fa04c848663a8d121038ca21db83260d892a101ed69e5a5933a5a5928659b966a1f0807a59d98125a28b3a356980a6149679604c94a12a966e1ca87c2123803606f81e659f980a2ca968e3678e2a55296524f598425b4580b40190625a08f4e3e286ce3a3967a3b981321814d5b04c997d03ed92e1c3407b59b966a1f081b22348b462ce8b2a5a1968a5a381e659f807a177967a04c8d5901ec1be12a928659a872a00d807a4b4932a4d8832e2de8b8a38c95524c094ca5b189fe176808603e407b06f84aa4a180364b3800e266807a2de8b8a602407b06f80364b3800e266950e50e84a612a92861ca96b638a954a55395524c692fe4c094f658d94ca60496c627f807a29d8add604c72a4a1966e0c08c0e672981247391821c358431dd8525602ce3227f97fb554974358194c94ced69e4a1966e59a872a1f080360c081b259c83224d8936a13884f24b492e221192ce50e933e476967635a9742056933a1218d624f58b6e3368ce2108840e0bb931a30380ae0f087aa55298f638b574359a80360c0800e07a807619286e2231967a1c48132108840e2fc83c14cec48e0c0815a0578d62147836210351db21184561178d62108840e0e683a20e7801e2dc871e2e6875201c4d7b12380363428d1233c81ee4ce8b6135ac772237870d073c6c21af85b218a871d059c16635a86fa073479f00399ae52741cf5a58d7a1e7967207399311e7c7c21fe969a1e7984535ed69635e848a07397fa35c4d7b5a4969e4a187fa5a696961f286ea1b6894a253967e5a098aa3e596920f88cea38c954e4bf9636552931a593969e1f0879e0f1872a00d892e3598cc235e8b1a5a391da1c3996a50e51db5a78cea5a48fa266597425a84fa33ed901a5a89176366921d35ecc960ee916535ac16635e8fa25fd8d6a47656ef5bb9681476d9a659c4d6b07381d235a50e343896a13e8cfa207391da59f580736692215b1ca0e2828b8a2668405476c48a5fd8f9635c50f31ff870e637945d3e8d8065fd872a00d83224d892d24b3968a06d800e01d81d659f9692543943a4de96725a7928659b8cea1f0848e0c081b23e8969a1f3870e43c8e32552954e554931a4bf93024f5963653283ae0b482da62a91da59d851e5b4992e0258d9e2e2968e28094632c69685476c92e4768b963598c92333813e137840e4d9c39e63a51db1088416049839e00798ea11584dd0ebc8760eb50f33038c425a1813e1084ffb1ec83c13e8c72a0c893664b6946259c85d61f0830244287fe1e7876e35998ea33384dd35ed8f20594d6b5a28d573e8967d34dce723fe49236239481140d68a650967d101c5020cb43af20c91cd059ccea1f0969212381b259a83ae12981660f187fa0f387f20f8969a59e90f2248967634e96a21018d6a3558d363e38b725a590e25ea990645891da2f9923640c8d6f1b7968135ad69233a87c243c8d3a5a8848a06c968a079967e38c954a4c693d61e78d6a2db8cc23328d6e14782420bb8d7a04e8c9535bc79e23588f235e92425a08c9640c813a1618609101d69233a8d3a5a8848a35c84065a5879e35b8cc23318cca33386ee59f96c61b78e325a0954a4c693d65d1851e135824218b81ad5b1c8d623c92425a08f9e40c51eb367852143cd6924a492865a5969e3e39895248c92243c8d5634d9841478c71e24786b143cc48a5a281e659f8f925a5879e35a8b6e3328cce43c49730a585b216d897143cc79e1b7968235e8c9604e860a181857e16196be16c8e8e1c7863222b89122194d7b47a9165248c48a33a969206c969e35c879e35b8b6e2488c9643c4a231c392fa51349730ef855d248cb2e04e86060bc827e0a6828a00789722898ef227344072ce90623e1994e3b78ee64589156)) (q (ReplayFast.packedGroup 6 0x38b954a4c693d6149852235a826e40549bf59c929259a84d6056848e00d830206c86ee59f81ea230933e13b8f9a4b8846211981a24da867a0cc8f7a17a857e2dd8b823a3871e2dc8d3a26f90ee3bd8d6f40b96a107ed2921fc967a13583de0f887ca1ca87c200d830206c80fa59c84aa0c381e638c967e07e8d7a5a341fb135827e056813a5a181b21b7968218b8d6e3ed81fa1c3882247885fa3de8f9a5c351e317a857e47855d7247871d35ec4d609f8d7a1b7968240a90363e68e8d56bc70e39f944647ad5b255b4d7b1b7968218b8d6f1af86ba244891e17a871e24cc8ba19e43af1fc967a04e9686135811e1fe969a0f783e20f3872a1f096923e3968a0eb967624c8b2a5a3984e367848e00d830206c967235b93d64c694c25528e222e08cee29f8332280936226496e124cd0623e48f825dd8ee63b785fa455909216643af1fc967a3e3968a135830206c80fa34d41fb5549302532954a4c694f6511944a4ba92f24b9951e00396b62668ada29d8a0107ccc762dc41ef07e968a0eb96965a4969e4a1807a1fc967a0f883ce1fe966a059848e06c81ee07c84aa38c954a4c693d624c96760bf82ee2c5824247a968d24cd69e4a184aa38c954e4bf9636129966a1f091d25a690666419156181860a1ed8eee44186ee1b7967e5a085860a5892a5f490321af41f35a792860f8872a00d893259d81f23428cf20cc93624da92d24b8943a543933e35a8b6256b8d7907cd2860f883ce38c954a4c693d65a2966a12381b207c493359c87f259e966a1f0830206c893156bcd965bd41f3252974507bc1fa5a283ae5a596925a7928601e87f259e87fa0f783e20f387ca59a872a123803606c84d605681ee12a84a60c38e32552931a4f581f259d894a149851e36782425a38b160bd41f359a84d65a4928638c95524c094ca55392fe58d813a5a191d259a827e056968a06c82f62c5968e1bb81f24cd933e4b492e24b395d600390822668e9e28041ef4a1803607b93364cf92d24b8943a4da870e0cc88762e099213e8d30a53341fb5a4969e4a1807a1fc967a0f887ca1fe966a05981b23448e3255392fe539963607e971a56b8fa259d571b5a6872a1f084a60c381e647491ce59f90664559906181860a1ed8eee15f8586441871e3a391f62088f361c3943a51092d24b895d258890824658e9e32c8a8156bc7f259e87c20c0967224cc93218247734ba95ad07ed6925a7928601e83e20eb96963448e325549302532954e4bf9636539954a4c693d61fc967a1fe969a0f783ce1f2966a059872a1f0848e00d810604e84d65a1815a1dc967634e96a23e884a60c391d207e90665a39156641828643789ca25286de149968235f8d96362903a2d88b125438a364b48a82574896242052a318b86bd3e8c48e00d894e356d2860f88e32552931a4f583ce1f2872a4a88d8a25285251dcc4d6056813a04196920f88d1238c954e4bf9636539969a0f1872a1f0830206c827e03e9672129830e07991d2473967e419915664187fe35641fb47391d207e870e1dc917e267cf0e3bf908239f899e5744d5b5a48d1229b969a0bd8b4e2ac8fa25a88dfe3e1855a2468d593e8d17645c916e1c3943a51092d24b895d253590822948e9e2a04f8724a8dfe15643af01e87f259e87fa5a6966a1f08f860eb96893e1cb3a5ca90620478f963e1994e3b98ede17e91561d885990ebc07a59a96925a792860f883ce1ca848e00d8d1238c954a4c693d60eb967634e96a23e88b2a5a38d9e148852609b8d6a0579017003971a5114fa34189016476968e367852535bc4e206581a20bd8b2a5a38d9e148852609c88d64768b471af96810ebd6925a7928601e83e23448e325549302532954e4bf96361fc967a59a87fa5a683de1f281661ca87c200d830206c83ae181860a5ca8b462ca96865a3893259c84a60c381be07981fa59f870e15f8586208871e1ed91624558b9e42a493313884f20bb80fa11687520a2893223143af1fc967a135827e056813a5a181065a492860f88d1238c95524c094ca55392fe58d954a4c6964e1fe969a0f787ca1ca87c200d830206c82f62ca968e03e9672129830e079967e07e870e0eb8fa235b83ba4554fa33e8862e1ae945f3e2933b3dd8ffb16e8e8d35bd0ae208968235696a245d8d9a3fb9211356d0de43985d21c7857e17e47ff1ee83bd1dcca0e282899a26491ce460979107ed43a51192d24ba95d24b9800e2668a02258908247440fb11584e101ec16601e80fa59a96921bd967a07e968a35b967659b81321ca803606c973a12a8d5a1dc8d6a600943a44292d251787fd35bd66e59e81b25bb8d6d07ec3021f0966e07e813206c84221038bf20bb860602b8ff907ec13206c81fa10396720e69885356c0364a48bc6552931a4f5966a12381b21bb86de4ce968235682f1600d66e0c087c204c84221038bf21ca8d6a50e92d24d882fe0cb8b2e2dd8c915cec30259c84f223086ee59f56ef04c832548ed23a5a855a74bb9546) (ReplayFast.packedGroup 6 0x15804a0138bbe5b68c724ea84e213c853a14f98ea054811e0a5994a59e4153027966a05482c6399985a16c905219986b50b1cb220b185b2199984f41586b54eac4ce027801e0138b6a0128af713884f222a8485133cb6a2d9801608284ce2bd8b4a61084e218482862e88e6e39792aa3854af708284ce613801a005966a0518af64ea588714b852a0d9997961fd93a00352df57a92dd53dc7fa255982e5209486523931a4bf930a53d96364d68ade0b7902e29e985341a91d12bdcb3e2da96da2d984e239b8e5e2ed92aa2878af638582a2616584f0cf84e14eac01600681464ea862e611d6821b696694eacb3e2da96da133820a06b93aa2ed84e14eacf962878f763e28a6226b8e8d133c20a11884ce63a871e0d484f1133c20a0698f960659842068801a0058bb22da984605296da2cf93aa61398520508bbe17c84ce19e414b0068016051880205258473e5820a065984206981a200680162ec8b6a61196da2cf93aa61381426148bbe28784ce26b867a1619875614c97628490022c1584f2cf8b6a5b681a60658bb20cf8e6e2ef8a124148b05611c01a0058bb2051814a31c833e1058bbe1ec898616185f9610cb4a0bd53ab1158bb22da8b6661092aa38598462ef93aa397584700680160cf9846397584300680162ec98422ef833e39b98472cf8b4a051584339b93ab0058b3e4dccf8a2614bb32e78bba2ec93aa13c98ea4dc880a4ae98da10558033f58fe239f4d3b4ba8d394eacbb22ee8b9e60092ba13c98ea22a93aa39b57634188f765d853ab4ae8b3e2d281565b991621ed93a9604c0aa287580b2168485055c1560048151600cbb22ee84f24dcc75a4dc57f70e597d32d8937e5879511569ce7e569800d5d1d34e53096320b78a0229f91d1248d26225589225bd573b33e9172472572b3698db22d8544f0968dbe57e540f3138f1228353eb3ac87624ae92b64274bb34fa804a082801e02a821a2e78bb2503944d518c762165540f503804a082801e029867617e540f4fa804a082801e02a809e029821a2e78bb2518944d4bed2fa503571b1c383965c3d43e587937d5bdd21e488916e45c96b742d90b240555fb0b7934e4c694f62ba8ae626595c3264902d518d462086966a1d395c25b99371570d85a543c62a1ac54631d38bba1e598ea1c78852139544f0558b3e28753eb012820a007821a59a810e63c53733e48f8a427536b3e896094d9d4f659495f916bc5ae1c39402587943d4bdc04a00752e31f087f61fe967a59b8422491c10e049801d47ac66a1ae502f28e8a3e405cb6239f91ea5464f9b4ae91513e3c95a29c83bb0ee8bbd3d7cde24904eeb49096a13b2cb4a39a4d7b3b58eca2824d6b4bf94e62a34d5b28e8a425e48a9534ed56e39f4d374418ede4184bc728c8a1e45480aa3ba89cd2e0cdde5a34b7b2648ae92a8c2f60bf827e135412b36888fa14a4113044812a007440f4bc937107ecf965a241ef5138b624be9521057c6ea659407b01e815e6064167511870d057d69201e81661f0848e00d830206c81d206d81d659c967e07b815e1fc967a07e97f50c8d2465a841fb181860a16181fa63a84f107ec5be61d415f59f872a0c893624b492ce00397f60c087c259c966e1039676093872a0c893624b4943a35a950e1bc967a05781fa59d872a2a88b81057c24e552931a4f5852a1478d9e01f968e057946262a4aa359d966e1ca87c20c08c0e2de841a0d8851e4f5931a5528bc633b99c62f08aa1103c40e4d984f107bc07a5fd807a075967e074967206d81661f0969212380360c081b207b87fa1fc83e25a6967a34d967613c886a230969e3448d5934dd6923e4969e4a18a6e5a482ce3448e3255392fe58d86da5a0900634d8b52286812e0459166007906611584ee21a91d134dd01e0ae8f763e28e8e24cc5ba17e865e1ae44ab405870d07bc0c659c872a0c0966e0c893624b492ce50e950e00380761bc967a04f81265a1801e03e967635a824e05781ee07ed2863e4969d07bcb822f18cee672415f55295524c693024f594ca14a851e3658d8a0258b6267295c101ec1fa07b807a05989325a584aa5a4816659a807a07b81fa24c96964a487f259e87fa5a681b234d9676057968e0bb86de0a796812e0ce3238b8b8233b8d9662b833134dd69634d8a6e1f0830206c8d7a59c81e659f8606182858215f858618486de5a085b616e85b234e801e3a3871e3d786a21aa88ae11b8865184c27e1844d7b0bf84e213c8b4e11788be18187b64588c5e07c4d3706c8d3534ec5b207389121c74d370a682ed057cd9e0f883ce1ca848e00d8d7a38b815e558852226fd3124fa49331fc967a1f086063e3968a0c081b234d84f222f85be5dd43af00392fa4bd41fb59a807a07b81660eb969607e84ab5a286ee35541fb5a4816659a807a07b83ae5a592921fc967a135815a1fe969a0f883ce1ca848e00d81b207e967635e968e0a189be12a81e634e967e5a886de5a0903a18b86ba1af85ea24c97a135ecd9e)))) (q (q (q (ReplayFast.packedGroup 6 0x23b88fa23d830a1c3943a511944a4b492ea4bc942e55b951e1bf98025ca81d257e8a8612f824a28e83b9458cc4e34a9996280899240b877e2a091ce38fd4ee57196411dfd16e45c90150d1c1564178345151d1224498a0d0eec70e60784510d1d2460318156493815259c92b65a7889604c966a3e5968a04f81d21b6968218b812631c8d2a1df93720d182de4d492fe4f0963613183020ee434704c966a31c824209686ba1af967617b91da0d18e5e15184151dfd052055c22a5a38f960558ab21df966a2d284d60809162418477f2d98b6a054967205598f62ac992e5a296861df8c7259b97865a68c0e2dd92da38f869366990565a88b7607485d62d980c63dd8f923e28e8e5a78eba34a92521a4967624782de4d493564d687fa22592fe4c0930a4f0939652384be0fc8956109836260859a72dd968a4b681d21758b6a03190563dd8f923e28e8e5a78eba34a869259d86da5a085ba24a92421ad885e46a52db07480c641898a63ed968e4018f763e48f8a5a08e8e5a78ffe0978eba34a96a20b799424d495fa4bf8db2539902e2a351633e28ffe3998b6a2d98aa23854f8f23d921d2ccca862af8a062808f02307902d1dfc15259c8e6e2cc968a3e4969e34a8f8a3dd8e8e3ae90563988b4a59a81d22d98b6a05598f62c8992e5a396861758b76031869259d8de224782de4d492fe1df491f090825e5a085ba3bd86c21ae891e476865e43f881217e477f3e4969e2258d2a3e28f763a393c253996361318a8e2a583023e3916249e925e17b969a5a890de3bd469309682de4d393524c692fe4c593d65398a8e2a58a4228f89622598e7e40b956a55c8db626492da4bc95fa50092ee0038382026852e1df8692169586f61b96a1665c9963c08a09662c9622a5589b0068145055cb6a63d967a62681562d29006652597f62396f565acb6254695b20d992e60034d6b2658992570902e35a94f9659c43210a9791650c9625038a96649d75a53155c32b995c22ba4bef255982e5209486522902e4c692fe4c093d6539939614a8a8e2fb83f547ad1ea0bd58eb24888d65438482152589b31c8e6e2d293a9610d1f25a7578307b9781458cf763e48f8a3a3969e2258d2a2a38a963e3925e49e91625a842c302782c12f3c9922f38a09458d69a4379161575cf8a3ff4bb33b88a1d24cc19200746631b09681150d2ce00344cf005801a053435326b9925054d8ea054822b2c898a5054c1520b1966a24c8bb263a84ce012801e02980a22da822a0d484ca2ef8542121885a21486b261645430b1966a150855a38f98a9150c54239986da5a0905647a435305482c659a8932133804a00780a2198854a62684ce24c804a00780a2054854a0b1966a13983521b6922f5a091db24495d5198d68e05482c659a8932650968663a81b22ec8b6a2d980c659d825a19883020cf8ba2136966e0558e6261082de38593564c093960fd8c4e5a68f9a45996e648b923219a8865198c1520b1966a5a3825a08a89322ec98ea3e4969e133804a00780a606c8b6a0318bbe5e18c725a6966e61082de4d6930a52384e621a866249e86da255968247686b908ad94224c822a0129371657c80a205871d650d8ea2da98f75b68b3e39b58bf25598be0b7535f4c4935d18cc6ba2c1863229958eb05484ce24c804a00780a60b1966a1b6968219a8af741486b924ccaf62cc8b3e2ec893259b8c720cf8bbe015937124ccb6a05482c62bd8b3e0f181562d98b2264b84ce24c85ee17c98f663a867a3dd8f8a415862a3a399221b096e63bd871e43f835224a848613b58eb0548af62cf83c60b1815663d98ea22d879641581cd64ed4c228058f70b1984524ccaf62cf81520b183c6055966a4158f763e28e8e1b689325a058df5e19165610d8da1fe97865a64af705482c659a98aa1339842491966e3d896866028af53d8c12e045801d2bdc1520b1966a0f190524aa92ba3d898421338bb22d989d263798f664b993a3dd8f8a0298e8e00785be015804e0ef8af564ec5fa3dd8f8a6488e8e43f8ef564bc0aa27159231c4871a1e581ce19158f73dd8f8a3a3867a63a86da16f98f31ae9681637c4ce6108f624148f965a2968e0548bb2031805217a801e01d80a24ae969a31382c659a89d24ad969e4938a6e4dc8af60c083521b683f65a093961ae86c24c0862a2359356522871e255876e247888a21d96761c3825a51182de4ba81ca4b998dd2bdcb6a2ef8e422bd84f2156989b62698e9637c1b60034f6305484ce2da8f6262998de41498972c28f9662558df3778af5636c7c26364f6361081521338b6a03183020cf8ba20d3966e0078f9602980aa04596862c08f626028e6d636c7fa620580b4ae87fa5a64f6337796760b1966a629924e4ae92aa5a696a231383f64e5930252288fa25586da21a968213a901e60286b92c0cb022c38f6229958a74188f8a40058973dd8a65610c1520b193ab59e853f1bc966914ecb6a5b68c7205542c70869841054c4ce2ec8b6a027801e) (ReplayFast.packedGroup 6 0x5a2812207482ce2da80c6100930a4d682de090891e59b9162602895623588fa59d85561568482028871a0ef491f62a92aa1b696821bc967a0488b6604392462a4968e64b825a59d8f763e29052247440362a92aa5a886da5a086f259e814638e924e35296722d98d465a78896350968a04896860748bae2e58cea031939a4f293e212f8426284966e04392462a4968e100967623e825a36f895614b87c20d88415100d24618b82a2155854e2448402478945e17e4a134aa96a24ae969a493980a31389560fc88d623e8362154c55259d49c7575906116ed2525bd41230518ba62e5981204843531bc86da59e96820aa8f61048c1462e58ba604883525a3444b0ee84520c6987d0d4c352287413f4bf84264f084bd048c1462d98ba62e58ab2271812259a8146350968a35296722d98d465a78ba62e5924e4ae92aa5a696a21b696821bc967a3d8862e04f41fb112966d04fc0c622586da5a08ab22dd8b661bc967a04f966e287898e2738eba3b885ba2844123051810a0488136007966e0d1968e2ec980a07e4bb3080853a0d18b662da8b962e98bb23858e6907ecd4a59c8b66351969e2258ba62e58baa2dd8ab22ec96a207e969a4ae8bc52ecd2aa271d0622ec89ce28741fb49e820214e967633a81fa36f88fa2488e724b4453b09f82f507ec2023fb96820a082f5051c53a2718b4a05182f5055c36e30983f1054c77e4734147271853a07e968e05592ba5a6814659e87f605496724ad969e22592aa5a8924e2dd80c606c804a08882025a2801e3588d2a01d80a2029810a59b96863138f264b696824dc905231396724938b6a1b086ba235884e2558482521948a4bf93024f09396532960213184be0fc8a0e44e83022f3996641996762ef8e4215349c705193a9261c8d259d46330d9948a4c094ca52192fe4f084c612f99665f5453f03186120a588d2048968259b968631392d914ec09e07e968e05592ba5a6814659e815259c92b65a792aa5a8924e2da8b663e58f763e29052417968a3a38eba0b8853e14e8986015863114ecd2a090967a1fd88962dd8b6a0318c0e5b68c7214e968659b82ce3c992da5a0829659d8dbe23e8bee25589625258a0e4c494d1261c09e2da8b662ef804e18cc01e18c8e16397463309f82a2611453f4ad8e8e02792aa4ae93ea42787121c5875a43f867a0668646007869e3bd89c6048853d0b8c04a06182e208c41fb05592ba051967a4ad81fa18c809e0078056014804a0138f8a3dd942e2ef909e1d6898619e542f59e853a0a799493fed4864bf963647491ce41a877d261c716191829e14f46333e58ffa5a0901e07e8b22051967a2da8632007804a261853d18cc0a602a86313fec1461b39679261cb220bd41fb055814659e92aa2da8f96652801a0058b2240782aa18b86be1ae87a61738e823a28ef25ab8b06377819224d8716210859619e4147051968e2c8898659a81fa59b813e491810e1b696822a4c2aa407862e2d9942e2a486ba2978f8a3fe542f2728ef240386b92a4cb06407985907eca9207e52a3340843212f4a930558152051968e261966a4aa96a250b96863d892a22a482aa6164a9359c92b65a7889659a81d234a980a493895652192fe4f084c60c096365398b6a5b68b224aa96a24ae969a2dd8e5e35f943a3dd8f8a4748e8e41989ae2ef8b062568a362a4543b3ed90023a489214a8c8d623e88f659d96820a9901e4a8542f054967205581465a3898659a980a0f18b224ad969e22592aa5a8924e2da89d245886da5a0901e50e895623e96760ae942d50ec15259c8156051968e031898659a81d24ae969a1b6968240783c6274916231392b65a78d2a6028b222258b6a521948a52392fe4c0930a4f093964d684be0fc82de09084fa59d942f3779895261cb22135834708082860bd4147055834659b980a05496724ad969e3e5968a34a88964aa96a24ae969a4938b7603189865a18c4e4b696823e281454ced1fa44c52db3fb88f6255948a4c094ca66592d325594864bf963647391d241a892236c877d051d3a6051966a135828218b933a1ae41474e981564ae969a0d1966e26196863138b662ac992e602815259c92b65a78f965a28d2a22592aa03182ce07492da05180a602792d21b052db26193a605592ba2d98ab264b92aa0148f763a385ba3bd85fa1e890fd4b4d3a649388d62559486522948e4bf93024c293c24e5935a12f83f20b784fa59d8f76247c91e3a351630059899261c986055834659b8f965a28ab205496724ad969e22592aa5a892ba5a6924e2dd8b6a2d980c65b68b3e04e81163d8966a28786da26389ce3bc96823ae8ee218b8a131ae86b609082a2235967636f94f5261c1560d1966e6028f96175815259c92b65a792aa5a892ba5a6924e19290462dd8b660318056261813a3d88976284966a1b6968218b93a63dd8e8e16e8ef61ad87ae43f4987256968a34a88965a189863138e9245894c653294ce4bf93024c293c2539948a4e689560fd88e2)) (q (ReplayFast.packedGroup 6 0x59d8dca5a44e6f39b9691397ce5e5a44e5b396969139ace6a5a44d7746c848a29b8d75231d1b219288c544ad1b2386904647d92c540dd1b244291f641192bd40ad1b247d8e1a44292c134bd6765a6969e34b9691380d02a40d8e8d152c55a1528cda380509f1bc86e2086d66a086967d410d2964249165401d1761c34ffb31287fa38c8f9744d8f935548f7f58196013b2d2421eb923538ecda238b4e1348f924247c90de4228f4e3a341f3466919e07c908a4238e8e2dc8c5e5ba41f364181f25e74c7331c8c5a2dc4c87321966d383c80e0ce8421377d06e41a96b5350d06e0c38c3e0fd986a44e4d374c494292fbcf7e59f4bc723e825a36f852d2eac302104c41259b4b3f260912e44a87ee30f81ed2ccd1ce4748ac745d9172260d06e41c81ed234c1864bd48cb1ae80ba15246c30bf821618482f907bc1ee1c346bf3128e2d1aec54a1558bfe0ef46933e48f965a7968a19ecd124968e2907dd54a554931a4c093d64e5852207d83e916cc5b21c481ce1ad8633027819a007460718185fa0148599105ce0e2db8e11100ce8a17186b61b0819a190413304c96750b8c8d623c814b1529675051c04a08c41230488b4a4ea81222d2966a0518e522cf8d4a3508baa2da840249186925a68632105814a17b85f2203871e1b686365a0867a0b890561ae44172da81462ea812239484021a4969a18c924635296722d2966a350968a0748b662cf8b2264b968e5a18e36351969e2eb8b960318416225927a1af88d216185ea2328b962eb841633a8b762da8b6659d898209687ba0b793524bf96366148ac63bd98752b1cfb63ff944e5a848d30518baa2eb8b6a0488e5210086925a686321af8b662e584164918b4a59a8e3623289821ec85f9232c39e1c7853e61646bf15f87691a4c81a63746330488b4a611886a10092460518d4a59c81222d2966a350968a0748b225a38e362d98d465a78bae2e58cea2dd80c618b863259d825a0b7935a4c2948e1a486be1f085ee65896a223e927a25546bf2eb8b6a2d989821c688c91a4c71220398b118cd24618b886a05683c659c8b4a59a8b225a38b3e5a1968a5a780c60a8927a14f88ca1c8863241586bd18cc63213d81d2235892a5a889561f386924ef93c24f293ce4c692fe4c2930e593935253194ee59182de61482522cc896600392e64bb92ea4bc951a55c972a60096f51a4c1d213184be1a482de4d493564bf930258d94ca2349122151912625996c51a4c25210189661a492fe53185462348a93590930a53b8a95234d73a47291760ee469353996366148b322a194c22b18aca65f46330749486522948e4bf93024c293c25399636532935a13198520b782522cc8966101453f0a8846e2448555100c1460488e522d2966a35296722d98b225a3966e35084025a68b3e5a18c4e64b8e361a49689100c1460488e521008b4a59a8baa2da98de20496e617b985a476862a61344030518d4a0488b3e2d28d42458966e59c966a394968a0748b225a396862d98d465a78b962ea8cea2da80c659d82c209682de4d493564d692fe4c0930a4f09396523889663684be100969a63788125b985ee14f89561b6925e5a0995a5a8453f23588f214ed50e5a04403313927a635413335882022344123048863227181310d1d3124e84133048863241896a204886320518b962ea98a64018f764108ede454853e5a641232a4813259b840259a81225a1814635296722d98d465a78b962ea8b762da84d6080853a0d18bee5a88e162f1969a4ae880634d8f992a4ca922fbd2aa2714a930518baa2e58a922fb969a100966a1358346080853a04c966e048968635296722d98d465a78b762da96a23858bc52fbd2ba4594bc713583465a3820233a80c64948c4e2fb906260282f622582822f14bef4148e692f1d2da5a04bbf10b842a12a4bb30db99692a4c63227186320518b962ea96a2620853f2d98146351969e497967a04c966e1fc8d4a59c889618c840259a81225a18d422e58cea2dd8b6a0318f26313853e2a496763b28d7e37782f65a3804a080814e4b680a2029968247a93a63ed8e9263a4a9349788fa255948652292fe4c096364e59602614815644d90b20544a135468b6118cd67a04c966e100966a04896860518d4a59c8d425a28b66351969e33a8b762da80c649392ba4aa8e3a602969a5a888963c98c4e14f82f606c804a080814e02880aa2c0968e4b696825fb8956521948a4bf93024f0939653284be0fc84262f38632153453f59b9686313967a3c9967222580c609082e214f967623e89565229302580913642c8a1114fc29a14f968d284c8fa60b8ffa2554133100966a04c8d62046967a08082f65df9949247c67a3e2874616544030518d425a281225a18d4a59c81d22d98d465a78cea031889662a92ba38e969a1009486522948e4bf93024c293c24e5935a12f82de1098242247966e6028c4e0fc836213e854f1539675100d8aa4aa96a20518e3a4938d4a59c8b66351969e2258d42) (ReplayFast.packedGroup 4 0x8b42bf19f84f60b382bd0bbc2ee59a45571559675157c55e59d455b15696750bec2fa59a4b0b2c2968d262ca6e262435f122835d0d6c3c60d64c5f5a18c5e5a64c575a48c565a643b70ed96750e8d6760e8966d355d68a355969d199c66659f48b759c88b659f48c359c967e230969d089d67e0899671086c21a59c42235a2966a088967d084d66a084967d385cab247d84f638542cb19f8ab213d82c90bdc2f659a42f30bc96690bfc2fe59a4aa72a996892c5d68a59a8b165a342075a2820659a42175a2821659a4b2f5a1966a2cb96892cdd68a5a48b3659a51db5cf96952ced69659a8b3a5a2519b5a697865a44d5f5a78d5e59c4d5359c969e3549691351d69e3519691392ce4a5a44e53394969134fd69e34f9671353d68a59c8d4e5a44d6746c8e1a29b8d6535cd1b21228e1a29b8d7137cd6a237c968d373d68e3739691374d6a2374969137ed6a237e9675371d6a237196912bbcaee5a34e3738d9691381ce1a13d8ab238144172ac8e1a47d84f610551673868ab26454e0b38691f613d8e0937ad67637a968d37dd67637d968d37fd68e5a88dfe59d4def5a88dee59d515348a96a1378d6925a88de259d4b835a48b8259d4dd759d8dd65a44dcb))) (q (ReplayFast.packedGroup 2 0x6199669046d66a046966d04bd68604b9679049d67a049966d07ec1fa5a1411f59e811e59a410759a810659e414317583c60b38141165c5d61654a5f297968d299ca6e2994a6b2ac8a69296ca5a5a34a9f2a79689298cab229b8a612a6ca9a5a2423b192848a29b823908bc48a19282ce) (ReplayFast.packedGroup 0 0x4dd68659a813659b51eb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(30,17622265768461),(62,7751509367396491),(65,18423238672),(68,27017942153),(70,18422706192),(71,18422714384),(72,16591648807561),(73,18422714392),(74,10071470818210830),(75,18422730792),(76,7330258437345822),(77,18406715408),(79,14682547043711500),(80,4829485113553425),(81,7188351508878473),(82,13077409504286),(84,919389259440569671877175356),(85,5048294877796512264),(87,67215377),(89,53702323252),(115,4294124268992942734),(123,3172514652515380),(124,317530399303340698152680911017),(125,854560307323421967531907592),(126,18406723608),(129,18961176592),(132,18959587344),(133,18959603728),(134,18936248336),(136,18944645136),(137,18959587356),(138,17624591605421),(139,4970497480866321),(142,4970497489263133),(175,5040866494004753),(176,7258857692533897),(177,8494918816572046),(178,5040866502401567),(184,10602969333295),(187,19095687184),(188,14312746848272),(189,27954583568),(190,27954581520),(191,27954057232),(200,9024136248130686),(201,12047287130248),(209,221977),(212,14251947004433),(214,14592727386137),(215,14592727386141),(223,10069197438327815),(232,28896410648),(235,54897675268),(237,28896464414),(238,1623340277273474570),(256,4295567516922371756),(257,1515040714233744388),(259,207637),(260,14863578501144),(261,15341514432031),(273,53823933444),(274,425548912871452815135750),(291,7088653),(298,2044411414842372),(307,13766483842697),(309,22720877705),(320,29399084),(334,6697904502283310),(335,15280868507275),(336,51810667524),(337,5912988070127366664),(338,2346779266264619363470),(339,15276432759838),(340,15281265650718),(341,15281265646622),(342,15281264598046),(343,7824008013224990),(357,15692243208233),(363,1839513059391458822),(364,2198591731277502943876),(366,1805117620769580325054526),(381,8775708075436056),(384,12666706923560),(385,8034705424339622),(388,21378702980),(396,22988788356),(405,6662513973088934),(408,16380780420142),(409,49632812),(414,12393643151506509),(420,12401483622171230),(430,3429150219627994246),(431,12393711334112281),(432,14321207550600),(476,205679),(479,2292235123427421268),(487,43623386116),(511,17002473270918),(553,6993953683504388124),(557,25414621212),(559,34006723741),(560,25399679004),(561,13012992850477),(562,3429150770055426190),(563,33872500892),(564,19230167686),(583,2226225888821950617732),(584,307658572005599719628240952),(587,17347430952652),(588,27283229828),(604,537775405935393855628718225),(608,2256065174988944438),(609,14314224556062),(610,15696546564173),(615,1108916312180607980084),(623,221983),(625,17626474848429),(644,53710728276),(648,54910282804),(662,29446968910),(663,31594452558),(664,16109670276685),(665,16109670306893),(666,16109670306895),(676,26194488887308),(678,54892108),(679,53287500),(680,14316375712396),(681,58040908),(689,2292235125982014518),(699,29985445454),(701,9058968553475214),(704,2051523063658585857162),(706,8389164251290702),(709,28071991312),(715,28071464976),(716,1795682147346167235115062),(717,28076709904),(718,28080904208),(719,465775531195092067991002049561),(721,16380781468718),(734,6020685854425256462),(735,13097123361897012),(736,29955759134),(746,14863575298069),(748,1624253486774096900),(751,974609241063820292),(753,10071468402289681),(755,5912387875024154120),(763,61708844),(789,29181669472),(791,29181669448),(796,30256247449),(801,30255976984),(843,9021509580406814),(845,221999),(846,53849148516),(847,29719590940),(848,605618014719164458217992),(849,29718280288),(851,29687322652),(852,29694672924),(853,32544812),(854,1568675774563251545970694),(855,29718018076),(856,20573394057),(857,7790755564536397),(858,136415634237830367552542088204),(859,32138698366),(860,15203807042077),(861,7790755564526109),(862,11547563981557256),(881,29988027488),(882,29988012062),(883,29986963534),(884,29986978912),(885,29986963486),(887,2292234988274635866),(888,29963632670),(890,29988002846),(891,29988027422),(892,29986978894),(893,29986954270),(894,29986978846),(895,29963623454),(896,32137911983),(897,7861124569800223),(898,7861124577673759),(899,7612285320508040),(900,1211282345940084067499196),(901,7861124577664543),(909,29988594272),(910,12393712139415583),(911,195405),(914,29719110240),(916,34551997024),(918,9022484563206240),(919,15285308465248),(922,17622039109728),(923,17621770674272),(946,9024756338244791),(954,9024411126037630),(983,4620675245182123167),(984,27022136457),(991,215929),(993,8986263344196750),(995,6886012574026480687),(996,193377),(997,6363594604396195896),(998,8777846453813976),(1000,217929),(1021,217969),(1022,2310108441118816281),(1023,34288819940),(1024,32409241807),(1025,10775162042215476),(1029,3736566273453140),(1034,17677984002657),(1035,1840993006346082891),(1036,34288289967),(1037,17677984002673),(1040,8989434387198133),(1063,41228841),(1064,12428896248051772),(1065,33350338709),(1080,33485074046),(1084,2163772438990573592),(1086,60410027),(1098,17677983998561),(1108,34552512126),(1110,7825251418840142),(1112,13764334261897),(1113,7861124577673807),(1126,29316411488),(1142,32563276),(1144,879977378404124770245769),(1145,12428896249624636),(1146,18422730768),(1147,2301041270160843166348),(1163,25682853422),(1166,9024412203973758),(1169,22722974857),(1192,5120493484737575436),(1207,203523),(1208,14863307436601),(1214,209703),(1230,1776792681344323137876024),(1239,221969),(1241,193359),(1242,193353),(1246,9024136239478398),(1255,219929),(1257,32409241775),(1261,207643),(1262,209691),(1273,219935),(1283,5912986970615722504),(1284,221993),(1304,16866917567108),(1307,1353181054724506241997832),(1316,1182287159739065052174),(1344,217935),(1385,3736566252440580),(1387,3736566265048116),(1392,808082850404388673848381966),(1413,199547),(1449,1551944902757568103354948),(1450,910879564280494610762477654),(1451,2199385739962076731590),(1452,5912987798472002628),(1453,2292094111598031956),(1454,31048096808),(1455,60640881),(1456,8742728900620951),(1458,2147696897981720599),(1459,11267739476850232),(1460,354278422575428178042116379652),(1461,12393711870980125),(1462,30256247497),(1463,6777679135236985400),(1464,52234333268),(1465,33469067945),(1466,4620604806776583352),(1467,6168900087915148),(1468,171807),(1470,213789),(1471,19602256214104),(1472,17626474860240),(1473,17626478011088),(1474,195425),(1475,157463),(1476,32126358152),(1477,9024412203990142),(1478,1551282683235544582),(1479,3172514639907844),(1480,3250397076804450926109),(1481,54360804356),(1483,54251801700),(1484,16589357122173),(1485,17626466180720),(1486,3507191694034811525692),(1488,215881),(1489,261294782752106247474886503308296),(1490,3250975790524800217119),(1491,17625260322936),(1492,195357),(1493,7332597852346504),(1494,213837),(1495,181069),(1496,9023791304904365),(1497,16453000598152),(1498,195449),(1499,605618015142687440664632),(1500,3470298135242162352184),(1501,66446054),(1502,2641042033857525202458),(1503,23526186628),(1504,3172514653301789),(1506,9024756200618192),(1507,3428904683723088495),(1508,1624327023068713990),(1509,7755632536000651),(1510,1624323718078796806),(1512,34275682479),(1513,4620675452416916655),(1514,9024618767174328),(1515,12664555245592),(1516,12662643370505),(1517,4620675451340568254),(1518,1211282345940087155817647),(1519,4620675452413507247),(1520,66439724),(1521,4620675243432574127),(1522,8776397562126984),(1523,4620675246658531006),(1524,37470383188),(1526,12942121703468),(1527,11704359483933),(1528,8987504599981713),(1529,1182883855359129188383),(1530,7614145589743749),(1531,7822976682884671),(1532,211791),(1533,1624327501544697350),(1534,181065),(1535,32405561928),(1537,3525638437626681007678),(1539,20573393448),(1541,50166457),(1542,38929),(1545,925386674133920017272044598),(1546,9021517646336112),(1548,1623340277272950282),(1549,24739647528),(1550,31586604590),(1551,222017),(1552,9024411930818684),(1554,5393536753398329),(1556,6849983639431985212),(1557,29987812052),(1559,9024412199779454),(1560,25374692259928),(1562,193305),(1563,9024411126004799),(1564,535930187172212380676),(1566,213885),(1568,17624991887480),(1569,354278554875584761215648797700),(1570,307658590018375204848544266),(1571,211839),(1572,605636534155874007022652),(1575,4620462418275692727),(1576,17624587131438),(1577,17624587148973),(1579,37201947732),(1581,215833),(1582,164633),(1583,1181710628337900591112),(1584,34560926328),(1585,17625267679352),(1586,220001),(1587,1182342331037826709560),(1588,2309262227325614136),(1590,17624991822361),(1592,6849983635528903189),(1593,2051450371021812084881),(1595,34288230478),(1596,16378096065582),(1598,896291518839377375754),(1599,217873),(1600,181009),(1601,17625670332088),(1602,17002617454234),(1603,29772729579576),(1604,24275171440696),(1606,2310318102614389782),(1607,1515253886216055300),(1608,1126084831093975389904010),(1609,170825),(1610,51823275060),(1611,14733669404297),(1612,66445868),(1613,32401334856),(1614,14502018430830600),(1615,1624327502081046026),(1616,1117850712972321888264),(1617,5047132831447527958),(1619,63294669),(1620,2337861151291330572825),(1621,34291966672),(1623,33469067929),(1624,8988600481698982),(1626,831655679209665991684),(1627,5047133793515999239),(1628,203603),(1629,63505),(1630,1623338487206382596),(1632,1551944613963553055969286),(1633,32563217),(1634,11688164568896012),(1635,52884409348),(1636,17626474848334),(1637,5912987110070850056),(1638,458938206234491289345032),(1639,24605645864),(1640,13800536194722870),(1644,27955369999),(1645,211743),(1647,25414941228),(1649,1624327501274688004)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s700452,get4 s700452 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s700452 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59d514b4529699201d69a2019679202d69a202966d204d69a2049679203d66e2039679205d69a205966d206d69a59e881a59b48bb5a788ba59f48bf59c88be5a748ab59c88aa59f48b35a788b259c4c8f5a1969a323966d164c59259f458759f858659e458f1639679525d69e5ea969917ec5fa59e45ff17f967915fd67a15f967d160d67e1609679162c58a59e545f5a696e659e544f59b980e59a543b5a597025a8542f5a596a25c1969d0e9c3a659b49b726d96850eac3aa59b49bb26e9685270c9c25a3410b5a1810a59a410f59b810e59e410359b810259a4463118967111bc46e59d447311c9675115d67211596750a0d6820a096690a3d6820a396690a4d68e0a496690a1d68e0a196690add68e0ad96810aad6820aa968d09fd66a09f96750a8d6820a896750abd6820ab96750a2d66a0a296750acd68e0ac96750a9d6760a9968d0a5d6765a0829659a4d4b5a48d4a59c508f5a6908e5a74c7b5a18c7a59b4c7f5a68c7e59b50ff44291f643f4ddb5a496a2376968d26ad68e26a9685295ca565a34af32bc968d26cd68626c968d0a7d68e5a0829e59a500f5a3900e5a5542b63b96a1407d68e5a5901e5a042bb5a396820ae96750a6d68e59a829a59d501b5a89682406969534cd69234c9671379d6a2379968d370d68e3709691119c46659c53eb5e596712abcaae5a253d75a8969a5e29691398ce625a44e673999691321d68632196910ffc3fe59b4c6359b8c625a14c6759b8c665a64c5b5a48c5a59b4c535a48c525a153c35a196da5a44a1b2869685285ca165a14c8b5a69692322966d31dd69a31d968531bd69231b969931ad69231a9685320d6865a48c825a64c9738683c62748c95326c3c6386910a3264c9338689d24428c91453d14e5a64f9f59f8f9e5a24bef2fb96894ead7665a151df477969d475d1d65a74f7b59f8f7a5a753a35c49679197c65e59f467319c967d3dcd6963dc96893dbd6963db969d3e0d6963e0969d415d0565a54f8b5a58f8a59f4f775a58f7659f421f59c968a08796690b9c2e659a466b19a967d196c65a59f44db136967119bc66e59f467719d967d082d67e0829671080d67e0809669134c4d259c44cb1329671083d672083966907fd67207f96694dcd69664c969d2c7d68659a8b1e5a3535b5a5974a59a4b435a496862d096694c6d6925ff96954c4d72259a4b1b5a596862c6968d2c8d6965a48b225a34b4b5a596922d296692c9d6925a38b2659a530f5a5993659a4b2b5a5966a2ca968d489d2265a84e433909691414d0525a54e473919691395ce565a4505f4179695416d05a5a54e4f39396914b2d69663096a14a9d69a5a492a65a852b35a6969e4ac96914a7d6a25a4929e5a752bb5a5969a4ae96914abd6965a692ae5a752975a8969a4a5969d4a6d6965a8929a5a7514745196994aad6965a892aa5a452b75a596924ad969d429d10a4294c9f44289d20f18c9d411d10a46c904638692c9166c64a166423f192848a0b38a6e08f42331228a6e0b382314c2d6825df966908dc48a1928a6e0b3823540fcab241191f640f510747d9105272c9d227249cf2ac89cd4c0d6965dd969d40cd6a240c96813ecc64a46c904629b8fb13e9d1b24118a6e3e94faf46c864a29b8fad42ad1b242a4b072c1968d4bfd69e5a897b65a446b71ad968113cc4f259c52f729b96ae5a351ab46c91a946bd1f646b4fab46c8a6e19290463ea524b49296a14bcd69a5a897ce5a452ef5a896825a397c65a44483122848111fc48a13d847d11ec4f612284794bad6825a797a65a844ef13b9671139c4e659c44df1379671138c4e259c44eb13a9671190c64a190467f60e967d18ec63a59f462f59f862e5a0463f18f968118dc63659f464719f86451abc6ae5a046ab1aa96811a7c69e5a046a31a896811a6c69a5a045eb17a967917bc5ee59e45b75a085b659e45cf17585cd172c5ca5a045c31709679174c67e17445c7171968116fc5be59e510344291010f0c4f60f043bf0f183bd0d5c3c612283554b6d6a25e89681233d1b2122864a233481f44283c620748af5a788ae59f462b5a0862a59f52d35a8969e5ef9681469d1a65a8446b11a967111dc47659d49175a889165a0493747d84f624d46a71a9968124ec67e13d91f624e493f19f84f647d893d24ad6a259d892a5a0491b5a8891a59d491359d89125a04aff2bf968d2c3cb0e5a34b132c4968d4b1d6925a8966a5a097e25a34aab2aa968925ec97a5a1497725d968525fc97e5a152c359a977a5a052bf59a978e5a052435a597325a0460b1829679108c42259b441b106966d107c41e59b523f60a9679457d15e5a65157455969928aca2a5a152375a696ea5a74a27289968528cca325a14a2f28b968548ad69a5a1966a5f29691287ca1e5a15063418969547cd7c25a7414f0f189d2175814d2d3ce1a2ac8a6e41189d22d34b5338682ce29b89d22ac8b51045d686045967904ed68659a813a59e42eb0ba966917cc5f259e440b102966d) (ReplayFast.packedGroup 6 0x12c04a08e586758699295ecc0c65ec45435868541616ca36339584f4199155612ca522d8997253558470a98b0960ecc8a39b582f455974e4238c95607ca1e6078a2d60acffe43791a248e58230b39061607c056262581313a84e60168e01603c7c260d580b28b8a323b88eb63a3580360d87b210657ff03180ee20098353acd3723448501334ccd22c14a7329c8a011d8c7623ac85995fbcb0e2c18cd229957eb12285fd5f8d8f2198884e19057d31ba97d15f5cce212157d31be97d1572c20a089801d556d55a572904d5f4d81a3449371234c09e23457cf1818eb217e45d73ac85d55f2d7d20e446331ad863219847bf3b7983602887bd5f1c25a2b957c33238a2d5efc57e20386015eecee617355cb55795c94afcfce4af57b726c8a2d5eace9e47453ab4ea90615e9d24e49b92924a1942d5e8ca2628b8b9a262579f312978d5e5d42a2c3578f51786095e2d172473578737f8b0d59dc20259d577f37f8b09509d63a509577b4ab90615ddcc0e3108a315d9cdca31c57632ff8d455d5c3a2154574b32298815cfd2360fc573710985295ccc18e007572b2748ef55c8c8d648e571b3108c4a07e47535ae87515c4c0a61744d5f3578d3e2dc47531d0875217e474f1d3876217e570f3e08f615c1c8d623d88fa0a586614bdcb6e2f992f55bdc1fe083801d3e3cfee3e356eb1d0875218055735ae9301458cdee1204f531c4871651896ea1b186ea1bb91da4c08f825ae90125bb874604e84d6513828263c866206888d65bd888e45890622d28d1655c9702424945e4558f5243757031fe928e634516349392ae4ad87fa31091615bdc8be07f84dd1d1c5fe1d198355bbc74a1d785f95bad46222e91f24dc8f7a15f8e8e1be86de5ae969e13585fd5a8c2124c2569f18b82025f6569b1bc930e5a5c6ce575569312286095a3c9b22c3568749890b248850eb2a5895e43a568326380c159fd3ca53bd5c653b567b64082dd59dc212135967300785b617f566f3c0913559ac1b20bb543f0a58b4548dc8e223b88fa5c651f7587943e1c351af0e4970e1c3516334598d143aca962a3896240b4f531c59462517916247d86ea1bb8f524c08f6246b96ba48d90ea4188b6a60d930e2d28c9651354631bd93a71b8937147dc71645886ea1bb86e24c08f625ae923643a906260d85fa4c38b4a51387523258b9661051634dc8f7a1bd8e8e427c57e386d6ba17e4c5f3178c762dc4e031d98bba0d64ab35a38e025a0454b47d8ab2386854a59d50434279671400d69a5a790425a84ecb3b296a1384d69a5a88e125a741f35a6968659e969e07c96a131cd66e31c9691383d67259b8e0e59e45d71759461048d69659f81225a441f738681f53d8d6964e9968129bd66e6579699122d6863d896790b1d69259c967e59a82c65a543535a183525a342cf5a390025a5414712282ce29b81452c0d68e29b8b01274cab2274992d0f1c3c60b389d24584fff5a88ffe5a54f9b5a496963e696991aec3c61ae9675232c3c6232967548bd22e59d453b14e967d16cd67a5a085b259f4af75a58af65a0568b5a5976259f413359a966e04c967d491d69659f98a65a3422b5a5967e5a3822a5a446935a5869259f49c75a89696271967d3d7d67e6489679192d6765a48f5e5a844035a0864a100491f5a5967e175891d14fd68214f9675044d686044966d181c64a18196791b0d6765a286c259a44f759b924659e44cf17589d20f184cd0b0c2ce13d8ab20b051ef5a6967e47b96795b9d69a6279691073d67e5a081ce59e4f875a396a25a08f8659d44d759a84d659e4d6359a8d6259b40fb59d80fa59c4aa359a967a2a8967501ece1a01e498759b898659a47ff0f187fd5b6d68e59a97565a056c759b968259e966a5bb96750c9d66a5a0832659d497359a968259d967a0f1897117dd69a17d9675478d67a5a0967e4789675184d66a18496755b0d69665396895abd9b259a564f5a596a2655969d195d67e195967958dd68a5fa9685580d90a59d55fb5a897365a055d75a598a259f55735a5967a5a7995259a556f5a599925a8551b66f9671543d9065a654f759a83c66399675539d6825fb966946cd6965a099625a8492f3868a6e46c892d533d66e612966935bcd6e5a3500b5a5900a5a850135a590125a050235a390225a850275a090265a8434b0d296710d3c34e59c50eb43a969943dd0f65a850ef43b9699437d6a24379699116d6721169675117d672117967544fd13e5a651434509699425d0965a6508b5a6908a5a7453314c967514dc53659d46b31ac9681439d69a43996a10ecc3b259d50935a690925a7509b4269699121c4f6121433759b833659c433f59b833e59c433b59c833a59b43430d0966d442d66e59d910a5b0439b59b839a59d43fb0fe966d0e7d66e0e79675200d67a200966d2becafa5a349af5a189ae5a350e34389699532d6a25a7969a5a497ba5a0519f5a8919e5a7503b5a3968240e96a148cd2325a851a35a891a25a749275a88926)) (q (ReplayFast.packedGroup 6 0x5a6cb3a5a682f560ac6c6140577700480160b2569b2ce85025a686c64c2569b005969a0bf568f35882fd57ad42a37f968d2aad57e04296c22aa9909166c7461664a9f5b0900a1408b3a3dc86e21b196ba57a8216081930a5f849c32a7821655f9576270569b1b884d5594c99258ec8de23a8a2257d90d9587c29a5df561b31281365dd560710c842e4cc962246591cd57ac6e21b195a1571cb0a1b1829d56ccf3a47355a30bf82f60a084d5316cc5a39a559f374959b3718b71385cb662da8b9a3858e5d565d4da507558b439974d561d6ba17f55470279545560c6b22d18ee640f422f004801a08b8b160a481060be557f085820600750230ad85b61984d6f35b90223a3557b54795f243544ab14a852e10a842e0da84a955dc2920a1801d55ad7260eb972e4618b61559d2663688e292e1cb8625b4df34388df25c5555f3c38efe34e5547015801d550c2f60bf82920a1953f47a801d54ecc46618904d54dc2f60bf828613550973098c7b42d9135318cc7a3188b7102fc2b619880be2c3476b16390961da41f34a581f143dce8a43d55333a0982951fc6e25a6537751f93754ffd47e4ff542351f9421547d54654754db55194d952ed54652e54ab55194a94d2d5464d2534355193414e2d5464e254b756c94b550dd5b250d53f756c93f5506d5b2506540756c94054ccd5ea4cc470f57a870d528d5ea663549b57a94a14fcd5ea4fc546b58794694cbd61e4cb400f587800d519d61a519473f526873d4f4d49a4f44cbf5578cbd541d55e54153cf55793cd54ad5c654a41835718181026d5c602640475718045544d606544544758194451e4d6061e4531758193153d2d63a3d24ea358e8ea1516d63a5164b9358e8b9120fd63a20f55275949525548d65254854535949451510d652510532759493254c8d6524c8530759493053d2d59a3d2552f5688f4954ad59e3d255275658f493b6d58a3b655235618ed93a8d57a3a855175608ea1544d57e3a84e7f55d8e7d51ad56a39f54675598e7d32fd54232f545b54e8cbd515d53e32f545354d8cbd2f8d5322f8544754b8be1510d52a2f84b935498b912d8d5222d853335458b614cbd5122d8483f51a883d4c9d46620f479351687914c8d4561e4473f514873d1c3d4421c341834cc81814c7d32e060409b4c980994c5d32202653074c580994b5d31e02640474c18045003d2d60034257095944507cd45e07c458b3a085895b9cb6e5b95703312970143dcb6e43d582b4a69829384d29638447bf16f87bd47bc75a47b4ffb4a38ff9532d296532535b4d68b494b0d2c20a557ff659995d03cc0f25ff57cf4b2956d59ac1d659a56af09696ad1d3c74e5f354e723d94e5100c71a10054cf1fe94cd490d2824905a274b289c5688cb1a4914d2f4ac8d2d3e1c2ba3e153d74a993d55a6c6f65a652ff4a792fd03ec1fe03e52f34a992f11ffcc0a1ff5a1f2c18b0a37d89c9686d0fe3bd5a170ab801d270c9c22c15a1313c84ea0cd84560075a0f0a9801d43dcdd243d8855682d1a2610596b055996a0fc5a07198819a1905a030db8d9614b459b16685fd67fc36214b59fb1e584ea13c88521d2871d4b7d19600392de58859f710a99d92facbea28950a761090a613959f3131852e0f299d967bc4be14a99b64ef4a932588a9261459eb0c184c5679c99a28259e36498a0d677cba20d659db0fc83f60da83660c2830612a4d5b3568a8d2ccd2522cc59d742e9135674d9ce08582064c28d620be59cf0bf82f60a08d61672cb6a38558b33e08f62418458b5ae85fa60d860616286314e5c5224e596064f756eb10897ae5ba8bf216d83c14e0d5ea4e04dcf37398b231c59c33108e3166fc2aa00759bb04399b316d983566bcb6a32459ab3b18e7e3cb9566586958d669c86a47359932638a2565fd2763448e31529d5b2529479f1e7896965cd1124864faf3a28e823eb58d347491ce41a906e1df413304c995d372cdca634595f0be995e0bf596704291ea184801e08082f5658caa264d995f0848611653d95635882fa65382fd656c212007595708082860bd551f5478b61654d072474594f0848292007594b2a38a4228f95a564dc2fa0bd820213559331f5992f0da83f164ac982474592315f97d9645c336137590b26e8a25641d7da13784561914f173c59771511c24209698f22c38b0618b8dc229952cf0fc81560fd836a0d9800e4b392d6586961e4d895e6436913241c906e0cc45cb17298f14b9ca8e2a58a3e290896225995a51a4cda21a450070da83660db800e4b592e658795b257994464019825640d6fa4d458f75b08b3a404906163bcb22407906163ac09e0b258e7635919a34c98df3728e65635ce6e39a8d4a34c98d33758b71630cdce46698b334c8dc23994dcf39b8e6a3528d323738b7162aca3a290993d629cc8228c58a32e280420cc544b512870d627d35e592589b45598973a990a9613d84e47448575c5832221591a961fc4ea139805a0d658770c2830e4204d6b35a8ae9) (ReplayFast.packedGroup 6 0x6eecd620bb5bb739f952b45b8a3e3f59529674c2fa0bd810a5bd596761491ce67491d13e5d0ba65946bf3128f961af585b45a985921ec87a12f5b9f12f9b9e1315bb309181b60b744c361981664d8844629081be2a1895e277832e2b7816e1305baf2ca994d099cfee240816611182662908ae56eacda23668b2a6e9c29a0be5ba31cb87264745b9f1ca8bbd6e6cc1e26490b65105b970e88b715d8cc8a0818b4a4ae9b8e5d88e6a3308d7560ecbbe12e576332292b260e976239a5b9323e88f60a55b8f2d292ba39b5b8b05b83b9656c2026565b870e685320079b8308482ed6dfd6fa5d684c62a1895e0cb5b7b0a5832605282020849a456ddd7ae1078ba23198b716dcc4de0e795196dbc33e31f84216dac21a23084e96d9d726547816205e8c2a257959738c975e2a1554723c827214a53eb4fa8cca330985d4fac4e24fa97d6336985d189cf46294959618943a723086ea0e952eb0918445499d19e61744db4a692e90e9c8be23084da07f96f635883a65eb86e22004d7b4c286612fbd23a2fe91011e2cbee3e78e8d16bd26655140930fc8d7a1e2809216b5b6343792396d7cc7642398816b3cdee6b35b5b31d9b5742398c56d4c71a1c5801a0a8863e69e97ba1ac534752893456d3c3f262d9355343c1a23435b4b47c8e8d6d1cf1e5a45b4330f83316c0ccc24594cc73318a65364cd86364951d5c4d71217e5a172358b453e4c2a268542a70a99b013c5ce1e3e48f1567ac11628b41c707199e96cfdaa639f53bb4ee8e7d06ec1ba6cec42a12f5b376358e6631a8dc96ccc0ae00749a726994b64db4c5b3758c596cbd15a683c2b26835b2b01084056c9d066618586f45a986d6c8da5e0c85b1f49d99c16c6cc2a5475b1745a91c56c4cfea34e4beb2fa8a312feceea2fe92396c3c30a5e6844646381656c2c86e5125b0711684e96c0c456153553f042953d6bfc3965fd937e0c4800d60ad82a5555afb0cd86116bdc0c60bb5af3184839a15341ef45d917207b49c31df9219240c9022705aef2648c2228248ff10b88fe14a4c573158e696bac0de5c95ae741a91c56b8c3b60305adf43791556b6d13a44c8f024365ad731f8b71426d0e24398b72426871d12ac52e0d984a96b4c45a1395acf37e8b716b2d16e3f5921d31ecc1e31e5ac741b8c3644e5ac342b91316afc99242d8aea48895065985abb1528be6156450341b8b91081c2061405ab732181fa28b5a976a584f16acc4f616d858617f58df1e5881d31cd8de31c43730eb837228857733c497716abc99a1115aab17f860a1e685d1081c6ea0815aa745b91cd32ad17232a91cd6a8d4a20df870d6a7d16e4875a9b3218e6d6a5c84612157870ae97855dfc2ba5df43775b8837615059bf0ad99bd52fd4be2685a9334e877e05990ba4865a8f34e972e284843e5c955af41c95ad6a2d8664d8832d6a1d06e2845a8348b81cd69fc242096922e19858631f091551f9c7e66185a7b48b82a22d15a770ce84dd69cc45606b5a6f26693052e7cb9e62557b35ec84c569ac65a17f57b3255852e1f097b1699c53a1c75a6300397264df944a0e4917642d9219697c91a249871d085d1360858a09696d1764725a5700784f6694c5821825a4f1db871d2fcc4225eb8bf20f05a4b49d96d51fad0721fa9139691c39a0074df737a8df62dc5a430e8855968cc3620525a2f16185f9674d072659d17645b95ad63dc3021374c932e88c9160acfa2282578b16d82ae19856c31c5881d2e1d72e52a8b855a6c99240556374e1913644e90ba42d907237781660e484421494b3b66e801d085cbd643642072ce821614086c60a582f61b88205551cd9a38b53270c383ba12e41db07699e93dcc60a1608611343c85a190420708582062ce84d61b04cf30c38d0e1314a9f33c9789085c2162a78f71476cfe25a14f732ce821660a86152aad6364c24a9f2ce8aa929ac6ce04e49c345d921d185c2fe0bd91ea4c242175a6982a08592ba63d421760a8a9e2ce86160878216088957e4c2888e5b08f7227086171408b3a5a6982a6738a9e1858a6a2238f734768dbe49888fa1fe8c4e2559486520948a61e99b662d99663498d022d89a2e2abc26210a8529185c5022ce982a0a782f2031969a68c8c4e1fe8a6a2a7926223e888e255948a62d9a2a1fe926223e888e255948a62d83f60c383f20da990a055948661e94824768d022cc951e65a84965129176185932529acb3a35395a267482fe0bd84ce551930a0a78aae0138f7229a8cde13859f367b842e10a9486520948a5be99b662d99f168fc6ce5135a3368c821655f95765b05a3b05589ea2f84d0334097895b0c1020be566f54796b659b972d270d6c240389c168dd13a377913568cc2fe0bd811a55d5a2f1fe9a2a0eb80d265a5a2b0c180e60fd4d2741b8d26474598f10a9799659c36e26490b6511569b476969a08782222238a9e49b88fa55f82063688d1a1b18e2a558983e25586e21f084d666c49c32ce89c25b0590b1fb98630c283f5))) (q (q (ReplayFast.packedGroup 6 0x3a2900e4108a26256806e25e806a018961a4bd8b725ab82be3ce968e2bf4f3b081900e3a28a363318cde13882063ce95950afd6ae2c69042289897a08180563a2900e4bd8b72586806201a895a30380160af8df62bf8a363318cde138928e565cd1607495950afcb1a4039042289897a08180563a292f62dc8cd25ab806e00580120af86f25614cd33348b0d5abcb1a4108a2601882fd5a3cdf6594d062023914e5a4561b2c69042289806201b900e01593c23708b0e0bf801600486f258682be561561b1b682b9410c01612286f247a4f3b4939061015ca2e0158a1d177c8964dc40d71bc86e208480d6177956260f89be553987a03a808e3ac94623e28f763a38f3a25591d21f087f64199add3cec016358886a22583360bb84de0909735035c5de5558fa2558983e26f8346553975a008808e08187f225586ce1bc947e1b88c4603d87d20fd83f20db83663ce8eb25188d5a035848e14a4f3b2ca95d51f1cb1a57545df023820617786f251f90421f140eb023926e36880ea66d954a3ce947e410cc4638b4f3b49b8da203a99b655285de08186f21f1c33600496f638a8cea34484f21b888c1177c2063458e2903ac6e23ac8206008926e36880ea04a852e1bc86e2084808e51f83621098e2a558834660f85de1f187f2680836a0d98c4603d89560fd88261cc944a58698711f1c016358833613797ae21a87c225545df552988e558983e36880ea14b812a49b802210a843210b85de11196264108bbe1f1878e255921a48888963ce9191410c7da2218955177c0ea04a842e10c95563e8956260f926e368852e023947e01f80960df838217789562259461177c5de1f68a0a6c69449304c0125bd833613840eb03a824200586f21b88d626e045e30cd80160048d625bd8bf213c84de1c68cce12140eb02380ea51f45cb26b930103ac7f2368926e00880f63118e2e55895560d1983e3e887d20fc83f6255808a0db9462035c732225887647d986651294b24d897266288262660408f081924e1bc86ce1b880ea4ab92ca23e8da2172867a5589556552834626f983e3e8988e410808e035801600885e2255888a21d8c1218a96520909af66ee8c461f483f20fd91f6619808a40194b24d882626f38331594c0220058206368867a55889be23e852e0d89652358833629b97ad594c8fa368820619e956226f852e04a954a6238d12680836a0d99006512961b10f9b65304c20603a92ca36892ae172867a558983e49388fa1bc89be410808e03585e2255886a0058346553975a3048d121b886ce5f6905e3e280525a38e8e0bc80f63118eba090829e4b083f6680848e43a45e300587c21fc8d620cd9bba5eb824267f40d741086ce1bc9651023c20603a92ca36892ae172867a5558fa2558983e26f954e61e88fa344924e225961a25580d617787c61f685e2282808e025852d594d30a41782f5586c20603a92ca36892ae172867a5558fa2558983e553987a5be88fa344924e225895617785da1f187da1fc85e2283895e2599b9e60e81be101504308180ea4b28da24ab85ca19e95563e8956260f954e61e96fa23e8d121b886f249381b241082020848896007895601d85de17687c61f69b9e1789bc9172cc121b886ce1bc90523e28e8e5868202084866a4c285ca007561b1bc930e1b3861530ac36a0db91f66684c131b88f75178cc2a30481ee47340eb1b88f766fa8d9e08186e21b386f24938eb24178e2a553975a03a85e2312961a2568a9606c99cd178c0ea6fa8d9e081924e1b88eb238a95523df956260f89be0d1954e61e975a3e28e8e3ae946241787f61bc8f1617896ae225965208680c60bf56af25591d2237906e41c9866288949e39f8a3e6f95653225888a21d821a1c39866288933e4d88e7e28f8a822a3803a62881ea0fd815a5a345e31fd86e21b388ea2558896086965217887d267356535ab913503adbea367820649386e23ac8e2a5548f7e5558fa2540956260f89be553975a3e28e8e3ae946240a905e1fd86f23c98c4244d9bfa1fa92e659481b2255887603a96af1e396ae14b40eb3c99bfa493820647d944a5799bfe03a9af65c98242290852a0588a8d594cf266fe87f644d88ea23791f651295e66ff80ea5c98a420988ae62b78ece5945bff66582156fec0d66795bf72b68ae602389a16fadbea40a94616fac6e23dd86f26fe929a22582061b3829e4078b2a1fd86e24939bf66fa89ae3bc8c42198997e23599116fec6ce0a78b2a1b8821a0bd5bf740782065e58b064548de62d1862e29945c71718b4618a871d6fcc9ae6fbcf766facf8a3a35be72a08a8e00e89696f8c42e547962a4655bdf5ea89696f6c88a5125bd706d972564bd99e60d47d31f4992d6f4d3860e452eb09392e96f3cb5625799816f2c966283475f09380ce0b746271d7835d05fc17e1895bc73678e2921ec42e21e5bc30c3951d6efc67e2d1585b03499d9105c24255d930a105890a3fb852a4878ae610998596ccc42210781860169b31) (ReplayFast.packedGroup 6 0x1b583c1119c21a0f082ee11986ce4c2446708682ee0f0833610897ae6b58c8a11988c254688aa0e787aa4a187ba1bd83360869bae0238d9e4fa88fa03544670cd85e214c441b42b915d0f0d44e206863a60d860a160858615f841a0869b6e0bb82fe184930a02c83c2007841e6dd8466319905e31f85be6fb4c7f54685d213a8eee35790aa455441b513881a182857e160841a1848bbb0bb9cb20809a45170d2ba2d2923d106d44e206863a60d9cbe2d98c7e1709cba4578bba6008419170c81a170983572fd44e206863a60d860a160857e161835e0f097ad170c5c26fb5cbb3bb9bed0f0c0ba1ec83c23028c66457974e42a92ad72dc60a16095762ca86760bc5cb35eb841e31f835d2ced066620463b20686de2ce881a51398361b796be66785b672c8582161857e4c2801e3a3871e18e8f4e3d58b4621481ad72cc81a5138609725c4c612f9c8a66359bf3ed8fca66f98f1713d1f2713508b3579c95339d08e422909243890de4398b723578e8e3d591d61c7846a33959e36788a8172bd29643890e62dc8d5e22f919e6105a0b22c9a09725c8be610489b226982b0c284c554dc6f60814b1760a8e2d1b9cc3a0c383f508bc22e2c582061b5829e1b9422f2c59cae725953608b957d72bcb160879535725cb167255cab0a782f9329d1c63299195729c29a23c829d728cc4e68d5c5b3c39c59727cef217f5c9b08882f1725c22254d5c933fd904d723cb8e1315c8b10c8ca612f46e708186e608882f5721c09e02a9159720d5de4205c7f26f852571ec6365f65c770fb98b64c75be310c9be1342cd0a47491c220a919571cc30a0fb5c6f28895e171aca2258b4cf710c8cf612f5b0f0c19b0d719c83a12e5c635eb8bf21ec8601717c29e0bb5c5b3bf972d715d44e0bb5c53182983616196ba713cf7a3a34b3b08082122ce5c4b41998c5526c33e0ce9a5e5265c4754795dd710cdfa2dc92966d6558b1fe915d400d0025625c3f49b928e4a1953170ed83e53c55334068f524b6930254c945e1625c3733b8a3a2a34fdf28f8fde2b95c333c18e7d015d30e015861170bc4c612f84520ee93ae0c79331681da061ad5c2b08186ee3555c2737191992dacb6e2da8c9511bc46e1c75c233b889c9139dc061395c1f3aa80710d0c422107834269155af44d91323c295ad706cf4e3e95c1709380ca0b75c1339f96d742e8a2143ed19e3ba923a3308cda43790e6610871e42290fa219527f49f96d508cc0120068231426d882426974d6b5cc666b54bb72ed8a295bac7121d596e9703c1fa1825c0b32c91c1118c4621375c0734c8d4a2dc5c0345b92156fac99a6a35be74ca81ca621474f4c08eee1d34dcf2c88dcd6e5d4ba6e55bbb2588a896e5d51e30e9bcd564c9662804f2b51a95923ca5b834ae82296dcc02a03f5b6734a91cd6c2db0a0815b1b2fd8a2d6c2c1d64dc4d4f33a8a8e3535af742d8dba48859cb0db90d53ccd46a5648f31216cb66672448710c8dae14a41a321681a2121558b562871d566d2f2566985d6b7c62a1ad568f204968d4cac1d260640ff150932a03f59ff4b686b5668c3660f9587323788ea059441b0f08419615daae281583b3c7904d508c36614b461f39f9422187415334981515fbd656487573718a97d93b6d0b23b6489f21f889e51256af21c888651255a73b180865694f9f3e790315a6c52a1e085211e2c58256187895a3d09e1e248af22b871d594c896355561b3f28dbe2ba55eb2e2804267155c72659699565cda23679039526c556156845e6e545cf1b385cd069c1a615752f700689b25fb45cf1bc901e044808e6838b1a0be953e04282f6063819269e98f22c1871226b85cd47acd122a54b9b28b8b9a289504304d9ba53ced6f60bd42b30ac95e9397ceb238c43fb0fe9b71370cdc20814df72e08e692f4d0b62f49221370ca2e048981d2bed2864dc4a571609aa9164c97e1648071044c11226b82be6fb4a172209b091b2ca12529896914cc53213742bf0af8b1a1ba91ea04489ae6e980120be82fe2be829e01790620239aa90afc2be4078a161b29bf20444a170af8b1a47a81122be82f91b4c6d23978d322dc46d33528e5d04fc13e52142bf04489ae6fb86ea0af4353114896a52693ad0afc2be2c6811226b89aa47a8a3225f897a3a38b723dd8a5637095c50afc11226b9bee2858b1a1ba82fa0bf829e1b18211044cb1a01582be04493c237086d23348afe2958e8e25f8a260d491e91b4cb1a00586d1379ccde13b41132c6801604486d340782ce25f8a2612286d247a4c63344925a38c41132c6805604491ea3188a262c38cd225e985501ac06a0138a25318c2be2c691ea3188a263798afd044cb1a0058f3a2c681122bf82be379c97e3d58e8d318cb1a0158be60af801647a829a289806e25e8b7237990624109651044c2be2c680560058df604497c23188de6418904340a930137dcb1a015801637d8f3b28986f21224df72f980162c6806e25e8df632696510afcb1a0158c0e0058206)) (q (ReplayFast.packedGroup 6 0x558983e5a589550b8d5ae2e787de08183125bf8c465d88e5e5589696086834660f89561b388f62a8937a03184d60ba83f211583620b8537b0bb86120a2858217f9aaa5e38eee3b9937a48e885f21797d95d8cc461f787061c0830a345888638c954e55896fa0d184c612e83f60fb9a2a06f80d200394a24df93ae0e597072d784515bfd30e5ff56a33608e295a5c88a4dc4df72c88df55a4cfee60155af03a8b9f1b683110d7dbee4dc90de5d38b9e45543131c8835e0c4822a575931a2d2969256b9bee4dc96ba5669696322881a620983604898955a5c0ee1f7888a09687061c882061ad91b22358dbe2559486520948e61e99b663f852a6ec82de32a9be55a4c3121c895ae494563b667871d494d22e6a0978a6fb82a25ae801e1ad858218a925156bd05657543131bc8311171c5c6198435f56b86f20d755af575905656b56372069c0d56bc2063ac9bee4dc96ba3ea86b6566c62a197925351785f93eac88a1c888d64b6922e3688fa93ecd3722229bee5ae8eb21c882062d48e861ad91b2235922e36f8fab19e954e558987a60f9ba22554e8718a862e197945e5a4435f081872237a80ea0c4835e1f795d64c38c4638b954e558987a60f90564dc888a3449bee25591ce5ae88d645a97066d8423f494963508dc236005823d24fcfb23a18fa924ec93a1c6893d562d25269855434949a9150fd27256b41534948151342cb5a34253eb49499653c5d2763c5525736c9abd491d25268d50fb4a590f943bc01a6ac4e172e98e1507cd1a207c44673f48465400d29640050431f095893e1c8a26d94f234a99599330d2566a94c6736c9b992eacf226d1425f0979a7d2a7d25a2a74b3b23e9639105c20a1054afb4a49c3d29bc8d26cc491f2c79041244cb426a6484f0049af11e9d03a5df476b40e97851b5c8121da42b32c682b1189cb1e55045d760599f9019c06618943ff21897d50d7cd9e36682964069a810c4cdea08180ea575930e2d280f631193726fb8eb241587f24a18eba38c954e55895565d6987a0d1983e3e883f60fc83420f0835e2d5895e0c48b8e43a8a82474816a28f88760dc8e7d0f0c88a638435f3ae835e42091d2470889621d83c24d898a20cc80362a543c345a8eba519986645b836a24a9b610d7d5d257795e2519840e28f8a8e2a08036628889606f895647388320dc43432588f1a28340eb0d783fe1b5884e0f083420468d621658c665758b4a3678afa03a862e4c29bee4158b4663c87a63bb951a45585d65a7484f0f086ce21343fb11583fa052484f0ff81322d2834204686121b5835e35881020f0862e213922e24490566fb905e63c8eee4554913175875a5a7484f2d186b2416901a5ee87b61ec9aba5d348173ed8fd2202c62e2d146373f399bd11dd87a2ce91d1119cfb63f292da2d144634a98de239a435f0d08d62040811a0f08a6e205880a1b3835d105c8aa118435f18d930a0d79816119969d0d7c53a5ee8b450d0c3c20d08a6e0ff82061b5835e213891e3458baa49b8d9a38a954e5be86ce0c989126d49b7a06c842611d9b861054bab21383fe0d08a6e0f086ce2ea491f22a891d2eac91a406862a50f491f086845a0bb9afa137484f0d08a6e0ff835e0f08afa1b58d9e24788fa2139371247c34229b83fe0d783c20238afa1b58d9e08193723448e2a553987a247884e2359bee437923a45a91a64709ad6712484f0818d1238a956260f87c221389562258219247c6ce406484f38a956260f87c203589561b3886a18a891d0d7c3fe1b583422058c8a2d292ba6e3846e689813239a821a084995a330885a0d78b711b5c3c22ca8dea04c859702392b912dd7da119ceae16543ab67396a20be435f2d983aa0d78411105c4b66b58ba90d0c3c21bd86d60d083c20238dea3678afa1b5834211980eb0f0808e0818d1638a956226f954a62396965559502553987a41593726fb8d7222591d241998824559ad643790ee3bb88fa03a84161b38d7a63c884e24d4deb2ca924531fd01a40491052eec66a63c475723c827214b46d71198c8a10784220ff9b8e2eb97610ffc6f60f043430d08c8a107839a65683fe11bcb4a0bf43ff0d08c8a107839a65686d50d0c46631f86122ee8c7e184875611b8c7e184834237a8c8e0bb82224dc8b4e04c43430c0846e0ff8d9a31f86121198d1a49693ea0d08c0e0bb8e1e06c954e5be889613143ff31f86120ff8deb4fa83410ffcc7e18483c20ff87575bf97ad0ffdad637b83fe15686ce24a45334a5984111bcc7e184846608b8d1637a8dfe11b98021079b765eb8f861538c0e3388cce0c087561d9842614c81b212d96fa5538e32493928661045330bc85322ca580331f86125bf446f6979cb2155839a0e7846e0074deb1198c7e1848dea2ee56ff0e693ea0074deb119822e3458c7e184980200783420e68c0e6b597ae37a83026bc84260bb81b249b96fe12d580331f86124fac2020bb4c7f0848326319c6ce0f046d714c832516fc4c612e81621144533) (ReplayFast.packedGroup 6 0x3aa8a2a2738bf663547b718a86a25179835073d2861198cc63038c461be86f61b786ee3128aaa04e8a460b38d9e38a954e61e98021ed889621d888a251821a3d592da07393a370693a216197365174f574a182ce3678e2a552988e55889be1198c323068fca601917207b878e646852e05b98f91edc6fa1bd86de1bb8c0e3118c4a2aa92861198cc60b38d9e38a954e61e98025be813a29191d241987b618a99ea08697da16085867068fa607398f23d5885216d81ae00759eb30682ee06c995a01d9c95600cc4604e8a463129286303886a47490661ed884267a4cc73038c461be86f61b786ee2aa981e04e82ce30c8c1a09082964c282820b98d9e1608cc638a85fe5539562555999e1a796fa26f983e54097da21a951a25588fa66998026f859a712e83d214844674a182ce3118c4a30386fa1bd86de1bb813a291981e11982964c282e6367858238a85fe553869e61e99a65f644671be86f61b786ee2aa813a4a199fa3678e2a553954a61e988e47091ce419886a22589461ed821a18a97da11985864879c1a683d2da07359fb04e922e67ad8220bb58d7301855d608d95a59d85b619686b1607d9364c282125684aab04e8b2e2aa9c995edc8762228a2126acfc63ef8d390b3c9aa1be82cd5e7d75a2a38a825e78e9f5d6987a2a08e9e470579f072896939dce9a3a59c0a2a04e0b21d9bd9379d6ba7134d9347c8ab1229d8662294cc71f087f21229a512c1c62e69c4a471c5857e5e74a1f2998cc637947b7517871e60d87b645745cb6fc8a2d0b3cc461729bf25ed8c463128112007815a63585ca68892ae3448b1a6898c0e30c8c1a287895a29182ce2c1867a35f8da268390522c34b07553975a2a042cf0448b1a28d984a3288f8a0b3898a2c18afe2d98e0a6834a473118b1a3128c0e287895a63585ca68892ae3449a26044981e30c8e7645b8d922a08a3629199fa577982238a954e61e91c248491cd608cd7e3689b2d364d16e39d8d125d694ee553964219e91c24738d921cd9c815edc5ca3118c0e26c97b62c685ce67a57b71be89a955bc2b616d983617f945e161862a4bdcab263c50035179001295c1ca0eb49ab3038c462c789aa1728c463038a564bd85cf1739a214bdcc46172995a4034a576568b1e295500f2c786f61b7956d295c13a5b68a2e0bc89ae2959575172c6ee17249ab04297b5172cc0e31198d660885ca26a8c0e31198d6608811217289b200781862c6900e1ba82f9403cc4617386ea04e45cb1728b1a28b8a1e2348fae3aa8e8e0b38f562c145cb0448b1a1728a2e2348b1a4c08f6e40392f624c8b05607d24e4a1926e4a485ca2c693023e090de6d6981d608c6ee6085a7f04e8a31608cc461b88b1a1ba86c655bc13a5b649ab3118b1a6088c0e3128ea662098c631189ae26a8b1a1e8910655b58d708186fa08b52131cd908137bcdee710514347c903143eceea43e8bfa381401b006827e1ae4a4f4688d5e2938dfa6174a4f45090e242241732b68aea05c8a4d428cfc63ef972d106d2124198419228cd16228925a428952f36686791b2dc361b28a95314d8d66cd8c52701550728f916e54a952e59095064fa91c22b988763698981698d22e6b7871d691c0ce6ba593b3078c6664e5a370c083e50d7c57e0d75a1307881c25c959fb30c8c1a547482b20a921d174c7b63bb85d166fcf5a5f659af04e8586182596761d84b9645d0d60db8525638c6262c79956084953e55d82f9342c45a6049a09066d06e3424197065819a13a84de5f68d4a15f8359625ca3a36a8ae5605dc063149b1a39a58033ef8a3e2b945db260913a1fa85da2888a0e2578b612decdb62de57d73d08cb24055787431913520cd1d2473907241a8d3a059842e20c85295dfcaea2b9899a2648a3a5e48d5a28381de30d96955d8d9ce0ea8202358527349c8f0a413427b149852e10a8279268d0b242e944a52e90ea26850a76108ea6429424f09382465c9571f198819a1ad4e6f5be975a61e84c62a58d26474873a6ca433b108841e0ce839e1c74c732db99ad2e8cc7239b4067513860a5eb841e2e88065464cf424644dd73388cd6154489f34a8a8e29084465c981662279951139cdca375833e13956e7083991530bcc1630b951d5a5ca3a290971d535d5ca64553f315d93f2535537b154855a06584813d3d5823d38b452e7c3ee0fd807e0e5490b0e8839e0e68d5e22f96f6684469328f8a8d0c4d5c236d8daa54742e35c39779027c3122e782e22d2809e0b2c6ce658409f2e782e24de831237a8b4a68995ae1c886924de8b4a37a82c608682fe5dd809e048814e0b2835a0658416138871e51796e670146931f7890a36f82723fb87022218956520948a66d97f262398b61d5852a12192220d9836e10a86914decb4a397cc823e2968a37046932ba8996435957a5798c3a68a800d0b8d5ae0c482e23978b9e0c482e223c95ae1f7930e68993721a4888a6444e5f23c87de3118e5d0b8d5ae2e787de5bf82e231188d6397ce5e)))) (q (q (q (ReplayFast.packedGroup 6 0x8186ee05c409b0d980d2266809905ccd5608186de606953655f953660682061b7821e08b80ea4a0878a05c92f60888b35187cf0e557861e059842e45d883e5fb4173606822e0878dbe0818fca23e92825589556552983e540988e255921e1f287de45d944a47d94da57981711e2c2061b7981a03a822254d822e08789465a38b3658e8f9e1e259e716085fd2cdcb36568563b36f8fca222887622592824bd9562555954a26f8ff66239222487916e45c91ba4138efe5578c2a4ec991a14b8262113557f3e7968e1e2da0e4c2811e1e252f736781ce38b4173606822e087820623e8fca36f9222487916e45c9a5605c51e316d82b666e9a9a18a91f24bd458f204874618296ba1638e8d18fd2da2d1866218f96392a9c5823864a9f40e88125179a0e22a862a0ad82aa60997d92a6d6ba63c46c35769af1087dc2a606953608786c125bd72625b899a27f421f081821e3c79282606822e2a995364118c422a786de1bb8a9a346927e5c08ffa553955623590ae61e8ff641391ce3ed8fca45a92393dcc0d26794a9f6069536081944e1b786ee0888325291d0721f896dd18ed1d23638981087c2061b7821d16bcf720bb421f081928260686ee088832654d981a1b0822e081863a0738a4616b95563fd954e61e96fa3f28aa60878d1a3308a9e413421f135862e0a5821e54688aa667880647885f91b0cb361b08aa2041957d291c2963e78a456bed7e60594b870818fbe474906a2e14a9f3c39c5a5578a9e47491ce4ed95da45d9af361d85bd6bad03a0ae9a0d594caaa39f4aa75948206606886a54d86ee087c21e6589aea0bb84d61158aa613a5aeb2a69962087861209f85825f699be2a99b061914a9b658821e0a582ee135845618b8a9a06b5abf0ab85b66af99b9132c4ca1045adf14e9a996afc80e6a69ab348b85391cdc73644e5a9b200880e1c7565322396516a4d1d24738cb226043fb0a583260fe8d6169cc2fe0bd804e4c25a572648996435598f2658d3964bd17605958af12f84c64a8998d5f9cfba3f08d395e6d0de43889c95e3c57e1c5978d5c4c8b666f570b17a98f15a4c4c612e816220b8cae0ee51e74798e314ded07e4cc4b8b6288b8a62b4dd71548dd6218937921fc87e351c42e12f4c5b147852609b8db65e64ba34ad8c5a3518ba156bd44a0ee840e2909b7d05dc83605d83b9261d26e23d96911f6d712182472f0d786091c9c7da5c286ea4a187e21f7872664b905e56b47271c9872e1f6970a1ba89864a18d121f8992e5f958cb66e9a555f9d7e6689570b26187da4a18d121f887de03a9ba259198ca1bb8e2a254cd9e3688b2a5f347db1f887de1f689525c25a534c29c55254c6fa1f6c7c21f787e21f68951261c7da1f887de1f0898664b89534ae85c21ba895256b59fb34a84c5170d44e170592f1f887de63e49871f887de26198fb1be9709626c03203f570b1bb80e9261d28634487da1f887de1cb87261ca87221f0970a51380ea60d91d259293d263e992e06c81e60c989866db85d2417989964bc6c65b184c65bd58fb1b199b95c2c6da1f892861f786ea56b92ca1f68d121c8979e5c2952d609c582007579f0ae901e6a0570b5c29ba1467c9623a84dc7437919e3748dc67099b562dc519f437971646791d646698c55afd6fa5d684be2a18cb6114525b0818d1249699c240a9a21311c0e66f241cf31186fa0734fb323d98051d3c74e4dc41cf31181ce6614c4b00485827279aa9311c1ce3118c4a3ec8c32433c6c64dc4fb307386ee1bd86de311813a71396be17f8676160930a0bb4e875cb90ce5ab4cc71c7945e64b4c334ab930e62c42cf0729bd5073c1ce3128c460b386e21bc947e16596fd306c62e4148b450b3cc4a31181ce08182ce30c8c1a3038cc61ba86c604e930e28c895a3a192ca57e4e872248d124a1952e55395625d6987a26f91ea2a091ce06c81e645d82f262a9b924b04cc707382060b38c4a3118c0e33186da04e930e28b9a262638d9a54b8fee55595022ba82420be4cc7073820634482ce3128c464a18c323068c0e3319802553979e3ec95d66098c0e3128c46073981e0b39286600956260f954e61e82063448c323069bee3a190522a791ce5ae86b62d891762358aaa25558273128c460738c0e3068c320b392860818d123319802553956226f981e5e78fb25758876222944a1db9bee41498fa5ae9a620da8bc55e7d81e08194aa547917228e979d3ecd5f20b38c0e3128c46073981e3669286600954a623956226f8cc630c8c1a63e90563ec92522f188fa0da81ee60959eb16d811660d58fb31281ce51c58d74279bed607d2ca6fb8e8643796ba5d3881246c58030818d1238a952e367901a49494736fb8f57204909d331cc464c3981d073cc460738d121be86f61b786ee2cb981d2aac7de1f28a21291d68e6a047b76679519119d1f651c890d073c4664a182ce3118c4a30386fa1bd86de1bb813a2918aaa33181ce48b9a8260887b61ac85b65af999e1c793a22119c1a) (ReplayFast.packedGroup 6 0x2598a866498a010ddc6da0dd4e4b03b81ce0fd4a972a581710e5c1ce0fd83f22f698a20e580962804bdb0fd83f26288bda2804df74ae8c8a37d4e3705c89622579015361c1722cc8d1e07b921635cd1124714a5705c8a7a2cc4a1f15f97111efd9be64147532e082ba155471366788bd199cdca15545c75c3858b16293010ddc6ea0dd43b339484f1030c57e16080c248b8f9269940c3667922e16185823e49a821ac90322ac862e19f80c240f43771be80f1030c01e3b883b21ef85f203040f303c9371074cf02665936a44e40f335c80f25759bee41496ba56686b63d5922d03cc17203c8d1235c92423109b1e5539562554987a0d18f7e3e29bee3d88eba5ae906240a892a5e2971e1ad8662007866619782420ae802256185fa031804e13d87c26b8940e0fc83f606d81d212383c213c892e2748ef642b913241b83324d894660dd8a3e360917a51640f335c80f2097d2ba57540f305c8d724908f8a3dd9bee3d896ba03c8b820ae979e2c286621d4909e5bb8a363468a1e23587c236181d2225895670e8a8d03cc17235c8f8a3d890624aa9bee5ae8eba49080f21c4872215f97ee1d4909e5bb80c65f687c2203860e313940e361825e2f08a55097c9d268640f36fb96ba3ae8f8a3d88d72490922e171825e698971e1ad8f921db80f21838666197958617e84f601387c21e88c4e3bd898e2748bc236198d2222920d361c17233a8d2a13c4d7305c9a560319bee4158eba5ae989e33a8e362d4928635c892e0ae979e19898f21c4872242788d624a959a1f0880e5c0925a43f8c42503887655895565528ef60d18fa2623898e0fc83f628098a24d89466619916e42e837a4868d862e24e376278cea6fb96ba415905e69580c63928b220488e364b887121c8857e1d4909e5f687c2204880e183927a5498b722748cca3bd90fe24a8649549c1725038c4e5ae8eba2f090f6295d8d2090824a09486622358a5625582d221d90ea53894ea62397423df990e549963a44c91b6485552705c8a3e45b9525643c1723f58ad62b495422578a01295c172521948e5d69bb629590e9634c1725038c4e634887664388ee42e9ae2072994254a8fd645b965e4855ae365b82dd650c1725cb81b60b3899a650540f05c8c4e25897724da940d650c1723138e7e0dc83f24e6939e5408fa25838a0229d895e2b78da659b590f05c98d221d8c4e5ed81664fd950639f99423a881ca15a55075418171634d90e23b8956521987a634590f31393ea483964a266834660f83f248d89554b8c1725ae8eba031922e4949a6209786325c786b649e876e0088582049804e4b8860e17e8c4e1e883223bd898e2748bc2483888a21d97b605993f615a8ea239f95073f595053a8c1722588f125dc906a3a895fd483c1724fa9af26b8964269a89563c4920e6ed589f05c9bee5ae90566278d122d482ba5e7866263c875242796ee235959a203970222584f1627c1726fb96ba3ae90564179a560318b220488dca627875242796ee1f08812203927a31384f20748d2a225996e0b7824209486624b988d664394f165bc1724d493565d698b643a996e4b9589f05c9bee5ae8eba031922e4949a6209786321ad876e160804e19985fa13c87a20748d2a22583220b7989e4fa5af305c9af20b793524d393565d697f25d090ea29c8ae16bcc1726bc8a0253194c261e97f24fa8a7a2b85af305c8a7629f8ae22cc987a53e5ae35239ae263f82dd483c8e24839202288907244c8f7e58f91c56b8c172521948a61e97424fa8a7e2805a6b28294d23e8983e58289564839135695d7ee48b9bee415986b56196ba606c65e1ad57ef15f97535619bed5bccc3e49156b326a987125bd53e25b568f54093c958ed0b270443d30f4852555fc15661a909554dd2a25d48d01536d132471916e5ad52735bc8ae5499c11626d85b60ab9ae148ac5b65ae89cd44fc6ae17f4f9f0179aa93e5c8e2288453714d8411355d22e69a86b122ad51a22a88020ce4d1b06a82a263c4b8720095192cbc6da0ad49074a58c5e44f9265081c13a48a417308186de05c4223241816505cc2061bb81726068b2e08886152cdc6f604e496f0a382f920cd726428422f2b98b7a5f5421f30a922105cc2061bb8d5608186ee6068172088953608186de2cd4173606822205c821e54d820625b822e1b7801108bc1720818c42606822e0878d9e4a28e2e5558ff63c78832413483f10b887e01e84b920ccd1a05c896e1f38206087981a08b883e367928a3108e2e5558fa255889be553987a3c78fbe3f188322b496b22c580322e1496f20f820605c8c42606822e0878d9e4a28e2e5548f7e29195563fd956260f8f1e255977223a88de05989aa41340131f087fa5139a5200485820cd9c6120fc20605c8c42606822e0878d9e4a28e2e5548f7e29195563e88ff655889be3c78876253894644d9ac65dc904e3ef8fc64288d3a52a81661e3852e0988ad225b96b200c8b151e2d28a23e8fca488921e47692723e54173)) (q (ReplayFast.packedGroup 6 0x42c896a601882e5a557073a590853c2cefa3c2972d580cde603085fd39dd71e00785821d948af22e88ad1ebc57e17d47675c797e917dd58671342370dd8e7608d86da17d901a24a9bee19a96ba1ad45f706192ba0dd8e7608d86da5758452051905649444534ae881a322974a632974e29b818a11487ae48b909e1d985f64414453114960231f9459494d2523dd858d051c3c60514e7706183761b686ea089c2265728f9216d8bba3d8858617e88126ac945d05cce7605c47271c981715b5d9fa05c4e9f3a781710b3c2ce05c56bf68481714e8d3a205c55af56b81715a5d6be05c51eb47a8171268c9a205c519f4678171228c8a205c45db176817154bd52e05c46cb1b2817159ad89605c4c473118171570d77e05c559367881710d0c34205c4fab3ea817154ad69605c43130c4817139bce6e05c46931a4817108cc23205c489f227817108dc23605c493f24f8171530dc1a05c541f70d81714f1db9605c53676ee81713f7cfde05c52e75e881713e1cf8605c52e354a8171483dbb605c510b6f3817143ad97e05c4c63318817140fd98a05c467b19e8171099c26605c44c31308171012c04a05c4d5b356817140bd8aa05c425709581713ebcfae05c4fa7652817135acd6a05c4edb4b981712a4ca9205c4a67299817138fd66a05c423b08e8171051c14605c4b4f2d381712d4cb5205c4a632988171359cd6605c4d7735d817124bc92e05c4dd743a817136ccfa605c4b032c0817134ad02e05c4d235708171347d73a05c4d175d1817129dca7605c41d7075817129eca7a05c4a7f29f8171344cd2205c4d073478171257c95e05c4cff341817128eca3a05c4cfb33f817133bccfa05c4a8f33b8171070c1c205c41bf06f8171292ca4a05c4a43290817106dc1b605c4963258817128fca3e05c41e30788171077c1de05c41cb0728171259c96605c41e707981712a2cd1205c4a8734581712a0ca8205c4a732a1817127eca8a05c49f334a8171262ca8e05c48d35e48171168c98a05c418705c837640f82360619371157cda632e921d114d99e0e798362348122372855910dc172307899236c8a71061c6da061438f15f880e182418705c903e2258d2a0dd823608c81b20e381864aa8de2406892a192832245a843603b8c4e1fe92e21ff84524f39646473445305c892a2258d2a67e84be0c2842620b855e11982421e09b4e0b744375168dd63e488d2442805e561438f05c903e0dd82360ae901e5e78b822c8857e2c281920519751061c17240f889634a837608d81b2061894a23888ee00080ee03380de0b58436512938a0e384526a299fa4ef8c6638f44532d58e3d10dc1722258d2a41c84364f193ce3df964647291fe44c89fa44b443705c907223b88e22258d2a12f84361148f0226590b244b95fe582987a54091ca4818ae9114c172033889634a8a921148a4238f8c1e42d899244c93662b8445303780ce6918446507972e4ec861a5c1950510dc17203380ee34a8a923f88fd6480946a5cb91ca4df9a4659096320e38a4210d89f1000c17223b88e2225837606c8d2a2a48236000825209284525128a2247d870e5009416168861a48393ca4f48eda6ed520f05c8d2a5c981c64838e3d114c172225837606c8d2a2a4907211493c64f38f7e59191ca47f913244b8c363078f021df445305c8376092825223b88e22258d2a06c99fa12f831a11193b21148b5e38f400305c88ee23888960dd81b20b793524d396fa61e99fa5308002564944a4e2838e3199525000c17234a88965be84be61e800256495ae2d69a89564c17234a83c1530c1724d5974234a8c4e665996d061c17240f837606c823606180c60b584064dac7c243fd8362b5d6ba6fb49f343f94ee2a1440705c80de033889634a8a92255948652296fa5d68f7e12f84064958d59101c17234a8fe23f58e7e0eb8a4210d8a8627c89f6491418705c837606c903e4b88896061922e1c896d60b78252092936a2558ad64ef94c258c99fa5c38b56307899256484055c3c7ce22595252b5c1721f382522258d2a2a4988e2b58e3e394d88e2f48c652b5c2523f88fd62b58e7e2888e5245d911a48656d705c837608d922e15f81b24b8880e2258d2a4d498fe4d7987a52389561f385fa16793ea3b6cf023f889963b6552705c8d2a2cc418705c837606c903e4b8889608d81860b78242094824a5168f624da858625587c2632860a0628122199545b6a08b46203862e632536b05c889634a8e6e521418705c837606c903e4b8889634a82364d498fe5be948e67e84be255830210987c20618dca5d981221084187155818663252e305c889634a80ee31387fa2559486522948e5d6974263f99960b782524b9503f1b6903d496cc3641b9772470913245b9639490c17233e8d1e46e8b625b59215483c172264938a5c9838e259993929cca722b750ff3f88fd63198e3540fc6ea4054e3f05c8b3238f8d59405c37608995ca3e485b619a98f23e28f61394c1720928aca2b483ae) (ReplayFast.packedGroup 6 0x25a8a950adc2b65fb922d0dcd31a57588d60ad812e1228f9230642b74c68372575419f61a9bed050c1fa050838e48b41435e8931a32181fa28c9ab63d8901243b897e25d89ce3e48dca69041172f4901e1f1931a6fb81121e4811626b8e4205082b62c340db032931a036819d0cedbee1e4811626b93c212282aa33441176fb81123a09711036c4e60328e7665d81161b688fa36f825a1bc89a21fe89565219482523987a66d97f262398fe2f191da0d9836e0da80da031848a0b7815a0728a560eb94be2b740db1b689a20968dbe4c69976036846a546999e19c85fd036d97628b8a322638ade29582de03686662dd9529045c0ca4c68c521bc86da0ce88aa04b848a04581223e4845618b820a06b8dca3dd854e1558a621ea83bf2db83bd22ad7ee48b83710cecc860ce81fa22a44e7032931a139819f1b687c640786f26fb81121e48e8226b93c239092e62bf8cd206784892f4cc861e4d31a6fb8e8226b8dc1139c86a032931a39d84e61b686f257589a21e4812e122862e08297da41485ea06598f11e4c86a1b689a21fe825a23e997622288764c697ee1e4846a28b8c1626381b607282da2f4938e0c6446b5fb89a24c695d636f8c0e4f08c6a393987e109846a14a871e4f893de66795023df983617f98d21e59819305d976222887628b8a32263895a2f494e24d38c151e4c7fa23e876e0da90ba2078bc660d93de16787910c6c16661984464d883660c64c171fe825a36f88fa1b6888a21d9c160b780da27e8a3a290988611197264f793e6059940a598836a42e91da16a87912f4c25a36f88fa66d97f22f1852a2b7836a28e8a4260c4b570b39449268d31a32181fa28c8e16199cf8a6fb973a16844e721a80ca1bc86da139922e15f97ee122862e08297d9139d31a314837204b848a0488f9211586650dcdbee41498690cecc8607e84e6383833a1b4922e11697550c6c3e66d083f1032c6ea39d997640a8a8a1b687c654b954e558954a61e983e62386f2032889661489a22f488e223b98960dc9aa665d8a8a54b954e61e98525be932a131954a623975a0c68b5a28e949e0108a710c6c24a65d8a8a54b954e61e98524ca96fa12f84c6552988e70b83ba2d5831a52743734ca837265d4bd32a2889625587ce549989642d98050dcc89654b95523df9556540954e61e96fa3668a8a25288e223b98965c68ae63058a3a2909c2d032d97639d902a1b687c654b956226f954e5d68a8a032825a2f1812a268887622283720d9836a1c3944a4eb82ce507898a290844d268ce7665d902a1b687c6366952e552988e23e91da558983e553987a2a289561f393e90dcce7665d902a1b687c6366952e552988e03288fa476825a55889be04a8bc61bc95565538a8a21d888a0dc81b60729aa24eb9416113861a2d78b5a45c8a3a4b88e9e550437365d8e7654b95624d7954e5d68a8a0b7807e2628a962909899032ce7665d902a1b687c61bc95d654b95523df9556540954e61e89a262c80ca0b481ca06d9976222887607387fa39d902a1b687c654b95523df954a623955654095620d1954e61e8a8a6fb8eba25182da5c183f60dc8bd23f58e7e41a933a4704bd33668aea0258bd1634cfb63d88e925c658b307387fa40a95d61f18d9a2a298525c088d623b98965c6824241598d1625cfe24fa571b2b98aea28e8a3e66a9245032ce7665d902a1b687c61bc95d654b954a62395620d18a8a253894603282d6092825226881ce5c183f62f48aca5d74bd336698064878bd242e91726bf49a307e9719032ce7665d902a1b687c6366952e552988e25191da253888a21d86f257595523df955654095624d7954e5d68a8a0b780c65c681ce03680ca2688fd65078a963e98e9a49149a33668a8a6018aea42d89a15c6d7ee415922e5e840af02b87fd39dce765c657eb4c692aa2714e771ba8e7665d89f262586da40686f262c97ea1f158b34ca86da0968d9e62c8e29625c6da406892a1bc989609098d32b58661625d97639d86da1bc932a62581ce43a98b3558935e62ac2de627c0c65ec58971b6892a40686f25e84e7739d971b4aa931a0574e771ba86da4068e761f1971a02397eb0449bee5ec96ba26b86324898ef55c6cb1a6fc876939dc6da65d8a8a39d825a3678e2a55895524d783463df86f26fb8eba5ec80c607e848a5c682de1fe815a07292cd5ecdbee5ae901a1d1958619799fd39dc6da406892a1bc978a6fb96ba39d57a351681fa3e485825d4500b3ff900a1619aa95e4ca4227e577f55c86610ceda9a0ce576720785895c1c1ce0fc56a35788b6242d91365c1913130bd6a230b97655a8ca8e5a8576738b8e323608d8e33f951d5d7ce325d7898914dc6b618a9a99139cdca139833e14d574711193855cec58256140b702d8a2d5c4c9ae4b9570f2a1932a3668e2a553975a2628a422a5956260f89be4d796fa09688fa2f182de01f97b200c80fe22184a94add2b662c549f4ca8a865be84be094824a5c994a2150972e4eb949e))) (q (q (ReplayFast.packedGroup 6 0x61e882640688d623a89460b3907244c90ae6c592390b3c25a00c944a05982ce50185a602641d3096882600c80ee1fe927a503932a07281b631383f60fc83660b389ae53f948a58f8906269888a41c8316074996a5cb8cee56c966926bc03231380ee5d08f7e66592cd209c8fa49887fa07281b600c8c4e03b940e26b98b65d088260fd83f2096999636f848e0d9852a0b383ae4f8972e540920e3d18fd65f149af23e92621fe932a07281b600c8c4e03b948a4f7895624182d222289a64e7960e26b870e51293ae0b38366147852e32b844d26bc36a42e851e14b913232b8dba41b993d269c3f20da8319209d2621fe932a07281b600c8c4e03b98b65d083f605583f21238366111800e4db94b26608a7e29d88d26288dae45c83c213eccbe59142571bc86fa095998613e87fa4a3846a2a2954e558834660f890626b44fb1fe928e00c8c4e03b8a86670954e55896fa4d783460b7970668a84fa093836a5ab84bd14ccf524c084025d942571be998600c80ee1be927a1fe82564aa853209682de63f948e24186ea2094907237887625548271be87fa00c8c4e03b82564aa853209682de4d598b60fc836a5d099960558f7e406927a6fb97b265b90f65ae89d233b8ef62609ac114cc6fa2c8815d095c03203b927a1fe940e31388fa095825a36f82de4d4934e4d598fe5d699b662398b6523852a476815651b895620997b62228e7e2298fd649042571be890600c927a1ba87fa31380ee407822a095957e14c98b65d08f7e14483f60fc8a0e28291361c1836662890b226945333dd9bee5ae8a19144c03231380ee62d8f7e0fc913a0da9072619936214c42571be890600c927a23e86ea08a8b2240787fa31380ee6fb8e8a5ae8a1a62d82560fc887645d89565219482523987a62398fe47182de44385124864a1b4d582de0908af6198862e18a865e24d8f5e17e425723e803203b927a1fe940e31398b63df81560fc836a095987a26b8cee34189822d897b653642571fe803231380ee62d83f20da974249e86ea4d494860b789560918256222831a263896628049af1fe803231380ee0fc836a05583f649e975a61e898a2a583c22598b8a2928319241c03231380ee1be89f2241927a1fe88961ba822a4aa88fa255948652296fa62d887e67d84bd241c9f200c8c4e03b825a0b793524d596fa5d698b65d0887e40f990a6659932229c1661a48d3920ac82a229455337985f914cc03231380ee62d97423df83f63119ac60cc448b6b39b2102bc55602b855100cd9761be80324a18a2d0aad75a5a58a4229c41f314c8e12423959d032d2960328a1a6d790926b39a5e33989065d340cb4a58806204945e6978a4e07c403300c81d603281fb1be937105ecd920ae9c4e3d59a8104bc2aa03fc62e2a640cb1b686fa00c81d603280fe1bc817903fc6da1bc86fa00c81d603280fe20681fa43f40ff03286fa00c81d62c389ae54b954a623956260f89be36681ca06d8b1a075932a03f812e1229bee40496ba3464b1b23e8bc64018726222895522ad29624a8b1a07c8d3e3578c5e4388dfa22a4b1b22f88b220190e64008a1a37b890507cc1f214c8e124239acd286d2966d79cae45548ab4b49001092c24a2908add1d3c74e5d3403300c997514ed22e379853900cc6f200c479f4ae98e500cc6da00c80ca1be86ea05ed2ca40690626078a1a5ec40331b680322c6879e54b954e5d6817a1be8a8a2628a3604bc6ea03f812e1228f92115820a18b81ad03fc0ca1ba88aa494905605740331be8b1a1e7952e55889be4d7954e5d68d9a032817a2a2825a23e8bc60b786ea01f80c65fb8cc6208941e2a5898a00c8a4262180fd2c6c6fa28b479f1b686fa1e7417b1bc8179172cb1a1724b0f4c6825d2bfd5da61d479f1ba89ad0d4ca365d741c74ae98ed05ec0ca1be817a323881a58d86ea1b68a2e607858615f98ca26b8f6218b970e69e417b1be89f21e7889628b81ce5d78e32479954e32c96fa5d6987a07184be33c8a965ea817a20e83511e7c6fa27c889628b81ce38c954e55896fa5d6987a4d781c612f8cf22a597aa705842a1e74a2f032931a4ae815d26bc0ca044901e6fb8792268d6ba25fd59a63c47c73a68f31032d97649e80c9088cfc25f9822255047ab0aa88091e4c2aa2cb801d199d99e1a7855f54697d9139c08a5c1446b07390e90cecfbe28f8ae10adca8a6f1414328e8da645c855e51540cb1be80c9045d16e45c8a51032c6ea03240db1229671032c0ca4c680da04586da4078339045c0da03286da04540db65d80da22589f24ca80ca4c68e761bc814223e8dbe09682b61fe8956521948e67c96fa63f8c2670598ad0adc8fa1b68c8607e9ab628c82b625587c26329836182801648a85860dccb6616842b74ca8dbe09688fa67b842a521948252396fa66d98fe1318bc60b7807e6dc4143036932a65d88961b680ca1bc89f205087fa0dc8956521948e5be975a61e98fe13181c6614830e0ad80c612282de05682520eb94ae) (ReplayFast.packedGroup 6 0x444911a2828d1653197f261e823d0cac72649e8032111958a4e19656596965e0e4987a5d0950210d8bce44891c90b5c7264ca81ca06d8032059870e11193ae266844e28e8cee45c8ade53e950261e965e092424f074804606d81ca4ca825a36f80de23e927a521948261e99b65fc988e2f1852a08f844656293b21c18caa113423f36f825a00c899a0e08a562b740df23e927a1c287ce42e895652099b6623852a0df921a45c9979033c6fa07480464ca81d60b3937203787ce03340df1be80460759372222887607281b600c97b6059870e50693f64eb861a15a9bee3ae80de4f893e648389623c4906a54540df00c804606d81ca111899a075941a1868dbe09688fa49e932a2f1852a0e0844e28e8cee45c8ade54194fa3a78d39033cdbe09688fa49e80464ca81d607281b61be803242e80ce4f793e63df9662476810e4868c3630791b61df8f1244b40cf222887636f88fa14a9aa20df941665e83ae1868a3a33b917248696565978e9e4838eba6fb40471bc997607486fa00c927a0338c4243a95624d7983e011901a037823e25586ea1f098aa09098d6683423f406889262a8242683880e63540df1be804640680320338c4243a95624d781d223586ea03780c613d82de09687a9037c6ea1be97b1011c0320338c4243a95624d7875e2a2954e5d6903e5548f7e552988e60f89be61e9556074927a09388fa368902a08f89561ba815e1c987ce03782d60928b5245d8045092d97247240473e8803205998664fd94b64ba936215b910a259832a01140df07488fa49e80320338c4243a956260f8a8a553975a4d789be552988e5548f7e368823e25587ce1c987c21ba875e0b7852e0378512562423f23e803249e8876222823e253810e42e816609592e908fc88a21d88fa00c875e49e852e253810e42d90ba46b410f48691b644c40cf07486fa09380ce1ba97b208f810e13d92da572862e22d992108fd01a5ec810e04984f657285b218c862e54685ea5f640cf08f81d249e824e00c88fa102825a36f80ce0b793524d3935663f987a66d97f262397425238bc614a91da25587261f3824a45d8442486921e44590b64468fd6105ce36283424b49e80321c393ae32a93ea1138d0610d800a5f240cf074823e10286ea1058dbe23e927a45d824a121948258c895603393e65988d7248640cf1c2803203780ce36f825a23e8bc614a839210e9745121c7061c2803203780ce36f825a23e99b66238bc614a843a562424b45d870600c80de0338dbe096899249590b63f8921a599965a59789be540852a092883669183ae48393fa2588f1241a856a544441700c80de03381d249e823e10286ea23e824e105848625587c21c98166111851305698c9121c03203780ce36f825a23e9486520975a66d97f22f1852a12183924df800e290824a27789f9121c03203780ce2d789920929979105c03203780ce36f825a23e927a1f390ba2559486520975a66d988e2f1852a476921a0e1916e45c8e365e49979102c1d21be824e1ba82cd08fc24e07486fa21a889208f97b204384f6572862e6fb97da5ae857e46c423f1be81d209388920b3825a222887649e803223e8dbe08f82de4d4934e4d5975a66d97f262397422f191da10297b610589623c4903e28189fa2f38aba490441700c8e7e2298fd610d9241102cdbe23e927a42e837e0e1921a46e8d59101d0ee3d8423f00c80ce03186fa074824e22482ce36f88fa096888a21d927a6fb8eba40496ba5619836158867619787c21ad85d633a9c063b68bc253c94e253a94ee26f97f23df964214a925a40b8ade5f189ea2798fd608f8ea234e42cf373812e0b39a9a13d840a10542cf6fb96ba561858219787922bd424f1be824e66142572598a95093c03209381d24a38a8667095624d7875e55396fa225825612f424f1bc86fa66181d21be927a0b38406096848609386ea144424f1f3872627c889649e80320b793524d596fa61e974221f824e15191d1144c6fa62744871ba825a406889662782de63f948e25588d65ec81262b58631101d2aa63b42cf07484061ba82cd101c8fa00c89f249e88962a4825a36f99ee10b84061c987ce12182de4d4934e5d6988e47688a5101c89649e803210198bd0b3c1d21be82ce1f0812d093c0322578966225944a6a2824e5b599020b7412f4079bee04b98c9121c7ce1c988fa27c889649e803203380de6e78bbe4ef93ce66d96460b599ee121851e36e83925f2937e41b9a5a47d42cf23e89f2225927a00c8956521948e5be98fe12f875e095c42a39b41d31be825607581d24dc87fa4a3932a07281b600c8c4e03b846a2099562554834660f8f7e24192ce3c08511074c6f2095932a07581ca06d803231380ee1be87fa4dc927a20992aa08a81d24e6938e62d8fa266d948a665890626b895622282ce0da825a00c851e14b8cae65e8db6113899a4eb8a02257933126bc7fa1be8256075937249e81d262d948a241803203b8c4e4e68fa2665939e5839392)) (q (ReplayFast.packedGroup 6 0x6c995a01d98ad094ccde153424f3c78c4e27c8fca41395ba56d95be61e97423df985247491ce3308d0234991767288dde57187d62cf8a0a0f58c6508fc0022d08146080896e656423300081b265680763b642271f599d5082c1be5c941fb000813a17f85864b941b7000829e2c982f5051c0022d0861504bc0022d097fd03bcdbe3f2904e56d95be3fd988e3df8142488921e6bd90ba45b96f207b40df000829e2c99935000c6ea1bc86da00040333019c21000c03204b837606c800203b881a06d86fa5f481fa4a180de2d4980268990fe55395625528d9a031975a4d7988e0b78252051894a0918fe23b641471be80de00c812e0dd81b200080ee20681b62d490fe03181fa4a19802558935e0b78252632820a5f4889655396fa12f96d6552988e60f987a6898d9a0a8815a25596ce23588ee5168fb61128ca232e8d1e6b58419037c12e03b800220680dd03bc6da1ba80ee04b800200c86fa1bc901a0dd9252051822503bc6ea1b681fa06d81ce318954e55896fa4d786ea03b86f208f40ef00c86ea06d8a8a03b812e000932a22584be0b7842609086f20dd8232051978e48b8cc61c686b9091c726487922245d877a43c41b71ba86f206d4237290972508acf063c69b3d07dcd2a2b641b71b6812e07d80021be8df600c837611481b507dc6fa08a86da07d422b1be803204b837605186da00092ba08a812e00c925206d8f6247c925e08d423f1be81f700c901604bc6ea04b41d752591565d3982e3ff8be64759715074cf52072d3023e096ba181419f4669099061c692465412f1bc86fa000803204b819e2d49a265e986da57592ae2a2952e553987a061917621d91cd061c6fa067812e00c8b525e9800268986da57592ae54b95624d7825a061881a43f80c60b781b22a298ca414932a18b80f217a971e3ea9bee3ae81ca23e8d9e26f852a5559502553815a6a893ae505844e1868b5e2d6917232d92e23a79bea2b7419f1be80024ae81862068c8a5d286da1d39bee3e296ba427983604890a9061c12e09686fa000803203b819e3678b520739a265e98e2e0619679067c12e1be819e1b681b700092ba00c93724069bee5ec90de43d96ba5ca419f00086fa4ae812e1b695d60679b0a497809e4159bee5ae959a1ad98f2074958660d867206d41d300c83c60b041b74ca81b200c80ee00087c2517882221481b62f193de13798b668d41b70da83662d5419f1be937223e812e36f825a00c80ee0b7934e66d852e0db83660da988e4d4975a1be8002497809e0678fe23568d0633b81ee55e9219067d25e23e8dbe09699b614b988e5fc800200c921e2ba922245d899630a415f27c889662b412f000815e20686fa1b6812d057c0021be9b8205781b24ca81861b692ca6fb8a9e5ae835e17e41871be93720b4926e073803238e954a623956226f834636888fa07281b603b800204a81f612390061c98e49057c0021be9b82073803203b815e4dc942a2a292866fb8e32558935e0b786da09089a1057c6fa4dc803203b80021be9b8249b81ce38e95624d782de0919c16553987a5d697d200c903e49b80025d78a96259895e0eb94de5788116470921247941274a991f27138d6e37140f317e87b65f640031b68001011c90248785ba488916e0c59639000c6ea00c80461be800206c86f203c40031bc86fa0009371033c9461cc8829000c04600c83761be80ce00095ca16d82ae049902a406892a5e2412703386fa00c815e2ee8b524074003033803231090ea558935e55396fa2a280461be889612f842604982de090818600087c2067902a406892a516419f1be803203380460578b52037d8d65e7400322580ce00c8c4243a956260f86fa4a3804625588d6037945a0009019061c896033803231090ea55883462a280461fe97025c188d668c41271be80c6225936a00c80ee03180ce31090ea558983e4a380461be895623580de2d4815e40a901a06740df40782ba51640cf1bc86ea01180321be80ce06140471b686f201140cf49e9371011c6fa01181d64ca81d203380de54688b6200999e19591b1037d01a07581b26fb96ba5ec812613d863218b99224b640cf1be8046075932a4dc927a06d803223e80ce3108a8a38e8da25539562552987a26f983e62380de25582d21c987ce092812a45c917660c40df01182d2074888a21d927a00c8c4238e954a62395563e8956226f954e61e8da22a288fa011932a07281b604a852e6a893ae113917248690ba512958a4709a46025910e28240cf01182da1be8046075932a074937223e927a03382ce09389561c981b6072825a36f80de00c82d64f693e24f9987a5408fa2598823e05991760928cee3418436284423f07488fa1be80464ca81d60b38dbe4dc80ce0b593e659891da4f895024f6987a4f781b6072825a03780325018446169899a08f93150b5c1d223e927a093895601181b6072932a0968dbe0378bc614a82d645d832a0e0921a595965e61e950208f438300c899a0969116) (ReplayFast.packedGroup 5 0x68f976102cc0020869a7612d404700080b202580ee086846e03182c62d288fa1fe8c4e0b382d636f8fee63a977650384ce065886a255892252194822578d06623804614042d700099561b384d50b3c00202c8c4e1fe809603b821a11b80c60b182422d288fa0b495a269c930a36f8f260088052503957e02d886a25582d6520948a3f58fe269a99b63df899a14a9ac66a340b7000821a5f684de13c8d3206840b3000809603b821a11b8a6a08f409700080ee2d282ce5d8994e02d80b202542d725589225228f7e6b1409723e82723fb925636f89f222582d6592964258c89be60f94ee5408fa26238aae1d595462558aea47695c21dd80961f88dd60098bbd0b5c9f222598523498b321f3892102cc00203b82ce02d8b4a5d8994e09c8dbe24e8fee27c889623e8f123c9944e64d846e06c995a67b80b210985fe60d866e19687c26a689562488866521906e45a987a47240b70008b4a04d8c8611b82fa02d99590b3c89623e87fa2559486522983e61e98b63df82ce054c2d63c08c4e27c985247493ea054910e0da8dba68e42d7313987a27c90960898b310b3c00203b80e263842c3000813a17240e322589f223e87fa255948661e98525228f7e520988e36f91da038909605440e323e88961fe8956520988e36f91da66d8aae27c948661e985252298b660f91ce45b9172519958e3cb89f261491d24fa8152377911e0da87d22f880e256940ef1b7800240d80ee0b082ce3c7821a23e82d236f8fca41395ba56d95be61e988e39497423df921e488916e45c917642e8dde0b585ba54781ee4678e0a29185666148c0e6948cea39880160cd8c123369a950b5c0020868c366b185da00442cf0008b4204d981624442c303b87fa0b08f1e31382ce1b782d3000821a06d42cf23e8dbe3f2904e57395b656f983e6238f7e255921e46d91390b0c6de08f40ef00088fa03b827a0b08b2665342c33c789f222588fa36f8fca41395ba56d987a6238e526148d2647391da1df427b3c789f222587fa2559486522987a3df8cc23409ca103bc0022d080ee04d86de0ea40ef27c889623e87fa2559486520948a60f987a66d988e62d985203b8efa09e81523f39af503bc00222589f223e87fa255948661e91d241c948a3df96fa42580ee096900d09ec00227c8cc2340985234996b64748efa3c2911e054934a36e9af60db8be20558fca02182790aedc5a55793b61b042af3199aee0f590950a8c1524fa837a319425b00089f2))))) (q (q (ReplayFast.packedGroup 4 0x2a280ee0b399c2558983e08688fa0b589561fd80110b5c00208882d603b9bae0118a8a0b399c25548f7e552988e55889be3108da223e886a22288760b687f63c98f160439ac658e8fd616e42db000821a7159a520a392c210994d50b5c00208880462a280ee0b399c25548f7e552988e5558fa2558983e0d1954e61e8c4236888fa1fe97022419772222810e58e90b642e916e3828166470921e496951e50d910e3cf86fe311945203d843e0c6422300080462a280ee0b399c25548f7e552988e5558ff6558983e310821a36886de1bd8f1e29180126b18c7a41389065dc8fba08842cf000821a40a82ce51f8002688930e04e82f25758f8a5dd968a4b942cf000821a3688a8a23e95665539556552987a3fd988e189878a476870222293e903bc0020118da240a8a8a23e889603b99c25539562552987a60f988e614895609287ce1f8916e45d816658e8d3a48891da5f98de903bc00223e80462a28da2225809640a813603b86de4c39a2254b956251f983e25587c248f40ef00088960118da240a8a8a23e8e2a5539562552987a60f988e6148956092947e1f387e245b917658e816648894365f986fd025c7fa07398cd011c00203b8b4a025821a11b8046) (ReplayFast.packedGroup 3 0x56d987a60f8e5225587ce2cc40830118082088c0020a58b4a65782f6048995a37280a2539408300088e223b889603b89f20118f1e08881322c98fca41395ba56d95be5be975a61e97f25d08f7e3408d266148cc247491ce4fa8b3231e96b65719072449920666589fe548808225984c1088c89603b824e1bd80dd03bc12e011c00223e80462a28da203b82ce670954e558954a61e983e62382220b582de0c5809661489561f8824a6eb917658e89850c5c8fa0118da22a280ee0b399c2552988e0b582de5548f7e310888a21d894e043d77258e810d0b7cfda6a742d70008046)) (ReplayFast.packedGroup 2 0x4cc00208688d625083fa31e8c4e3dc973d020c00202080461b780ef2d282c9020c00202080460a589f222580ee2d2995e65882f604887f606c995a3728956028813e15340ef000808222580ee27c804609e8f1e04c8b263f2904e56e95ce)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,17),(3,52750191620),(4,662248364060434948175888),(6,3429149873985303056),(12,16450703920201),(17,4512343809873951),(18,9708004203037),(21,3898086425658145808),(25,6484237762179088),(26,14320265398856),(30,17605220117005),(32,2310320030669101085),(35,17675963355679),(36,406721747587192382741909615112),(37,1182774782293146368025),(38,3921358824220198706183),(39,9016011483277868),(43,8705821171530777),(44,1737061818145498740760),(45,3392487340184190492),(47,4295252095048391726),(48,2996203345455108126),(50,1736268128259042982940),(51,473203180903062962461291329557),(53,1229018271238994809375),(54,5779738045996072),(55,6607550830632),(56,310085905469862428345645593),(58,16117674000),(59,3947253063498768),(60,1700168682391825567772),(62,7750751006242832),(63,4295564212043274280),(64,18423230480),(66,18423255056),(67,32559481375777231266290800450644545663028),(68,17880357960),(69,5949228529848194570),(72,14655665782828),(73,4441768229641260),(75,12903798814),(76,8399390450614946058031626475002942704756209672),(78,18406723600),(80,1026974221913516690763456062),(81,18815684654),(83,4829485121950233),(84,36819905192457279135888248592217872808473),(87,2621692486270643869702),(92,3510866666513644173403),(93,3170311330348059),(94,2238012906131181598),(95,3171963688737835),(96,7658725899775776779),(97,1788118964189185930195980),(101,455232700362888421543262233),(102,1797988008405242586120789),(103,4619369018094579808),(104,29304370719),(105,4006351973509568030),(109,18815687726),(110,5119330268141599243),(111,7608843),(112,11803147),(113,8261394799662),(114,3320991048980257320),(115,25473561),(116,6482460723927592),(117,620133421172116187179684377),(118,5119330268141072901),(119,7608837),(120,11803141),(121,11811341),(123,2292235121275726900),(124,2309812874852682494048),(125,1578286817196071898357318),(126,3753972820814616616),(127,18961152016),(128,18961160208),(129,6974764914593808),(130,27835283803140),(131,18959579152),(133,122256433192225159676572125664144392),(135,124047374644981205056269606822097431),(136,2291775865915725854),(137,3470298205610903105049),(138,988279150952882474280319017),(139,413769889275844026978428796430),(140,5985748323367948844),(141,27842010942468),(142,9708002892317),(143,12903799852),(145,473203180912467043702014234648),(148,7826007454719006),(149,22827233449989),(150,1342454831421974531291673),(151,7326610789260332),(153,242535046702618115008550263327748),(159,19229588496),(160,19229596688),(161,19229613072),(162,19228539920),(163,19228548112),(164,19228564496),(165,19205209104),(166,19213597712),(167,19213605904),(168,134267173796162394827737254062995993),(169,7821257201957916),(170,1009576690882531512806816268),(171,512179898560302349712008974873),(172,4758563938930718),(173,12393711870975519),(174,24180024511747917584488340811455019891225),(175,9154743275565),(176,7607531440461864),(177,5003890314459152),(180,6607550830620),(182,1352333098056856014698520),(183,3525638438107313896495),(184,14310325674030),(185,28089063952),(186,28089061904),(196,980808200705045015273160206),(201,9638992428048),(205,20033320984),(206,11759359960583182),(207,28627449880),(208,11547426542604808),(210,24332536348),(211,28627503644),(212,7151236670337036),(213,14592727333401),(215,2364503704856751527976),(220,30658103940),(227,12456490455064),(229,106619901499112636129783335646933512),(230,20302281752),(231,24601443352),(233,13006938322968),(236,4637066889866035228),(239,15074032684057),(240,13378874288138773),(244,2639580891674248229397),(254,1754964324302541828112),(255,33729352735),(256,8389780305632301),(257,4310198836765151256),(261,1549915760909597762163208),(263,14868142428184),(264,14868141903896),(277,20840201244),(278,25139362844),(279,29434330140),(280,7614134965288990),(281,2272034820627389470),(282,24206064796185),(283,9639009763344),(284,29434385950),(285,1971591904190892290914364),(286,15001685868061),(287,15005851074077),(288,15005851128861),(290,4620357757698112542),(298,1351464929796612019198980),(306,3896573982603753496),(307,9570414252569),(308,29702822428),(309,18557980688),(310,4439823434418020398),(311,12939970025500),(312,15138993281052),(313,5047448318397648903),(314,15143558256668),(315,7753501829568540),(316,15143556683804),(318,6867784797510210586),(320,3848402202825174845460),(332,1125677901660404934004761),(333,2198591801010693361688),(334,1728018167331787132958),(335,15280859012126),(336,52213320708),(338,1977229639034773741086),(340,6485211113609256),(343,6415260079642652),(351,24336685096),(352,22180812840),(353,30779136040),(354,2198591762948962146856),(355,8245599579167784),(356,4130514184755777580),(357,17677041029663),(358,8033462557628968),(360,30657317508),(363,3319584489602038800),(365,22449773608),(367,1343754732544759608916500),(368,3318879159872139280),(369,3429218177525504552),(371,3947325951072297),(372,33195625519),(375,15048398877),(376,3393189988105465872),(378,22457684520),(379,24874127912),(380,24873603624),(381,5779599526484008),(382,24739661864),(383,22323204136),(385,8034705422703144),(386,24739123240),(388,19227753488),(391,749741714493580932332273296181940373268425539861002),(394,25143565356),(395,22987693100),(397,5992768438329967),(398,241012373172149744742672362402870),(399,4293769809087716392),(400,16105366950957),(401,16105366950959),(402,4620498492219506718),(406,22994557484),(407,44911148),(409,1543262532502423621660),(410,44898860),(412,49629740),(414,24206334280286),(415,31586016300),(420,22829251730956),(422,25680498222),(423,22995082798),(424,32122949166),(425,25679437358),(426,32128192046),(427,32121888302),(428,13079561182254),(429,16380781481006),(430,3429149874415221785),(431,1182775521852834476057),(434,803199877199844613369632772),(436,7825802787864604),(437,8070164802236456),(441,5047027278328115720),(451,53299670068),(452,6661339132481564),(457,32797237),(459,2364502684509960951848),(461,3470297993334284906549),(463,7804320072466712596),(465,24336994344),(468,6695626401668126),(469,10069200663756310),(472,32926664749),(473,4294123305417333800),(474,7331972782775326),(487,7326610789252124),(489,7332247660682270),(490,8386955934456876),(491,6377733851994152),(493,6661328662974492),(495,889523405556617959193628),(497,2165464593833429544),(500,5047131592481059336),(502,8105074434793000),(505,5047131455041581576),(506,3470298135242158926377),(511,33191431193),(512,24878272536),(513,24878313512),(514,8386956353100844),(515,24877748248),(516,24877789224),(517,3427741464841199148),(518,24861757464),(519,12737578070553),(524,2039539379426823172),(527,687879946032866356009123357),(531,7821531530407952),(533,2365623173458923420797),(534,15353065020959),(535,8844221797701676),(542,5119330199422122508),(550,5119329787104735756),(551,241264920212829417437764500065284),(552,2292234641714469405),(553,1568768260942731215923212),(554,1164382889137515019292),(555,25414924332),(556,25416235036),(558,25414662188),(559,25414924316),(562,3429150769381129241),(563,25399941661),(564,3172513178981382),(575,5155429365453699598),(576,3525638438107716548143),(577,11267811954159647),(578,5321365434413072),(581,25684671534),(582,25684671518),(583,5369790738448),(585,25683622942),(586,25668639774),(587,29718542945),(589,13150432329247),(590,25668902431),(591,32825901),(596,4229834276093456),(599,22319685),(600,26513989),(601,19171845),(604,537775405790742570910364176),(605,30791797320),(606,28640086600),(607,4293277225307363368),(609,13449173374639663),(610,44584440844),(617,177621087822064602079404812144644),(618,27571705923663),(620,26744757320),(621,28909047368),(622,31056531016),(624,473203180912430733846638012478),(625,17620136419372),(626,15834254478409),(627,15834254478415),(636,32815645),(638,44579719180),(645,54239980589),(647,8280784468201500),(649,14320277721160),(650,14870033535048),(652,14871375712328),(654,23895627),(655,28089931),(656,20747787),(657,6777820216322724405),(664,31464199759),(665,31464199818),(667,14868140595736),(668,22827233740812),(669,19696141),(670,24417805),(672,44584440900),(673,25475613),(674,32817757),(675,25475675),(676,1182847684793153648652),(677,44584437772),(680,14312452144144),(681,8140252199278632),(682,54910284313),(683,5155430741856500235),(684,32137845806),(693,11491197081640),(700,32132929102),(702,8877843700264),(703,7209989582051619349),(704,4006880982483932238),(705,1865684131403296422940),(708,8389163444935758),(709,1182468537517951192072),(711,28071989264),(713,28076710928),(714,28080905232),(716,3507173608989457414198),(717,18417487888),(718,4193961224464415),(720,28076707856),(722,28080914448),(723,14377562709577),(728,54784470100),(730,15078716117529),(734,6020685372313583118),(737,6662565344065560),(738,3172512637663253),(740,7516091899641628692),(742,14665217806408),(743,1324828300926526667895316),(744,7326885667159064),(746,6485213012353641),(749,7614488233971784),(758,406722635530964758754812244488),(762,14802656235592),(763,2365695230773779037305),(764,3321063070236163608),(766,9024411124202622),(772,7751162517270544),(778,1108951950643871625751),(779,14273877163426383),(780,4371123527506960),(785,11547632701026821),(786,7011053757814824),(788,9021505809693724),(789,9022483889975392),(790,354268831522510073350216755722),(792,24206334280280),(793,7444423326425715222),(795,29181145184),(796,15078722421321),(797,29181145160),(798,3470298205610902852152),(799,8706992631242798),(800,29156753480),(801,29150449688),(803,29156741144),(804,7649734741508681),(805,7649743190921753),(806,7649743197225497),(807,7649743197213209),(809,920569860303483860495398970),(816,6849948453987727420),(817,6556680999427112),(827,32815707),(828,5119507910001701388),(829,5119508322319088140),(830,24426013),(831,25475669),(832,6849983777405171741),(833,32815701),(834,1210958354757809893554201),(835,31451854381),(836,24422941),(840,1578286817196071628608014),(841,6849983639427774493),(842,3595689465519691),(843,14310325665822),(849,5119330270020647436),(850,29718003740),(851,11696411442165772),(853,851559609689590876622878),(854,5984023187877533702),(855,29718280220),(856,18557972496),(857,15216319461985),(858,808082831849487840336681996),(861,15216319461917),(862,8386959572491280),(865,124207099875545973751230096730254388),(868,16440618409004),(876,31466781297),(885,5984375444856410636),(886,29963632718),(890,17607238899728),(892,4620498495574962254),(896,32922470425),(898,54256761398),(902,15898938203176),(909,3736564930220613),(911,19094592013),(912,34552525408),(913,34552521312),(916,1951520241139371451650622),(917,34550948448),(919,4619012629216661548),(920,17622040162400),(921,17622040158304),(923,516531072805322732588026041350),(927,54788672612),(929,7282293604957059613),(940,15057861164),(946,9024411126034046),(950,5984375443915282438),(968,4512269576967876704),(970,2165675769195972648),(972,2165464593840771112),(974,14312745220112),(978,14680281729242154),(979,3428726835297689134),(980,92796),(984,32137863214),(987,61667440),(988,5912387943743631879),(989,61661228),(990,61667372),(992,60094576),(993,13378874295999005),(994,60088364),(995,6886012574022278703),(997,28123328179252),(998,8672152108720224),(999,4148282017514282536),(1001,3064000509653759822852),(1003,60619309),(1004,3525638437626681007663),(1015,11758945898880526),(1022,4265431905122329),(1023,32137870448),(1026,2206840598385139669032),(1027,9635913830416),(1028,32138649646),(1030,32111124526),(1031,32107437102),(1032,8386955397585960),(1033,32139705390),(1035,1552199197991122971),(1036,32137870382),(1038,32111107118),(1039,22828446421516),(1040,16937797055001),(1041,17677714514529),(1045,62759536),(1046,34556715632),(1047,67478128),(1048,34422235248),(1058,4620498907772287004),(1061,3470298205610902843417),(1063,8140258641729576),(1064,27777864353871),(1065,2365694594564016370204),(1066,16866929109117),(1075,32563247),(1079,33212398712),(1086,162569338186711717745451176599071),(1088,17004637023353),(1089,17004637023359),(1103,8420354152225832),(1104,16440898903084),(1105,34558800504),(1106,33208758904),(1107,34550936184),(1109,17625267662968),(1111,16937797120120),(1112,4023765830896991261),(1124,13308230397105722),(1127,14679868605501988),(1128,33737735292),(1129,33746155134),(1130,17280052851837),(1132,6344891600265262),(1142,6885976974783192638),(1143,65911420),(1144,2436312027223838744),(1145,2310249452544241724),(1146,22831668955148),(1147,4421632497450768424),(1148,60094508),(1149,52762799156),(1161,34558803582),(1162,7543153237974056),(1163,25682795550),(1164,33210334846),(1165,4474333599641094),(1167,9021517637673000),(1168,242280028627192349713933714879540),(1169,1776783421872088111689784),(1170,8813030015597694),(1177,7573926804213790),(1180,10105486569149454),(1183,12393504101937181),(1189,34527049848),(1190,34527049840),(1191,34527049824),(1193,34527047776),(1194,34527043680),(1195,34526523504),(1196,34526523488),(1197,14310323568686),(1198,34525470816),(1199,6696730083253776),(1200,5157158074627666960),(1201,6975177233030160),(1202,34527047792),(1203,32033107088812579261561394049488230289412),(1205,7496455300287303687),(1206,25682836526),(1207,1164364383396349611012),(1211,4620495185086815278),(1212,8810893244166240),(1213,12393708108135961),(1215,8388955657009248),(1216,60356720),(1217,7442412104758857735),(1218,19227761680),(1219,28080902160),(1220,3250396476538598734352),(1223,7568653907228366859),(1224,7444102608460729366),(1225,180120493724625960735852241105418),(1227,52771204180),(1232,207629),(1233,36375628804),(1238,6348429518056734224),(1241,22828441702924),(1244,32563244),(1245,209685),(1246,13976801380969525),(1248,203543),(1250,207639),(1253,9893272355351566),(1256,578755640401021903794886696),(1257,32563241),(1258,9022070614712392),(1262,38011456612),(1264,29316399176),(1265,1915585315917386454667270),(1268,221981),(1269,15146235261024),(1274,3507173608990801164342),(1276,11652906098903556),(1277,205605),(1279,209701),(1281,205607),(1286,205611),(1287,22827909291532),(1288,5155429569463065607),(1289,213805),(1290,32111124558),(1291,17620136425584),(1293,205617),(1294,17623244930160),(1295,465768258722948331827907555382),(1296,7444104811787357206),(1297,7588219999863213078),(1298,54239194164),(1299,18398326800),(1302,2198590279836086844440),(1303,25013055528),(1304,63529),(1305,52238535780),(1306,52775406692),(1308,6376632729753640),(1311,67145769),(1317,9024135030175864),(1318,4004448715631245336),(1320,53287062532),(1321,205637),(1322,207685),(1326,207687),(1328,32137869937),(1330,2310263230554542489646),(1331,10327817482768),(1337,15275889819152),(1339,217933),(1341,2051450371021108425232),(1347,17624991625336),(1350,25414883356),(1351,54381816916),(1354,3031639058549764),(1355,24206334280271),(1356,2274185335715420712),(1357,1182883853636160207372),(1358,1182631125189781393945),(1359,18557997072),(1361,10069200663756314),(1366,24275184835688),(1367,27571704615497),(1369,12393641540892703),(1370,600876859077984407522308),(1371,2454716344339814440),(1372,11492824996904),(1373,19227778064),(1374,2165921782905219126),(1376,2161697783459315228206),(1380,1876740464483534856),(1381,16436998986783),(1383,29986192480),(1384,14312453722128),(1387,35489752130291904284378110867365020309508),(1388,6849983638091380796),(1393,1913050875261915719),(1402,3172512637661205),(1406,17620136419374),(1408,2454328830915006494),(1409,241012375608973805997024350059035),(1414,6021285293344701966),(1415,4294759092917386256),(1422,2292094111598015540),(1427,27950381168),(1428,3736566265049625),(1434,11759151654649358),(1435,238477076807479664748014657901112),(1437,5779932654358544),(1439,170781),(1440,5850932782894663),(1441,6885976975725083710),(1443,171805),(1444,687119340044231264429423124),(1446,10069197438333966),(1447,6625950615230480),(1448,505989253881301458214150238260),(1451,54239980573),(1452,2039539379440740383),(1455,54369982982),(1456,12875420201497),(1457,4928978564952080),(1462,7327988395301904),(1465,6625262610427920),(1466,1746538342014678744600),(1467,24337001000),(1469,18959841296),(1471,7706256620560),(1472,4263987176306713),(1473,9858297496873992),(1474,4293419546320329768),(1480,9024412203940927),(1484,22988262532),(1485,6627534543281196),(1492,5779597915871272),(1495,4510277787751436),(1496,14299836723216),(1500,3470298135241756283448),(1501,9844756864543),(1502,16383185318000),(1503,4294121650791668776),(1505,3470297993334291722295),(1506,8386955389194270),(1507,12456510380072),(1509,4006528444047876174),(1510,8704233100079177),(1514,6849983636745259580),(1516,4793748302616616),(1517,54927850038),(1518,16448426413097),(1519,6379797046382616),(1520,7331974135975960),(1523,14310594109518),(1525,4334700597913675),(1528,4295671414853753901),(1529,27573585501796),(1530,8673711657004),(1531,6377732241381416),(1538,4313689258202566728),(1539,22315823656),(1540,8635314719963161),(1544,3427741593269981200),(1545,11357270857768),(1546,5119330269214814732),(1550,12956661291736137),(1553,4295252096660053022),(1554,1912698756662859274),(1555,1796864884756670702467132),(1557,1896696101940852129533956),(1558,677414701587651129602479111),(1560,17625267630137),(1561,52225928244),(1563,9023584319632959),(1564,53703632927),(1565,6705586423786123797),(1576,18975850248213),(1577,7331836697034824),(1579,687261011453046935867627526),(1584,9021509037235228),(1591,13150297584153),(1592,10487879696),(1594,5040866905054751),(1597,12939967870997),(1598,31515160),(1602,5048294946112811528),(1605,463681648044951787690155324441),(1610,919389240921415472401904694),(1611,14082493018565684),(1613,14312721633296),(1619,14304131690512),(1620,6849983639429609525),(1621,14312327895056),(1622,18959849488),(1623,14311916321808),(1624,14299567242256),(1625,900783070790272900865995801),(1626,346916196874408596676618489860),(1635,14116230914675271),(1636,14319993524295),(1640,5046004041156399111),(1641,354737965853764879793544245774),(1642,2021349405489139240),(1643,8069875267293200),(1644,12662672743464),(1646,12662515191832),(1647,16174353029164),(1648,12393711334111305),(1650,3451707063561745084951),(1651,14312453713936),(1652,14312728967184),(1654,1323075318750316469687304),(1655,14936324769817),(1657,11425721636904),(1658,12662522010664),(1659,444752118623041405590540),(1663,8386272923548718),(1664,5155536844728578574),(1665,4295673070034115629),(1666,4620286148633753628),(1667,4293769807321913384),(1669,16378089733678),(1671,1126048352603361464848926),(1673,14310594109484),(1674,5047132831444382213),(1675,15761499772968),(1676,13077407349783),(1682,12393505175679005),(1683,48850999),(1684,4934889247879184),(1687,25682836510),(1691,3810678359776730550279),(1695,7614144347918352),(1696,4293769796583968798),(1697,14082355041186902),(1698,1515253886215006724),(1700,919389240921415196047602742),(1702,25013014552),(1703,3525638438107719973950),(1704,1877419073499520665392132),(1706,8103693863378472),(1707,14114371862795268),(1710,2004899755145338068510),(1711,4753057244003352),(1713,3470298135242158150200),(1714,3525638438107313905214),(1715,29986192414),(1716,7753506258697244),(1718,466370336911613239608725499958),(1719,1755779201096779583512),(1721,6849983639571450428),(1722,3247030328894705694),(1723,5912387875024155144),(1725,3525638437832836807711),(1726,2291812086049172532),(1728,7861330736104015),(1731,600876569225202213590022),(1732,14116575322873391),(1735,12393505175681097),(1737,17625235122745),(1742,5119330266262018059),(1746,31467305004),(1750,9024132866961480),(1754,7751161313507344),(1758,1755219692614481096720),(1761,1432347704682532581392),(1762,1623340277273474575),(1764,19226459664),(1767,687104877688578395211828228),(1769,14311925234704),(1770,4793817035488784),(1771,7707061923856),(1775,8390055172791340),(1776,14255866999222805),(1777,12393708111568415),(1780,14079665964592646),(1783,920314852494231213272496132),(1787,60350508),(1789,1580279209741589348652104),(1790,5912387943743640071),(1791,122256433192225159676078925979610120),(1792,3525638438108794508862),(1793,29718265884),(1799,8068511103520901),(1801,15353601650784),(1803,351797839315133451596113123338),(1804,14362522195890729),(1809,50086849620),(1811,60356652),(1812,6483286968260648),(1813,9776966676496),(1814,27777863045705),(1815,9639000824848),(1816,1700060032787747454488),(1817,5120423184720214548),(1818,50883750964),(1819,50078444596),(1820,5047131662810624534),(1821,109117909318790351042077267979),(1822,6627534543328812),(1823,15241301074916374),(1824,14222748390828084),(1825,7825251402845774),(1826,5120423115993397772),(1827,5120212081843386892),(1828,29222987160680),(1833,19213614608),(1834,14311925242896),(1837,3319442107410698256)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec00204e44f700096f5135c00253d44c30008b2512dc0022d044870008b1d114c0022d2444b000930d10ec0022ca42eb00082e910dc0024b1441b0008aa1102c0025b1440700096d90fec00251343c700084d50bdc0020bd43ab00093090a1c0020a1439700093590b1c0020b14383000969d0dec00259d429f000829d0a5c0020a5432700083250ddc00253940fb00080f90cac00253341eb00081e90c6c0021bf4283000828109fc00209f42e700082e5080c00208041ff00081fd0bfc0024c4427700082750bec0024b0411f000811d0bbc0020bb42f300082f9084c002084425b00082f1050c0020bf40c31bd800201180ee22580ea0968fca27c823e0a5996203080c6135815a0b588d648b8722204857e5a7875a0c687ca0ca904e56e95b656f8ff65be987a623974205091ce6bb91764c981ed0cac00201180ea3bf8f0e0c591ce58c988e48590ae4578e56455431b000804603a89f22258956521948a523987a62d8ff64748cc21b9899e41342d700084d618b8f4d030c0020c9995a16d80c259d425b06d86f602c40ef00080ee086804603a82d208f82d61fc811a56882ea135862e1f080f216182590c5d16e45d96510b5c6f60008fca36f821a01180ea23e95a204684d60ba815a0b38956520948e66d988e3fd92226b2921e4139c5a557917245d8efe4ed95ee11385260da99c90b3c002135862e21a97da3ab825b17a94c263c411b000821a0bb930a160810f19985fd03bc00201180ea23e889608f86f603b8fca04387ca1f782ce046825a05684d50b3cfca36f89f241395ba57395be61e89be5d091ce2ab917651282ae6bb81ee0b2c95e30e8a0d0abc0e609ec0d25c9425b1f086f60469836182815a16d9825043c0023f28dbe27c889601180ea23e89565219482522948e5be987a66d98b63fd8cc24748aae413955e3bf8f0e5768e7e61d84c607783ae03499a103bc00208f80ee1bd8b265b680c6135811e056862e043824e56e825a18d92be66785ea24d88425a7425b046904d093c00201180ea1f789f2225975a61e8d0233091ce47491762aa94de5788a522a0896208cc95e420411b000804603a87de1f289f2225811a595987a33091ce557992d046c0023c38efe01180ea1f787ca27c889623e811a36b8dba08c8aaa45d842e48591ce55e964a0c393d212e423357d8e7e4359c01046cefe22588fa6a7861d043c00227c889601180ea23e8956521948a523975a61e98b63fd8d0233091ce1b991766768c226128a122a0955e25897e641340ef000804623e88961bd820265684d616d80b23f280ee603895503bc00236f89f222588fa01180ea52194825be975a623825a08c90ca48840b3000995a08084d655b4083000900d011c00201180822a280ee086811a5bf8c4202c88f60939bae3668fee387954e552955261e988e3948f7e26182de3e3890242e8ac64748d9a476917238d975a310902a2a2888a04381ee375807a140424f00088f62a299c21b3954a2a8988e2ca8d9a0b7827902cc002020804603b811a5bf8c420868a8a0a582ee0bd8b2a3668e1e552988e0939aca02c827b2a28c4238795523df954a62387fa5c0888a0ab411b1b7800201180ee08680820a582ee093827902cc3fa7158d62046922e18b845622d80b109ec0022a2827a3c78c42670955655295521bd8ff66238f7e513904e29187fa5c08ffa3ee920a0abc876043427b0008b35093c00203b821a01182960bb80c60208a8a23588ee23883fa1fe81ce11a954e558955661e83463e883f20fd83620f0814a61991f611593624df839654f40ef00080822a2804622580ee04c99c25539562552987a60f988e614824e23d970225586ce1f8944e6eb9baa2618fee0b7890258e424f00080822a2804622580ee04c99c2558983e093970225587c21fd944e5b199b2656424f00080460a580822a2889603b813267095523df954e61e88d623b824e09e82ae1fd945a5b1840665642af31e8b3109ec0020a58f2660896c5093c08240a80ee09288ee2258a8a0118132670954e61e98525548f7e55287fa09390962cc424f3c082a1092c00237a413300096fd03bc0822258a8a1b780ee31099c23c791e65539556554916e45c917661e8ff63df9246614904e29187ce6be40ef0008082225902a2a280460a580ee5c081360c9995a51f85b65ef8d5503bc0020118296020902a23580ee04d891e0c99b7a080995a6e1947e499854903bc8e223b88962a287fa0739a4a479955245b917247f8f7e4918efa50f40830008046020813203b413f000821a137845a1ef41331b78083000808208680460a581460b482c60bb80c63c78fca41395b662395ce60f95ba61e813204f8e5225587ce1f88d8504fc0023c78fca41395be3df9742573834656d821a01188d60fe87fa31382ae3dc83f2291923504cc0023c78fca41395be3df974256d988e57383463fd821a011888a21d81323949242050813e1bd96c504fc7fa3138f720fc82266b197f5) (ReplayFast.packedGroup 6 0x45c91b642b825e03183c6047845613784ea0c08bae380892e0fd8c96410425f08685ae0bb945e09085121168aea2b9802213789922668ed254a830238d8b9105ac12201180ea03081ce2a288fa3688e265589556552834660f8fa2623816a6b2825e1fc8596255947e03d87d20d097b639f8f060a9c9962c5425f030816a2a2804603a81ce3688e26552988e5559502558983e26f88fa04882a625587de0ae831a09c87563e38fee3ec917609742bb01180ea0308a8a0738da2389956260f88fa25587de1f2943247d917647942a7030816a2a2804603a81ce3688e26552988e555950255889be048888a21d819609c87563fb8fb2097caea3b48c29065c19618b862a0f197ee3314197225821a21a97da6fb858240496ba0ea98f105ac0c22a2804603a81ce3688e26558983e23e8122092843a165816a25587c21c285ca0f1416b04880460928596225821a05b825e05a80c60f1815a3f9887622288960308a8a01180ea0738da2389954a623956226f834623e894e1a383f20fd812a680999a30a988a486416b048843a011824a165825e225821a05b8fe623e80c22a280ea0738da2389954a62382de21d888a55889be553975a1c2825a065914e09085ea48682c2680802245c8e366218a9605a8a81097c122011824a1658896086816e21d888a10e80c22a280ea0738da2389954a62395563e8956226f834623e9222487917206580c60f1813a056825e5c1991a1f2844e4ed8e09097c36a0d9836e4f18e09065c0ea09682420a485ea14b858230a8eba6aa416f10e829e40784066fb80fe0f14123048821a1b7816e1bd8196093c84e0c94197030804603a81ce31895563fd816e3f2904e366954a623954e61e8a8a23e921e09391d23a58195093c04603a80c20738c62552988e05b8fca36688fa48791765558ff641392223b09aca1bd95620d1954e5d68a8a222824e2538c2a1f1991a0fb848e2a5416f030804603a81ce31886de048821a553987a44a8a8a0a7816e0bd82ee1bd81060f182ce2c191d22bc8aee4199a820a988121ff915505bc6f6048821a01180ea03081ce31895563e8956260f954e61e975a2a288fa05b91e6330895645d87ca1f7808251281664d0955e54e8c465f9896240f8a8205a81e905bc6de0a7812208682ce10184860938fc221d888a21a80c21b788fa048821a01180ea0738c625558fa25588346552954e253904a311816e46d91fa0978e924678db215899bd097cfc23ee97e639f81664be836a4c8970603485a905bc0c236888fa01180ea0738c62552988e55889be0d1954e61e975a2a291c24868c2a5c1991a0fb852e034848e05b8b8e5c9903e720424f21d888a0308da223e804603a81ce318954a62395563fd956226f83462a2904e488921e2538efe3c38c2a45b972e5c1991a14b816e0ab412301180ea03081ce31895563fd95025588346553987a5be8a8a22586de34091e64748cc245d86f60488d9a3f2904e3a58196235862623e88ee25282d6209825a2d38f323b18ada290821e0c285be0fd84c60fb93ae01f81de528421f28883ba5789965065d54a623956260f804603a89564888ec20c5412301180ea0308a8a07388964799176318954e61e8cc24748d021b795563fd956260f975a5be80b204881964808fc22558082093831606f903d065d04e0208f0e0ae412301180c203a86de02c829e22581ce318956260f954e23e89560bb8792093815a0f140c301180ea030825e11492ba092821e08682c61e7846e63a81221338e5d048c21a11b8122114879e4ae824a0b198ea5dd80ea41881963e288b65469bee42a88063b79155087c0c21b3825e1148566097845201192ba4189bee3b78eba03a89f222580c20928fee02788f636f893a624916a45d82d203183c6056821e47490663e69862303895662e99d9087cdbe3fb88f6592963226f988e08787550b4d0626fb8ee6092923e17f87c251786721978956219948210999b6551425f1b780c103bc4b604e8141030c046030845209740c303b8296030821a0b482ee1bd884f0a583c60b5922e15f801322d8381000c00200445af00085ad081c00208148430009a7d20dc00230c482b00099ad209c002608401b00080191f5c0025d847bf0009a511e4c002638478b0008951170c002170475f0009ca91d3c00265640eb00080e9019c002019473300096e51c2c00272d4707000890911bc00211b405700080551bfc00271546fb0009c5d1bcc00272946eb0008c111b6c0023ce46c300099d119dc00254f45e300085e119bc0026e946570009b6918dc0026e14633000884d189c0026e4461f0009b79185c0026eb46130008d7917ac00255d45db00095a1175c00258745cb000995516ec00265345b300099cd15bc002657456b0009935159c002658410b00081090a4c0020a4428f000828d151c00225c429b00082990a2c0020a245130008611040c002040420f000820d140c002358421b0008219041c00204141370008135)) (q (ReplayFast.packedGroup 6 0x1bf80c20bc823220699ba60d860a13d999e5ae805e019801e1d883a206391062d1905a455423300c805a3668a8a01880462248c42387954e552987a2cc8bc2319836215240e300c805a3668a8a018804622481ce19e91e65539562555955245b917245d975a61e983e3e88f7e47482a203889561c98aaa1f2944a57882a607096be0ab899a3dc8a023a68231038c2d2011889201880320168a8a07391e645c8d9a19e954e555950255883465d696fa45d88d623b92020b7894a0a580e238f80c60f197061159a31038c1ce2a291ea5d7903e259895e2908d6a03880d213942df2a281e633c84c612f903e35a830a6e242d3011889201880320168a8a07391e645b9172366867a553987a5548f7e0a891d2558983e26f975a5be917623e89561c98aaa1f295e251282c60a981c207896be09b98850a9ca8a47a903e08c42a30738a8a5c087fa23b92463c093e90a4c2962d186b205287b25ee415323b8f95016c0461b880320118892030845201b81e627c81520fe85b20bc82420a586260ea828e36f8022016805e67b9c6210b842a1f0881a255948652096fa61e8e6e66d84c6349837e0f09a89054c046030845201b88ce05492ba4188f623a48ea63ab82d20a4841a0a881060f1818a06382a648b86aa5bb86d50a4c9f2011889200c88fa36f895652196fa61e81ba0a442d31f0986254385fa6678c7d0a4c89227c91d2079948652096fa66d84c607682920f084aa574826e15042a344f82f1054c0c2114806e27c80460798032018889231387fa0548a920a5841a0bc80c604183c6062818e0a988d62559486520948a61e974266582a10a9c2961ae827766786b101bc5da07f84f60f1828e0bc406301186e200c80623668a8a011889204e80c2112867a553987a474906601b8276323881a5f0915e60d8c0248a427701188920188a8a00c8d9a030844a19e954e61e91d2555950204e902a614906e418923e3ed87c224888fa0a9406f01188920188a8a00c8d9a030844a19e954e61e91ce45d956260f975a5be813a09d970225587c22aa860a60d99ea57882c613d825a0ea806e2fa922a28942c72a291d207982925ea91e909dc6260bc406301186e201840e34d18275018c4b600c813a03082c2051806203892ba32093a9018c13a12d8c8616c822a28c80620ea42c30a5822909fc13a12d87c209f87fa08198a660d860a3ad922a01b837109fc4b632185b229b8229083c6c209f851219d820e05042a7112813a10682f209082961448fee01899922ba42930799876131422b12d813a0bc41ef0988ae5051c4b605186c208383a900cc0321b88045065c43a16c866e07f850105fc9665c9412304e811217a82f1045c43a048403300c80461b186ee10e809306585d900cc0461b1803201180c2407843a0a685da1d7804a041813a0648fae687403300c80460798a8a0248da254d86c619e954e5be94265d6987a13181ba21e91ea2628f860f080425ea817e04593f21944033011803207b41230a6822a04186d900cc1220a68b82130804610682f2012810604e818a06498461538032456422b05082f20a484f5048c04604881ef1b181c713081b6065c75e05ac10613d412301186c61308092030812207181520fe875d054c8fa1fe8956521948a60f987a62d8f7e0544123130813a1d740c324f8045024c892011c04603a80c22a281ce048816a06587f2024952e553956261e834604c80f60fd83c2030816a01180ea06587f2024952e558983e07b89562358a8a1b382960d181ce048813203d83f20d8854a2f088ee5b395563e8954e61e8a2248d822a3dc426761e96fa2a28cf213183060c28a2251294ae4ed9bde0aa41ef030809201180ea54b954a62395563e895620d18d9a06587f205a8122073886a225888a086813203d83f20fd83420d8830213c84de24b845e6c08b720dd8b766b281ee3f88e7e4dd97b62f6878e27041ef05a889621a821a01180ea03081ce06587f2024952e5588346048813203d83f60c084de11784f224b8b722dd83f20d89b020dd888a552988e3669806487878e2f781ed024c04603a81961fc816a04880c20738a8a10e829a17380f6318954e558955661e8346504983e3e8834209788961f99a2a5b3895623b8a2205993f6473857a45b86ce0249c32179425f08682f5065c16a048804603a80c207381960978d9a54b9562555954a60f8fa262382ba23d8fee3e38fb225589022aa95f609980c604e82c23b082a50b0c7ca0c590d62588bd628042670998046030825e54b956260f8196048816a0ae88f625587c216b426701180ea030825e54b956260f8196048816a0ae88f625587de1f2954a6239556540954e5be8d9a2a281b2086874e13180760c182650aec2ba51c922d0aec29620982ba0f1862e2b586b10aec2965e3825a4159a81097c12205a843a1594197048804605a80ea03081ce2a2886a225819608688f6106813210e8c623668fee5539562555954a0d195026239aca3e38fb2) (ReplayFast.packedGroup 6 0x445904d019c0320a780663d48d926a040670a780460068a8600c88fa559956260f89561f08d9271396ba386865e63c404700c804601980ff0b78221019c0460a580320198fb60b79a81019c01a2a180663c7955a67040671218065011c88621c801a2a1803236888fa559954e555954a5d6950262380463f2808260191da6bd921e42e96ae28894ba58b80fe2b69bf6266972625981de29c40ff28e9191011d5563fd801a00c829e0118f1e60e8fb63ee80fe47891f23de8e8e5ae98f218b862a0079a9a2a940ff31095523df95563e887fa0898ffa42582d5011c48601140df1fb830a0fb84fe12e401b00c801a11492b5006c6ee006408329081ed006c0324dc803203780823f292b203a81f60068f520888dbe03f824608b87ca1f78fca00c822236f82a603a817e41395ba57395b656f96fa5d689be5fc988e5d09222487827e26590ca2b68aea28e826e0e29b0e10b84ba29e84b109fcdbe09f842e463918a149836e0f683d6105427f288944a57d82ae6bb90d505fc7c23f280320888dbe0a980ea3c38efe0dc90ae5d38c0e05f921e595831610b827d05fcefe3c3817e43595e647d918a51a417f3bf8f0e3f28dbe0a989920db83a2208842e4628cc61499c5a03193e25408fa22de8a0209b817d0e8c36e26482a6059944a34e82ae28f8ada53e950a5be834626f83ea14b85260c18496123837709b9b9d0dccdbe0a980324889656596975a09e831610c842e0e2827d0c5d66626f96565be85260f384ba12c8cfa34481de2ec427f059941a34e861a28f8f4909ec992308836e511422f36f8fca2559482522948e5fc988e62d8ff6488822e487424702088c209e422f36f8fca0a9904e36f8fca3c38efe09186e608b826e09f9a2a0fc836e55a427f2f289e25f58ad903fc03202092b200684b604e827e08198a6255898e33194821c697f247c8aea03f8242096408313080b202040df00c80de0b7c8ba15f83820f187ad037c0de3f281f600c801a088823e3c782de08680020c542df00c80de088801a07d823e36f8fca0dc83fa0b789561f387e23c7904e56e95ce56d95be5be975a26f988e39497425a19222487911a0dd838a208842e462871e0be852638d999e0bb836227f96821d3438b512870e54796222578d124648a810b7cfca3c782dd0ddc43272282fa06c82ed0dccf1e3f287fa0c5c9560b7dc9252342db06c8259011c13a01184050b5d0b2512963a52e89625a942d30cd87bd07edabe1d3840907dc0de21a8032006894e3d4823e08881fa03a81f609e42a72908aae09892710a8c2ae676939a3e88f72311972509ed2b203a821a354811a13c811e0d699de2168e6107dcdbe3f2887222181f641395ba57395b656f975a0d189be5fc988e5d08aae488827a2f28c3a0a98e7230a82a214b42a7221887236f82a639e89963a18ada28e951d0a9cc2a34882a3149826e128849a356427b36f8f7268a97265ab836a43482a507dc88621c8dbe3f280323c38efe07d92224878c2a0a8827a0a9c2a64f693de5d698b60fc83ee03484ae1298d590a9c52e149826e12884921268d5a0fb834653c42a32f289ee2788c3a34a8ada53e950a5d689be27e849a149427b221887236f8b5e26490d25ab870e58891922b6950a0d189be68a83f22ab827907dcefe3c39666597834626f95022ab824667686e62788c2207d424727a82ae2b6823328f9c59088c29648b82d658041fb08f8f1e25380de3f2886a006904e56e95ce56d975a26f97f26238e5207e82da0fe822209082960be961a128849a2668d59088cfca00c801a0bb960206c874e36f80764888d5a42e8cfa344978107ecfca3c7904e57389be0d1886a00c8c4e07e821a354865613c84260c082fa0fd80c60bb41fb3c78fca41381fa39495b507ecfca3c7904e56f8f7e5d095ce0d195ba5d6888621c80323139a2a5b791360898f7242c96ae288972657881be2908dd627e89622df417716083a903fc74e08489b626e85a24419b59038c13a03083aa0a085822ea85fe1e6881d030c13a096874e20998de67a40830a78d9210191f23de83c603f8e8d019c082011c74e08485b626c81f9006c032235804618988fa01984522e8841a0bc93020f19012100818a00640671bb8045018c1b613087521d7818a0f14047235862623e822203782d6209832500cc0461b18031016cf0234e403301186e200c805a3668a8a018804622480e20fe80c208c881a09182961028e3e66e983618284f666796ba158805e22880661d8867a0d883a2553956255291065be94265d6987a60f915e13184be194869250791ea40f895630383c22e3817657a95c61de9441091c0c208c80e200c805a3668a8a0188046224867a5539562552975a61e89be60f988e473895645d872609190f23f8877614b824209b8eda06c86fd08cc0320168d9a2a2806201188923108e1e553954a5d6987a62391ce47498526b291da41b93ea5cb877e319838a5af8ed9030c0e20fe8046235862623e88ee))) (q (q (ReplayFast.packedGroup 6 0x7781be1bf9a8a111824212e899a1428ae90d6c00672281850bed27a22589f247490723c787fa3138956241800e31188ea0be43170018f1e49e806e1f5889627c87fa31391ce25589060038a46311916a23588ea4bb82fb05e81be22742e300189c50b6c2da1b180061b797e90b6c4b60b582a5038c13a038857e1d1837a182825a1d0869e5f64093001813a12d843602484050b5c6ee08f42a700195f909fd14a3c8426b0018cce33280ae617400709a827e001926a497845243382e109fd262001426b49b8005094ccfa28e8989093ce2e5fe8341091c88660a422f21c8d45088c74e096420f558834655396fa0c2990a13180c60b640330868325001c00600c946107dd3c2390845e15541b730d8d12723913902ac2962e084c217281b615b874e02a80a272182522c0417b0a8944905dc45234b415310682f20a284f5052c44a08340ff0c08329001c0061b180fe00c9371050c21a05040ff1b7800503bc21a03b40cf13085b9024c9b21d3401b09a9421003c00a616400700c801a0248f52033829648b80fe0fe832600187060529aba132400700380ce0a580fe0fe82f211280320068f524dc8e3e48b80923668a862238e2a55395625be983e12f8426155814a2ff83620e791661c78822054800623b87ce255415320685c5001cca22a18d9a38a954e5be84c60c0975a1a484be5548f7e5528c423198c7270b84220018a421f095ae4d9831e59b40ff00c800e3d480ce48b829603f806e04a9056198412b48b8296667871e11688c903fc01a00c800e0248d9a0738e2e552988e558983e3d480ce4dc922e2a1888e03f89565c087c24ab817616240ff36681ce38b954e5d68a86079869222396fa12f8046555950200c88ee238815251293b60aa80fe20d896239f8fe22658ada2908a3a0ee40ff36681ce38b954e5be8a8601181525d681e62238cf25548f7e00c87fa50796a1033c032033812a03f881a05e40ff00380ce04a806e112803200688fa0248d9a3108e2e558983e03f89561f0817b0fe81ca1c4983503fc01a0248d9a00380ce04a806e1128c4238b956226f80fe00c88fa21a8179072c5e266e84f61ef417b01b83fa4c08f823db90565ae859a00587325f884260be412b03f8032006800e23e8f5202492f6558983e04a89561f081c905dcfb63d8922242b949504ac00e00c817620d92ae024801a4bd954a623956226f954e5d6955203380fe23e8d9a21a888221b930205e8eba33a8cfe2a3864e07d8d9a3f5812a4d989fa39f8e3628890d209e412b23e8aca680902e04a41f700c92224878c2a45a85266108426604417b003803205d8836024801a4bd956226f954e5d680fe23e93023ae864e3758eda09b9a0105dc0fe00c800e3d493023e090125ae8606207879610040cf03f8032006800e23e80923668a862238e2a55395625be89be60f89561f081760fe80cd05dc88e07984c61ca81da1f2837612a40ff00c800e4dc409300380320a7901e0248f5248b977d024c00e10e8092006800e2a1803210e901e5de8da223e937222380960fe8e2a558983e25587c2033d57260d400f1bb800d019c3660fb40470798899003c032011806623082de03f822200c804601988c203f8fca47c8f7a3a396ba3ae801a03a81ce36888fa38b9562555954a26f983e5408ff66238082488921e00389561f087ca60d813a4138f0e033883a462955e57b9915033c7de1f288fa2aa944a30a8e7e4ed8526461844d003c01a01180ea00c81ce3688e2e552988e5588346019821a23080fe3f291f23de8e8e5ae800e2d38026031894e0fd83f20da80cd009c5fe05d8259003c01a368803201188fa03a81ce38b954a623806608688c203f8fca488955654080823fd956226f834647c8f7a3a396ba3ae82de04e8cc660d85fe18a87c216083aa413958263c88523b8800e05e8cea13b835a6778bb5003c8fa48880ea00c817e0da836e0d980ce43583f65798026003417f0fb848e14940ff47c8f7a3a396ba0b7829e364817e63c862a331406700c806603f8066006804603a81ce00c8a8638c956260f88fa0898b4e04e81f625587c2714422715a85da0a3874d07dc04600c813a0b78cc618a81f60bb81765f741f701180663f2801a03a81ce2a18e32552988e36688fa48895563fd81b2413817b38c954e5d68ec25d78a9628f87c5019c01a01180ea07380322a18e32558983e05e80b20a7803223e86fa0f1862e01989561f0817e22b999e63c9a2e2ac417f0f1862e0a78d925c28381019c3c618b829e5f78d925c2404700c80460868066093801a01180320868f7a47c8e8e5ae806607b88fa00092f605f991107bc21a0fe99e61ef417f011821a00088fa00680320198d9a3f28f7a47c8e8e5ae81ce4bd8f52558954a0d1988e60190ba03383f6031983617f881e16087960ea865e56040670868f7a47c8e8e5ae829e36498f218b83c61be40470068032011806603f8a863668e2a552988e5558ff6558983e3f288fa6018956) (ReplayFast.packedGroup 6 0x5128a3e45e907e2a08a1253a827b36d8279081c00a06f84c659f8ed9054c9f222582064e4939a4e396fa5d6950212e843213f850669b81510e7c9f222591d20f09c6e61d42071b999da30889e20e797d653897f22b6851a2b841f700184c227c8896000802603a92a60f182ea056862e1ac8b4616785ee40c8ea608198824e4939a46696fa5d6987a5408ca207d43a30098f0e3bf84c227c83ea03a948652296fa5d6987a62d91d24739066081860a51788220e880d227d8eda2a081be3d082ae71643a327c86e60e799da0fc800e06f836e62b439f30889ee5f58a8109fc00631b827d081c00603a92a603183c60ba83a1080c22627c889600080264a087c2252820241395ba56f987a47490665d083ea18280060e784c1080c0061c987c213089f222583ea000802603a92824a98efe3c3860a03183c6081815a0e092da1d682010fac006160858615f83aa40c9a0d081c00600080263c38efe1c987c213089f222580ea4a092a603183c60ba815a18b8b4640c8ea6080d882303919a32882065be975a61e820247491ce10b917e12e955e2bf43b7303919a03183c60fc9a2a32886e60568bb10e8c6e6056862e1ac85ee6208c0e46683f268a8ca22ec439f03a92a603183c605698826bb8c0e4668f722838ca223442031f28aaa0808e7e2d88a3e2578a81081c7ca4e493da531820610b82d60fa81fa0db83664f288d253b8a022a08abe2ad85290b5c3ce31642071f28aaa39f8a3e0808b62257830e2a0967e07e420336d83a107ec3ea13184ba0d981de2ef41f7474815209b8099054c9f22258eda07785420eb8446574987261d907e12e8b621418b7903bc0060a7903a1ea80b20f18259009c0064a98c8212d820604e8842009978e4b64027001809203b813a12d8152374959e48a897a25d85fe00983aa40c865a2d14153001813a12d8e5a2e98d762db8cca48a8eea17f9026602412f25a8a8100fc006378892a0a5803e155845619d403f00184b63148de2096855a07d84f60ed86d100bc02e00f83f5000c00605492aa1bd800605492aa1b78001018c20218d400300181524aa812e3c7924e4a7904e56f8f7e5d095ce0d195ba5d68002378892a0a586ee018855607e87fa3138f7244d82d608682fb11583c60c942d7001892a01881fa31387fa3788296156836227c839e0fc81b2031832504bc00600081524aa86ee04b400300181524aa86de00181524aa86f600181524aa86ee00182d6071814605492aa000929d0b5c00605492aa1b78006054929e27c92aa49382d63c7904e56e95be5d697421bb86f60be8dda130829e10d903a2c280ce2638a363138a0a26280c606c84050b5c00605482d64aa441b001829624a83c60c984f608685b65e286b240986410b0c7f63139945054c00605482c2114942d0b0c6f600181520b0845259342c31b782c107fc06e07f83aa0b9833613c41ff00186fe07f84f616d86b219890261908d0e46890a50e3c3fa0e38419108d39a0fb904e143851610842c31bb81523d482c2106c006089841a4b684960ea82e616082f61248536180449700192da0bb874e16d9ade60d449300191410b0c1523d486ee089841a0b0442357395b60d197f20038b7a54a8ae5106c0060f182ea450863d0bdc3aa160999e1a788ae5f642c30548f521bb82290a3d3ca4e684be0919a2a2ef422b00192da05a83aa160818b18285fe667881d05ac8260bb41530a381521bd86ce012c0063788452399892a0a5901a15582f60bc864a333818a134804a2188f7646a4153001828e3788422114943a39a8e661068b9608a82c21248d7605a8151124c0062e5841a50e8b6e3338c9e18c83fa12482f10b0c006378892a0a5806e1558cce35d422b114841a08a813a0b0828a124cf9e14444231bb828e49e812e3c7904e56f8f7e1b78421117d4a24cf81e9108c006378927a24a829607e85561fe8c4e44d90ae0c8985e409886233891a90a3c28e11786ce001842111bcc4e49e889627c8d422558402521948a07781be61e98b647399da4609969117c6f60a343173c99bfa0c5428f0a3845e11486c60b8445f1b7828f001828e108c45257e44031fe8c4e255948652296fa5d698b63df822e00383170e791350a3c6ee0a342db5ba88c50a3d27a0b68f1e41395be3df9742573983e0d195ba61e975a0c584c20be800308680020dc80b708683fa1bf82d21ef828e16080b62e19c610dcd27a3c7904e573983e24195be3df9ac65d095b65fc89be0d195ba5d68c4e3dc8a46311913644e97720dc838a25590c646f83ba356438b059844609883890eec36a43190c205f83ee34a8daa2e28a810e7ceda42f8d590dcc8ea61c944a111840e020833214583ed0bed27a3c7904e56f974256d97f2573983e26f834656e987a5d696fa22589f234991d247390720be837225587ce0e7842e08b918212e81de06f99c636d96d10e7d07227c8a2258b835a06c86fe090838b2de837759a89810dcc8de23a9872288962e0d681b2)) (q (ReplayFast.packedGroup 6 0x6f849e08c8bb24e541272378c4e1fe812605e800a06f842a29081820a3412741d913a57f96125be8346037409b3138f1e1fe928a3f18fbe3f490a226a946a50085a60268cfa547836e52488de61c82a20c281be10a8a4271d409b31387fa049840225581be523809a5c9412723798720a8830a08140c300180261fe928a0008fd23f189f2225812612d80e2030906a614976e592963e3098c3e4f4983e3df895644b88ea2ce90da0c295e612e84324cb40c3049813a22589f21fe928a3f48fc63ef90a226a946652a96264fb80c261c895652194825be975a61e99b634991ce054822e0d6415306c81de096896a0908a822b084a9030c89627c87fa1c890720c280c247483aa592802215c873d049c89627c87fa4a28f1e313976e41a907242889aa61c846e10081be0ab40271bd802600081763f482763ed86ee004c0060fa811a0f182ea004863d012c43233e825259f84bd009c6f6009804a1bb8125039c3c6182404b00980023f481f1009c6f601286de1bb800637684c20008fb60a78b0a10d92a600980b210181060f1979a2968a5e215404b1bd86ee00180023f480260678d7e5678b7601280d203988964a08fc63ef89f241283da054800603480e622589f205f88de23a81f65d6987a3b691ce06f92dd07dc0d203993924f6827e0eb81f608c427f10a826208183ca14842332ec9c7205e417f2559486520948a5d699b662d8eda2ab8bb20eb817e07dcc222d8404b22592823f18fbe3f489f23ed904a09f804a10c8a3a0b281de06f82d623788ea08c939207d99d908cc89627c96fa5d6987a12e8a82258839d07dc0064e494fa08c87220c29a0e07d82424f28ade53b89d62a042d72258fbe3f1928201282ca06f81de28e843227c89560f4948a5d083e5012c00622589f201294c653496fa61e834660f91ce255890623a81f6465830a71a427f41288964a08fc63ef89f21f787ca25283e21f287de22589f201283b653194d25be834626f81fa2ab83060b584aa09b8bbd067c0060008fd200988964a08fc63ef89f24a9904a06780e603483da09f815310c8a3a0b281be0ab84465cb89622a094f24f4983e12e8152255427f0018fb627c889609f80d203983de25588d63ba832245a90ae473964258f94ee09e8e362a08aba54a8c3a27f43df00180d203989f2521948a5d6987a3b691d247381be45a82ae11197165cb90ae41e827a28443db03480e61f787ca25283de0f58bbe08184ba0ab93be4f2972e66d94ee25885262b08a81067c00606780023f4802622592823f18fbe27c92a641284161f0894a11d93da531804a36a843228e82ca2ab852607783da0f9441700188964a08fc63ef89f23ed827e0128daa10c8a3a0b281de06f83e60f488d63ba916a13e91cd0f4c95652194825be99b60f484b90f9d5923dc896220c42cb094967e4a8404b0019aee0b289f20128e362818aba2b38ad22a094f253b93d226f964258199a50f8c43228e83e225895922a083da71f94f10f8ca3a2d689aa5768166420918213e91d10edcc3a30883e238d8b620818aaa10b83b612e8a064f28aba53b8a810edd4c653496fa26f82d612e419f00180023f483ea00992a63ed919a7098ca20ed860a0318fc63ef8fb6412819d0edc006517914a24591a648e419f30388964a089f201294c6534827e5be975a61e834626f87c21f787ca25281fa067860909fc00653194d261e983e473986e255419f0f1815a0b5842e123903e0e7404b6bb8415000c002067845209a86e2012427700192a609f426b0019a25067c6f6012417700184c24a998c1054c30a61c404b00180024a98152378819e114817650e827611893d601290624668ffe09a8eae697892620487d9067c6ee00081521b7800637892a624a8296155816a0f1853e11c945e06743a300190266ef415300180024a981521149a2641886c6406427f4f58d4a701959e315427720685c1054c6de0544127001812508cd44a05982ae5c9940609b836626685a64b54153000815207cc6ee00192a60fa8202201945e22b891618a91a221981f20e092f25328cce11e9089080c3ea15441531bb80060fa815201b811a0f182ea18b838222d951a4b68275054c9f2225800200980ea4a082261308202054904e56e96fa08c81be6ce4233225928241395ce60f895623a890627c95ba61e91d256f97420d196fa3fd823203980d20ab8446512907e0c284ba10884323088a1108cc8ea27c889607d83c20c1839e61c896261541f712e84fe0f94153001820222583ea000802603a92824a9837a05488d64b68956204909e47b948a182988262d83b5054c0060fa837a00080263c38efe080822613089f222580ea4a092a60e8890625581f618285fe517859e18a97da212827e054964a590834653b823200281be3b642333c38efe12489f60ab82322a044936768c2237581be1b999da34a89ee2a0415323a8f0e3bf89f2225928247491ce41998c642b839e081815203980d227d82ae1119c5a) (ReplayFast.packedGroup 6 0xfa813a043825902ac0021fe92762a281ce38c956260f89065548f7e5558fa226f8346553975a3c78a460dc8c460548f725dc8ffa6b189aa3f18fa60ee8165021c002001801a49d8a8a0738e325558ff61fe80263ed903a4138372038402700080060fa801a49d8a8a07388961fe82260bf9702553956255588d623788ea5be975a61e83465408ff6037985261c8a22512943658b831a41191e645a802648e8eea42b8d7e1af8f1e1d9999e5ae8bed009c00600081ce3ed903a5658082413835a6768efa0268d3a09b80860ce401b00080062a281ce00980aa4a188f21b79a264b2824a1e2844a0e582725539562555975a61e89be60f95023e895461d5801a6808fde0da9bee3568eba437816203388765ed8e0a39f93b65c9844e05c8c45033c0024a18a8a4749b2625540bb00180022a2923a0c8916a33591e646a886a21740ab00980aa00081ce4a1889623c82fe55395625be89be60f86de255843a1e287de1f2827200688fe5129a0202dc09a05740ab00986de09a40270fa8026086807a03c860a18b83c5028c00608683ea19f99be28787b667f403f00f807b08683ea201945e546973500fc21a0fa80f21a885f9009c00608980264069bee5ec96ba0ba897d009c00600081ce4a182260bf956260f89be0d1954e61e975a5be88962a291d2419803e00984860a7903a02c9a0e1be87161c8881203183c618b87aa2359226255915e1f28b6a07e847e0c383ce06b8a365d78a82123896214990823628d967114027000800600f88962a2928607382260bf954e61e91ce45a91d2558983e0d1975a0fa8b4e04e85fe0de860a0bb87c2204914645383aa1ab86a62418956008924a23a80262d98bc22fd835628a85922568db22a08f3632c9196588937a1c34027000800604e81ce009403f00180024a1889607382260bf954e61e8a8a4749066473916a558983e0d196fa0fa803e121829e40e80b26838df21be872220480c604183c638687aa27288d625591561f2923207e8b1201e835100fc00200188962a2928607382260bf954e61e91ce45a956260f83465d683ea2d3813a17f837a18282ee1f083aa1ab86a62418956008923a3ba8bfa23a914a009ce0648a8ca228a895a2a58a8206f8a3e4659622528870e0d99c71000c00600984524aa80023ed9061009c6de1bb800600f8de2009892a0a5855a155800202a8816140863500fc6de1bb803d024d28a3ef89aa05f404f0fe82d900fc02600f86f602d403f1bd80260e3800600983fa0fa80020338fc63ef80ea08f8f1e1f5928a3ed89f2225803e1f088026a6880e245862a12599fe09083aa0b996ba00897da2128bee3918e5649290ae4408bc230284120c082060138c36024906a614976a44b40935cb8d2a5c9951e2668daa10c8ade5a384b9013cfc63ef8f1e4a2976e44d906a57f96125cb987a60f8182255403f0fe83ea18240271b7802602486ee0018de20a5892a155845a115803e15680023ed821a09782ee198841a028814e1ec87fe013951a0ec8321024c6ee0018026378892a0a5855a15580023ed80aa2058b46198862a1ec80ba0ef8481009c6f61b7802500bc02e15d406710381e25af83320194027024802621a86ee08683ea0e083c604382ed009c6ee001802602481463138f1e07180023f18fbe1fe928a3ed821a0fa812658a95f25cb8962067948a53a963e25588d623788ea512872241d9a0e44e866658286b63e889fe2ae8a8233a8176001817a6b9419f00189623c780023f1928a5d08f7e27f96de44d977226490664a78d523d490da6829a4d049c0060fa809208680260518c4e07187fa4a280023ed8126522963e25588d60608d5223092fe19581a25f641833c78fbe4a281525828fa205f89aa258985227f8cee3418992547417f00188de589987241c8ca6474417b33b9195049c3ea024821a00981463138f1e07180023f18fbe1fe928a62d97423df8f7231191365c9815a0988a420f182ee199817a25581265218426058843e5d68d4e19584e26b197720c096ca0fb417b00181460008fb623586b60548d5205dd2fe0688655054d28a5dc8a465ac4127255948266d851e14a836e36a8ace38d89fd024c6f602440bf0a78b0a1ea80be0e886621d38a663bc84062db89ca19d409b0778209024c6de009809a1bb800637684c20008fb60a78b0a28d8436263809268380c2235812622582dd049cc4e3c787fa4a28956521948a5d6974228280c610181b226289f23d440c340887aa1d383c6101409b1bb80023f483ea030809a04e85f5026c0c20008fd23ed809a3d480060fa886a0e083c668383aa08482f617f409b00180263138f1e030929e1fe928a0008fd20fa8fb63d492da68382420ea802204782120bd99fe180860e207876e1e8832235f959e2dd809a0498956520948a66d8f7e12a90765b741272588c4e1fe88de0498cfa05481760c2907644e95fe58496fa0d184b210a823105dca2205e8b6210a8a424c789925d089fd054ccfa)))) (q (q (q (ReplayFast.packedGroup 6 0x4e88eaa2118095022c00200381ce2d3825a03183f21b987825fd8a12266808a3dc833a55740ab0018002003892a0a583a20ae929200b83ea0068d8e36081ce1f087de1f280aa38685fa1828e8e66783c604e8e9254688ae05688162a1927e479953a55396fa61e91d2087917e20e9c5a6f084b9006c00e006807b01e80b71bb808300180b501ec00640e829624a80ee0e89aea028858d006c006000800e0a5892a006886a00b888e22480ca030953100bc86a0fa80aa517807a209862a5f7401b0208002001802e003829624a81ce0ae83ea0e8929238b8826553956261e834660f89560068b4e04e860a17f858e517807a16d96ba6a0853a18a8a863a391d24e88eaa21180962f089ce1518a2a31d9acd025c00204e85fe5ae8e8e3a4860a5178822003829607380961e083ee0c0830e61d807257480da5b881ae3288a61025c002001800e073890e0e794764e08b9d006c00600081ce00382ba4a48e2e558834624a8296209825e09680c60f183f20fd862e1e0830a1ac85ee006402f001800200387c2025886a02a802e223889222a80c32d3806d02ac3ea0e080e5025c7ca1f787c200680831bb802f001800e0a5892a4068b461988f5a343999e232401b0018002003829624a81ce0ae83ea0e892923868e2e3a385fa182954e5558e9220a999e16d83c65be975a61e95022d386da20583822a188ae47391d254e8efe02a946655795d20599876719400f00386e200680c210e8122001800200b8d96362800e00680c210e964e2248a8a020928e670970255388de23a987a64a406710e813a04489b224c840500bc006000800e00680c210e964e2248a8a50a80824a387fa0738e26025954e55888d623788ea23c86f2509987a0d18b4661491d2183907241b987251293f6019802e19440c300380ce1b180c1033c00200180824a392f6558983e0d1954e61e975a1fe800e0738a8a22491e647489065c0907241b88ea1c3944a58880665078185019c00202087fa00381ce0798065030c006006901a020800e3d492da14c40b710e97cd020c0821b1800d02cc00200192ca075408302086e20034083001800200692ca406800e073878a54c8afa4188e2e2a28892479843a112954e555955245a975a61e8fa247490660208f7202c8d5a2f0827a42b98c65c58b6a38140b3000800e2248a8a07391e638b954e5d6987a55595023e88f7202c8c46474956260f83465af95de02d8a7625789625cb908226587261ce8ade255850e0fb40b70008a8a27f8a82264899654a907a5cb40b30008a8a28f869256c917a2b68a82070899223440830008006003801a2248a8a0738e2e553987a47495563e89502558983e26f975a55491e63a580aa3ca8ebe3b08ec6020827a2ba8ada09b8a3a35688d207896be280952a111962a41f9872465895620e83d614940ab0008a8a28f95b22b689da2a040870c38b6100ed616574401b1bb800f003803a4dc400f000801a4a187f200e8086023846a558983e241800e02a844a0b840ab000846a5548f7e5558fa2558834607380f63c987d20fd9ac631187ea647400f00087f24a1846a558983e241834655396fa2a281ce2259702037947e23a82c2003944a0db80b5021c006000803a00687f24a18a8a0738596689824a112809e0e58d9e03d954e558955609396fa5d6834660f8fa21f483f60fc8906512836e0d9816610380b66288a0e3c18d3a28f8a8100ec6f6006402700095523df8a8607387ee1cd820d006c01a00980371b79371009c006000801a009822600d93722d3829e40e8f52683403704e82de08a402700080060fa92960808806517881222b8916468862a47c97da40c90fa02c401b021821a009801a1b78036112813a096824200e811217a403b00088f249d8a8a36782b65c09562555887622289be5409a0255187563f7836a619870e3829336588800600092760ad954e61e975a2a2819a547902e507843e2a0803a07a403700986de00680aa10e800200986de00680aa2a288f25c0886a1fe80860868f766fb8eba00d870a09685ea0a1858217f97da1e696c2191403700080062a29b1e5548f7e5588346553975a49d81ce03183c60fd815a4b3803609540ab000800649d87fa0738a8a6c795523df9772555950255889be23c9702222887609c8d9e3f79a021d5836a47d8a225798e7e6b68fea0dd4087009801a0008a8a22588f25c04027009821a006808605b822611280aa03183c605680021fe92760ad95620d181ce0fd81565558fa2665983e241954e61e975a2a28dd60f0803626940ab0fa97ee06240a30f182ea20240870018002009821a0fa801a49d8a8a073904602180aa02880c2121829e3c79a0e3fe88b642b83825f680ba0f1869a17f40c30008026006808602a80a208683ea2d3813a17f860a66796ba546881e3a383821d29c1e03640ab001800208683ea40e8b4e04e85fe66786a215740870008026086801a2a2808603380aa0a780c210188d60b39701033c21a) (ReplayFast.packedGroup 6 0x47490726148d265548f7e558983e5d680663be9122443895624188ea61c88a650f94a60778a3e04b401b003801a03e85021c197ae2009a9a22f9ad1006c00e0cf8019019c6de00086ee2d386f6089405700398f9014c1b213d807635640476f1800100dc00e0b499ba13d401b00380060cd9ace1449499004c00e0fe82960bc400f00486e200486ce0008006006821a00d928e0038012073892a0a583a2011825e0bb86f6133901a19880a600780524dc905e6fb8eee02e4047001800e24a821a00380120a582ee19d810a18b84560a4401b0118896223801a4dc4047001800200380460a68a860068dfe10e979650a805600497021b886ce23580bd015c046004801a1b8843a09a404700486e200685de00080060068a8607380364a38e325548f7e5558fa255894120d180121fc800e5c086ce23582964068b46198862e16780463c980f60b09a2a17999961f9834215e93fe1e095f60854047112867619a825900dc00200d928600693a6004403700486ce0068002001800e24a82964068b464b2801207386e24e983a26fb866a1978095006c6f6004c00e0068046004806a00188961b7843a593401300686c600080565588346019800e00d804621a801a00487fa073821a01c80c60f183f611598f501cc006159821a0bb8512160813e41790566fb834e0d285fe3bb8489015c002001806600d8046004928e0738c2e11a8e324dc929a3d48cea285876e01540671b7801900dc046006888e2258035011c01a0038046019806b1b78115019c0020018a8600380460a6801a004928e073970238c88d623688e6553954a5d686c61b786861a0843a083944a01982b204e8221019c002001800e10e942a1758a360a68dfe5e5898e2a1898a001800e0a68dfe06c81be026825a0ab93060f18362069404700686c60114057001800e1c788be3424047000801200686de4a3800e01193720528a8a11a9702553955623688e661e95021a1868a00fd95200f40470018002004801a1b7928e00381ce2a1970238c88da239954e5d6987a1a1868a011844a04e964e09981b209685121608c4a01a80720158b9a2568c9a2a08bc26a44047000928e0738a8638c955654095620d1954e5be97021fe800e68a80460c2990a09180d206f84464e193b22e78b5e16f40470008a860038a2251280463608d8e02140472ba8ae6266823500fc00261481660098d8218e40272ba8fde663401b001800e24a8296006802622388921bb901a3d4812a1984027001801a003829624a802640e978a2d186625ae86ee10e87a61da8f6a06a8a660198b6e2724027001800e0a5892a009901a5e28662667803e13d82fa1ae403f0018002009801a00380124a387fa0738a86079970238c954e55895525be975a0d18f7e01181da33c84be1a4882e11987821e197063fe91323a5803e66a86ca363944500fc0022a189f63c093ba0aa40271bb801b0008006003829624a83a2009803e006807a2d38dfe40e802e19888965ae9b4901ec00e159401b00180020048026003803e3c7892a0068dfe40e9aea00b8a863fe90ae0c890463d4403f001892a0a5901a6a0822602897ed006c00200382960068b4e0974027001800e24a82960e883ea004813a18285fe209879a16d96ba2078e8e1d0874a1648382007401b00080064a381ce2a18e325548f7e5558fa255396fa5c0800e0a587fa3c78b4e3dc8ffa0098786119882e12f81b2026825a57c80c66ff4013004801a1b78081006c0121b18002001801200381ce01e8d7e3608d8e00692ca0b893721128a8a4a18e3255395625be987a0d1983e00f886a225821a02282ee16b978e0a2945e697900a11680ae0c8403f00180024b280124dc92860278a8a35f800e00f880651780aa546891a116821a13a892e135403f00093722a2803d02ac01200387c2517895620888e62888087021969101ec002001801200381ce00692ca0b8844a4dc8a8a4a18e22558834601e886a225821a022978e0bb9a5e0a2851240285826aa99be025d0de02e408b000800e07380c60f1811e11584de13a83022eb8e0224b83f632598d901ec00200181ce004801a4dc8a8a388954e61e92864b282e2003807a086808a0a285120ba85825e3900a17f9aaa69785d23a280b9022c00208693722a2803e0bb880651783c617c951a71e407b00080060738a86388954e61e801a4b282e21128012027803e00081ce2a18e225559502558983e0d180121f0945e2559a2a2088686239868a0598ae62ba8a426ab403f00192ca0b8844a0d7872e17e8106174984e02c401b1b78013003807a0008006003801a35f802e2a181ce3608d8e0048afa079888e38c954e5be975a61e8cf254795de0b186ee54c402f001829624a8556115845a1064013003829600b803e004825d00bc00600080aa003892a0a583a220982ba4a4802e0fa801a3638d820738a8638c954e558955661e834660f95023e88956022813a18285fe163945e5ae9a8214e862a3a391d2)) (q (ReplayFast.packedGroup 6 0x4a380260068e1e5548f7e5559502553987a005800a2f0899200b803600a88226a6804e072403700080224a38a3e56c8ad900cc006003892a102978a13d402f0038006015901a0fe802200780164a68f5235792da07f88be22c83a666788020b49a065eb87ba136402b00080062d78c424a391d247390724659622589870e01687ce5e1400b000800e0088c424a380260068e1e55889be553975a0fe801e00a840a1bf82d2090800a20888de6a6852e0d897ad00ac01e014401b000800e00180564068022007801633a8a8a006929a3d492da07f88be22c999e46c86126818f661ba8eca33681a1002c00200180260088c424a38016387800a55395565548b5a28e975a61e95023df8ade2a08ae6262899a26589da27789625af95de57c972e5aa95b2421803a1c08089009c0020078d7e367802d002c00e0008022310928e38795523df95563e8950255889be553987a007802601d899a13d8ade2ba840a28f837e6a4803a0028e363af8ece44d400b000899a0028022310801e28089fe01f805a14893b21134027000800e0088c424a38e1e55889be553975a007801635681b207081e2102997a111969a6f48521008c0161b180161b8800e015801e0fe881a00c983666e80366678bf1007c0161b180161b880020038006015801e11280264a38016079888e2a1964e00482b6367804a55395625be975a61e89be13181ba08b869247a8f860f08e6e010919609b9aa2588401f00586e21b1800200581e62238a86009928e670954e5be84be558983e61e801e20b883a2558f8600e401f00080062a1801607980264a399c2553975a1a4888e5be84c612f95523df9556540956260f8c42015801e1c087e20c7873a255913a3c48f02016946a5cb947a56a890e3fc85060c4401f000800600380564068a86005888e07980264a399c255396fa12f84265d6869213195523df956260f8c4200f8956235802a0a5840a5e284662d185561e1818e6b391360078b7601680224db832d00ac00200380264a38a86670956260f80162238956079954e5d686925be84c65548f7e23a987247d805a57981b6022802a6a2403f000800600581e62a1975a1a4987a009928e1f38a2258b803a3e18252465403b1f080560748015009c0161b1801601580261b88033003881a001800e24a901a0a58b460fe840a5e2860a0179731009c0161b18006009801601586e254c4027000800600581e62238a864a182b6012954e5be975a61e84c608b91ea1a48f8647483c22e397aa465803a420401700080563ac8056005802600f86ce003821a00983fa00c8b8601c403f01593720038002005805604c80ea4a399c25559502558983e553987a009889601189561a1868a23688e600f4047000800e03a802604c928e67086ce225954e5be87c200c81b21d384c60e680fd00cc00e0fe85ad009c00e001901a24a82962d1862e18a850200c8062458861d005c00e03a805601e821a00586ce0fe814211293720038002310928e011956226f8d9e55184261d582725548f7e5558fa2540806621a887622284de13a80820cf9772359802632881661e383866a19131019c00e000928e011956260f86ce0fe89be36787560d8954623c82725558fa2540954e61e985225580261f080820ca841e20e844232491ca2f09a85005c0564dc8006000800e03a805601e80861fd821a16c844a310928e01195523df8f2644d90ae5558fa26fe901a553975a367806621a8316005806a0318502283815a259845d005c00e000800602380161cc80d60ff9721022c0020018c425548f7e5558fa24a39bfd021c00e0fe8119019c00e000800603a805601e821a16c844a310901a4a380465548f7e5558fa2540956260f954e61e8d9e019806a008811a1fd8f266fe87ea035890644d913a23a98720e2877256c8ece3fc407b015807a4dc4083000800e3108fde1f887ce059944a4e2805a009896228389fe01f89920e440273f79b12009405b3c4805901ec00e0008d9e03a928e011956226f807a23c8aae555950209c8fde23f983e34d954e61e889661489561f887ce059941a34e86223fa86963b58ae901ec0564dc800e0018002015901a03a928e011956260f8896019807a023947e00088964a38046558983e1fd895623a8906553987a61495523df95563e8975a5be8c423c99bfa1fa9ac644d944a0268cf622990be547407b0fa9751019c00200380ea4a383fa14087f60a0862e6858955015c6ee00380020158a862a28cea0198136230821a13c83361b7806b0ea82ed015c6ee01580661bd86de00381360fa85f5015c00e015821a01981361b786f60bb83ea19981ed015c05601a4063001800e24a82960c9861e018855901ac0661bd86de003800604d892a0a58169015c00222580564a48046553955661e8ff6474807a413911e01a407b00080564a48896011954e61e91d241c9852558983e5be90463f18fbe0248e7e25587ce20f8a2101ac00201592922258046553987a) (ReplayFast.packedGroup 4 0x5be954e1b8807e0148011001c06e01d8072018809e016400301780021bb86f601d803a01083ea001806a18240030178016022800e000807e013803a015825a0038076006400f013803a0bc800e0204003553987a5be808a017804e01d803a005888e079887a1b880921318042011803e3e183c2000801b02682a608e8192063801a0128b45000d5523df954e61e975a000898a0238f4200a40a3013803d017c6c61b78089003c05e13d400b003800a065409f00287a9026c00a0af400347a8001001c006683409700286f9024ccf6000408f00395e9022c00e0028615021c00a17a408300385b101fd9c2000407b002800650a4077001800a40e4073001800a37f406f001892901ac00e20340670028299017c00e040405b0038501015c00e04d40530028485013c00a10e404b0019151011c00a101404300383f900fc006593403b002829d00dc00e0cd40332a2800100bca8600040274a38001008d286000401f4a48001006c00a2c24017002800e02d80e9002c0161b18056002844a007801a01b400b002801b1b88015002c0161b1800e0018056008801e005901a002886a224929a3d4802e4b68bfa47781fd002c006000800e007805640680320088c42))) (q (ReplayFast.packedGroup 2 0x1086f60034003002800600080161b1801208688c2021803613c401700386ee002821a02540131b1800a08682ed003c0a2000c032000400b00b8001001ccea000c002009801e01e804e0089779000c002017800600386ee002400f000805e001806601c806e1558426005888e07984be) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z61:=zl 1 0 [3,5,9,17,33] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z521:=zu 10 0 [11,2,42] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  have Z530:=zu 10 0 [14,2,42] (by decide)
  have Z531:=zu 10 0 [14,26,42] (by decide)
  have Z532:=zu 10 0 [2,26,42] (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z536:=zl 10 0 [11,8,2,26,42] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z564:=zl 10 1 [8,14,2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z569:=zu 11 0 [10,9,43] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z575:=zu 11 0 [10,27,43] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z595:=zu 11 1 [10,9,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z600:=zu 11 1 [10,3,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z620:=zu 12 0 [13,14,4] (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z627:=zu 12 0 [13,4,44] (by decide)
  have Z632:=zu 12 0 [14,4,28] (by decide)
  have Z633:=zu 12 0 [14,4,44] (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z640:=zl 12 0 [13,14,8,4,44] (by decide)
  have Z643:=zl 12 0 [13,8,4,28,44] (by decide)
  have Z644:=zl 12 0 [14,8,4,28,44] (by decide)
  have Z646:=zu 12 1 [13,14,4] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z652:=zu 12 1 [13,4,28] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z658:=zu 12 1 [14,4,28] (by decide)
  have Z659:=zu 12 1 [14,4,44] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z666:=zl 12 1 [13,14,8,4,44] (by decide)
  have Z667:=zl 12 1 [13,14,8,28,44] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z678:=zu 13 0 [12,9,45] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z680:=zu 13 0 [12,5,45] (by decide)
  have Z681:=zu 13 0 [12,29,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z690:=zu 13 0 [9,29,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z706:=zu 13 1 [12,5,45] (by decide)
  have Z707:=zu 13 1 [12,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z735:=zu 14 0 [12,10,6] (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z737:=zu 14 0 [12,10,46] (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z740:=zu 14 0 [12,30,46] (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z742:=zu 14 0 [10,6,46] (by decide)
  have Z743:=zu 14 0 [10,30,46] (by decide)
  have Z744:=zu 14 0 [6,30,46] (by decide)
  have Z745:=zl 14 0 [15,12,10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z763:=zu 14 1 [12,10,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z765:=zu 14 1 [12,6,46] (by decide)
  have Z766:=zu 14 1 [12,30,46] (by decide)
  have Z769:=zu 14 1 [10,30,46] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  intro h16 h24 h32 h40 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u88 := (R u24 (m.sepC 23 (by decide)) 24)
  have u25 := (m.pinC 24 0 (by decide))
  have u89 := (m.pinC 24 1 (by decide))
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u9 := (m.forcedC 8 0 (by decide))
  have u73 := (m.forcedC 8 1 (by decide))
  have u17 := (m.forcedC 16 0 (by decide))
  have u81 := (m.forcedC 16 1 (by decide))
  have u33 := (m.forcedC 32 0 (by decide))
  have u97 := (m.forcedC 32 1 (by decide))
  have u57 := (m.forcedC 56 0 (by decide))
  have u121 := (m.forcedC 56 1 (by decide))
  have b1 := C4Bank4242222x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have b25 := C4Bank4242222x25 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u25 (@R f) m.upC
  have b41 := C4Bank4242222x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have b49 := C4Bank4242222x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have b65 := C4Bank4242222x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have b89 := C4Bank4242222x89 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u89 (@R f) m.upC
  have b105 := C4Bank4242222x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have b113 := C4Bank4242222x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨b1.1.1.1.1.1,(zu 54 1 [55,52,38] (by decide)),b1.1.1.1.1.1,b1.1.1.1.1.1⟩,⟨Z599,(zb 18 1 (by decide)),Z599,Z599⟩,(zu 27 1 [26,19,11] (by decide)),b105.2.1.2.1.1⟩,⟨⟨Z172,(R (zl 58 1 [59,56,50,42,26] (by decide)) u121 121),Z172,Z172⟩,⟨Z737,(zb 38 3 (by decide)),Z737,Z737⟩,(zu 30 0 [28,22,62] (by decide)),(zu 45 0 [44,61,13] (by decide))⟩,⟨⟨Z276,(zu 62 0 [60,54,30] (by decide)),Z276,Z276⟩,⟨(R Z1039 u116 116),(zb 59 2 (by decide)),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (zl 35 0 [34,33,39,43,3] (by decide)) u40 40),(zl 46 1 [47,44,42,38,62] (by decide))⟩,⟨⟨Z459,(m.conC 8 (by decide)),Z459,Z459⟩,b25.1.1.1.1.1,(zl 38 1 [39,36,34,46,6] (by decide)),(zu 51 0 [50,59,35] (by decide))⟩⟩,⟨⟨⟨b1.1.2.1.2.2,(zl 54 1 [52,50,62,38,22] (by decide)),b1.1.2.1.2.2,b1.1.2.1.2.2⟩,⟨Z634,(zb 24 2 (by decide)),Z634,Z634⟩,b89.2.1.2.2.2,(zu 43 0 [47,35,59] (by decide))⟩,⟨⟨Z188,(zu 59 1 [58,57,27] (by decide)),Z188,Z188⟩,⟨Z766,(zb 44 4 (by decide)),Z766,Z766⟩,(R u32 (zu 31 0 [30,29,27] (by decide)) 32),(zu 45 1 [47,41,37] (by decide))⟩,⟨⟨Z300,(zl 62 1 [63,60,54,46,30] (by decide)),Z300,Z300⟩,⟨(R Z1093 u81 81),(zb 61 3 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(zu 36 0 [37,38,4] (by decide)),(zu 47 1 [46,43,63] (by decide))⟩,⟨⟨Z499,(zb 5 4 (by decide)),Z499,Z499⟩,b89.1.1.1.2.2,(zu 39 1 [35,47,7] (by decide)),b49.2.2.2.1.2⟩⟩,⟨⟨⟨b1.1.2.2.2.2,(R (zl 57 0 [56,59,49,41,25] (by decide)) u57 57),b1.1.2.2.2.2,b1.1.2.2.2.2⟩,⟨(R Z669 u73 73),(zb 31 0 (by decide)),(R Z669 u73 73),(R Z669 u73 73)⟩,(R u32 (zu 29 0 [31,25,21] (by decide)) 32),(zu 43 1 [47,35,59] (by decide))⟩,⟨⟨Z218,(zu 60 0 [61,44,28] (by decide)),Z218,Z218⟩,⟨Z921,(zb 49 4 (by decide)),Z921,Z921⟩,(R (zl 33 1 [32,35,37,41,49] (by decide)) u97 97),(zu 46 0 [47,44,38] (by decide))⟩,⟨⟨Z329,(R u32 (zu 63 0 [61,55,31] (by decide)) 32),Z329,Z329⟩,⟨(R u24 Z1153 24),(m.filledC 22 (by decide)),(R u24 Z1153 24),(R u24 Z1153 24)⟩,(R (R (zl 37 0 [36,39,33,45,53] (by decide)) u40 40) u54 54),b113.1.1.1.1⟩,⟨⟨Z530,(zb 10 2 (by decide)),Z530,Z530⟩,b25.2.1.1.2.1,b41.1.2.1.1.2,(R u118 (zu 53 1 [55,49,61] (by decide)) 118)⟩⟩,⟨⟨⟨Z139,(zu 58 0 [59,50,26] (by decide)),Z139,Z139⟩,⟨Z696,(zb 35 0 (by decide)),Z696,Z696⟩,(zu 29 1 [21,13,61] (by decide)),b105.2.1.2.2.2⟩,⟨⟨Z257,(R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54),Z257,Z257⟩,⟨Z972,(zb 55 3 (by decide)),Z972,Z972⟩,(zu 34 1 [38,50,2] (by decide)),(zu 46 1 [47,44,38] (by decide))⟩,⟨⟨Z348,(R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96),Z348,Z348⟩,(R (zl 22 1 [23,18,30,6,54] (by decide)) u88 88),(zu 38 0 [36,46,54] (by decide)),b49.1.2.2.2.1⟩,⟨⟨(R Z564 u73 73),(zb 13 1 (by decide)),(R Z564 u73 73),(R Z564 u73 73)⟩,(m.sepC 27 (by decide)),(m.sepC 42 (by decide)),(zu 54 0 [55,50,62] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.1.1,(zu 54 1 [55,50,22] (by decide)),b65.1.1.1.1.1,b65.1.1.1.1.1⟩,⟨(R Z613 u80 80),(zb 19 5 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,(zu 27 1 [25,19,59] (by decide)),(zu 43 0 [42,47,35] (by decide))⟩,⟨⟨Z176,(zu 59 0 [58,57,27] (by decide)),Z176,Z176⟩,⟨Z742,(zb 40 1 (by decide)),Z742,Z742⟩,(zu 30 1 [28,22,14] (by decide)),(zu 45 0 [47,37,61] (by decide))⟩,⟨⟨Z285,(zl 62 0 [63,60,58,54,46] (by decide)),Z285,Z285⟩,⟨Z1044,(zb 59 5 (by decide)),Z1044,Z1044⟩,(zu 35 1 [34,33,3] (by decide)),(zl 46 1 [47,42,38,62,14] (by decide))⟩,⟨⟨Z474,(m.conC 11 (by decide)),Z474,Z474⟩,b89.1.1.1.1.1,(zl 38 1 [36,34,46,54,6] (by decide)),(zu 51 0 [49,59,35] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.1.2,(R u118 (zu 55 1 [54,53,63] (by decide)) 118),b65.1.1.2.1.2,b65.1.1.2.1.2⟩,⟨(R Z644 u9 9),(zb 25 5 (by decide)),(R Z644 u9 9),(R Z644 u9 9)⟩,b89.2.2.2.1.1,(zu 43 1 [42,47,35] (by decide))⟩,⟨⟨Z192,(R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116),Z192,Z192⟩,⟨(R Z773 u80 80),(zb 47 2 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u32 (R u24 (zu 31 0 [27,23,63] (by decide)) 24) 32),(zu 45 1 [47,61,13] (by decide))⟩,⟨⟨Z307,(zu 63 0 [62,61,59] (by decide)),Z307,Z307⟩,⟨(R Z1120 u54 54),(m.conC 6 (by decide)),(R Z1120 u54 54),(R Z1120 u54 54)⟩,(R (zl 36 0 [38,32,44,52,4] (by decide)) u33 33),(zu 47 1 [45,39,63] (by decide))⟩,⟨⟨Z504,(zb 7 1 (by decide)),Z504,Z504⟩,b89.1.1.2.2.2,(zl 39 1 [38,37,35,47,7] (by decide)),(R u118 b113.2.1.2.2.1 118)⟩⟩,⟨⟨⟨b1.2.1.2.1.1,(zu 57 1 [59,61,25] (by decide)),b1.2.1.2.1.1,b1.2.1.2.1.1⟩,⟨Z677,(zb 31 4 (by decide)),Z677,Z677⟩,(R u32 (zu 29 0 [31,21,61] (by decide)) 32),(zl 43 1 [42,41,47,35,59] (by decide))⟩,⟨⟨b65.2.2.1.2.1,(R (zl 60 0 [61,56,52,44,28] (by decide)) u57 57),b65.2.2.1.2.1,b65.2.2.1.2.1⟩,⟨Z928,(zb 51 1 (by decide)),Z928,Z928⟩,(zu 34 0 [35,38,42] (by decide)),(zu 46 0 [47,42,62] (by decide))⟩,⟨⟨Z333,(R u32 (zu 63 0 [55,47,31] (by decide)) 32),Z333,Z333⟩,⟨Z1166,(m.filledC 47 (by decide)),Z1166,Z1166⟩,(R (zl 37 0 [36,33,45,53,5] (by decide)) u54 54),(m.sepC 49 (by decide))⟩,⟨⟨(R Z536 u9 9),(zb 11 1 (by decide)),(R Z536 u9 9),(R Z536 u9 9)⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(R u118 (zu 53 1 [55,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z150,(zu 58 0 [62,42,26] (by decide)),Z150,Z150⟩,⟨Z706,(zb 35 5 (by decide)),Z706,Z706⟩,(R (zl 29 1 [31,25,21,13,61] (by decide)) u96 96),b105.2.2.1.2.2⟩,⟨⟨Z262,(R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54),Z262,Z262⟩,⟨(R Z988 u81 81),(zb 57 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,(m.sepC 35 (by decide)),(zu 46 1 [47,42,62] (by decide))⟩,⟨⟨(R u24 Z356 24),(m.conC 0 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,(R u24 (zu 23 0 [22,19,7] (by decide)) 24),(zu 38 0 [34,54,6] (by decide)),b49.2.1.2.2.1⟩,⟨⟨Z569,(zb 13 5 (by decide)),Z569,Z569⟩,(zu 27 0 [26,19,11] (by decide)),b41.2.1.1.2.2,(zu 54 0 [55,38,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zu 54 1 [52,62,38] (by decide)),Z35,Z35⟩,⟨(R Z617 u80 80),(zb 20 5 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,(m.sepC 28 (by decide)),(zu 43 0 [42,35,11] (by decide))⟩,⟨⟨Z180,(zu 59 0 [57,51,27] (by decide)),Z180,Z180⟩,⟨(R Z746 u16 16),(zb 40 5 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,(zu 30 1 [26,22,62] (by decide)),(zu 45 0 [41,37,13] (by decide))⟩,⟨⟨Z289,(zl 62 0 [63,58,54,46,30] (by decide)),Z289,Z289⟩,⟨(R Z1067 u17 17),(zb 60 2 (by decide)),(R Z1067 u17 17),(R Z1067 u17 17)⟩,(zl 35 1 [34,33,39,43,3] (by decide)),(R (R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16) u40 40)⟩,⟨⟨(R Z480 u9 9),(zb 2 2 (by decide)),(R Z480 u9 9),(R Z480 u9 9)⟩,(m.sepC 25 (by decide)),(zu 39 1 [38,47,55] (by decide)),(zu 51 0 [55,59,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.2,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u116 116),b65.1.2.1.1.2,b65.1.2.1.1.2⟩,⟨Z652,(zb 27 1 (by decide)),Z652,Z652⟩,b89.2.2.2.2.2.2,(zu 43 1 [42,35,11] (by decide))⟩,⟨⟨b1.2.2.1.1.1,(R (zl 59 1 [58,63,51,43,27] (by decide)) u116 116),b1.2.2.1.1.1,b1.2.2.1.1.1⟩,⟨Z883,(zb 47 5 (by decide)),Z883,Z883⟩,(zu 33 0 [35,37,49] (by decide)),(zu 45 1 [37,61,13] (by decide))⟩,⟨⟨Z315,(R u32 (zu 63 0 [62,59,31] (by decide)) 32),Z315,Z315⟩,⟨Z1129,(zb 62 4 (by decide)),Z1129,Z1129⟩,(R (zl 36 1 [37,38,32,44,52] (by decide)) u97 97),(R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80)⟩,⟨⟨Z512,(zb 9 0 (by decide)),Z512,Z512⟩,b89.1.2.1.2.2,(R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u57 57),b113.2.2.1.2.2⟩⟩,⟨⟨⟨b65.1.2.2.2.1,(R (zl 57 1 [56,59,61,41,25] (by decide)) u121 121),b65.1.2.2.2.1,b65.1.2.2.2.1⟩,⟨Z681,(zb 33 2 (by decide)),Z681,Z681⟩,(zu 29 0 [21,13,61] (by decide)),(m.sepC 44 (by decide))⟩,⟨⟨b65.2.2.2.2.1,(zu 60 1 [61,62,28] (by decide)),b65.2.2.2.2.1,b65.2.2.2.2.1⟩,⟨(R Z957 u17 17),(zb 52 4 (by decide)),(R Z957 u17 17),(R Z957 u17 17)⟩,(R (zl 34 0 [35,32,42,50,2] (by decide)) u33 33),(zu 46 0 [47,62,14] (by decide))⟩,⟨⟨Z340,(zu 63 1 [62,59,55] (by decide)),Z340,Z340⟩,⟨Z1187,(m.filledC 62 (by decide)),Z1187,Z1187⟩,(zu 37 1 [39,33,45] (by decide)),(R (zl 49 0 [51,53,57,33,17] (by decide)) u54 54)⟩,⟨⟨Z545,(zb 11 5 (by decide)),Z545,Z545⟩,b89.2.1.1.1.1,b105.1.1.2.2.1,(R u118 (zu 53 1 [61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z155,(zu 58 1 [59,62,42] (by decide)),Z155,Z155⟩,⟨(R Z719 u80 80),(zb 37 0 (by decide)),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 (zu 30 0 [31,28,62] (by decide)) 32),b105.2.2.2.2.2.2⟩,⟨⟨Z266,(zu 61 1 [60,45,29] (by decide)),Z266,Z266⟩,⟨(R u24 Z1008 24),(zb 57 5 (by decide)),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(zu 35 0 [34,43,51] (by decide)),(zu 46 1 [47,62,14] (by decide))⟩,⟨⟨Z380,(m.conC 2 (by decide)),Z380,Z380⟩,(R u32 (R u24 (zu 23 0 [21,19,31] (by decide)) 24) 32),(R (zl 38 0 [39,36,34,54,6] (by decide)) u40 40),b113.1.2.2.2.1⟩,⟨⟨Z581,(zb 14 3 (by decide)),Z581,Z581⟩,(R u32 (zu 27 0 [25,31,59] (by decide)) 32),(zl 42 0 [43,46,34,58,10] (by decide)),(zu 54 0 [50,62,38] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.2.2.1,(zu 54 1 [50,62,22] (by decide)),b1.1.1.2.2.1,b1.1.1.2.2.1⟩,⟨Z622,(zb 23 1 (by decide)),Z622,Z622⟩,b25.2.2.2.1.2,(zu 43 0 [41,47,11] (by decide))⟩,⟨⟨Z184,(zl 59 0 [58,57,63,43,27] (by decide)),Z184,Z184⟩,⟨Z761,(zb 42 5 (by decide)),Z761,Z761⟩,(R (zl 30 1 [31,28,26,22,62] (by decide)) u96 96),(zu 45 1 [44,47,13] (by decide))⟩,⟨⟨Z295,(zu 62 1 [58,46,30] (by decide)),Z295,Z295⟩,⟨Z1072,(zb 61 0 (by decide)),Z1072,Z1072⟩,(R (zl 35 1 [33,39,43,51,3] (by decide)) u116 116),(R (R (zl 47 0 [45,43,39,63,15] (by decide)) u16 16) u40 40)⟩,⟨⟨(R Z484 u9 9),(zb 4 3 (by decide)),(R Z484 u9 9),(R Z484 u9 9)⟩,b25.1.2.1.1.1,(zu 39 1 [37,47,55] (by decide)),(zl 51 0 [50,49,59,35,19] (by decide))⟩⟩,⟨⟨⟨Z87,(zu 57 0 [59,61,25] (by decide)),Z87,Z87⟩,⟨Z659,(zb 30 1 (by decide)),Z659,Z659⟩,(R u32 (zu 29 0 [28,31,13] (by decide)) 32),(zu 43 1 [41,47,11] (by decide))⟩,⟨⟨b1.2.2.2.1.2,(zu 60 0 [61,62,44] (by decide)),b1.2.2.2.1.2,b1.2.2.2.1.2⟩,⟨(R Z906 u17 17),(zb 48 4 (by decide)),(R Z906 u17 17),(R Z906 u17 17)⟩,(zu 33 1 [35,37,1] (by decide)),(zl 45 1 [44,47,37,61,13] (by decide))⟩,⟨⟨Z320,(zu 63 0 [61,59,55] (by decide)),Z320,Z320⟩,⟨(R u118 Z1139 118),(m.filledC 13 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(zu 37 0 [36,33,45] (by decide)),b49.1.1.1.1⟩,⟨⟨Z520,(zb 9 4 (by decide)),Z520,Z520⟩,b25.1.2.2.1.2,(R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u121 121),(R u118 (zu 53 1 [52,55,37] (by decide)) 118)⟩⟩,⟨⟨⟨b65.2.1.1.2.1,(zu 58 0 [59,62,50] (by decide)),b65.2.1.1.2.1,b65.2.1.1.2.1⟩,⟨(R Z692 u16 16),(zb 34 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,(zu 29 1 [28,13,61] (by decide)),b41.2.2.2.2.1⟩,⟨⟨Z247,(m.sepC 61 (by decide)),Z247,Z247⟩,⟨Z967,(m.conC 3 (by decide)),Z967,Z967⟩,(zu 34 1 [35,38,2] (by decide)),(zu 46 0 [42,38,62] (by decide))⟩,⟨⟨Z344,(zu 63 1 [61,59,47] (by decide)),Z344,Z344⟩,(R (zl 22 1 [23,20,18,30,6] (by decide)) u88 88),(m.sepC 38 (by decide)),b113.1.2.1.2.1⟩,⟨⟨Z555,(zb 12 3 (by decide)),Z555,Z555⟩,b89.2.1.2.1.1,b105.1.2.1.2.1,(R u118 (zl 53 1 [55,49,61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z160,(zu 58 1 [59,42,26] (by decide)),Z160,Z160⟩,⟨(R Z723 u80 80),(zb 37 5 (by decide)),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u32 (zu 30 0 [31,22,14] (by decide)) 32),(zu 45 0 [44,47,61] (by decide))⟩,⟨⟨Z270,(zl 61 1 [60,63,57,45,29] (by decide)),Z270,Z270⟩,⟨Z1029,(zb 58 4 (by decide)),Z1029,Z1029⟩,(zu 35 0 [33,43,3] (by decide)),(zu 46 1 [42,38,62] (by decide))⟩,⟨⟨(R Z402 u88 88),(m.conC 4 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u32 (R u24 (zu 23 0 [19,31,7] (by decide)) 24) 32),(zu 38 1 [39,36,54] (by decide)),b113.2.1.1.2.2⟩,⟨⟨(R Z590 u16 16),(zb 17 2 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 (zu 27 0 [31,19,11] (by decide)) 32),b105.2.1.1.1.1,(zl 54 0 [55,52,50,62,22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1.1.1.1.1.2,(zu 54 1 [55,52,22] (by decide)),b1.1.1.1.1.2,b1.1.1.1.1.2⟩,⟨Z600,(zb 18 3 (by decide)),Z600,Z600⟩,(zu 27 1 [26,19,59] (by decide)),b105.2.1.2.1.2⟩,⟨⟨Z173,(R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121),Z173,Z173⟩,⟨Z738,(zb 38 4 (by decide)),Z738,Z738⟩,(zu 30 0 [26,14,62] (by decide)),(zu 45 0 [47,41,37] (by decide))⟩,⟨⟨Z277,(zu 62 0 [60,46,30] (by decide)),Z277,Z277⟩,⟨(R (R Z1040 u88 88) u116 116),(m.conC 8 (by decide)),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R (zl 35 0 [34,33,39,51,3] (by decide)) u40 40),(zl 46 1 [47,44,42,38,14] (by decide))⟩,⟨⟨Z470,(zb 1 3 (by decide)),Z470,Z470⟩,b25.1.1.1.1.2,(zl 38 1 [39,36,34,54,6] (by decide)),(zu 51 0 [50,35,19] (by decide))⟩⟩,⟨⟨⟨Z61,(m.sepC 55 (by decide)),Z61,Z61⟩,⟨(R Z639 u9 9),(zb 24 3 (by decide)),(R Z639 u9 9),(R Z639 u9 9)⟩,b89.2.2.1.1.2,(zu 43 0 [47,35,11] (by decide))⟩,⟨⟨Z189,(zu 59 1 [58,63,27] (by decide)),Z189,Z189⟩,⟨Z769,(m.conC 4 (by decide)),Z769,Z769⟩,(R u32 (R u24 (zu 31 0 [30,29,23] (by decide)) 24) 32),(zu 45 1 [47,41,61] (by decide))⟩,⟨⟨Z302,(zl 62 1 [63,58,54,46,30] (by decide)),Z302,Z302⟩,⟨(R Z1094 u81 81),(zb 61 4 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(zu 36 0 [37,44,52] (by decide)),(zu 47 1 [46,39,63] (by decide))⟩,⟨⟨Z501,(zb 6 2 (by decide)),Z501,Z501⟩,b89.1.1.2.1.1,(zu 39 1 [35,55,7] (by decide)),b49.2.2.2.2.2⟩⟩,⟨⟨⟨b1.2.1.1.1.1,(R (zl 57 0 [56,61,49,41,25] (by decide)) u57 57),b1.2.1.1.1.1,b1.2.1.1.1.1⟩,⟨(R Z670 u73 73),(zb 31 1 (by decide)),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u32 (zu 29 0 [31,25,13] (by decide)) 32),(zu 43 1 [47,35,11] (by decide))⟩,⟨⟨b65.2.1.2.2.2,(zu 60 0 [62,52,44] (by decide)),b65.2.1.2.2.2,b65.2.1.2.2.2⟩,⟨Z922,(zb 50 0 (by decide)),Z922,Z922⟩,(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(zu 46 0 [47,44,62] (by decide))⟩,⟨⟨Z330,(R u32 (zu 63 0 [61,47,31] (by decide)) 32),Z330,Z330⟩,⟨(R u24 Z1156 24),(m.filledC 35 (by decide)),(R u24 Z1156 24),(R u24 Z1156 24)⟩,(R (zl 37 0 [36,39,33,45,5] (by decide)) u40 40),b113.1.1.1.2.1⟩,⟨⟨Z531,(zb 10 3 (by decide)),Z531,Z531⟩,b25.2.1.1.2.2,b41.1.2.1.2.1,(R u118 (zu 53 1 [55,49,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z141,(zu 58 0 [59,42,26] (by decide)),Z141,Z141⟩,⟨(R Z697 u16 16),(zb 35 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,(R (zl 29 1 [28,31,25,21,61] (by decide)) u96 96),b105.2.2.1.1.1⟩,⟨⟨Z258,(R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54),Z258,Z258⟩,⟨Z980,(m.conC 9 (by decide)),Z980,Z980⟩,(R (zl 34 1 [35,32,38,42,2] (by decide)) u97 97),(zu 46 1 [47,44,62] (by decide))⟩,⟨⟨Z349,(R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96),Z349,Z349⟩,(R u32 (R u24 (zu 23 0 [22,21,31] (by decide)) 24) 32),(zu 38 0 [36,46,6] (by decide)),b49.1.2.2.2.2⟩,⟨⟨Z565,(zb 13 2 (by decide)),Z565,Z565⟩,(R u32 (zu 27 0 [26,31,19] (by decide)) 32),b41.1.2.2.1.2,(zu 54 0 [55,50,38] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.1.2,(zu 54 1 [55,62,38] (by decide)),b65.1.1.1.1.2,b65.1.1.1.1.2⟩,⟨(R Z614 u80 80),(zb 20 2 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,(zu 27 1 [25,11,59] (by decide)),(zu 43 0 [42,47,59] (by decide))⟩,⟨⟨Z177,(zu 59 0 [58,51,27] (by decide)),Z177,Z177⟩,⟨Z743,(zb 40 2 (by decide)),Z743,Z743⟩,(zu 30 1 [28,22,62] (by decide)),(zu 45 0 [47,37,13] (by decide))⟩,⟨⟨Z286,(zl 62 0 [63,60,58,54,30] (by decide)),Z286,Z286⟩,⟨Z1050,(zb 60 0 (by decide)),Z1050,Z1050⟩,(zu 35 1 [34,43,3] (by decide)),(zl 46 1 [44,42,38,62,14] (by decide))⟩,⟨⟨Z475,(zb 2 0 (by decide)),Z475,Z475⟩,b89.1.1.1.1.2,(zu 39 1 [38,37,7] (by decide)),(zu 51 0 [49,59,19] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.2.1,(R u118 (zu 55 1 [54,53,39] (by decide)) 118),b65.1.1.2.2.1,b65.1.1.2.2.1⟩,⟨Z646,(zb 26 0 (by decide)),Z646,Z646⟩,b89.2.2.2.1.2,(zu 43 1 [42,47,59] (by decide))⟩,⟨⟨Z193,(R (zl 59 1 [58,57,63,51,27] (by decide)) u116 116),Z193,Z193⟩,⟨(R Z774 u80 80),(zb 47 3 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u32 (R (zl 31 0 [30,29,27,15,63] (by decide)) u16 16) 32),(zu 45 1 [41,37,61] (by decide))⟩,⟨⟨Z308,(zu 63 0 [62,61,55] (by decide)),Z308,Z308⟩,⟨Z1126,(zb 62 1 (by decide)),Z1126,Z1126⟩,(zu 36 1 [38,44,52] (by decide)),(zu 47 1 [43,39,63] (by decide))⟩,⟨⟨(R Z508 u73 73),(zb 7 2 (by decide)),(R Z508 u73 73),(R Z508 u73 73)⟩,b89.1.2.1.1.1,b41.1.1.1.1.1,(R u118 b113.2.1.2.2.2 118)⟩⟩,⟨⟨⟨b1.2.1.2.1.2,(zu 57 1 [59,49,25] (by decide)),b1.2.1.2.1.2,b1.2.1.2.1.2⟩,⟨Z678,(zb 31 5 (by decide)),Z678,Z678⟩,(R u32 (zu 29 0 [31,13,61] (by decide)) 32),(zl 43 1 [42,41,47,35,11] (by decide))⟩,⟨⟨b65.2.2.1.2.2,(R (zl 60 0 [62,56,52,44,28] (by decide)) u57 57),b65.2.2.1.2.2,b65.2.2.1.2.2⟩,⟨(R Z933 u81 81),(zb 52 0 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,(zu 34 0 [35,38,50] (by decide)),(zu 46 0 [47,42,14] (by decide))⟩,⟨⟨Z334,(zu 63 1 [62,61,59] (by decide)),Z334,Z334⟩,⟨Z1174,(m.filledC 55 (by decide)),Z1174,Z1174⟩,(R (R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40) u54 54),b49.1.1.2.1⟩,⟨⟨(R Z538 u9 9),(zb 11 2 (by decide)),(R Z538 u9 9),(R Z538 u9 9)⟩,b89.1.2.2.1.2,b105.1.1.1.2.2,(R u118 (zu 53 1 [55,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z151,(R (zl 58 0 [59,56,50,42,26] (by decide)) u57 57),Z151,Z151⟩,⟨Z707,(zb 36 2 (by decide)),Z707,Z707⟩,(m.sepC 30 (by decide)),b105.2.2.2.1.1⟩,⟨⟨Z263,(R u118 (zu 61 1 [60,57,53] (by decide)) 118),Z263,Z263⟩,⟨Z989,(zb 57 2 (by decide)),Z989,Z989⟩,(zu 35 0 [34,33,43] (by decide)),(zu 46 1 [47,42,14] (by decide))⟩,⟨⟨(R u24 Z359 24),(zb 0 1 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u24 (zu 23 0 [22,19,55] (by decide)) 24),(zu 38 0 [46,54,6] (by decide)),b49.2.2.1.1⟩,⟨⟨Z573,(zb 14 0 (by decide)),Z573,Z573⟩,(zu 27 0 [26,11,59] (by decide)),b41.2.1.2.1.1,(zu 54 0 [52,62,38] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.1.2.2,(zu 54 1 [52,62,22] (by decide)),b1.1.1.1.2.2,b1.1.1.1.2.2⟩,⟨Z618,(zb 21 1 (by decide)),Z618,Z618⟩,b25.2.2.1.1.2,(zu 43 0 [42,59,11] (by decide))⟩,⟨⟨Z181,(zu 59 0 [57,43,27] (by decide)),Z181,Z181⟩,⟨(R Z747 u16 16),(zb 41 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,(zu 30 1 [26,14,62] (by decide)),(zu 45 0 [41,61,13] (by decide))⟩,⟨⟨Z290,(zu 62 1 [63,58,30] (by decide)),Z290,Z290⟩,⟨(R Z1068 u17 17),(zb 60 3 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (zl 35 1 [34,33,39,51,3] (by decide)) u116 116),(R (zl 47 0 [46,45,43,63,15] (by decide)) u16 16)⟩,⟨⟨(R Z481 u9 9),(zb 2 3 (by decide)),(R Z481 u9 9),(R Z481 u9 9)⟩,b25.1.1.1.2.2,(zu 39 1 [38,47,7] (by decide)),(zu 51 0 [59,35,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.1,(m.sepC 57 (by decide)),b65.1.2.1.2.1,b65.1.2.1.2.1⟩,⟨Z653,(zb 28 0 (by decide)),Z653,Z653⟩,(zl 28 1 [29,30,20,12,60] (by decide)),(zu 43 1 [42,59,11] (by decide))⟩,⟨⟨b1.2.2.1.1.2,(R (zl 59 1 [57,63,51,43,27] (by decide)) u116 116),b1.2.2.1.1.2,b1.2.2.1.1.2⟩,⟨Z898,(zb 48 0 (by decide)),Z898,Z898⟩,(zu 33 0 [35,37,1] (by decide)),(zl 45 1 [44,47,41,37,61] (by decide))⟩,⟨⟨Z316,(zu 63 0 [62,55,47] (by decide)),Z316,Z316⟩,⟨(R u118 Z1130 118),(zb 62 5 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R (zl 36 1 [37,32,44,52,4] (by decide)) u97 97),(R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z517,(zb 9 1 (by decide)),Z517,Z517⟩,b89.1.2.2.1.1,b105.1.1.1.1.1,b113.2.2.2.2.1⟩⟩,⟨⟨⟨b65.1.2.2.2.2,(R (zl 57 1 [56,59,49,41,25] (by decide)) u121 121),b65.1.2.2.2.2,b65.1.2.2.2.2⟩,⟨Z688,(zb 33 3 (by decide)),Z688,Z688⟩,(zl 29 0 [28,25,21,13,61] (by decide)),b41.2.2.1.1.2⟩,⟨⟨b65.2.2.2.2.2.1,(zu 60 1 [62,44,28] (by decide)),b65.2.2.2.2.2.1,b65.2.2.2.2.2.1⟩,⟨(R Z958 u17 17),(zb 54 0 (by decide)),(R Z958 u17 17),(R Z958 u17 17)⟩,(R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33),(zu 46 0 [44,38,62] (by decide))⟩,⟨⟨Z341,(zu 63 1 [62,59,47] (by decide)),Z341,Z341⟩,(zu 22 1 [18,30,6] (by decide)),(R u118 (zu 37 1 [39,45,53] (by decide)) 118),(R u118 b113.1.1.2.1 118)⟩,⟨⟨Z546,(zb 12 0 (by decide)),Z546,Z546⟩,b89.2.1.1.1.2,b105.1.1.2.2.2,(R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z156,(zu 58 1 [59,62,26] (by decide)),Z156,Z156⟩,⟨(R Z720 u80 80),(zb 37 1 (by decide)),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 (zu 30 0 [31,26,22] (by decide)) 32),(zl 44 1 [45,46,36,60,12] (by decide))⟩,⟨⟨Z267,(zu 61 1 [63,45,29] (by decide)),Z267,Z267⟩,⟨Z1013,(zb 58 1 (by decide)),Z1013,Z1013⟩,(zu 35 0 [34,43,3] (by decide)),(zu 46 1 [44,38,62] (by decide))⟩,⟨⟨Z383,(zb 0 3 (by decide)),Z383,Z383⟩,(R u24 (zu 23 0 [21,19,55] (by decide)) 24),(R (zl 38 0 [39,36,46,54,6] (by decide)) u40 40),b113.1.2.2.2.2⟩,⟨⟨(R Z586 u16 16),(zb 14 4 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,(zu 27 0 [25,19,11] (by decide)),b105.1.2.2.1.2,(zu 54 0 [50,62,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.2.2.2,(zu 54 1 [50,38,22] (by decide)),b1.1.1.2.2.2,b1.1.1.2.2.2⟩,⟨Z627,(zb 23 3 (by decide)),Z627,Z627⟩,b25.2.2.2.2.1,(zu 43 0 [41,35,59] (by decide))⟩,⟨⟨Z185,(zl 59 0 [58,63,51,43,27] (by decide)),Z185,Z185⟩,⟨Z763,(zb 44 0 (by decide)),Z763,Z763⟩,(R (zl 30 1 [31,28,26,14,62] (by decide)) u96 96),(zu 45 1 [44,37,61] (by decide))⟩,⟨⟨Z297,(zl 62 1 [63,60,58,54,46] (by decide)),Z297,Z297⟩,⟨Z1076,(zb 61 1 (by decide)),Z1076,Z1076⟩,(m.sepC 36 (by decide)),(zu 47 1 [46,45,39] (by decide))⟩,⟨⟨Z496,(zb 5 0 (by decide)),Z496,Z496⟩,b25.1.2.1.1.2,(zu 39 1 [37,47,7] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨⟨Z88,(zu 57 0 [59,49,25] (by decide)),Z88,Z88⟩,⟨Z660,(zb 30 2 (by decide)),Z660,Z660⟩,(R u32 (zu 29 0 [28,31,61] (by decide)) 32),(zu 43 1 [41,35,59] (by decide))⟩,⟨⟨b1.2.2.2.2.1,(zu 60 0 [61,62,28] (by decide)),b1.2.2.2.2.1,b1.2.2.2.2.1⟩,⟨(R Z907 u17 17),(zb 48 5 (by decide)),(R Z907 u17 17),(R Z907 u17 17)⟩,(zu 33 1 [35,41,49] (by decide)),(zl 45 1 [44,41,37,61,13] (by decide))⟩,⟨⟨Z321,(zu 63 0 [61,59,47] (by decide)),Z321,Z321⟩,⟨(R u118 Z1140 118),(m.filledC 14 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(zu 37 0 [36,33,5] (by decide)),b49.1.1.1.2.1⟩,⟨⟨Z521,(zb 9 5 (by decide)),Z521,Z521⟩,b25.1.2.2.2.2,(m.sepC 41 (by decide)),(R u118 (zu 53 1 [52,55,21] (by decide)) 118)⟩⟩,⟨⟨⟨b65.2.1.1.2.2,(zu 58 0 [59,62,42] (by decide)),b65.2.1.1.2.2,b65.2.1.1.2.2⟩,⟨(R Z693 u16 16),(zb 34 3 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,(zu 29 1 [25,21,13] (by decide)),b41.2.2.2.2.2.1⟩,⟨⟨Z251,(zu 61 0 [60,57,29] (by decide)),Z251,Z251⟩,⟨Z968,(zb 55 0 (by decide)),Z968,Z968⟩,(zu 34 1 [35,42,2] (by decide)),(zu 46 0 [42,38,14] (by decide))⟩,⟨⟨Z345,(zu 63 1 [61,55,47] (by decide)),Z345,Z345⟩,(R (zl 22 1 [23,20,18,30,54] (by decide)) u88 88),(zu 38 0 [36,34,46] (by decide)),b113.1.2.1.2.2⟩,⟨⟨Z556,(zb 12 4 (by decide)),Z556,Z556⟩,b89.2.1.2.1.2,b105.1.2.1.2.2,(m.sepC 54 (by decide))⟩⟩,⟨⟨⟨Z161,(zu 58 1 [62,50,42] (by decide)),Z161,Z161⟩,⟨Z724,(zb 38 0 (by decide)),Z724,Z724⟩,(R u32 (zu 30 0 [31,22,62] (by decide)) 32),(zu 45 0 [44,47,13] (by decide))⟩,⟨⟨Z272,(m.sepC 62 (by decide)),Z272,Z272⟩,⟨(R Z1036 u88 88),(zb 58 5 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(zu 35 0 [33,51,3] (by decide)),(zu 46 1 [42,38,14] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 0 5 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u32 (R u24 (zu 23 0 [19,31,55] (by decide)) 24) 32),(zu 38 1 [34,46,6] (by decide)),(R (zl 50 1 [51,54,58,34,18] (by decide)) u116 116)⟩,⟨⟨(R Z591 u16 16),(zb 17 3 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u32 (zu 27 0 [31,19,59] (by decide)) 32),b105.2.1.1.1.2,(zl 54 0 [55,52,50,38,22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1.1.1.1.2.1,(zu 54 1 [55,50,62] (by decide)),b1.1.1.1.2.1,b1.1.1.1.2.1⟩,⟨Z605,(zb 18 4 (by decide)),Z605,Z605⟩,(zu 27 1 [26,11,59] (by decide)),b105.2.1.2.2.1⟩,⟨⟨Z174,(m.sepC 59 (by decide)),Z174,Z174⟩,⟨Z740,(zb 38 5 (by decide)),Z740,Z740⟩,(zu 30 0 [22,14,62] (by decide)),(zu 45 0 [47,41,61] (by decide))⟩,⟨⟨Z281,(zu 62 0 [58,54,46] (by decide)),Z281,Z281⟩,⟨(R (R Z1041 u88 88) u116 116),(zb 59 3 (by decide)),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R (zl 35 0 [34,39,43,51,3] (by decide)) u40 40),(zl 46 1 [47,44,42,62,14] (by decide))⟩,⟨⟨Z471,(m.conC 9 (by decide)),Z471,Z471⟩,b25.1.1.1.2.1,(zl 38 1 [39,36,46,54,6] (by decide)),(zu 51 0 [49,55,59] (by decide))⟩⟩,⟨⟨⟨b65.1.1.1.2.2,(R u24 (zu 55 0 [54,51,23] (by decide)) 24),b65.1.1.1.2.2,b65.1.1.1.2.2⟩,⟨(R Z640 u9 9),(zb 24 4 (by decide)),(R Z640 u9 9),(R Z640 u9 9)⟩,b89.2.2.1.2.1,(zu 43 0 [47,59,11] (by decide))⟩,⟨⟨Z190,(zu 59 1 [58,43,27] (by decide)),Z190,Z190⟩,⟨(R Z771 u80 80),(zb 47 0 (by decide)),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u32 (R u24 (zu 31 0 [30,27,23] (by decide)) 24) 32),(zu 45 1 [47,41,13] (by decide))⟩,⟨⟨Z304,(zl 62 1 [60,58,54,46,30] (by decide)),Z304,Z304⟩,⟨Z1095,(zb 61 5 (by decide)),Z1095,Z1095⟩,(zu 36 0 [37,44,4] (by decide)),(zu 47 1 [45,43,39] (by decide))⟩,⟨⟨Z502,(zb 6 4 (by decide)),Z502,Z502⟩,b89.1.1.2.1.2,(zu 39 1 [47,55,7] (by decide)),(R (zl 52 0 [53,54,60,36,20] (by decide)) u54 54)⟩⟩,⟨⟨⟨b1.2.1.1.1.2,(zu 57 1 [59,61,49] (by decide)),b1.2.1.1.1.2,b1.2.1.1.1.2⟩,⟨Z671,(zb 31 2 (by decide)),Z671,Z671⟩,(R u32 (zu 29 0 [31,25,61] (by decide)) 32),(zu 43 1 [47,59,11] (by decide))⟩,⟨⟨b65.2.2.1.1.1,(zu 60 0 [62,52,28] (by decide)),b65.2.2.1.1.1,b65.2.2.1.1.1⟩,⟨Z923,(zb 50 5 (by decide)),Z923,Z923⟩,(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),(zu 46 0 [47,44,14] (by decide))⟩,⟨⟨Z331,(R u32 (zu 63 0 [59,55,31] (by decide)) 32),Z331,Z331⟩,⟨(R u24 Z1157 24),(m.filledC 37 (by decide)),(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R (R (zl 37 0 [36,39,33,53,5] (by decide)) u40 40) u54 54),b113.1.1.1.2.2⟩,⟨⟨Z532,(zb 10 4 (by decide)),Z532,Z532⟩,b25.2.1.2.1.1,b41.1.2.1.2.2,(R u118 (zu 53 1 [55,49,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z146,(zu 58 0 [62,50,42] (by decide)),Z146,Z146⟩,⟨Z702,(zb 35 2 (by decide)),Z702,Z702⟩,(R (zl 29 1 [28,31,25,13,61] (by decide)) u96 96),b105.2.2.1.1.2⟩,⟨⟨Z260,(zl 61 0 [60,63,57,45,29] (by decide)),Z260,Z260⟩,⟨Z981,(zb 55 4 (by decide)),Z981,Z981⟩,(R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97),(zu 46 1 [47,44,14] (by decide))⟩,⟨⟨Z352,(R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96),Z352,Z352⟩,(R u24 (zu 23 0 [22,21,7] (by decide)) 24),(zu 38 0 [36,54,6] (by decide)),b49.2.1.1.1⟩,⟨⟨Z567,(zb 13 3 (by decide)),Z567,Z567⟩,(R u32 (zu 27 0 [26,31,11] (by decide)) 32),b41.1.2.2.2.2,(zu 54 0 [55,62,38] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.1,(zu 54 1 [55,62,22] (by decide)),b65.1.1.1.2.1,b65.1.1.1.2.1⟩,⟨Z615,(zb 20 3 (by decide)),Z615,Z615⟩,(zu 27 1 [19,11,59] (by decide)),(zu 43 0 [42,47,11] (by decide))⟩,⟨⟨Z178,(zu 59 0 [58,43,27] (by decide)),Z178,Z178⟩,⟨Z744,(zb 40 3 (by decide)),Z744,Z744⟩,(zu 30 1 [28,14,62] (by decide)),(zu 45 0 [47,61,13] (by decide))⟩,⟨⟨Z287,(zl 62 0 [63,60,58,46,30] (by decide)),Z287,Z287⟩,⟨(R Z1063 u17 17),(m.conC 0 (by decide)),(R Z1063 u17 17),(R Z1063 u17 17)⟩,(zu 35 1 [39,43,3] (by decide)),(m.sepC 47 (by decide))⟩,⟨⟨Z476,(m.conC 6 (by decide)),Z476,Z476⟩,b89.1.1.1.2.1,(zu 39 1 [38,35,55] (by decide)),(zu 51 0 [49,35,19] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.2.2,(zu 55 1 [54,63,39] (by decide)),b65.1.1.2.2.2,b65.1.1.2.2.2⟩,⟨Z647,(zb 26 2 (by decide)),Z647,Z647⟩,b89.2.2.2.2.1,(zu 43 1 [42,47,11] (by decide))⟩,⟨⟨Z194,(zl 59 1 [58,57,63,43,27] (by decide)),Z194,Z194⟩,⟨(R Z775 u80 80),(zb 47 4 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,(m.sepC 33 (by decide)),(zu 45 1 [41,37,13] (by decide))⟩,⟨⟨Z309,(zu 63 0 [62,61,47] (by decide)),Z309,Z309⟩,⟨Z1127,(zb 62 2 (by decide)),Z1127,Z1127⟩,(zu 36 1 [38,44,4] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide))⟩,⟨⟨(R Z509 u73 73),(zb 7 3 (by decide)),(R Z509 u73 73),(R Z509 u73 73)⟩,b89.1.2.1.1.2,b41.1.1.1.1.2,(R u118 b113.2.2.1.1 118)⟩⟩,⟨⟨⟨Z113,(zu 57 1 [59,41,25] (by decide)),Z113,Z113⟩,⟨Z679,(m.conC 11 (by decide)),Z679,Z679⟩,(zu 29 0 [25,21,13] (by decide)),(zl 43 1 [42,41,47,59,11] (by decide))⟩,⟨⟨b65.2.2.2.1.1,(zu 60 1 [61,62,52] (by decide)),b65.2.2.2.1.1,b65.2.2.2.1.1⟩,⟨(R Z934 u81 81),(zb 52 1 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,(zu 34 0 [35,38,2] (by decide)),(zu 46 0 [47,38,62] (by decide))⟩,⟨⟨Z335,(zu 63 1 [62,61,55] (by decide)),Z335,Z335⟩,⟨Z1185,(m.filledC 59 (by decide)),Z1185,Z1185⟩,(R u118 (zu 37 1 [36,39,53] (by decide)) 118),b49.1.1.2.2.1⟩,⟨⟨Z543,(zb 11 3 (by decide)),Z543,Z543⟩,b89.1.2.2.2.1,b105.1.1.2.1.1,(R u118 (zu 53 1 [49,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z152,(R (zl 58 0 [56,62,50,42,26] (by decide)) u57 57),Z152,Z152⟩,⟨Z714,(zb 36 4 (by decide)),Z714,Z714⟩,(R u32 (zu 30 0 [31,28,22] (by decide)) 32),b105.2.2.2.1.2⟩,⟨⟨Z264,(zu 61 1 [60,57,45] (by decide)),Z264,Z264⟩,⟨(R u24 Z1006 24),(zb 57 3 (by decide)),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(zu 35 0 [34,33,51] (by decide)),(zu 46 1 [47,38,62] (by decide))⟩,⟨⟨(R u24 Z365 24),(m.conC 1 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u32 (R u24 (zu 23 0 [22,31,7] (by decide)) 24) 32),(R (zl 38 0 [39,36,34,46,54] (by decide)) u40 40),(zl 50 0 [51,54,58,34,18] (by decide))⟩,⟨⟨Z575,(zb 14 1 (by decide)),Z575,Z575⟩,(R u32 (zu 27 0 [25,31,19] (by decide)) 32),b41.2.1.2.1.2,(zu 54 0 [52,62,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.2.1.1,(zu 54 1 [52,38,22] (by decide)),b1.1.1.2.1.1,b1.1.1.2.1.1⟩,⟨Z620,(zb 22 5 (by decide)),Z620,Z620⟩,b25.2.2.1.2.1,(zu 43 0 [41,47,35] (by decide))⟩,⟨⟨Z182,(zl 59 0 [58,57,63,51,43] (by decide)),Z182,Z182⟩,⟨(R Z748 u16 16),(zb 42 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,(zu 30 1 [22,14,62] (by decide)),(zu 45 0 [37,61,13] (by decide))⟩,⟨⟨Z293,(zu 62 1 [63,46,30] (by decide)),Z293,Z293⟩,⟨Z1070,(zb 60 4 (by decide)),Z1070,Z1070⟩,(R (zl 35 1 [34,33,43,51,3] (by decide)) u116 116),(R (R (zl 47 0 [46,45,39,63,15] (by decide)) u16 16) u40 40)⟩,⟨⟨(R Z482 u9 9),(zb 3 0 (by decide)),(R Z482 u9 9),(R Z482 u9 9)⟩,b25.1.1.2.1.2,(zu 39 1 [38,55,7] (by decide)),(zl 51 0 [50,49,55,59,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.2,(zu 57 0 [59,61,49] (by decide)),b65.1.2.1.2.2,b65.1.2.1.2.2⟩,⟨Z654,(zb 28 1 (by decide)),Z654,Z654⟩,(m.sepC 29 (by decide)),(zu 43 1 [41,47,35] (by decide))⟩,⟨⟨b1.2.2.1.2.1,(m.sepC 60 (by decide)),b1.2.2.1.2.1,b1.2.2.1.2.1⟩,⟨(R Z904 u17 17),(zb 48 1 (by decide)),(R Z904 u17 17),(R Z904 u17 17)⟩,(R (zl 33 0 [32,35,41,49,1] (by decide)) u33 33),(zl 45 1 [44,47,41,37,13] (by decide))⟩,⟨⟨Z317,(R u32 (zu 63 0 [62,55,31] (by decide)) 32),Z317,Z317⟩,⟨(R u118 Z1131 118),(m.filledC 7 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R (zl 36 1 [38,32,44,52,4] (by decide)) u97 97),(R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z518,(zb 9 2 (by decide)),Z518,Z518⟩,(zl 25 1 [27,29,17,9,57] (by decide)),b105.1.1.1.1.2,b113.2.2.2.2.2⟩⟩,⟨⟨⟨b65.2.1.1.1.1,(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121),b65.2.1.1.1.1,b65.2.1.1.1.1⟩,⟨Z689,(zb 33 4 (by decide)),Z689,Z689⟩,(zu 29 1 [28,21,13] (by decide)),b41.2.2.1.2.1⟩,⟨⟨b65.2.2.2.2.2.2,(R (zl 60 1 [61,56,52,44,28] (by decide)) u121 121),b65.2.2.2.2.2.2,b65.2.2.2.2.2.2⟩,⟨(R Z959 u17 17),(zb 54 1 (by decide)),(R Z959 u17 17),(R Z959 u17 17)⟩,(zu 34 1 [35,38,42] (by decide)),(zu 46 0 [44,38,14] (by decide))⟩,⟨⟨Z342,(zu 63 1 [62,55,47] (by decide)),Z342,Z342⟩,(zu 22 1 [18,30,54] (by decide)),(R u118 (zu 37 1 [33,53,5] (by decide)) 118),(R u118 b113.1.1.2.2.1 118)⟩,⟨⟨Z547,(zb 12 1 (by decide)),Z547,Z547⟩,b89.2.1.1.2.1,b105.1.2.1.1.1,(R u118 (zl 53 1 [52,55,61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z157,(zu 58 1 [59,50,42] (by decide)),Z157,Z157⟩,⟨(R Z721 u80 80),(zb 37 2 (by decide)),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u32 (zu 30 0 [31,26,14] (by decide)) 32),(m.sepC 45 (by decide))⟩,⟨⟨Z268,(R u118 (zu 61 1 [57,53,45] (by decide)) 118),Z268,Z268⟩,⟨Z1018,(m.conC 2 (by decide)),Z1018,Z1018⟩,(zu 35 0 [34,51,3] (by decide)),(zu 46 1 [44,38,14] (by decide))⟩,⟨⟨Z386,(m.conC 3 (by decide)),Z386,Z386⟩,(R u32 (R u24 (zu 23 0 [21,31,7] (by decide)) 24) 32),(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),b113.2.1.1.1⟩,⟨⟨(R Z587 u16 16),(zb 14 5 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,(zu 27 0 [25,19,59] (by decide)),b105.1.2.2.2.1,(zu 54 0 [50,38,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.1.2,(zu 54 1 [62,38,22] (by decide)),b1.1.2.1.1.2,b1.1.2.1.1.2⟩,⟨Z632,(zb 24 0 (by decide)),Z632,Z632⟩,b25.2.2.2.2.2.2,(zu 43 0 [41,35,11] (by decide))⟩,⟨⟨Z186,(zl 59 0 [57,63,51,43,27] (by decide)),Z186,Z186⟩,⟨Z764,(zb 44 1 (by decide)),Z764,Z764⟩,(R (zl 30 1 [31,28,22,14,62] (by decide)) u96 96),(zu 45 1 [44,37,13] (by decide))⟩,⟨⟨Z298,(zl 62 1 [63,60,58,54,30] (by decide)),Z298,Z298⟩,⟨Z1078,(m.conC 7 (by decide)),Z1078,Z1078⟩,(zu 36 0 [37,38,44] (by decide)),(zu 47 1 [46,45,63] (by decide))⟩,⟨⟨Z497,(zb 5 1 (by decide)),Z497,Z497⟩,b25.1.2.2.1.1,(zu 39 1 [37,55,7] (by decide)),b49.2.2.1.2.1⟩⟩,⟨⟨⟨b1.1.2.2.1.2,(zu 57 0 [61,49,41] (by decide)),b1.1.2.2.1.2,b1.1.2.2.1.2⟩,⟨(R Z666 u73 73),(zb 30 3 (by decide)),(R Z666 u73 73),(R Z666 u73 73)⟩,(zu 29 0 [28,21,13] (by decide)),(zu 43 1 [41,35,11] (by decide))⟩,⟨⟨b1.2.2.2.2.2.1,(zu 60 0 [61,52,44] (by decide)),b1.2.2.2.2.2.1,b1.2.2.2.2.2.1⟩,⟨(R Z908 u17 17),(zb 49 1 (by decide)),(R Z908 u17 17),(R Z908 u17 17)⟩,(zu 33 1 [35,41,1] (by decide)),(zl 45 1 [47,41,37,61,13] (by decide))⟩,⟨⟨Z323,(R u32 (zu 63 0 [61,59,31] (by decide)) 32),Z323,Z323⟩,⟨(R Z1142 u88 88),(m.filledC 19 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(zu 37 0 [36,45,5] (by decide)),b49.1.1.1.2.2⟩,⟨⟨Z522,(zb 10 0 (by decide)),Z522,Z522⟩,b25.2.1.1.1.1,b41.1.1.2.2.1,(R u118 (zu 53 1 [52,61,21] (by decide)) 118)⟩⟩,⟨⟨⟨b65.2.1.2.1.1,(zu 58 0 [59,62,26] (by decide)),b65.2.1.2.1.1,b65.2.1.2.1.1⟩,⟨(R Z694 u16 16),(zb 34 4 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,(zu 29 1 [25,21,61] (by decide)),b41.2.2.2.2.2.2⟩,⟨⟨Z255,(zu 61 0 [60,45,29] (by decide)),Z255,Z255⟩,⟨Z969,(zb 55 1 (by decide)),Z969,Z969⟩,(zu 34 1 [35,50,2] (by decide)),(zu 46 0 [42,62,14] (by decide))⟩,⟨⟨Z346,(zu 63 1 [59,55,47] (by decide)),Z346,Z346⟩,(R (zl 22 1 [23,20,18,6,54] (by decide)) u88 88),(zu 38 0 [36,34,54] (by decide)),(m.sepC 50 (by decide))⟩,⟨⟨Z557,(zb 12 5 (by decide)),Z557,Z557⟩,b89.2.1.2.2.1,b105.1.2.2.1.1,(zu 54 0 [55,52,62] (by decide))⟩⟩,⟨⟨⟨Z162,(zu 58 1 [62,42,26] (by decide)),Z162,Z162⟩,⟨Z735,(zb 38 1 (by decide)),Z735,Z735⟩,(R u32 (zu 30 0 [31,14,62] (by decide)) 32),(zu 45 0 [44,37,61] (by decide))⟩,⟨⟨Z273,(zu 62 0 [60,58,54] (by decide)),Z273,Z273⟩,⟨(R (R Z1037 u88 88) u116 116),(zb 59 0 (by decide)),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(zu 35 0 [43,51,3] (by decide)),(zu 46 1 [42,62,14] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(m.conC 5 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u32 (R u24 (zu 23 0 [31,7,55] (by decide)) 24) 32),(zu 38 1 [34,54,6] (by decide)),(zu 51 0 [50,55,59] (by decide))⟩,⟨⟨Z593,(zb 17 4 (by decide)),Z593,Z593⟩,(R u32 (zu 27 0 [31,11,59] (by decide)) 32),b105.2.1.1.2.1,(zl 54 0 [52,50,62,38,22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(zu 54 1 [55,50,38] (by decide)),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z612 u80 80),(zb 18 5 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,(zu 27 1 [25,19,11] (by decide)),(m.sepC 43 (by decide))⟩,⟨⟨Z175,(zu 59 0 [58,57,51] (by decide)),Z175,Z175⟩,⟨Z741,(zb 40 0 (by decide)),Z741,Z741⟩,(zl 30 0 [28,26,22,14,62] (by decide)),(zu 45 0 [47,41,13] (by decide))⟩,⟨⟨Z284,(zu 62 0 [58,54,30] (by decide)),Z284,Z284⟩,⟨Z1042,(zb 59 4 (by decide)),Z1042,Z1042⟩,(R (zl 35 0 [33,39,43,51,3] (by decide)) u40 40),(zl 46 1 [47,44,38,62,14] (by decide))⟩,⟨⟨Z472,(m.conC 10 (by decide)),Z472,Z472⟩,(R (R u25 (R (R (zl 24 0 [25,26,28,16,8,56] (by decide)) u9 9) u17 17) 25) u57 57),(zl 38 1 [39,34,46,54,6] (by decide)),(zu 51 0 [49,55,35] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.1.1,(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40) u54 54),b65.1.1.2.1.1,b65.1.1.2.1.1⟩,⟨(R Z643 u9 9),(zb 24 5 (by decide)),(R Z643 u9 9),(R Z643 u9 9)⟩,b89.2.2.1.2.2,(zu 43 0 [35,59,11] (by decide))⟩,⟨⟨Z191,(zu 59 1 [63,43,27] (by decide)),Z191,Z191⟩,⟨(R Z772 u80 80),(zb 47 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u32 (R u24 (zu 31 0 [29,27,23] (by decide)) 24) 32),(zu 45 1 [47,37,13] (by decide))⟩,⟨⟨Z305,(m.sepC 63 (by decide)),Z305,Z305⟩,⟨(R u24 Z1109 24),(zb 62 0 (by decide)),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R (zl 36 0 [37,32,44,52,4] (by decide)) u33 33),(zu 47 1 [45,43,63] (by decide))⟩,⟨⟨Z503,(zb 7 0 (by decide)),Z503,Z503⟩,b89.1.1.2.2.1,(zl 39 1 [38,37,35,47,55] (by decide)),(R u118 b113.2.1.2.1 118)⟩⟩,⟨⟨⟨b1.2.1.1.2.2,(zu 57 1 [59,61,41] (by decide)),b1.2.1.1.2.2,b1.2.1.1.2.2⟩,⟨Z676,(zb 31 3 (by decide)),Z676,Z676⟩,(R u32 (zu 29 0 [31,21,13] (by decide)) 32),(zu 43 1 [35,59,11] (by decide))⟩,⟨⟨b65.2.2.1.1.2,(zu 60 0 [62,44,28] (by decide)),b65.2.2.1.1.2,b65.2.2.1.1.2⟩,⟨Z924,(zb 51 0 (by decide)),Z924,Z924⟩,(m.sepC 34 (by decide)),(zu 46 0 [47,42,38] (by decide))⟩,⟨⟨Z332,(R u32 (zu 63 0 [59,47,31] (by decide)) 32),Z332,Z332⟩,⟨(R u24 Z1158 24),(m.filledC 38 (by decide)),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R (R (zl 37 0 [36,39,45,53,5] (by decide)) u40 40) u54 54),(R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z533 u9 9),(zb 11 0 (by decide)),(R Z533 u9 9),(R Z533 u9 9)⟩,b25.2.1.2.2.1,b41.1.2.2.1.1,(R u118 (zu 53 1 [55,61,37] (by decide)) 118)⟩⟩,⟨⟨⟨Z148,(zu 58 0 [62,50,26] (by decide)),Z148,Z148⟩,⟨Z703,(zb 35 3 (by decide)),Z703,Z703⟩,(R (zl 29 1 [28,31,21,13,61] (by decide)) u96 96),b105.2.2.1.2.1⟩,⟨⟨Z261,(R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54),Z261,Z261⟩,⟨(R Z986 u81 81),(zb 55 5 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,(R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97),(zu 46 1 [47,42,38] (by decide))⟩,⟨⟨Z353,(zb 0 0 (by decide)),Z353,Z353⟩,(R u32 (R u24 (zu 23 0 [22,19,31] (by decide)) 24) 32),(zu 38 0 [34,46,54] (by decide)),b49.2.1.1.2.1⟩,⟨⟨Z568,(zb 13 4 (by decide)),Z568,Z568⟩,(R u32 (zu 27 0 [26,31,59] (by decide)) 32),b41.2.1.1.1.1,(zu 54 0 [55,62,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(zu 54 1 [55,38,22] (by decide)),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z616 u80 80),(zb 20 4 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (zl 27 1 [26,25,31,11,59] (by decide)) u96 96),(zu 43 0 [42,35,59] (by decide))⟩,⟨⟨Z179,(zu 59 0 [57,51,43] (by decide)),Z179,Z179⟩,⟨(R Z745 u16 16),(zb 40 4 (by decide)),(R Z745 u16 16),(R Z745 u16 16)⟩,(zu 30 1 [26,22,14] (by decide)),(zu 45 0 [41,37,61] (by decide))⟩,⟨⟨Z288,(zl 62 0 [63,60,54,46,30] (by decide)),Z288,Z288⟩,⟨(R Z1065 u17 17),(m.conC 1 (by decide)),(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (zl 35 1 [34,33,39,43,51] (by decide)) u116 116),(R (zl 47 0 [46,45,43,39,63] (by decide)) u40 40)⟩,⟨⟨Z478,(zb 2 1 (by decide)),Z478,Z478⟩,(R (R u89 (R (R (zl 24 1 [25,26,28,16,8,56] (by decide)) u73 73) u81 81) 89) u121 121),(zu 39 1 [38,35,7] (by decide)),(zu 51 0 [55,59,35] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.1,(R u118 (zu 55 1 [53,63,39] (by decide)) 118),b65.1.2.1.1.1,b65.1.2.1.1.1⟩,⟨Z648,(zb 27 0 (by decide)),Z648,Z648⟩,b89.2.2.2.2.2.1,(zu 43 1 [42,35,59] (by decide))⟩,⟨⟨b1.2.1.2.2.2,(R (zl 59 1 [58,57,51,43,27] (by decide)) u116 116),b1.2.1.2.2.2,b1.2.1.2.2.2⟩,⟨Z776,(m.conC 10 (by decide)),Z776,Z776⟩,(zu 33 0 [35,37,41] (by decide)),(zu 45 1 [41,61,13] (by decide))⟩,⟨⟨Z310,(R u32 (zu 63 0 [62,61,31] (by decide)) 32),Z310,Z310⟩,⟨(R u118 Z1128 118),(zb 62 3 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(zu 36 1 [38,52,4] (by decide)),(R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80)⟩,⟨⟨(R Z510 u73 73),(zb 7 5 (by decide)),(R Z510 u73 73),(R Z510 u73 73)⟩,b89.1.2.1.2.1,b41.1.1.1.2.1,b113.2.2.1.2.1⟩⟩,⟨⟨⟨b65.1.2.2.1.2,(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121),b65.1.2.2.1.2,b65.1.2.2.1.2⟩,⟨Z680,(zb 33 0 (by decide)),Z680,Z680⟩,(zu 29 0 [25,13,61] (by decide)),(zl 43 1 [42,41,35,59,11] (by decide))⟩,⟨⟨b65.2.2.2.1.2,(zu 60 1 [61,62,44] (by decide)),b65.2.2.2.1.2,b65.2.2.2.1.2⟩,⟨Z936,(zb 52 3 (by decide)),Z936,Z936⟩,(zu 34 0 [35,42,2] (by decide)),(zu 46 0 [47,38,14] (by decide))⟩,⟨⟨Z336,(zu 63 1 [62,61,47] (by decide)),Z336,Z336⟩,⟨Z1186,(m.filledC 61 (by decide)),Z1186,Z1186⟩,(R u118 (zu 37 1 [36,53,5] (by decide)) 118),b49.1.2.1.1⟩,⟨⟨Z544,(zb 11 4 (by decide)),Z544,Z544⟩,b89.1.2.2.2.2,b105.1.1.2.1.2,(R u118 (zu 53 1 [49,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z154,(zu 58 1 [59,62,50] (by decide)),Z154,Z154⟩,⟨(R Z718 u80 80),(zb 36 5 (by decide)),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u32 (zu 30 0 [31,28,14] (by decide)) 32),b105.2.2.2.2.2.1⟩,⟨⟨Z265,(R u118 (zu 61 1 [60,53,45] (by decide)) 118),Z265,Z265⟩,⟨(R u24 Z1007 24),(zb 57 4 (by decide)),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(zu 35 0 [34,33,3] (by decide)),(zu 46 1 [47,38,14] (by decide))⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zb 0 2 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u32 (R u24 (zu 23 0 [22,31,55] (by decide)) 24) 32),(R (zl 38 0 [39,36,34,46,6] (by decide)) u40 40),b113.1.2.2.1⟩,⟨⟨Z579,(zb 14 2 (by decide)),Z579,Z579⟩,(R u32 (zu 27 0 [25,31,11] (by decide)) 32),b41.2.1.2.2.1,(zu 54 0 [52,38,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.2.1.2,(zu 54 1 [50,62,38] (by decide)),b1.1.1.2.1.2,b1.1.1.2.1.2⟩,⟨Z621,(zb 23 0 (by decide)),Z621,Z621⟩,b25.2.2.2.1.1,(zu 43 0 [41,47,59] (by decide))⟩,⟨⟨Z183,(zl 59 0 [58,57,63,51,27] (by decide)),Z183,Z183⟩,⟨(R Z749 u16 16),(zb 42 2 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,(R (zl 30 1 [31,28,26,22,14] (by decide)) u96 96),(zu 45 1 [44,47,61] (by decide))⟩,⟨⟨Z294,(zu 62 1 [60,58,46] (by decide)),Z294,Z294⟩,⟨Z1071,(zb 60 5 (by decide)),Z1071,Z1071⟩,(R (zl 35 1 [34,39,43,51,3] (by decide)) u116 116),(R (R (zl 47 0 [46,43,39,63,15] (by decide)) u16 16) u40 40)⟩,⟨⟨(R Z483 u9 9),(zb 4 2 (by decide)),(R Z483 u9 9),(R Z483 u9 9)⟩,b25.1.1.2.2.1,(zu 39 1 [37,35,7] (by decide)),(zl 51 0 [50,49,55,35,19] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.1.1,(zu 57 0 [59,61,41] (by decide)),b65.1.2.2.1.1,b65.1.2.2.1.1⟩,⟨Z658,(zb 29 0 (by decide)),Z658,Z658⟩,(R u32 (zu 29 0 [28,31,21] (by decide)) 32),(zu 43 1 [41,47,59] (by decide))⟩,⟨⟨b1.2.2.1.2.2,(zu 60 0 [61,62,52] (by decide)),b1.2.2.1.2.2,b1.2.2.1.2.2⟩,⟨(R Z905 u17 17),(zb 48 3 (by decide)),(R Z905 u17 17),(R Z905 u17 17)⟩,(R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33),(zl 45 1 [44,47,41,61,13] (by decide))⟩,⟨⟨Z318,(R u32 (zu 63 0 [62,47,31] (by decide)) 32),Z318,Z318⟩,⟨Z1138,(m.filledC 11 (by decide)),Z1138,Z1138⟩,(m.sepC 37 (by decide)),(R (zl 47 1 [45,43,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z519,(zb 9 3 (by decide)),Z519,Z519⟩,(m.sepC 26 (by decide)),b105.1.1.1.2.1,(R u118 (zu 53 1 [52,55,61] (by decide)) 118)⟩⟩,⟨⟨⟨b65.2.1.1.1.2,(m.sepC 58 (by decide)),b65.2.1.1.1.2,b65.2.1.1.1.2⟩,⟨Z690,(zb 33 5 (by decide)),Z690,Z690⟩,(zu 29 1 [28,21,61] (by decide)),b41.2.2.2.1.2⟩,⟨⟨Z244,(R (zl 60 1 [62,56,52,44,28] (by decide)) u121 121),Z244,Z244⟩,⟨(R Z962 u17 17),(zb 54 3 (by decide)),(R Z962 u17 17),(R Z962 u17 17)⟩,(zu 34 1 [35,38,50] (by decide)),(zu 46 0 [44,62,14] (by decide))⟩,⟨⟨Z343,(zu 63 1 [61,59,55] (by decide)),Z343,Z343⟩,(zu 22 1 [18,6,54] (by decide)),(zl 37 1 [36,39,33,45,5] (by decide)),(R u118 b113.1.1.2.2.2 118)⟩,⟨⟨Z548,(zb 12 2 (by decide)),Z548,Z548⟩,b89.2.1.1.2.2,b105.1.2.1.1.2,(R u118 (zl 53 1 [52,49,61,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨Z159,(zu 58 1 [59,50,26] (by decide)),Z159,Z159⟩,⟨Z722,(zb 37 3 (by decide)),Z722,Z722⟩,(R u32 (zu 30 0 [31,26,62] (by decide)) 32),(zu 45 0 [44,47,37] (by decide))⟩,⟨⟨Z269,(zu 61 1 [57,45,29] (by decide)),Z269,Z269⟩,⟨Z1023,(zb 58 3 (by decide)),Z1023,Z1023⟩,(zu 35 0 [33,43,51] (by decide)),(zu 46 1 [44,62,14] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 0 4 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u32 (R u24 (zu 23 0 [21,31,55] (by decide)) 24) 32),(zu 38 1 [39,36,46] (by decide)),b113.2.1.1.2.1⟩,⟨⟨(R Z588 u16 16),(zb 17 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,(zu 27 0 [25,11,59] (by decide)),b105.1.2.2.2.2,(zu 54 0 [62,38,22] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.1,(zl 54 1 [55,52,50,62,38] (by decide)),b1.1.2.1.2.1,b1.1.2.1.2.1⟩,⟨Z633,(zb 24 1 (by decide)),Z633,Z633⟩,(zl 28 0 [29,30,20,12,60] (by decide)),(zu 43 0 [41,59,11] (by decide))⟩,⟨⟨Z187,(zu 59 1 [58,57,43] (by decide)),Z187,Z187⟩,⟨Z765,(zb 44 3 (by decide)),Z765,Z765⟩,(R (zl 30 1 [31,26,22,14,62] (by decide)) u96 96),(zu 45 1 [44,61,13] (by decide))⟩,⟨⟨Z299,(zl 62 1 [63,60,58,46,30] (by decide)),Z299,Z299⟩,⟨Z1082,(zb 61 2 (by decide)),Z1082,Z1082⟩,(zu 36 0 [37,38,52] (by decide)),(zu 47 1 [46,43,39] (by decide))⟩,⟨⟨Z498,(zb 5 2 (by decide)),Z498,Z498⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 39 1 [35,47,55] (by decide)),b49.2.2.1.2.2⟩⟩,⟨⟨⟨b1.1.2.2.2.1,(zu 57 0 [61,41,25] (by decide)),b1.1.2.2.2.1,b1.1.2.2.2.1⟩,⟨(R Z667 u73 73),(m.conC 5 (by decide)),(R Z667 u73 73),(R Z667 u73 73)⟩,(zu 29 0 [28,13,61] (by decide)),(zu 43 1 [41,59,11] (by decide))⟩,⟨⟨b1.2.2.2.2.2.2,(zu 60 0 [61,52,28] (by decide)),b1.2.2.2.2.2.2,b1.2.2.2.2.2.2⟩,⟨Z920,(zb 49 2 (by decide)),Z920,Z920⟩,(zu 33 1 [35,49,1] (by decide)),(m.sepC 46 (by decide))⟩,⟨⟨Z328,(zu 63 0 [61,55,47] (by decide)),Z328,Z328⟩,⟨Z1148,(m.filledC 21 (by decide)),Z1148,Z1148⟩,(zu 37 0 [33,45,5] (by decide)),(R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z529,(zb 10 1 (by decide)),Z529,Z529⟩,b25.2.1.1.1.2,b41.1.2.1.1.1,(R u118 (zu 53 1 [52,37,21] (by decide)) 118)⟩⟩,⟨⟨⟨b65.2.1.2.2.1,(zu 58 0 [59,50,42] (by decide)),b65.2.1.2.2.1,b65.2.1.2.2.1⟩,⟨(R Z695 u16 16),(zb 34 5 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,(zu 29 1 [25,13,61] (by decide)),(zl 44 0 [45,46,36,60,12] (by decide))⟩,⟨⟨Z256,(zu 61 0 [57,45,29] (by decide)),Z256,Z256⟩,⟨Z971,(zb 55 2 (by decide)),Z971,Z971⟩,(zu 34 1 [38,42,50] (by decide)),(zu 46 0 [38,62,14] (by decide))⟩,⟨⟨Z347,(R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96),Z347,Z347⟩,(R (zl 22 1 [23,20,30,6,54] (by decide)) u88 88),(zu 38 0 [36,34,6] (by decide)),b49.1.2.2.1⟩,⟨⟨(R Z562 u73 73),(zb 13 0 (by decide)),(R Z562 u73 73),(R Z562 u73 73)⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide)),(zu 54 0 [55,52,38] (by decide))⟩⟩,⟨⟨⟨Z165,(R (zl 58 1 [59,56,62,42,26] (by decide)) u121 121),Z165,Z165⟩,⟨Z736,(zb 38 2 (by decide)),Z736,Z736⟩,(zu 30 0 [28,22,14] (by decide)),(zu 45 0 [44,37,13] (by decide))⟩,⟨⟨Z275,(zu 62 0 [60,58,30] (by decide)),Z275,Z275⟩,⟨(R (R Z1038 u88 88) u116 116),(zb 59 1 (by decide)),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R (zl 35 0 [34,33,39,43,51] (by decide)) u40 40),(zu 46 1 [38,62,14] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(m.conC 7 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u24 (zl 23 0 [22,21,19,7,55] (by decide)) 24),(zl 38 1 [39,36,34,46,54] (by decide)),(zu 51 0 [50,55,35] (by decide))⟩,⟨⟨Z595,(zb 17 5 (by decide)),Z595,Z595⟩,(zl 27 0 [26,25,19,11,59] (by decide)),b105.2.1.1.2.2,(zu 54 1 [55,52,62] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
