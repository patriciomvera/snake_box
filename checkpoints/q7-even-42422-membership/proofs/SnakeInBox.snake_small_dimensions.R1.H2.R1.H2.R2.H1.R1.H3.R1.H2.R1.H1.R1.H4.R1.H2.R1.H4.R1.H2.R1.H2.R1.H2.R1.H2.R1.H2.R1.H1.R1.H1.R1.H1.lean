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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 57731273269289) (lf 57349) (lf 57349)) (node (lf 972878684850667668) (lf 3227907) (lf 972878684850667668) (lf 972878684850667668)) (lf 9076653869361651826838) (lf 132505178595529)) (node (node (lf 84122371432581) (lf 110621361578709332567834670) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551960982613777399830) (lf 3260709) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12685058221) (lf 1777753)) (node (node (lf 112711552868493) (lf 140204444672183) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335525) (lf 3244363) (lf 101716168335525) (lf 101716168335525)) (lf 125908377215173) (lf 53332555767837)) (node (node (lf 15944596496389) (lf 139105067245757) (lf 15944596496389) (lf 15944596496389)) (node (lf 1071961176664260774) (lf 3457393) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 12175328519692063694858) (lf 9371954918370892693662))) (node (node (node (lf 11074084997) (lf 8255266891) (lf 11074084997) (lf 11074084997)) (node (lf 102815008792731) (lf 3522823) (lf 102815008792731) (lf 102815008792731)) (lf 12416622761) (lf 8265082710607389065360)) (node (node (lf 1138699) (lf 140203773452463) (lf 1138699) (lf 1138699)) (node (lf 999903581552427150) (lf 3522863) (lf 999903581552427150) (lf 999903581552427150)) (lf 69823216672799) (lf 123709622509769)) (node (node (lf 43431850270727) (lf 66527500640313) (lf 43431850270727) (lf 43431850270727)) (node (lf 10994736881380184383498) (lf 3195219) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 12027736546106405347334) (lf 123709890928797)) (node (node (lf 117108525670533) (lf 115457138711704186634616894) (lf 117108525670533) (lf 117108525670533)) (node (lf 450613) (lf 3408249) (lf 450613) (lf 450613)) (lf 1495245658989871116) (lf 141302345474265))) (node (node (node (lf 79187223900077411688054791) (lf 16980467885) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33537050976269) (lf 3227925) (lf 33537050976269) (lf 33537050976269)) (lf 8254906427) (lf 5704818709)) (node (node (lf 11476885643) (lf 140753663541456) (lf 11476885643) (lf 11476885643)) (node (lf 1026919682631049348) (lf 3408183) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551833775) (lf 9150593986187843240136)) (node (node (lf 87420906365063) (lf 1153058410180837560) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068316684945203691532) (lf 3539291) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 57729259986953) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 70927023841393) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 3441021) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1695823) (lf 15705358564))) (node (node (node (lf 40133852209159) (lf 1135039062795190444) (lf 40133852209159) (lf 40133852209159)) (node (lf 846763051944411276) (lf 3277083) (lf 846763051944411276) (lf 846763051944411276)) (lf 33539064438813) (lf 5973401623)) (node (node (lf 42333143932933) (lf 139104664461493) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875314855) (lf 3195205) (lf 127005875314855) (lf 127005875314855)) (lf 55530505183301) (lf 14832853147)) (node (node (lf 9346855575561) (lf 140204713140411) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243471) (lf 3506533) (lf 4228243471) (lf 4228243471)) (lf 972888033719779464) (lf 140202833862871)) (node (node (lf 10330428896601853558792) (lf 17249067249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7986421815) (lf 1376296) (lf 7986421815) (lf 7986421815)) (lf 122609439694991) (lf 7986864231)))) (node (node (node (node (lf 1106053) (lf 66527500738633) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 3293443) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 132505178595473)) (node (node (lf 110511187370117) (lf 132507192090831) (lf 110511187370117) (lf 110511187370117)) (node (lf 87421577519247) (lf 3260711) (lf 87421577519247) (lf 87421577519247)) (lf 16980091053) (lf 66526426882121)) (node (node (lf 112711552966797) (lf 140204310192311) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166412513444) (lf 3391821) (lf 101166412513444) (lf 101166412513444)) (lf 1026937276696404100) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 16980549821) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154485289) (lf 3178869) (lf 3154485289) (lf 3154485289)) (lf 120410282221707) (lf 1585320401457348696))) (node (node (node (lf 13221601413) (lf 1958123) (lf 13221601413) (lf 13221601413)) (node (lf 120409073885339) (lf 3178765) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 745557)) (node (node (lf 5033287691) (lf 9372026984762366017710) (lf 5033287691) (lf 5033287691)) (node (lf 10773132750418941878276) (lf 3260721) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12819325087) (lf 119311441666201)) (node (node (lf 25840603750411) (lf 113643491687329514818043960) (lf 25840603750411) (lf 25840603750411)) (node (lf 129204361732267) (lf 3342675) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 139103053717709)) (node (node (lf 954862087519248516) (lf 140204578889951) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1532085) (lf 3506553) (lf 1532085) (lf 1532085)) (lf 13758980293) (lf 1013431976714764496))) (node (node (node (lf 13355786375) (lf 16175112365) (lf 13355786375) (lf 13355786375)) (node (lf 10478164998020038606868) (lf 3211543) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12819341499) (lf 14564368581)) (node (node (lf 1155085) (lf 68727597867061) (lf 1155085) (lf 1155085)) (node (lf 30239321546759) (lf 3178809) (lf 30239321546759) (lf 30239321546759)) (lf 12819341497) (lf 9150593986187708924056)) (node (node (lf 113810124972175) (lf 69827377979451) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460059277) (lf 3440993) (lf 103915460059277) (lf 103915460059277)) (lf 12101532526851584983048) (lf 69825498701855)) (node (node (lf 118209782210711) (lf 70927023743073) (lf 118209782210711) (lf 118209782210711)) (node (lf 16443187381) (lf 3359103) (lf 16443187381) (lf 16443187381)) (lf 52232104534031) (lf 7852564549))) (node (node (node (lf 40133852209157) (lf 62129856929839) (lf 40133852209157) (lf 40133852209157)) (node (lf 8117414155484147122316) (lf 3391773) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810925) (lf 103367511432038939215052822)) (node (node (lf 81000834017453136196747268) (lf 1135041811574325428) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 819750800968704134) (lf 3342661) (lf 819750800968704134) (lf 819750800968704134)) (lf 55530236715013) (lf 14698504347)) (node (node (lf 1224988445433233416) (lf 1144052860663447770) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 91277957943849737030778894) (lf 3178857) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 50033081294923) (lf 140202833862815)) (node (node (lf 10330573028832560988168) (lf 141304224686305) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7986405399) (lf 1671244) (lf 7986405399) (lf 7986405399)) (lf 131406606491791) (lf 16577847527)))) (node (node (node (node (lf 1089541) (lf 66528037642281) (lf 1089541) (lf 1089541)) (node (lf 50029859659787) (lf 3416479) (lf 50029859659787) (lf 50029859659787)) (lf 66524279021593) (lf 132506252353741)) (node (node (lf 110512261177481) (lf 132507192058031) (lf 110512261177481) (lf 110512261177481)) (node (lf 105014031999119) (lf 3244331) (lf 105014031999119) (lf 105014031999119)) (lf 139100905906333) (lf 53332287332377)) (node (node (lf 7527046286980976582794) (lf 2039929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101166412497032) (lf 3539277) (lf 101166412497032) (lf 101166412497032)) (lf 56630151028807) (lf 123709890977997)) (node (node (lf 10182981059645284720644) (lf 69827243729007) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7583686697) (lf 3309941) (lf 7583686697) (lf 7583686697)) (lf 1053962173398212746) (lf 1585337444088905816))) (node (node (node (lf 7231862348606289805445) (lf 16846282987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 981886983952629915) (lf 3293455) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614182553) (lf 1794261)) (node (node (lf 80396297311661228071944203) (lf 1974385) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119098552453) (lf 3195187) (lf 95119098552453) (lf 95119098552453)) (lf 17114325175) (lf 123709622493337)) (node (node (lf 43432789794823) (lf 136905775325369) (lf 43432789794823) (lf 43432789794823)) (node (lf 129205167055019) (lf 3359063) (lf 129205167055019) (lf 129205167055019)) (lf 127007083520135) (lf 9298167940976811344076)) (node (node (lf 47830836387863) (lf 9445881521099734106334) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094107701) (lf 3219847) (lf 4094107701) (lf 4094107701)) (lf 14832771277) (lf 1153045214430691536))) (node (node (node (lf 11208417415) (lf 16980418765) (lf 11208417415) (lf 11208417415)) (node (lf 86322065875085) (lf 3375385) (lf 86322065875085) (lf 86322065875085)) (lf 12819325099) (lf 16443482325)) (node (node (lf 42333143932939) (lf 13724918087123332661300) (lf 42333143932939) (lf 42333143932939)) (node (lf 10847144912193109426215) (lf 3277117) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 12752224440) (lf 6376087627)) (node (node (lf 113811198697611) (lf 69827243630683) (lf 113811198697611) (lf 113811198697611)) (node (lf 12684992677) (lf 3539297) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 69825364418639)) (node (node (lf 1253401) (lf 70926621089889) (lf 1253401) (lf 1253401)) (node (lf 12148056213) (lf 3473791) (lf 12148056213) (lf 12148056213)) (lf 12322848423038629232654) (lf 1876165))) (node (node (node (lf 40134926082057) (lf 69826572574799) (lf 40134926082057) (lf 40134926082057)) (node (lf 34636696870935) (lf 3522845) (lf 34636696870935) (lf 34636696870935)) (lf 11658900734477227950124) (lf 14564384919)) (node (node (lf 95118293049483) (lf 69827109511223) (lf 95118293049483) (lf 95118293049483)) (node (lf 2751782949) (lf 3293511) (lf 2751782949) (lf 2751782949)) (lf 55531042021381) (lf 53332555817037)) (node (node (lf 114908697043081) (lf 68727732084829) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015105904783) (lf 3391851) (lf 105015105904783) (lf 105015105904783)) (lf 50032947060747) (lf 140202699579599)) (node (node (lf 119307280507029) (lf 17249018097) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639127) (lf 2031736) (lf 12416639127) (lf 12416639127)) (lf 8781650092566125297806) (lf 16577781927)))) (node (node (node (node (lf 4630618117) (lf 108807751456828358694338600) (lf 4630618117) (lf 4630618117)) (node (lf 10404368998033204142090) (lf 3547567) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 16711622839) (lf 123709085524113)) (node (node (lf 7379454313395251101828) (lf 140203773485263) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855771350710796430) (lf 3391789) (lf 855771350710796430) (lf 855771350710796430)) (lf 69823216705583) (lf 66526963769417)) (node (node (lf 17043571204107) (lf 66528440295481) (lf 17043571204107) (lf 17043571204107)) (node (lf 58827026554891) (lf 3457359) (lf 58827026554891) (lf 58827026554891)) (lf 56629748359175) (lf 121510733389981)) (node (node (lf 117108525703317) (lf 69826975227967) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583670289) (lf 3277175) (lf 7583670289) (lf 7583670289)) (lf 51132458688525) (lf 123710025179345))) (node (node (node (lf 1543626759) (lf 16980517099) (lf 1543626759) (lf 1543626759)) (node (lf 15944730714125) (lf 3457297) (lf 15944730714125) (lf 15944730714125)) (lf 4094124075) (lf 5973385285)) (node (node (lf 13624254603) (lf 17248952559) (lf 13624254603) (lf 13624254603)) (node (lf 125905424130181) (lf 3326259) (lf 125905424130181) (lf 125905424130181)) (lf 105015911243935) (lf 136904298930377)) (node (node (lf 81605370723245044522893318) (lf 1153058410315284664) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094009387) (lf 3539287) (lf 4094009387) (lf 4094009387)) (lf 1035945575462789254) (lf 1826911)) (node (node (lf 47830836371463) (lf 9445881518900173848766) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074901) (lf 3342715) (lf 4094074901) (lf 4094074901)) (lf 121509793800333) (lf 194620672491620))) (node (node (node (lf 13745036271623) (lf 1135039063198040268) (lf 13745036271623) (lf 13745036271623)) (node (lf 121508719730843) (lf 3490073) (lf 121508719730843) (lf 121508719730843)) (lf 16845856939) (lf 16443416725)) (node (node (lf 24740957921293) (lf 139104933028021) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059377319) (lf 3326271) (lf 100617059377319) (lf 100617059377319)) (lf 17181425848) (lf 104576584825608357357895706)) (node (node (lf 113811198828687) (lf 13946297033705294348346) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 3260771) (lf 1433647) (lf 1433647)) (lf 119310502109321) (lf 123710025195727)) (node (node (lf 31337759301641) (lf 141304358969585) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 1179664) (lf 1499191) (lf 1499191)) (lf 114912858267791) (lf 15369543845))) (node (node (node (lf 110510650499207) (lf 69826438324271) (lf 110510650499207) (lf 110510650499207)) (node (lf 34636696838159) (lf 3473695) (lf 34636696838159) (lf 34636696838159)) (lf 12685107357) (lf 16577650887)) (node (node (lf 95117487743109) (lf 13798705064517816729654) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825541129) (lf 3424585) (lf 3825541129) (lf 3825541129)) (lf 11953940565911115702276) (lf 51133398229021)) (node (node (lf 114358941237388) (lf 114852675792889672658288700) (lf 114358941237388) (lf 114358941237388)) (node (lf 131404458746023) (lf 3309935) (lf 131404458746023) (lf 131404458746023)) (lf 58829174300683) (lf 9371954918371161194702)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (lf 16577454263) (lf 123709085573325) (lf 62129454243913))))) (node (node (node (node (node (lf 90117) (lf 66528037642341) (lf 90117) (lf 90117)) (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 114912858284177)) (node (node (lf 92918464454789) (lf 110620845065368920025317422) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551960982613777399822) (lf 3309861) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12685058205) (lf 53332287348809)) (node (node (lf 95118293049477) (lf 136905775440055) (lf 95118293049477) (lf 95118293049477)) (node (lf 92919941079177) (lf 3293515) (lf 92919941079177) (lf 92919941079177)) (lf 117111478853765) (lf 68725987057741)) (node (node (lf 29139004497941) (lf 141304224719069) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071952929991475342) (lf 3482023) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 120410416455883) (lf 9371950412022486253726))) (node (node (node (lf 13221568645) (lf 8255266859) (lf 13221568645) (lf 13221568645)) (node (lf 120407194837147) (lf 3178761) (lf 120407194837147) (lf 120407194837147)) (lf 12416622745) (lf 8855446076609906966672)) (node (node (lf 1812045835) (lf 131407143362735) (lf 1812045835) (lf 1812045835)) (node (lf 8191210140077751713934) (lf 3178801) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823216607263) (lf 136904298930391)) (node (node (lf 25840603766799) (lf 113643749955258445950943320) (lf 25840603766799) (lf 25840603766799)) (node (lf 10994736881380318601226) (lf 3227987) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 12027736550504451858438) (lf 139103322218701)) (node (node (lf 117110136348821) (lf 115457138711704186097745982) (lf 117110136348821) (lf 117110136348821)) (node (lf 483381) (lf 3424633) (lf 483381) (lf 483381)) (lf 12249052438445024641036) (lf 141302345474257))) (node (node (node (lf 9597689991) (lf 15772262573) (lf 9597689991) (lf 9597689991)) (node (lf 51129237020685) (lf 3277077) (lf 51129237020685) (lf 51129237020685)) (lf 8254873643) (lf 7852433429)) (node (node (lf 13624369291) (lf 2007157) (lf 13624369291) (lf 13624369291)) (node (lf 1368103) (lf 3424567) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 8265118743802991411352)) (node (node (lf 96216999387271) (lf 2056315) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915460059301) (lf 3318163) (lf 103915460059301) (lf 103915460059301)) (lf 57729259970569) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 70927023841377) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685090997) (lf 3473789) (lf 12685090997) (lf 12685090997)) (lf 61028197556295) (lf 1876069))) (node (node (node (lf 40134925950983) (lf 1957999) (lf 40134925950983) (lf 40134925950983)) (node (lf 990878240020267148) (lf 3293467) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570860077) (lf 6376054807)) (node (node (lf 42334217674757) (lf 1135043461982748884) (lf 42334217674757) (lf 42334217674757)) (node (lf 127004935774343) (lf 3227973) (lf 127004935774343) (lf 127004935774343)) (lf 42336097181701) (lf 14967070923)) (node (node (lf 1140973581) (lf 139105067032763) (lf 1140973581) (lf 1140973581)) (node (lf 7449600047) (lf 3359079) (lf 7449600047) (lf 7449600047)) (lf 972891882211819656) (lf 123710025162911)) (node (node (lf 10330573011789929414664) (lf 17249067233) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309031) (lf 1409068) (lf 4228309031) (lf 4228309031)) (lf 131405532717199) (lf 7449927751)))) (node (node (node (node (lf 1138821) (lf 66527500738601) (lf 1138821) (lf 1138821)) (node (lf 17044376608779) (lf 3318163) (lf 17044376608779) (lf 17044376608779)) (lf 31339638497305) (lf 123709085556937)) (node (node (lf 110512261111941) (lf 132507192090799) (lf 110512261111941) (lf 110512261111941)) (node (lf 105014032031895) (lf 3309863) (lf 105014032031895) (lf 105014032031895)) (lf 16980091037) (lf 48934106505241)) (node (node (lf 6346382602072256233604) (lf 1144050661371592886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92919873962120) (lf 3440973) (lf 92919873962120) (lf 92919873962120)) (lf 1026937276964839556) (lf 51132995575837)) (node (node (lf 46731190509573) (lf 16980353213) (lf 46731190509573) (lf 46731190509573)) (node (lf 3154485265) (lf 3195253) (lf 3154485265) (lf 3154485265)) (lf 129207314800843) (lf 12987084341976450695256))) (node (node (node (lf 11074183301) (lf 2056427) (lf 11074183301) (lf 11074183301)) (node (lf 102815008776331) (lf 3244301) (lf 102815008776331) (lf 102815008776331)) (lf 12416524441) (lf 745559)) (node (node (lf 2885902347) (lf 9372026984762365821102) (lf 2885902347) (lf 2885902347)) (node (lf 10773348927599102173188) (lf 3309873) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 17114325179) (lf 136903762043033)) (node (node (lf 43432789794827) (lf 113643749955258445145505848) (lf 43432789794827) (lf 43432789794827)) (node (lf 102815948431499) (lf 3391829) (lf 102815948431499) (lf 102815948431499)) (lf 113812943986823) (lf 121510330736797)) (node (node (lf 1237015) (lf 140204578889919) (lf 1237015) (lf 1237015)) (node (lf 1532087) (lf 3539321) (lf 1532087) (lf 1532087)) (lf 112713566560397) (lf 1153045214564942040))) (node (node (node (lf 10134610055) (lf 16980517069) (lf 10134610055) (lf 10134610055)) (node (lf 10478164998020038606860) (lf 3277079) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12685107371) (lf 16443449557)) (node (node (lf 15944059559947) (lf 66528306045013) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628540203047) (lf 3506491) (lf 56628540203047) (lf 56628540203047)) (lf 17248542909) (lf 1794139)) (node (node (lf 113811198713999) (lf 68727732002907) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684992683) (lf 3473761) (lf 12684992683) (lf 12684992683)) (lf 12101532535098123534344) (lf 69825364451407)) (node (node (lf 963857191877664902) (lf 70926889590897) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058213) (lf 3383707) (lf 12685058213) (lf 12685058213)) (lf 61028197556239) (lf 6778560549))) (node (node (node (lf 22541666230281) (lf 69826572574823) (lf 22541666230281) (lf 22541666230281)) (node (lf 990895282651824268) (lf 3440925) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723570810909) (lf 14967054551)) (node (node (lf 86321394720907) (lf 2023543) (lf 86321394720907) (lf 86321394720907)) (node (lf 1035927981128999046) (lf 3211591) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 55531042086981) (lf 16846119067)) (node (node (lf 79724190736521) (lf 1135045110511911098) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105904807) (lf 3211625) (lf 105015105904807) (lf 105015105904807)) (lf 58829174317131) (lf 140202699612367)) (node (node (lf 10330573028832560971784) (lf 17249050865) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407757334) (lf 1687630) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8781650092566125297862) (lf 16040911047)))) (node (node (node (node (lf 1409359877) (lf 62129453998121) (lf 1409359877) (lf 1409359877)) (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 11511308765289750364200) (lf 123709085556881)) (node (node (lf 110512261243017) (lf 140203907735759) (lf 110512261243017) (lf 110512261243017)) (node (lf 122606218043535) (lf 3260715) (lf 122606218043535) (lf 122606218043535)) (lf 9298010295745849426076) (lf 66526426865737)) (node (node (lf 7527046286980775231620) (lf 66528440393833) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 3359055) (lf 1400875) (lf 1400875)) (lf 43435608825863) (lf 139103322218715)) (node (node (lf 10182981059645553156100) (lf 69827243728959) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 7583686673) (lf 3342709) (lf 7583686673) (lf 7583686673)) (lf 1679437) (lf 123710025212121))) (node (node (node (lf 1105927) (lf 16040943787) (lf 1105927) (lf 1105927)) (node (lf 981886983818403978) (lf 3375377) (lf 981886983818403978) (lf 981886983818403978)) (lf 9150418326558640242840) (lf 1794263)) (node (node (lf 9597722763) (lf 7584211049) (lf 9597722763) (lf 9597722763)) (node (lf 125905692598437) (lf 3227955) (lf 125905692598437) (lf 125905692598437)) (lf 12819226783) (lf 136903762026697)) (node (node (lf 43433863536647) (lf 141303956283609) (lf 43433863536647) (lf 43433863536647)) (node (lf 1053944578930204810) (lf 3408215) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 127008023109831) (lf 9298167940976811278492)) (node (node (lf 30238247673863) (lf 9445881521099734106302) (lf 30238247673863) (lf 30238247673863)) (node (lf 3825639445) (lf 3244411) (lf 3825639445) (lf 3825639445)) (lf 121510062301325) (lf 843877))) (node (node (node (lf 13355901063) (lf 16980418733) (lf 13355901063) (lf 13355901063)) (node (lf 103914386186389) (lf 3408153) (lf 103914386186389) (lf 103914386186389)) (lf 12819325083) (lf 14832803989)) (node (node (lf 42334217674763) (lf 13724936101521842143284) (lf 42334217674763) (lf 42334217674763)) (node (lf 10847144907794660253702) (lf 3309885) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 140750240579768) (lf 8255135819)) (node (node (lf 96217938911367) (lf 69827243630651) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611185293) (lf 3162467) (lf 11611185293) (lf 11611185293)) (lf 119311039013063) (lf 52232641437727)) (node (node (lf 13745439023113) (lf 14167680482238152966240) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443154597) (lf 3506559) (lf 16443154597) (lf 16443154597)) (lf 12322920480632667160590) (lf 1876133))) (node (node (node (lf 79791760605869319544422404) (lf 69826572574767) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 52228882915351) (lf 3359007) (lf 52228882915351) (lf 52228882915351)) (lf 11658900734477227884572) (lf 14967038151)) (node (node (lf 112710479093899) (lf 66528440148023) (lf 112710479093899) (lf 112710479093899)) (node (lf 57727112241161) (lf 3342663) (lf 57727112241161) (lf 57727112241161)) (lf 11953868503918762827780) (lf 68725987057755)) (node (node (lf 79724123619464) (lf 68727732084797) (lf 79724123619464) (lf 79724123619464)) (node (lf 131404458746027) (lf 3211631) (lf 131404458746027) (lf 131404458746027)) (lf 58829040082955) (lf 122609976598687)) (node (node (lf 101715094462601) (lf 17249018081) (lf 101715094462601) (lf 101715094462601)) (node (lf 16577405111) (lf 2064508) (lf 16577405111) (lf 16577405111)) (lf 8781650092566125265038) (lf 15503777959)))) (node (node (node (node (lf 4630683653) (lf 1925227) (lf 4630683653) (lf 4630683653)) (node (lf 10404369013426366930954) (lf 3358983) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 101717107875993) (lf 132505178546321)) (node (node (lf 7379454317793297612932) (lf 140203773485231) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 999886538786652302) (lf 3522861) (lf 999886538786652302) (lf 999886538786652302)) (lf 69823216705567) (lf 53332287234073)) (node (node (lf 43431850270731) (lf 66528306077785) (lf 43431850270731) (lf 43431850270731)) (node (lf 10994520702001000833034) (lf 3490127) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 56630687948871) (lf 139103053766813)) (node (node (lf 99516071190661) (lf 69826438225983) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583637521) (lf 3309943) (lf 7583637521) (lf 7583637521)) (lf 1495245658989871172) (lf 141302345490649))) (node (node (node (lf 4764852231) (lf 16175161549) (lf 4764852231) (lf 4764852231)) (node (lf 33537051025429) (lf 3490065) (lf 33537051025429) (lf 33537051025429)) (lf 4094124059) (lf 5973385237)) (node (node (lf 10403045515) (lf 16175194321) (lf 10403045515) (lf 10403045515)) (node (lf 125906229502117) (lf 3391797) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 87420906365067) (lf 9445854497302812229816) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538124898317) (lf 3359067) (lf 33538124898317) (lf 33538124898317)) (lf 1035945575865442438) (lf 69825498701915)) (node (node (lf 10256777044238889312262) (lf 9408965512754617893054) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7852236853) (lf 3375485) (lf 7852236853) (lf 7852236853)) (lf 13758931085) (lf 1892581))) (node (node (node (lf 22541129293831) (lf 1080992568731861164) (lf 22541129293831) (lf 22541129293831)) (node (lf 103914386137229) (lf 3522841) (lf 103914386137229) (lf 103914386137229)) (lf 16845856923) (lf 9003002018649834291348)) (node (node (lf 42333143965709) (lf 136905641205973) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218610196615) (lf 3350935) (lf 96218610196615) (lf 96218610196615)) (lf 17181409464) (lf 14967087323)) (node (node (lf 7600770206283894702214) (lf 13946306040904549089338) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3154468879) (lf 3309923) (lf 3154468879) (lf 3154468879)) (lf 972891882211819716) (lf 140202833862875)) (node (node (lf 48929945346057) (lf 141304358969569) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228325431) (lf 1245208) (lf 4228325431) (lf 4228325431)) (lf 131406606508239) (lf 1892455))) (node (node (node (lf 92919001325703) (lf 61030076637231) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882882575) (lf 3490079) (lf 52228882882575) (lf 52228882882575)) (lf 16980091067) (lf 14430036119)) (node (node (lf 112709673787525) (lf 13798732086115580952630) (lf 112709673787525) (lf 112709673787525)) (node (lf 7046897705) (lf 3457353) (lf 7046897705) (lf 7046897705)) (lf 117111747322053) (lf 68725718605853)) (node (node (lf 114358941237384) (lf 14020102025499227422780) (lf 114358941237384) (lf 114358941237384)) (node (lf 131403384938639) (lf 3375473) (lf 131403384938639) (lf 131403384938639)) (lf 58829979607051) (lf 8265145767599913156766)) (node (node (lf 119309428007049) (lf 3187075) (lf 119309428007049) (lf 119309428007049)) (lf 12282290327) (lf 132505178595533) (lf 62129454243881))))) (node (node (node (node (node (lf 90119) (lf 62129454227529) (lf 90119) (lf 90119)) (node (lf 972878684850667656) (lf 3260675) (lf 972878684850667656) (lf 972878684850667656)) (lf 31339772715033) (lf 132506252353743)) (node (node (lf 110510650499205) (lf 110621361574202983892762670) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551960982613777367054) (lf 3326245) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 16980091061) (lf 66526963769431)) (node (node (lf 112710479093893) (lf 136905775308983) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716168335497) (lf 3342667) (lf 101716168335497) (lf 101716168335497)) (lf 125907571875973) (lf 53332555702301)) (node (node (lf 46731190542357) (lf 17249050845) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664260750) (lf 3506545) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 129206509478091) (lf 1843297))) (node (node (node (lf 10000375941) (lf 7181262891) (lf 10000375941) (lf 10000375941)) (node (lf 102814874558603) (lf 3457291) (lf 102814874558603) (lf 102814874558603)) (lf 16711622837) (lf 8855446076609772716176)) (node (node (lf 5033271307) (lf 140203773255855) (lf 5033271307) (lf 5033271307)) (node (lf 1351717) (lf 3211569) (lf 1351717) (lf 1351717)) (lf 11732696719070832541742) (lf 123709622509721)) (node (node (lf 43432789811215) (lf 113643749955258445950943288) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816082665643) (lf 3277139) (lf 102816082665643) (lf 102816082665643)) (lf 12027736550504854511622) (lf 123709890863261)) (node (node (lf 954848893111279748) (lf 115457138711701987074490430) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 168229171806260) (lf 3449251) (lf 168229171806260) (lf 168229171806260)) (lf 1495245658989821964) (lf 141302345441489))) (node (node (node (lf 10134560903) (lf 16980517093) (lf 10134560903) (lf 10134560903)) (node (lf 10478020865789331144716) (lf 3293461) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8254873627) (lf 102762974726248130400518164)) (node (node (lf 13624500363) (lf 68727597867109) (lf 13624500363) (lf 13624500363)) (node (lf 25841275035655) (lf 3506487) (lf 25841275035655) (lf 25841275035655)) (lf 140200551768223) (lf 9150593986187843240088)) (node (node (lf 113809185431687) (lf 69827377979499) (lf 113809185431687) (lf 113809185431687)) (node (lf 95119232770189) (lf 3375457) (lf 95119232770189) (lf 95119232770189)) (lf 12101532535098123534404) (lf 69825498701903)) (node (node (lf 100615582834823) (lf 70927023808625) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622757) (lf 3506557) (lf 12416622757) (lf 12416622757)) (lf 43435743043599) (lf 7852597349))) (node (node (node (lf 13745036271621) (lf 69826572574827) (lf 13745036271621) (lf 13745036271621)) (node (lf 990895282651873428) (lf 3326235) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570860061) (lf 7986667591)) (node (node (lf 42334217805837) (lf 1135043461982748852) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 3260741) (lf 127005875364007) (lf 127005875364007)) (lf 55531042054213) (lf 16846151899)) (node (node (lf 1140973577) (lf 140204578791611) (lf 1140973577) (lf 1140973577)) (node (lf 7449468943) (lf 3424615) (lf 7449468943) (lf 7449468943)) (lf 972891882211803272) (lf 140202833862863)) (node (node (lf 10330573028832560988180) (lf 141304224751841) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309015) (lf 1425454) (lf 4228309015) (lf 4228309015)) (lf 131406606491847) (lf 7986798663)))) (node (node (node (node (lf 1138823) (lf 57731139051561) (lf 1138823) (lf 1138823)) (node (lf 32437673631771) (lf 3326211) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 132505178579145)) (node (node (lf 92919001391241) (lf 140203907735783) (lf 92919001391241) (lf 92919001391241)) (node (lf 105014032031887) (lf 3326247) (lf 105014032031887) (lf 105014032031887)) (lf 103915996946589) (lf 66526426882073)) (node (node (lf 7526974222789667537028) (lf 1117028512710705334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 828755251310133384) (lf 3457357) (lf 828755251310133384) (lf 828755251310133384)) (lf 1630279) (lf 68725718556701)) (node (node (lf 10182836931263069331460) (lf 9445872513900345000124) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7583686701) (lf 3228021) (lf 7583686701) (lf 7583686701)) (lf 1053955576194228362) (lf 1585337444088922204))) (node (node (node (lf 13221666949) (lf 1925323) (lf 13221666949) (lf 13221666949)) (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 185823505596500)) (node (node (lf 5033385995) (lf 9372026984762097385646) (lf 5033385995) (lf 5033385995)) (node (lf 10773348927599370608644) (lf 3326257) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12819292335) (lf 123709622493385)) (node (node (lf 43433863536651) (lf 113643749955257345633878072) (lf 43433863536651) (lf 43433863536651)) (node (lf 129205167038635) (lf 3424597) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 139103053717661)) (node (node (lf 17044108140551) (lf 140204310388927) (lf 17044108140551) (lf 17044108140551)) (node (lf 12483739828) (lf 3162491) (lf 12483739828) (lf 12483739828)) (lf 14832738507) (lf 1153045214564942032))) (node (node (node (lf 11208351879) (lf 16980517037) (lf 11208351879) (lf 11208351879)) (node (lf 85837127663780156267462668) (lf 3293463) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12685107355) (lf 14564368533)) (node (node (lf 42332338626571) (lf 68727329300565) (lf 42332338626571) (lf 42332338626571)) (node (lf 56628540137479) (lf 3178813) (lf 56628540137479) (lf 56628540137479)) (lf 17248542905) (lf 6241869899)) (node (node (lf 96217938911371) (lf 68727732002875) (lf 96217938911371) (lf 96217938911371)) (node (lf 11611234445) (lf 3490145) (lf 11611234445) (lf 11611234445)) (lf 12101532535098123517960) (lf 52232909873183)) (node (node (lf 963870386017198214) (lf 70926889590881) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058197) (lf 3408255) (lf 12685058197) (lf 12685058197)) (lf 61029271330887) (lf 13134604255219358924836))) (node (node (node (lf 40133852274697) (lf 62129856897103) (lf 40133852274697) (lf 40133852274697)) (node (lf 1302559) (lf 3473693) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 14564384967)) (node (node (lf 95117487743115) (lf 69827109511271) (lf 95117487743115) (lf 95117487743115)) (node (lf 1035927981531652230) (lf 3227975) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 46734412128261) (lf 9224371956933029609626)) (node (node (lf 114908697059469) (lf 1144052309766652090) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 3309929) (lf 96218744414351) (lf 96218744414351)) (lf 43435877294091) (lf 122610245034143)) (node (node (lf 84122774184073) (lf 17249050849) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819308727) (lf 1835104) (lf 12819308727) (lf 12819308727)) (lf 8191291231262545068174) (lf 16040911015)))) (node (node (node (node (lf 4630585349) (lf 66527500509225) (lf 4630585349) (lf 4630585349)) (node (lf 50031738707979) (lf 3482023) (lf 50031738707979) (lf 50031738707979)) (lf 12416639145) (lf 132505178579089)) (node (node (lf 6198790635083801870468) (lf 140203907735727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 122608365592727) (lf 3309867) (lf 122608365592727) (lf 122608365592727)) (lf 1564735) (lf 48933972287513)) (node (node (lf 7527046286980976582788) (lf 66528440393817) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 58827026571307) (lf 3408207) (lf 58827026571307) (lf 58827026571307)) (lf 56630687899719) (lf 123709890977949)) (node (node (lf 86321931657349) (lf 69827243663423) (lf 86321931657349) (lf 86321931657349)) (node (lf 3020234769) (lf 3211639) (lf 3020234769) (lf 3020234769)) (lf 51132458688581) (lf 123710025212113))) (node (node (node (lf 1543577607) (lf 16846250187) (lf 1543577607) (lf 1543577607)) (node (lf 981886983952621706) (lf 3408145) (lf 981886983952621706) (lf 981886983952621706)) (lf 1531963) (lf 14631485652)) (node (node (lf 10403029131) (lf 8657969257) (lf 10403029131) (lf 10403029131)) (node (lf 99517145063557) (lf 3277107) (lf 99517145063557) (lf 99517145063557)) (lf 17114325167) (lf 119311307448473)) (node (node (lf 43433863667727) (lf 136905641107641) (lf 43433863667727) (lf 43433863667727)) (node (lf 1053944579064422538) (lf 3424599) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 127007486173319) (lf 9298154428528259072156)) (node (node (lf 47830433718279) (lf 9445881521099733975230) (lf 47830433718279) (lf 47830433718279)) (node (lf 7852204085) (lf 3277179) (lf 7852204085) (lf 7852204085)) (lf 14027432077) (lf 876645))) (node (node (node (lf 13356032135) (lf 15369609389) (lf 13356032135) (lf 13356032135)) (node (lf 121506572230805) (lf 3424537) (lf 121506572230805) (lf 121506572230805)) (lf 16845889723) (lf 16443416773)) (node (node (lf 15944059559941) (lf 139104933028069) (lf 15944059559941) (lf 15944059559941)) (node (lf 10847144912192706764806) (lf 3211583) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140750240579768) (lf 6107521051)) (node (node (lf 113810124955783) (lf 69827243499579) (lf 113810124955783) (lf 113810124955783)) (node (lf 12684992653) (lf 3195235) (lf 12684992653) (lf 12684992653)) (lf 114912455614601) (lf 69825364418591)) (node (node (lf 31337759301653) (lf 141304359002361) (lf 31337759301653) (lf 31337759301653)) (node (lf 16443154581) (lf 3539327) (lf 16443154581) (lf 16443154581)) (lf 12322920488879339945998) (lf 16443547845))) (node (node (node (lf 84122371432583) (lf 62129856700463) (lf 84122371432583) (lf 84122371432583)) (node (lf 34636696870927) (lf 3408159) (lf 34636696870927) (lf 34636696870927)) (lf 95509714816837451367415836) (lf 16577716439)) (node (node (lf 112711552835723) (lf 69826975031351) (lf 112711552835723) (lf 112711552835723)) (node (lf 2751766537) (lf 3375433) (lf 2751766537) (lf 2751766537)) (lf 11953940561512800755716) (lf 53332555816989)) (node (node (lf 936828446616682632) (lf 14020102025499227619420) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384971407) (lf 3244399) (lf 131403384971407) (lf 131403384971407)) (lf 58829979639883) (lf 140202699579551)) (node (node (lf 119307280507017) (lf 17248952545) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292327) (lf 2080894) (lf 12819292327) (lf 12819292327)) (lf 8781650092016033906830) (lf 1108016365720617126)))) (node (node (node (node (lf 9463472261) (lf 8255299691) (lf 9463472261) (lf 9463472261)) (node (lf 10404369013426501148682) (lf 3383707) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 136901614297257) (lf 132506252353681)) (node (node (lf 7379454317793767399558) (lf 131407411798191) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 999903581552459926) (lf 3359023) (lf 999903581552459926) (lf 999903581552459926)) (lf 34638307647519) (lf 66526963769369)) (node (node (lf 17043571204103) (lf 66528306077753) (lf 17043571204103) (lf 17043571204103)) (node (lf 10994736881380318609451) (lf 3539279) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47834057990151) (lf 123709890928845)) (node (node (lf 117108257235077) (lf 115457138711704186634747998) (lf 117108257235077) (lf 117108257235077)) (node (lf 1369119578441187344) (lf 3342711) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 12249052438445024641036) (lf 141302345490641))) (node (node (node (lf 4764917767) (lf 16175161517) (lf 4764917767) (lf 4764917767)) (node (lf 33537051025421) (lf 3522833) (lf 33537051025421) (lf 33537051025421)) (lf 8254890043) (lf 6241820741)) (node (node (lf 11476787339) (lf 141303419363537) (lf 11476787339) (lf 11476787339)) (node (lf 125905692565637) (lf 3424565) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866527) (lf 136904298930329)) (node (node (lf 96216999387275) (lf 1121531563521802424) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094009357) (lf 3391835) (lf 4094009357) (lf 4094009357)) (lf 1646665) (lf 53332690034719)) (node (node (lf 10256777044239291965446) (lf 2105473) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557072917) (lf 3391869) (lf 3557072917) (lf 3557072917)) (lf 14832738445) (lf 1925349))) (node (node (node (lf 40133315338247) (lf 1135039063197843628) (lf 40133315338247) (lf 40133315338247)) (node (lf 121508719730837) (lf 3162395) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150619963546) (lf 1761367)) (node (node (lf 42334217707533) (lf 136905641205941) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338443943) (lf 3547567) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 14832853195)) (node (node (lf 7600842271574514024582) (lf 140204713140459) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7449468971) (lf 3342691) (lf 7449468971) (lf 7449468971)) (lf 7969930299079227113608) (lf 123710025195679)) (node (node (lf 31337759285257) (lf 17249067257) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655847) (lf 1277980) (lf 3825655847) (lf 3825655847)) (lf 122609439695047) (lf 7986815079))) (node (node (node (lf 110511187370119) (lf 69826438291535) (lf 110511187370119) (lf 110511187370119)) (node (lf 10551816850382935736334) (lf 3522847) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 103916399599773) (lf 16577650839)) (node (node (lf 95118293082253) (lf 140204444672231) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766601) (lf 3490121) (lf 7046766601) (lf 7046766601)) (lf 125907840344261) (lf 53332555767885)) (node (node (lf 114358941221000) (lf 14020088513050675216444) (lf 114358941221000) (lf 114358941221000)) (node (lf 131404458745999) (lf 3408241) (lf 131404458745999) (lf 131404458745999)) (lf 12175328513094859710474) (lf 9371954918371161194654)) (node (node (lf 828746454143238280) (lf 3195139) (lf 828746454143238280) (lf 828746454143238280)) (lf 16577388711) (lf 114912858316945) (lf 66527500755017))))) (node (node (node (node (node (lf 141837671120900) (lf 62129454227497) (lf 141837671120900) (lf 141837671120900)) (node (lf 972878684850651272) (lf 3285391) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524279136297) (lf 123709085573265)) (node (node (lf 92919001325701) (lf 140203907735787) (lf 92919001325701) (lf 92919001325701)) (node (lf 86441664369572064459407374) (lf 3211559) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12684992669) (lf 53332287348761)) (node (node (lf 112711552835717) (lf 140204310323383) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168319113) (lf 3375437) (lf 101716168319113) (lf 101716168319113)) (lf 1026932878649892996) (lf 68725987057693)) (node (node (lf 46730922074117) (lf 17249050813) (lf 46730922074117) (lf 46730922074117)) (node (lf 1071961176664227982) (lf 3539313) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 113813212455051) (lf 12987084341976450695256))) (node (node (node (lf 11074117765) (lf 13355992209000575352874) (lf 11074117765) (lf 11074117765)) (node (lf 120407060603019) (lf 3522827) (lf 120407060603019) (lf 120407060603019)) (lf 101716973658265) (lf 712789)) (node (node (lf 1812062219) (lf 9372026984762366017742) (lf 1812062219) (lf 1812062219)) (node (lf 29140078338053) (lf 3244337) (lf 29140078338053) (lf 29140078338053)) (lf 12819325103) (lf 136903762043081)) (node (node (lf 43433863553039) (lf 113643749955258445950812216) (lf 43433863553039) (lf 43433863553039)) (node (lf 96218878664843) (lf 3293523) (lf 96218878664843) (lf 96218878664843)) (lf 118211393167559) (lf 139103322218653)) (node (node (lf 954862087250813060) (lf 141304358887647) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499317) (lf 3473785) (lf 1499317) (lf 1499317)) (lf 14027432139) (lf 9445746397716005191888))) (node (node (node (lf 11208302727) (lf 16175112397) (lf 11208302727) (lf 11208302727)) (node (lf 10478164980977407000588) (lf 3326229) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 94905178124558541550600218) (lf 14832836821)) (node (node (lf 7453250302387237781643) (lf 68727597867093) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56628003282983) (lf 3522871) (lf 56628003282983) (lf 56628003282983)) (lf 9371806279240076607646) (lf 9150562459341049888920)) (node (node (lf 96217938927759) (lf 69827377979483) (lf 96217938927759) (lf 96217938927759)) (node (lf 11611234469) (lf 3408225) (lf 11611234469) (lf 11611234469)) (lf 12101460469257547055112) (lf 53332689936415)) (node (node (lf 118209782161559) (lf 70927023808609) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622741) (lf 3539325) (lf 12416622741) (lf 12416622741)) (lf 61029271330891) (lf 7047258181))) (node (node (node (lf 22541666164741) (lf 62129856929871) (lf 22541666164741) (lf 22541666164741)) (node (lf 990895282651873420) (lf 3375389) (lf 990895282651873420) (lf 990895282651873420)) (lf 33538661785629) (lf 5839052823)) (node (node (lf 81000833945388945089052676) (lf 1117027413064843444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338427527) (lf 3293509) (lf 127005338427527) (lf 127005338427527)) (lf 46734143692805) (lf 14967070875)) (node (node (lf 1140957193) (lf 140204578660539) (lf 1140957193) (lf 1140957193)) (node (lf 61027123585063) (lf 3539303) (lf 61027123585063) (lf 61027123585063)) (lf 1663051) (lf 123710025097375)) (node (node (lf 84628054252196339615170568) (lf 17249050873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7986470967) (lf 1638472) (lf 7986470967) (lf 7986470967)) (lf 131405532684431) (lf 108203214782563847118569510)))) (node (node (node (node (lf 9262121092) (lf 66528037642313) (lf 9262121092) (lf 9262121092)) (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 114912724066449)) (node (node (lf 110511187435657) (lf 132507192058063) (lf 110511187435657) (lf 110511187435657)) (node (lf 122608365592731) (lf 3522857) (lf 122608365592731) (lf 122608365592731)) (lf 139100905971869) (lf 66526963769429)) (node (node (lf 7527046280383705464964) (lf 1144050110474928310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101166412513416) (lf 3490125) (lf 101166412513416) (lf 101166412513416)) (lf 47834058006599) (lf 68725718491165)) (node (node (lf 10182981046451145187332) (lf 2089087) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3154452497) (lf 3277173) (lf 3154452497) (lf 3154452497)) (lf 1053962173263995018) (lf 1585337444088922200))) (node (node (node (lf 13221798021) (lf 1925291) (lf 13221798021) (lf 13221798021)) (node (lf 981871590655615114) (lf 3244303) (lf 981871590655615114) (lf 981871590655615114)) (lf 16711622809) (lf 1761493)) (node (node (lf 5033517067) (lf 9372022478413690945710) (lf 5033517067) (lf 5033517067)) (node (lf 99517413531813) (lf 3162419) (lf 99517413531813) (lf 99517413531813)) (lf 12819292319) (lf 136904298930389)) (node (node (lf 25840603750407) (lf 136905775554745) (lf 25840603750407) (lf 25840603750407)) (node (lf 102816082649227) (lf 3490133) (lf 102816082649227) (lf 102816082649227)) (lf 118210990497927) (lf 139103053652125)) (node (node (lf 30238650343447) (lf 140204310257855) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805)) (lf 13758980237) (lf 1153045214564909264))) (node (node (node (lf 13355835527) (lf 16174915757) (lf 13355835527) (lf 13355835527)) (node (lf 10478164998020038557708) (lf 3326231) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 16845873339) (lf 14832804037)) (node (node (lf 24740957888523) (lf 68727329169461) (lf 24740957888523) (lf 24740957888523)) (node (lf 10846928735012546469894) (lf 3244349) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 17248526521) (lf 8255152219)) (node (node (lf 113810124955787) (lf 68727731871803) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915460010125) (lf 3514795) (lf 103915460010125) (lf 103915460010125)) (lf 119310502125765) (lf 69825364451359)) (node (node (lf 963870386419851398) (lf 70926889525345) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16443220149) (lf 3441023) (lf 16443220149) (lf 16443220149)) (lf 12322920488879339946054) (lf 2007269))) (node (node (node (lf 40134926016521) (lf 62129856897071) (lf 40134926016521) (lf 40134926016521)) (node (lf 17044242358287) (lf 3490077) (lf 17044242358287) (lf 17044242358287)) (lf 11658617006051033448476) (lf 16577667287)) (node (node (lf 112709673787531) (lf 69827109511255) (lf 112709673787531) (lf 112709673787531)) (node (lf 1384489) (lf 3260743) (lf 1384489) (lf 1384489)) (lf 55530505150469) (lf 1810525)) (node (node (lf 114908697059465) (lf 2072701) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384971431) (lf 3359083) (lf 131403384971431) (lf 131403384971431)) (lf 58829979623499) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 141303956250849) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639143) (lf 1966192) (lf 12416639143) (lf 12416639143)) (lf 8781587041621250719886) (lf 16577781959)))) (node (node (node (node (lf 1409392645) (lf 108807456308923179341512744) (lf 1409392645) (lf 1409392645)) (node (lf 10404224882845128286218) (lf 3514795) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12416639129) (lf 132506252353737)) (node (node (lf 7379382255801213173892) (lf 132507191861423) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122608365592719) (lf 3326251) (lf 122608365592719) (lf 122608365592719)) (lf 34638576082975) (lf 66526426865689)) (node (node (lf 1171471) (lf 66528440393785) (lf 1171471) (lf 1171471)) (node (lf 32438613270539) (lf 3440975) (lf 32438613270539) (lf 32438613270539)) (lf 47833655336967) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 69827243532351) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583670313) (lf 3252619) (lf 7583670313) (lf 7583670313)) (lf 42336231399437) (lf 141302345490653))) (node (node (node (lf 4764803079) (lf 16846250155) (lf 4764803079) (lf 4764803079)) (node (lf 1286173) (lf 3440913) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 1744981)) (node (node (lf 11476770955) (lf 1657395039200723048) (lf 11476770955) (lf 11476770955)) (node (lf 125906229469349) (lf 3309875) (lf 125906229469349) (lf 125906229469349)) (lf 17114325151) (lf 136903762026649)) (node (node (lf 81605370723237347941498886) (lf 1153058410315284696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 3473751) (lf 1417261) (lf 1417261)) (lf 963883583378350214) (lf 9298167940976408625308)) (node (node (lf 47832447000599) (lf 9445881521099197104318) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074917) (lf 3309947) (lf 4094074917) (lf 4094074917)) (lf 14832738501) (lf 876647))) (node (node (node (lf 1122313) (lf 16980222125) (lf 1122313) (lf 1122313)) (node (lf 103914386186381) (lf 3473689) (lf 103914386186381) (lf 103914386186381)) (lf 12550758555) (lf 14295802005)) (node (node (lf 42332338626565) (lf 139104933028053) (lf 42332338626565) (lf 42332338626565)) (node (lf 10847144912193109417990) (lf 3277119) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 17181425852) (lf 8255135771)) (node (node (lf 113811198697607) (lf 67627146502203) (lf 113811198697607) (lf 113811198697607)) (node (lf 846771849111306380) (lf 3228003) (lf 846771849111306380) (lf 846771849111306380)) (lf 119310502125705) (lf 69825364353055)) (node (node (lf 48929945346069) (lf 17249067261) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424645268) (lf 3244417) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12322920488879339913230) (lf 16443547813))) (node (node (node (lf 92918464454791) (lf 69826438324303) (lf 92918464454791) (lf 92918464454791)) (node (lf 52228882915343) (lf 3440927) (lf 52228882915343) (lf 52228882915343)) (lf 12685107373) (lf 14967038103)) (node (node (lf 86321394720901) (lf 13798732086666477748278) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046766629) (lf 3408201) (lf 7046766629) (lf 7046766629)) (lf 11953940565910847266820) (lf 68725718605901)) (node (node (lf 936828446616682632) (lf 14020102025499227619388) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015105872015) (lf 3285391) (lf 105015105872015) (lf 105015105872015)) (lf 50033081278475) (lf 140202699514015)) (node (node (lf 119309428007063) (lf 9482770506747171700960) (lf 119309428007063) (lf 119309428007063)) (lf 12819292311) (lf 114912858317001) (lf 66528037642343)))) (node (node (node (node (lf 10000343173) (lf 7449960523) (lf 10000343173) (lf 10000343173)) (node (lf 87421711769739) (lf 3457287) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297241) (lf 8855446076609906966728)) (node (node (lf 7379454317793767399556) (lf 140203773452495) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 999903581552459918) (lf 3506479) (lf 999903581552459918) (lf 999903581552459918)) (lf 69823216672815) (lf 66526426767385)) (node (node (lf 25839664226311) (lf 66528305946681) (lf 25839664226311) (lf 25839664226311)) (node (lf 10994736874783114616842) (lf 3162451) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 56630151012359) (lf 139103322218709)) (node (node (lf 117110136316053) (lf 115457138711704186634747966) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369155862324903952) (lf 3375481) (lf 1369155862324903952) (lf 1369155862324903952)) (lf 1495237412451287052) (lf 123709890961617))) (node (node (node (lf 4765048839) (lf 16980467917) (lf 4765048839) (lf 4765048839)) (node (lf 51129237069837) (lf 3178773) (lf 51129237069837) (lf 51129237069837)) (lf 4228341787) (lf 7852433477)) (node (node (lf 13624270987) (lf 17248952529) (lf 13624270987) (lf 13624270987)) (node (lf 1026919682362613892) (lf 3522869) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 105015642808479) (lf 136903761928345)) (node (node (lf 113809185431691) (lf 1153058410315055288) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538124849165) (lf 3473755) (lf 33538124849165) (lf 33538124849165)) (lf 57729259987013) (lf 53332690001999)) (node (node (lf 87421443301511) (lf 70927023841401) (lf 87421443301511) (lf 87421443301511)) (node (lf 7852171285) (lf 3416479) (lf 7852171285) (lf 7852171285)) (lf 8117504253868195217548) (lf 1925351))) (node (node (node (lf 22541666164743) (lf 1135035764260307116) (lf 22541666164743) (lf 22541666164743)) (node (lf 121508719730829) (lf 3244315) (lf 121508719730829) (lf 121508719730829)) (lf 1548349) (lf 5973401671)) (node (node (lf 24740957888517) (lf 136905641074869) (lf 24740957888517) (lf 24740957888517)) (node (lf 100616656707719) (lf 3178821) (lf 100616656707719) (lf 100616656707719)) (lf 46734412161093) (lf 16846135515)) (node (node (lf 1187857) (lf 140204713140443) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 3391845) (lf 7449468967) (lf 7449468967)) (lf 936859236700815496) (lf 123710025162959)) (node (node (lf 48929945329673) (lf 141304358904033) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655831) (lf 1294366) (lf 3825655831) (lf 3825655831)) (lf 113813078204559) (lf 7047274567))) (node (node (node (lf 110512261111943) (lf 69826438094895) (lf 110512261111943) (lf 110512261111943)) (node (lf 10551960965571011592206) (lf 3178789) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 139100906021021) (lf 9076798002144061472918)) (node (node (lf 112710479126669) (lf 140204444672215) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347826474012186542088) (lf 3162443) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 112713432342661) (lf 68725987057749)) (node (node (lf 1220629) (lf 14020102025498824769596) (lf 1220629) (lf 1220629)) (node (lf 855780147877691534) (lf 3441009) (lf 855780147877691534) (lf 855780147877691534)) (lf 12175328519691929477130) (lf 9371954918371161129118)) (node (node (lf 972861642219094152) (lf 3219847) (lf 972861642219094152) (lf 972861642219094152)) (lf 16577388695) (lf 123709085573321) (lf 66527500754985))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c36d826108f2120c1d68bed082e32a43a48bf5096226d41ff8901040207f404786c0831f2f740bf820904c2122c5f9848308f2117c13186ef17da18dc10c818f19ba28ac5f8869d0f222d1c5088bbd12f625fc2228c84945727745fa8749145533761d68bf30dde136420c8bf10d3a1e445a38a11177a25ec6448943088a2fd466e873918f5063e5ee817f0412098c3958be90c6e2fb45ed818f195228fc39e8743190727ec58f862c84332f742458bf30c8e11e424183ad08be1bbc0bf83f707da12c426583f904022fd449f8bdb0e9232245f88bbd0d3a337a10bc0c904722f640518017042e039c0bf8bdd041209842458bf30b26098c23c8483075a2f7c64d8bdb095e0f6422f86ef17da320c39886cb0db6086414e8a5f07e2280c5598ca319ee33e65f8869d0f222d1c5088bbd19eb25ec4bf844511920e92641c17f17ba0824130848b17e6098c23c8483075a2f7c64d8bdb095e117c3778bed0c6e33d46518cf717e21a74641879099ef08244ee8bf5193a28ae5158c8899eb12bc10483f108320a745f887390d3a33743c5844518732d3461c897a99e732843c64887910e1f02678c93717e133be4a08bf099db28745e489a2953b2f2c54e4ceb827e33a6041800e810b02140074ce7983a1e42672ca5f19c72e5c5594ce18c5e18cc3984a2b977a28445a3878c87472f9c0428c5c842f28ac5018a41145227ec52e821704320e8c314819299bf28445a3878a99bb1a743c58b4714222ef44bd897f190b1b5c4648c8499b72e0c5c04cd983d2335e6648b4899ab11144bd4cd397d6224c5f74cd1891a11f41d64ccf853a0a7c0a081cc999b08041038045039d27664ec8bf099972d3c5a64cc9974a2952663c863196a2f941c38381027a20bc1994cc58ec220c64da89b9106225aa661cc5f197d330650c8a8e997f241449f4c6382fe2f741048261090611e41d682630e2a1c8431a8cbd17b619742458bf307b2117c37789e313ea1e8c5fa8bef02f232cc6448bbb143a2f244d1887310e2318c5f24cbd882e071c6574c7d97ba1c5439086350cba122c5f9848308f20eb41ec845f0dde05fc1fb83ed095a12c426583f917ca2fd46578bdb18fa2fc46598cb5137e32ee4bd89a3177632e65e58bc8996b218c4398bef0c3a2302659c9490dae086c52f8a0315662c8c1d281890c5932be3528200995305fc5ee820904c61bbc130845f09162fcc2438be3090611e41d68bed195e164c20b8cb3040207f43408647011e1cc43198ca90d822fd44808cb4996705fc5ee820904c61bbc130845f09162fcc2438be3090611e41d68bed195e105c0e383ff07f632d45f88cb709b232cc103817d0c8e1b0430d8bef061e0e5c5f04cb3811a2f846548bf513c232ca65bc6810d32081c0478be6996b164c5f68bf30dde32d434086470e621b6c36f8ca917ea27744da4cb582fe081c49f808d13e22f84659c39717dd32c65df8bbc995f105c0bf83f7096208045fa8681195132b65148a2b13f6280c52e8a41031a063c1d18cab8c52086a654c9c31951072638a87210c6a07243b1829c99072d1c5088bbd12f625fc22288c91906085a654c787168e329e5088bbd191132960428be6994712bc26c4ca197022e0c5a54c9f936a2fd260ecc1d1779327639c8745053e05245f54c9b895e070420b829d0402326636d8647192f19ac31a4c958102003a649c30f17c132464d089a30fc223e2647ca11177a25fa646c3ed0759322e0468be0991325ec4bf8949128e0efc643c643190b086c641c193190329745d78a3e98ff13fc2b24c7d98be24fa63dc3f307da26d263cc4d709b612a42578425075931de3d787ad0dc2317a63ac765114a052c30385f298e70d5c5f14c7190c621c4631838498d3074c0eb854c897712ec6344c6f8e3e1c4c31a48538ec223fc4da448f90a62f8a23fc48f08fe0eb2636c1fd17b531ae44d895d1365317e3518c5e98d313041d64c67830206146134c6589c6137c613c007184e18b2631c14b17d531863d687b10cd61d6c62fc6af0c6931760a1813d001d316e08b814b05061d5c5f54c599892157c324850a98af015c035806d17c22f9c460883d1092213c62487c10fd61fb42af830b0c9200bc2854c55908a20e43e04c53913622843e04c51918a24b2627c5650ac613f427f87c10a62003a625c97f125a312c5de4c4d848e1c2c37c862c98972efc5d04c49905215942b187d1188f1fac3e04c45896a2f92621c7890b4a31065a38c3f977e2c2261ec14b02ed30ee5378c39969e2f1261bc6090f121d1c5f5484b97e6212c5f44c3597de22544604c3396b61ee2618c7110c6930be61088c0985b001c5058a0898571e3c3c887470e0a2fac2fe8be89853001c613cb25184b2ddc5024c2393622fd241fcbe9107e2fca610c82906220c3c3e987ed0f81307e20a8421075930765df8b46983720e442287c1183322344604c1791162f9260acb4718272efc5344c1194e62f2c5a2441d885210741d64c0f8d421ab431a4c0d908e2fa2605c7070f213026306860117d215b45f54c078d721af45f38bdb00e207aa602c3ff03862432601c65907aa239a600c80f0d32248a5ffc2e1055e0eb25fecbe105ba2f925fdc5f709fe17ac2c3800e861b0c345f04591817e16425fcc5eb0be602fc2c74bf7925a248c1f088fa8a8b15342a280370a49) (ReplayFast.packedGroup 6 0x353e5048b4316b534a66948bf49a9b29e46a5cb83163105d60a481749a9323445228b431721351e0a381729a8b2e9457c41fd889a087c1118c95040e07f40df81c30382003c31a83ad0c920f2c0184d43870e0e1416c8325075934c60038d3115bd35061d2858115662e5c58045fb8bf62faa47fc8ff17e934fe3a289a490af215c5f14d3d831e1e32697cbe91a5e2f8a67cccf9032134ee6988a3e9a730e945078ab8840719ac33b82028e6f18ec3428d368e671cdc31887329a6f32dc0c84d358baa2d14699cbcb162528a60038a291a632ebc4fc4d2f909e2fba696c3ff127d34ae650879084e709cc03a817c9a370ca45f24c2f985e2fba675c82f0f8133a6461897e99872d1c3c84cb58bda2faa64ac075192920c64188ccc98fb05040074c6380ee33a2602c9a519722d12418c6470c690e8e4da89b70fd23012139c17902fa04ec64a42398c8e19444a04085802e05fc0648209014608e45ee81c704c6098437787150e4e1c94390845f090e340c31a8bf317d22f8c1ec8cbd0cba03745ed8bd903922f7c109883118fa26f44f989e30f4625fc5f88bf502f205f45de80571422294c04283a318c5021602b804304e61d5c0f48beb0d3e04fc0428be698fb2f740bf820904c61c9c5f987210e2a18d41308d03090624245fa8cbf17e226fc0bf8bdd0412098c38a872704c2120c68187210c6a32fc5f8890917ea07245ef8cbd17b62fcc22f86ef12fe2eec5de8a1d14222f245298ba1196a05e40be805718fa0e8e13884a303d22f9434f83a2996b1e5430e86191a3a2fbc5f3880f125931f60bf8bdd0412098c38a872704c2120c68187210c6a32fc5f88bf30cba32f45ed83d912122fd465981c917be11e42438179196a2fac3ab8c7d134613641f78cc6996b052c3af8be51a3a32d40f48273134532fe62f8419197d242668589091a3520c61048bdd02fe098c1308d0303922f7c39087150c6a32f45ed83d9076620c421f8cc313e6278c3d18bf117ea05f40bc841100862f84041800f137a318c3ab813f17d5330e201820917ba05fc13182611a0607245ef87210e2a18d465e8bdb19862fc42088be109b231f42588bf50eae2fac303817d02f201dc67541c9895e07224c3c98717e534a622784491365211e41d88469a4f2f94445c88b1181349641e87c09a472ea452ccb4f14b1298e5a18a629a43185c5f34d1f88920eb268ec6810d3e1ebc30c8be6991b0f0c2248c8c9a371d844da844f198934665e58a72896b0e6c1c98be1096a2f9268bcb9511f1322610d8c890c5934562008d1397c20b645f24d118f122d145a48a1d142629cc52a83da995b20f46564d0f824604945f28beb112a1804460489391262faa686ca01000d12d625a842d09a5342e25584b1075934262a685470fbe1492683c00704362eb45004d05940200cc00348899112223c3e04d0388f2120c1d64a65941e29921edc1af050a0f6c0f44d0194be086a23acacd08e933fe5cb8b2299fb06d40f44cd999b21e4267dc89509760e021a1c3430611339e21f821a99572c4c5e58af4994f329c0c94847908e1f02443c88d110d32265918bad972e297a449c8931181280e5d78bac8c37186c5f349fb909a2f8a482caaf074920c61d28aaf156627ec5018a3f14be32ac0c9472f8f2230744bf41c797da08e45ee820902fe0324131826101ce1cbc243847909062f8c06e8be90e561c6431a8831038d084e1df8643032628fc4fd8aaf163e0e94109862c90630eb45f989bd139a270c5f88bf5083224142588cbf0cd620c20e3c017014608e40bf80c917ba082413186ef04c21cbc5f9848717c611e424183ad01ba2fa439587190c6a071c22f8399072a0e2c5f78be117ca307c25684d913e227845f88bf50d3a339c64441c782fe2f6c20b81c7040219bc1ca838b17c22f9416c84ad080133e65218cf7984a001a53dca1714f5337e3b888930bd532de3168a3f175e2c7a445c891111632b642487c0995307fc1f88206994f0e9451f8baf155d321e1a8830898f7224444587c094bb2ebc52e409381262f82397c4910e5e2f8c06e8be89457263c3bc42198cfa19d414e4217927219bc4a0418f969606365c18a3881cf05fc064823917ba08241308bed091611e42418bf3075a039c4de89cd13862fc45fa841909621362073c23917ba05fc064820904c211e424183ad07b2122c5f98bd908be098c3778bed0146005c10b818f031a18cc398859301ce28a465689fb13f22abc003821919f205fc5ee820904c2122c5f9845f04c61bbc5154219835a18cc1d686ef190e2fc434e821909b2100c20a83f317c2017c0f48a5514262d243c587390e921d1c5fa8beb18f626e444c896a990f1bbc4828419127e1a0426c8219892a12b42588be517ea04bc3a4828518221e2a0c6c18f17ba05fc104826109162fcc22f82630dde2fb431a86cb0432133c5158bf1031a1a743c88b4714222ef44bd897f088a2324643418d94562fc40bf8bdb196e1e445a38a11177a25ec4bf84451192086c640818c843305fc5ee820904c2122c5f98263031e18d436f86db08f2120c1d6845f0dde2fb410c8bdb1952337c5f8869d09b21e4463d8b47194e2fd266fcca919bb106426c4ca997e61bbc1f684b107f22fd43a48c89177a28445a3878b0d021a74642c93f17e108665ee817f0412098c31a871917d2)) (q (ReplayFast.packedGroup 6 0x10c007801d003e068e243826a818718c4317800b01e2030c0d1861d11ca098c63e813f0c9a1ec43d489df0f05068e07880c303460034005841b012d141e1428283035a341a280c8c512fd106e30b8631181e27d43d841a38332098a061c0f1044a030c66883ad034609aa061c0f10186213c05d88e501820034005841f0c62141c20d8c0f0c2e19644da8501012a196c183825306ad106e006800b012e106c04c4507909e03c405d88e501860304006800b083e18c42838c0f0c2e19644da80950a02196c2ad82530a520d5c1598d248a0314042a888890bdd26d630b8631181e030c05d841f03321ec432d8551117217ba283c00d0016107c04b80990d620664100865b07f6141c159830891cb18740bc4659843e107c318862f11ca277c3c189b50cb619643d449b5801a002c0cc89b50f512396006800b083e239432d81990f6226d630b861d012d23963d886598016185c23ec8490a0d107e32586591b1211f41358cd111ca107c4f78d2d040124fe3b489df13691ca6503872888fb362432c864b1b4227bc1358cd108fa24fc3d84c47918220f4623493f93de185c30e809d083a24fc1fe8c86813f01242ad409d813e002404e4da19b12196413588e5879e23926cfc1bd0c5a29246cecbb1164121de4dc85d51b0621dc46f4d4f8f72353c0034d93824a1d5c6cb4d8d8d3e20242a64d899b120074078800f009203f432586551b1a364c00e80f1001e011c1a983089b27362400e80f1001e012407e864b0caa364c6c64a8d9416151c50484e3000d283e5078a8c9b37268c4d28945128e366647788ed11bd365e0b48a33143a2c4c2eb85d50a22365628789b89b2719646c74d91864a0dfa6c7c9f5090e135c60f845304c9363604f86170ab5362607886590c9635fc24389f50cb209941e48d891b17114c26b4d89875a107c472c84d109223926c3c54b1b0b35545d34d83928e1bdc36c42d785ae0e945438bb1156135fe1008207008a355e00e800e99d301ec043800e997b08045ed49b98ad215ac46fc62d0f72355c592479f93de24da2cac4dd0b2a33a432d43a3936e2fd20e4cbdf17de2f640e483a30f3e237c5f289b918f233746ba838b17c526e65f78bdf11be2f945f88bdf17de32f46bf89b8997b2fc43b48bf5137e2fcc6be89b9871e2f8246fc4b309ae31dc5f88cbd13721da45fa89bf17e635f424488df17c136065088b090b4126e65f884b309ae13641e18d7f08660eac1f883f3053a0a8405d823309162fcc4df8bf5112a26e265ec6310c661d7436386170f5931de26b84d90786317c66e86a30eba0eb42268d808f3f0e8c5ef8bef0f261e7c65e8c7718f233743518d7517c60e2c5f284b31b030a7414f804b039935d623b8481075932f63c98bdf197a2fc21d1cbef17be35d43d58cbd17e20e8c25784a9075a109463c83cf12810e8e5f78bdf1aea1eac65e8bf107462fcc63c848508f633741d648538ad215b463285a487472f7c6ba87ab197a2fc44b783a30c5e18cc39a88531a0631e2429c633197d0e8e5ef87ab197a2fc442983a30c6a1b8414e829f009633740e6485398f2337426c8425075a113c22689b510a60a7414f804b1aa532f66bf8be11b0232f426b4d819222360425784a9096e0eb45fa8485137e2fca6c0c4d9078610cc1d583f1053a0a843708259017608ca6bfc9111aee35f45f989bf17ea12dc26c8c1f082a113422789b7136a223410c890c9aeb2f7c3b187690eba18d41d18bf31aea2f846becd77090a11ec1d68c1f194535de26d84d70952307a6bacbf3109a237a394cb590f710e8e5fa8bdf137e2fc41d18be118f2337439484251aea0eb266ec4af19b935d623b88df872a2f8a3b3cb570f711ca64a088df1aed0e8e21684d9128212bc25488df075909563b38bea8393072421584db09b212bc25484b7075a2fd424283cf17e626fc5f886bd128107263948bf3039218cc3ae83a30f561af45f889bf17ea12dc12a86eb136e26d4446890d082e136212ac6bd17e226fc5fa84b70eba09540fb84d887471d743948bf30dbe1b8412a81c1074610bc6ba8d77875a12a426c43a397e226fc5fa84b7074535d62118be117b2136465ec4b3071e2f92657c50f0bad095614e84af095212dc1d68bf5084626fc5f886bd04020f544a041c98e522fcc6ba8d770c6a1a940e187ab0e6a35e4657819704aa07241d64caf997a32bc6bdc423075935e62548221053935de3948bf31aea1ac43d58d770846105c21783ad17e212a44df8bf509ae113422783a3053935de11c8bf1137e2fd425b84d89aeb1d8c3b4863517ea1ac44df8bf1085e250432c8201052a1362394c72909aa136c2428ca3075935ce100801f0332067c04c800d008635c226ac47b095213526b8c233075a12bc14c47298846105c1d6847b0952135a38bc17902fa04ec63140898e521c5c31a407d80fa02240074d6f941629126b6c00715d62ec44fe4ab9957218b45078b289ad7281c6b4cab5074928b6003813913fa2ec45164a41972e29026b3cd45146d35964dc8bf4984b30941d24d3b800e34ec0c94c7d827631f26b1c27f1ac3286453e4d5f800e283c506489f913e2fd26aec9ff15d5356e25f83ac9ab30e943dc8ab51aaf2ddc5ac4d55942a2bea612c007184a2ad21c2c38517c9354e1ff81cc9aa3087c131408d811a351a4d9c9b317e9) (q (ReplayFast.packedGroup 6 0x2f846dc84031b4a2f6c1288bd9013e2f9c04c871d17d218bc6378bf30c8e194437786370c62015c643888b17d620f445787db0fd224dc5f888150d3e1ebc39c8296941709445ec80990c5e191c3188c6301da36845058dbd13be26d26dec7831b4536e604c862f0c8e18c44fa87ab09b613643d78d75095e36e43c14dbb841a082c6124db993ea321a6d8c1b11b5d2c96592862c9b4b09445ec80990c8e32540768da102f204fc4fa86310c5e1ebc4da878299470d5c4248941878a0afa128c09f01321c8438e86530c8e194431b89f512821ebc1288c871b4925060af8be717ba2fa45ed809d19462fc4216894085370a6c5ef429d853a2f7a4dac9b51181368e4fa87ae8c9f26fc6cd425181321e5c39c871d17d21c845ee80db013e2f9c31b80570eca1da45f58bdf024a368c460409f8132193c323809f0132191c3278db117d609442ad4db1813218bc32786470b8227d46d84da58c6218bc3d787831b4a12a414a84af075a108c100409381262f6a6d8c8c10f3e14ec2ad4da1827605e2672c1b10d1a07a25d6c4bf12f52bf61398bde813327d404c4329808e01241944a178df6083c1254a0b81da04fc0bc49b1801636c24d4c0e101a2001a3cccb0d17062f0a25fc945128e237a170ca1715f90b761d28ce5043902660d18beb109e0262061c383097d026604c85c101862f6430e8c6301da26a446040c38c62030c5ee80991b422fa45f382dd0c6e036c1778057107a213442487c117e61f6c38782d11aee2f7a16ecbe905c21ac45ed863118be2fc40618bdd013236845f386370c5e282c6318bd9194618143cc8beb0a6e0b7445d805701b60bbc31b8631107a213442483510f822fcc3ed870f05a22f7c4d8844f12d526c64d889b70fe2241c25e830907860eb216ec6371946036c22f82ef0c5e015c5fa88bb107a213442487c117e61f6c38789bf05a2369c5ef82dd02d228d45088a6916122ef412585a112f615b42b4856b12921ee410e8bad16ad328e06d80571182321c4318beb111620f4426884917ca1f045f98887024e1f6c3878bf502d2369c51a8d9714221d4458489b90b41282e17086b10c6202646d0800b001a025c30e80ed1182321c4d4c849110e1eb4318862f0e2e1e0a25fcd751aed0e0e20a8ca286cf12bc6ba42e181862f743d8861117d221345f9870f109220f43e087db0c3a2f6406d8631013236843028beb17ce0bbc31b805705a22f7c6bb84771aea0d4460f82e106110b7608b812717ca0b743fa8387070612fc4d48347121610a418442d1824a05a45198a35143a284450d8a73161216842d2856d0ad6138427187b913722d545ad87530a1e27fc5058d97150e282400381b900820a141f1836705a136de00e8db10219236e46d8bf09b6b14443fe854a9b6713842d24db1801a025a04cc6311b422f840618bdd0c6e18c4317805717ce02645ed809d0c3a1eb43d887390d02317c5f88411102a213c5f48c871182222c5f58863107a21344248bf30f82221c38787db17ea0a5e3c18db3195636c40648179008604ec14b4db397ce2f8440a8739013a2f6c02b811702f200741aa809b008a36cc14784d69b6726fc08b8179053203246d38af5092a32e46cd4af595ea2c1c2a585c50b4136c66d38dac9b5f18b45928b77035a28140034cab8bae32ac2a54dad8a22143c6b989b91b022c526d5c20f041631926d4caf515ee28745088a7316120a142d081b11371369e2708d8d0b4a365661f8af6852f045c5f5873917ca05743b4829717ea135c43f89bf08be2e7c27088c51b1a25fc6588af6973f26fc6b98b131632287450a8b9f17762f44495897b1326366a6b9c5d51b2a175a6b8c293052a0e1a440c7ab082e108c6ba8d0b09ad1eae26d84d90902342a04cc6b10f6218740618bdd0c222fa430287ab110202645ef498d931a2fca04cc0990d6218c46d28297052a12a46b884231ae5369626b84d9082e35d2440cbd901b618bc5f5873917ce2f8445886370c62015c13681250f0605a44c78a33146a28745088a1b161220f442688490f822fcc3ed870f0b4216942b6856b09c2138c3dc8d9713722d545ad85c313fe282c5b98a091102001c16281b90081368e43188870f86365a6c4c04302b532b628786610a9526d642488868f3f1fac2ad4659870e2f9223ec9f9000d107e2708d8c8837002c006809a84a314a465640998016003404c40c393ea030c0d1c605190d030e32c88e50346107c4fa80c30c6211f420d825104ae196c4da879f1b1608d23cfc2571aed106e3cf84870cb2239420d89f504ca06646bb809c9ab72f944d4c4b91ab51e7e5f5865911ca2f640d1841b17ce27d4064841f0c6218bc02b8bdf024a368c0bf81990c9a096c5ed809d0f5636240b48783146e284c52a81eb0d3e2fc43cf8941083a26a44d7834d08b9368e243826488fb106c0d18109003a11f26d0cc0f0c2e1ec2696ca1914790ca61c185ef0652163a0d1c1a3117e068c3088617083e34b45ed86b10332196c011847c9a5b068c30b865911ca074404e848709ae34b41338453183d363e62f89409b13100c696c48709b5068e0d189f50f6219342438d8f09b53496045807f001d14de024853699a30e0c5f24c879182212444441a38cb2239406189b5034606640d08657013a027c00749b58c62303c358809c91cb03f447246598186) (ReplayFast.packedGroup 6 0x157c5f345658aca2f9a2b1c56317cd156e2ad8be6918323045f7448f891e2fca04dc1d10a7a0bbc04d461f8f0a17042c988b10a7a187a310c78502be164c29e85c10c4118963c288b10a7a164c0af86248aa315445f3407f97ce01fc5f0409197ce2f640488be082d705ac5ec417182e22f620b7c16f17b10c1e1838be083eb07d45ed408f97ce2f640478bda98f332945ec408197b202045ed408b97ce022c5f0408797c2021c5ed409381262f9a041cbe101062f6203bcbd900ee2f8204ac2ef03a2057c04a409d85de07440af853d0139025e0af81d10a7a025a15fc2ef057d301e5f68c0717e116ae2d58be88b1b17042c9858c8b1f164c2c745898b122fa22d4c5a917d116be2d78be88b0f2fa42c38bea8b4f169c5f441cb83a209b40e54113866e08dc2c98112821708dc19b815f0215043e19b859302be043a0adc5c102be09b40ad417382e62f6214fc29f17bd0a8e1518bde85430a845ef417b82f62f622f8c5f117d5142e2c9850a835308dc0d441a783a2069a0d2c23703a20692284c53d0a111b263c2891103a214f436446a797ce1a9c5f846a397da1a8c5f841c397be070c5ed485797d2215c5f9434b86962f8a243cbe3090e2f72246cbdd091a2f8a248cbdd17c612445f9448997e612245f1410397c6040c5ee40fd81fa2f72080cbe917b204045f1434986922f8a083cbe3020e2fa207ccbd901f22f8a3c1c5c1131e09b43c1415d86b21704136815c82f305e45ec417782ee2f620bec17d17b131be5f88c7917bd16c62d88be8820b2fa40828bdc8bfb2fa45ec85fd17d517e65f48bed0bf22faa2dac5b517d103d65f480f517c503be5f480ef17b103ee5f480fb17b130366068bee8c1f2f9c5ec860f17d1184e5f48bed0c262f62425c84b17dd18365f78be70c1a2fa2308cbe917de18445f6461597de2f6430a8be898bf2fc462f8bec8b7b16f45f445ad8b5a2fa22dbc5b717d11c7e5f6871f17e51cb65f9872d17b91c9e5ee8bf30e4e2fb2626cbf318de2fb2388cbe90e222fb2395cbe90e562f7238ecbe90e3a2fb23cbc79717d926164c28bf28f471e8c5f645b38b662fa2391cbe917da1c8c5f9471b97e61c6c5ee471997d21c645ee472597d22f743928bec8e6325bc3c285930e611cce4b782370f0a164c399477197ea1dc45f5475f97d61d7c5f6476197ea1d845f6477597ea1dd45ef475b97ea1d6c5f647938f262fb23cac79517d91dee3c2826d0b821dea1abc5c10f0a263c136835694571e142e08a2a8efb1e144c7826d0ef91db65ef876d17d51dce5ef877317d51dde5f58bf50eee2f7a3b7cbf50ede2f7a149c29317bd1da65f68bf50ed22f7a12acbed04aa2f7a3b1cbdf0ec62fb23aecbdf0eba2fb23d8c7b117d91ea63d48bec8f4f1e9c5f647af8f5e2fb239ac96f046e164c39a49dd97e227745fa49f397e227cc5f6489d94122c9c003818103c606c41378c4c8ef3227445187c085330a8414c86e70ef103f65ec80fd17c5376e4bf897b119237664a483a49baf24ac6eacb491ba72e945d14dd18e921e3a358c6b10d4a18d235dc6bb17b526de4ae8899136d373e2ff86b90f5d37363d787b10ebe31ba6e5c6b90d7a2f9c0368bda9b93109420c83ac985326fc4778dc7125a18e46cc862d09de30a26cec9bf133a371c4ba4a8791de23b4503c5230c5a367457549ff928e1bdc2b4874b0db1109e2138197040d0b3e4628d7b074a1d445588ab513fe281c5438b590f72146c33485d70fce00e409382ce9b8f231c4628d989b8b27a463787ac9b87231c0c286971b79370612481e11b7f29a45df8a529b7b07ac691892c9b732d3c5d442c7858e0b146a74a1994322a822dcc5b901f603bc00780790a5e1572421c84317c536de0928757050917b629385ec83ff07fc5ed4a3b969e28ea6d2c24b049203540658183184936866bd89251246103c34b8a129b2325ec4bf8949128e35ee46388c91425355e0598d5698631c746184ab98c161eb43d78711181d29ce4278051053128760be80fb18fa05ea509cab90749242e34e878e909f0a6414f867703992136426884f17e62fa43c0c70313861e323bfc325094e0e0230bcb45169228745098a7314aa09fc0e381e285b30b641d38d43070214de02180bd001d0c3e02b830e870f0c3c184802105810d5e3bf86330f010ba63df82e507020e1c05e833284e7105c6bd423984e62f7a100c29917bd027e00e810c8133027c30b861d06ae027431786050a6e02643d1883d109222ec3e0820117e210bc11c42018c5e244417486470ca60804318862f09b20d9c1fb883085d3220420b8423121635d41d687f509ae011c25382e89b1f0abc1eb435786ae026404f87a3018610ac32986470c6218bc100883107ee136250ac3a7084e3332508cbc3142a2c342d243578132027c3d180c301321c8404f86170c3a1c746db835717bd282e6c88be486af02643908bdd013e18745ec87a300ae1c745f480db0c0a2fac0928169146a28445de8a33143a2f243178c6f17e6194437786370c6224dc5fa875706ae136c26c8d8f08be35d424a84ad17e22f944df887f0a02366a1abc307183e11dc26b845106ad24de3d58c1f08ee12ac26b4273992a03b4139436789b60d9c26c488b9b5a32aa04fc9f5136a027a14bca1914b5027e4fa809f1181094620c8d74813f218c5fa8a0b13ea)))) (q (q (ReplayFast.packedGroup 6 0x2f6c03d8be080eb2f6c03a8bd8844b08945ee422b84562f7a10fcbdd043e2f7a2efc5df17d517a62f48bea827b2f9409e8bd882872f940a18bd8828b2fac0a28bd8827f2fac09f8bd882af2fac0ab8be482a32f940a88bea82772f6409d8bde829b2f940a68bde82a72f940a98bde82832f640a08bde82ab2fac0aa8bde829f2f7c0a78bea828f2f7c5f2814717b11c865f6872117b9235e5f888d717e51ad65f386b517b51ade5f886b717b51d965f68bf50eca2faa293cbeb0a4e2f9a2c5c58b17d516165f5858517d117762ee8bea8bc317845f545e38bc62faa295cbe70a562faa0a5cbeb17ca052c5ec488f97d6223c5f74c5d99a62fd244bcbeb17de225c5f2415997d62f940ac8bde82932fac5ec814917bd22565fa8be5112a2fba38acbed0e2a2f722c1cbe90b062faa3b5cbf50ed62faa3accbeb0eb22fb2113c22717b916fe2df8be8981f2fd45f88c6117d91eb63d68bec83f307e45ed46bb97ce1aec5f641f183e22f6a0fdc1fb17b5154e2a98be68d532f6c3548be68d572f6c3558bf08d4b2fb43528bda8d432fb43508be692232f9c6078bec8ab315645f345578aae2f9a35ecbf117da1af45ed46b397e21acc5f346af97da1abc5f8454f8a9e2f9a356cbed0d5a2f9a35ccbe717da1ae45f846c38f0a074429e86c28d8b07443c289110d891b063c2853d12221b02499c93317e121465f4885117e521565f1885517d1210e4218be8989331245f3498b93162fca4c4c98917e521065f1884117e530866108be0868f0d1c5f1435186a22f8a41dcbef10762fa241ccbef10722fca422cbef108a2fca45dc8bb17dd21265f7884917c520f65f7883d17c504265ee8be902122f8a07fcbdd17d203fc5ec416d82da2f6212fc25f17b90d361a68be2868b0d145f1425b84b62f721a7c34f17c50d561aa8be284af095c5ee435386a62f8a078cbe301e22f72076cbe301da2f6207bcbdd01ee2f62075cbdd01d62f62079cbe901e62f72389cbf30e262fb24fdcbef13f62fca2ecc5d917d5180e5f38bd90c062faa2ffcbed17d617fc5f345558aaa2f9a2edc5db17d517de5f48be70bee2faa61bcbef186e2f62305cbe917da182c5f3461997da2f9c30c8bd898572fb46908bee916330ac5ec460197de2f9c3008bea8bf72fbc2fd8be88c0b2fbc5f6860517d518765f78bed0c3a2f62303cbed17d6181c5ec461b97de186c5ec460997de2f643048bea8c471e140af85930b8222c4311479b8f362fb245cc8b917dd1e763ce8bec8f4b1e945f648bf917e2fba45ec8bd17dd260e4c18bf28f431e845f649a7934e2fd24eccbef13b22fd24edcbf117da276c5fa49e597e22fcc4f28bec93e32fc44f88bee93df2fbc5f889ef17d927565fa8bf113aa2fca4f3cbf113ce2fca4ebcbf513ae2fca4f5cbef13d62fca4f0cbef13c22fd24efcbef17ea277c5f649e997de2fb44f48bf293db2fcc4f68bec93eb2fb44fa8bee93c72fb44f18bf49807244460148e392de244447146c7922214f40e886c685830cdc1604115866e08dc0af85930229043611b859302be0432487cbe518ba2f62088c237066e164c0af8110914f1704458898f114d22b64c7890e8a7314f429c453b8b8214ea1acc3590b82263c45888ac91530d64458898f115131565f78c5517e5314e5fa8c5317c9218619b896f1162164c430485992de22c42c9885890bf25bc19b859310bd23a64b788e891cf244447345ef8bde2faa1c0c38117c909ae1358bdc989f2f9c6278be897f3164c5fc8bea90b70cdc2c988b110b525ae4b7896a92d325bc4c789688b2317042c848af86b217044c788ae91570d642e0898f116222aa4b6c98f12d921764b78593066e22c442e49bb93762fd2119c237046508c611b826d046108be1368237045d31ae5f28bf318d62fd2134c26917b909961328bdc84c309845ee426384c62f72133c26717b90cc61988be486670cdc199432d865a2f8a652cd1b17c50dd61ba8be486e70dcc5f2432797c60c9c5f2432f865e2f92195c32b17c50cd61ac833486f70dec5f2437986f22f921b6c36d17c90dbe1b78be486d70dac5f2430186022f82181c30317c10c161828be085b72f9416d8be085d70bbc17542e785ce2f925ffcbe117fe2f8a171c2e317c10bb61ac82ec85cb0b945f242df85be2f82263c35904da263c263490d922224320e7c26d039d07360e881cc892708dc4b78337092512ee5fa84bb17c910ce48882ef03a210ca23bc47717c50c965f2832517c511ee23d8bf292cf259c5fa496392c62fca114c22917b908b61168bde896312c45fa428f851e2f7a1b8c37117c912ae2558bf486fb0df45f2437786ee2f92253c4a717c912b62568be4852b0a545ef429185222f7a146c28d17bd13165fa8bdf098a2f9225ecbf5097a2f7a25ccbdf09722f9225bcbdf096e2fd2622cc4517e912ce5ef84b317c912be2578bde895312a45ef45eb8bd62faa62ccbe70b2631622f9c5f317d517d62fa8bea98eb2fb45fa8bd917ca31d45f544fd97d213f45f345bb8b762fa25fdcbe917d62fec5f344fb97d213ec5f345038a062f9a27fcbe909fe2f9a282c50517cd27de4b789110f0a263c45889f698b72f6462d8be498e32f646388be486230c445f0493b92762fc2103c20717b508161028bda985f30bc5f0493d927a2fc249cc93917e115862b08be68abf) (q (ReplayFast.packedGroup 6 0x34165cb8d049bf72efc54c4df991da1ffc4954df78cf614ea6fac6810d3215926f9c75d0d6137c634087b09bdf1af46774ded843e09826f5c105001d37a608b81270ace17ba6f3c0dd1aa1379615783089bc71a6434e80929bc309ac05a82649bbf0144176492991a624a26e6cbfd1b99377602382ec9b9f1cb438d86349b9b0f0c1e583089b970f241e983089b9323043f68c549b8b18cc3358bf89b4703ac07b800e9b1f0f0c1e5830c9b13065c6364d7f86160f146494d7d878e0f441844d7981f2243a6bbc32701da31ca6bac8e5062135c647689a497032d1c5a58bbf17062c245c08d2497cb169426f8be49ab714342a54d25916e207c2d04cdd97062c325d1cba3174a2f3a5fac6e704652fce0c7816897e303e46318bef801e0b6c1854bed819205ca5f5c0070f7201846da4be997622ac41d24be7856e0c425f2c5a50b4213844dc4bdf8f822f6e157898f97fa0c22353c6a70d6618d23c2c39307320e6c244877989ae136c2538c1e8b832fac3bc8be48533263c2e0878505322f7a358cbdb0d622fb24dbcbeb17e626dc5fa4be397da2fc45f58dcf17cd2f865f58bf31b9a2fb25eecbf11b962fb25eccdc917e1109e5ee8bdb084e2f824a0cbef17da37145f945b997b22fa42dc8be685df0bbc4a0425197c609445f8409997de2f8c04c8bec8c2f1e1430b4c7b97de31ec5f24c7797e233745ef41d197be2fb40e88c7717e126c65f78da317d923965f38d2517c122265f08bf31afa2f7a2f6cbdd1af22f7a2c9cbed17ba2f8c5ec88e517dd08de5f585ed17cd057e5f5888917dd027e11b815f0b26027a0e4c15f0b2607245f6453d83a2057c29e89b0910f2fd44438bee942b35fc5ed426d97b609b450a8be0927f2fd45f68bef127e2f7a427c1d1109e2f7a539c1d114e62f7a6a9cd5b17bd35465f08d8f17c51dfe5f2877f17c5282e5058be285b32f845f282d917c5321e6ba8be2988f2fbc6238be2861f0c3c5f0493797ea2f8449b8be284732f645ed823917c5030e5f18bdf01862f824dacbef17c6321c5f541a397de2f8c5f581a317d921365f7884d17c51eae5fa8bef136a2f8a194cbe317ca2fac2c98328866f2f8c3d58bf485d32f9419b82e899472fbc5f182ef1945351e5ef8d7117c90d9e5f1836717bd0e0e5ef838317c1350e5ef8d7717c101f65f3807d17b50e1e19b838717c113565f984d517bd28765ef8be9143a2f62139c27317b533a65ed8ce917c122065f18bf511022f6a3cfc79f17cd30c65f48c3117d9106e177853d03a2106a65fc15f04da17046c44ab997d22fb455c8be683fb2f6c5ef8bd903fa2f72418cbdb04da20c24b7cbf1197e2fb2484cbf512de24245f64d2797c62f946a18be098c72f646318be0992b2f6464a8bda8407080c5ed4d2197be35445ee471797b22f8438b8bde95fb2f6c57e8bd89a3b07446a94c3d97d62f6461e8be4811b2f6c5f28be117b202345ef417597b22f7c0ba8bea9a372f645f28d4717bd02265f4808917e531f65ec8c7d17bd33365ed826d1999337e5f78bf519be2faa423cbef108e2fa264dcbdf19362f6a1a1cbe306862f8225acbf5096a2fc263fcbe918fe2f9a685cd0b17e9340e6818bdc998b2fd44b78cc517d9086610c8bde9a1f2f6468e8bec986b2fd461a8be499f72fbc6938be2995332a45ed489397de224c5fa4cc797da2f6419b8cc6842f085c5f84ce197ea2fbc6878be6999f2f640e88ccf17bd32765ec8c9d17bd071e3c281c699a72fbc5f28cfb17e9322e3c2859312de3382073c78501cd315e5f78c5717c5227e44f8bea91472fac4518be491432fd44508be4911b2fbc4468bf491232fbc4488be491332fac44c8bf491372f9444d8bf4982f305c5f7496592ca2fd24aecbf312ba2fd2129c25317b9097612e8bdc834306845ee49ad935a2fd24d5c9ab17e9241e4838bf49207240c5f848fd97ea23f45f8422197ba08845ef422397ba088c5ef492f925e2fc246ec8dd17e123864708bf291ab2fc446a8bf2930326045f9428985122f7a145c28b17bd0dfe1bf8be492032fc44808bf491b32fc446c8bf28907120c5ee423584da08d20cec19d17b506565ed819517b906665ed819917b9065e5ee819717b5067e0cf8bda8337066c5ed41bf97b606fc5ef41ed83da2f6a0e0cbdb03822f7a2f3c5e717d517962f28bea8a5b14b45f3452997ce14a45f545338a662faa47fc8ff17e1257e5fa895f17e522965f58be5114a2fd24d7c9af17e925865fa896117e5130e5fa84c317bd13065fa84c117c924d649a8bf0926324c45f84417882e2f6a215cbdb08562f82214cbf108522f82211c42317b510c65f88be108622f6a0f9c1f317b510962128bf0883310645f841ef83de2f6a0fbc1f717b510be5f8842f17b512062408be2890b12145f9447f97ba11fc5f9448b97e6122c5ee425984b22f7223cc47917b930265f38c0917dd1afe5f38bf10d7e2f6a15ec2bd17c50ace5f182b317c10ae615c8be085770aec5f142b7856e2f822aec55d17cd0c261848be086170c2c5f042af97c20abc5f142b197c60ac45f042b5856a2f82210c42117c1105620a8be0983f307c5f0441d97e210745f04c6197b6322c5ec442d97e210b45f04c1997de30645fa4c1b97de2fd460d8bf2838b07145ed452f8a5e2f9a298c53117cd14d629a8bea80f32f9c03c8bd880f7) (ReplayFast.packedGroup 6 0x136422f8d03095e1d243c78b47177e2ef4730ce7912fd362e1d484791b1626aa1eac315131227c43df87bb10be3a247308e951cfa0f5473a862f13121eec4f8821711d2120c26d43d59d2e18c438c8e9907aa24e274cc42517b211e44ec4e978c6a192c73a89389cfb27c44988e7c9d2b39843dd89f1085e1aac35b86350e320f5473e89389d23114c74843d591d20f541d483a7090609942698e91898e088a730c7bb0f7e27c447e888d1cc23a4c31a8e910e3210bc49c88e907aa120c13286eb0dce308a749c6330cd63a4a748ce61111a27c47484e6191fa1eec4f886470c96193449c842517b2398423c845b04c93a4e6118d6508aa25aa748c6c31d1f18344604e8d8abe355c2df4e89862a3a22745c4c709a53a264f88e75190a39f64818e7b9a06136a4ecc6350e3208a44d5c26704ca00940d34315931227c4383838b13560c543df87bb10be18544ec88c11386223c3f487eb0e8a39ec3c5868119e232141e488e90d3639da73dc9f1131211b45a38bbf177a25fc4618e7b1ceb0e242164e69830606144684315871626244f883150c36230441487c10fa60d6e1c48e82862b211c07289ab07162624236870713e21a6c73e8b4716962efc5c18a6915322c2458c824b049e16842d281850daa138405683891d060a943e9834110be0d6c1ae8315105620a446086091d0e1ce43a28e751cd13a1e6d685d69d0710b44f88309062237741d583a707ea3a0624984d29cfb27c43c88e831386230461b8e7d096e31bc2278e809d0b00740894e8393e21e443c489c30e7231743a38c77096e31bc26c8bd9089e113464f88ff199d3a065ec84d89cff2d1c5a58bbf17062c2457d854b0a22143c5f24e7d8f221e244e187391cd312dc1d149af828a14e2482cbaf120926ae1c5898908da1c1c4f8842f09b613642248493074e0f3c73d884701ca1ccc4d5447d975e11f24d5c9f1085e13646778939042e1a0435b88ad0c6a12dc4d789ad1356230461b8b47177e29a4584824b1cd2168273dc7bf0f76217c49c86150fd2230273cc8c3127139de27d855a9ceb1d1c3a18cff8b0218b467f8b009ce722b425b4e71997a06a4737c205003e32f2736c7590c69397e092806d02d20b4451a8627177e2c245f2498993e2315472f898909b539962548e6499c70e946718ace9313262423d84851272240c1d64e6b8916136a734c56704121bb2731c61b00e2398a26ac4db18ee135424283ac9ccf24e464288d70d85399625783ac9cbb156c72e85629cc71a6c61b8609168e2d445df8add1612296c5f281b103d139864f8888711fa342c4d94e5f97b211ec4f8842d13f6135c1c484a69cbb008c2854e5b909631543ed869b0f122d1c5a58bbf17062c2458c8caf17c939663a484a302460a0a49ac93518be1c4c4b1898c9c9f0ee40f54e1597b224e2709c9fb0e0634ba6f2c7030e0e0422134c8a10e0609a41c58e4e84d309a445087050e061bbc7098e1507360e6424788410f822ff472a837f094e12b42668de49cab0d1c1928e4c9c5b1b8c2f7437385b60c941b98c1f06120abc15983ad1c5a1f0270ac6ef11421c0c382826913d6384e70a8e5513f60e5441c8c5517fa224470980b719a1395e1e987d7058139561cd8399091603c41938c73091e210415787c117fa0dfc728c4a71ca138563c28e149bcb37941d64e538be617bc371858e9ca312b41d64e159c2a27ea722cc450cb138561ca883918aa2ff44488c0399a21964228833284d3228438287030dde39141cc83950716385424589eb18aa21145fe8891012e134c1c08c1f085a116422b898d180609a40878d57004e0c2a70ac48b01663852722c8a10e063914727c39313f5391645087031c8a0e6c4fd4e478dd608d2722c8a10e061c143778e451c8e39242488e4f056238540074e4f9c921244639832506da393660f83089c97007c6a84e4981e2040c0074e4780120b6c0218153009e055c3a38623091e392470b877f1c8d39264318c2118a610b421589c918b2242c4078e09969a382445b4345864a0d14723cc1f06193916450870313f5390e4778a1297eb0a845fa82009aaf010c6ab4e41870e1f5c1844e3f81660dfa56ccadb15b138f660f84ad09a538ee1028c6d0c9a06a271cc65d053138de4ce8971124d38d603681689c672d440648e3195ba28f40b44e2f8356362229bc3810a6e1962716c7e91926388e022840091431bbc70887070b6a34bc42a884307360e4c3e084871c4622847168c1f085a129c4fb84d69c5b1f04715cbfd090e0c24713c2af1c4e0eb4714c4a709a1389e25684d09c4b23a449e4e238f8238865fe877f183e38761848e178efe0abc1a383ad095a0e022dac399072a0e2c4238c0d107622445fe8e1b1c2e16d407981051182003c70e838719260ea40218e1f8666334270ec4cd0842196416080430615386e24184791c33307c1c34e179c26385404b83810666115c1334097894e12b460f83ad19260c2415a88e519d2010c04b4e158176099a709c65919a2129c2568333183e340c1d680c106120f441344e119096383e1cc88569c1b04942ea4e0b8fda0baa704cb4f1709381e21288d913ce33ba638c87318e1297610e8a5d171138163e4897e93b3276460688871181380e2af85630c92142a700c5670b4116ae2d5855e9bff251c4bd4bf181da2fc26fec7770be1))) (q (ReplayFast.packedGroup 6 0x39d44c4846d0e0e0bc45f189f11182186c304869b186e2f5c0388e7f10020bec7314be38e0e31ec44a88970f86270c3a4878d168e2d445df8add14d22c245de8a21049e092c2d085a512fe060c0c08185041a082c2b588d117122e445d78b4316a627e45578ae70f72001c1d284f70a220b340d680610262010252ec70718f6225444b87c3181a270c3a2878d168e2efc5348b09177a093c12585a112f625fc0c181850daa02b44a48a5d11a12f7618a839517af27c421684d909b6129c2568c45075a37341e782171d812b5630685fb0d3601b43a3812502d2063c3c44a9b911e230250dcad509490b466818d1305a2386a178c2f114352a662178eab09b6287e2568d0294370c544f88e7501ca274e423861505eb224446042f1862a27c406c80dd108e224446085b10b69075e2598eaa83a30c544c489f11bde211c73a81d101ca075a0e8c9f113120c546f78847096631bc26c842d17b210bc22582f5117607420ebc9f1062a39d44c481d7085e1af426c84db094e12b424983cd079e32f466682c98cfa24ea0ebc9f1062a39d44c481d7085a0b2475484d918f60de4168c7d306110b26164805700da30ac61742c988da37bc423870f12fa0494178824b0416083412781850302060c0b48a3514662efc5e58a991612286c2d085a50ad60b244608c2b09c20b4475e8511172e2a447398341054a0aac1848a7f05862ebc4fc8ebb000d0b2651a8bbf1612169426e8a3317962c4c63d88950f861d5c16442f194d229b45df8b83146a2c340b485a509ba2f720ebc31513e2075c08b82f1024a25f6302889711810bc64f883151cea26246f788470c3a05e40bd801d0226106c7618be283af27c418a8e75131237bc423870f03ae299c5368bcb17062c4c58683950c3a0bc463d8895112e1f0c3e887571d860b2417bc4df0b490bc64f882f083af27c418a81d7182e0bc217ac4d907020e1420c804d05d5075e4f883151cea26242368def108e1c3c12781850f821f0c3e882f1112a225c3ab81d705922b7458e42f1872a3aa2164c863112e22ec2eb8e870a1a1ae42ad41d7931227c418a8def108e39d4387846d049e0614164897d0b4a1f043e1824b153628841a0839505ea0bc417b861d1d52218c44b8ec31b5a32ac34581d7008236aa4bec9f113120c546f787c10f8639d4423870f160e2f2c58983950c3a3aa44318895112e1d5c7438ec2859327c418a8e75131211b46f788470e1e092c107820b041a093c0c2818103060c4c1648b9715222f5c73987b5104620942d08b11161a2b745c18a7d178625f44bd88d113a62e245d789f9155e2c7c00383a50c5a06b4250875505090b265008ab31646001c1d2862d006606b402f82c907b210141758e7b0702225444b84a10eaa1474142804114f22e0c50f4e7b892a31143aa88f5050a0fac53b8ba5158539d675584a7095a2f6473d4e738e1e092c106820b064537be3df87bb1122217c30888c086b71094685431586b6211c60683150c2239d41c489f111821fa43f689391b960e1a284c6b90d5e317c38887ad0eba1b8c0ae85bf0016142247fc5bf04c600b4284435b86b60c544c489f1085e23fc7398c6f09b212a424983cf1bdd39ce21789f11d4523fe18a86bd085e26244f888ff1d563abc26d8449098e120c1fb83f91d4123fe18a86bd131227c421784db09b2112424983a7079a0f3c2638ccd11fe24ea1adcebf1d120d6c1c48e8283a327c46378c7713122304414885f0f761f3c73984c903a21ebc67887690ec622b2739cc7709b224e410b8e729d0726244f8842d1a86230426c8c77105212a41d6885f07961eec741435b9d7e3a2418a898913e20e2c1ad8ec31d923b1c754882910be1eec3e98e829d9305f40bd80b3022600240ae4ec788363a140bc8ec580860572761c98913e21ae475487b10f5e20a436d885f0e6a1eec3e8862f1cf90d6e18a8e89071627c4754815f0fa60c544c489f11d52223c1ad4ec189b224e41fc88ac97c727c435c8be31d5217940af87d10ab53afe18a838b0c393af65ab8a0115661ee400383a5059a144475dc1ad00813ae63ae87ac9d6f1ec43d787210e2a3ad63b186349d130c541c5861d1d113ace7588c5f0e2a1d643d64eb18f621ebc39087150ebe18d2757ceab0962342c6818ead884a136a755c4d909ae10646814c898ad215b46444e89862a26244f888c11052217c3dd87cf1d561abc62f87151d121eb445787589d571ec43d78cf10db61c8433a86349d5318744604bdd80ae2f740368c2b0ac93a9e320801b03251b4636a86d104fd0c5673a83149d4b2adc1d24e7d8ab61594024853a9cf304fc0a2800f1b4605f4730c01f04c10f566af8b04862b398418a83d5108e39e44f88e7d120239ea73ec9f1115a0fe426c4e61862a27c473e8e610d02321273ec9f11cf9398618a89f11cc23a8e26d8c771a0539864c489c307aa211c38189f10e921e2c5a38bbf09b62ef422f8e609d4324ec65e81991d353a7e111829c9d3b073c6364e998db61b9c1324e79931227c43178e791d3210bc6778c850f9e19f4474819719793a6e3e788e89d3339e44c48c8b0c5e27c46c58bd909b613646818e9787f2321274ac42511d139e64c48c8b0c5e27c43558e791d13362c5ec8e7d89b613642418d0a9cf326244e1866f0d561a04645862f0e0627c46c58bd909b6) (q (ReplayFast.packedGroup 6 0x29f45a38bbf177a1f6c69780d7019a34ec036806b00b205843008c1f1cf6001c3a384350956281421d8b77093a2ad41d288c912ea249c6c1c94311d626ca69dc1e919ca07ac0d781ad000e27e44fe8baf176228fc5ca88fb124e2324463819296e733d40c789fb139a384c34e8791168a2f2c5e48b5115ba28f452d8a7d168e2efc5de8b09107a21243e08d2f0e9234ec45d8d830b4216944418123094636b2441c4030fb639ec03581e919ca07ac0b481ad00361904092811904f2001c30089fd09c231945d88d9b0ade2dcc4414d83880639cc6c18e7b02c2128c21d4d3b99ea100c0c789fb139a384c603869d0f222d4456e8a3d14b62d1c5df8bbd1a5e33ec62b81231b0605a267ac18f13f627347098c070d3a1e445a88add147a34bc67a80db1002136c26c8123190e05a41fa830f80d60c3a67ac18f13f634bc41e88490f82301c7098cf5139a1a743c88b5115ba28f424384d3092a34ec6228d0b0956048c71a816900ae01ac741c2af062138d609189cd0d3a1e445a88add14fa2d1c5df8bbd019210ec3a38601071e0abc1888c730a7a0cd221dc43b050534ee603848709a612540c789fb1a5e20f442487c11c2633d445d89cd0d3a1e445a88add147a296c53e8b47177e2ef45848e830b4a34ec0918dad9c6a36b269dcdef094e12b40358411075a05a40f583af023a046400d86411a753a0e3a4869d139a39cc6f7812308763962739c06b0822360a67ac9cd0d3a1e445a88add147a29f45a38bbf177a2c2467d87ab0246128c72c874919e9301e41e88490f8234bc4fd818f137a27d44f088b9117e384c34e87490aa62d1c5a88b4b169a2efc56e8b83169e2c245de8a7d14b628f458c8afb1752301c20184cd1d06036c2d085a50ace13747398123094639640b48285041a083c02b806d035e06c46bd855f12ea249c28685291322175a739ce7b00d639cc0b44e838e921a7474181230946396421d85a102d202b436a806b00ca141c21a8c1e9d07100c73d806b1b0616840b485671ce7045c0928e729cf7307c5fe877e9b0707a40f581af035a2b32603c749137a301c09184a31cb233d667a80db087533d62d2816909ba015c036806b061e1fcc2af443b850a06b40d780d7019a001c5028b77156a33d421d83a50a0e232436b8974980f1a746f7806b1b06036c2d081690ace045c0928c070bdd360e6f784110d3a01ac0f481ad035e07ac4de8acd02d204943288d829ce719643f985ee959b035c066800713f228145d78b77147e2b3455a8ddb0772064c23788c7087a25d26f7cbfd1c39360e243869d09a2129c25683ad17b601ac20881eb02fe0744603c50d0a52262640a854a8ca30d34724815705ce33420e8c26104d6322c370877d17f1063e4f8898903a220f442487c1031e10bc6f7418f83a227c447b818f1b06074441e88490f821f6c697898913e239cc754861d10c6223c3f48887026a1d5c2518def080610942168bd904a239ec26b870f08a23a0406480ed01f2003c0198e830ca21a047448b11160e2c2456e8bcb177e29f452d8b1315ee0a141418c07036236ac0c28c69101a3a1a328c7b119e219444744e898b4216942b5856d09c2138c6a74e838d7201e46244e8182fa31cc0108ca29ce7063c6c181d1131227c47398403085a2f6421a8e7b1c2620f442487c10fb634bc74087ab136a270c25187490aa621fc09a8b4716a22d2c5a28bbf15ba2e0c5e58b0914fa2c645e482850baa175c4d281af035a06c42b588f9172a2e6c5d88b4316aa27f457887b9135236cc2914e818c361824731869b00e204d43a38c371a222d4430b8add035a296c4d481eb140a060c6b54e7b84a22f6421689f101fa3aac229845104c231cc0158ca29ce7074441e88490f8226244f88def9206136a47bc36704a231ba0c7cd8311ee27c40e8818f06cd240e64384811206321449c864b11d137662438c6e831f360c0c788f7871e10b22a9c7491099063e6c181d1107a21243e087db1a5e26244f8818f1b9a1c3c06d85530f5623043f48c8512721abc74d83a9074e12047454553824630ac302806d02d228d451c8bbf17062c2452b8a79166e16842d28be50ad6138426f81b10ea61a2c28787b91b2e0f6c3348b5910fe23dc5bb8b98831f360c0e8883d10921f044c489f1031e1fa43f68c851272192c1c78dcb1d35063e4f881d11b06048c41e88490f8234bc4c488c11bb2036c0c784db09b2321c1fa83f90fea154c6424dad8c021d1c70981231a5e270c43f884d168e2d445a28bbf15ba2f2c5848a7d147a2f242d08e5902d2268c36a8c0900ca2524283418f907a21243e0806d1b5a05a43a4818f109937664f881d11b9b121c26d4dad91fa321449c8e930c961b0a6c1c1d113e22a626a4c32507092f8e2698bdd8696321c1728380953320045ec825113a7129c26b480189b613642568c86862b165c6c18c6485e306bc0d681b1000e27f45028bb116ee2e5455a8dd9192107464c489f1062a07441788801085e2a642368a5d17ae2f744e984db09b211245f183ad0d7e0f3c6774be38e0e129c62283ad13861d241d7878d168e2efc5348b09177a093c2d2897f0c82006c0c884e11a912f5e25984d894bb0eac1d384ad1d01200617881d1062a26244f88bdd1cea11b440084b3028e297463784d9070a112c5ec480193e20c545ee89d303a2) (ReplayFast.packedGroup 6 0x252468041a3917e22e46978553168e2efc5848e13023e20f442487c10fb627ec71081a3019203c472486510b4a00cc26e8e8900fa14c42af41a3890e068c26684ad094e0eb40e8c19704d6098464586e11061068e24384d104e61dfc19282e70fe60e14651800b032a056c0e8411f907a21243e081a3023e278425b888d0e821da426b8d65120e321a3a0cd2f0346047c4f084b71542036c41e88490f8222343ed89fb031e384c4e6869d0f222d1c5a88bbf15ba2c245de8a3d0e8216842b387ef02d2315c036806500b2302430080070ad615a45008a09172e2d0c5d98b5b0f721404462846512b625d23f7c117024e1ddc6b287ef0be92a8624384d68e8320f442487c1023e22340d184b713c22dca08fc1a3023e27d4061838f0e8128366ed846508d60e923a0c9f5107a21243e08c7b09662dca0dacc7304c2087c19a411f834606d408f806b0185047e0da818f13f626fc34e8d2f1c261e445a28bcb17922d4456e8a3d168e2efc58481a31542036c2d085a502d202a4506836106ca049c08f89b50c02369c26f8d9b0e761d046324a0d831e1a746978e130f222d1c5df8b0901b616845a88add147a05a405481170b4a13745a68b4f1752296c0d1883d10921f044fd8c7b096638841c28659082210ec1a3834d064e0b9c0f481eb001e00e40bf8181030a00c4003809d141a13dc56d8ae89543121c06184d711070e3c25941b5831e27ec4df869d1a5e384c3c88b4b17062c645a88add14b62d1c5df8b09034620f442487c1117222fc0da805700da01ac710888301b6169426e855f0a1a14a43a2812710fe175a441c4871106100c2668c1f04422a841a98e4905c60c2a550c26104ce05fc645865303ca18d40d586db1d3d220e24384d119260c442548bfe836b26fc34e8791168a2f2c5e48b5115ba28f45a38bbf1612220c55080db03692a864df87db0b4216940b4856706c20d9408b81270be217bc39c8529134626946d384df11de12fa0dac487137e1a743c88b4d169e2ea45a88add14b61f6c0648aa1080607a40f5817f036a098421d8221183d2a860648487137e1a743c88b5115ba2a842688495095212bc1d68acd071e0abc1848c7305861fcc189833506d202f4062887f0bdd2b3624384d1095212bc1d683af019a035c06487db022e049c08f800713f228045d78b97147e2c045668411055e0c2463987f3066a03142f74acd819a035c24389bf0d3a1e445a88add14b62d1c5df8b0903d207ac0da8ea703261ed42cd86290b01220e4df869d0f222d345a78ba916a22b7451e8b47177e2c243ed84b31106036c2d081690ace045c05483850cb20c9c5fe82e70fe6104421d800f0bde00442b581211a9d220e2598bdd137e1a743c88b4d169e2ea45a88add147a296c5a38bbf16121f6c26884031cf607a40f581ab02fe10ec0da85a102d2159c08b83850cb20a841a687f31d3209ac2f78c8b145506d60bf89bf0d3a1e445a38bbf177a2cf406480d7038e098413582230e6218dc0da84bf12ea23240c98a3f175e2d4c58f87b90c5a15bc39d86d8836b26fc0db81b5159910ee4058c50834720f442487c10fb634bc4fd818f180e10ec0d1870f01b6220c67087ab1856181472f8125082233d2441c18f13f626fc603843b19c234bc0d180db0e1e20f442487c10fb6220c2018d810246128c5f18169136a311c51a8a3914661d5c43f8bbf17062f2c5848bd114ae29e458985a10b4a26946728db70bae15a426e8be5035a156c54386810c8207aa6c0cce119f625f4615812519eb05a451a8a39177e2e0c5848a5719ca2f92670cc5700da30aa441c8830946048c0c789fb137e34bc0d180db0e1e10ec6038169146a28e45df8b8316122ef45e885a117c626d43ab887f0ad615a44d28dc712fe117c26d4be3824605a451a8bbf1612169461586051b4e137c43f8d929107301c41e88490f8231ec5f18495031e27ec4df8d2f0346036c387843b0fb633ec6f7897d185601ac20881250eae1a7c40a8da702d2370c6d48d97146a152c2e18d808347301c24384d7034624dc1c78c448347301c21d8dcd090e135c1f6883d10921f043ed8d2f13f6063c4df888301920d4c1a68e4919c2131c1d4843303460b8c185809900fe362c3778e5e99c3100c67d8c7b1cf625f41738c2b00d60494668869f102a05a40278a390fea2e0c4758ba71255220e1f684871106131c1d4845308a210cc133826118e61c8415881a691070fb42438c7b1cf6129c21983c7078a09841358c7301821c5411a443b980e20f442487c11a5e27ec0c78e13139a1a743c88b47177e2c2467a843b01b616842d28883180e20f442487c1111a24dc1c78c4516e72f7426b488381b6273434e8791168a2f2c5e48b5115ba28f452d8a7d168e2efc53487491106048c2518e5902d20a14056820d00ca01640d781d3000e093c502846b1ad5220e67d8c7b110510ee67a8403031e27ec4e68e13180e1a743c88b4d169e2ea45a88add147a296c53e8b47177e2ef4584883d10921f043ed8d2f16e61eac446843b0b4216946d6806d00d6019402c860119c2302460f8e7b000e1d1c2b58569086a28045028507172e2ddc24e8bb3156a256c1d288c912e936b60f581690036046469d443b907a21243e08b73111a301c3d58cf50806063c4fd89cd1c261a743c88b4d169e2ea45a88add14b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef453e8a5b1752039c08f8403099e168c1cf843b120e015c02f806702f605f44b489d381da227607c8145001d0e7e02d89e1117e27d43a4818f0d3a26f4709878b16a22b7453e8a5b023e133c2d1883d10921f041cf805702fa0d4c07680f906160b8c00745a3880603f40be817900ae045c0f5817f04d60984370820901760a0c631823509460c94740411f831e27ec697883d10921f0402d89f513c222e445f8e1301ce26f43a4869d0f162d345a78ba916a22b7452d8a7d168e2efc5de8b3d16121f6c08f889d082210ec483805700e2017c03389690a52157c2b184dd0c92168c3628567131319ac2f549698b4215b42b58d4e920f33940f581e9030a06bc25f8a0d12ea25ec55a846504762ddc6bd8b590db215bc3dc489d831e34bc41e88490f821f6c02d89f5117e384c4f08749137a1a743c58b47177e2c245a88add14fa296c4fd88b901ce047c1cf805710f30c441a9817c873f20f442487c1117238840c789fb1a5e016c4fa89e1117e384c07389bd0e921a743c58b5115ba296c5a38bbf177a29a41cf812f025222745a18ab710f10e7e4f089bd13ea384c3a4818f0d3a1e2c5a88add14b629f45a38bbf177a016c4fd83db141a2abc5d78aa3073d220e0bd817901da318a08fc69d090e03f4268817902fa125408b805705060a1410481b104c239e40bf8be503d6104404840e7937a1d2434e878b169a2d3c5d48b4b17062bec58c8b5115ba296c53e8b47177e2cf43ed80c901ce100c0bc817d022e015c30b8ce503d6071c14184a31c42243c0a5843b18f221dc40a84df18d1039e3a4869d0f162d345a78ba9168a2f2c5e48b5115ba296c53e8b47177e2ef43ed80e7023e104421d888300be26a45028a0916ee2d0c55a8b5b141a1ee447884a1128a2682441cce503d606142a9c2411759047e3a4869d0f162d4456e8a7d14b6039c0648b47177e2ef471084a30aa6015c0bb83111926045c5ff8285050610d40d781b1023d154e25187490d3a1e2c5a88add14b62d1c5df8bbd0aa604bc4d48a0516ee2ad443cca0d0812194e0d781e88aa71a743c58b5115ba296c53e8b47177e2ef430b828307b606c4106811f841e08f46bd897e81cf032434e848709a205e40be8495022e015c02182830412039c133826103d6007c3298411001e069c05e82af18e5016e08f805b0e62154c4f0473186ce09cc23b86518952135a2a9c18f13f626fc02d811f107a21243e08d2f13ea22e445f8e130ca2036c43c855300ae1cc4037888304e61334267838f064a1dfc1c282e70fe605342af800f005200bc63948838e62220c265838f17b9220e44184d08e6310ac1888c9306a22ffc25484d08aa705a408b8731071e12cc5ee83850aa61342398c42b0e6121e670989fb137e20f442487c11a5e28d451c8bbf17062c245a585a1109a1e442b387390e8a1a6429485ea8e633884398835110630abc3f7ce6509a11cc618483110fe6378c3c88b4716a22efc56e8b09147a16846f481688ca3121c3288353069a39240df873104e6133411085ed08ba1b944b4473189a212a425783ad032e0f5c65e864b11c519463288273099a08841338261191606640f786350db60a72328c4d1095212bc1d6819704d6098464586e1051618d43238cbc8c430654130405b823e016c4f088808aa70c9413945478f1a1e443a386990c01016e08f805b13ea01cc1c781a38856136c26c8351190e0fd41844073900209cc23b89d280b7063c4fd89bf023e34bc70987490aa62d1c5a88b45177e2b745e58b0914fa28f45e481a30a8e036c2d085a500b6048c2518e5902d20a14105820f071e015c00a8035000e10ac61789f914022ebc5cb8a23160201cc310865080b7384c6978553168e2efc584811f0346151c06d85a50b422d345a78ba9031e27ec4df883d10921f0463d8731002a2304710805b00de180460485690ad6001c17c82fd13f230a45d7892515be23143a0c8c709ed1cc64248c7b1a5e154c5a38bbf1612384c08f8b5115ba28f40d1854701b616842d28b4517962f245a58b8315f61d240c789fb137e20f43e087db02d2049408e811911821804710869909c6138440a80070a9627f45048bb116862bac5ad85250f7223bc4a2881f1339151e24384db09ae10ac139838f094d068e6978553169a2d3c5d48b4517962f245a58b8315f62d4456e8a3d14fa2d1c5df8b090e92384c0c789fb137e047c41e88490f821f6c45c88bf0346036c2d085a509ba151c2158e210246128c72c8169050a082c1078057002a00d40038c9314021fcc5cb855f16023a24328c4df09c2160443c8d9a8a8f13742b380db137e151c02b805b00de37d42af85290ada15a42b582f905fa30a4495454782d2045c09285ef0a1a14a434c8988834722fc45c8d2f0aa62d145e58bc916962e0c57d8b1916a22b7451e8a7d168e2efc5958b090e92384c08f883d10921f044fd818f090e068c09184a31cb20a1410481ab0a8e16940b484dd071e015c2158c6d1926081418881990fe60d4c2af826719161b022a3c20909461d2406480cd04c2099c0cc87310d961b7436d86510bd6151c3f9852900ae01bc347c42b1925194604284a302461d244df887f1c1a175c4d189a50b2e15ac33389491b8e322434786448a8f26fc3ed85eb0a1a14a434c854709be13846cd88790f7236645ab89a1172e) (q (ReplayFast.packedGroup 6 0x17c433980490efa14e431886cb0db61b9c04589170a6e0c1416884d0922f26f424a84cb04ca26ac0bf83af03c607ac0d785ad129225146a045ad92ea245c4d042ad8f7e1eec42f409593c227d43a4818f0d3a22e44f589bd01ce211c606883b0fb6025423680d90e0e1e2c5a38b51168a2efc56e8bcb14d22ef45638b310496093c4bf897b0416083c0c08185118a251425f8dc70f7206c45ac8b5b0cd22ddc5a18ab5141228340038409094200fc1f54095937a02541c58395020b2ff470d8c93061635fc2668c1f05820e04082802b05590276294855f0ac616a427d85eb0cd61b1204ac7db0e921a7402b8095024a1e3c5a38b51114216d45df8add0e561c645de8a3d0c6a05a432e833d012f25fc4bd88c5118e12fa04ac097013a14a40e38d570086025400584ff003e156c4d4872b0b5a1c644c4863493533a3413582630b06154e23c8234838f17bc2f985a90b06156c335877c812f071c29e838b17fa154c70d809709a214dc1c08c1f003e115c6ab82608aa72ff460141c78116239429480f30b0e17bc2f580bb038e1cac2db87190c6a19ac2ad41c784ce16fc131848309f6069a073c05b01ce071c39888bf047308e408f41c780b6039c41e8d2f13f6063c2a988bb117e187430d86090186384c4e6869d102a01c420889a90f222d1c5a88b4b169a39fc5df8add17062d3c0688b3d177a296c57d8ba903d207ac2a5854d125632b40e382410a263194475897b13fe250c25b89b293530d9c061848701fa2a8425984a9095e10cc1e283c70369154e02d80e7107a34bc4fd818f05f2047c44e89a90aa602642d187ab8eba3ad22d1c7ad0f5e2b3439a455380b6039c08f889d1a5e20f442485a31352063c34f89fb05f21c3c3e087db139a1e442a987aa8b471f040af85a29353063c02d80e7023e227434f89fb1a5e20f417c870f10921f043ed89bd13ea278445c85a30aa61e4208fc17b023e05f22a9c1a308222d345a78ba908762d2c5c18afb16a22b7452d8b47177e2ef402b81e903d6061444e8815195a154c73f489d80f231e463e800f01da05e22d1c149060e05e407c800f0a6a394a17cc48701fa05f40bc814718fa008400f8c73036a0ab622b826083471c5c441811f81f231f2073c05b1a5e27ec0c780e7055a220403989bf0946068c08f861d0c36182470987490d32205443f81350f0e2d2c5a28b4d17062f2c5a78b1915f62f245d485d70baa26944d1850f0a2615b42b488f1129231946bd854d05f224b2228c307192a05ec44e817c86ab03e4007430781da04fc0bc411f93f634bc424805b055a047c38781a301ce01cc44084a3031e26fc41e87c10fb623044da8c4710c61d5c18385a3102a11440bd817d01920d5407684db02ba100c1398033086a3a245868b8317a22e9c5e189a5134623bc4788947141a35ec55b892d16861a4c426cb270c5911460c781a300b60ab407388c1110201cc424811f136a311c18385a3102a04d43ab8863094634bc4fd80570102325404c80a101da05e405e845104e611dc74044518e1e22044df84db09b2117c643848107ee06a465e86810d6232ac365850f0a2631942a68af708a22be22d1c08f0d763122183c75713f634bc38789bf107a21243e087db0b4621340bd817d168e032407680f9177e057462c8b0900663a220d1c2ad01ce068a156c05b107a21243e087db1a5e27ec0c783071176187430d86091c26273434e879116a22d2c5a68add17062d3c5478a5b15f62ea45588411102a01c421d8e630a961534495892d03d6005c286851311d623243fa82c305fe0ab453f8a83175e2d0c4fc8a4513523a9a558c18f13f6016c183861d1c26182430d88bb01ce20f442487c10fb634bc7108371126d21e6464897e86e304d44e6869d0f222d145e58bc916962e0c58c8b5115ba29f45a38bbf16561d1c43f84a30baa175c4d289a310f20a14141856d0ad215ac287851307d225246598c651b8e1914644430781ce1eac02d818f13f634bc41e88490f82039c183837116e61f6c67d84a3179e135c22f835515612f3e1f684330752131a5b9c9fb1a5e20f402d80e7060e0dc40c788490f821f6c26d84d91002117c1aa8495156305f45588178959b18cc3634ab1822e010c02b870f082223044da8c4710c61d5c0ae88790142106c04c8e5d0d0224443658a2303d233940f58aaf835a319a511c9bf14a62954228cbbf174a2ef45e7839f92fe14044638d9a86e3121c07e84db09ae05e4740845106e202f419a430781ce016c41e88490f8223043f6839f183e11dc44184d708a20c1c0be835306150c1e183816b18e521e63878757137e1a743c38b4716a22d2c5a28bbf15ba2e0c5e58b09177a29f458c8bc905060a142ea85d7134a083c0d781ad036215ac6e38a0d12fe2ac411e8bb11d122bac291439f86120d4426d40e780b620f442487c11a5e063c4de89f513c222e445f8e130e92039c1cf85a302f605f407680f9001e243c0a2804d009e128c43f87f50f1a23ac60245a380ae020464a808f0f1a03b434c8815169605e45c18117121e04fc58c8afb10fe39fc2ea85970a990e7e2158c6110f1047e24380fd02fa05e46308081192a02f405d8c7304c20f4415f40e793c227d43a48e13117e22e44de805b107a21243e087db1a5e27ec0c7869d0f162d1c5a88b4d177e2b745a78b09167a) (ReplayFast.packedGroup 6 0x39c04a88471122063c42587db18d211b417989f51d51205e3d687b10cd61b1c2a0c6310f050bce4df869d0e921c1c3c58b4716a22d145a68bbf15ba2f2c5a78bbd14b62b1c5988ba912fe25ec46288c7128e251425f8d990f7206c45a98b590cd22ebc5bb8b69156a283420484a119ca24ac1f582f30a82205a634c0ff122e05f40bc813d121e318c00f826b04c21c6411a83a90756129c21984d098b3211463d88c098af03743828749138e1e345a38bbf161216842d28b4517962cc45a88add147a2ef4534846d0a02092c127897f12f6082c1078641003623244a282d11b3234dc39b8cf902d206e401b8668988f0e2c0734459988a27e44d98659017a11641994c2987162242610cbfd0612324c1c382b50a6d306626c83a31366105c604c67512191df621584db0892117c06e8a1f095a124c1d783cd0efa05a402b8c07840e31b46c7867105b6073a589ca1f04e6129c23c84d6956f12b42538273075a121426d41c7988a27e426b84d9089609ca04bc9bf18621c9432e846d012d0256073809513c22adc460410f9b6a2f9204ac10f1626039c04a8c0718aa071c460882910be22bc3e9839508560de6184837909b1071e0c78c0718aa26fc08787571626039c06e8125012a27d41c587030f1a2d1c5a88b4b177e2b745c18b09147a2c642d2816909ba0e540e384df09c20174743887d1d11301e58980e7012a1eec15689eb1b920e545f14c0593c23062589c0e707162c4a5ffc92d08be100c26d4be388560c241c383cb09b52c4e6068847021e049404a80e7031e224446089f513c21d245898699148a2d4456e8a7d147a2f761ca842b17fa0c246498387056a0f2c02b8d7d0a6e05a424a80c901b20a0c104826096270e54215809317fa324a087c10f16252bfe5d78afe96e7112c199477d8e1e26fc51a8a39177e2e0c5348b09177a2cdc125824f0b4a25fc105820f0c82006c6e38cf91a6e145c344875504db06e433442038d321e42087c0e70716043c04a80e7031e225c46089f513d61a645228b47177e2c2413680dd0e060ab42d08567072a10ac03d877d0bd617bc0a88ce9001e0c44649802b1a26080c74e477d8a7219cc33d866d0be239bc299c151001d01ee03d82db192509b60c78897118227d4087809501ce211c606839508562ff41848c93070e0f44674858702a217bc2f885330efa09b4593c6310d81043e0878b1393c2224a558c5271219043e073810f0716225a087c0e70716043a4d4cd37037233e2087c0e7021e037404a88c1137a27d44f587490e061e345a38bbf1612169426e8395038f10ac0498311192615943e982db1a261aa40e78c6d07a200ac160410f812a039c42388c10a5227d40e3838b021d0b3e2af858700f9043e0ab8151001e01f427f855e812b039c4d48ab71352218c55880e7021e037404a818f059e01b434f8b27024a1d5c0b48a35146628dc5df8bcb174a2c245898af91c1a175c6da856d0ad2143c2898be518ca1bbc6c687ad0f62364c33586370d8d0b3e0738395059d2d6e476892a91cf1ee42918d5d16a90b3e5ad89a910522ac4087809501ce063c16780571842312460f84210d5a1a844888b73115e1eec15688e708f6258c626898c96e731ec44887d10fa6157c18582db0a750b3e073838b021e2d6c3ab81251352218c07380dd02d228cc5e58b130bae1434706856b0ad22d8c51c8b83166e29e452b8bd1146a2efc5de8a69156202540c78c7b0f8621143e889bf0ab61a04356891107b62c7c5b9870f08da3674127897f1292060c6e382ce96e7287c38a8d8b183d2c7e3ef8b1e96b7039c04a8ab1164f0e2c4be4b1f8f72205c5a98baf16d12b965808580943f136c50f84d8959b17bc66883850a5612b41754ab181ce043c06e818f13522ac455bc38b11292ac6431869d0e9229145a88b4b15ba2e0c51e8b19071631ec44b87d1024a05a42eb805700da2a3e286855e94ff27343818790948b271c6e84a09822e27fe28685ee93f331141c049b596ee2b92087cc0d01ce043c4d4c09511812626131826b0b7e11e42c38234922f340c23c84ad05d1043e1c58c7a812b039c0c789bd13ea27ac4f088b90d3a1d2404a80dd0e061e2c5a38b51177e2b745348b09177a28f42d285a1021e11b4280824b049e25ec105820f030206144a282d102d201b41eac0591a6213da168c125023a0f542c0410f81ba26f434e87490e061e2c5a88add147a0e541568b47177e2c242d284dd0b420e2c48b82d1131204940b4806d0abe159433686c50a7619343238009001a043c13549898e9226f4381838b01ba1a743c58b5115ba28f41ca82d1168e2efc58485a1055a245c2b385a514fa26a442f882f131201b40b481170bde17c4668867305b614e2168c4cf05a1262606e87030d3a1d243c58b47177e2c242d085670b4a13742af85270aca1b14318877d0be2045c323864d169a2d3c5d48b5115ba29f45de898904ca23143e38209124625d44c9828293530e543e187d30ace0374188830b099e0b6c4c4806d02d2045c2f785f10ce614e24c4c56709ba1d242af85650a4e1b1431886370c9a191c3be826b04ca17c40598209022e043c13f8011035a06c427b8adf175e27e458f80070ae218b248bc567137a1a743a4878b168a2f2c5e48b5115ba28f452d8b47177e2ef402b8169072a045c09281190bde))) (q (ReplayFast.packedGroup 6 0x195c02b809518c623040508863111e22443ab81350992396c40b898b189a136c32e8403183e2f9421a8b11052e241a264c6ef0e0a205a12fc16b18aa195c04a818f1cd6122c26b825f15ca0bd212fc48b18c6020c60f842101d6114c13382610e5a069a0b5cacd0cae015c04b809501ce063c0b580e508da145412f841b10163a1446081790bd21eb43d783798c8e168a12fc09701ce0ab432b809518c6097c0bc80b70a7223044148b6910be1f4c3bc8379060a13241bf487789b6136422484c7074e124a29cc09518c6063c04b80570cae2b3407382ad02d60394387825f02f202e4050807708da145434f897d09462304431815f0fa621dc2018c1f086a241c5118739196a1ebc3368538920f07a40f581af035a060c0c08c2490ef136c26c830907ea112426345158e1e26fc34f874905e61e2c47687fd168e2d2c5a68bbf17062d3c5348bbd15f62ea41258d0f0a96083410784090a2a368212fcbe3027905ae0738097031e2b3434f865700ae02546a0881510ee03246d1803302d623044318829120e217c3ab88170f861bbc390871504be18d426b865d092a2624429c8530b4126264df8b0d16122e0c5df8bd115ee366c26f854c920f039c1c4897c82d7025443b816b0192063c5668d41102a10444df869f0cae015c04b87490e061e2c5a389071cfe2efc44b8bbd1312117c6874877959a350420d818f102a26fc34f865700ae025c04a80e702f2045c0218877001e007c6ae875702ba205c50f86ef0e421c5431a865d1ad6117c681847909920f641f78cc7179e32ac5e185111a0135ae26b8261094e08d26aec1791ab70e240a54d4181ce025c1568657012a318c04180eb02f2243c5f1cbe3027d34065c18b1915f62c342ea854d0b2e2f92566c657012a039c0488acd19c33154460838911212b3604a8c7900f2003c67080b70172368c05980c90122195c02b809701ce063c156846d10160e24566480b8e1e33ec4df84110eae34044058d0f178e2ef456e8bbf14e2296c5d0824b19ca07a4496820d041e06bc6bd4d0f937e25ec4bf8947128a371c4958bab15ba296c67281e9035e2f3a405c70f137e104440587ff1182218c6878bc717762b745e58a7114b62f24125824f03d206141388d9a9a1f1c3c4df897b12fe251446387b9097e2d646728b7714462ad42508a0c9a031a0468787b10f071b6c39a862f0f052b3644b8acc99f726fc208869d0e920bcc3c588ed0ffe375a67acdb91255338604a8c790122039c0bc8389121d32ce57282ad17c72da44604bcf937e36425b4c829115d26264c484da95cb39ac2458989979e135a32bc057012e0254073818f137a27d44f588b90d3a1c0c3a4878b168e2d445a58b45169a2efc56e8b8317962d3c5848b3d177a29f452d8afb17922ea432b887702f203242d08567120e11b41798db50ffa356c2f74907968e2efc58480c90b42159c02b80eb1b46318c02488151cfe17ba43bc69d0e061d243c58b47177e2cf45de8b5115ba29f452d8b4517962f245a68b4f1752195c5a58b8315f62c245348057022e0f6c43b80e508da28342d082f312f6092c55980ad10421b4c6da8b9715c921de34e87030e921e2c5a88add14fa296c02b811707b6010c5a38bbf167a2ef45a28bcb17922d345a78ba90cae2d2c5c18afb163221dc2518285050606c410489890e061a746da837090ef045c02b890f029600440418db50822205421d81eb19ca24b4463821310ed195e02b809100f231e4208800f087607a40f58ce5035e195c0bc8da31bf2241a32bc0a1022e04f409f84a310fe0a0c6cd89a3030a32ca04bc847180a025404b8a05181a039c32b89f516d205ec0be80fb01de003c026838917c532b6478892a9947136c63683cd0351195e04a8097140a128c0c7884b137e195c07387490d322da40bd817d019203fc07d80ef08da1c1c007878b028a2d1c5a2887f177e2f2c5348bbd1792092c4bf897b134a083c4a28dc697ff26fc3c38b4716962d145a68bbf17062f2c5a78bbd16322f245d485d5134a268c3698dc717fe25fa644c7f5179623ac5e489a496d328141c48c60940b1e4c07d80ef121e1e7e64a817a8f2705f40bc813d1929195e423808f02fa328c07d80ef0a62003a04bc847180a02540c7884b108e1f6c32b80e708da0bcc4fa89bf16d2128c7548863111e1d5c09a87930d3e205c37785bd1862025c0be81790cba2f1c5dd8bbd00ae010c0ae8add17962efc0508a7114fa296c5e48ba107b60a0c142820d041e06b46bd879f049e06140ea8d9b101224b23cfc0df010a001c0f58a05081e35aa3c9c7eb1572328c03c8c79001e03bc0bc80bf191216dc3c9879e991332243d84ca382fa16ec2af4c8980f231e42ac800f01de16fa32bcb69181a025407f817d02f232244fa87250f5a1ec432b89110aae15643718e8c9913025407f817d031e212c5b48c0d01ce32243a4869d01fe05f40bc8043022e015c4df84a30cae1bbc39587190f161b2431a8b4716a22d2c5a2865d177e2b745c18bcb177a29f452d8b1917920f6c1418285041206ac47f8989827e39e4631800f08be1044008897f042607aa47fc749094621fc1ab89a50bae23ac286867e8caf010c32b815d001e007c01182630b7e1ba44c44657817e02ec2df88ff0cae098a644c38901212da6423889116d231a64f088c096d3) (q (ReplayFast.packedGroup 6 0x138c4648dc71a6e33e4287826c8a2b26fc34c87490f0e2d145e58bc916962e0c58c8b47177e2ef4251813510fe268c2eb89a5128a143c4788bff179e205422f842b09b50bce1b8831503f6063c4df8097117e039c06e82f318ae1c3c2368605024a13241ca842b10ee10ac3be84d8899325142b5897b0f321682179c1fb012e22fc17980e686e30c540fd818f137e025c45d80e70c22211c60686150bf61a643a481251ba22d4456e8a7d147a0e2c5ee431583f6063c04b88bf01ce1834615861b18ae0bce1c58b1283f7063c4df8097117e039c0fd869f06f2132430e86090e921c0c32b8b47169a2efc5a78a6916122ea41b8831501ca11b428a824f0b4a0bcc2a181dd16b50c565a58b8315f62d4456e8a5b168e2efc59e869f06fa20540388e7f01a60c521b8c657168a2f2c5e487030e9226fc251887f1ae20dc218ac69f143e0df4201881500e233940f481eb0a9a06b404283148993063c073809703f60de434f89bf00da03741ea870f08da14546d38605024a1d5c0b48a35147228dc5df8b83174a29a45848bbd166e2be4127824b0b4225ec6da8185041e15ac25f8e891b3206c428b866887ab039c04b88bf07160e541beca1f0ef2105468143798c2218542d888a10b6a036456a41fb831e26fc04b88bf01ce1834615861b0c0203743818547071604945a38b51072a2efc56e877916122ef451e845f0b421694280897f02d215b4463806507a9044e336855e821f121423d83ac812f02540fd80e7012e043c08989e102d60bd45f18d0285eb136c26b84231a1507ee0738095022627840878c61071230d20b5c4170991044e04b809501ce05ac17a811318aa07ec2f48c5886ef1ec43d687590d6107ee0898c5505ea025c073816b01ca043c04a818f00ae3184047881515361d5c1bc81fb1016137c2708c59026a21fc44541fb8dde1c143d881fb06ee13621bcc6991be2262c26b837787122ada089c2f5012e039c0b580e5021e02540c782ad137e1c3c236837902f605f408b80b30226002401388af06ee205446088631052217c3e18d5b0eae3b241be84d908061e0c62588c7173e3a1c4768cf516351e0e34c878286ef10ac6178376915f02541bc817d01ce025c0bd80b302d6044c0128029004e0024156810f115e27fc56686a90a76157a566c55d1bee07fa4ffcd5b02f522be2158d7486f305ac04b870f031e26fc07382ad05ea0394087809500ae01d46308c95011e205446088631052217c3e18379016602dc457875716d227fc3c1880b09be2b346cd849509b20dfc20b8e0a959b202c26f8bc917a22f2c5c18af516323a1a3c1c6811be21e0c3d749ff8d3239fc10148af81ce0bd4087809518c223041c4889686f305e43c988af027d0bd604b80e702d603940878095031e26f44fa89eb11721d24381846d05ea05ec0be80b3022600440148df50f162d1c5a28bbf179629a45de8b31049e092c280897f12f6082c10788c9118e251467c8d371b3206e4334850d0a2e157a17ac05718c2325404788150d32080c5a58e7f170604fc57d81790a9602e44ff416b821e0254073816b05ea05ec0be8acd1b450bd603a8da307121e4a0b5cc6102f605ac0be410f812a043c073809706f20bd44f08be3986a3b244494b0d8f621eb452ac75b12210de608782f513c202540bd817d1b4601341bc81430712039a1bcc9891b1e340c685841509b10bd604a810f02f605f404b80e714aa2f8c1bc8c5505ea17a67648a9a85eb0de462a810f012a05ec0be8a5505e90de604a810f02fa039c04b817b01662f8c0898029161a29540c782ad0e1e11b44be8cfb118220a41be88af0bd2179c3d687af06f2157a5f1c18f161a043c04a817b02fa295404b80e71b46050c6598144961b043c04a817b02fa2954059809701ce2c34089802717c637241854be3812a043c0be80e7012e05ec0598b0d0226009c0048a55055a2f8a1bbc4d906ee0c32634c24b050634645334c2f89b20c341fa82ec94231384508850097c72304617830b082a0bb41bd4b0d821e02540bd817d02d6039a52ac097012a039c0c789bd13ea27ac34e87490e061e2c5a38bbf14d22ef452a8acd1b4611b467d4acd8712050a52ac2ad137a02cc064816b08da044c125897b0012009c104894306160c441f784cd099e307c176836d08b905ae6d180f7009a0c2c6bf87d30581043e0b589e1021e306a511c2651c8e2632087c16b13c2039c61a8389021d25f626b84d90786124c1d58432910f060412745a383d633940c289b8821f039c2d1846d012e1c3c072816b13c230d41568057012a063c0488c6300ee1a7c0508893026a369c4be8863110e1f4c5668a5514a6295c5118bbf17061d4c5848afb021d2b3626c830909620bb252ac403183e10d44834a2394a629545df8ba514d22c5c12781851d0d262626d84d70842342a4bec16b18d1205e289854a8b4705ac4f08c3501ce02541c485a2901716946ca854c8caf27343a3890a8b47318c07581790176097c29ccd03082a132625884d884bf136c26b8261078e342a0b5c057012e0254073818f0cae2b3434f816b18aa1f6c12f80e50a72205420d8e8502f2045c6ad8ec70eae132473f8789102e262c62684d70cba12545f28b1116122b745df8a7d15ee316c142854d035a36aa29cc25f012e039c072816b18aa1f6c0c78acd0d3e) (ReplayFast.packedGroup 6 0x10656e804094e32b745384a23969e288a55fcb4f161d2af65a78b1a94df2d3c53749d99706276255bcba5156d28e65d28a3894432e945104a01974a28024f2cba513c9209e5df88268f9b2efc3e646d9977e1b62322cbbf0c8927f65df89fc95772f2c55d4ab597962ad251ecbcb1479289e5e58a26904f2dc44134abb96de209a3f3cb670fcd2ade5b287e6956b2d8c3f347cd96be1f32559cb610f991ee65ae87b895372d543dc4a7d96a61ee236ccb3d0db129a659f86d894b72d0436c4a3d96761b62334cb390cd128e659a8668944f2cc43344a25966619a2322cb2b0c89288e597864494432cb4322462d965218b250fcb230c592846590862c888f2b2c22343eb958e0faa506cac507d5280656183ea93ff2b041f543c1957e0f024fecabb0781279655e83c0874b2acc1d240b1944e02c24ecca25016101065108040800f27f400345ad937e16b24d4c9bf1c6d0ca600683289207240c244437390660dca4b7c63312dd24261d3890893170ea44ec496b8c66331249ace1b090d07264de81c883fb094c0fe48ff98b6051a45fcab705c50b4605482d0913b227408f48bb8cde3a4a26ac9e709a922be4f28934914303745f645b98e9232722d9c5b30b71222e6e58e4090ef0eac71e47378d3a1cda422c9d11801097e4f6825e86f3275c1bc42f393ae0bca41cc9f31ce91e0e4ee8eae8bf7276c607453581d634821bbc67d1a390ba62598384859f0ddc04b82cf0c2a28742da82e9108e1f6c42580e7031e11b429a8c048b6b2bf40778c948a6b1d1438389cd0d3a1e245a38b51177e2b745de8a5b12f625fc4a288c5118e1ee425f8b5916ee2ad45068409036e07a21bbc097059e185407380ff02f21c5c1c4814685d3185450e88470292223c0bc80fb01de0ddc29a800e859f063c42589cd108e025c07382e9117616c430685fb0b6a03643838203072a2d441678e3085d3211c0738c2905d11df6372896a8e5b135c26d84a904e50ba6073839505d116f60a9800e85d30ba40c7884b139a3034423809701ce23044f08745059e16f406c87071a7a05a22dec38b0b6a12cc082891717fa30841c085bd0a6e307c22b8e60859f045c09384b3059d03ce0798dea8d93066431a45e98e561c6431a45af9af624b22d1c1c10541151e25981590cb1071e29481c70bde16fc0a7815509fe003a29cc26b04ce065410f800e87ab053c00743778b5e355c2f742f58b0e17ba174c0e7108e223c04b8395071612cc0ac82cf97fa196212fc37717c21c4c35841fb960215fa0e3c5a9059d05b66728daf03d105ae0d887430509025e0b68097117e22ec073818f04be05ac17a845f1a060de40e386150c3a186c30480e5055a1c3c0fd874705d22d1c5a88495188a342c5df8add026a0ebc5348b0914fa31a412785a5050a082c10784df09c626a21bcc2f505c6121468541c7812e22fc0b6825f01ce22ec0c781c70c220ab4174838b188906e60dc828485d30bd460c84d9089e09ca0e3c097117e05b412f816b05ea340c073845f1176063c38389cd0a8e2d1c5df8bbd12f60e2c4a181c7188a30643f889b284bf05b404b88bf1176039c0c783790c2a1874304869d07aa211462a82f30fb60ba4208813504be03943828e6284bf0bcc30e86151cd6122c26b8d0b09560f1c1e4825f019203ac73186ef1445097e26b84950c3a18243a3825f04d608243778283182230da1eac18f012e0de430e869d0c12186c30a816d117e039c4e6870303f62d1c5a58bbf170629a45848bbd15f60f54072846d0b4a16841258a1112f6138c2b4856d0ad608344ad8bb3172e2d5c5008bea87ab2d345a78ba916962e0c57d8b5115ba296c18a841100e220540f58db51cfe153400d80d31a750de60b68097117e22ec073818f06f2211462a838b05d10bce4c4848508f6342c60f84d885d3311417984d709b2121423d82e908650de607383d501b2025c0c783790e1e14e461586050d3e01b40928da702d228d451c8a37177e2e0c5d28b0914ae2be42d08db51cbe10442d1453981ce063c04b8379055a0f54236870f02da22fc45d89cd03f62d1c5df8bbd12f60e2c1ca8943188a13641d189b3082a302228bc39501cd0c5629c898883f72734381854682db07ec62a87db1096025c45f80e7031e05b41718495156e0c5430e861b0c121d244e3869910fe145c07287050f1e2d1c5a28bbf17962c245e48be511de269228bc2e3156e39ac1b8c38908550b8e26b84d908f609ca0b6c1fb18aa1f6c41c884b108a025c45f88bb01ce063c18a861d0c36182434e8749138e1e3c5a38b45177e2f2c5848b3102da0394382837082db39ac245840309ae145c264816d02e203ac6d180f70bd22b9421082e30cff0b0418545e9894e0b9c70f45178916135c24a89c70d3a1d243c78b4d169e2ea45a28bcb17922d2c5c18afb16322d4456e8a5b14fa0d5c396871b0d9218d428b837d026a23fc2a1c1ab0509145e40a80710a2b152c49581e90a1a23ac0d5867e89930fb4133826b08a60f1c1d6431583f631544228097117e0c54073437197ca23bc0d8850f0cd10c561c5839505e71de45fe848508f63862136c05702d107ee0c789bf012e22fc07381fb062a0dc4179861d0c121a643a487030f0e2d1c5a28bbf179629a45848bbd1662145458980e508da093c12585a5099225fc105820f09be)))) (q (q (ReplayFast.packedGroup 6 0x25dc306c913133916de185831107de0bb22c4c94512f501be03789f50c2218544608c29108d15662ac85890b7d16a602b830a8a6713ec2d485eb012b1d7c736406f812a01bc4f0888c87af05646fe4095812a212a167cd6d0a45025604a8d2e838f0e140268380820b055c299409580de16dc607809513e102762418423032e0f5a04ac06f0c1a16dc6078615013a1cdc423883b181a0b3c04a891700ae071c03581048e6f01bc2db88b9181d027604e87450c2a01bc2db8c0f137a0364383846d0f1a2d1c5a28b49182632c46e9824f0a02211c1678bff12f62fac4bf87db002625244a288c91b8e12fc53e87290e6e28fc6b48191081206dc1ca8af1163e289a70cc9471339299e5338d1904fd384e14d82a108a608ca2dbc5b71a5d37fe049868e9bf306041238dbf03d537de25189a49beb1ca425f8d691be323c44d04d5994f62f4a108c72918662c941088c2c8fdf23246ac45bb920a28fc0c845b7871618520e3c7ef0aca313c2dd85b7043e099a04ec84700de183430a888f0a520b3c04a8057013a157c2dd85b7038d1fbe3548719044609940cb81f90fdd1dce0fb81f30ac908de3b982369bd7161c4724de9885a134a6f1cd531a4d376e08b812505d1372e47589389b9303cc29c4bcb88162f2a6dccd53029a0e126d7cce9001e06541034a29883a24e2445c3f507f2222c49c44c3864e33a225ec4bd09860eb2203c1bb080e0fa449540e9945203a26d6c4951a1621fc4d24c179256305c2a54da985620c426a0c487154235042684d9d840e31b433881ce9b37344c32c4d97939a302a206c8c9081935ae259842b09a2340c689865919260534674440d881a24b2037c6151ad601bc1674d95880612542684d93837e003a6c8c76d0ee618d26c5c27309a136064f58d7d85c61cb4257810e9ad734bc30a838b108e0b3c5fe805700da1a3a6aec8c91ab725244a28d589a83100c2678c1f03d608840bf82609a7b225c2a34d2b8c9a1b02690c9eb111134763e48b349a1b35542a54d0189f233ee4da8b2499eb0b6c0a98658998f0a84229829a950335a454082aa998b10ec4968cb398662b7459a4c5f8a1e237a62bc7431099305e33288fa93df18bc29d475d943a01e463c8b4d18fa05e230ac0970c2a315c60b89ef0eba30c435187630f5d1d763d887ad0eba317a60bcc571a5e185404b8a1d0b6a27d46598147096605e426c84d701de2d341e18c63008e10cc32c837f0756305c1994cb38c2a025c6978a1d196603bc1c48c629967185404b8d2f07121c5a64ec7450f1d31ee0a3817881bf037c4434c6986220ac463e4c5b88ae0cca62bc615012e287402b82ce8b6b16d450e4c37830a1c041274c358de637fa617c9491341309624d8c219292268a60cc17d02f2304663c890e981f3a3c6068c7a981304ac602c20b0505293e5278b9c98031d6462f4bff8df637fa5fdc92d1b8e24aa5f6c18100d207aa5f5c8c70e1a25fa5f1c20b18cd2f762078bcb830607aa5e4cd1306190576004800b02b92efe64a817c911b3a3c44688468cff35fc33f4bbd8ed21eb25d8cae11735207640e897a975f23145fb4ba582fa05e409e8c62973f1a943d74b97936a35a25c6c9e306291d6e3b0875b0c692e2e5718a949707129c5054b779abe2c142bf451f8ece147c5664b7590021de420a8c8696e33114629838496df2f642694b67920232125b2cc4518a619625b1c06d0d3e2d6a200c04d009610025b0c0471c452d7e3e08b5d97fa0c2a5adc80f0a992c8e0218b2296b30dfc1c287ed114d2d5e437886918652d564eb8c4516a7344c08784d2969f24b449184091c85042e004800d021617f40a2807702f52d3607d80ef001d2d0e0ab82db0cb1226644f88990f812d064268b9b11f12cfe1418285041608340d78c24967b051409f800e967730b46af8c3312a218b259cc8850ece2dd259bc9c90e921e3259ac63f09f117862fb85eb0be6161c47285e0966720143fc8728966310b44f38c851c0e33bc59488d507fa1fc41768ddd00120b041884b2f94fa146423e4b2d93ba24da595cd0304d6099c0cb82250759154e135855304c52ca64458cee9647008c0074b2182f205f40a2813f163731e40074b198d3634ac45b4b0f82f205f409f8c6294b7083c3a78947048e29c452d4b098d7227cc3d34b0393e6317c3d74afb901e204c57cc42d0621111e24d820d088d2bd64628974888f11944a4844695e31a34577c8ef12551fd607a8107001d1ad60268c928bc3177c2f087f517f6157a354c6b50d5218d23fac04d0a561fd427e855e8feb160c2c287c10ac6157c3fa84fb0cde18d2576c4d904a2135a573cc63001e204c63c4ae582ae196402a85f291bb0e141928d27183e120426842b7856e23741eb4adb8d6639da194c0430651240e3dd89029213278c48441c9939607220fec25703f92ab656d8aac948f2b6c5234a8595b62a1254bcadb152d293e56d8a4e909b2d0c4264ae396862c0a570cb4315e12b765a18ae694632d0c5184a4d9686293256acb7715dd2aa65bb8aa895032ddc5404a9396ee2a4a544cb7715111d9e5cb8766943f2e5c50f43a5972e0e92566cb971a192b2e5cb8b8c958f2e5c5764ac5972e2b8a54dcbb1153528465d88a10800f2ec40034ac397622e2a560cbb115c129f65d78a7c87d72b741f543c195ba0f02058cadd0161) (q (ReplayFast.packedGroup 6 0x36d460b406380c6205a790c5cf0baa00ec29148498a5220f641e88490f8138be0668c2c80fb082403e8e2f0501386e464892c903f36cc08c811d0b4a168426f84e30c9e30b440f8c3305a223b470d4f1f9a26324a329c1ad0c2d101620286529e3b278418a4f1b8f1218e42d24ef189423bc2761c11d1d85342631384df1a1133e61258247077233e278cc4e30a99017608e805d02d134de2368bff0b4a093c4bf84e31a6d3c5e1e881a88fb300bc3ec850a9e2b15942b086011e271fcc02a853a948f000c0028a46971702bc5c54a47948e357c105824b048e3c46233819088c308342304f0f877e093a4c4c9bd09b626244e3842c9e1b01844834f0b849207541404f098d021a7434c808f0c3605f45cfc17b0167081c10280b3004a2e7a783cc9502e53c1603d8d9c9e0705ec0bc80791b453c065908da300f205140bd4eff88be340c1ec8d5c9dfb05e4075879e9df704fc59e80f7177d3576280897b1aba25fa77cc9c7168e2d146588cb9186a25fc6e389a49da3103c20481dd1da13bde38187050915375e34e8dd712153bd61f081e8859310bc26d8cbd040e011476d83f7039e0f3c164446188c2092a779c42f09b13b761258edd049d3bc624d8ea4825b21fc6108d6919ee04b42b685d49ddf1d243a286091ddb05240bd4eeb990e3ba607c80ed04b607140074ee7921e050c7734ee3890e03f426881731a3612b448781431dc53b9e0cd8d9c9c770e9c1fb8e3a9dcb368c0df8d889dc706546ce41d1896e07446854ee1876a0ec44bf4edf89a639046854edd876636ea12dcc6d040a19341e680250352096a76dc4db09b211241fb83ac9db3321c2684ed78d12143c4778a269dab003c11781be9da7070c31a4ed19b7609221aac0ed06a93b3e0a4829e9d9b31b4102864d0d5618d2765c50f0ba1124607e849104cd3b1e3c88c410b39337e611883519bd2e2e412858117160c8a761c11919ed3b066f9829a9d7f26cc723890c9d7b210c42a87c09d7731142694d8b90e621c40ac401d9b16261c00e42e5828e344c32c837f10660ccc17280b7053e05e42ed88a70f760e1a00ecd8b021e00741cc84b3028e2f5c1f783f10cb20dfc100883305c932764e48c9c9d7305340074eb582b20a82754c3fd0fe219d44564e9d84aa0a7a6dcc17f03c50a8e33a82a2981b1dbc6064d8b803a0e641734d47830a13da62dc3ab075200340a6832f1b72382c1bf467b8cf607324c7c82f05c919fe02c806518590dd61bf8e0b05d10b9e2598ea3003a051c26884d7137a275c1738c1f06ea0804150845704560dfc1748c6305b605cc0bd800f01f600a42ed82991172187c339856086eb10542158c1f028e12cc1ba8457045608841bf8c7118c60b6c1808173039a003c07d80290ce219ec382856115f62c621bac147053e213c5398d47001201141bf883302f6176c45387bb0cfd0b9e1cb801c85cb030462d401d896612241ba801d05ca0dfc17487ed05ce134426b83ef13ae0bac0288047054205ec2ed882916b10b9e1cd801c85cb00741cd898f091212cc1928d8b064e0dd426884d713da0b9432c88a31d3a003c1a6817902e60b9c03c4e9d81f205e40b98c7905cf187c42b42e585ce0b9400783ad14e603e41e3817902e6215c4c28c7904d6187c11986330eda0734150498f994a3a72470c1ab052e07a200ec375096600744708327001e0dcc67a48e189660dfc1748bfd1d510076158898f003a2d7447082e91d5320a474ec48f0f81238625982b1131e00741a28d1316ba00942448325194a0dbc1d687c111c23a721a2c34506fd263e2448c73091e210419287c1183e263a1bac4890966054c0a6800f1d520ac424788410f822d746ab84d118e60dd473d4eaf901e35d2754c39b028d3a8e4f684d69d432f6474fc9e709a53a766f18c1f1aa13a6e0d68d4e85af06bc0d682d69d271b6c5154e8f880610ac40a892a9d1b1b742c74a0982d228242a54e8b9bba0c2264dc6470d8116f60a685bc84bb340c12e8c9a9bab1e1c6ea843a9d0314ac03f85629cf3191c3624e739a061342600c7ad18021ec2736c0d5110d033e067820b0495398e35687aa973f012c007467d8ec62e7a151c67d0545293e52781bc87ab05541ea483b812e20ea710c6fb0e9e38825d8c525176223ea69bc643077e34da273cdbb1d4a139c4264e61803633e272fc18119ed397647e87c09cb727341014e59918e2fda729c67b0ce2156a089c1130ac9391e1d186751365390e0c18c6719ee25546b44e41832e120c1354e3d8442099a71bc50d0bad2c6e03c8b1a9c6b06f46cf8a49030e001a711cae3186534366868b4a8a5f14bc03c85629c43251c10786d885eb054417a4e1f9292251c5094e1b928e2682610c4991841235e46b86349573143c345854a94ab083424b82828ec3295455c876118612b0656084f88d471ca45cc45fb8bf630c43b086a30f5d37f6462897694ab2ae452a87b09adb1adc31a4d2f92ce1b941d689011ac92cfe14281ad167d31462918bb111f130a60f481e30766060469c8ea50c5a14746164c0f9cca0eb40e08298981b1dd431a4aef8d122bba55ec8c70d2624b248bc50f11de175c4d28abd17a522e614c866b05412236463864480df01bc69746bb8d76024c2b1484b9d721ac2423c3831a06350a41dc2550f591cde6af81b31a7118564048c508c23) (ReplayFast.packedGroup 6 0x2c9454a8adf19ee0c7c02c8cfb09e63a942078f3a89e72a0c53b8cc914f601bc1d084a111e2102450682cd0552241c619869f118a200c2798ab29e9b29d465889e300de215c4e58bfe9e971fdc61944018802072a7a4c0d912763d145ba4f2f835a0a1267dc49b041a3cbc2234b35918e33ec59a4f479e8a036427c80db12763d1a6d2c271035a36c437d8da492df27cc4b78c309e8f27cc2168cd706120abc72883511bd13d1606d8f3096131c745844f438eaa06c44d28d5905093d0637d823f0e1a36c413e4bad97d62eb279fc40903c13cf6158830c9e77060c0f04f3983622c9279bc4ff0b7d1d8630587609e6726744cf87551e653cd65668d5f160218b42be8e209e6721347784f2d864a31ca5b3c4d316ce321a490c0db00de0e6c4904f15902235ec4924a7990aa1702490c0d91e2a032406d84f9047a3cb40d68059023a090422f806f0726384442a8ebd17fa248472a8c7292430abc70b8e5110c6314c2e089c10eae09fc53c8a7719b6332445b81e103c6100c49089f309a53cb622f806f07360e4c7138c731d7a0c9c7964f2f94f609f278ac45f01b601bc06c80c91e2a3cbc7988c730736389e2158e269e630e4c0374f2f81b601bc1c980cb01aa30b406480db01b2117c78a88571dda06bc2358acd160201bc63988551d7a24ec5fe8e1710c6314c2e089c11de21d5c6db8a7914f6352c5e98e0d13461b4c4a2857e9e2b036c06c80cb01aa30b478a806f1d7a0e4c19283ad0736307c5ed4f2d99d22d7278ac3d910ae3bb6232846b1d4913e606c80db09f2215a769ce510a6d13e606d806f072613e26a7c7df006e353a27cc0db1276036427c8def9bde39ec75e4def9bde3af227cc93b01b2036c03784f9139e1c1c3c68b51052e032c75e87ed02ce147c5ed83091ca20d44268451f8806307c215842d086a1a7448341fb8a3e07ea746c9f716e935ae42a8c529a03196466bcbfd1d79330e14183e504fd325e3ed8ebc98bf2d7475e4c5597b63af249dc0db113f0e6c037451993ba3114269845f190e24044d9893b1286230c4bc4123824a048c45244f981b603643a3874909f2227c75e44f981b6036462a84f90d3201bc1cd8cc289f3059c06d80d901aa032c64b8c550e921d0c39e873900de0e6c1c98269188a317c3c88b4716962d246588d551ba6330c4078b5b09f218fc49188eb1aca26ec4eb894312e913e6037880f164a21344da8cf7173613e428c87c917ed330e3a48b2c992f036c06c8c550e9201bc1cd826918be2cb403782030d32203c5a58d5502ce152a62fc06f139e215a62ac7470e7201bc62a839b0bc131563a38c038a523af24c7cc4509ad255e43887570bad223e2888c5e907b045c2ea47018d3601c420889d103d6335c3c746638cc6006c00c824f048a1bd4273c20d09cd198e6dd86630e021bd46804663849609240c284f915be241423e8c8314fa02944ab8a3c8cb70a7c15082231da5192629386348c031c0c2d245e78ac619242af45e59b4605e20f6c1ed0cb5163e3ac87150f51057e47786631349008e011852902be20f20bac5e50bce163a0afc0230a521804424809702ea057c62a458f85360fdc14f4175801231e46d1817482bf0e540af458b8d3a063a281cb25136a13da15cc28904c1057e0118529001600244728503112e057c15c85b68a07002c47286010a061594340858f111e01bc3818097004614a4004898f0e72162c06480270b6e05642f885670b4230fc661458b8016239430085030aca1a042c7888f00de1c0c2c587908a07025c01185290a4e180401485030e2e0e2c0ac498f8016239404b8849004614a40048c03004e16dc185831102b20fbc6b582e90966263c5394c038016239430085650d02163c447806f0e061e1c2c5c60100de163c3818849012e1c5c06e8b47187e16842b380230a520e2c00588e502b217c46c881a100620ae467582e88a071804282850302be1f0431a8d910b1617c257fca6304392126300884918f22b1604b8eec9093008c2948c550b1e01bc0728705002211b404b888f10921ce46c887770f1a18dc5a38c13187e32c412585a50b4225ec61a8e05015a208427b858115fe2b7a447c9cd031d21261c586010b1e025c03780e50e0a008c29485270016225c0ac85f10ace168461f8b47072a239446089bd105a1e443e08c030d02141478a458f8b1e225c447838b1092008a447c58f0c0231e401185e702f520ee5628a5e8b1f18044fa88c0804718040058023112e057c282855f11ca0e3c63c42638e06270c3c840238c02008c1318c791d1a157c2f98e2d0a06325a131c601001601bc13185ef1c5a20b42c742638c02002c4478601107617ac13185051d8f20b43e04e8d812e052241dc601001620ec447c55f11ca025c1c781589077140c79842638c02008c340800b00de1efc4478f2f0abe1374281802d005220ec6e286351e66098c79885ea84c701bc44787bf0ace3a34374826300de3cb438280db1d8d38b671685f29e671804797855f005205f2798c0971b2120ee300888f0f7e008c005806f12221d642f58e8d0c0220ea797c00b11ca145c63c483b93ea20ea796c9bd1181008e2b180230ab53cae0048da3032a098a794c1950016002464a8da31b3a09ac13083ab1e4f1b8411a4f2580763c8e01e82849a2f06bc0d88be91a2d2b0e5618b94982f))) (q (ReplayFast.packedGroup 6 0x26f404b81b91446015c0498ce901420c9c0438b2d1e960b642688e271ca231cc1d78de501e203d459b8b4716a2304c61f8cb11a5a36cc2d285a100ba05a427184df024a30b46af8cf917222c1410788d10b0220844ba42d9812e121c64384cb0e0e344c59b837f16a2045c71840879446021c049805708563d34400809703721a647a88487190e132c24482d913ee365c0918bf29ea3288c049842b1e9a200404b880f03721a64674832700ae26f42688e27188a31cc4fb8dd101e203d405c848f16a22d2c38286251cfe34b46aa85c114113d3e78f8c86837306e4511cf4d05911a3e2568f451ca10b26215868f1a26321c7138310837310ac7a688010592025c4de8057012633a4043880f064e06e42688c871a260b641bf8863022e238e0b485f594762e1445b41b999d20c9c05080970126203c02b89ed13c626f424a8e5109960abc63980f101ea355c05c81b9146a2bdc5be805d02d222dc092886310ca21ac40f8c3309c2152428685ef0f3a17d240fc80f15c230b4271854916b61a2429241b98e1e203c6098c3f1b6616942d084e309be06e408e8cf9041e09dc168881f144634920dcc169146628dc51d8d191a8a2e140dc88b71a4a238a7a6c399012d301e1d383cd180d0b264f986bd09b6136416483cd1ca13d2e4f388be9e930a941884f479a260c227a2c07b06220f446ce4f43873227d2471c86b18650276243842b1c4e1344728809d0f9e238a7a0c4d11e6b0e6c21542ef890e39041358e51032a134421582731e5a1f4c1774ed18da625d232fc007185a2bac6198523118a23bc32f892298ab121c2684a8d8192037462a47158e2a2a3270ecda51ca12a3639086348ccf0e6c4fa46618ff630ca31ec59f0b4218f427b42f79c4616020dcca7703720bdc3aa8283050a082c3308667151906e653b82f70eaa06e26e0c18503c51c2e3858185048d34265708d0885ef213438582f69a13213434a8d089b7b00ac186463f8e1e25ea31cc63f0c72248a6d2c393012d3406477875513490f7647883dd125520fe41f88510f8133ee0cc8206991f1a5c0f14c55890e099a617c6971099300e32181e49753201c6194b6b95362dac40c4ab3874e067c66645418c5e150253bc20f0e9e0a0a52cc8ef1e85294606485a0944732e45bd497988ae030411a493b921a26ea490c8eb1375247e2148c5482c321c40b045338d72182c42a8ebd0b8214a4299855a8afb388c2bf44c389760e021a8cc030ac505863ab8e0c81b3036c06480d912763d140b0857d19ae0d44261491590c622da2bec42b19ae0c22261c42b1c4e31cc261830c89f3203c6ff44f38df61c344264243901e22da0b0c4f91e92278c7a380db01b224ec7a28cd701aa032c27988ef0eaa1a340d88161185a047402c824314ee0a1413f84a1010a2acc5288a270a3a215475e85c109eb39ec70e424399ae332451c81e90a3a100c11fc8550b8238720b0c4f303623d1c34684f91e92278c3aa88ef01b601bc06c88571396248406a80cb02c229d453b8a7b196233246e98a3917a608fc0f28ce5124e24ac12188c50b12353a11fc40f132e3bc4617416189e606c47a3868d09f23d244f1875501b601bc06c8857139624ec7a28cd709ea08fc121827f0502045c0928161092a126c7788b831a020dfc4cb88c9183e17041938dbd05663aba27ac4f303623d1c34684f91e92278c3aa88ef0c56036c03780d910ae272c4908cfb010a08344cb81e514a629646588ba90b12249c5fd88c51e9513ce06d806f01b2215c7a389cb1242035406584f30e1a231c48a857d035a06bc4bf8697030a2f1c5e28a71052e288c124820d1b762acc4cb83c10f9613d22bec697030a1c34037857d00b2247c5e38a71052e3b440f2491f918e01bc4e5897e8afb1a5c0c288c70e1a272c2be49158d2e0614463870d00de272c6168059035a15f60f18c8f14a513ce27984f91e92278c06a80cb123e1d3c107857d185a04740d6827e8afb036c06c84f910ae3d244f1891f128e083c3a7891509e601bc7a389cb124203540658cfb035a06bc5668b010afa0a0c24d8ef11b4a23245378bc512f115f64a3820f0e9e01bc0928f3504f22f344d188650afa28f45dd8bfe99f713e47a489e31e8e2484140827f09363bc40b089970306370248fc91509e613e47a489e31e8e3d1406d80d910ae248403780d5019636c44268b251d8633dc02c8f41123e2f1c5388297049207841068996923f2c9467b884d152a36c44e58589063e33ec4cb81e1123e12845e74f41810a060c778827c932f10242078ea4923f29644e58bcf12fe25ec4788409141a231416684be922b13cc27c8f4913c6036c03780d910ae3d1c4e5892101aa032c37d823f048636c44268b251d8633dc7a0827f00b212844cb849b1de235ec20781e114a632c44bb44f389f23d244f180db00de036442b8f4713963d1449d892101aa032c53a8a77196233247a78f35122a1d3c6d88b2509e633dc4a2858900b225dc12181e3123e078279accb1024a04747618f35164a1bec2c4491581b6032c06a892101b213e442b8f471e9e29ec5e98a77199229d46588f4913c601bc4e58f4512763d346d88b2509e633dc43289450b1201644ce8977048624540f14f4f94ea32c403789cb17d513d603680591a6213d2559c1e317ba06b46dd44f394ee33246d8884d1906) (q (ReplayFast.packedGroup 6 0x3dae2fe8f6a9eef052c0bd4f75835a07a27b9c69f17f50aee40282ba9ee31fcc1854f6f885a324a7b6c10102ed3dae0808b0e910f00644434f699c121e3a7b3ccdb116d1b3e10786cf0495178e2f18efa8bf7276c2fd4f6580de0e5c08081789ec71c1c58c4f618086012465a48d591aa12aa783c31306fd3c163e9830a85c30b845c24efb8b7e20a43e887c09047208c4ad4ee99ac20a02163c29717a90b1616282c71abe252c3164ecd85023a5e11d81e49d23149c2f546ff8dfe25fc72cc9751c8710f44ad4e258306079237ac20f0dea092a6dec1811c852e8e71685f10a5614a4373800f0f8220bc063498197462692466cc330e5221345cc8e588a8731b46ce83fb06190ffe0a58172869326044d942bb8ff230ca0e2cc6102e5062e42087c080a7014c1ff88cd057626f404b89f313ce2774217818b09a20d240e28e2510e21d24748854318da0fec6494543885e0aec4de809713e6279c4ee8749031613441a48871038a38944668e91022e36f4251838d02ba121c0d481b90c622d447668d610a8536f64878d131b793a466818c8703720e345a5890f0286336c6ce88b700562bea466c2bb012e279c21781c51c4a1afc10282071bfe0c441fd802b119a243a1ffc2bb137a025c4f989e713ba10bc0c584d108be0d240e28e2510e21d241cb8c87090e1c1c0dc8b47169632c466d897f116e230c40986bf040a0ffc49e4e2581023184536c391121d071615d89dd012e0d2443889f3085e062c268874913ce26f40e28a6d170a332c0dc8daf872e121a5cfc4d102e23a42536c8b7072e204c643808f1dd205ca0e2c4d108be31840b980c91dd6096c0e287070372124c5a383ab1826093c0bf838d1e090d26217818b09a20aec4ee89f30e92279c04b89bd173e0d246308e2510e629b45c28ccb037236bc0b98e91838a096a6d7c145027e3bec6d785fd0d021e2e381878a94db318445b838d15f6321c77482b114d9389663084d108be052c71281730e060324775825b038a06e42498b470756112c609837f049e0b6c621c17f1b39071673981c51b450d2615d89f3173e10bc0c584d113ba279c04b89bd1026310c0a583970e92121c0dc8b4b19b622dc6388349064e3c1a712c5fd1409310e1c88096973f10bc35f808f173d062e15d89e7012e10bc728818b0d7e023c10283f7072223325cfc603173e2c82466c6bf085e23346ff418b812e39441c8818a94db2cf40b9418b857639440c589e7085e318410283f71926233602882ed039e1eec3f8862f1c49062e4f989dd012e21cc24a874913ce26f421786810d5603d435b8a6d0f0e2d1c5a88b4b168a28646a58cb9134630844a1894507223184649831105860fd40c5838d09d331841588b3d02e603b407e800f1e2e0144636418b8d9621cc24a874906ae04d47ac89570baa1444289856706d20e34057832115222b343b38a1f1886062c46684e90c89310e74886ed01fa17a430f817c94db03d44f980970996279c21786ef0e0e1c0c1138f2901fe32540078173009a0e4464942bb885e3bcc26d8e511a16112426383f5012e0aec35b8a6d18860e342434ca3826a1752621cedb09b6124c1c88c61061a0ac46514a6d871a122215dcef31ca210bc26d84491a163a5c2634053885e014c26d8a81012d014e1d383a9085e025c4ee8a8109a2131c62183a713ba0ea421780971502134426389f30e9226f4536839700a602040478c9500ea243c40980ed1aee0c9c3c982bb1ec222dc5c28ccb0f1a1bbc3838e409ec3218c4388cd10bfa3d7e1758f1b8f7e2162029c3a713ba0ea426389f30e92025c4de8a6d075e10bc77381731dc603246f2810101da03e40dc800f168e00cc61f85a509ba3c6c35f820500a6158278dcb47187e16842d28b4b19b6304c4098db309be138c5c088b710d630cc6b78c2d032202b41234c4398c23d12540c3a7190e0e5c1c68c61180d29b61d3842f021e279c26d47cb91a621345c843bd80360ef43e58a808c771c1431d824f14da304c66e8b471e3518ee31d864118853d7637885690b4121ee2b5887b0ba9089e11380eb04cd385626f888e94530e34622483f902628a2255c83f13aa12ac23d8e149eb321d4287873f0bad12ae7ac883f13aa38544b084ab131a327c33580889eb7258425589b29eb320fc4ea8cf0907f23f441f4ed58c6618c43614cfb99f61a943588635040e08140ce81c11daa08ac1d64cfb8d4a088c67d4f5793ea10ac73284d89c0330fc70048a9905222a267dc6b119f618d2352c1c30d4a08127aac71504c9177e10382050336364a079c5e10be214ac07985de8fdf24ac49388030fdd1b3636686d5048d3d4e41488589ea3267447688ef0a4524ee49d822f08b915e667b85790e511ace08e805902d106966a881a50c5e1acc456893c9e97071c1c0800f17fa344c05d87c1190e0eb4415845c99f30abc1598e5119f13cde7a589b28bbf17dc0a885df1e6e003a7a5cc4513f2196405e88370665389e5aa8c929c470b442c084ef1c4524ee319876b127535b67288bdf891e21045ef4cf98b82349a675c7b911e234e2191c323152e1ee2605c95f074626cc36d86e711fa24044c683ad11aa33ac22e4b53939e302a594c9e71c0e2ca47288b5297e720a46934a23822e0dfa400c399190d06e64e787070f1903d63558d6c810f36942158f4d1002) (ReplayFast.packedGroup 6 0xe34643437184020e340a341ed889a18ec25481ed04021afc0a341ed8c7612a40f684d90856112c1d58c87037e0dc40a3837491231824562437186e2136235fc4a903da13641d58371190d16e604081f30ed907b61d5810f00de1ccc64380e50c7602344e68707089a117c25484cf13c23c242dc8787168e2d2c5a28c3f1962352c65c85a512fe137446186bf112205247678609040236440bd81f503d922462808beb13c201bc072887f0712193c63083610bae3a1c286861b0abd1afe225844d09520eac0a382e906fe080444888bd037e0bac630817a811b18ec1d4808d0d6f27c4780408d885e0eac2258c87089a18ec25483a9011a052476784bd1b221adc1c68d91029212a4174837f0b823aa446d893c811b10bc22583ab021e321c226863b09520ea41c6839717ae051c630808d13ba05ec14f820116b20dfc0e181bf0f7a3aa45158b4d0c62187c47486bf127918ee7a0863b1f170e64037463b89520eac31d8d031f1638027c8cc3f196216944ba88c509ed380621584d08c773d041cc863a948310ac2548bd709a227dc22589a705d118ee3828f4101ba12a421a8e01002236042368f8b0856134426c844b137a27c44f0838b1efe1d143c6863b168e304c61f8cb1049e092c2d08f5d12fe02b410e88c914be29040c84f7f82b2225c1744e019e82044438280dd1efe12a47c5842b09a2136422589bd1c020e2c2de4e01853e080439c81bf0f1a003c5a38e01018d3e2e1ca8f409903320410e4f419e82039a364c26704c21b6c64586c89f0734cc5834c278ad215b46134f41895211dc7a0498d838617a44c645d98aca17642b04f7f89521134268842b072a12a422684d108563d6e1cd80e69e5b0e542154f1793ea13626e4c3991db1067e31a86b1033d26360e081bf1a06372241dc83b043925b625984d08ca311ec4f6865090572634415896c9b9f0a7415080bb0465228e5ac8829070914e66d288a2806b07940f58035037911fe0e181c1037e373c23f8da30a713c562b585a08433086464f4d739ae61d4c3a6884c9e03014c7328ef29dff186c44e4d3786120c441fe8ddc9427344c1d648ab864a0d1c20e830890c31c3c69b4115848e061412583b914250446088800b02290d661ac87bf1155217643087bd10b90ae609582b892770eac49d42e585ca0eb26fac9bf1be9197e4df865e8fdf272c3f74ed793963c525d6c9bf17591bfe31486fe81e717dc0794e23824a388a757ceff091535764df8d5c9bab27346ea49178ea2245a35ec3ab0d792fee4e08f8a94b7273c7b146b5937e2fea021c0430d691bee37d8a5a981727546054b358f922cd2445c3ed111536b66d68e509c2b21d470a483f901e20fa31fc46d0c7d39c60928956956718bc5594dc58cda371271dc9c10b1113e640884f88b531d4476b406b80d616a26edc3ed1c7535e64088eae98b7049c6ed4c35938630d2481c251120524263198908981f275c7ad4bbd88ee3cb2059cd57016522063018f00897312e462d425d93c62ef212cc25904b910a64f1888087af22941eb42b788520ada590c60316411d76307875c8993323426441c9939a0722406c02b1e2d1cde39b87b885331384406854c8353014c7c1842f035201d464a82991af205bc7bf8391064e014c5eb89dd0966316c7c282e918aa13441bf85db0902321c1fd8e71181d3e3e43188751f1b0c9c1c24e71917218bc7384f898382087c1004f7f93e63dfa7c2c2a1070a0dfc0e08e0a9eff10bc02983669c2b218c43884bb070935e602982388edb31f410046bd94161aae7058384835310bc0d442bf98e61f4c15f45df8f26168e6bc817a857303442b685d50ba616743a68e14845f1b9c11741a980a606a435e8205037e0d5415c861d02f90ae60d486bd040a06fc1aa86aa83530ae47bf8c7d03521db47bf8c7d0b463e2435f8173020227ec30f82388b471db47c287451efe31f415c82990e0e270c2d185df0d021afc3c38b4b19b63e0c7c5c871102622da7c2cf7f18fa3e147c4c5a30bbd3e167bf8c7d1f123e146364f8981ea1dbc0f884b70541067e0cf82068edb0ae47bf8c7d0eda06a27c2c1bf0b46003a3b6cf7f18fa3e1400785df037e03d43b682a10532039c7c3c39109653e167bf8c7d0b4703b40b944bd8eee12f42d1882d897a0eb4226829e8b1b20b42c64f7f9efe3e0e4f887309f03066c6364f7f81f21aae3558d1a9b27093c12480a304391aae1c88298857303f40b982b900a631f215cc0fd02e606546368487032a3ca415c44e991d624f20d4c173035203b46c941a998da081435b81a8886331841884299886231840298367165a27cc7be8c6d040a19343558c9306220ac415784e918fa399414c4f7d8382321c2688e831cc93976127824b015a319a0c5c48f0315216e4f38939042e0fe445687bf0f76216a4dbc14b0b82196244cc89913aa35944db8e5c93ff06bc4ff446788ce060c1274e5f9a7235a431686cd0ae2397a654c50d0e7217ca360c8d90955154e00581950102014c13585531a0618cc31886c119513dae34c869b00a5235e1c8801c8ee301bc1cb88568ed71dc43b588d709553d9634d80711a1b34343c745fd8d2a06140f5410b821617f4037839102963d92085c5fd1efa3dac587810b16993df62fe80ff161d30f61c68c3c9ef71efc2db4f798d36203c4e88d0d1215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de0cc81ef033e0a2405b808d04e627dc26c419983de07d4047808118fa02dc6308199033e023413984d1072e08e4240861f097907d60cf808d04e613440468273051207d40cf81fd09260f2c05b8397062107d622f8199051207bc38180b7033e272c046827304720d9c6438eeb090e27dc1ec81c102e6346c6368205022e04ec63e814902fe00ac3408d790022187c43a86a9116e0c44365876f16fa2e1c5c2829d182632c450c8ccb04122fac280897b12fe1e1c126873f01a235ec162844108860da20f7c19f011a09cc0f784d909a207d411c8c870f4a070410241f58512067c0fe808d04e6136426881ef09260f3410387a502f61a640a341ef83de070405b808118fa318403a8c95033e0b2a0f7c08118fa067c0468273054207bc3ce84d883df02040cf8c950eda02d457e41998b6a042c0cf808d04e607bc4c681f518da08140cc819507a231f431a865b11721dd20fac081052632520f7c19f051202dc046827303ea07bc0408c9500ea318463e829503820b2e1c88375072e0c9a14ac201054203041c88bd705d227dc4d341f581de2d340df814117e907be05b808d04e6346c1c683911efa1ac20cfc295011a09cc73281ef075e12cc05b84b710e6125414489cb03ea05cc0648ee50d6e1c3c35e86190c0e1a940cf880f0d9622dc5be8b7b16fe30fc65c85a10b4a36cc2b584df1b32193c447899f0ea212fc70f82cb156d1af614480b7096e12cc4fb838d0e611ade1c68100874f30b47764295811a09cc73281ef03ea05ea12cc84b0f6107d605b8f8718c107be09d8c9503dd02de0468273016e12dc73284b304b2187457e81f51aae07ba0face65011a09cc4fa84db079a187457e817b0f3e02d40fa8ec1197907d614a81f50f5d02de046827309b227d44f08259016e1adc30d40b7828e07f4046827309a20a240bd8afd04721e7c03a8c61092602dc1d383748d6f023413984d913c227d412c81471e1201bc2688ef708be26f40fe82890c1222f43a282e90cb21e1c1618b47168a32c428086b7035616a45d6887d11da14443fe8ab48d6f080445c80c1192a0812358cc61062231b4102864d1019096604682731e1201bc14480e70d6207f424a8e65075e09640a486091df9096638189c30e8a21fc3c38b47168a30fc6588cb9184234fc4d186b711de23b447889450b4a35a470f84eb0e5107f6046827309a239cc12c81fd03823cac3b646b790fe1c0c4e18d3f11de23c419e8bce8d630a24037846d01ca0a240378703011a09cc78489c3071231844488eef10fe1e1c5a38b4b187e32c46a58f151df20d8424f85d7179e146c6ae42899afa27ac00e838d0511194639d86d3134518ee410895887a30654111876c8527087c3b64289851235f44f5801d011a09cc24484d11cca0a440f7817306aa06fc63683d1052516e63198e1285270e44188429187223182144cd7d13d607fe1c9801c83ef2044407809283e71bac372829c8387065c6c4820703860a2c07a86a9193609920f7c2911f0231f2059c70f0b4215b467b8c2d1ad23bb443c408d816612a404687311e5a1362046c0b3011a12a41d589f503de10ac6e441ef811a27d41cd80b2833b0c9435e40b3833a02340fb80b313ea1e740bd8239072e3182059c19d095202cc1498200816707fc04681f71be609543b487ab033a02cc25484d71de6136422f89bf085607cc0f7817b02e61e5430e86190c2603245fd870f16fa30fc65885a10b2a16920ffc08d0ca107de254819d053e023411683a90456325467d86b10c7610ac15081bf08ae0e447c2419d816602340fb822b045a115c22682890d6216e40a38c7d192a067473781ff101a10ac012838918e518ee30e89b0820f041c25cc02b18e511fe2158ed88527113439641f7811a12a41498df3053a07dc26c84b9052611fc1d58c870c76051a2dac6130b6918ee254808d1be60a740fb869885270eac23f8c87011a12a42dc8147052618ec34cc4d9071a27d2333cc310c261ea2149c7ab0526067231dc08d0856133c3d78621872218722dcc3ab08fe321c04683a90b720e547ab45b98756200423f44b9811a0eac23f8f43190d067609d8c7d192a06740ff447f811a12a423f84d109ae199c215447f811a12a40a384d109ae10ac0f8c39113e902ce04684a90756340c110847f0bda0a7c0e187151eaa099c0f781f1016511fe3d5876303323d52046c4a9075618ec0468d03044207b463e876d053e06fc23f8da30d9226320f6c0f70c41023631d84a9086a0ea404681ed00de1adc3828d8109a2135c4e684030856278434c85b90e8a1e1c5a38b45169232c46ea8c3f1ba612e477f8815157a3a3c577892d11da23c44dc84bf1af628f461a823d1eb912e60f6863b1b020ea435b89cd09520234268869900de1c1426b89e10b721d143c38b491ba62d1c61f842b080632c423680e5186a3c5435a8389102a051c25c861b0f3d16e6254808d0c7607b42688609112216e411581490f3d1a663408699011e186c0bd8afd18fa0094014877303fd1afe4ac899c83db07b4254808d09a20dc61c8842a85cf05cc04082be83db12a4046863b028e0b9c26884d7085610bc4fb81ed072e0c920f6c4a907560ba41bf89a71c1606fc150408d8c7612a41d5844d190e043c225808d03da0dc40df86bf028e0ba41bf829f1c16290235fc1ed0756) (q (ReplayFast.packedGroup 6 0x10c04b807d1ed61d2402989d1079904de03a8379008601f445f89bd012e27b43a481ed026e0cbc0cf8f6b06923da21e6cb8519961e3a0cdc07d18c2010c0298c6d040a066c6958e51075a19bc68a407b80fa31840e2817b0c3e01ec5a64349833e01d4021807d117e025c09b837913da26f4432887110d6052c0e2834900f6368a1a4c07d029607140648c611eee042c0218f6b0e0a22c45a38c13187e16942d08db309be138c3948c330f72290c5718aad073a291c2c086f51e221b320cfc075008601f445f809703da04dc1978c6106f227b43a489bd05ee067c382878d1696336c45b88710c063dda197c07d18c2010c02984f91a263d141d6419f80fa04dc63080750086122c34784d0826f010c1bc807d117e27b404b89bd00ea014c408832f09a239442568137011e0bdc773817302f6180c0cf8295872e03f20cfc8710e920d2209bc07500fa0cbc26884ad1ca2125402188bf012e014c408837913da1d244de8f6b052a067c3c78b4716a22d145a48c3f1ac232e46e983cd1dce05cc0bd80c902021c1430f8b811b6604dc4358d70826f1ca46198a4b146204da1e6c7490f1e2d2c6aa8b511ac2204402b8081192a343448780a101da05e40c5885706ea1f6c14c861f10ca30cc792881e833f01d403e84d11ca222fc0cb8ee3033e325209bc3ff06aa00cc09b81ab080e31b432e8d2b040904de1408285041604da197c043012e0b2e1cb848883db11ec714407580fa09cc215841703da020464a80750596129c487832f0d560dfa165c42b016f0e4405b41ed859627ec165842b03da27b41e5c39100e507b6215804300fa014c4088379138a0b2c0f68273086a100c3a483cb0216114438286030f1a3dac5a38b490722304c61f8dd307fe3a3c49680c911da23c45c08db30e5235a41dd8f0e8797010c1bc874903da10ac03e805310222714165887106eb215c1a4c8b70e0a33ca17bc60f1409097e47688f11d4a2b845f28522849b01f4303825e83db10ac0218097072e10ac021807d049a025c139847b01fa05cc17b81ed14d90bde229898505c50936139847b084610ac03e8043049a0bdc4bc82cb01fa31cc135802b057d0bde03e8491059710ac14ac08700850936139842b008601f41148491010f0e5c04b407d8086025c03e80d90736021a0fac8350bd507be46a84ab1202314c1a441bf9ca2134a07ac20d0489027608e8119185901f60218da503ea10bc021809703de010c04e81f5012e10bc14a81bf06fa27743a48087019201f407a84951ca2132c1264295939e27246228294849b065c1268cbd04c22d440d582091dd10a562458e9e83eb010c04b81f5052a0b2c79a82c485973694021426591d6303a0fac043012e0e640fa8043012e3cd462a41f58086369404e809700fa3944253842309060e640fa8072849b065c2418423013a010c04b8b371ba21bbc3408e411bc228520fac9f7032e067c11a826513060e6c6a8419f930a378203ec09d0086025c31981f513a209346d287490596125472884ad0846120c0cb8ccd0d02067c6e88b510732358403989f70e36378403e82648597010c165827303de025a165c043013a09346d281f5012e11e416589f7073201ca165c2291b4a258c22e83990649093612680431e6a025a126c09d008609344eb8295090e06fc04380c909a212c468581d10e323902162cc4518a90ad629c8ebc852b3d340214293822e048c32c428b892e086c13f424d8086025c145871907320932145c043012e0e6c021808701ba24da0fac1f5085e18cc021809703de010c04b8da5085e12b47288d03032e333426d89330736379c043428993ce1e12129c6c11a1507d60218097073607d2126c48702123b7a11cc27f040f126c10d41fd8cb202f41c041f58086025c38c8087019236941cc82ee813b010c6d28043037e021c06c80c906fa02743d08e411ca207d204ec043037e021c06c837d13da20e4064842b038633a40fa84ad1ca22cac559872501ba02720fac043037e021c06c837d13ea10ac0f7c39918a9070e21584271ca2070678f8e72837f0e6c05bc0970085023612384650439010e02180b7011a09cc1c98399073606442598d13037e010c05b839b07260234139809307323d3a0dfcce903530534193837e83230e646438093872625b2021c0e7016e0e540378289011a09cc0df8bd713ea1c0c4f084b309a2117c05b80dd031e07240218493075e0f34049868114fe2d1c6098c3f1962093c12585a50b422fac5ff863f0036064405689491901024e3998703040e32f467480930356053472d8b47168a304c61f8cb1049616942d08861041216542d48d91053d010e0df84b3011a09cc02181a919d205340f74043837e023413984b309a2340c6898d3d03822f5c4f089f5117205346748042837f0e2c05b4195982630fc658824f0b4a2fac4bf83bf1cc1010e0468273037e36246368e65032a13440078253008608020dfc18f011a09cc0e081bf075a340c739800f03860ad40cf8d7483df02341398f891ce506a61038205032e07041d6419f8c662c9a0cccc3f196216846d9897510420bda05bc19f03320a2405b81a9011a09cc0f789f109a2124c1e58397086107be0cf808d04e613620cfc0b7035212cc1c6818e8333023413981fd1cca065c24181991b1232540758dec833306fc1458da304c1) (ReplayFast.packedGroup 6 0x11fc22f83d90a022fac0b88b570e7a315a057c07d004a010c029881109f210ac18882af1a16134423f848707f61ac2055c07d01fa121c05d80bd04c2065c68582bf1c01020603e829100e7009403e8429188a02bc0398081011e325448780ed1f1e1e4c30f80b680e707dc012807d085200ac0218053139601cc1aa80fd1bca050c0bd80ab044f22dc6508204815f311445280ae80e701f40be807302e507de021807d00a620440fb82c8840b272c0dc82030e8e180a039c073040a02ac015802500fa10a40218053139605bc0a5874703720b245a588111ecd081603e802500560b1424380fd04e610ac20b8423177a0c943e982e718a621640a181bb8efe1efc17540ab80e60094622807d085200ac43180af0c3e023c16480ab058a03f4139841702e62ef43bf8143121e0af47af40ab80fa00942148073188a218c057861f011e010c3a3802b0e0602ac0dc81170b962d1c0b98c3f14a102be03e814b070a0c941938273192a134477583fe8157010c012807d085200ac0dc8b491ba62d1c658886300e61c0c62280531396187c4368867011e0b2440880ab118a14044ba845f12861344201827308462494192845d11d6385405d822f137502ae021802500fa10a401581b91692374c5a88d61168e32c461f8703188a014c4e58729176a2b5c055820f041a256c4bd897508be08f423588c709a216846b489b908061a14479892a81570094015804300fa014c4e5828319861294232817080e7009403e84290056010c02989cb02160bdc3a3880f1ed601cc0558b5116962d246b08d4b1ba602bc05b886d10ce06ec2018273085610ec21a840d0e52067c6618d68837701f408580b710ce21b40218025085200ac38380ab16a235845a38cb100e6014c3a38c451396134476c845f07b205c20cfcc3315c6082c107857f1d9623320b8c97f12f6232446287291ad208342208282816f02ac5a58cdb008601f402982f7101e00ac4e588b6815f01f408085b105dd02ae03e80250852010c17b8f6b02161d1c080802b00a6272c0dc87870dde0bba039c07d004a040408b8173192a0c9c42a8b70804b00ac021807d00a60094055807313ee02bc309804300fa014c0158025015601cc4fb80af0c32203c3d180b710e21d5c4e588b716fa2dec5bf8c3f1a6632e46a28171033e03241aa80fd00661c3c74488530a2234042d4827912ad067e6588c3f00fa00ac021805305de05cc3878117121e175c2ea80110a26143c2b68569184e319442988c70d262fac120864482e330fc0218757005601f40298057192a05c405082ef0e1e067c09881bb0b9e152c2a485690d1231920ddc1310e1e30fc2e2850f1c4231942cd419f8bae1754289850f0ad23194429854d01c21a4c61340af8f26177c0768c94815702dc43880430eae00ac03e80531396128c09a83910156268c5e88d4b19b6175c28680af116e203c30c86ba815f02dc438802b008601f402989cb09461d5c05589a317a6332c0128391085627dc0dc8dcc8157010c03e8053005602dc43880ab17a2336c0f68757026a352c2ea85d717aa28644a28949094600944e5819f015e08120cfca910ece1f7c45b40ab805625144a4804300fa014c05b8025072204d425188710eae272c6fb8d0111da23c40cf8b1d1a66358450c8b7b03da1ca43dc8a4b141e2a5c11381bb05aa0a1c1b480ab0641089e0158945008601f402980b710e21d5c4e58df711da067c6998b7b03da1ee454b8b1d14322524012813509460014190820586d20b0c27c88b6833f010c03e8053016e21c43ab802b139637dc47888ed094634044a28949004a0e4409a85d70baa081401f8a9f153a29ec5bd819f03da090c47342058056251c021807d00a6251405b88710eae272c6fb8dc711da128c680839118c210ac57987b90c5a200c0f68b7d170e35840cf852309ca3d243e6403f941e2a5c0578369007e0b52057c0af064107b64e58803116d067e02180b7026a128c3ab8f22804b0e34021807d033e1e4c1cb842b18c205ec0a1890f004e00942a141cf80fa1e4c77e81431b45067e1cb807d0056010c2158c61033e0df43bc8a5d09b2301c68f419f80fa3184215802b016e21c40218053139627dc3d286190c26070c102880f01ca1c3c23681ab116e2df45bd8c3f196216a45f28853179e144447682cd156904de215807d0056073c02140b78056010c03e8053026e10ac63080b7033e3ddc30389f7039f0df43bc84d915021124249419f871a02de09b802b00fa010c02989cb08a2180c30380b7101e27dc5a58b7519b621cc45b41378056010c03e8053072e114430389f7079502de03e810b0056010c30186071ed61d243c54075820205f2015c02b016e04da015c07500560b8c4c384d0805707b40cf807d18c204dc03a8379008600ac245888106ae073c10286a9044e131c1fa8dfe844f1c6c113845308aa099c376858d01fd073e015848b00ea01f40218f291cd607b40cf8c61026e0de41fb84c706220ea422981cf058237fc3dd8dde839f2614248402b826e0de402181ed033e01f463080750d620fdc26383a9062200ac6ce80511bfd00ae015880d0c5e1f4c0e782c100960d4c0b941ed80fa318409b8075008627b412684db09b239ac242810f1bb63b6c0ae825b02e5067e021807d00a6025c407813706f221cc4e888b706f2))) (q (ReplayFast.packedGroup 6 0x5e405d8b1a85db273c34886870d3a1a0459b8b4716962d146588cdb19720bb445b42ef90e21d144e7870305222d1c5a58b451962336c65c88b70ff60bb640384bf12ea267446184e8847b162c34d81cf10e21d144e7802f09660a8c26887070372117c5a38b4b1962336c5ff8e3b12fe22dc11e87c50cc10b9e1cd858a840b311410242a3896631520dfc58b073600ba0d2ccbf164617dc2ad405593ce381c24481be805f162c34d869d0d0200bc16281a500aa0b8c15187bb05660c2466b86230f9e1f4449e8e7d05b319e42ad42a380aa00bc34d86810b161a7416281a505ce2394193805705c60bb418482af1ca20a8c1bf814d09a2121c06c82d915310bb619380570606335c5fe8d13190e062c7a98c730522316c71942e785c60c4464982b10566335c5fe82db0c46158c2b2853b0c5e142a171c22701220c4464982af05622ff4728890f17e61f0202ac6810d3a1a6c01782c505ce0ac415982e305da024464987f107fa093445680550c5e14bc2b0850b0c1d0bb61c9858a85c700bc17382b3055e1a0434e869b058a06942c58c85127a279c474862f0caa0b8c6498f130ac10b9e34e869b0b162be4171c39301210b164ee8205190a311468588fd055e34da0d2c02f0d36069418881cf0b16324c1c982bc858317dc1a842bd85660ac41578e510b8233e41b68f4a854700bc34e868113ce12242698e1d05790696017869d034a279c24484da834b1a0434e858b0d3600bc0e788e507260c9c0a88cf90612335c5fe8d13190e31cc05a81a509660ba47a987cf127a0a8c45641a5805e162c34d869d039e239404582c10726054467c83091a26321c66b80db17fa1c1c05089c90d221a1c59b8b471db230fc6588e510b4206944618975128e251467f42c1872603c60788487064e054467c8c72805f1a6c34e858b0d020b041628399005d0b264ee8eba805f02440e2831119262ff468982db0592395c1e987d7005e23a44f78560859324f467789dd115a18bc33c85630ac21f6430742c5871a162a160c69d0d022cc459442bd9c0e122473284d285231d143c0428b872a2a82143c2b311d1021e0e78087038909ce07180d3185908f634886871099071644080910c0608f40e2425b83021b32126c3fd0fe20bb211ec091039e180c424823d004e30f211ec0090122180c5908f77005216dc294855e845f20bc639422781220acc188420593ba2d9a0fbc8f903620a020e8c4ad06fe0fbc26c41cf9642180c18380f91636071659e817a838714ac0e641c18ff6201c3dc419f8c1e31e427f81770aba045c71b419b812e0e44029c097071a014a03dc0ff0c1e05f2029c07b0122014c04b8875004a121c07e898902fa05cc307819b033e10b426d84d119260c444f3804d07ea0acc78d82ec833f128c3a381350d3a242c52c8b4716a22d2c5a28d611a9632e414282830bae175443d808f134637dc0d68445015a23b4543850711ce1bf446584f1030e19120cdc09710ea00943a381350f060bcc4858b4716a22d2c6588d611a96336c2ea887b011e07b445b856d0fee1ee43b3872914ca2ecc03e8b2503620a2c0b5419783622d4414b8b47187e1a74672861703c6103c75385a480fb231c37f407b80a6025c43a80250e8e04d434d8043090e26243c78b4b1a96336c7ac85d70baa144403d82430f0501ee34d878f168a32e45a58d5516a228646b084a3134637dc3288285050620840d78445015a00fc2838b05173a1ee4034857f083e23e2029c09710ea014c09a8025072201dc5c6808318c602446d1875709460e34243807b00e626f4407819700fa220a0cbc0bb017a099c1308c730e42065615781a6826f27cc35c87b0815f278c3b0408f8ad21d342ea405380a618741c680530c3a21d430c8135090e03f40b9815d0c422e343ab84a300e6203c4e2807b00fb1e8c13388b704122e1c6b0828280f7121c0128dcd09ae307c21084c908a61c840d3826080e710b44f984da80a705f407e8043871a025a012c043004a025a015cdd30d690096039838d015e00ac039808f08da0094021807d00a6272c6228397026e10ac63089e309a21c1c3a38a810372124c5a38b5116962d241d58cb11ac2352c66d8dd30a02065417b880f00f63dac45b811710da219c0b8819f198506562368c13019e03940ca824f0066310a057c08f00e60094015807d00860e341cb8c45114a052c2158c61070a1344603844b0925023e05781cf004a311403e8073011e052c1cb842b173e071205bc9cb12ea21144a18920811f010c012807d015e2c4c4f18c4500e6023c17b80ff072e10ac63081c3038a134448784790aa6066c33885e8811f00940578b1313c6073c62280730c3e0e5c03e808f08560702057c38d00e502ae3a98cae8103208436988de80e7009403e804300e6020422880af01fa3bf45df815d015502be039807d01021144021802508521d1c01581b91696336c148807300fa020422888750056010c02989cb015e22da040c073004a01f4214802b0086014c4e580810216183c43a880f016e1c1c11340b780fa009424380b7085631842688e831a1502de1c88072810301cc012808106e201f407e8487085200ac26884b103a1020604080af004a01f4214802b0e0601cc0218053139608145a38b51169632c46b08cdb116e0d94434886f072210ac7418d0b09a2) (q (ReplayFast.packedGroup 6 0xbfc037420f841e29a20f9c1f3193d110e12a8eb485ff0e5c22442d7804a01bc017844305fe0e4416b42ff80de273c03888130822227c08586570e8e2d2c5a48f650e0235546e9850f0a221534496801b198a2cd443386f316310b5e012844300de273c01780711026227c08587470f1e3d945a38b5116962d1428785110a26304c658829719823554202854d08ea27746228e7517960bfc1cb845f02020b5c26942ff8e0e01bc4e78e050cc50b5e012840317b207a421a8bbd05ae0a9417f4475939e1e3c5a58cdb08ab21c445b41d1828e12cc55084d717ae340c1f781d10cb220cc5b944538966009462a8bd9083211461108a731415110e03789cf004a00bc038881307360e5c1c8810b0966051c221845114ae332466d8d551692152c48585cd116d1146208806f139e01c440981eb03d206ac15087391216375c7b28b4b169219941f485131aaa374c0de854d08762af4524801b1581110e4e78025005e204c54c89dd10e2382464e443182f205f4010890e87a70f4c3eb88e8885f16c4618865d0e461c94377806f0862042c2178ba502f205f408b890f028604f402b8b1b15ce004422889c1088511460128c4513c617ec4be84d71212321a221c06f004a21c43ab88b716fa2dec5bf8c13196234cc6a28dd312ae175428885130886112434f841116b633144968575166911264f98a98888701bc23680cf17fe38ec5bb443180de0e641cd8bbd19ae3932217c61318f510ae58d84ff121e05da214c24b049e285c5f144278e9e267212dc5f7021616fc77d84fb09fe1fac29c825a8847042c1cc839314f1107e432886b0e511076246822e87bf279c6f4427b93ba37a206acc390f21032e06a80cb004903566648b49083d032e38381e3019609ec1378c150f11032e0f1803903d60f7c383841d01aa036c0658c2d159a01bc0038eed14be273c5a98a49168e06f46098cb10c56092466a8d92883b078c0f583df0e0e10746098b47083f2d4c6cb818e883b00e4123824f014e11942358eed05ba293431581bc84df0364137824684a727244e789d104a61dac46a8898882f3a9c3208cb688172f2c2028d38880f14a448643ff8eca042c30387af0f5a0ffc6268dc50cde257461143ff8c8e042c01280870e6a18cc36f86dd0d8e308c2f885eb11fa26ba0f9c29d03e6116c6e743fd88ca083412543f78ea6175212cc9e90cfa313412c43d19d160c421e6cda9001d0ed63ab8ca2850f0ed41d883af080600942078287079a063c012802f0e06273c39743cd9cca0f2e4f984d8850f009420783af08060f2c4f982871ca21362143c0970806009420783cb13e6102c26c83af00e611241d683f907ea0e34642830912721abc14343cb804a103c20583cb005e025c4e78791183a3b821e5c6ef0e061c3c4f9837d1b4a27cc1be80530c0e30021bcc4e10f990dd66098c3f0496167436a821c86e3268c3f089a086db31bc63b810e86af01a478c42158c52234c5c48a7d08fa24144a8857b042a1b620e3c9b3038e0e0447e890105d5002600482b11ee216da1a9c3ad083a3c7a1a8c0d71c5d0d2616d807f19250cbe25d8d26865b0acc629432b85623ae2190c86d10ce1ca217bc48f0b810bbe482847485cf055c16d8c930616107415983250b82334215fc10b00de0e4c2e0425b87aa364465a41a58bee14a42b1810b0a7217bc0d28da502a108a66d28a98805f1a74017842d05ce067a112cadd109a096c27b419f833e1a740178bd908321094216858b0d361a443438681044a08a43a382f7139e1c1c0dc8b47169630fc6a58cdb05de002c1c882bf1ca2094215fc8b70ff6201c4dc85a10b36175407080d109ee04c46984251864a218c3bf81c705d61efc3dd88588017183c5ec8425085a09440808321057e002c63c8843189d0c86307832085ef0bbc17b885686430cb41958b1b189d0bde177869d005e10640878229044a067c5ec8425085a162c38283211a662d1459b839105ed0c86177869d005e1064087822504521d1c0cf8bd9084a10b42c586910d0e0e44728832505ee2724438837510821fec4038b59137220f217bce5113ce0a564b08295091e314a177c69d005e10b41cb858a852b0e8c6058e470ef508a634e802f085a162c34d8228844b1a74017842d0b161a6c1128229872e073a112c69d005e2f64216858b044a0e5c23b42258d3a08944ee8c6e844b1a74017842517b210b40dd858a801b003409d884e837739941c88397028e0c94451419f8d3a00bc5ec8419084a10b42c5869b1a060bdc4ee89e7099a0bbc4408225033e08843ae8c8b1d26333a0cfc69b0b161a74017842d084a10645ec8d0305ee27744f384cd05de220411286ef10e21d143408391166e0a545a58d4b033e0e5c5de83250fa60afc7a98859001206ea112c32107220a541358267045208944bc8b1b02e6243c1cb84b88643088419089aa85ef1a74017842505ee399475543218c5e18c45158cce85ef1a6c34e82ef1102066c73a42ef8d3a00bc2c5839b08590bb63f28b40837f173c2eb80a90afd00be017858b072e06fa16cc86d10ce30ca11ec7bb0faa0b6445641bf805e162c1c881be840b1fec5d441bf8d021a74102858b0d3606fc0e78055005e1a44343823d05de02ec64b82ec833f183c0bc819f121d0bb6438874505d902ee080860f0dde1c1c243817d04ce) (ReplayFast.packedGroup 6 0x335c012806d06e601bc22f80a301b211ac232823b0b5a04940b48a33147634646998cb9170a18c440789cb0c42278c75d8c1f122a1dfa310c8710c4118c60928025085a0b244f989c110e21d5c4ab8de90a2212546db8d17134916b603782d706e6009403680a30476117c66b85ad0be7278c4528ebb0efe307a2d6c02500de0b5c1b9806d014608ec11f869f1396203c2fc846508d6036466b85ad0c4205a408b811919f22e0c60f830d0a7a191420489971a7202740c086310022188c0078423009217ca318c2790c62078a322c9cb08ca241c318cf6714ad17ce2f985ef012a159c31b86fb0c59188e0d88d01058e078a310c9cb0be916b603782d706e60094051823f08ca11ac66b88630efe307c272858f822e33e418444e58d3e272c40780d900da05a42728a37094226646e98d691246231420f44e590ca1a7c4e5880f01b201b40b48a33146e34646a28dd314ee2d8c7b984091ad2107c46284e5169d08ee23280d908be00940178b5316a234b414b8d6102d20464065851f120e08ec26881d5092a31143a482808147117c012806d06e60b5c03781090146049400c8839171a1c9440789cb0d3e09ac13388710eae05fc10488b7170e0a5c6b081eb1b2a0a0a00cc373024a0b5c66b802500da01bc0178747139e1e3c5a88b4b1d7a34b46aa81690c2e06b42c7880f16c610dc00c886310e203a470b8e45014232fc5ae458f90860b5c66b802506e601bc216891f0b160b24728853d197e22ac5ac40a38212117c16b8cd7004a0dcc078823f014617e4392826704a608d45de877f05661702129c6330c621b1c2c740a380de08fc4078253014610de012806f04d22c62051c06f04a60094017845f047e203c16b80f119ae218c3bf8c1f0146125421b8b4309a6003c4fb801104d2080c5a58b491aaa374c5b18293125624b41f388c9172e3472149c0250812103c5f48a1a8147218c0378253047e0b5c0788cd7004a01b41b985ad188a2d0c149800f002209a41018b4716a22d2c5a48cb11a5a35846aa8dd302d205ac5b180a30e721cf459a80b6814700941b98285050606b405180e88b5b0b5c66b88630efe307c012802f00de117c03683730e9227dc6e884d3168e2d445a28b491ca232c414b8cb91ba609a431089750b5a230c0f5817f1aa118864c88973108908fe16b8cd7085a08fa2efc057120d165607f850a8b233704614457f80de1fe41b9875716660aec5cc8d6915c623e44aa850f037d020e48780830b1515ee158830a8a17184c5d244978e8e00bc3c740f5964a35a40c280f486e701bc285806f05ae16442ca857b101e0094085837310ea0e3452d849686e701bc16b85910b2a15ec4e8880f004a00bc08583730966177c31087071b2e296c5a38b4b10c621b46098cb11aaa33d406f8b4d0afe346c02b8b5a8c43051c259859500de03fc1be800d1a3627dc6818c631a26087c72289a7053d177e0a384b30202335c68d837f0b9b0c9c631457b804a0b5c2c88595005e042c1b9806f085a13544e7857b10ea0e3459684970e8a1c1c5a98b47168a304c6588cb91c7630842e68805166630d42da897e8b9b0b5c2c8806f0af60e3421684d50b2a273c0858875004a3d8c24b457b85ae16442ca806f085a13544e78025005e042c1b982e517ae1c1c4ee8b5310e22d1c5a58c131962336c2bd45b594c215765c7855c892f121c24b45b199ae0d0a172c42d17ae27744b681470966114c23c848305c9169e03088168b3b31a40b9457b9c7615ec45b45958c26287438b807716991646037839305ae01bc2598399097b335c06184bd099e0d0c0a9814d001e0ac4184434386860dfa1e5c4b3085a0f2a2c6c41f1ad1162e66b8c928aff01bc433897f118a32ca2bdc80505762ccc61a897f12f6298c5c789490abb39a46c94553914a0564197454987322cb2297c399090d0dce03783730a1700741c6885686e7142c16b837308be0094085806f08da12f40d188750c2614bc2a1c80f14b514de2688403125914be285837305ae11b40d18613004a01bc0178b53168a32e45a882970216117c25e887508ca11ac6a189bd085a2cb42688745092a39944d189a5055e251452d83111666015c6b483e91de9142e1b982d708be01bc07f850b092d0a36133821f0442318c60f8173051a1342285c45f071a003601284b312da346c60f841518c60884006449781fe068c24b817318c6087c2d88266892f125c0d180ff18fa04ec1588c73045e16c471e8334892f068c07f814702e6318c10f83270b4e031a1b9c06f06e6125c27cc9ed0f09125e037849708be0b5c2368393097913c66168996897b25b466b8c1f1706054c0a687f5001e0ac45de437380de07fc0378373092e11b43838393097913a64078b18897b0b5c03789d1101e009425e8863163112f666b84b31caa0e0225dc8a50a8d12e64ee84b486e701bc1c982d7085a009424b806f003a12cc2368cd719260c2429e82b1001e14dc0a9837306fd125e037845f0726009403782d712da307c210822107320424192826704c2041c39581a6892710b4049448d90d221bc3dc447f9c323b5a16bc2d70ee10bfe26c847b17b107be62289e703de043a16bc06f07220b5c03782ff113e0e5c0858613004a04040be81790862106c591842f0b7e210c2c886330c621b8c363866688eb290c0c942ff85ae)))) (q (q (ReplayFast.packedGroup 6 0xe6c259801319ae3dbc0d488e4830f004c3ae40a38732042a00cc88b021d004e0378019071a0b5c05181870146042c16b8013004a0dcc037802f037e203c4e8849716962d2466d8dd3046a24540dccc45101e06e45aa8e2703fa318a0dcc4030372307a11ac06f06e60094051810b037e274424b8b4b19b6203c22a41bf80260b5c21681bf03de0b220dfc01313ce0b5c21680a302160dcc3a38025005e01bc4e48871193a2d1465c81bf092a39444d288d91b9506fe00982d7085a00641ef810f090a344c4288386837309944954013803201bc1c682d70146004c0c3c613174a2d3403b80bd828605ea009c025017a1a7c03789cb101e028c085801906e60b5c24b8b471696304c6588cdb1aaa22dc2d3886310e23114009818708da1c1c06f80cf0a0230b416c418785ae03fc0b78ba4802721b4433880f004a1a7c4e58497169635542d38b491ba62d446b082970e8e100c60f8dd7157a24b430a843511920c846b483e7035e23cc14081e503d2004c108416f9ce6344c32c816f192502f616b80a3085a02f4309807313e62e9426c8b4d1ca201dc16d8d8e817b0b5c21680a302160064012837300de00bc4e784970e8e2d1c5a88b4b182632c414b8d4b19b602f462289dd059239d422f870701be033c4bf897b1186061c45b88050ff233bc10b86c30c6e06e40988c2d17220aec73488d112963b846d881e4837317540558080830f250c46188630746391c3bd8ed519dd02f603783730146042c01289cf092e2d2c66d8d4b168e32c46098747003221c445b80bd030e11b43838bff01be033c71d82bb15c630b428981be830f042c16b806f01fe06e45d240bd80de0dcc051810b004a273c24b8b4b19b621c445b87f9100a2d1465c8b511ac20a5c3a3802f092a02f44d18d3f035e251447a83e1050a0aec25f81e5025604c40c38c2c837310b42688e7308f2120c6898353126a05bc32c87bd0f76229a05ec06f06e6028c0858025139e125c5a58cdb10e222dc5a28cb91a961d1c24a8e51134634fc1d789450afd028e7c580198032215a041ca550946272453b89a3050a18ec41081af007e2ee200cc019021601bc041887506e60b5c0298025017a321c20a80a3096206e42a189e309b106e605180bd13ba240c75e40a3817a321c1ec845f004a0dcc00c810b05ae020c029806f10ea04d408084a313821d5c051880f0d3e08d448b861302fa015c45b8b7d170e2dec658829719722fac5ee8e1f1345028e05e8c8707b2117c1b9801902160b5c04180530202009403780a30c2627cc4b7817902fa1ec403b88550a11028e3ab89c1094621d409a81b90e0e2d1c5a88b4b168a32c46b08a191a9632e471d8a5502d60ed44ab89a50a22028a05ec019021601bc041887506e60b5c0298101004a02f407a85430607278c49b40f590ea014c09a842d00e609ec3a381b9092a342c5a882af143231cc189830905860da205ec019021601bc041887506e604d408082d7004a128c4e0875706b203d4407869f046a184c0bc817d00ae3b1465580bd0a1a31cc45b83031d7a32245bd4235804a01bc407801902160dcc04182d700a621d452d40f58eae2704251802500a621d409a807303722d445a58b451ac228646a58cb9050a29540b583b512ae268c4d281af0a222514051c8f9007e2e72041c85705ae028c6438415095a335c00c80830685028e16b8cd7003204040518c4501ea307c26840f58efe0cb45de40a3846a0064085837300de028c40780f4846b006408082d70a1503d643889c1004a382424b40a385ae335c00c842d123e020c7288b8306fe17341a9401980de0e4c42b802500da0dcc03780a3046a049400c853901b205a451a8a37182633246a28dd3142e163c64383d9086e2424200880f13961a7c6da8b631572169c5ee84e7085203d412284f3136a06045cd8d1d17ed100616b8415095a335c012837310aa24045b284011a2910de06c812500da05a451a8c13142e28ec5c28a33197234cc4e088710eae255c05584370a22144c214870d09e62d044ce8945057622da2c7c37301b201bc092802500da05a451a8c13142e28dc6e98d4519920b5c2c78c4513c609ec75d880f13961a7c5b1840315722fb459a892c8b1f0494012806d01b205a45198cb91a6634644e0887112ae144421b8757024a00944f98de9092a39446db8283134a0ebc1068d168a7300641b98235024a009403682d700de04242438839171a1c9440789cb0d3e099c438875704d608240bf88b7170e0a5c6b081eb050608fe201849518a900661b98235024a0094036806f139e125c5a88d2d02d203642438018846b0b5c66b823f046a22941a589f8886f272c40780d900da238a11fc43705ae335c2f9823586e608d406c82d719ae0094036823f02d2045c67c8b831c9908fe29c806f047e272c40785f48a7301bc11f8373046a028c16b8cd7004a218c3bf8c1f0b1e094e432869f1396203c06c806d02d228d45198a37182634646648dd3142e2f747b984e50936083413e81d5048908d616b8cd7004a0dcc084848701e208fc21b85f90e4a094c133823517061dfc29c85e2886f01bc11f89cb101e028c2d68ebd0fb609a421b8203168e32c440e897f118a2ce22d6c0250d3e01bc4e5880f00da0dcc6e88b47196209a421b8d0f12fe25ec2078409118a25242c640a385ae) (q (ReplayFast.packedGroup 6 0xe6c0c340c5804a00bc0188863034a01bc00589d1018a21546298745193a2d1c5a88b4b168a32c46b08d4b19b632e409381251c1a39c4134814d0842307c728843508ee0c9442b8ebd116e07b43ed815b041211744a1860d12e9056e0058013198609fc0d681b111ce20842ba8d7b12e9053601880c5034a049c0928025005e01bc42a8c53193a2d44696800b0b16015c0b480d910ae121c4fb8ebd09a62f6c7284127806221546298cd7001601bc00e89f7024e307c5c18bbd02a60caa093c4b319ae004c26985b1029a239464940c58026183c0488f6d06f615ec4874031834a01bc00589d1024e009424b8b4b19b60b0440888b7018a01bc16083910026183c01881a510e2311416f813d1636056a16fc0130c1e01bc0bb8f8f16350b060628013057f183c16f41f9880a0b020adc42b0abd049e0c380c580de0e6c03783931bdd02fe66b877f183e06940098e4506e60d240ad40bb8efe307c1874031834a01bc00589d1002614340188567017602fc30781270e8e00944858b4b1a96173c2e8887510e2045c0bb8b1b00f203147c78cd109821fcc1754127830e02fe037839b017700c400980bb0c1e02447b6804f017e003c1588f711d7902ee0378ebd0fe60e4c27a8ebc806300c4093802503f2215c75e88550fb61fcc0058411005e01bc40881a513a2004c1c88187017601ec3a386571bae37545a88b4b052e336c45b886710e20c843dc8b6517320afc08b8d110583339447d41f980de0e6c018412780de00c4009839b0c1d00c600580130582210c75e852d0fe614c409388e5001e313c64984ff056200c42df8e7903f1049e00982c105be3af43f9812700de0e4c1b9c32713f10b0609380130c1e155475e87f30a620b042bd800e858301bc1c983271afe130a093c0130582049c16fc09102f9049e01281a500de21c43a2850d00162744009890b1696352c73885d7022e049c6f182af05be239462f42df834a143403788710e8a002c4e8802512162d2c6a585d7024e045c1938ebd0fe63342160c1a500de21c43a2850d00162744009860f0aaa00944858b4b1a9639c42eb8117024e378c126ccd71afd0696037810b0736004c2fb810b034a1fd403f852b02ae09342f78cb505820ad46c842c18026179a126c0130bee16aa0abc1571b4a05520d2c1a503df108c03741a58016004c75e85290bc2069464c866b03de1b1401241ef802617dc27d85e71bd616fa0d2c0131d7a14a42fb80f51cee06946c8413780260b0207ac0130bee16142c388e5189d002e00981370016182c2fd400b80de002c1c68857001601bc1c681ef0216002c037887506e6061c09a8025005e2d4c5a58d4b0e8e175c28683910202061c009860f021604dc4ee800b00de10b404880f515b6089c7b78c87090223a416f824d12710dce00581ef02160d66009819b0eb90cb6032805916ed04de09b832d186207bc009860f0e222c0c33a867313e61c7439186b90ab6321467884fd1d2904de00981ef0c1e04dc196c1ef0216002c0378873002627243a28025065a128c09a849716a22d2c5a28d611a9632e4142816b12ae37dc0d781ad0fca3142196c18703df3cc400540179d021fd2005c1ef00de0e640058017002607bc35c806f05eb0e6c21682c4802f07bc03780171c1d085e2bc80c7167d07be009800b0d72182c09b8c310b6610c4217401780de0e6400b41a9997234645cc8d69041a252414081b11921031e2508d68802f227c00589f300261ae430581a9085a335c2998cef06120f4c2a08b08801701bc00589bd139e2724063400b8016279c00b80c7988a07bc46a84ab09a63a84629892f181d005e00b800b10ae01bc0d480c70049002e03781a9004a005c0858497168e32c403d8707001611b44bf88c305ea27741cb80170026183c085842d01220d246498217169a2ff429d81770abe13fc48742f5801601bc0d48025002e031e08584971696352c0098397085a02441a48b4d04c9002e0638d6b018e2774622801700f61c1c0d480250216125c5a38cb10026002c118c4d30a32321c24086a7120208c2005c9dd0026002c21289310d4e08c669789b2818f004c00b823500f61c1c03781a9004a042c24b8b4b19b62d4414b802f10e20bd4063812b046222dc06a82fb1292241a118c465120e0bec45b40c7802e042c0378871002608d40808b4b1a962d446b0807b03521d1c30785d50ace0cb463c8b1b00f2243c19380c704120a0c24a819d16b20e1411887bf0dc23bea196c017020209940d442f580de0b5e17e88b6857f2b645a88d61168e304c012805700be019c0bb8d5f022e082c141827f198612940e9846504910996009860f021601bc0bb8117027a255c2158a8e846b10b4171407b8026183c7818c1100f5005e0378399002d06fe3bc84d9095a043a00bc1a9004a005c06c802f00de004c54c89e716a60e6c5a8842d19ae34b47b7830900ae23941578169064e3944511401780de0e6400b40e988d2118c752401780de0e6c0378857139e121c0d48025005e004c2168cd7123e06fc1648f6f061239443a38125092e015c4728e17168e2d445a58ebd014232c469682971ac2352c3ed87e904d205a41ed8e710c2e06ac0d681b11a2a03a429183ad002e2bac21a81eb1dc22fa20dfc0130bee215415f8ebd0b1614a417a88e48353061c037839900de) (ReplayFast.packedGroup 6 0x3647a982b3177a307c1848d1306de02fa06cc4b319ea02f417483810b7a344c15880bf990e31ca05ec00b064e3294192834b1caa0d1c0078859183e344c3e783111c960eb2057cc871a2610541a14075977a307a037c00b0ad6251455d4013802605a2018c00b0d3e138430a8d851b19004e0058a35146e30fc6648be519fa3a22005c06f00160e44037800b00620e4c009403180de0e3400540178d2e1ad2009c013012200c43058074801700c400980af002600c430580171c22004c018860b0016005e00b80ef169a01ee58d80bc80173e2c0058101002f004c018860b1831002e00b806f0016271403d80130062182c085812501b21d5c012839b19ae05c45be8b8716f62dfc6098cb11a5a35846998cb91ba61acc0b48e7102c2015c032850d02aa285c0a781870fee200c649856317d6307c3408435017e232410b418780f6285c00b875700de21c400589c500262bc4214870d150e26744b8892482ab005c3ab807b08d611940aa8dbb1dda09fc61681b10aee061a0b8c025002e1d5c03d80d9024a01bc438800b138a07b40b887f7032a05a451a8a33146e304c6588d191a6632e46648e7102c206945f5864f09361284308807b0016251425f87290d1a2f746b441a5802e01ec005846b08ca06940008005035a14740aa86d10b2230bc77641a580f6119423580170eae01bc438800b138a004c10b800303021b342be89451ea2268c5708ef0832b01bc005801700f603644e280250736015c032805919260c2c2018c1f054a10d40ca88c908d6060c4fe83c100fe279458a8bc714d605844bb82451042082c1964195801601bc0b887f7002e21c40f680250eae01ec06c812502aa3a946b48dbb0af2383458a8b1d182638846b0827f0362061e279811482e301bc00b88710016271445b4155802e1d5c03788710016271403d84a111e22cfc6ac89a4829f01ec005840f081207740ec8dbb14ce091209bc8ed19d5042e037839b096612f207fc77f183e324c184808b055e3b4a079cce51a462bc200bc06f02160e6c00b40bb923a241a051c8f113fd005e00b8031002624443ac871101e602ec07f80a300dd02ee00b8031002624443ac871101e6160c085860b00de09741cc80ba802f004c018801718621d7c29381ef0bc1049e0f081e30227265c346884c802f042c7c580168213244c799410584ea09dc32740f583be077435a40c584fe266c13e407f942e30ec5ff4017802e01fc07a80c481ff160c018810b0026182c3fa852b056a17aa07dc1191809005e00980310c16005a07ac0310ebe049c6188112818b03d400980310c16096c2df81370aa2178205fc92712ee25146cc40bb806209543fa80c502aa02ea03fc0f500620954009860b00fe053c1ea88e518fd01ee03780bf00f60e6c07f407b81f604141ac807a820b01bc1cd80be81f703ec01887250026182c12a8759012a049c082891109f617742ad40fb80de02fc07d810902b60e6c03d4109802600c4392860b0f52244403780bf044636bc1334107852e079a07dc0bf113e042a079c0130062182c488858304b616fc2a785ea817f01bc05f80ff0732042205fc06f006202fc079815b0b2a0e640188013015e03cc05f815b01f615040128725090e099c13586e712f231cc083819482b736940cd40fb802600c4392860b0f5201bc2ca839900621c9407d80130d421ab40128487049a262c7288c1f18a903ce01880bf0e4a042c6d2811301e5049e6d2810a822700c40098759122203d408240f38062004c0798583122203d2079c0310e4a004c12d80f281f7004c01889110c16156447240bf80de02fc1cc8186817f00c439280130c1604242438267044608844888c1f0f520a3c26840899a263cf2018c06f00620e5c018806f071a02fc009809102b6022407d8b4d121e0b6c7828b648113056c09380bf02161d1c0128013012201ec037800b13a2125c5a58d4b0c1e05dc08b813d121e10ac00881710226004c048860f011105c63a3806f0016274424b8b4b1a962d446b08b471962304c017803108da1c1c06a80cf12fe14044648b3f08820a4c0b885d50bae1b4c41081fa82e31c1c018846d00de002c4e8849716a235845a38cb10e8e219c43688b302e20f9c6eb41138ace2a3c2e840898b7e044c044415b824e02fc085802500de002c4e884971696352c0ad80fb00260244307890f02f5056e0938013012209920a6cd4d0ba903ce07985e10a4e17a2082c0130bee07bc2df84fb09fe13f408285ef17461922093c187017f3e2c01840bb802617dc03785f1196a14a4454407f802617dc0f785f0806301bc0188101073600c43fa80330202042406481a500de002c4e8801300fe009401781270e8e049424b826907262d1c5a88b4b168a2dd416d8c131a5a0a5c6b08d4b197205a403280bf1c1a02ec0a687f710060d2418585790806307c1598bb5086a314c4fb82170306091c36681e504e218ec4d1414d80de002c4e881a5004a049c24b8b4b017e3d9a05dc06f006204040d28127024a032400589d1004a125c5a88d2d02d21fd41c982db017502fe037803102020694093839310c621c405f4127806204040378393018b1fd4009807f05b6054c6bf8d53068900c60378031072200c40098f31057d00c6012802f0062218c0d2806f001627440628811024e1d1c7b4412780de))) (q (ReplayFast.packedGroup 6 0x251416f8e3b00de25d412284391192037406d846e87ab00bc27a437b92b62bd21bac86705be174a10bc34d0e96251c10b8a6885170e6c011417595d21d020afc6dd0dc205d2011c09702be145c01183d5004a311c7bf88970966151c67a8d13001e0304427415f8a2e0a2c04b80250316039c0af89f5185623046a1838310520ab45b4842f09661f4c26c8c1f089a112c0a785bd06f6022c185415f8316039c06e85170516025c012802f051e0a4421f8b4716a22d2c5a28b4905be32c46968d4b1972374c0af846d0a0216141ba415f83160a2c1488b471bf6025c62384b301ce037428b815f080639cc4b68d1308be324c184808b054a16f4783834082bf0a2c04b80e7031603741488b47187e15a45a48dd3168a32e45a58d4b16a20a5c6968025005e0a3c21f833105be0d3462384b30e8a145c35a87c70b0a15fc08b812102ca07a40f581ab02be0f9471c8e348b0b0cc416f887d0b9630cc0e1c67f02d105d62f8829b196a05d40e1458391ca2fba2bfc5d50bae0d3416f8b1f0d69057e3a28d3f1346057c47889471c690a2e14580971856009412e84b70ed226c448886e10dbe0a7c14e893f0097012c1bb428b851600940c5825b01b600bc04b84f5168e304c61f8cb101ce11b406f85690a1214041258c37087e13dc22286d7015a20ea2bec1831b750a2e4f08097096e0a2c78e457b85be173a2bcc02f03d115c65c9862d11de24ac2b889268a7b0efc493443f8f223104122418b83160e3c0c58393087d062e0c5853d073615be245809713d612cc26b418b8a7a15dc21f801d13a20094017826907321e445a88b4b168a34b46b08d4b1972062c3a38125050e15e406b81670ca615ba2bcc1250d6605a4032856f824a21c47388161011e0b7c1988cf71abe2ed45798f5112b2126c2228282850f275c143418b85ee03c4472837d0ade2d0c007818b05622d722bbc9ed06f915d60c2869703d515ce1908d688a7b14f41cd85168a7b14f421fc0971a410dd613b8c131cda036c1278c370e8a0dd40b485d70baa01640ee8b1f069a2bc472e437581b609dc609824b0242046c6168acd08fa30cc52f8adf11da13dc69f843f06e915c63e288d2836f0a5c69680db02d207ac0f481210302319c61681b71d4914f61c9853d138a26f41cc82868a7b0e4c29e456b8fee200c619453d89f209dc06d8025005e00743c88b5116962d141798d2d1a9632e41cc87490d6612245ba856f09a2100c60f84350ad604944388e7102c2023c29e833100ca357c5dc8af30c763d422b5cb750ade123c2e0856a8adf39442668bde8ad712242b584d086030abc180456d8eae04944388d33197239c40478a87133915ae73d818a86032d740c5410d85620c0471f810c8a7b1d5c092887101b605a45198a371a6632e46648e7102c2023c6728331120e1a5c4268b25176e2b5431d8f51134606b479d8ef0850f122443b8c451d76307c4b0848f18a639ec75f409f8a7a027a005c28700150d461a8800a84e709cc005425184a2002a1bac375001515a6300800a84bf097c005437986f2002a0cbc19700150a46148800a811f023c005455b9d92002a1abc35700150a6614c800a8ab33e440054555984e002a2a8cd730015153e72f800a8a873c5400540b38166002a088c111001514ee42d800a85730ae4005453990ba002a299cf53001514c6711800a8a5b3d7400545298e16002a28ecd090015146643d800a8a27380c005450b8c7a002a284c63f001513fe40f800a89fb2a3400544fb9b8a002a27aca7f0015098e131800a89e736cc005412d825a002a277ce7f001513b6742800a89d7214c00542ad855a002a273c9690015138e743800a89c33a2400544df9016002a261c8a100150436086800a8983349400544bf9702002a04fc09f001512f6312800a8957187c00544a58e6a002a220cc8b001510de5f2800a88632164005442f90be002a215cdab001507260e4800a884726e400543298652002a20ecda7001510062cb800a81b7036c00540dd81ba002a1e0c59900150e1e384800a86e7137c00543598dfa002a1a6c56900150d2e37c800a868f1bdc00543458de2002a069c0d300150346068800a868715c400543318ada002a066c0cd00150cb6275800a86571384005430f8ade002a175c57300150b7e2b5800a81c7038c00540e181c2002a160c4ef0015035e06b800a857f138c00542b589da002a072c0e500150a3e381800a84ef1c1400542758b36002a132c59f0015096e387800a849b2fe400542458b42002a111cc650015085e3a586d7134507ee65c815f0b5107be58b8d4b1ba62f444d441e780162f3c3cc885283c30d341bf41bd81b20e4c62380d8836b338c23741a580da00bc0f541998b4a002a0cac7270f59061e00584e109be237a0b8c2af0839055611781b481b3036409cc3990027063c690800b004a01b406e869f0392004c3818a7f1b4e2d1c5a88b4b187e32c469682971aaa18042d0816909c602a409c8121007600e42a581e90ffa247476881988273002c2d080a9159a28bc09c8db512d1004e00580250d3e01b425989f506fa350c26c83830e1e100c60f844d089603bc0a78117002605a46b38db4829f29cc1bf410b870a19641988a12820330cc53e8a4d171206f41d083e9125103be12a8159053d036606c801d01cd036607380bf8016) (q (ReplayFast.packedGroup 6 0x1bbc1348347070e0f045c68db102c213f43ab8b1d0412358a0a7c16701b603340928399029e054c5318351035a077c5c688710eae22dc5c38b7b1ac234cc6db827f011e081a0efc02f0cae1d1c30b415381b6035c0928a8315a6054c43888b716fa2dec5bf8c3f196234cc65c8dd307ca39c40b0808f0802077c61988c50f9a14041db82a883bf1d5c476851b0afe26720a9cb9b171a00bc32b874716962d2430b8cdb1ba606c445b886d175e0b620a7c39901b6121c06680c9072622cc0a78351006602f463982af05620acc72885331e960e120a7c125152a15ac16f811b171a25140b08b151962209c71d84390635046e32b87471a6902ee01b8125004a062c011814f04b602ec43883e30662054c08d88b70cfe38c45c341538046062c01b814f04b602ec1f18331004a07bc09287f7100615ac56e867f02d228d45198a37187e34cc66481991ce2054c00081ad09ee1a5c6e040bb8046062c0128037029e096c0f7812507260e6405d823906f605a433f820b066209145888b0b14e235840588dd307fa091c18e818303a6077c0ee8a931ad209f41f3892a86f708e456e80bb0046062c0128037029e096c0f78393146a28dc0c68a3b187e32c46648b4b170a06641228657116e0d3419889e30cfe0dec1908501065a117c4268ebb080633921bdc25b187e066460983fd176a0dec0c082b51e72049a11cc0bb00460e4c622818b004a00dc0a7825b03de049411c86b302d201941fb824516222c2c61f8cdd14e2374c5a38b7d17860ff432b88b7132e278c43182d9118a25d46c1892487ef2e6c5db834d0662357c574837b16fa2e8445b886d0b86171c16c88c507ee189c34b8bf687ef2e8453a8d5f0c5a36c43468a2504fe24b4479800b1b750dee12d8c1319620ff44ad837592ea231c2ac41ef8f6e219c0f74239976e096c51a8a3b182630fc6588b8507fa091445b84c1069a0dec16c40bb8316053c12d8037024a008c1c98399004a22cc3fb880303de15ac3dc8729152e2ed405d81690cfe082c1988245162229c405883fd063902ee12d8125146a28cc51b8c13187e32c46998cc907fa0914047895b066225d433f891b017507be09282df048a2c445838d2d14e234cc3598169011e0dd41fb80650a462bac0038a110387082c294414f806e0494012828b0316008c0a78269068e0e1c5c68871038622dc5c38b7b16fe34b46998dd30d6605a473881610ada2a1c198894912e219fc4cb8924838700dc145814f04d22e343ab802310e2062c1c38347024a0e6401287f7100608e42b58d99109a296434684950942126c62a840303de1fbc0b08bab066234b40e14239806e0a2c0a78269171a1d5c011887103160e1c1a38125004a251416f8161162a2c746a58c3f1a5a2f441328169133a01944778502829f00dc09280250316008c0a7887107c60b7c1988239116e2df45c38b7b16fe30fc6968d331ba6066435981691ce2019433f865f1abe1ecc574842e8473008c01b814f07c60cc416f8125004a08e40b4867f0ad50f8e0b08f83048908e601188030fee00dc0a7875710e20494012818b146a28cc51b8c3f196234646998cc9033209142a38e71011e0b7c1988a630cfe054c0d682391b6d054e61688e7003606c434681e2829f00dc09280250516062c5c6802f0cae10fc5a38b51069a0b7c1988c3f196234b40cc86b302d2019433f8d5f176e2ba403e84f70ab2390c702403780460e4c1cc80250516062c0a7803701b602fa0a7c3930732096c05f403780461614438839307320094145818b006e22dc5be8b87182630fc6968199048a0d3419880bf0236298c33f808d02d20484616411b8046062c43888b716fa30fc122833105be0d340cc8b7f1ba62e1c6968cb1004a053c0b4806500b2046a0a7c33105be0d340118871031622dc5bf8dd316f632e45be8cb11826009409085c50b92046c1608e6d056a30cc7768d990c9e0f8c55a411b9abe33dc574842f065a381428b8b24806f008c2c2887107260e64012828b03161fdc40180370ad6054c05f845116222c1c5388d33023605a402c867f0662174c2ea875111cd046e1c984b30732045c08d8121015e30b40498181183e105412383250412053a228ca63072612cc1cc8199048a0d34198867f02d2045c09080af185a024c15a8403183e108c21a868d043a37e20a9c023006e15ac5318add10060e4c1cc80250516062c51a8a37182630fc6588cc9033209141a683310cfe02fc04684f70d2e15d45f5852917ba102423282dc811b006c0468886817f11440a98e49017d00de01187f70b0a21c41c984b30316206c4a282df048a2c445838cdd1a5a34cc65c806f17860c4c4ba8b59118e244c08b899d06ea05a43a8874b006e281a2c2c023072612cc1cc80250516062c181802f07aa2d4414b85850192036c0b38d408b0b062c011802505160e6418183d51696336c5a88d2d168e32c461f802f051e10fc1a682df066206642c288b710da172c0b4806500b219fc2738bb7118a396470245858046062c145839906060a3c01283d5168e30fc0cc802f087e0cc416f8b51052e34b465883930fee200c2b5876715ba19fc5d9816900fa13dc00d81eb0196100c151457f9292368425089a488a312cc1518c1f082a11422a3cad307ca15aa28bceed08122bc2217cc3309ee23b431c43e590e2) (ReplayFast.packedGroup 6 0x17fc0778a3514a62df45e686b3116e1fdc0ee856b0f722b8454b852105520b0c1228b1114e20ff4058c31d016201940c08169048e09bc6478104816330b404e820b01610b0e2b58ae304fa1602154c74f128e01fc4ce846508d604da13ec56b0fee2e8412d87c30142082c1a188e50b0635e42828403183e159421a824d8d0209344638529124e29bc4788137178a11ac6ae424d9b3221340d88755144907760118863031603bc5be88b7179a0a2c01b839907261704081825b011200e44a281dd045b091466e8bc30b1225d423588c71226109c79941dd831602244a2802310c603bc5be88b70072009451a86b3179a0a2c01b839907261704081825b0f860c3c0518065030205a408488c70d2e0ad44ba8a21178104264a2825b020a091c5378bc51c7625d4235810881470bac41289450fee096c6168a8b05a6028c0cc8cdd157e2f0c2238e3b12ea265c2358eed12263bc44ff40a385d6357c5748c2d061e096c0ba84f7178e189c5388e5d07fa11ac77689971de2028a077c18b00460a2c01b839907261704081825b10c6022401c8025182630fc1228199045a03bc0018065030239b415a86cd08d633fc2c0868d0c462b8c77840ef845a008c0c58c3f051600dc1cc83930b82040c12d819909ba091401c8c1307fa00940448e8d0bfe0acc3e1886301de1acc0ab80a10232082c1a188e502d2091c294830b0abe060c0e981dd1b3213dc161850d15be2b7453e89050ad63bc41f587e682af357c5748b0502ae1602077c22d0046062c61f828b006e0e641c985c10206096c0cc8cb118261f0c4318089007200945198a37147634645c288b70fee15ac3948add01de070e0e184f6845b008c0c58c3f051600dc1cc83930b82040c12d82450072304c1fe8cb10f86218c0448025128a38ec187897508d6231c11680650302091c11b8169047309bc08282c7024d08de5198a3b19722e147998913098108b60c58023051600dc1cc83930206096c6588089128a25d44638c3f048a0c3c0cc803918260ff43e1802502ea08dc02c86b315be2b7451b8c83132e33246724103856603c40b081030b0502260118393073200dc012828b031631144528b43045a096c0a888e5001e0ac45ae818d190e08e401783d5087e02245a3423993c61d9412683a309a6259460f418d882a2f22044c18b00460a2c012803700720e641c9818d0d6622946228b4302a2003c008823901120d0c2b3822d041623941588b5d04b6304c125845f04fa17fc4f187650bd621dc5588d6484fb00e40c58023051600dc1cc8393045a096c012818d0d6622946228b4302a2003c00882390112082c609824b08be04640b4824703a614a447282b116ba0f545a884d11ac2307c13f83250e8624ec5928943136a08da11cc02307260e641458037188a22940a888e51686003c1588b5d031608b412d8025103608e417580ff048a344c61f8c87168e0f54126415182a23e32044c22d04b622946228c2d1abe2de42b58ae9160a02241228b11161630fc66e8a711ba62d1c5be8bc307fa0f5445b89970bfe278c3b28885074635943ed87e1128624ac4bd868108be1e9c43b86df094a18bc4864089845a096c4528c451686159c2c086d3046e2d1c5be83d5116e17fc4f18765110a17ac6b285f10fb6149c0a8890d11ca003c20a80888473062c011828b006e0e641c9822d04b600e4012818d0d662294622881b01fe344c5fe8c87049a00bc1ea843f16a2134414b851f00ca357c5748238849b17fc4f187650746134c6b28c1f121a259c293824c8473159c4108237168e0f542ff89e30eca359455885ea846f32c41ba422d914a04720c6c8a5188a28d40c68c3f19622d2c1ea85ff13c62e343b283a304b635944a1824512f6159c22f85eb10ee149c20341df81b6058607888e5023a170415980750621055e3148347128e1562077c0250cfe03ba08ec48701fe0b6c15e8e49017903be5708ae30046200c6648039006e00940c580ef023a02742908161048a06642c0801b128e25d448d891d03d503be3dc8ae115c603bc000852102ae05861a383871b322c940d8868d0eaa28e20abc2450b021d3c4a386d10daa25d40d782831192126c69c415382a2055c00740ef95ba2b8c616850b035a1b442c040bd817a31ca035c5810c5618a41124039804a0a2c011818b0072036c05d4039806e0094145818b0046054c1cc839302b212cc0b081df00d605a41038863015e00e42ff80ef12da307c505822d060a24446244039804a062c12d828b004600bc1ea89f7019610fc5a38185030202a461f80390331081e259865905d22ff419388e5046d00e61ea8b4b19b62d4414b81ed09ee02bc56f84d308fa100c01c857880d70a2c01b802307320e4c0b0815919f212cc0a9802500ae2d7411b88630b82081c03585ff0886344c16d81cd0fa2394a11bc4b305d2349c652842117ce1f02103c0230316096c01283d5168e30fc0cc8b4b19b632c4609802f087e016403288b703da05d42b58add0cfe13dc056852882eb251417589751abe05d20efc4b302b2096c51a818d182630fc5a5824507aa159c2ff8255088603bc11b8cb5041214ac12581cd08be10544b6416182b233e42a988a508420ba41938d7482a70094145818b004602ee1c98399017d00de012828b0046062c01b81250176033406b80db029e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc6098c3f1a5a374c1fe8245033201745778abd125a24ac15f842b119223c4123854f0b75012e14f804b0539000e0018058805b069c045802d0ac1000e1cd800300aa0bca011c27f19ce0a12001c3990006008c02a89cf0d720bd202ac023137a000c4e080551b4a0db202ac023000627044e486b900a9008e01180dd00d627ec1cd806b004603744fd8393000601ac01180db018901ae02c8393073601ac01180db01ba000c04440a398e60dac1844089890e27746228de880d7008c06d80bf0146369403580bf0046000c06d8088814702fc01180db014502fe1c9839b0046036c00180dd1072009401782631696336c6a580d7019a03240b080bf10e21d140928e71116e059c3ef8617035a06c416740238046016204ac2e70799008e04a802303fd02560018023012903164f3837c8163236429d409593ce0e641144055873610b45948054804702541c7802280d7000c4f883951bb1008e03580230147000c4f8809703ad02560358023000602264f88097108d01ae1cd8023000601ac1c9842d0a5e0b22035c003004601ac4f9839306f901ae0448871004a008c001828f005e0a4421f8b47169602ec16f8c3f1a96336c738806b033102261c98003085a008c1a483991c92058202cc003031d00e65c78e688047000c011818e806f117c13d40238046000c1cd8548804700940118871006e096c001839b07260f2c01782910e8a10fc5a38b5116962d141a682df066230fc6a58cdb1972066445b80650fba1f7c4ce85d7129204840b280cb0306319c0db81d5144d008e01b825b00060e6c1cc8393004610b40ac84b3005e2d4c1038cf9015e2d1c5a885c115f20c2461f8cb11a5a1f0c02b88e51a260dbc0cc816918e6032c05a817f030606140c082b709ee0eb44da845d171e250c4688974806f009412d8003006e30fc6588199007204940f788710eae0e6c1cc8059092e2d2c6a58cdb1ce201ae45b87df00c90166001842d07261ae44f98cef190a230c475897f08be37a424a8e51134a0abc5ea8af91a5a09b201cc25b006e30fc0cc8245196200e4431886b10ca0162032c7c716d50166001839304b60e6c1cc8023085a03fc59b87491a260af45a88ed915f234b46b0849500ae03ec0b4823b186a14c201cc25b006e30fc0cc82451962304c00183930736008c01c8b370f6e1ed471d82eb097e206411d867f16d900e60018393073610b40118b370e922d445a58b451a5a336c65c86b3116e1f1c5b587dd134a125425084d108be39b4125857d049d00de01c800304b62d1c59b86b9162a28d40928e71073605a4286842d13e6015c2b08cef006e2be201cc25b168e2cdc1c98022806f19541e940238bfe000c35c803707360e6421689f319de321401185c101fe2ff476340378bfe000c35c839b073210b44f98c8519de008c2e080ff1a262ff47548e911159008e1598f470479000e0c580030392272c04b40038316008c145803707320e4c00180c903bd000e0118393073200dc145818b01de047404a8cb1187e304c04480250316008c12d82450332000c4358865007218ac314894712ea23141128c328073008c044800310ca22cc435818b012a30fc12d8199048a00e460983fd006e0094032858116022b8c3b3899705820cb40ab8cff00b203ca032c25b07fa046410580651466346406281b1035e0452032c25b0416091c08c806b02d22eac0e98d610189000e011818b012a30fc12d8199048a00e460983fd1962022401280030f6a251471d830f12ea11ac46382370d6605d4032818102d208e412340038046062c04a8c3f04b606641228c13011200e401b8025000622dc5c38b7f1a5a0a5c6e986b301460d0c366818102ad028e01c8023004a1acc01b80951826062c61f825b048a066400183fd011201ac2c08157160201940c082b5143e06c4093406b84b60464105816901ea091a001c8030ad62b8c56e806b0006070a04ac0ef00460e4c1cc80370516062c08e8bcd16fa022401c818b0046096c0588865128a22dc116802316fa062c04480b110ca22dc3da8037004a00e45a383d50bfe28d43598bcd01de0e4c1458567061e028c00880650302054c0b485f1021218dc04a40b18316096c044802307260e6401c8025020609145888cdd14e22f0c058886b116604143a78947041d041612d83fd1742041408588c512ea264449189250d2e044a085c25b07fa28d43598a5318661ee4616867f030239b40b4846b04de3cfc69c40b184b609145888a7107fa28d43598bcd16fa294c0f688b70fee15ac3dc8a970161040e0c5825b0072008c0128a350d662f3404481030c5618a43a7894700fe1194235810b018e23144ba8bc714e2153c2508df0818f21ac20f80c71be9042e5e68b7d03da0aa2081c5670316096c01b8023004a00e45a383d50bfe28d43598a5301de02241c983990516040c43588b3020a16045808b050ece2b3454b82c1002201940c0831f0332054c0b48b11157e17c45388447012a09bc31b8126820b2e8453a8a350232082c0b480c503b6076435a410384b62d1c1ea85ff17422df40f688b70fee15ac07f8ae315c2344c5fe82bd0b02148464380a1041609f447285831af21f042018c1f084208bc21a84a7021600a412685d881df02240118393073200e401b80250516062c43185c10f860acc081825b1d1a) (q (ReplayFast.packedGroup 6 0x28e04f802508922dd4036808b13ea1d5c438869f101e22dc5c38b7b16fe358465c8d45181226942d3835711e20e9a04fc003004a1194235825b094235a404b80a3013e11240cf8b37168e2d445a58c3f052e336c6aa80a9010e21c445b82fb100e1fec17e890701a20152054c07110260a6420f8a5a8147000c250890515460e7204fc003004a1044250846504b6204404f80870eae21c445b8b7d16f62dfc6588cb91ba62bc423f88ed132625d446288c71af6108c710409f902210442358465094235a4778869f00e2370c01880f3109a107c45b864516fa0d0c710408b8006024430c85a302f901b6001814b0c0e220a02dc387068e18b2007c54312b5000e007818f0732000a02cc0b11ca1004e1d981928007016c001801303fd000e007805913ba028c00184870969000e012808b005e2d4c1cd800280b3004c007805900da27c46ec406d873601642438013001e124a02cc025011600bc1318f5b0007003c0c78003004a004c0de809f011600bc0368b511a5a036c0b480cb0302045c5a58d55168e30fc1478393048a02a402c8121007633e457d854a80b32d1c61f8a2d09c21fe4277401380b2004c2438097001e0e4c1cd80bb885a35b41ef40598026022c05e805902c6035c06680bb00161d2404b8003004a01b41cd828f005e273c3c88b451972003c30b8d1105e2126c03540598176002c1478025005e000c04b89cf0f222d4414b8d2d168e30fc036819902d2016415f83731d8611d40f140bd812e004c243800f097102ee012800300da0a3c0178097139e1e445a8829703d206c40d681a5168a32e45a38cb1001e1d2402c80cd01ae0d4467b80bb1de20bc205dc189077230d459240598e9200940d881ad051e00bc0018097139e1e445a28cb916a234b45a38c3f00da13cc0cc816900b20afc1b9811904f21fe44598b3b1345004e04b800f0512009404580db012e00bc001806d001e2d4c1cd8393168e2d4411d8b2d182634b437a801302d1022e045839301cd028e007818e8117003c224406b920a2b24209401384b6036c6098c3f196239b41228e3b05a1003e007838b0115003e001806b001e022c1ca8012813b1cec10a409393be1da43028c5d1d6e1eb438a866f0cda337c45d408b801e039a044cc45112a136426b8d030906121c1f983ef19a626cc41b845880d7003c04b40559ad2150c394400f87260e6c007801d0006009434f806d00aa036c06e80d7019a203c2bb828713a229143a48b4b19b635545ad832b116e058c43588651d36185a02ac00f00aa07fa02ec9ed1a850156007839b07260e6414389c50006009434f880f00aa0166001806d00ba12f46e88269087e2d445a5806b1631015627c800f801e000c02a80c9073606f202ac003004a1a7c036800f00aa272c407839b07320e4c0de83031bca12f41ea843f09de159c1eb400f804a000c02c808901ba121c06480551396203c1cd8393171a31141478b19029e218c0788b43001e0ac405e408980061a7c03680551396203c1cd8b8d097a0f541478b19087e2d445a584ef00d7218c2b38d2d1aaa282202cc0030d3e01b402a89cb101e036c12d841d07360e641c9805902d228d451b8a3b187e35145c282450982152c45b85c30fc62ce202ccc45022e048c46e405580d60e6c02a80590726000c09c82a280b300941cd800300aa06f40358111013e0e4c0498191069e063202ac399004a01541cd8003072601b403589cb101e121c62a8e51055e022402c805d90e20494471405980d600941cd839300aa121c62a8e51055e02241d7849500ba0162044c0c901450176012805500061a7c03689cb101e28dc51d8cc91a8a2e145b183570a9622dc195837310ca21ac20f8a9b14862bac0c981e3035a06c429240598006009434f806d1396203c02e816902320164432886b01120cac462841d1b1a0d1c1c38af71aaa30fc5d38265124623bc67f40898232000c34f806d101e1d9c6198b01013a13fc15f8af709be30fc1a3858104c9016601289cb0006203c45b8b7b16fe32e46a28d0116c60cac1b982230e9e193a02ac0030d3e01b44e5880f01b6096c26f82bf00aa016445b8b7d170e304c61f8d2d07fa091402e8169132e02a4616405980aa10240058003101e01b434f80db04b6137c15f841d10ca21ac20f8c331ad20274232825280ab000c407806d0d3e036c12d84df057e10744e580f300aa22dc432886b1866061c04e807f08ca0162035c06b011200941cd80ba811301ac20189cb0006203c06d802500da1a7c044839b07320e4c4fb84cd01b2307c04f8325021a2d7404582e9022e362c471408b90c620a445b88a7170e2384221408980d60e6c1cc80c280d7100c4e58003101e0e4c0358025011227dc26784cd018a022c45b886310e20e6c1cc8c1f168602fa045c0030d3e01b45c38b7f01160a5c6a28dd30e2a1e5c28a40c58006203c4e584030112133426789f7004a01ac1c9879b0f421e9404588b710c621c41cd839915ca307c05fc77f1c920af45de408b80061a7c0368b8716fe34b414b8d451ba607ac1ab8abd125a05fc464826b032603245218ec302d10226035839307360df2035c4031396000c407806b00aa1a7c012406b80060e4c4e5880f116e218c1cd8399004a307c1928435094e0e1408b805989ca11ac129405584b6036c0018b7d170e) (ReplayFast.packedGroup 6 0x70417e840a80a7000c00b809700020a3c0128b37168e32c44bf819f01aa25244a389451692374c5a28cb91696336c665874917d614044648dc700a621c443580c7132a073c6ae81b1101e10241ee8a0c80a722dc32787f7123a12843f74017802e121c051806d020607c402940a381ce000c00b80fd090e009407a844900a2033434f880f0eae21c445b8b7b16fe32e46e980a3070e0d1c05881fb1346193c4268949132e1852058c003002e121c07a80fd019a1d5c051834710e21124028880f116e2dfc6e980250d3e125424d84a118aa100c57885ae8147000c00b80fd019a21c42248051101e22dc5bf8dd316f632e45be8cb100020094280897f1c7625ec46389470c9e08fc7b9408b8c66129200bc01701cd01ee001825b01920d540198428802f000c0008025002e028c059804d0292181c12a817b060e05e41aa80451ec2384c374829a809b203c34f825b10e222dc5be8b7b16fe32c46a28dd30a0225fc4bd8e3b17fe2fac4a48f731b8e223c2048da10a9607642d44017802e11241c8801701ba27cc5768449094621cc012825b000201cc06d842d190e11dc2408757026a0f641fa83f9009a22dc5be8b8716f6336c6588d611a6632e410b897f050a295405589571b5a144468b88cf05d9013641f8c8506121abc1e94017809a0e440268811004a104412d800100a21a7c00b8071189603340588d0f1192032424a8bc7017a29c41fe40518006186404f80ed00f60d52026c003004a000406d80170c32022c048804c802f21c412d869f101e22dc5be8b7b16fe30fc6588d331a8a374c280897b1c762ffc2d3835712920ae42788f728003039c0008051002e117c07f810313ee04161c8800301fa10b42688e65095e0abc0b884310f760f42081c00301fa0d9c26b8e6509520f1c1e2815481ff000c00b887300020094028819f051e066c2518b370e92073c5a88b4516320a5c65c880f0ff2269461089a3128a2ccc5688b9908de0e8400583b911f203ee0d881e48003039c028801708be0e440008d4313ee10b42688e65095e0abc1e887bf0f7610c2000c003002e21cc0288025033e2d4c5a58cdb116e2d1465c8d4b16a2358414b8b47187e1194235828f09461d246fb89a30fba251400081cf101e2ccc68b81a905020f8474b40018e92128c09a816b12ae2cfc142800101c2097c68b405181ce117c00b805101eb0e44029c00301fa036c02980c303461e8c146405181ce005c1c88050816727cc47b405180a2028c00b887308be009403980db0d3e203c45b8b7d16fe30fc6588d451ba6169c1ab80b301e3102465640b388ca3bb405980ef81a230b2028c0e7002e11ac22f8051072201ca06ec00313e6021c35c86190f621ebc36d8541094901461c8887309460094028869f101e22dc5c38b7f1ac235141ab80db026a1d5c59f40db8006181c44189d3161d0146001808701221864026c88302fa05741aa804f009a000c048830b0566144a00bc00308be005c02881470966114c550806d01b327dc073406d800603f40a3817300ae05e4151840309662a84229800d004a028c06685930f3a1e8c34f8bfb054209ac5c381ab02fe041a028c003002e117c012806d01ae025c028828f033e2cdc4fb8b4716a22d2c65882971aaa03640e7807110262c64202854d0532107c1b98b8f01b6002c72740db836a23444a4897481b3000c1478b37168a32e45a58cdb16a20a5c3a48025033e21c445b82fb05fa07ac20283b9184a06d2028c01700a220e206bc00301fa136c26b8e51094e13241e383c504c235dc793405181ce000c00b80fd019a1d5c012806d013e01c434f8411102200c44388bfb16f62dfc65c8dd300a22af432740cd8006052c3038178813f000c30c8c1880db000c00b80fd08be2e9404b806d046a01cc255809480db005c5ba8097004a27dc036808b0eae21c434f880f116e2dec5bf8cb91ba601444d189a5128a251c4a488f11ee6103c0da4051802e125424d84a118aa06d42018e1a802f000c22f8017028e12cc26884d7013e03342128bd913e20c945c1819d05d2011c028811f054206ec2ed40cd8006005c22f84b309a2027c20184d708ca11ac12d8025019a067c4fb8eff040601c440a8b4716a22d2c5a48dc318260a5c6aa8dd30af207ac2a58af112560fa401e82410a9e10fa066c0030966051c01289f5102202c443888b716f62dfc6e980a30d3e18544958137103601bc1898b588147000c30c889c813f000c0a38c1f17060b6c18283551a35005e001846508d6096c012809f0146005c2248097033e2cdc3a48b5116960a5c6b08cdb018a021c4388c09116e032e17d82fd120d031612d8b37169635545a88297168a1d2403880a9080a06a200bc003004a096c20880c5012e067c59b874910222d2c6eb80171aaa23c40e780a91ad1031607380bd80060094208825b1022005c0e7814b0c0e1a7c038817902f603cc6e180c906aa00cc02480bd116e218c05fce2d065102f65be8b87182630fc14b8245080a153a00bc75710e222dc5bd8b7f19b632e46e98217134a268c68088f1128a005c70f40b18006052c303817902f60d5402381e08147000c04f825b08be028c04b8b370e922d2c5a28cdb197202c411a809510e20e7445b89a3154a20143fc894515350256001842d029633e46bb8c63012902c60518e8d012d))) (q (ReplayFast.packedGroup 6 0xf3c4a28949013e304c61f8cb1019e093c06f84f312fe190c734888f1b622e245c8847d120a320c53e802b02621a2c47a8669059a010204fcb7d179a22dc4d288eb107d0046021887100020394056802500fe096c08c8091013e037405981170206004401480b5182630fc658824f03322fac4bf8501077e13dc56f8add19063bc452c40b580862c545478956815b0094021800108be11b4231846900e6056c04b8871008e1a7c40788b716fa2dec5bf8c3f1a8a374c2d3806d01e2029e0748d3904e6016c27540478232027c0a780f70205010e056810d016a010c00080970272029c0a98047071234f205ac0ad021a02d409c80b904b6000423680e500860094017818f0f22035408280b308222d1c5a88b49128a251c4a4805709da304c61f8cb1052e374c35a81e90142037c2b48e0517961ffc39b40b98002010c05680b504aa04e408e80251362041405984ed0172106c2ab8cb4816b025c056c043072e0002053c069016604f40914043800202b40c8811d021a064c0568191021a00041c68001015a064408e828f008600940868b37168e32c44bf802f01aa25244a38945169635545a88d61052e30fc6fd874902e60df407a89f7085a002c05a8057020e0284058886302aa067c72884cb075e029c0be8ea4833f366c7394155804a00bc1ec81af1a06029a058cb37168a32e45a88d61052e1d2458c89a50fba20145998a61171e2e6410d80b103ed02d607a80bd0192048c21f82db17160c34152834080170df44fb842d12922514012828f166e2d4414b802f092a12844ca84d1163211e42418b3306a635a402b800b077e07aa056c173004a010c00080e504b602d401780d50f2210fc4a2894712922d1c5a48c13187e32c46e98c370496093c279897f015a060c2c08b0115960e943b388d10ffa03c205ac025000204740aa819d04aa04e405984ed00ee02d405c8e9d053632d4257867a833b025c0cdc5390001010e000846d0322047408680430327211c4fb838d02f1010e0008043000200942368191021a04741478b37168a32e45a88d61052e2d1c61f8749005e0594234846308be1de407a89f7085a134424a80a7035e06b40d880e91a7209cc5ce819919220dcc70f40a785020a1410480a7032602f413080571b71064e0648123087e066401986d5057e341a0c8c155018e048c083813d0165062e07e810482fb06b40d8851c814b029413a416f823202440344003800605ba006c003001905ee001859c82f3000c1724177800606e20bac00307fd021e001808682e7000c0e241718006089a0b4c00305c5059e00181d082cb000c4404163800631c20b0c003039d0576001855a82b3000c1aa4157800626da0aac003161d054e00185e4829f000c781414b80062c6a0a4c0030921051e0018b3c828b000c5d2411f8006047a0a1c00305f105060018882827f000c0d14079800601e209ec003028904ee00181428273000c0a4412780060502092c00318f903de00180f681fb000c07e4077800601da048c0030121048e0018da28243000c667411d8006181a08cc0030c31045600186028227000c30e41118006186a086c0030c11042e0018c748213000c38b41078006318a082c00302f1040e001890e81ff000c09f40fb800635da07cc00317e103d6001814a81db000c0a340eb8006346a073c0030a690366001813c81af000c09d40c7800603aa062c00311fd02f600181728167000c0bd40a980060e72051c00301f10256001817680d3000c0be403986e61a542a6402b80d20184616401780063bfa000c02b090e00e4000805313e20414001814708a500060018039004a005c0cf828f0002025c59b8b511696035414b8cdb1aaa25144a38949014622dc439887110d6073c04a8071080a0a642a6841f030e35a40d8800b0af1028e0018017012e00041478b37168e32c44bf8025033e03544a48945168a32e45a882970e9200e401587c501522ccc05187f9171e2e6425188730f7226940588d3911f2002c1df80fa81630e840d783e118062342054c003051e025c59b8b51052e00940cf8087033608d417d81c105fa10140f583bf1a7100e6015801700720364029c4871542040c25940398056121c00b828f0002025c59b874913ee2d1c5a280d7196232e42518873073d00ae0018025002e067c147800100a600ac47b89f101aa2d4c4a2894712922d1c5a88b4b182632c414b8cdb1aaa25fc01c88b710e621c40e7809500e202a414c85b4807323dc4f880250f8a00e415d8b3314c6157201cc00311ee27c4012819f007210b40488af90b3a0d3c41840398f8a0bec3fd82fd0e5200e40f540af8016386a036c5a915720764578402b81ce000c0298017004a067c147800113ee2d4c06a80c3169225144a38411102200aa029c003002e00940cf828f0002025c59b8b4716a203546098cb1052e25144bf805300da02bc4398b19100a0aec5998b8f1cd20924127820b01c230b403081ad03c502be001806d00a6009400b819f051e000404b80d5128a2cdc5a882970146296c4388995012a03140388bca8147000c04b8813100a1fe43dc8aad0739025600180950296321c25680ae80db000c0298017012e00041478025166e2d1c658897f033e03544a48945168a32e45a58cdb16a20a5c3a4808710e222dc3e2806d046a2dac3ee8df680db) (q (ReplayFast.packedGroup 6 0x2d1c609809f168a32e405389a500ee0134478827716a20a5c01780b1154a02a2058cbe9081e060c0f2824f035a0384003407784ee01da053c06904ee027c000801d0e9200944858b51052e2d1c609802f093612840538d69155202a2053c40f030607941388248813f00040378069003a1d24012890b1692374c5a28cb91696352c5a88297005e027c68089a51346029c47688f1087a03f41778473091e21041d7840f07720eec56787c11ca207940f5892d158e2ff40d68057101e055c29180bd022e255a037c48910e202c407a8e5119f201ba053c06904ee027c000801d0e9200944858b491ba62d1465c8b4b1a962d4414b802f1a0226944d188ed11e210f403b80a9009a2a945538aab17d22b1c20783b907762f740f2892d005606b440185230af62a6a04fc069000200743a4802512162d246e98b4b1a962d4414b802f092a126c25080b1014e0bbc62a8473091e210420783b907762b3c3e081e5125a2b1c3ed8e7b036209e40d6880f013e0bda058c86310e2058c0a880f5194a041c67c848f16bd029e0348277000200743a4802512162d246e98b4b1a962d4414b802f00ee013405380a8815b09e40d6809e814f128424d8aa5154e2aac5f48ac7081e0ee41dd8bdd03ca24b401581b104f206b43fb809f8a46255a03bc02509d205ca026c331009901be07d8107060101b63ab8b7b1a662e1c6b08a770c761752034c0010061016e1988c090256053202ac02b120e295c6aa85a706ae30b2021c981125501061588102806327b401881bf191a1de2018c9ed09b23a8c20a810e802303b41c2837f04020fec705400d828a031c0918107027602ca005c28f12fe039403b8e050ad10006000800b071200440cd809700861d141478025005e1e1c5a38cb1187e304c000800d01da12cc02089f1006239d2020c04300221d141478025005e1e1c5a48dd3169635545a38cb1187e2d140058001102a01b4078840d0b4e027c5e7400d808600443a2828f004a00bc3c38b47196230fc6098001012e044407684b3001a00c62368bff0a1225fc4a48064802300040cd801100b6010a008c19b13ea044c005802500860004020818f00221bbc12d87ad0f6219ac36385410c9a039c0b34011804a002c000819b008201c402180110226104434f88150062312c463805512f62f0c5dd8bc11aaa374c2d3819d00da03c40f380ed0192041202ac945128e1ad44478d86808327d40128097008e063c259897c8023066c4fa845f09ae025c259400d829e035c092814b01ee01a2005c025008600441478745005e1e1c5a38b4b168a30fc6588d4b1972002c04b8041001a01bc0c78001051e25ec4a2897f186a010c43f87450a02232405388c701c6223c32780550bad01be006804300221d141478025005e1e1c5a58d4b0016025c0208b4519722d1c61f800108be11a46a189f1014e0cfc03788c510120de2037c04310fe00043a2828f0f0e2d145a38c3f1696352c65c8469014e0cec0378c211692374c09b899d1a7e25cc24f89230ffa356a053c04310fe1d14147856909e60afc1b9864f09c6015624f81330259003602180110e8a0a3c012802f0f0e2d2c6a5800b012e01046aa8b47196230fc6098b49168a000407684b300aa30d44bd897f128a2524032837d13e214044638dc7111e029c06484c3001a015c6da8eae814f374c02180a70ffa169c03684ea814f357421b84e1036628e2032c0e501be093c1258245077e082419882dd043a0f6452f8d05109d015625980ed08be11b46a1800d018e048c0838cf5117a02ca020c11101220424059811701da049443f8029151e175a005c04300221d141478025005e1e1c5a58cdb168e32c461f8c1316920004438838d116e01042558805101e01544bf8e3b16662e3c005810902f20324032400b808600443a2828f004a00bc3c38b4b19b6000443888b700822d1c6588b49187e0e3402a8e3b16662e3c4bd894912fe30d440788050956304c03b800b028a02c40648331048901de07280659cd2093a02ac7f9101e2014012802f0e8a0a3c236846308d20cf40bc80550ad210dc0d788f50a7e28e2020c04300221d141478025005e1e1c5a58cdb000221c445b8b47196230fc609806512fe38ec03b804300221d141478025005e1e1c5a58cdb000221c445b8b47196201944bf87c51c7602441c68b4519720df44fb842d1ede2dac68987dd008239ca03bc7c5051e039406f824f186e15a427b89b515ba2e3c2b58e6880cb010c0088745051e009401787871696336c0008871116e0e345a28cb9168e30fc22f846d06720cf41be806f0ad227dc032842d0fba1344020c4951a7d004602180010022010402dc11313ea23041568b6880830104008c011004a03b41e584b300fe016c08989f51e2e02cc1c18c1f00ee041c115884e80b71a7c021800110e2203c45b8b7d16f62dfc6fd8c3f196235146e985a700da0d5c07880af013e2f3c1c3805b1c3e2a146af8d391bfa034c18b82ab0681027e23180a680ff046404880b2802300940218757015a00440ad80971072011c438869f101e22dc5be8b7b16fe32c46998d451ba6169c036835701e22f3c1c3805b0aaa357c026c12b0ba90046008809700830e340004011812e000407280ad004a01fc12d80430eae21c4008804d00e610b44f984d9092a39442538cbb075e) (ReplayFast.packedGroup 6 0x4740ac80b305ee012407a80be807f338c2384035802603c4691840480270004009804f1a41004e0278001002610b426a401380260e340128069009e004c0008489018604fc02e84ab012200d407e80bd01ae0494158822f18e6261419a8221029100d60008489006a013c000848900ba00bc034804f0002122402e8745193a2d1465c801310e6268c5a38c1304ee04fc2558091007e10d421e8445183e092c064817a807f01a464e8b4b19b6004c43988b710062d1465c8d3f11da23c46a58b511432013c09f84ab01221d1403580bd022e175428c85d7007e1ee2035cc9d168a32e45a58cdb168e30fc0648159087e14b401982df00d500d6027800100ba00bc0348c9d168a32e45a58cdb1a962d4414b8745002621cc24a849f09320d8426885d50a32100c1a688b710061fdc2b5806f149a189c0c2803480d71d1445b819910061fdc27382b500dd01a6009838d00d2013c00089e7018501a60128013071a013c09c8001018601a407e80bd020e087c4c2814880d305cc40780db002621cc13b8b18809f013c04b40599aaa295a027c001009e016421689e71cd50166009804f02b6064408e874910e60094017878f1696336c1218172809f004c1c6804f0e92004c4398025005e1e3c5a28cb91bee2d2c6a58b5114323584000805902c204d41da89570fca020a02cc00100b2279c2168013094600940278749005e1e3c5a88d61010221cc5a28cb91bee2d2c66d8a19168e304c13b806d00ee01a41068f0a80d30f844f3842d04ee009403583b3049e03840344081825e3cba03bc01309461d24439878f168a32e44d18df71696336c5a88a191ac20a5c5a38c1304ee00045f680770102083452a8281049204a409781b11b7902065f6800500d322dc47580690cba399a002c0051e1901de3a484a3074206bc47a8b3f010a0794094812f0dea319a036c0590026128c027874910e60094017878f168a32e44d18df7087a01b41d883e100d501b600984a30e9221cc3c78b45197237dc5a58cdb16a228646b0829717da3b340d781b1035a22dc034c7f9100a23e45ca8b991536001c544831902520b541b44059809e1d240098873004a00bc3c78b45197237dc5a58d4b16a228646b0800111da016409a83b50106255a02cc04f002621cc03b404f80260e3400089ed004a004c43984a30912036c03984db0eae04d42018c1f00b610d4027880f0d3e01545db88b716f601b4676404f891e0464048816f00fe0564051804f0a2501066a980ed1a260eb41108a728027004c0008d21012e004e000801d002621c4034874900b20004012802f09160df424b800d13ce2d445a58b45169212ac14b8d4b19b632e46e988b710061fdc0208359068a02e40128495093612842688403014201bc16f85cf0baa09e409881e5150e14f2037c0010e5236645da86be808301a4020801310e2009424b8b4b19b622dc3a48d4b009a016400684ab01222d1465c8b511ac200041be89e7005e01bc4d289a31a02246404080c901c602f408b80c5011e111428340818fee200c24b8b51052e2d1c61f843f0332150c040856b056a19040568c2c80df000402c837d13ce01a4020801310e2009424b8b4b19b622dc40187491a96013400684ab01222d1465c8b51052e122c017849509361344201806f0192038c05e81170baa255c04782df1a9e02d40f5818902d901be00080590916125426884030942126c034804100260df44f3800d095601bc4388025092e2d2c66d88b70fee200c3a48d4b009a2d1465c8b51052e2d1c61f8dfb005e06642a180b506460d0415383bd09ce02b60d681e480df21c401284971696336c45b87f710062d246e98b451972352c5a88297168e30fc0178749067a14b40378359015a02e66808423164a2b5479040ad804a125424d84a109a2100c05083b903ca06c413c84230ba902860008d390ae101be012802f067a21c424b8b4b19b622dc3fb8803168a32e46a58b51052e2d1c61f8749000210fc2a1856b0e522b845da80a1134610f403740a1976a00944388001092a126c25084d11ad201bc20183b9133a079447780ac802701a43a4805900020094017817306fa1e3c4f38b511696203c14b8cdb1aaa0d5c45b886310ca21ac0548057020e2d6c7bc80a106e60cac5978c33147e30b40d681e3002615e2054c0f5017a048c16d8b431afe394202cc001003a02a4438806904ee01040728001166e00940178b4716a22d2c5a2843f182630fc14b8cdb19720cc416f8461014e066445b87c7016a10b44f380591bd2043c23d848507b20d4c03585de816b21c409b87f71a7e1ee42508d388153000400e806904ee01040728001166e00940178173168e2d2c5a4843f182637ec61f8cdb1ba611840cc84f3014e02a421689e7016a134c22f810f0dea093c1ec8b8b077a0d0205ac025005e09dc59b8b4b19b62d246e980e5168e304c2308c3f09e6029c054800100b102a640788b701e21632053c0e508cd02160f280850501027e0a0814502760562020c0410002122405d406f869a18ea020c00100de03f424788410f822ff40208c1f1c5501065de8041170501be04f800100de01a400e8749004a242c5a28cb91696352c5a88d61168e304c13b80a71a02268c03b804d015202c6106895505022abc12440a980d2000400e874900de00944858b4b1a96)))) (q (q (ReplayFast.packedGroup 6 0xcba02dc2b11ef6014621887bb0b6d012e00081f280932b0c4694047800203b4262810701d6048c07e82db19ea0dfc44d8332805300041c089b31aca0c943be400f80021b3c00740078002001c4f18029008e0e240008aed06b60cda023c029000e11241cb818e8053000400389e3165a10b40c78a2909b1001e00089e300521da401380070062010c1c881128087000425b876913c609740ca87af189a19c433781f280530004003803113c600a408982cb072200f6000898e8053025c0148007072200c600082f2805300040038029004a278c622803109ae13642458489021e121403483f307de03646358b73072e334a014c00113c600f4389871f12221d6c3d740078002278c00387690032044c0138391000212dc3b489e3004a136460f84151a86113422782190241009e00084b717ae03b426b82a107860fc44164019800212dc3b489e3004a09743d786470032129431a86710cde17b44b5401980021b8436f804b193d001e04b80010032278c0138119000e056c1be8c451b5e135a003c025101e1a7c4e588b716fe35142d3835716f634cc5be8c3f04b6001c09a8042804f00644e58025004e1a7c40788b716fa2dec5bf8c3f1a6635141ab85a70052056c09a825b0087023c05584eb01a2357c6338223111a18b2014c001004e00644f18c4509ae001c6d7837c800f0004012869f1396203c45b8b7f1ba6311426c8403125623ac49688c90c2a135c22f8d450b4e0d5c5bd8d33170e0a5c5be8cb11bf6304c12d897b1286327c39c804d000e30b45ca8bb7150600a40388405182d00a60008937183e0aac07284350682285c41140278032009c0ad8046804f006401383910002278c0128c4512fa0142013c001007a278c49b809102de01fc0ae8103188a1de4014802709b2063460f844f0aca000464c86a1193e0e8c3f4890c807b00044f18b0c803300044f18765023a1eb43d7803d0e4e1c4c6268671008605d400c8c5c8087000425b8139198e373a00cc00113c600f408e87650f5e1eb4626866d02160e4400c403d800204744f187650f5a1ebc00c8647004a00f436386330cda12940858391012e024a01ec00113c604743b287af0f5a009404389110d4204e40af40198002191c012817303221b1c04582f28003016c01e818f007a00041c880188003000402189c1031d006601e8001137a10b403984d9031e270400c8488807b01ac01e838900b900f60358001138a26fc4de804900da00f4259848b1d4501b600089c5012d01ae00089c5137e26f404b888880bb00044e289bf13f5016e00089c71392063a01ac55504e9004e28786830a95000601a800113ce004c1b6403b86960d3412240138026025c1c8809700260e5c02d80350002279c73a82770076025c4388757004a00bc3c78b4b1a9601345a28cb919b62d446b08297168e304c009805d134622dc17e82fb019615e421e81b101610176000803513ce122473a803b00b6025c4388757004a00bc3c78b4b1a96013466d8b51052e004c24a849b09a6100c16b890680b7000401a804300260e440c7404393ce010c72884851d59010e4f382ff1d4500ee01a8013031e0e5c0218035031e0094000805b005e004c40980250002122401a89e718de1d247b280710722374473a8b4716a22d2c13b8c13052e35846aa840517960d5c2a6837300ba100c2698495167e00ec6dd828103aa0924123803f01a2100421e86d91b610176009802500e2204c0008489006a279c6378dd1169635542a6837305320d5c1c88e7516a20a5c5e58405168a32e466d8d61168e30fc60982770e9215e40f581b1035a10ac02e806b0496034420089071b6202c436c406b806a000401f8241087a13041b886a31921017601285790362126c7788907007e213406886f480b712244f3811d09b62f844578bd8808700d40c7804302c1015608b80bc8093044462c403d8226096407680b3020a01a404c841b02b21eac02285b9128100d60098001006a012401e83890add00f602d8049012e0094017803500261044000827700ba2054038820300aa2d1c5a88b4b16920a5c6aa8dd317da15e42ba854b05322bbc49680f1125600f46cf87e50139017601a8049000227ac009811119c1016e0128013000227b4024811300b6122c3938e6b1d461eb41f6843307520f1c1e48e991055016e0248113006a004c012800100b60174034838901d901a608280b3083613b202ec11313da01743508763136101760898c4d1282398c3d8405b8092025a02acbcb1b7e029a024c03500870e5c0094035800227ec009800111ae00940008035009200bc07e80131022122420887491216375c5a38b5116962d2447888ed11de0a5c66d8d551ba624b4021807106ae0a642bc81eb035a05fc1df864304d61f2c3778214809303f424489ed1d461c9c2648e6a806b004c00088d7002620440128411006a00bc13b87911692374c49588ed01e224b45788b4b1aaa2d4414b8b4700021d24024807117da0a645e585790aea1f2c0d68214809300d40098811004a00bc13b87911696336c021c45502c100d6009800111ae000424489ed09b600940098ea307da10cc1d783a9092a204420884c700a201c434f80f3006a0124438875700b6010c476804f00aa268c7b38bd080ab25544a981870a9a0b8445b404f80aa3a92024c0f5019a) (q (ReplayFast.packedGroup 6 0x9dc0178791168e30fc0cc837309e610fc3a385430a5a0cc44478035000e00bc6868b1900560b6201acb47187e150c0cc82bf06e613cc5a58d4b0ff20aec459806909cd006601e89fb0002006402d8c4480330004003803f13a200bc00c8811082200f402682770f222d246e9892d009205843a38dd711d62d4414b805d1696336c5a38c3f13ae015c033805910c635944d9895f0ef6197402f87c9119600d202fc00710da09dc16c807309cd016600389d1116d015e0038001003200fc20889d1102200f4026804902c21d1c6eb88eb005e09dc3c88b51052e01745a58cdb168e275c5e5840503d633942ba81810aaa36ec45b886310da26cc47d8943172a1b64508404d800212244eb80fd1cd6135c68584c9078a0f1c38d8c7312f20982024c007003201c401f881113a2104401e802f04ee01643c88b5116962d2414b8d551ba62f2c2a58299125624b43f2804900ad00fe01e89fb007a006401f81610722013202dc391003101360038001091227546228ea107520a5201fc03d003200fc1c880010912311407a88a51a923a8201fc007000200640388813004e09dc01787470f122d1c5a88b4b18260a5c6b08d55179610141ab80631b7600fc24a8c45008704d459f403f8002001c00c802f080a009c5e58277007a12244ea8ea109a610d4201803f120e0344125403d800e0064017828f012e273c3c88b4716a22d2c5a48c3f052e336c6e9804d0822204421d892b125a017445b87e1118e010c01e808705b20c8456e8b9900ae019c2738c2d09ee029202bc0070002104401781f8807b0004003802f051e1e445a48dd3081a10444968b4b1aaa2d4414b8b4500e200f41ab854d19ca10140f58d3b082e084c39e8343129e28f2021c007012e0a3c4e7802f0f222d2c66d8811116e2d246e9841112561f845a8829700ba10ec5a38c3f1826010c04382d910ce01cc3dc83fd0332139c00a840a8087001c00087e116a20a5c208805d10222d2c6aa802f00e2339420280431762152a026c09700320e4400380010032025c14789cf005e1e4402b80871696336c5a38cb1188a013445b886300b610641288bd880b7001c0008c4513ba0a3c118404d800e1d1c013828f012e273c01787911696352c5a88297168e32c440382fb00ba016c10282d9009a032c232894d12f50176003802f00be3dd202dc007139e0a3c017805b00e60cc421f405b800e0a3c4e7802f0f222d4414b8b47187e304c0398c2d0a860ff4033840b0381015e0038001004e27745a58d55168e32c44e7828f005e204c0388a5b0a960a641c888630fc6311402180f516720e1440e832508be2dba021cb4b1aaa0a64409806309de01cc16c403d800e0f545a48dd3169635545a88297005e01c440a840503d62af41ab840d194d00660188007005e0a3c00c89cd007a010c0ad809702ca203c72d8b1916a22d2c5a4836310de21a41b28d611aaa374c0b5835700ba2b842a283730656061c39e808104220a0a021c007007a0064017809716a62d445a58b49052e35846aa8dd30086015c43a886f10d20454407835706ba0d941b1816b00b6018402e8ae1185a01cc2a2820b13b20d0c0c3405d800e000443789cd17362ebc5ab405b800e05ac017880f06ae2f7402e8b5a80af00040038097005e2d4c5a58cdb1a962d446b08b471962273414781ed116e203c3fb8087026a1d1c28c808f14aa1ca46198bb500fa256c42680d502d611ac24e8d688087001c00c803d012e00bc5a98b4b1aaa336c6a58b511ac20a5c5a38cb1187e304c021886310ea21bc4348087101e0d5c1b2836300ae016c003816b051e032403d819908d601760c3873d167d016e04a8147027a016a02bc007005e0d5c02b810717ba152c07f8ca9167d010e0008007012e27340f688b7101e1fdc0438091026a1d1c28c808f0bae1ca4619850d176a158c2f3807d0d8a1974426403d812e027c0148001000e311402e80f9177a307c1888169020e12ac0a840298002001c02e88a518a612ac0b880f900e9006600c802780021e0a00cc007003200bc04b89cf16a62d1c65880270002001c21689dd051e0b1401489391186192c4ba83d312860c4461180910cd61b0a014c001085a277448088fd190e0f446f482af1a15009e0038001085a27744e7828f058a009c49c88c30c9625fc1e9803706220c2425887ed1bb9009e0008901135a321c13d4019800e000402e828f005e311404b89dd006e10b413d89cf190e0354480818d16c234544a18c9f0cee072a003c0010032044c4ef800710c6230200cc0250002001c014876913c6009c43a811d0032010a014c001000e218c01489e3007a21d43b2811d1d621eb438a866f0cda13ec0fa8c22807b0004622803d09b2121c681847907de0fcc79b4029800201ac003886300de278c1c8803d188a13641e1843307560fbc1f989f903fa26cc41b833300521222039c0e101dd01be000800710c601bc4f1817480df0004035800710c621d44f18c450ef2136460f8415089e34a42258ebf0fe227e2035c00113b601bc003806b10ea39d202cc5fd00b200e2037c00113b6001c43181750002276c003886310ea01bc622803d09b22f64227844b038d01be000800710ea276c622806d885a1362027cdb11c4a013a035c001023a276c75940698262154202ec00105620acc157810318a6) (ReplayFast.packedGroup 6 0x2c26b83c308660fcc1f8804b0e721e245a38c3f001e03942a1897d1692374c5a58d5516a20a5c6068637082201c440a80131b6a169c2bc82990201003e0038001005e09dc00184b7001a278426c80050016135c1e1843307e60fc402587390f122d2c6aa8b51052e0f642088017091201c440a80131b6a169c4e685791bae293c47d400d800a0e441cb8001000e003400589d1005e0014208881104ee1e445a48dd3125a2d2c66d8b47187e304c00184b701da007421d88c7116e0c847c782d914c2052c56e80bd019210fc0cc803b0662023427b400d800e002c4e88005102209dc0178791169635545a38c3f000601c42558013072236d401c829901da108c08280c90489002e000800313ba23dc25b80050016135c26c8bd908960e24000800301da2254174400b8002001400189dd072e23da004c0010006131407e8003000a03b405e814b00f20c9c10f8010800b000400184b7000a1ddc09c800b001227846a1838309b20f0c416400b800227740364009800e000400180050eee04e40058031005e2d4c5a48dd3168e32c44e78009096e0a840d5829f02e60a3c4078b19015e218c1b1835f016e2314246800d08be11942688d390806307c500845b124100360038001000600c4147800502e6273c3bb81390016203c58c8009096e00bc5a98b4719622d246e98863016e23145ab8c13053e082415080d50496250c03989bb00660dda004c001000600143bb8139001612dc150829f0976229468982db070a073422b80c10c6608ca002c001000a003478e838d0011002e00084b7053e087c1108107183e02f412b84d080130004003802f000600c40068027139a0a3c0048b8519961e1c39c84b701fa121c2688c1f082a088400540098002001c0018031001a3c740028875004e273425b838d116e03f4243880f09a2024460f8421017a0884092826704c200242208e79034200b2006c001000e00140018031096e00bc006845f08da00dc6a1813f139a365c4f084ab169621d40488cdb116e07b400a80bd024e003c0924015800e1fdc0178d97168e30fc60989cd051e000c06481590a8610fc0cc803b006615ac19884e714c60232006c0070002000c018828f096e00bc00689e1126e1364072842d183e27346cb8435087e03545a3833105be0d34609895b04962bfc5db400d800e0004002800300620a3c0178875139e2d4c5a38b4b182630fc66d838d116e2cb4061880f10061fdc048800d017a05ec0938125099e003e158822f00a100360648159049e00cc0c084e6800b000400184b701da00340028315134e19640cf84210081003600180150062003c236800c802b000407684b713c222545eb8d43070a112c60f400d8002001c0018031005e003427a8b47196230fc60989cd01da0a3c25b80d512fe003c072824b00761114032400f800203b425b88dd005204fa006c00113ba10b45eb400b84ce11040904005800203b4262829f043e08840234003812e00641c68019072e00040038005188a002c4e8802f00620a3c1ea8b4716962d246588cdb1ba6003c45b8863000605cc0068501118a117c29b400d8002001c00583d51696336c4e888b7005e0a3c006843f0b962d1c61f852d0ad221b443387471692374c16c88cd15ba35bc3138197002a13da006c00700160f545a38cb1051e274400c833d0a0225fc16c88c70045000e0038001001a3114255800301ea02a41828e44801f0004003800b000a00c41ea8b51052e2d1c6588c3f051e2744017880f10061fdc0b98091001e15ac3b38add176601f4011843f0ad2108c27b81b1002a006c0f14023800e298c56e874700160f545a88d61168e30fc147801901a6038c13984f7026206b413a86d10045003e003800b07aa2d1c61f828f10ce0b7c2a1811b01920152002c019072e0004003801901ca09dc00589d1005e1e445a38c3f0332304c23080a71692374c5a58cdb16a2358421f800502e61d1c2a18331001e22dc2e5802b002a2cfc1498dd7125a0f9c3e485728057001c000800502e600bc00c800b13a209dc072843f0f222d2c66d8b47187e150c198800f116e172c43687470332304c23080a716a2358414b890707b60a4c69c8b3f05821ee2007c0070032039413b800b13a200bc3c88b47187e06646098461014e2d4414b88030fee15ac3948add1ad210240d7890703ca00546a34005800e000400c80e504ee002c4e8802f0f222d1c61f8199182611840538b491ba62d2c66d8b51052e32c440782bf16321304431817708da142437a80cf12b62ecc1d28acd08120012005c019072e00040038019085a002c4e7800f01223dbc1c68b54801f001c00589cf003210b4007838d000203d44528b551c89003e00380010016273c00c802701ca09dc216802f0e8e1e245a38b51182630fc6b080a703320afc00783df05921254021400f800e09dc00c80e5005e1d1c3c48b47187e09141988199057e0dcc2968c1308c22d2c6aa8b51052e273c22f810f116a0f642d38edd009d002e00080070032009c0728277085a00bc3c88b47182630fc6588461005605cc0488f6f071a2d5423685090016003c5018b8880570064015838d000e000400c802701ca09dc0178791168e304c2308cb1187e10fc21682c901ea229422f8e450dea2d54284800b10422e24501895a8057001c00c802701ca))) (q (ReplayFast.packedGroup 2 0x243bb84b702720a840d5802f04ee3362004c001001a000c25b800913c22a840028389011100260028397000e0014006800f09560e44004400f890e03f4001818b023e050c0928021045d0036000800b000612dc002800d13c2003c4be80110222306a008c001000e00bc13b8003096e00344f084d9000a) (q (ReplayFast.packedGroup 1 0x1c00180090eee12dc09c82a1000a0584038800b01fa014c24380bd13ae1344022809b07e2007c0e6844104d5002e00080070016274400284110006) (ReplayFast.packedGroup 0 0x1280010012000c4f0810d1125000e00283970002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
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
  intro h16 h24 h32 h40 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2638,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z614 u80 80),Z3321,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1392,Z2062⟩,⟨⟨Z178,Z2809,Z178,Z178⟩,⟨(R Z747 u16 16),Z3493,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u96 Z1537 96),Z2223⟩,⟨⟨Z289,Z3032,Z289,Z289⟩,⟨Z1017,Z3665,Z1017,Z1017⟩,Z1752,Z2342⟩,⟨⟨Z470,Z3191,Z470,Z470⟩,⟨(R Z1196 u88 88),Z3829,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z1897 u33 33),Z2433⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2698 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z647,Z3349,Z647,Z647⟩,(R u96 Z1431 96),Z2078⟩,⟨⟨Z194,Z2831,Z194,Z194⟩,⟨(R Z775 u80 80),Z3543,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1572,Z2254⟩,⟨⟨Z307,Z3072,Z307,Z307⟩,⟨(R Z1067 u17 17),Z3699,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1788 u33 33),Z2368⟩,⟨⟨Z503,Z3234,Z503,Z503⟩,⟨(R u25 Z1256 25),Z3859,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R (R Z1948 u40 40) u54 54),Z2473⟩⟩,⟨⟨⟨Z113,(R u118 Z2769 118),Z113,Z113⟩,⟨Z688,Z3415,Z688,Z688⟩,(R u25 Z1460 25),(R u41 Z2126 41)⟩,⟨⟨(R u65 Z237 65),(R (R Z2891 u88 88) u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z934 u81 81),Z3574,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1597,Z2270⟩,⟨⟨Z331,(R Z3104 u116 116),Z331,Z331⟩,⟨(R Z1120 u54 54),Z3741,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1828,Z2388⟩,⟨⟨Z544,Z3266,Z544,Z544⟩,⟨Z1314,Z3876,Z1314,Z1314⟩,Z1977,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z150,(R u118 Z2786 118),Z150,Z150⟩,⟨(R Z718 u80 80),Z3446,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1508,(R u41 Z2174 41)⟩,⟨⟨Z265,Z2990,Z265,Z265⟩,⟨Z971,Z3633,Z971,Z971⟩,Z1724,(R u105 Z2309 105)⟩,⟨⟨Z354,Z3135,Z354,Z354⟩,⟨(R u24 Z1156 24),Z3782,(R u24 Z1156 24),(R u24 Z1156 24)⟩,(R Z1868 u116 116),Z2414⟩,⟨⟨(R Z586 u16 16),(R u96 Z3299 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u25 Z1345 25),Z3901,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z2018,(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,Z3325,Z618,Z618⟩,Z1404,Z2066⟩,⟨⟨Z182,Z2816,Z182,Z182⟩,⟨Z761,Z3503,Z761,Z761⟩,(R u96 Z1541 96),Z2231⟩,⟨⟨Z293,Z3044,Z293,Z293⟩,⟨(R (R Z1037 u88 88) u116 116),Z3672,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z1762 u97 97),Z2346⟩,⟨⟨Z475,(R u118 Z3202 118),Z475,Z475⟩,⟨(R u24 Z1202 24),Z3842,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1906,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u118 (R u113 Z2708 113) 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z654,Z3372,Z654,Z654⟩,Z1435,(R u41 Z2086 41)⟩,⟨⟨(R u1 Z207 1),Z2835,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z904 u17 17),Z3548,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u96 Z1582 96),Z2258⟩,⟨⟨Z314,Z3076,Z314,Z314⟩,⟨Z1072,Z3706,Z1072,Z1072⟩,Z1797,Z2372⟩,⟨⟨(R Z510 u73 73),Z3249,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1273 89),Z3863,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R u118 Z1956 118),(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u118 Z2773 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z694 u16 16),Z3424,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u89 Z1474 89),(R u105 Z2145 105)⟩,⟨⟨Z247,Z2959,Z247,Z247⟩,⟨Z944,Z3581,Z944,Z944⟩,(R u96 Z1633 96),Z2275⟩,⟨⟨Z335,Z3109,Z335,Z335⟩,⟨Z1129,Z3760,Z1129,Z1129⟩,(R Z1841 u40 40),Z2392⟩,⟨⟨Z557,Z3272,Z557,Z557⟩,⟨(R u89 Z1318 89),Z3880,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1992,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z156,Z2791,Z156,Z156⟩,⟨Z722,Z3452,Z722,Z722⟩,Z1518,Z2195⟩,⟨⟨Z272,(R Z2997 u121 121),Z272,Z272⟩,⟨(R Z983 u81 81),Z3641,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1728,(R u105 Z2320 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3152 u121 121),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1174,Z3793,Z1174,Z1174⟩,Z1873,Z2418⟩,⟨⟨(R Z590 u16 16),Z3304,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u25 Z1357 25),Z3908,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2023,(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2646,Z35,Z35⟩,⟨Z633,Z3331,Z633,Z633⟩,Z1414,Z2070⟩,⟨⟨Z186,Z2820,Z186,Z186⟩,⟨Z767,Z3521,Z767,Z767⟩,Z1546,Z2236⟩,⟨⟨Z297,Z3052,Z297,Z297⟩,⟨(R (R Z1041 u88 88) u116 116),Z3679,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z1771,Z2357⟩,⟨⟨(R Z483 u9 9),Z3222,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u24 Z1208 24),Z3848,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R Z1923 u97 97),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨⟨Z87,(R u113 Z2718 113),Z87,Z87⟩,⟨(R Z667 u73 73),Z3388,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1440,(R u105 Z2102 105)⟩,⟨⟨Z218,Z2840,Z218,Z218⟩,⟨Z921,Z3555,Z921,Z921⟩,(R u96 Z1586 96),Z2262⟩,⟨⟨Z318,Z3088,Z318,Z318⟩,⟨Z1083,Z3716,Z1083,Z1083⟩,Z1801,Z2376⟩,⟨⟨Z519,Z3258,Z519,Z519⟩,⟨(R u25 Z1289 25),Z3868,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R u118 Z1964 118),(R Z2487 u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u118 Z2777 118),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z702,Z3432,Z702,Z702⟩,(R u89 Z1484 89),(R u105 Z2149 105)⟩,⟨⟨Z256,(R Z2970 u57 57),Z256,Z256⟩,⟨(R Z958 u17 17),Z3602,(R Z958 u17 17),(R Z958 u17 17)⟩,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u41 Z2287 41)⟩,⟨⟨Z342,Z3119,Z342,Z342⟩,⟨(R u118 Z1139 118),Z3764,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1848,Z2399⟩,⟨⟨Z565,Z3281,Z565,Z565⟩,⟨(R u89 Z1322 89),Z3884,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1999 u40 40),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨⟨Z161,Z2795,Z161,Z161⟩,⟨Z736,Z3458,Z736,Z736⟩,(R Z1522 u32 32),(R u105 Z2200 105)⟩,⟨⟨Z281,Z3006,Z281,Z281⟩,⟨(R u24 Z990 24),Z3649,(R u24 Z990 24),(R u24 Z990 24)⟩,Z1732,Z2331⟩,⟨⟨Z392,Z3164,Z392,Z392⟩,⟨Z1188,Z3803,Z1188,Z1188⟩,Z1880,Z2425⟩,⟨⟨Z595,(R u96 Z3308 96),Z595,Z595⟩,⟨(R u89 Z1370 89),Z3914,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2027,(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z640 u9 9),Z3339,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u96 Z1427 96),Z2074⟩,⟨⟨Z190,Z2827,Z190,Z190⟩,⟨(R Z771 u80 80),Z3528,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1568,Z2240⟩,⟨⟨Z302,Z3061,Z302,Z302⟩,⟨Z1058,Z3684,Z1058,Z1058⟩,Z1775,Z2364⟩,⟨⟨Z498,Z3229,Z498,Z498⟩,⟨(R u24 Z1217 24),Z3855,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z1933,Z2466⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u118 Z2762 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z676,Z3395,Z676,Z676⟩,(R u25 Z1452 25),(R u41 Z2119 41)⟩,⟨⟨(R u65 Z227 65),(R u118 Z2868 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z925,Z3561,Z925,Z925⟩,Z1593,Z2266⟩,⟨⟨Z326,(R Z3100 u116 116),Z326,Z326⟩,⟨(R u24 Z1097 24),Z3724,(R u24 Z1097 24),(R u24 Z1097 24)⟩,(R Z1815 u97 97),Z2382⟩,⟨⟨Z530,Z3262,Z530,Z530⟩,⟨(R u25 Z1294 25),Z3872,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1968,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z146,(R u118 Z2781 118),Z146,Z146⟩,⟨Z707,Z3437,Z707,Z707⟩,(R u89 Z1491 89),(R u105 Z2153 105)⟩,⟨⟨Z261,Z2985,Z261,Z261⟩,⟨Z967,Z3612,Z967,Z967⟩,(R u96 (R (R Z1657 u80 80) u88 88) 96),Z2300⟩,⟨⟨Z346,(R Z3130 u57 57),Z346,Z346⟩,⟨Z1148,Z3771,Z1148,Z1148⟩,Z1859,Z2410⟩,⟨⟨Z573,Z3295,Z573,Z573⟩,⟨Z1341,Z3893,Z1341,Z1341⟩,Z2010,(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z174,Z2802,Z174,Z174⟩,⟨Z741,Z3464,Z741,Z741⟩,(R u96 Z1529 96),(R u105 Z2210 105)⟩,⟨⟨Z285,(R Z3023 u57 57),Z285,Z285⟩,⟨(R u24 Z1006 24),Z3654,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R Z1737 u33 33),Z2338⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3181,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1192,Z3824,Z1192,Z1192⟩,Z1887,Z2429⟩,⟨⟨Z607,Z3317,Z607,Z607⟩,(R u89 Z1380 89),Z2058,Z2634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z615,Z3322,Z615,Z615⟩,Z1394,Z2063⟩,⟨⟨Z179,Z2810,Z179,Z179⟩,⟨(R Z748 u16 16),Z3495,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u96 Z1538 96),Z2228⟩,⟨⟨Z290,Z3034,Z290,Z290⟩,⟨Z1018,Z3668,Z1018,Z1018⟩,Z1753,Z2343⟩,⟨⟨Z471,Z3196,Z471,Z471⟩,⟨(R Z1197 u88 88),Z3830,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1899,Z2434⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2699 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z648,Z3351,Z648,Z648⟩,(R u96 Z1432 96),Z2080⟩,⟨⟨(R u1 Z199 1),Z2832,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z776,Z3545,Z776,Z776⟩,Z1573,Z2255⟩,⟨⟨Z308,Z3073,Z308,Z308⟩,⟨(R Z1068 u17 17),Z3701,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1789 u33 33),Z2369⟩,⟨⟨Z504,Z3235,Z504,Z504⟩,⟨(R u25 Z1257 25),Z3860,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1949 u54 54),Z2475⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 Z2770 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z689,Z3417,Z689,Z689⟩,(R u25 Z1465 25),(R u41 Z2127 41)⟩,⟨⟨(R u65 Z238 65),Z2946,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z936,Z3575,Z936,Z936⟩,Z1598,Z2271⟩,⟨⟨Z332,Z3105,Z332,Z332⟩,⟨Z1126,Z3756,Z1126,Z1126⟩,Z1834,Z2389⟩,⟨⟨Z545,Z3267,Z545,Z545⟩,⟨(R u89 Z1315 89),Z3877,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1989,Z2522⟩⟩,⟨⟨⟨Z151,Z2787,Z151,Z151⟩,⟨(R Z719 u80 80),Z3447,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1509,(R u41 Z2183 41)⟩,⟨⟨Z266,(R Z2993 u121 121),Z266,Z266⟩,⟨Z972,Z3635,Z972,Z972⟩,Z1725,(R u105 Z2313 105)⟩,⟨⟨(R u24 Z356 24),Z3141,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1157 24),Z3784,(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R Z1869 u116 116),Z2415⟩,⟨⟨(R Z587 u16 16),(R u96 Z3300 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u25 Z1352 25),Z3902,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z2019,(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2643,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z620,Z3326,Z620,Z620⟩,Z1408,Z2067⟩,⟨⟨Z183,Z2817,Z183,Z183⟩,⟨Z762,Z3505,Z762,Z762⟩,(R u96 Z1542 96),Z2232⟩,⟨⟨Z294,(R Z3048 u121 121),Z294,Z294⟩,⟨(R (R Z1038 u88 88) u116 116),Z3674,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z1763 u97 97),Z2347⟩,⟨⟨Z477,(R u118 Z3204 118),Z477,Z477⟩,⟨(R u24 Z1204 24),Z3843,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z1911,(R Z2458 u16 16)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u118 (R u113 Z2712 113) 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z658,Z3375,Z658,Z658⟩,(R u96 Z1437 96),(R u41 Z2090 41)⟩,⟨⟨(R u1 Z211 1),Z2837,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z907 u17 17),Z3550,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u96 Z1583 96),Z2259⟩,⟨⟨Z315,Z3077,Z315,Z315⟩,⟨Z1076,Z3708,Z1076,Z1076⟩,Z1798,Z2373⟩,⟨⟨Z512,Z3250,Z512,Z512⟩,⟨(R u89 Z1277 89),Z3864,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1957,(R Z2484 u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u118 Z2774 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z695 u16 16),Z3427,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u89 Z1478 89),(R u105 Z2146 105)⟩,⟨⟨Z249,Z2960,Z249,Z249⟩,⟨Z954,Z3595,Z954,Z954⟩,(R u96 Z1636 96),Z2276⟩,⟨⟨Z336,Z3113,Z336,Z336⟩,⟨(R u118 Z1130 118),Z3761,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R Z1843 u40 40),Z2396⟩,⟨⟨(R Z560 u73 73),Z3275,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 Z1319 89),Z3881,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1993,(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z158,Z2792,Z158,Z158⟩,⟨(R Z723 u80 80),Z3454,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1519,(R u105 Z2197 105)⟩,⟨⟨Z275,Z2999,Z275,Z275⟩,⟨(R Z986 u81 81),Z3644,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1729,(R u105 Z2321 105)⟩,⟨⟨Z380,(R Z3156 u121 121),Z380,Z380⟩,⟨Z1185,Z3794,Z1185,Z1185⟩,Z1874,Z2422⟩,⟨⟨(R Z591 u16 16),(R u96 Z3305 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1366,Z3909,Z1366,Z1366⟩,Z2024,(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z634,Z3333,Z634,Z634⟩,(R Z1416 u32 32),Z2071⟩,⟨⟨Z187,Z2821,Z187,Z187⟩,⟨Z768,Z3522,Z768,Z768⟩,Z1551,Z2237⟩,⟨⟨Z298,Z3054,Z298,Z298⟩,⟨Z1042,Z3680,Z1042,Z1042⟩,Z1772,Z2358⟩,⟨⟨(R Z484 u9 9),Z3224,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u24 Z1211 24),Z3849,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1924,Z2462⟩⟩,⟨⟨⟨Z88,(R u113 Z2720 113),Z88,Z88⟩,⟨(R Z669 u73 73),Z3392,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1444,(R u105 Z2106 105)⟩,⟨⟨(R u65 Z221 65),(R u24 Z2847 24),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z922,Z3557,Z922,Z922⟩,(R u96 Z1587 96),Z2263⟩,⟨⟨Z319,Z3090,Z319,Z319⟩,⟨(R Z1093 u81 81),Z3718,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1808,Z2379⟩,⟨⟨Z520,Z3259,Z520,Z520⟩,⟨(R u25 Z1291 25),Z3869,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1965,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u118 Z2778 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z703,Z3433,Z703,Z703⟩,(R u89 Z1485 89),(R u105 Z2150 105)⟩,⟨⟨Z257,(R Z2971 u57 57),Z257,Z257⟩,⟨(R Z959 u17 17),Z3603,(R Z959 u17 17),(R Z959 u17 17)⟩,(R u96 (R Z1654 u88 88) 96),(R u41 Z2293 41)⟩,⟨⟨Z343,Z3120,Z343,Z343⟩,⟨(R u118 Z1140 118),Z3765,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1849,Z2400⟩,⟨⟨Z567,(R Z3289 u32 32),Z567,Z567⟩,⟨(R u89 Z1323 89),Z3885,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R Z2000 u40 40),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨⟨Z165,Z2796,Z165,Z165⟩,⟨Z737,Z3460,Z737,Z737⟩,(R Z1524 u32 32),(R u105 Z2207 105)⟩,⟨⟨Z282,Z3009,Z282,Z282⟩,⟨Z999,Z3651,Z999,Z999⟩,(R Z1734 u33 33),Z2332⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3165,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1189,Z3820,Z1189,Z1189⟩,Z1881,Z2426⟩,⟨⟨Z599,(R u96 Z3309 96),Z599,Z599⟩,⟨(R u89 Z1371 89),Z3915,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2028,(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2681,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z643 u9 9),Z3340,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1428,Z2075⟩,⟨⟨Z191,Z2828,Z191,Z191⟩,⟨(R Z772 u80 80),Z3534,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1569,Z2241⟩,⟨⟨Z304,Z3066,Z304,Z304⟩,⟨(R Z1063 u17 17),Z3686,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1782,Z2365⟩,⟨⟨Z499,Z3231,Z499,Z499⟩,⟨(R u24 Z1220 24),Z3856,(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R (R Z1945 u40 40) u54 54),Z2467⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u118 Z2763 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z677,Z3397,Z677,Z677⟩,(R u25 Z1453 25),(R u41 Z2121 41)⟩,⟨⟨(R u65 Z231 65),(R u118 Z2869 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z927,Z3564,Z927,Z927⟩,Z1594,Z2267⟩,⟨⟨Z328,Z3101,Z328,Z328⟩,⟨Z1103,Z3733,Z1103,Z1103⟩,(R Z1817 u97 97),Z2385⟩,⟨⟨(R Z536 u9 9),Z3263,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u25 Z1295 25),Z3873,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R u118 Z1969 118),(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z147,(R u118 Z2783 118),Z147,Z147⟩,⟨Z714,Z3439,Z714,Z714⟩,(R u89 Z1492 89),Z2169⟩,⟨⟨Z262,Z2986,Z262,Z262⟩,⟨Z968,Z3613,Z968,Z968⟩,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u105 Z2303 105)⟩,⟨⟨Z348,(R Z3131 u57 57),Z348,Z348⟩,⟨(R u24 Z1151 24),Z3773,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R Z1865 u116 116),Z2411⟩,⟨⟨Z574,Z3296,Z574,Z574⟩,⟨(R u25 Z1342 25),Z3896,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z2011,Z2575⟩⟩,⟨⟨⟨Z175,Z2803,Z175,Z175⟩,⟨Z742,Z3465,Z742,Z742⟩,(R u96 Z1530 96),(R u105 Z2211 105)⟩,⟨⟨Z286,(R Z3025 u57 57),Z286,Z286⟩,⟨(R u24 Z1007 24),Z3656,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1749,Z2339⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z3182 u54 54),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1193,Z3826,Z1193,Z1193⟩,Z1891,Z2430⟩,⟨⟨Z611,Z3318,Z611,Z611⟩,(R u89 Z1381 89),Z2059,Z2635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2640,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),Z3323,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1402,Z2064⟩,⟨⟨Z180,Z2813,Z180,Z180⟩,⟨(R Z749 u16 16),Z3496,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u96 Z1539 96),Z2229⟩,⟨⟨Z291,Z3035,Z291,Z291⟩,⟨Z1023,Z3670,Z1023,Z1023⟩,Z1754,Z2344⟩,⟨⟨Z472,(R u118 Z3198 118),Z472,Z472⟩,⟨(R Z1198 u88 88),Z3831,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1900,Z2435⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2700 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z652,Z3366,Z652,Z652⟩,(R u96 Z1433 96),Z2082⟩,⟨⟨(R u1 Z201 1),Z2833,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z883,Z3546,Z883,Z883⟩,(R Z1575 u32 32),Z2256⟩,⟨⟨Z309,Z3074,Z309,Z309⟩,⟨Z1070,Z3703,Z1070,Z1070⟩,(R Z1791 u33 33),Z2370⟩,⟨⟨(R Z507 u73 73),Z3236,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3861,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R Z1950 u40 40) u54 54),Z2478⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 Z2771 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z692 u16 16),Z3418,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1466 25),Z2143⟩,⟨⟨(R u65 Z239 65),Z2957,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z942,Z3578,Z942,Z942⟩,Z1599,Z2272⟩,⟨⟨Z333,Z3107,Z333,Z333⟩,⟨Z1127,Z3758,Z1127,Z1127⟩,(R Z1839 u40 40),Z2390⟩,⟨⟨Z546,Z3269,Z546,Z546⟩,⟨(R u89 Z1316 89),Z3878,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1990,(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z152,Z2789,Z152,Z152⟩,⟨(R Z720 u80 80),Z3449,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1510,(R u41 Z2184 41)⟩,⟨⟨Z267,(R Z2994 u121 121),Z267,Z267⟩,⟨Z980,Z3637,Z980,Z980⟩,Z1726,(R u105 Z2314 105)⟩,⟨⟨(R u24 Z359 24),Z3146,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1158 24),Z3787,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R Z1870 u116 116),Z2416⟩,⟨⟨(R Z588 u16 16),Z3302,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u25 Z1353 25),Z3903,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2020,(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z621,Z3327,Z621,Z621⟩,Z1409,Z2068⟩,⟨⟨Z184,Z2818,Z184,Z184⟩,⟨Z764,Z3506,Z764,Z764⟩,Z1543,Z2233⟩,⟨⟨Z295,(R Z3049 u121 121),Z295,Z295⟩,⟨(R Z1039 u116 116),Z3675,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1765,Z2348⟩,⟨⟨(R Z480 u9 9),Z3207,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u24 Z1205 24),Z3845,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z1920 u97 97),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u118 (R u113 Z2713 113) 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z660,Z3384,Z660,Z660⟩,(R u96 Z1438 96),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u1 Z212 1),Z2838,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z908 u17 17),Z3551,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u96 Z1584 96),Z2260⟩,⟨⟨Z316,Z3078,Z316,Z316⟩,⟨Z1077,Z3710,Z1077,Z1077⟩,Z1799,Z2374⟩,⟨⟨Z517,Z3255,Z517,Z517⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3865,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R u118 Z1958 118),(R Z2485 u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u118 Z2775 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z696,Z3428,Z696,Z696⟩,(R u89 Z1479 89),(R u105 Z2147 105)⟩,⟨⟨Z251,Z2963,Z251,Z251⟩,⟨Z956,Z3598,Z956,Z956⟩,(R u96 Z1639 96),(R u41 Z2281 41)⟩,⟨⟨Z340,Z3114,Z340,Z340⟩,⟨(R u118 Z1131 118),Z3762,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R Z1844 u40 40),Z2397⟩,⟨⟨(R Z562 u73 73),Z3276,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1320 89),Z3882,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1994,(R Z2548 u54 54)⟩⟩,⟨⟨⟨Z159,Z2793,Z159,Z159⟩,⟨Z724,Z3455,Z724,Z724⟩,Z1520,(R u105 Z2198 105)⟩,⟨⟨Z276,Z3004,Z276,Z276⟩,⟨(R Z988 u81 81),Z3645,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1730,Z2326⟩,⟨⟨Z383,(R Z3157 u121 121),Z383,Z383⟩,⟨Z1186,Z3799,Z1186,Z1186⟩,Z1875,Z2423⟩,⟨⟨Z593,(R u96 Z3306 96),Z593,Z593⟩,⟨(R u89 Z1368 89),Z3910,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2025,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z638,Z3335,Z638,Z638⟩,(R u96 Z1425 96),Z2072⟩,⟨⟨Z188,Z2822,Z188,Z188⟩,⟨Z769,Z3524,Z769,Z769⟩,Z1553,Z2238⟩,⟨⟨Z299,Z3055,Z299,Z299⟩,⟨Z1046,Z3682,Z1046,Z1046⟩,Z1773,Z2359⟩,⟨⟨Z496,Z3226,Z496,Z496⟩,⟨(R u24 Z1213 24),Z3852,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1929,Z2463⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u113 Z2724 113),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z670 u73 73),Z3393,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1447,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u65 Z225 65),(R u24 Z2858 24),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z923,Z3559,Z923,Z923⟩,(R u96 Z1588 96),Z2264⟩,⟨⟨Z320,Z3094,Z320,Z320⟩,⟨(R Z1094 u81 81),Z3719,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1810,Z2380⟩,⟨⟨Z521,Z3260,Z521,Z521⟩,⟨(R u25 Z1292 25),Z3870,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R u118 Z1966 118),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u118 Z2779 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z704,Z3434,Z704,Z704⟩,(R u89 Z1486 89),(R u105 Z2151 105)⟩,⟨⟨Z258,Z2983,Z258,Z258⟩,⟨(R Z960 u17 17),Z3608,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u96 (R Z1655 u80 80) 96),(R u41 Z2294 41)⟩,⟨⟨Z344,Z3121,Z344,Z344⟩,⟨(R u118 Z1141 118),Z3767,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z1851,Z2401⟩,⟨⟨Z568,Z3291,Z568,Z568⟩,⟨(R u89 Z1324 89),Z3886,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R Z2001 u40 40),(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z172,Z2797,Z172,Z172⟩,⟨Z738,Z3462,Z738,Z738⟩,Z1525,(R u105 Z2208 105)⟩,⟨⟨Z283,Z3018,Z283,Z283⟩,⟨(R u24 Z1001 24),Z3652,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R Z1735 u33 33),Z2333⟩,⟨⟨(R Z401 u80 80),(R Z3179 u54 54),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1190,Z3821,Z1190,Z1190⟩,Z1885,Z2427⟩,⟨⟨Z600,(R u96 Z3310 96),Z600,Z600⟩,⟨(R u89 Z1378 89),Z3916,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2029,(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u49 Z2692 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z644 u9 9),Z3341,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1429,Z2076⟩,⟨⟨Z192,Z2829,Z192,Z192⟩,⟨(R Z773 u80 80),Z3536,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1570,Z2242⟩,⟨⟨Z305,Z3067,Z305,Z305⟩,⟨(R Z1064 u17 17),Z3688,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1783,Z2366⟩,⟨⟨Z500,Z3232,Z500,Z500⟩,⟨(R (R u24 Z1222 24) u32 32),Z3857,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,(R Z1946 u40 40),Z2469⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u118 Z2764 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z679,Z3399,Z679,Z679⟩,(R u25 Z1454 25),(R u41 Z2122 41)⟩,⟨⟨(R u65 Z232 65),Z2874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z928,Z3566,Z928,Z928⟩,Z1595,Z2268⟩,⟨⟨Z329,(R Z3102 u116 116),Z329,Z329⟩,⟨(R u24 Z1109 24),Z3735,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z1818,Z2386⟩,⟨⟨(R Z538 u9 9),Z3264,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u25 Z1296 25),Z3874,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R u118 Z1970 118),(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z148,(R u118 Z2784 118),Z148,Z148⟩,⟨Z716,Z3441,Z716,Z716⟩,Z1497,Z2170⟩,⟨⟨Z263,Z2987,Z263,Z263⟩,⟨Z969,Z3620,Z969,Z969⟩,Z1712,(R u105 Z2307 105)⟩,⟨⟨Z352,Z3133,Z352,Z352⟩,⟨(R u24 Z1152 24),Z3774,(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z1866,Z2412⟩,⟨⟨Z579,(R u96 Z3297 96),Z579,Z579⟩,⟨(R u25 Z1343 25),Z3897,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z2014,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z176,Z2804,Z176,Z176⟩,⟨(R Z745 u16 16),Z3467,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1534,(R u105 Z2212 105)⟩,⟨⟨Z287,Z3030,Z287,Z287⟩,⟨(R u24 Z1008 24),Z3658,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1750,Z2340⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z3183 u54 54),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1194,Z3827,Z1194,Z1194⟩,(R Z1894 u33 33),Z2431⟩,⟨⟨(R Z612 u80 80),Z3319,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1382 89),Z2060,Z2636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2641,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z617 u80 80),Z3324,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1403,Z2065⟩,⟨⟨Z181,Z2815,Z181,Z181⟩,⟨Z750,Z3500,Z750,Z750⟩,(R u96 Z1540 96),Z2230⟩,⟨⟨Z292,Z3043,Z292,Z292⟩,⟨Z1029,Z3671,Z1029,Z1029⟩,(R Z1761 u97 97),Z2345⟩,⟨⟨Z474,(R u118 Z3199 118),Z474,Z474⟩,⟨(R Z1199 u88 88),Z3832,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1901,(R Z2456 u40 40)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2705 u54 54),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z653,Z3370,Z653,Z653⟩,Z1434,(R u41 Z2085 41)⟩,⟨⟨(R u1 Z205 1),Z2834,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z900,Z3547,Z900,Z900⟩,(R u96 Z1581 96),Z2257⟩,⟨⟨Z310,Z3075,Z310,Z310⟩,⟨Z1071,Z3704,Z1071,Z1071⟩,Z1796,Z2371⟩,⟨⟨(R Z509 u73 73),Z3245,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1272 89),Z3862,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u118 Z1953 118),Z2482⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 Z2772 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z693 u16 16),Z3420,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1471,(R u105 Z2144 105)⟩,⟨⟨Z244,Z2958,Z244,Z244⟩,⟨Z943,Z3579,Z943,Z943⟩,Z1605,Z2273⟩,⟨⟨Z334,Z3108,Z334,Z334⟩,⟨(R u118 Z1128 118),Z3759,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z1840 u40 40),Z2391⟩,⟨⟨Z548,Z3270,Z548,Z548⟩,⟨(R u89 Z1317 89),Z3879,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1991,(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z155,Z2790,Z155,Z155⟩,⟨(R Z721 u80 80),Z3451,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1517,(R u41 Z2185 41)⟩,⟨⟨Z269,(R Z2996 u121 121),Z269,Z269⟩,⟨Z981,Z3639,Z981,Z981⟩,Z1727,(R u105 Z2315 105)⟩,⟨⟨(R u24 Z365 24),Z3147,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1166,Z3792,Z1166,Z1166⟩,Z1871,Z2417⟩,⟨⟨Z589,(R u96 Z3303 96),Z589,Z589⟩,⟨(R u25 Z1354 25),Z3907,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z2022,Z2600⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2645,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z622,Z3328,Z622,Z622⟩,Z1410,Z2069⟩,⟨⟨Z185,Z2819,Z185,Z185⟩,⟨Z766,Z3515,Z766,Z766⟩,Z1545,Z2235⟩,⟨⟨Z296,(R Z3051 u121 121),Z296,Z296⟩,⟨(R (R Z1040 u88 88) u116 116),Z3677,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z1770,Z2349⟩,⟨⟨(R Z481 u9 9),Z3211,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u24 Z1207 24),Z3847,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z1922 u97 97),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u118 (R u113 Z2714 113) 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z666 u73 73),Z3385,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u96 Z1439 96),(R u105 Z2101 105)⟩,⟨⟨(R u1 Z213 1),Z2839,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z920,Z3553,Z920,Z920⟩,(R u96 Z1585 96),Z2261⟩,⟨⟨Z317,Z3082,Z317,Z317⟩,⟨Z1082,Z3713,Z1082,Z1082⟩,Z1800,Z2375⟩,⟨⟨Z518,Z3256,Z518,Z518⟩,⟨Z1288,Z3866,Z1288,Z1288⟩,(R u118 Z1960 118),(R Z2486 u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u118 Z2776 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z697 u16 16),Z3430,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u89 Z1480 89),(R u105 Z2148 105)⟩,⟨⟨Z255,Z2965,Z255,Z255⟩,⟨(R Z957 u17 17),Z3601,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u96 Z1645 96),(R u41 Z2282 41)⟩,⟨⟨Z341,Z3115,Z341,Z341⟩,⟨Z1138,Z3763,Z1138,Z1138⟩,Z1846,Z2398⟩,⟨⟨(R Z564 u73 73),Z3278,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1321 89),Z3883,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R Z1998 u40 40),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨⟨Z160,Z2794,Z160,Z160⟩,⟨Z735,Z3456,Z735,Z735⟩,(R Z1521 u32 32),(R u105 Z2199 105)⟩,⟨⟨Z277,Z3005,Z277,Z277⟩,⟨Z989,Z3647,Z989,Z989⟩,Z1731,Z2329⟩,⟨⟨Z386,Z3158,Z386,Z386⟩,⟨Z1187,Z3801,Z1187,Z1187⟩,Z1879,Z2424⟩,⟨⟨Z594,Z3307,Z594,Z594⟩,⟨(R u89 Z1369 89),Z3911,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2026,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z639 u9 9),Z3337,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u96 Z1426 96),Z2073⟩,⟨⟨Z189,Z2823,Z189,Z189⟩,⟨Z770,Z3525,Z770,Z770⟩,Z1567,Z2239⟩,⟨⟨Z300,Z3056,Z300,Z300⟩,⟨Z1050,Z3683,Z1050,Z1050⟩,Z1774,Z2363⟩,⟨⟨Z497,Z3227,Z497,Z497⟩,⟨(R u24 Z1214 24),Z3854,(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z1931,Z2464⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2725 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z671,Z3394,Z671,Z671⟩,(R u25 Z1448 25),Z2117⟩,⟨⟨(R u65 Z226 65),(R (R Z2861 u40 40) u54 54),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z924,Z3560,Z924,Z924⟩,(R u96 Z1589 96),Z2265⟩,⟨⟨Z323,(R Z3099 u116 116),Z323,Z323⟩,⟨Z1095,Z3721,Z1095,Z1095⟩,(R Z1813 u97 97),Z2381⟩,⟨⟨Z522,Z3261,Z522,Z522⟩,⟨(R u25 Z1293 25),Z3871,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R u118 Z1967 118),(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z141,(R u118 Z2780 118),Z141,Z141⟩,⟨Z705,Z3436,Z705,Z705⟩,(R u89 Z1490 89),(R u105 Z2152 105)⟩,⟨⟨Z260,Z2984,Z260,Z260⟩,⟨(R Z962 u17 17),Z3610,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u41 Z2295 41)⟩,⟨⟨Z345,Z3125,Z345,Z345⟩,⟨(R Z1142 u88 88),Z3769,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z1853,Z2402⟩,⟨⟨Z569,(R u96 Z3294 96),Z569,Z569⟩,⟨Z1340,Z3889,Z1340,Z1340⟩,(R Z2002 u40 40),(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z173,Z2801,Z173,Z173⟩,⟨Z739,Z3463,Z739,Z739⟩,(R u96 Z1528 96),(R u105 Z2209 105)⟩,⟨⟨Z284,(R Z3021 u57 57),Z284,Z284⟩,⟨(R u24 Z1002 24),Z3653,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R Z1736 u33 33),Z2337⟩,⟨⟨(R Z402 u88 88),(R Z3180 u54 54),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1191,Z3823,Z1191,Z1191⟩,Z1886,Z2428⟩,⟨⟨Z601,Z3311,Z601,Z601⟩,(R u89 Z1379 89),Z2057,Z2633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u49 Z2693 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z646,Z3345,Z646,Z646⟩,Z1430,Z2077⟩,⟨⟨Z193,Z2830,Z193,Z193⟩,⟨(R Z774 u80 80),Z3542,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1571,Z2243⟩,⟨⟨Z306,Z3068,Z306,Z306⟩,⟨(R Z1065 u17 17),Z3697,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1784,Z2367⟩,⟨⟨Z501,Z3233,Z501,Z501⟩,⟨(R (R u24 Z1227 24) u32 32),Z3858,(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,(R (R Z1947 u40 40) u54 54),Z2472⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u118 Z2768 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z680,Z3412,Z680,Z680⟩,(R u25 Z1459 25),(R u41 Z2125 41)⟩,⟨⟨(R u65 Z233 65),(R u118 Z2880 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z933 u81 81),Z3570,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1596,Z2269⟩,⟨⟨Z330,(R Z3103 u116 116),Z330,Z330⟩,⟨Z1112,Z3738,Z1112,Z1112⟩,Z1821,Z2387⟩,⟨⟨Z543,Z3265,Z543,Z543⟩,⟨(R u25 Z1298 25),Z3875,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1972,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z149,(R u118 Z2785 118),Z149,Z149⟩,⟨Z717,Z3445,Z717,Z717⟩,Z1500,(R u41 Z2172 41)⟩,⟨⟨Z264,Z2988,Z264,Z264⟩,⟨Z970,Z3632,Z970,Z970⟩,Z1723,(R u105 Z2308 105)⟩,⟨⟨Z353,Z3134,Z353,Z353⟩,⟨(R u24 Z1155 24),Z3776,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R Z1867 u116 116),Z2413⟩,⟨⟨Z580,Z3298,Z580,Z580⟩,⟨(R u25 Z1344 25),Z3898,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z2016,(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z177,Z2807,Z177,Z177⟩,⟨(R Z746 u16 16),Z3488,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1536,Z2221⟩,⟨⟨Z288,Z3031,Z288,Z288⟩,⟨Z1013,Z3661,Z1013,Z1013⟩,Z1751,Z2341⟩,⟨⟨Z459,(R Z3184 u54 54),Z459,Z459⟩,⟨(R Z1195 u88 88),Z3828,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z1896 u33 33),Z2432⟩,⟨⟨(R Z613 u80 80),Z3320,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1383 89),Z2061,Z2637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
