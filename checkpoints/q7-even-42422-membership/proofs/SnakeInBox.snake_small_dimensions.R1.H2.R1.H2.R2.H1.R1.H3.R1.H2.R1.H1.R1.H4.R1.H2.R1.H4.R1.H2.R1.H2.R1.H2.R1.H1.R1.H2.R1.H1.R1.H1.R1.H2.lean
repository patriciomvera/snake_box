import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s700083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 52232909873183) (lf 57349) (lf 57349)) (node (lf 118207768879239) (lf 140204578791611) (lf 118207768879239) (lf 118207768879239)) (node (lf 131403384938639) (lf 3473761) (lf 131403384938639) (lf 131403384938639)) (lf 57729259970569)) (node (node (lf 40133852274697) (lf 15369543845) (lf 40133852274697) (lf 40133852274697)) (node (lf 1279072873654419468) (lf 3195139) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7986405399) (lf 3309953) (lf 7986405399) (lf 7986405399)) (lf 1695823)) (node (node (lf 42334217805837) (lf 62129722662957) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351717) (lf 3408159) (lf 1351717) (lf 1351717)) (lf 16845856923) (lf 6241820741)) (node (node (lf 1224988445433233416) (lf 13724936103172250435636) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716705222793) (lf 3506497) (lf 101716705222793) (lf 101716705222793)) (lf 12953575585) (lf 136903762026697))) (node (node (node (lf 4630683653) (lf 122609976598687) (lf 4630683653) (lf 4630683653)) (node (lf 48932092846101) (lf 8523735135) (lf 48932092846101) (lf 48932092846101)) (node (lf 132503030849681) (lf 3260777) (lf 132503030849681) (lf 132503030849681)) (lf 50033081294923)) (node (node (lf 110511187435657) (lf 16577781927) (lf 110511187435657) (lf 110511187435657)) (node (lf 52228882915351) (lf 3490053) (lf 52228882915351) (lf 52228882915351)) (node (lf 66524816023607) (lf 2064508) (lf 66524816023607) (lf 66524816023607)) (lf 131405666967751)) (node (node (lf 112711552966797) (lf 62129856897071) (lf 112711552966797) (lf 112711552966797)) (node (lf 125906229469349) (lf 3424553) (lf 125906229469349) (lf 125906229469349)) (lf 16979959965) (lf 9003002018649834291348)) (node (node (lf 6493974569610265067656) (lf 65427854778423) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 58827026554891) (lf 3490121) (lf 58827026554891) (lf 58827026554891)) (lf 46734412128261) (lf 8255135819))) (node (node (node (lf 4764803079) (lf 123710025113761) (lf 4764803079) (lf 4764803079)) (node (lf 7969822190145161576584) (lf 1148555360443678910) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483381) (lf 3539313) (lf 483381) (lf 483381)) (lf 113263389532298)) (node (node (lf 5033287691) (lf 66528037642281) (lf 5033287691) (lf 5033287691)) (node (lf 122608365592719) (lf 3522833) (lf 122608365592719) (lf 122608365592719)) (lf 94300641405253634983526424) (lf 114912858317001)) (node (node (lf 43433863553039) (lf 140203907735783) (lf 43433863553039) (lf 43433863553039)) (node (lf 10847144912193109426215) (lf 3359023) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 69823216705583) (lf 16577650887)) (node (node (lf 46732801122309) (lf 1117028512710705334) (lf 46732801122309) (lf 46732801122309)) (node (lf 1351104630041640972) (lf 3457359) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1630279) (lf 68725987057693))) (node (node (node (lf 13356032135) (lf 1925349) (lf 13356032135) (lf 13356032135)) (node (lf 10404369013426501148682) (lf 8389599297) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16443187381) (lf 3195259) (lf 16443187381) (lf 16443187381)) (lf 12249124504285601153036)) (node (node (lf 1155085) (lf 109412288176133265261412394) (lf 1155085) (lf 1155085)) (node (lf 123708011454623) (lf 3473689) (lf 123708011454623) (lf 123708011454623)) (lf 136901614182553) (lf 132506252353737)) (node (node (lf 113811198713999) (lf 1974385) (lf 113811198713999) (lf 113811198713999)) (node (lf 22542605918217) (lf 3473719) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117039) (lf 66526426865689)) (node (node (lf 30238650343447) (lf 1121531563521802424) (lf 30238650343447) (lf 30238650343447)) (node (lf 61027123585067) (lf 3211609) (lf 61027123585067) (lf 61027123585067)) (lf 127008023060679) (lf 139103053652125)))) (node (node (node (node (lf 1106053) (lf 69825364418591) (lf 1106053) (lf 1106053)) (node (lf 963857191877664902) (lf 8389615725) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8781505959783715651726) (lf 3162467) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12101532526851584983048)) (node (node (lf 92918464454791) (lf 7986815079) (lf 92918464454791) (lf 92918464454791)) (node (lf 10537361549) (lf 3260675) (lf 10537361549) (lf 10537361549)) (node (lf 12416639127) (lf 1277980) (lf 12416639127) (lf 12416639127)) (lf 52232104534031)) (node (node (lf 95118293049483) (lf 68726792429645) (lf 95118293049483) (lf 95118293049483)) (node (lf 29139809902597) (lf 3522847) (lf 29139809902597) (lf 29139809902597)) (lf 12550774941) (lf 5704818709)) (node (node (lf 97316511015053) (lf 139104933028053) (lf 97316511015053) (lf 97316511015053)) (node (lf 828755251310133384) (lf 3260741) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953526449) (lf 123709622395033))) (node (node (node (lf 10000343173) (lf 1008928926440472734) (lf 10000343173) (lf 10000343173)) (node (lf 10330573028832560988180) (lf 115457101795695841518534718) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106114751766673) (lf 3178861) (lf 106114751766673) (lf 106114751766673)) (lf 50032947060747)) (node (node (lf 7379382255801213173892) (lf 62129454243913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 52228882882575) (lf 3358983) (lf 52228882882575) (lf 52228882882575)) (lf 35737953542185) (lf 113813078204559)) (node (node (lf 7527046286980976582794) (lf 69826438324303) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1026919682631073957) (lf 3162411) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1135009372759752860) (lf 6376054855)) (node (node (lf 7674638256168252850312) (lf 13798705064517816729654) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96218878664843) (lf 3260747) (lf 96218878664843) (lf 96218878664843)) (lf 117111747322053) (lf 1810525))) (node (node (node (lf 4764917767) (lf 123709622460577) (lf 4764917767) (lf 4764917767)) (node (lf 32437673631771) (lf 8523849849) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532085) (lf 3277173) (lf 1532085) (lf 1532085)) (lf 51132458688581)) (node (node (lf 80396297311661228071944203) (lf 108807751456828358694338600) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8191210140627843104910) (lf 3277077) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 101717107875993) (lf 123709085573321)) (node (node (lf 25840603750407) (lf 140203907735727) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218610196615) (lf 3506479) (lf 96218610196615) (lf 96218610196615)) (lf 69823216672799) (lf 1777753)) (node (node (lf 10182981059645553156100) (lf 66528306077753) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11068532857727317475340) (lf 3195219) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 56630687899719) (lf 68725718491165))) (node (node (node (lf 22541129293831) (lf 7315726437) (lf 22541129293831) (lf 22541129293831)) (node (lf 86871888846986) (lf 8121098337) (lf 86871888846986) (lf 86871888846986)) (node (lf 12148056213) (lf 3309947) (lf 12148056213) (lf 12148056213)) (lf 112713566560397)) (node (node (lf 24740957888523) (lf 16846250187) (lf 24740957888523) (lf 24740957888523)) (node (lf 106113677893777) (lf 3195163) (lf 106113677893777) (lf 106113677893777)) (lf 4228341803) (lf 8265082710607389065360)) (node (node (lf 113810124955783) (lf 1657386792662171752) (lf 113810124955783) (lf 113810124955783)) (node (lf 31338833158153) (lf 3359035) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866527) (lf 66526426767385)) (node (node (lf 47832447000599) (lf 69827377979451) (lf 47832447000599) (lf 47832447000599)) (node (lf 11142112669538808283150) (lf 3244381) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 118211393151111) (lf 1135028616360984732)))) (node (node (node (node (lf 1089541) (lf 105785658223678075989245982) (lf 1089541) (lf 1089541)) (node (lf 13745439023113) (lf 14020088513050675347548) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783085) (lf 3309923) (lf 106114751783085) (lf 106114751783085)) (lf 119310502109321)) (node (node (lf 110512261111943) (lf 7449927719) (lf 110512261111943) (lf 110512261111943)) (node (lf 10805813389) (lf 3326211) (lf 10805813389) (lf 10805813389)) (node (lf 16577454263) (lf 1425454) (lf 16577454263) (lf 16577454263)) (lf 61029271330831)) (node (node (lf 95117487743109) (lf 110016824881924623630630988) (lf 95117487743109) (lf 95117487743109)) (node (lf 55528357404677) (lf 3309861) (lf 55528357404677) (lf 55528357404677)) (lf 12953493661) (lf 16443449557)) (node (node (lf 114910844559503) (lf 136905641074869) (lf 114910844559503) (lf 114910844559503)) (node (lf 32438747504683) (lf 3211591) (lf 32438747504683) (lf 32438747504683)) (lf 869299194036617376) (lf 9150593986187843240088))) (node (node (node (lf 11074117765) (lf 6510338141) (lf 11074117765) (lf 11074117765)) (node (lf 101715094462601) (lf 140204578824415) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607913) (lf 3285391) (lf 132504104607913) (lf 132504104607913)) (lf 58829979607051)) (node (node (lf 7379454317793767399556) (lf 57731273269289) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10551960982613777399830) (lf 3358987) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66524279119913) (lf 122609439662223)) (node (node (lf 17043571204107) (lf 69826438291503) (lf 17043571204107) (lf 17043571204107)) (node (lf 30239724216359) (lf 3309867) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 103367511432038939215052822)) (node (node (lf 29139004497941) (lf 140204444672183) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204227498123) (lf 3391821) (lf 129204227498123) (lf 129204227498123)) (lf 117111478853765) (lf 68725718605901))) (node (node (node (lf 10134560903) (lf 1013431976714698912) (lf 10134560903) (lf 10134560903)) (node (lf 50031738724379) (lf 8523817073) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639461) (lf 3252619) (lf 3825639461) (lf 3825639461)) (lf 51132458688525)) (node (node (lf 13624254603) (lf 7315742795) (lf 13624254603) (lf 13624254603)) (node (lf 88521357631633) (lf 3211543) (lf 88521357631633) (lf 88521357631633)) (lf 106115288703129) (lf 123709085573265)) (node (node (lf 87420906365067) (lf 131407411798191) (lf 87420906365067) (lf 87420906365067)) (node (lf 127004935774343) (lf 3227955) (lf 127004935774343) (lf 127004935774343)) (lf 96114251522628260181950494) (lf 66526426882121)) (node (node (lf 99516071190661) (lf 8120901689) (lf 99516071190661) (lf 99516071190661)) (node (lf 11611234445) (lf 3342675) (lf 11611234445) (lf 11611234445)) (lf 47834057990151) (lf 139103322218709))) (node (node (node (lf 40134925950983) (lf 7315693637) (lf 40134925950983) (lf 40134925950983)) (node (lf 15944730714125) (lf 14167666970339759226976) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228325431) (lf 3473789) (lf 4228325431) (lf 4228325431)) (lf 121510062301325)) (node (node (lf 24740152582149) (lf 68727060930667) (lf 24740152582149) (lf 24740152582149)) (node (lf 123705863905425) (lf 3326235) (lf 123705863905425) (lf 123705863905425)) (lf 1564859) (lf 745559)) (node (node (lf 7600842263877932630150) (lf 132507124760752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 10920724715757726105608) (lf 3211583) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551768223) (lf 136904298930391)) (node (node (lf 47832446984199) (lf 13946306041455445885018) (lf 47832446984199) (lf 47832446984199)) (node (lf 11142328850567594819598) (lf 3211615) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1646665) (lf 53332690034719)))) (node (node (node (node (lf 4630585349) (lf 140202833862863) (lf 4630585349) (lf 4630585349)) (node (lf 48929945346057) (lf 16980549853) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318524493969) (lf 3539301) (lf 97318524493969) (lf 97318524493969)) (lf 972888033719779464)) (node (node (lf 92919001325701) (lf 16577847527) (lf 92919001325701) (lf 92919001325701)) (node (lf 8117288054694580748428) (lf 3424517) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9076653869361651826838) (lf 1687630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12322920488879339945998)) (node (node (lf 112711552868493) (lf 62129856929871) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517413531813) (lf 3309863) (lf 99517413531813) (lf 99517413531813)) (lf 16980123805) (lf 14832803989)) (node (node (lf 97317584773257) (lf 2023543) (lf 97317584773257) (lf 97317584773257)) (node (lf 58827831877675) (lf 3375433) (lf 58827831877675) (lf 58827831877675)) (lf 42336097181701) (lf 8255152219))) (node (node (node (lf 13221798021) (lf 123710025212121) (lf 13221798021) (lf 13221798021)) (node (lf 6789122479188201341064) (lf 140204310388927) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 3441009) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113813212455051)) (node (node (lf 2885787659) (lf 66527500738633) (lf 2885787659) (lf 2885787659)) (node (lf 87421577519247) (lf 3408145) (lf 87421577519247) (lf 87421577519247)) (lf 66524816023577) (lf 8191291231262545068174)) (node (node (lf 25839664226311) (lf 110621361574202983892762670) (lf 25839664226311) (lf 25839664226311)) (node (lf 56627600613383) (lf 3440941) (lf 56627600613383) (lf 56627600613383)) (lf 35738356146207) (lf 14564384919)) (node (node (lf 46732801155093) (lf 140204310323415) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 3539277) (lf 1417261) (lf 1417261)) (lf 954875284611965060) (lf 68725987057749))) (node (node (node (lf 11208351879) (lf 876645) (lf 11208351879) (lf 11208351879)) (node (lf 10404224882845128286218) (lf 8523751489) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 7852171285) (lf 3424633) (lf 7852171285) (lf 7852171285)) (lf 59928551661581)) (node (node (lf 11476885643) (lf 7449960491) (lf 11476885643) (lf 11476885643)) (node (lf 106113677910169) (lf 3326231) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 114912724066449)) (node (node (lf 96216999387271) (lf 140203773255855) (lf 96216999387271) (lf 96216999387271)) (node (lf 1035927981128999046) (lf 3391797) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691372719) (lf 66526963769429)) (node (node (lf 954862087250813060) (lf 136905775325369) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1433647) (lf 3359063) (lf 1433647) (lf 1433647)) (lf 12027736550504854511622) (lf 139103322218653))) (node (node (node (lf 22541666164741) (lf 6778560549) (lf 22541666164741) (lf 22541666164741)) (node (lf 10478164980977407000588) (lf 14167666968140198969408) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309031) (lf 3178881) (lf 4228309031) (lf 4228309031)) (lf 936861435992506508)) (node (node (lf 42334217707533) (lf 68726792478765) (lf 42334217707533) (lf 42334217707533)) (node (lf 8264866511433774596240) (lf 3473693) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819325083) (lf 1744981)) (node (node (lf 1187857) (lf 2007157) (lf 1187857) (lf 1187857)) (node (lf 10920940896786378424328) (lf 3375425) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1581121) (lf 136903762043033)) (node (node (lf 87421443301511) (lf 13946306040904549089338) (lf 87421443301511) (lf 87421443301511)) (node (lf 131403384971431) (lf 3342687) (lf 131403384971431) (lf 131403384971431)) (lf 57730333745223) (lf 69825498701903))))) (node (node (node (node (node (lf 90117) (lf 69825364451359) (lf 90117) (lf 90117)) (node (lf 118209782161559) (lf 138555311341754) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010555477762724118670) (lf 3490145) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57730333745161)) (node (node (lf 40134926016521) (lf 134155788124324) (lf 40134926016521) (lf 40134926016521)) (node (lf 88521223397525) (lf 3219847) (lf 88521223397525) (lf 88521223397525)) (node (lf 93696104730989123407757334) (lf 3342721) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 52232104534087)) (node (node (lf 86321394720907) (lf 68727060930637) (lf 86321394720907) (lf 86321394720907)) (node (lf 29140078370853) (lf 3440927) (lf 29140078370853) (lf 29140078370853)) (lf 12953542829) (lf 7852499029)) (node (node (lf 149534722342924) (lf 13724918087123332661300) (lf 149534722342924) (lf 149534722342924)) (node (lf 6789194545579406164104) (lf 3522881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 119311307448473))) (node (node (node (lf 4630814725) (lf 140202699579551) (lf 4630814725) (lf 4630814725)) (node (lf 48932092846089) (lf 8523735103) (lf 48932092846089) (lf 48932092846089)) (node (lf 106114751766697) (lf 3342697) (lf 106114751766697) (lf 106114751766697)) (lf 58829174317131)) (node (node (lf 110512261177481) (lf 15503777959) (lf 110512261177481) (lf 110512261177481)) (node (lf 34636696870927) (lf 3514795) (lf 34636696870927) (lf 34636696870927)) (node (lf 31339772715033) (lf 2080894) (lf 31339772715033) (lf 31339772715033)) (lf 122609573945487)) (node (node (lf 6346382602072256233604) (lf 69826572574799) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125905424130181) (lf 3457321) (lf 125905424130181) (lf 125905424130181)) (lf 864793395117523100) (lf 1761367)) (node (node (lf 7674566190327676371080) (lf 13798732086666477748310) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10994736881380184383498) (lf 3539273) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55530505150469) (lf 6107521051))) (node (node (node (lf 1543626759) (lf 123709890961617) (lf 1543626759) (lf 1543626759)) (node (lf 7969822190145161560200) (lf 1148555360443547838) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483383) (lf 3178869) (lf 483383) (lf 483383)) (lf 128656552321162)) (node (node (lf 2885902347) (lf 62129453998121) (lf 2885902347) (lf 2885902347)) (node (lf 7010483411371519295630) (lf 3178773) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115288719529) (lf 123709085573325)) (node (node (lf 25840603750411) (lf 132507192058063) (lf 25840603750411) (lf 25840603750411)) (node (lf 10847144912192706764806) (lf 3408175) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823216705567) (lf 14430036119)) (node (node (lf 10182836931263069331460) (lf 1144050110474928310) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1351139264859291684) (lf 3490127) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 47834058006599) (lf 68725718556749))) (node (node (node (lf 7305658333200028598407) (lf 1925351) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 87421711769739) (lf 8389533793) (lf 87421711769739) (lf 87421711769739)) (node (lf 1482917) (lf 3219847) (lf 1482917) (lf 1482917)) (lf 12249124504285601103884)) (node (node (lf 15944059559947) (lf 16846282987) (lf 15944059559947) (lf 15944059559947)) (node (lf 88521223381137) (lf 3490073) (lf 88521223381137) (lf 88521223381137)) (lf 7084382990303170461848) (lf 123709085524113)) (node (node (lf 96217938911371) (lf 7584211053) (lf 96217938911371) (lf 96217938911371)) (node (lf 57727112241189) (lf 3178809) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117023) (lf 66526963769417)) (node (node (lf 47830836387863) (lf 136905708208312) (lf 47830836387863) (lf 47830836387863)) (node (lf 34637770711055) (lf 3342681) (lf 34637770711055) (lf 34637770711055)) (lf 118210990497927) (lf 1008927826794610844)))) (node (node (node (node (lf 1138821) (lf 69825364353055) (lf 1138821) (lf 1138821)) (node (lf 963870386017198214) (lf 8389566557) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8781505959783715618958) (lf 3195235) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12101532535098123534344)) (node (node (lf 110510650499207) (lf 7047274567) (lf 110510650499207) (lf 110510650499207)) (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (node (lf 16577405111) (lf 1294366) (lf 16577405111) (lf 16577405111)) (lf 61028197556239)) (node (node (lf 112710479093899) (lf 68726792429613) (lf 112710479093899) (lf 112710479093899)) (node (lf 55528894308389) (lf 3178789) (lf 55528894308389) (lf 55528894308389)) (lf 16980074669) (lf 102762974726248130400518164)) (node (node (lf 114908697059465) (lf 139104933028021) (lf 114908697059465) (lf 114908697059465)) (node (lf 828759099802173576) (lf 3293509) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953526433) (lf 136904298930329))) (node (node (node (lf 11074084997) (lf 1144037465621446814) (lf 11074084997) (lf 11074084997)) (node (lf 10330573028832560988168) (lf 140204578889967) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 132504104607917) (lf 3244397) (lf 132504104607917) (lf 132504104607917)) (lf 58829040082955)) (node (node (lf 7379454313395251101828) (lf 62129454243881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 52231030431767) (lf 3383707) (lf 52231030431767) (lf 52231030431767)) (lf 35737953542169) (lf 131406606491851)) (node (node (lf 7527046286980775231620) (lf 69826438324271) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1026919682362613892) (lf 3195179) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1564735) (lf 6376054807)) (node (node (lf 7674638256168252833928) (lf 13798732086115580952630) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361732267) (lf 3293515) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 53332555817037))) (node (node (node (lf 4765048839) (lf 1013431976714764496) (lf 4765048839) (lf 4765048839)) (node (lf 50029859676187) (lf 8523849841) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532087) (lf 3309941) (lf 1532087) (lf 1532087)) (lf 59928551710789)) (node (node (lf 9597722763) (lf 1925227) (lf 9597722763) (lf 9597722763)) (node (lf 8191210140627843072142) (lf 3293461) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136901614297257) (lf 132505178595529)) (node (node (lf 43432789794823) (lf 132507191861423) (lf 43432789794823) (lf 43432789794823)) (node (lf 127005338443943) (lf 3522863) (lf 127005338443943) (lf 127005338443943)) (lf 69823216607263) (lf 53332287348809)) (node (node (lf 86321931657349) (lf 66528305946681) (lf 86321931657349) (lf 86321931657349)) (node (lf 1351139264859242508) (lf 3227987) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 47833655336967) (lf 105181121531399715726983244))) (node (node (node (lf 40133315338247) (lf 7047258181) (lf 40133315338247) (lf 40133315338247)) (node (lf 102265051635850) (lf 8121098305) (lf 102265051635850) (lf 102265051635850)) (node (lf 16443154597) (lf 3342715) (lf 16443154597) (lf 16443154597)) (lf 121509793849485)) (node (node (lf 42333143932939) (lf 16846250155) (lf 42333143932939) (lf 42333143932939)) (node (lf 123705863938193) (lf 3244315) (lf 123705863938193) (lf 123705863938193)) (lf 4228341787) (lf 8855378520966094717072)) (node (node (lf 113811198828687) (lf 132507191877809) (lf 113811198828687) (lf 113811198828687)) (node (lf 57728185999397) (lf 3391803) (lf 57728185999397) (lf 57728185999397)) (lf 105015642808479) (lf 103972048137830297584173080)) (node (node (lf 30238650327047) (lf 69827243630651) (lf 30238650327047) (lf 30238650327047)) (node (lf 11142328850567594852390) (lf 3277149) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1035941177416278150) (lf 1826911)))) (node (node (node (node (lf 872488965) (lf 123710025162959) (lf 872488965) (lf 872488965)) (node (lf 31337759301653) (lf 139105067245789) (lf 31337759301653) (lf 31337759301653)) (node (lf 97318524526737) (lf 3342691) (lf 97318524526737) (lf 97318524526737)) (lf 972891882211819716)) (node (node (lf 84122371432581) (lf 7986798631) (lf 84122371432581) (lf 84122371432581)) (node (lf 14832378013) (lf 3350935) (lf 14832378013) (lf 14832378013)) (node (lf 12282290327) (lf 1572928) (lf 12282290327) (lf 12282290327)) (lf 12322920488879339946054)) (node (node (lf 112709673787525) (lf 110016824868412175078228012) (lf 112709673787525) (lf 112709673787525)) (node (lf 55528894275589) (lf 3326245) (lf 55528894275589) (lf 55528894275589)) (lf 16980123829) (lf 14564368533)) (node (node (lf 97316510998665) (lf 139104664461525) (lf 97316510998665) (lf 97316510998665)) (node (lf 25841543503883) (lf 3260743) (lf 25841543503883) (lf 25841543503883)) (lf 1613893) (lf 9150562459341049888920))) (node (node (node (lf 13221601413) (lf 6510338137) (lf 13221601413) (lf 13221601413)) (node (lf 119307280507017) (lf 140204578824383) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030800529) (lf 3342703) (lf 132503030800529) (lf 132503030800529)) (lf 12175328519691929477130)) (node (node (lf 1138699) (lf 66528037642341) (lf 1138699) (lf 1138699)) (node (lf 10551960982613777399822) (lf 3391755) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 66524279119897) (lf 131405532684431)) (node (node (lf 25839664226315) (lf 61029808201775) (lf 25839664226315) (lf 25839664226315)) (node (lf 25841275035655) (lf 3326251) (lf 25841275035655) (lf 25841275035655)) (lf 35738356211759) (lf 14967054551)) (node (node (lf 46731190542357) (lf 136905775440087) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654346) (lf 3440973) (lf 837765199746654346) (lf 837765199746654346)) (lf 125907571875973) (lf 51133398229021))) (node (node (node (lf 11208302727) (lf 1013431976446263456) (lf 11208302727) (lf 11208302727)) (node (lf 32437673615371) (lf 8523817057) (lf 32437673615371) (lf 32437673615371)) (node (lf 3825639445) (lf 3277175) (lf 3825639445) (lf 3825639445)) (lf 59928551710733)) (node (node (lf 10403045515) (lf 7315742763) (lf 10403045515) (lf 10403045515)) (node (lf 106113677910173) (lf 3227927) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184565) (lf 132505178595473)) (node (node (lf 96216999387275) (lf 140203773452495) (lf 96216999387275) (lf 96216999387275)) (node (lf 100617059360903) (lf 3277107) (lf 100617059360903) (lf 100617059360903)) (lf 106115691405487) (lf 48934106505241)) (node (node (lf 117108257235077) (lf 113643491687329514818043960) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686285) (lf 3391829) (lf 11879686285) (lf 11879686285)) (lf 56630151012359) (lf 123709890928797))) (node (node (node (lf 13745036271621) (lf 7315693605) (lf 13745036271621) (lf 13745036271621)) (node (lf 51129237069845) (lf 14167666970339759226944) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825655847) (lf 3506557) (lf 3825655847) (lf 3825655847)) (lf 121509793800333)) (node (node (lf 42332338626565) (lf 62129722712141) (lf 42332338626565) (lf 42332338626565)) (node (lf 123708011454617) (lf 3375389) (lf 123708011454617) (lf 123708011454617)) (lf 1532075) (lf 185823505596500)) (node (node (lf 7600842271574581174410) (lf 132507124760752) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 10920940896786378440740) (lf 3244351) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 7084410014100092207262) (lf 123709622509721)) (node (node (lf 10256777044239291973655) (lf 13946306041455445884986) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 91277957943849737030778894) (lf 3244383) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 48933166964805) (lf 53332690001999)))) (node (node (node (node (lf 1409392645) (lf 123710025097375) (lf 1409392645) (lf 1409392645)) (node (lf 48932092846103) (lf 139105000128732) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030849705) (lf 3359079) (lf 132503030849705) (lf 132503030849705)) (lf 972891882211819656)) (node (node (lf 110511187370117) (lf 16040911047) (lf 110511187370117) (lf 110511187370117)) (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 1835104) (lf 1515577) (lf 1515577)) (lf 12322920488879339913230)) (node (node (lf 95118293049477) (lf 62129856929839) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119098552453) (lf 3326247) (lf 95119098552453) (lf 95119098552453)) (lf 12148121757) (lf 16443416773)) (node (node (lf 114909770817673) (lf 69827109511255) (lf 114909770817673) (lf 114909770817673)) (node (lf 58826892337163) (lf 3408201) (lf 58826892337163) (lf 58826892337163)) (lf 55531042054213) (lf 6241869851))) (node (node (node (lf 7231862348606289805445) (lf 123710025212113) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969714099905612644488) (lf 140204310257855) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 3457393) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206375243915)) (node (node (lf 5033271307) (lf 66527500738601) (lf 5033271307) (lf 5033271307)) (node (lf 105014031999119) (lf 3440913) (lf 105014031999119) (lf 105014031999119)) (lf 66524279021593) (lf 8781587041621250719886)) (node (node (lf 43431850270727) (lf 140203907735787) (lf 43431850270727) (lf 43431850270727)) (node (lf 30239724199943) (lf 3457325) (lf 30239724199943) (lf 30239724199943)) (lf 69823350956079) (lf 14967038151)) (node (node (lf 29139004465157) (lf 140204310192311) (lf 29139004465157) (lf 29139004465157)) (node (lf 24741897609229) (lf 3359055) (lf 24741897609229) (lf 24741897609229)) (lf 1026932878649892996) (lf 53332555767837))) (node (node (node (lf 13355835527) (lf 876647) (lf 13355835527) (lf 13355835527)) (node (lf 10404368998033204142090) (lf 8523620417) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11363716797751741415444) (lf 3449251) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 12249124504285601153092)) (node (node (lf 13624369291) (lf 8255266891) (lf 13624369291) (lf 13624369291)) (node (lf 123705863954585) (lf 3375385) (lf 123705863954585) (lf 123705863954585)) (lf 106115288604825) (lf 132506252353741)) (node (node (lf 113809185431687) (lf 9372026984762366017742) (lf 113809185431687) (lf 113809185431687)) (node (lf 1035927981531652230) (lf 3473717) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691372703) (lf 53332287332377)) (node (node (lf 954862087519248516) (lf 136905708437720) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34637770743847) (lf 3408215) (lf 34637770743847) (lf 34637770743847)) (lf 118211393167559) (lf 139103053717709))) (node (node (node (lf 40133852209157) (lf 107598678076773038304034852) (lf 40133852209157) (lf 40133852209157)) (node (lf 1279072873654468628) (lf 14167657960940944228416) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4228309015) (lf 3211649) (lf 4228309015) (lf 4228309015)) (lf 990906280989769868)) (node (node (lf 24740957888517) (lf 59930564993069) (lf 24740957888517) (lf 24740957888517)) (node (lf 8265006124671624773776) (lf 3490077) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16845889723) (lf 5973385285)) (node (node (lf 9346855575561) (lf 64328208916533) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716168335497) (lf 3408193) (lf 101716168335497) (lf 101716168335497)) (lf 4362592313) (lf 123709622493385)) (node (node (lf 100615985504407) (lf 140204713140459) (lf 100615985504407) (lf 100615985504407)) (node (lf 131404458746027) (lf 3375457) (lf 131404458746027) (lf 131404458746027)) (lf 48933166964745) (lf 53332689936415))))) (node (node (node (node (node (lf 90119) (lf 69825364418639) (lf 90119) (lf 90119)) (node (lf 100615985488007) (lf 139654822969530) (lf 100615985488007) (lf 100615985488007)) (node (lf 8781505959783715651750) (lf 3514795) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532535098123534404)) (node (node (lf 40134926082057) (lf 1892455) (lf 40134926082057) (lf 40134926082057)) (node (lf 10537361557) (lf 3227907) (lf 10537361557) (lf 10537361557)) (node (lf 12819308727) (lf 1179664) (lf 12819308727) (lf 12819308727)) (lf 61028197556295)) (node (node (lf 95117487743115) (lf 68727060930605) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741763391493) (lf 3473695) (lf 24741763391493) (lf 24741763391493)) (lf 12953542813) (lf 6241820693)) (node (node (lf 149534722342920) (lf 13724936101521842143284) (lf 149534722342920) (lf 149534722342920)) (node (lf 828759099802173604) (lf 3547567) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115691389089) (lf 136903762026649))) (node (node (node (lf 78582687194285503361908741) (lf 140202699514015) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10330428896601853558792) (lf 8523604031) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318390276241) (lf 3391851) (lf 97318390276241) (lf 97318390276241)) (lf 43435877294091)) (node (node (lf 110512261243017) (lf 1108016365720617126) (lf 110512261243017) (lf 110512261243017)) (node (lf 52228882915343) (lf 3522821) (lf 52228882915343) (lf 52228882915343)) (lf 66524279136297) (lf 131405666967695)) (node (node (lf 7526974222789667537028) (lf 69826572574767) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 125905692565637) (lf 3506473) (lf 125905692565637) (lf 125905692565637)) (lf 1135012671697354924) (lf 5973401671)) (node (node (lf 7674638247921714299016) (lf 13798732086666477748278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 10994736881380318601226) (lf 3162443) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11953940565910847266820) (lf 8255135771))) (node (node (node (lf 4764852231) (lf 123709890961569) (lf 4764852231) (lf 4764852231)) (node (lf 1269787) (lf 1148555359906676926) (lf 1269787) (lf 1269787)) (node (lf 168229171806260) (lf 3195253) (lf 168229171806260) (lf 168229171806260)) (lf 128656686538890)) (node (node (lf 5033385995) (lf 66527500509225) (lf 5033385995) (lf 5033385995)) (node (lf 8191075032088930599054) (lf 3195157) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115288719513) (lf 132505178595533)) (node (node (lf 43432789794827) (lf 132507192058031) (lf 43432789794827) (lf 43432789794827)) (node (lf 10847144912193109417990) (lf 3440943) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 34638307647519) (lf 16577650839)) (node (node (lf 10182981046451145187332) (lf 2039929) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11068532857727317475340) (lf 3539279) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 56630151028807) (lf 51132995575837))) (node (node (node (lf 1122313) (lf 15705358564) (lf 1122313) (lf 1122313)) (node (lf 102815008792731) (lf 8389533761) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482901) (lf 3244411) (lf 1482901) (lf 1482901)) (lf 114912724082829)) (node (node (lf 24740152582155) (lf 16040943819) (lf 24740152582155) (lf 24740152582155)) (node (lf 106113677893785) (lf 3522841) (lf 106113677893785) (lf 106113677893785)) (lf 9150418326558640242840) (lf 132505178546321)) (node (node (lf 113810124955787) (lf 7584211049) (lf 113810124955787) (lf 113810124955787)) (node (lf 31338833174537) (lf 3211577) (lf 31338833174537) (lf 31338833174537)) (lf 105015911243935) (lf 53332287234073)) (node (node (lf 30238247673863) (lf 136905573990584) (lf 30238247673863) (lf 30238247673863)) (node (lf 61027123585063) (lf 3391835) (lf 61027123585063) (lf 61027123585063)) (lf 127007083520135) (lf 1135030266232471708)))) (node (node (node (node (lf 1138823) (lf 105785658228184424664186958) (lf 1138823) (lf 1138823)) (node (lf 963870386419851398) (lf 8389501021) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8781505959233624260750) (lf 3228003) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12101532535098123517960)) (node (node (lf 92919001325703) (lf 7047274535) (lf 92919001325703) (lf 92919001325703)) (node (lf 88521223348365) (lf 3293443) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292327) (lf 1376296) (lf 12819292327) (lf 12819292327)) (lf 61029271330887)) (node (node (lf 112711552835723) (lf 59930162339885) (lf 112711552835723) (lf 112711552835723)) (node (lf 55528088969221) (lf 3227941) (lf 55528088969221) (lf 55528088969221)) (lf 16980074653) (lf 14832836821)) (node (node (lf 97317584773263) (lf 136905641205973) (lf 97317584773263) (lf 97317584773263)) (node (lf 828759099802157192) (lf 3342661) (lf 828759099802157192) (lf 828759099802157192)) (lf 12953460897) (lf 136903761928345))) (node (node (node (lf 13221568645) (lf 1144036915261587614) (lf 13221568645) (lf 13221568645)) (node (lf 10330573028832560971784) (lf 140204578889951) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 132503030833297) (lf 3244399) (lf 132503030833297) (lf 132503030833297)) (lf 50033081278475)) (node (node (lf 7379454317793297612932) (lf 66527500755017) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551816850382935736334) (lf 3424519) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 66524816023605) (lf 122609439694991)) (node (node (lf 7527046286980976582788) (lf 61030076637231) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1026919682631049348) (lf 3244331) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738356244527) (lf 5839052823)) (node (node (lf 1220629) (lf 140204444672231) (lf 1220629) (lf 1220629)) (node (lf 102815948431499) (lf 3342667) (lf 102815948431499) (lf 102815948431499)) (lf 112713432342661) (lf 68725987057755))) (node (node (node (lf 79187223900077411688054791) (lf 8302034753247350751392) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32437539397643) (lf 8523849825) (lf 32437539397643) (lf 32437539397643)) (node (lf 12483739828) (lf 3342709) (lf 12483739828) (lf 12483739828)) (lf 42336231399437)) (node (node (lf 10403029131) (lf 7449976939) (lf 10403029131) (lf 10403029131)) (node (lf 8191210140077751713934) (lf 3326229) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614297241) (lf 114912858284177)) (node (node (lf 43433863536647) (lf 140203773485263) (lf 43433863536647) (lf 43433863536647)) (node (lf 100616656707719) (lf 3162419) (lf 100616656707719) (lf 100616656707719)) (lf 96114251527134608856891438) (lf 66526963769431)) (node (node (lf 99516339658901) (lf 8121032793) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 3277139) (lf 11879686315) (lf 11879686315)) (lf 56629748359175) (lf 105181121531399715726983196))) (node (node (node (lf 22541666164743) (lf 7047258149) (lf 22541666164743) (lf 22541666164743)) (node (lf 102265185853578) (lf 8120967233) (lf 102265185853578) (lf 102265185853578)) (node (lf 16443154581) (lf 3391869) (lf 16443154581) (lf 16443154581)) (lf 121510062301381)) (node (node (lf 42334217674763) (lf 15772246187) (lf 42334217674763) (lf 42334217674763)) (node (lf 123708011454621) (lf 3277083) (lf 123708011454621) (lf 123708011454621)) (lf 3959775259) (lf 712789)) (node (node (lf 6420178585566483398790) (lf 16175186128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 57727112224777) (lf 3473723) (lf 57727112224777) (lf 57727112224777)) (lf 140200551833775) (lf 103972048106303450790821912)) (node (node (lf 47830836371463) (lf 69827243499579) (lf 47830836371463) (lf 47830836371463)) (node (lf 11142328842320922066958) (lf 3293533) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1035945575462789254) (lf 53332690034767)))) (node (node (node (node (lf 1409359877) (lf 140202833862871) (lf 1409359877) (lf 1409359877)) (node (lf 48929945346069) (lf 16980599029) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849709) (lf 3391845) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608)) (node (node (lf 92918464454789) (lf 6912794663) (lf 92918464454789) (lf 92918464454789)) (node (lf 10537312397) (lf 3391749) (lf 10537312397) (lf 10537312397)) (node (lf 16577388711) (lf 1638472) (lf 16577388711) (lf 16577388711)) (lf 12322848423038629232654)) (node (node (lf 95118293082253) (lf 1957999) (lf 95118293082253) (lf 95118293082253)) (node (lf 10773348927599102173188) (lf 3211559) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12953428125) (lf 14832804037)) (node (node (lf 97317584773261) (lf 1135043461982617780) (lf 97317584773261) (lf 97317584773261)) (node (lf 58827026571307) (lf 3293511) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 6376104027))) (node (node (node (lf 11074183301) (lf 6510321753) (lf 11074183301) (lf 11074183301)) (node (lf 119309428007063) (lf 140204578693311) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607889) (lf 3375473) (lf 132504104607889) (lf 132504104607889)) (lf 12175328519692063694858)) (node (node (lf 1006739467) (lf 62129454227529) (lf 1006739467) (lf 1006739467)) (node (lf 10551960982613777367054) (lf 3440907) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 35737953443865) (lf 131406606491791)) (node (node (lf 43431850270731) (lf 69826438094895) (lf 43431850270731) (lf 43431850270731)) (node (lf 56628003282983) (lf 3375405) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 14564384967)) (node (node (lf 29138736029701) (lf 136905775440055) (lf 29138736029701) (lf 29138736029701)) (node (lf 1053944578930204810) (lf 3457357) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125908377247941) (lf 68725718605853))) (node (node (node (lf 13355786375) (lf 1013430876934635680) (lf 13355786375) (lf 13355786375)) (node (lf 50029859659787) (lf 8523817025) (lf 50029859659787) (lf 50029859659787)) (node (lf 7852204085) (lf 3309943) (lf 7852204085) (lf 7852204085)) (lf 59929625468997)) (node (node (lf 11476787339) (lf 8255299691) (lf 11476787339) (lf 11476787339)) (node (lf 123705863954589) (lf 3277079) (lf 123705863954589) (lf 123705863954589)) (lf 101716973658265) (lf 123709085556937)) (node (node (lf 113809185431691) (lf 140203773452463) (lf 113809185431691) (lf 113809185431691)) (node (lf 127005875364007) (lf 3309875) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 66526426882073)) (node (node (lf 117110136316053) (lf 136905775554777) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611185293) (lf 3424597) (lf 11611185293) (lf 11611185293)) (lf 12027736550504854519879) (lf 139103322218701))) (node (node (node (lf 22541129293829) (lf 7852564549) (lf 22541129293829) (lf 22541129293829)) (node (lf 51129237020685) (lf 14167666970339759095872) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825655831) (lf 3359103) (lf 3825655831) (lf 3825655831)) (lf 990906280989769924)) (node (node (lf 24740957921293) (lf 62129722712109) (lf 24740957921293) (lf 24740957921293)) (node (lf 123708011454609) (lf 3391773) (lf 123708011454609) (lf 123708011454609)) (lf 1532059) (lf 1761493)) (node (node (lf 7600842271574581174406) (lf 132507124760752) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 10920940888539839889416) (lf 3326271) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9371810785588751548590) (lf 136903762043081)) (node (node (lf 10256777044238889312262) (lf 13946306041455445753914) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015105904807) (lf 3277151) (lf 105015105904807) (lf 105015105904807)) (lf 57729259987013) (lf 69825498701911)))) (node (node (node (node (lf 4630618117) (lf 140202833862815) (lf 4630618117) (lf 4630618117)) (node (lf 31337759285257) (lf 2089087) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751783057) (lf 3506535) (lf 106114751783057) (lf 106114751783057)) (lf 972891882211803272)) (node (node (lf 110512261111941) (lf 16040911015) (lf 110512261111941) (lf 110512261111941)) (node (lf 17044242358287) (lf 3457285) (lf 17044242358287) (lf 17044242358287)) (node (lf 35737953558569) (lf 1966192) (lf 35737953558569) (lf 35737953558569)) (lf 100949364644899552838074382)) (node (node (lf 112710479093893) (lf 69826572574823) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692598437) (lf 3375401) (lf 125905692598437) (lf 125905692598437)) (lf 16980025517) (lf 14295802005)) (node (node (lf 114910844559497) (lf 66528440279127) (lf 114910844559497) (lf 114910844559497)) (node (lf 32438747488267) (lf 3424585) (lf 32438747488267) (lf 32438747488267)) (lf 46734143692805) (lf 6376087627))) (node (node (node (lf 1105927) (lf 123710025212065) (lf 1105927) (lf 1105927)) (node (lf 7969822190145161576596) (lf 140203773386943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827363070096) (lf 3482023) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206509461643)) (node (node (lf 1812062219) (lf 57731139051561) (lf 1812062219) (lf 1812062219)) (node (lf 122606218043535) (lf 3457297) (lf 122606218043535) (lf 122606218043535)) (lf 94300641436780481776877608) (lf 8781650092566125297806)) (node (node (lf 25840603766799) (lf 132507192090831) (lf 25840603766799) (lf 25840603766799)) (node (lf 56628003266567) (lf 3506477) (lf 56628003266567) (lf 56628003266567)) (lf 69823350956063) (lf 16577716439)) (node (node (lf 46731190509573) (lf 135805189939383) (lf 46731190509573) (lf 46731190509573)) (node (lf 59926403964965) (lf 3408207) (lf 59926403964965) (lf 59926403964965)) (lf 1026937276696404100) (lf 68725987057741))) (node (node (node (lf 11208417415) (lf 194620672491620) (lf 11208417415) (lf 11208417415)) (node (lf 10404369013426501156891) (lf 8389599345) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515701) (lf 3162491) (lf 1515701) (lf 1515701)) (lf 12249052438445024641036)) (node (node (lf 13624500363) (lf 8255266859) (lf 13624500363) (lf 13624500363)) (node (lf 106113677910161) (lf 3408153) (lf 106113677910161) (lf 106113677910161)) (lf 136902151184553) (lf 123709085556881)) (node (node (lf 96217938927759) (lf 8855513644349823500462) (lf 96217938927759) (lf 96217938927759)) (node (lf 1384489) (lf 3506485) (lf 1384489) (lf 1384489)) (lf 140200686117047) (lf 66526426865737)) (node (node (lf 1237015) (lf 136905708437688) (lf 1237015) (lf 1237015)) (node (lf 61026049810471) (lf 3424599) (lf 61026049810471) (lf 61026049810471)) (lf 127007486189767) (lf 121510330736797))) (node (node (node (lf 40134925950981) (lf 16443547845) (lf 40134925950981) (lf 40134925950981)) (node (lf 1279072873654468620) (lf 3162371) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 7986470967) (lf 3244417) (lf 7986470967) (lf 7986470967)) (lf 990904631520952460)) (node (node (lf 42333143932933) (lf 68727060930661) (lf 42333143932933) (lf 42333143932933)) (node (lf 8265006124671624741008) (lf 3522845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12550758555) (lf 7852466261)) (node (node (lf 1224988445433233416) (lf 13724936103172250566740) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716705222821) (lf 3440961) (lf 101716705222821) (lf 101716705222821)) (lf 175926223028280) (lf 136904298930389)) (node (node (lf 118208171548823) (lf 140204713140411) (lf 118208171548823) (lf 118208171548823)) (node (lf 131403384971407) (lf 3408225) (lf 131403384971407) (lf 131403384971407)) (lf 57729259986953) (lf 69825498701855))))) (node (node (node (node (node (lf 141837671120900) (lf 52232641437727) (lf 141837671120900) (lf 141837671120900)) (node (lf 118209782210711) (lf 2072701) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781442908838841073806) (lf 3539297) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12101460469257547055112)) (node (node (lf 84122371432583) (lf 7449944167) (lf 84122371432583) (lf 84122371432583)) (node (lf 121506572230805) (lf 3252619) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416639143) (lf 1245208) (lf 12416639143) (lf 12416639143)) (lf 61029271330891)) (node (node (lf 112709673787531) (lf 62129722466349) (lf 112709673787531) (lf 112709673787531)) (node (lf 55528357437477) (lf 3490079) (lf 55528357437477) (lf 55528357437477)) (lf 16980123835) (lf 7852433477)) (node (node (lf 149534722326536) (lf 139104933028069) (lf 149534722326536) (lf 149534722326536)) (node (lf 792726454291169416) (lf 3178821) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691323553) (lf 136904298930377))) (node (node (node (lf 9463472261) (lf 1144037465621446862) (lf 9463472261) (lf 9463472261)) (node (lf 10330573011789929414664) (lf 69827243663423) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 132503030833321) (lf 3506539) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499)) (node (node (lf 6198790635083801870468) (lf 66528037642343) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52231030431771) (lf 3547567) (lf 52231030431771) (lf 52231030431771)) (lf 66524279136281) (lf 131405532717255)) (node (node (lf 7527046280383705464964) (lf 62129856700463) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 810742502202318980) (lf 3522857) (lf 810742502202318980) (lf 810742502202318980)) (lf 1135012671697354908) (lf 5973401623)) (node (node (lf 7674638256168252850316) (lf 13798732086666477617206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816082665643) (lf 3244363) (lf 102816082665643) (lf 102816082665643)) (lf 11953940565911115702276) (lf 104576584825608357357895706))) (node (node (node (lf 2617434119) (lf 123709890896033) (lf 2617434119) (lf 2617434119)) (node (lf 17044376608779) (lf 1148553160883421374) (lf 17044376608779) (lf 17044376608779)) (node (lf 1499317) (lf 3228021) (lf 1499317) (lf 1499317)) (lf 1679437)) (node (node (lf 5033517067) (lf 108807751488355205487820840) (lf 5033517067) (lf 5033517067)) (node (lf 8191210140627843104918) (lf 3227925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184567) (lf 114912858316945)) (node (node (lf 43433863536651) (lf 140203907735759) (lf 43433863536651) (lf 43433863536651)) (node (lf 100617059377319) (lf 3457327) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672815) (lf 9076798002144061472918)) (node (node (lf 10182981059645284720644) (lf 66528440164409) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1351139264859291660) (lf 3162451) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 43435608825863) (lf 68725718556701))) (node (node (node (lf 13745036271623) (lf 1876069) (lf 13745036271623) (lf 13745036271623)) (node (lf 102815008776331) (lf 8389402689) (lf 102815008776331) (lf 102815008776331)) (node (lf 2007221) (lf 3277179) (lf 2007221) (lf 2007221)) (lf 121509793849541)) (node (node (lf 42332338626571) (lf 16040943787) (lf 42332338626571) (lf 42332338626571)) (node (lf 123705863938201) (lf 3162395) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 132506252353681)) (node (node (lf 96217938911367) (lf 7584194665) (lf 96217938911367) (lf 96217938911367)) (node (lf 57728185999399) (lf 3309881) (lf 57728185999399) (lf 57728185999399)) (lf 140200551866543) (lf 66526963769369)) (node (node (lf 47830433718279) (lf 2056315) (lf 47830433718279) (lf 47830433718279)) (node (lf 61027123585039) (lf 3539291) (lf 61027123585039) (lf 61027123585039)) (lf 127008023109831) (lf 1135030266232406172)))) (node (node (node (node (lf 9262121092) (lf 105785658228184424664186910) (lf 9262121092) (lf 9262121092)) (node (lf 1253401) (lf 68727329366109) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 3260771) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217)) (node (node (lf 110511187370119) (lf 7449927751) (lf 110511187370119) (lf 110511187370119)) (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 12819292311) (lf 1409068) (lf 12819292311) (lf 12819292311)) (lf 52232104501263)) (node (node (lf 86321394720901) (lf 68726792233005) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528894341157) (lf 3260709) (lf 55528894341157) (lf 55528894341157)) (lf 12953493677) (lf 14564368581)) (node (node (lf 114909770817679) (lf 136905641205941) (lf 114909770817679) (lf 114909770817679)) (node (lf 1400875) (lf 3162439) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 8265118743802991411352))) (node (node (node (lf 10000375941) (lf 1843297) (lf 10000375941) (lf 10000375941)) (node (lf 101715631349911) (lf 140204578889919) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751733905) (lf 3260783) (lf 106114751733905) (lf 106114751733905)) (lf 58829174300683)) (node (node (lf 7379454317793767399558) (lf 66527500754985) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10551960965571011592206) (lf 3490055) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 31339638497305) (lf 131406606491847)) (node (node (lf 1171471) (lf 69826438291535) (lf 1171471) (lf 1171471)) (node (lf 1368103) (lf 3260715) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 7986667543)) (node (node (lf 15944596496389) (lf 140204444672215) (lf 15944596496389) (lf 15944596496389)) (node (lf 129205167038635) (lf 3375437) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 53332555816989))) (node (node (node (lf 9597689991) (lf 1013431976714764448) (lf 9597689991) (lf 9597689991)) (node (lf 50029725442059) (lf 8523849793) (lf 50029725442059) (lf 50029725442059)) (node (lf 1482805) (lf 3211639) (lf 1482805) (lf 1482805)) (lf 59929625469003)) (node (node (lf 11476770955) (lf 8255283307) (lf 11476770955) (lf 11476770955)) (node (lf 88521357631641) (lf 3162391) (lf 88521357631641) (lf 88521357631641)) (lf 106115288703145) (lf 132506252353743)) (node (node (lf 43433863667727) (lf 140203773485231) (lf 43433863667727) (lf 43433863667727)) (node (lf 127005875314855) (lf 3195187) (lf 127005875314855) (lf 127005875314855)) (lf 96114251527134608856891422) (lf 53332287348761)) (node (node (lf 117108525703317) (lf 8121032761) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 3293523) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 123709890928845))) (node (node (node (lf 40133852209159) (lf 7852630117) (lf 40133852209159) (lf 40133852209159)) (node (lf 1286173) (lf 7584096321) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 3416479) (lf 1499191) (lf 1499191)) (lf 114912724033677)) (node (node (lf 15944059559941) (lf 1126030764498567338) (lf 15944059559941) (lf 15944059559941)) (node (lf 106113677861009) (lf 3293467) (lf 106113677861009) (lf 106113677861009)) (lf 11585104751532957843482) (lf 745557)) (node (node (lf 7600770206283894702214) (lf 16175186096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 57728185999369) (lf 3506491) (lf 57728185999369) (lf 57728185999369)) (lf 140200551833759) (lf 123709622509769)) (node (node (lf 47832447049751) (lf 67627146502203) (lf 47832447049751) (lf 47832447049751)) (node (lf 11142328850567594852366) (lf 3342685) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1035945575865442438) (lf 69825498701915)))) (node (node (node (node (lf 2483101701) (lf 123710025162911) (lf 2483101701) (lf 2483101701)) (node (lf 31337759301641) (lf 16980599005) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783081) (lf 3457381) (lf 106114751783081) (lf 106114751783081)) (lf 936859236700815496)) (node (node (lf 110510650499205) (lf 108203214782563847118569510) (lf 110510650499205) (lf 110510650499205)) (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (node (lf 16577388695) (lf 1671244) (lf 16577388695) (lf 16577388695)) (lf 12322920480632667160590)) (node (node (lf 112710479126669) (lf 69826572574827) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773348927599370608644) (lf 3260711) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16980123821) (lf 16443482325)) (node (node (lf 114909770817677) (lf 1135041811574325428) (lf 114909770817677) (lf 114909770817677)) (node (lf 32438613270539) (lf 3342663) (lf 32438613270539) (lf 32438613270539)) (lf 55530505183301) (lf 6241869899))) (node (node (node (lf 13221666949) (lf 1585320401457348696) (lf 13221666949) (lf 13221666949)) (node (lf 101715631349897) (lf 140204310388959) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 3408241) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509478091)) (node (node (lf 1812045835) (lf 62129454227497) (lf 1812045835) (lf 1812045835)) (node (lf 88521357582479) (lf 3375377) (lf 88521357582479) (lf 88521357582479)) (lf 66524816023593) (lf 8781650092566125297862)) (node (node (lf 17043571204103) (lf 110621361578709332567834702) (lf 17043571204103) (lf 17043571204103)) (node (lf 30239321546759) (lf 3391789) (lf 30239321546759) (lf 30239321546759)) (lf 69823350956087) (lf 16577667287)) (node (node (lf 46730922074117) (lf 136905775308983) (lf 46730922074117) (lf 46730922074117)) (node (lf 1053944579064422538) (lf 3490125) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125907840311429) (lf 53332555767885))) (node (node (node (lf 10134610055) (lf 843877) (lf 10134610055) (lf 10134610055)) (node (lf 50031738740763) (lf 8523751521) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557072917) (lf 3342711) (lf 3557072917) (lf 3557072917)) (lf 51132458639373)) (node (node (lf 13624270987) (lf 7449960523) (lf 13624270987) (lf 13624270987)) (node (lf 88521357598865) (lf 3293463) (lf 88521357598865) (lf 88521357598865)) (lf 136901614280873) (lf 132505178579145)) (node (node (lf 87420906365063) (lf 131407143362735) (lf 87420906365063) (lf 87420906365063)) (node (lf 1035927981531660455) (lf 3326259) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117051) (lf 53332287332425)) (node (node (lf 117108525670533) (lf 136905775554745) (lf 117108525670533) (lf 117108525670533)) (node (lf 792728653582860428) (lf 3473749) (lf 792728653582860428) (lf 792728653582860428)) (lf 12027736550504451858438) (lf 123709890863261))) (node (node (node (lf 40133315338245) (lf 7852564517) (lf 40133315338245) (lf 40133315338245)) (node (lf 1279038238836817932) (lf 14167666970339222224960) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7986421815) (lf 3383707) (lf 7986421815) (lf 7986421815)) (lf 8117504253868195217548)) (node (node (lf 42333143965709) (lf 68726792478797) (lf 42333143965709) (lf 42333143965709)) (node (lf 7084274890716363292816) (lf 3440925) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 2056379) (lf 1753300)) (node (node (lf 7600842271574514024582) (lf 16174940336) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10920940896786378440712) (lf 3350935) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 9371806279240076607646) (lf 119311441666201)) (node (node (lf 10256777044239291965446) (lf 13946297033705294348346) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96218744414351) (lf 3318163) (lf 96218744414351) (lf 96218744414351)) (lf 40136939708425) (lf 53332690001951)))) (node (node (node (node (lf 2483200005) (lf 140202699579599) (lf 2483200005) (lf 2483200005)) (node (lf 48929945329673) (lf 8523800687) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607919) (lf 3211625) (lf 132504104607919) (lf 132504104607919)) (lf 1663051)) (node (node (lf 92919001391241) (lf 16577781959) (lf 92919001391241) (lf 92919001391241)) (node (lf 34636696870935) (lf 3482023) (lf 34636696870935) (lf 34636696870935)) (node (lf 35737953558553) (lf 2031736) (lf 35737953558553) (lf 35737953558553)) (lf 114912858300559)) (node (node (lf 112711552835717) (lf 62129856897103) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517145063557) (lf 3408169) (lf 99517145063557) (lf 99517145063557)) (lf 16980025501) (lf 16443416725)) (node (node (lf 114910844690577) (lf 69826975031351) (lf 114910844690577) (lf 114910844690577)) (node (lf 58827831894059) (lf 3457353) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715013) (lf 6376087579))) (node (node (node (lf 1543577607) (lf 123710025179345) (lf 1543577607) (lf 1543577607)) (node (lf 7969822186296669536392) (lf 1148555360443678942) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 450613) (lf 3506545) (lf 450613) (lf 450613)) (lf 128656686547147)) (node (node (lf 2885804043) (lf 66528037642313) (lf 2885804043) (lf 2885804043)) (node (lf 122608365592727) (lf 3490065) (lf 122608365592727) (lf 122608365592727)) (lf 94300641436780481776877592) (lf 8781650092566125265038)) (node (node (lf 43432789811215) (lf 132507192090799) (lf 43432789811215) (lf 43432789811215)) (node (lf 56628540137479) (lf 3522861) (lf 56628540137479) (lf 56628540137479)) (lf 34638576082975) (lf 14967038103)) (node (node (lf 46732801187861) (lf 1144050661371723990) (lf 46732801187861) (lf 46732801187861)) (node (lf 59926403964941) (lf 3440975) (lf 59926403964941) (lf 59926403964941)) (lf 1026937276964839556) (lf 53332555702301))) (node (node (node (lf 13355901063) (lf 1892581) (lf 13355901063) (lf 13355901063)) (node (lf 10404369013426366930954) (lf 8389599329) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416622757) (lf 3187075) (lf 12416622757) (lf 12416622757)) (lf 12249124496039062568972)) (node (node (lf 7453250302387237781643) (lf 7181262891) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863954577) (lf 3424537) (lf 123705863954577) (lf 123705863954577)) (lf 136902151184537) (lf 132505178579089)) (node (node (lf 113810124972175) (lf 9372022478413690945710) (lf 113810124972175) (lf 113810124972175)) (node (lf 31338833174565) (lf 3424567) (lf 31338833174565) (lf 31338833174565)) (lf 106115691307167) (lf 48933972287513)) (node (node (lf 17044108140551) (lf 1121531563521802424) (lf 17044108140551) (lf 17044108140551)) (node (lf 34637770743823) (lf 3178841) (lf 34637770743823) (lf 34637770743823)) (lf 113812943986823) (lf 139103053717661))) (node (node (node (lf 22541666230281) (lf 16443547813) (lf 22541666230281) (lf 22541666230281)) (node (lf 10478164980977407000588) (lf 3187075) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3691307031) (lf 3277185) (lf 3691307031) (lf 3691307031)) (lf 990906280989720716)) (node (node (lf 42334217674757) (lf 62129722662989) (lf 42334217674757) (lf 42334217674757)) (node (lf 8265006124671490523280) (lf 3359007) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16845856939) (lf 5973385237)) (node (node (lf 1224988445433233416) (lf 13724936103172250566708) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716168319113) (lf 3473729) (lf 101716168319113) (lf 101716168319113)) (lf 12953575601) (lf 123709622493337)) (node (node (lf 100615582834823) (lf 139105067163835) (lf 100615582834823) (lf 100615582834823)) (node (lf 131404458746023) (lf 3440993) (lf 131404458746023) (lf 131404458746023)) (lf 57730333745221) (lf 69825364451407))))))
set_option maxRecDepth 524288 in
private def p700083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c12f8de31509381649e894310c9380e4bb8c9c9c0311bc6ffc5050a221132578ca9315e137f60f082b508e208aa6fbc521191d37d66288bca99e7252468984048dcb0f3c1c2419f84e2322464d8d73190a0ba46498a6719420b8c6438d1f14de327452d8ca31bf2147c1688c8b016e006c0cf87050f3637dc41886f303c633ec0038cf30dbe1b4c3728c971932325432b86510b86052c0378df18d2a181c67ccbbb18ee2e62679ccf9191a12d4036822b15be2a6c5be8cf299f71e6c3828a7d1be22a120cfca67194229bc64e8a5b194637e45368c9f19f6338c0cd819f031e1b4c3728bfb17fe300c64c8c9515562a6c55187fb15fe2b7c5c08dfd0af60a7c29c822b192202146fa8347191937f62be849b042612d415a8c8d029e32441a3838a99f737e44d88cf9191a12d467d88370fd61fec64c8947147e291c50a848513b933ee6018aa3170233ea6fdc9b11a2937e63a48767193e26c44f189db090a261c50a8da1148137de3cd8705178e2f2c6f8ca7f150e2b0c5758df09beb344c4a4840a9be725246484df184be11040e44def9bae32426f6c73b114937ae042822a9bd326bc24d8d1b13c627743998a13147e36864a08da09bcf36f412f8de59796378e6288aea9bc3251c4ba4ddf896a377667c8c8c9bb7317c62e4dd98dca32526ebc94912dd36ee5a684449b5b32546c9c6e512ed359e2228b4d16a229fc5438ac315d6359c0e44d73993609c46448245035a038414c8dad1b76364c28a85050a22323c07c8c970fba1bdc2268ca114be293464f8ca3098e26dc2ae8d710e6635ca6eacac91ba733440034dd18eea184a583caa3160d373e29a81eb056937363798dcb9586317c5e34dc9863a220a6e3c23b0912090a6e2cc5f1699370e4a2893f10c937066a8825e9b7f317c57340a5814a32325f8cc6317e136f63a7875b0de536ee29087e1191e03e464b4db983ba08aa6dbc7450e7a0b1a6dac9dd0e6e27926d9cc011b6330f455e4d7b9af62af26d7caa7170536b61388c89193632146c985190a0a1444650844d14c6297c5268c9d193e328c21a84c70aba16426d5c06d066608ac6d4c3771b4f2b84591cc3d1645369648a8a449b47278c64f4d9794fe2f1c3794d93835a03841388c89048a0a6464d8c931b26365c65087df142e286437b8a6d14b6327c65189b713ba352c39989da9b4324ec4324d9f93b6327a6cec9e5193d362e3f58d8b1939366e5368a5b193e328c4db88230ade290a6cccc771681365e5338c929b2b02540074d93992609c46448c9b1a3e36465338ca09b1f097c2228d8d95d631445a84c3b987a30ea6c5c7fd0ff6328c64c89471489362664c89471939146e28d85090899361e16382c902ae082a6c2c29b1ac335846c1c23d048601441064d81970235fe6028c029afb30ec6bdcc3d16fd35e65be8d7798b62b7a6bac8151ae7290c52388e314052c9e5538b269ae326dc4f14d6f898a080c6b54d6d9492327a63acc7718e935ae3b9823c98db31bc6364d69838607142208d678dde097a6b2c7d30dee081c40b82c6812f025c64a4d639486328a6b0c70d0ded357e2ad81fb098a0b1c11e8d5d8e1a356e39986f69ab3024c0074d57890a11326aac09f1919354e2e386949aa32b9c62f8ac29a9f16b430e4d4d9a0a278a6a5c48b090a290a6a4c4490896138a6a3ca5914ca328c65088151a6935166a188171a0a34d442a4d439a0a214a6a0c81912b2058436886be9a7f0bc41204d3d842208543064d29936234a42264d3b9312262c4c386f7089a255440a89af0ada291a689c5671a2534e640a8d089a6f32a432280dd081934d63e886f69a672054698c9af1485348e4c38d2312aa26bc5204d2f8dc61f641758cbc9a5b1b8c3c3861a9a5720644ac8a449a5311744f24d27947e25544c389da9a4b159c4fe8a429a47262437b4d2190321b444254d1f8a3e14342264d1d8472321a68dc98713b934664a789fb1481345e66184cd191a02146434d058ee2341268aca3f148e27f4689c56d08993446297857c9a1f06bc0d98cd29a1b16642ca8cd3800e334c3794d0b913628fc50989da9a1326bc3a34d0790a221543998d058efa1bda681c15902a6003a680c39d02860fba67fc07f191a33f6213897699f733cc651853d0af933ce2be8539192210846794cf9886625da67bc9d7071925564a7895510c933d65278ca319e725244ba4cf195f22cee61e8b3a8bcb187430d85ab0b5a21942f2800e99df1b54660861d0c36212c2d48ced8e761bda675c561192133a641b866317fa339e6378bb099cb05840d24ce38da620dc3fd8c9899c325cc64e4cdf871e0f1a66ec7fb106d336e608885c99b30e441f748779032212a437c86f10ee0f2a66bc007151e2a3266ac391078132fe65f800719a72f34668cc311511333e51f8ca2899f130c267844c999b24fc6484ccb97fa33266378af4998f25246514cc593ca278c4c589b50899330e26b84cb089933063b7877b0ded32fe3d787bb0de50b7e16f8c84997b1e1c42a4cbb820a0ea41eb4cb98c6e19ea65bc52f0fe2095c15882b3008607d265ac49703fa2702659c4b9195a0294643434b991a0d2c6484cb18d8216b435b8caf8c72003a656c49b096e0e261c48c8c9957176c2d786f69953035c322469f8cfe1a7c33e4ca78d6e1afc06b8642994b183430280410bb1) (q (ReplayFast.packedGroup 6 0x9c412d8c93093e12ac6b384e70972327c24d8c89033e03840d682451c620b546b982930a4a32842908d1f191e03e464b8e29193a1b6c7094e298972327c52c8e291945384e33d896d1a0a278c42589b713621aac4164525992612e464f849b140e293c5328ca3193a384c29284671c6f34144f24e35830a0fbc719cd99156d384e25c8e13193d38c614c87d90fa6328437b8a4f14c2328c6f38c9e9c5f25b464e4e2d8f0e278a715c13f02f6326436188769c53322468f89b109363532677ccef1929385e36d8e171a0a212a713cc951c4b02047074e17902a385a711c49b1a3638866d0896c9c3f25044324ae3980a2b8a709c51b1362384a43bc29d027e21dc1154e1d8fd6212a43bcc990e9221da577cbf715dd386e4a48415148e21044b94e198102061270bc6f71a0a16a44258c95103232640408e15827e0612709c49b096a323421389e3109225da704c6e11929096e6b98c93033e09c464480b7048a006c0d680e1190e096c173800705321f643eb87d30dee325c3b980f9191e146c1018dc71ad6019424d848b090a35946de8c8b194604dc29e8e0e9bcb13c42264d7384e232240cf81ad01c2091464282eb05321f646508c931bca35ca700c7490ed2214c3718c949bcf34144d789e31b7a355e22e84f11aad37960cf8271191206b40708245190a0bac14c87d919421f4c37b86e7149e29846518c9f102a350a6e0c42d12ed36f640a8a4309ee35d26cdcc7715fd35ce5328c9c838b293c651419f84e232240e28519033d33ee5558ab69807097c6f286f285fb126412ccc8d068e32420cfcc0304e232240cf81c51ae60b946438c9b1942298c64e82fd04b20b4c64580b7003636f46b384531b36061455d8abd15362a7c56f8c010456077c150800719f620da6cdc137053a001c1158cfb15be316c6cd4dbd9c0232226cdcabb17fe061415288369807326c6508a63193a29346518271191235cc0cf81c510660b4c64582e5190e1d9464a8561016e0bf412c8de70f46061455b8aab17762b9c2c6896e8ac304f409f8c911932107c4a486cb12e90bf603f8081191a325421889770dae325c07c856084b3328412c801b04e2326c6448d73038a0b9464382d3191636f427584ed0882067c05b82fc95cf24544a386991931158628a8c8e85fb29346518a63193a061455b8abb157a2aac54d8a9f15fe2d045ce8c0105fa001c53e8a8119f629fc541883715862e443fd87f70392326438489471b96382464a42fd949a328c52f8c9f14c6327464481df056a1fac3fd8c99128e0bf46488e0b191a10c44b742fd8ac2291c4d88dfe84b3006c1388c9b191235cc0e282e5190e0b4c6458dbd0882298c64e819f016e04dc09e813f02f60a940038c91193229f45408cfb083e29fc541883715862e445ff81c915361bb43848b9d1b9632543658976838b067c0bc8d73193609c405b801b035a324c5378a6714da296c64e8ca1193e328c12c829b05fa083c12d8007026e366c7088185156e2af45558a9f15fe30046018ae708a6383c15388370e0a1e6c6e081c495cf096c00381c31ace2b0c6e78a7f0fe22b9c12f4c03835a327c14d8e11041e322422081c315862b1453f8a83178e2d946014e11807a0194034806b191a3254270878d13c608fc24b87450419300e27584ed0886110409b820f193e06147078ab7157a13045558a9f1682300460187eb0ff632644a38e0b192237ee68f851f1bf5382e19983e89807300c38288369b37083c12d8007026e29bc64e8a67194229b464f8a5b194632243a488330dfe07145618ac514fe2a0c5738bc716ca2f84601825f0de21db40358185156e2aac57f8dcf1ace114c707852b0a7232444a48d1f136213346b4c9df142a2902601c1370882110c27582570de607b415a8aff15562adc5bc81850afa01a4260425b94fa2a1453f8a8715862bac6b44259833e326c5378c9d14ce32845368c9f14b6328c1388c891ae602dc00d8c8b059e321c6cd825b04b22bac5438a851796001c033818515762af454d8a9f15be30046018e0b0af608ac23d81e71ace06e4379879b0f3e20da705c25b04b22bac5438a85000e019c70984531c1d300e6fc8d1e84b711042758e111c16384c10e80670afa001c5c08a8515462a1c6018aeb106e1e7c12d4d9b84e232246b98c8b059e326c52d8ca314de32740cf80b7048a006c0978d9b04b22bac5438a85000e00f409c813b192232642b88949104a0b3452384970e8a082a709ce111912322c70581851c1e2af424d8a9f180220dc3f58d1f136215bc4ee8a1514853846382879b0392354412d4d9b803602dc1388c9b033e29bc64e8c89191635cc1678c87088213ac705817b1b3615f47088b7d0f3e2a6c12d8adf15d608ac54380431bef2a140034d9b9936299c6508d9b192e03e46fb4d9b993629bc64e8a6d193e321c25a8c8d0936296c6518a671942347c4d8856f1b36106c4ee8c91142a05045208947193138462be8b7d17022a6c5518adf180608ac41b804319f6001a6cdcc9b14da327c52d8ca31362299c6508a6f193a126c4ee897713c6262450a86d71b361e3a705c75b0eca088410f81c9192a2b0c53f8a7d000e382c707c1851c1b35ec2be4e0b827204ec6488c9912963826365896c9c0f155c2ae844c9b971834303888b0bb136f63ad844104ae07246e58dbc9bc7) (ReplayFast.packedGroup 6 0x19f41eb88ed0c893a3e36289729ae7321c229849b003606b407080f501ca32240e182cf1cbe35cc561829914fe099453e86f7000e1e1401e823d001e07ec016844d08ce1c82746ca4719453a2e213838b071a0c6418e851b092a278c4ee87110a42265a743ce87191d3a2602180f9191e03dc64d8e871925334666884449d0f3224742ca671d0714846504e5f859e397a740c9e313ca26c44c5844c9cff0b3c6b9851b0dee07ec3c2823c99cb10646724e718cf639c431c86370eea1792730cc8f0a4232226c8cdcd0391055e0a8815696132a9c5844a91800e2a4c5484043990a324c0218d911c2e326c7308e4e9cfb001c2e38e7b8c0e182c43585a692a7254c6514e7995062e4273bc56b089939d6222885d16a639ce6188c0e9cc312d464684b9193e10cc24d8c9b1cc225ba738c6390c6e17943c086f69cdf2a7c5cf4c2f951630ba668c00719a22d4a736c409192139ae432831d07ad39a64d689b106b6113418c83849ccf125c1054e5f84c60a62021cc93008629bc64d409f813e106472d4a419482328a72eca8d17ee3042728c78513121c8243bc877192d010e64e8d91190a385c64d8c930086325c36f8ddd01c21b7c33d849b192612dc64f896d11ca296c72f8ca29acf359c6514e3b998e1bda70ece2b16f1331e3c2823993122792021cc9d190a126c64d817b00363874645823904ea03ac0808c8f085a331c0218c8d1b270e2c4b7838d113a0c74432893b1ca1010e6428c9d0202323c21680eb04ea114c0bd801b093a364c64a896f008625da663c42d190e114c050809f192a32344b78977093a010e3698c990ff632dc71d8043000e2bfc53e8aab14fe2fec5618ce30dfe071a65bc53d0a72331a11cce1d1916321c229849b1936006c0d680e11912070c17182991586347c2908a7f08de323c53e8acf169a2f1c07680071ca632dc12182390e72124c7338c8d08660e2a65bc0ed190e05ec00d80e100ca028404f8d59192a32340698e5d192210840d386d31c76326438286510ff6052c2e38cb70d2a398e5828bc1987a2f0272ec44502920e447058b41168e2aac54f8b99160a0ab40218cb7009220cc38486069c771b4c64c87fb0296171c1598aff160a2aac54f8bfb1782338c34a86211c753876643849b193606b40708e5d19120404647842d190e0b5c24d81ad1cc6090c11c81a103f207f40a8800f1cce38746464e67990e12dc64f8e658f0a1bda731c42d12de321c24d809f191a12dc64f8e6194b6328c49d8e5f928221944c38a1b1456277272ec2d71caa0a626c8cd911935396e16b815d0341359616b8d64996f32dc2224e5997fe395e62d8b9c9b2336446494e5589ea0b8c1318d59048608e40fc81fd03f6003c37b844d0e1e118c01d4e5388e214bc2224d318a5614e429d8d3119150d1e207840b08120d1c1d3844c9ca3296c6514e41863a21923f2c26f0fc9385e64d8c931c2e3902727ca6f1939385e70b8e4d94da327a663ccc71921392e3628c989c2f126c0cf8e169c9326bc6514e3d8c1a182c38485c71c8d37164a2893f10ca0c7471e8384898313042228dc516c5391e6ea81c69c8b06140218e439b362ada720cd91193535ce1678d729a63328c4118d309c2f385c37b4e3f888a2a4c5ab4e3d87f20f5a021c2b10566010c0038a7d150229fc5418ac315a2071c37681f49c771bfc3a58e399b9a071a718cbfb1c5731dc5dd4cb78a5e38ac65b86f29c5b1cac0fa4e2b8fee07b41584e29847a360c713c49713c5387618d838c9acb359404381aa87570eac6484e1b98be30226f4cde91945385e50c8db49c271ae464c4dbd89de2c046378b6a9ab3021c6ac4d959ae6321a0abc157001d35ee0448d94996b290c5228899196935ce3bc81fd047935c65a08c77186935960d381ab02a23562138c49b033f1c3438b89e482f70384138819f02f632240d6824505da0a643ec8ca10fa61bdc6ff851115c6328c6b68cb99a0a131c6b84ae39c0e26ec6de452585da156c6b2425b8a36323a0bdc52504e232240cf80e1035a09146498e3105aa322c12d8d73016e006c1498ae3193e298452a8a6b1942328c64e85211a3e05ec647846f01f2325c36d8cb90a7232444a4896c99731b6c64981790afa2de45bf8aab153e2bfc55e8cb9056a06143f580811096330464a4cb996f22aac5dd8b410cf6187c65181df0542001c5408a83162a25dc65c896d06ba106c48a8947192232641f8869d112a0d0a571c271191203840d68245033e324c71882930a4a0b54645825b1ae6384c65085211a3e323c07c8c971af6327452c8ca31362385c571852b053e14e41518c91030a2aec54d8adf04561d244ed8a151a452b8e2be8e0f17022b8c7154e1780fe02046468c95099638b26bdcc8b0db635ec651853d0afa2de45558aff1c2e38747074e17827a04fc6488c99129625b26bdc6db0cfe35ec29c8c911292389a6bdc57d1af6385a709c19f192635cc12d8271191203840d682451c620b5464585250526293c6518a65193a05ec709852b0a7232444a48e1b191e03e464b8e278db625b270dc51b1362386a709cc931c261b847134e13992615f45bc8aab15fe384c70ec0810422325415a87871c39384e7078c929acf13dc2788a40997325dc4b68949086d21de65c8c9882f704fc0bd82a3193215f43678b8115c621da292c01b016e))) (q (q (ReplayFast.packedGroup 6 0x19843d180c504c20c1c3118aeb150a2a1c4588e65981a2172722c081194627944c8844d0aaa16446ff8c8901ee1f247224e61886213742c889e50ab615544c8844c9c9f322c40e8ca3102e1bdc17088551a6a1c5c6508a491c9e327a542c4e701ee01fc2818c8f121e061c55c8abb152e2a6c57a8b3717622c8413e8281078e19841bb87a3018a06bc1308aeb15da2a1c5458a85165e001c19983a49c8b107c21581871922323c55b8ab9028224d44878e449c9f27944ed84c7138622644b64e4d8c3a184c4ed8055113e17ba6c9c81b19310a1e14382e109b610c42c8855b0aaa158c2268ca30a26119c6508a49193e1e2c4f24d6f8b861a6a292cd6d19450a1e64b8d93194232341708c851c9a393c37b877303fa213c3f48e531ade07341438525089935be6b78d6b1cbf13442264e538aaa09941634e4f990a32346c98ca11c9a0b843bf884f10a61f4c37086cf1c9e134426284df089a327c2aa8a49194613d427b8cb5058d393e38c823d048607e4055800b033e327c5248ca30ac632d42c884f7083e09ac0b882c89c9b0b843f588171036207437b8c9919461dfc5248c9f09be067c42a86e1192a020c4f289910e3e08f40fd82bf089a1644281841f0a0a323c6488c8901f2243c0a089350f92060455b8ab91c8b2aac54b8bbb17621a6c34c86631c83171c2e18e178c4218946864da58ab616426c9c2e11b4a34d46c98e3b10a9364e6c986e11b4a385c71dc77f0ded388e02781709c2f0b8428386f71c2e38441204e178a0e07ec289844c9c2308f401481cf03aa02ac006804f1be709ac226855b0585369617086f50ee6205c0fe884f10a61f643708d93048208f401480ab03b60034027844904d60b126c9c4d1098a3176283844c8d8b069c0d581511af5070e3ed86f68087023c04d800e8037326c64980431d12325c0e1821d00361b125a9ca8f1595006e6498c9b0036393a31dc5d9000e2e446318a808037324c0e184b5191a18ec021849b1936006c07a8c8f084e364a00dcc93038612e464f84b5191a0874110849f0c763a2464b8c9b0086114c24d817b003632247458c8f01ca299c52d857b1942328c6b98df3192232640a0818515762af454d8a9f173a300470886d7192a2d4c41b870503922b0c5648a7f151629f45c48e7c96a705040c28ab715562da45a08ca3194232243f587ed1b4a31742228a7f16a62b0c54581c915121c2474a80069c2312e464f8e231362347a6d2c39109de347c1f789e70ade36920e1cc9b1926070c7274dd58d8239c20e1cc870c763a2464b8c9b1926010c0bc8453093605ec0d68e171916299c5368a5b0af6328464f8ca31be6326409f87fb05662bfc5558ab717f6061470881c31cc209bc13a82fb106e1d2412141c3803603d40728dd50385385e643849b035a299c5368ca11c2e327a70fc0830309385e70b87791cc9385e11f81fd1c75375e0a08dc5992210546eb46c599161b147274b5796ae1bcc5498bd08d8b12d4646821302f61b142bd8e5f05591b1609e813f1922326420d894b1d1d18ee6498c9b1c2e010c74486c50c76393a5a6cb53088923567408b888c7718ec07180e51d0d18ee25a8c8d0972327c24d80e10c7603d4647842712de1e6452d8e691946014c4a0893b1c820e123ccc4271b8918ee644863b1d0a323a31dc4b5191a088424f8065192e114c0bd801b01c2299c52d857b194637cc64c8d73192205040c28ab7157a2aac54f8b69180218ec37787ed039220dc561879914fe2d34222839109dd18ee0328ca31ae632440a08185156e2aac5b48b4118ba29fc56181c90e1218ec0038a8515122a1c5458c6516a6235231dc065007a3a5464a86d7013a19fc33d896d001e16ac31d8e1e98bb2d3462e88d5888a0e4427783ef11aa27c26b9c41b1bad1b1664b8c931ae6322c7278065192e03843628c8f1c8a39346464e4588a605ec00d849d1c8a001407180b5038606145618ab714fe2aac5678b4d15fe394c15982ad0fee07d2722c49d192e114c0bd801b14b615ec6518df3193204fc3fd8e44958f31445634e5f9c860612362c06508a605ec00d80e101ea03940e18ac314fe29f45a680071ca600f409b8185156e2aac57f82b30ff61b1464c4d73990e324c0d680e11ae6023404c800f1cbe322407a8c8f1c9e3936643808d0132003c24d8e6b1c991b163628cae9cd7109c4b78def1cd3109c5338a5b1942328c4a0893b10ca346c2858e689bdf109c1d4893f128a39aa6b9cc871926126c00d81ad01c2323425b8c9f1ae6323c73f8c8904ea038c6f78e4e9d032a2c5644caf8cfe19ec0168cae9bdf323403284531bde10546488e8114b615ec6518df3193205040c28ab715762af45558a9b153e2d045ce8c01106e1fcc3f68e390e123a4436b8c951c7a181c1b3868d07e13a46229896d0cfe245449d894107e221941b385ab1c7a32526f9c9471be53a0664684b7193e1274229849b0e921bfc0e38ac314fe2d3422284e714ce296c6508e81194537ce362896c9bdf3234032817908a6296c2bd8ca312ee1b5c3628c9519323a446f9883718022a7c55e8def030937ce22987f30fda38e43848def030a2adc55d8aab15362d045ce860d0c0e0d9c346896f07e237ca6f7c1411bdd3a5609d85c7030a181c749ce5715753a4637f81c7158629fc53e8007007a02ac005802d0056) (ReplayFast.packedGroup 6 0xe9c2014e858a720aca740c6991cff060467dccfb177539f66288b2c9ce7105464e4e71868a111458a8c63169d39ae2908a611941393e11e824300a23916013800e8133023404c800e997308f46434c5d8c42188c567c6f310ba39cc5e64a8785c21642542c81d148929ee4938968935f1fac405893f948a328a138c6f704e2383a41cc895111a182a143cc8b192e32746428c93050e26bc41c8d05127d29de48783ca948f0cc42a383f0941722f41bc49b9872215041f7493f993a322c649893f19221d246438c9f1982325404089b90862323425d8a0b1036207464c8a771945282e64e8c93141610ac64780f90862323446282e1105e2144367896b193205040c08abb15362c845ce8c5906f2183418188790b2a29dc6518563148d29de2188c8d118a10ac64780f90282060455d8a9b173a182c2e18c5d0ffe29ea523cca314ee291c63d89991506274c6228984941710ac64780f90862323446282e11492243c651881d0ac62144367896b1932291c0a0899903022ae455d8a9715362ec45908b9d18b20ddc306860b13a60ccc2e18a0b1ce126e664f8c8b19260b844178c9d1372214454386cf19322a145038a491946158c2c8845d09ca112c2458d4b148e24ec5014a85993e32344628c87097602046498ca10a2e323c07c818715762a6c56f8b21173a0ddc30583310666170c5428a7718f229fc56781f704552a1649a8141010203e40c38ab715562eec53d87ff0c421a6253dcabb15362e74306859516420ddc1998ab715562d0449a81411c8a3434512839307dd26e66438081193e0b843f588171036207437b8c9919461be40a08a49126a32847308c8d0a2e12ec4628c8f01f2061c55b8e45155618845dd8698927f0b8420f8d05193e26e440b881d107e1bdc6518711149232842838973143624fc50249b9993e107c2af859108ba2a1c272844b0912122c16382cb01a609ac28c8ca11492328c4a48a46907326bc6438c93193a26e46828838943f140c287844c907320e464582e1197126e63868c8b1926325c64e841f086210ac6488c8d191e341464f89b91942292465186f70ac61c3441c82e10e721cdc3f48e531ae926e625d80f900fe1d2469a87d90e461dbc6448c95118a061c55b8abb15562a6c5588adf16422e74115822d06ee182c23f8047035e06cc19a81f715a22b545418a8b15022f245c980070de617641278625026a0e4c06449af990e322c64982e1192e20bc64e8a1f10a6213c37086cf0f52325464c808113722a1420f8431085625ac6488c8d191e050407c8181156e2ae455d8aab152e2a6c5a08bb116422e747278c9f135e328c5128a210ffe20141f783f107260e5419983351a1a198c487890d14f6386e42e8e1b18f126be2b189ae9c9f1da425d88c50c160de430685c50d061a3443c8661121e23ec1de885d07de30245128a7f18f229da542cc8b05c2287c4278a851973393c64f4a859cd237fc65c844d0a0e155427a82c70592015c10586f50fd126e664e8c8b19260b8450f8853109e325c4dc8c9f150a156c2aa844d1973134c23389e4950b327464b8c8b19260b8450f8853109e26e464f8c870dc2325404086cf19321ea44178e6b19462a146508a7b1a6a1f6463c8723191229fc07b8c091972144c2838e69089932e620f842b030e32446478ab71572050449a8aab152e2eec5d8869b0d3217142e386210c46189442e8d0d121a198a542cc8b143e0b84429884f192e26e464f8a07150a1bd43f48cb91bfd2a1664582e110a6213c4dc8c9f1cd6321c3708c950d9e326454286f69cd70b844d7896b1cd21644269844d09ee13d45218d331cd526be5238a45136226bc37b819f09a611342808e6b858e0b2402b8e669373321c3708c9501021b3c64c87a90ed239ac20f8431085625ac62e8c91191a323c65181410976231407c8563148e29140c0899915722aec54b8a9b17622c845ce8c5906f20ddc305860d13a60c0419985c30b2625e444189b91942243c738ce170cc126e669a89fb13722192735c2e11c9f2a1c4e28e4f0ab615542b1844d1946144c5248ca09c9f164422e84e50896122416382cb0516034c1354a87938a39846508a491946158c2c884cf098613d427b8a45148625046db89c0943f325c64582e1190e1fac40b881b103a1bdc64c8ca31c9e20ec3708c9501022a146508a87193e1da462e8a1f191a39862898507089a133c6d24a1f990e327c6508517191e03e446284bb194602043b48c5d19421be40c38ab7157639145558a9b0c422eec5908b9d18b20de41bb860b060e0c0c19785c51cc21a644948a1f10ba274c607898515163122730c12f028232442af840b080624fc4a284f3140a21944c98a1a9c8b2adc55d8aab15362eec5908b9d06f2182c30683070b8a171c2e18d0d0de6189409a8bcd0d322a2c4948e41981e217262ec41f086210ac6488c8d191e050449a88c501f2060455b8abb15562a6c5dd8b9d0d361a64720860c950f26244f284d3098e3172542c0810df2328c6458a49193e39846468a871cd2391424d84d3150a1132734c55b098e1642543c41f085632446478141126a03e44878181156e2ae45558a9717762cdc34d86990b8e170c31086250de62f3454583cb15120c140034a8589ce02046ff85031912323c07b87c9121e061c55c8a9715ea2cdc5d8827d0796)) (q (ReplayFast.packedGroup 6 0x3a94643823705e6278c67a8c929d4b03dc0a0817f15762a6c5ce8ca3122a1be47358c9305c2322c74e85971d36327c26e89e29c8733f411c4dc1801a02a2160c4271d5908e611c8ea5058202bc3738dc09c431bcc5e68c3103be2a240034e118d3633e43054df38b8a170c53f8c5d177a339c3304bdf8496091c6864bc799ce2e6a53fc6991d161a6a2b5c56b0c8316442878e06875f170c66942c184721dfc42a86e7190a027464486db192e03dc14686cf0c82326442787eb041e3254646882f0df201941d78c8b103a328c1608c93030e2adc55d8aab15362eec5ce8df3082a32440a089350d361a6474885c30c42165c45e86f30c1a2f1c53f8bdf0ed612dc74f4df3992637166518a4f194238844b742c1851a1dfc2158dc505820afc2aa8df309a238426e2ca870ad7131450f43af990a03dc37a8c990fd6325437c8065053604fc4168a7d075e324c215896e875f321409f820f192a323437c80650ad60ebc64f4a7d922a36844338e90875f25bc20a8c910a720ebc4bac49b1c1d15ae3f588c51d66371211ccc8d00ca08e464c856b190a390c53e8eb90dc21b6c057828d0c8208dc16d82f31916324c09f896f082a324429c83af12e93af65aa8bf7179d0ebe66389e313ca26344c88ca1149e328c4d889ad089a21941d78a0111dd3aee027816e9d7329f44b64eb3827e061455d8a9b173a2c8455b8aab15fe14e474282b50496091c75886f3178e2f245e68a7f15062a2c5ef8ad115123acc40d876a9d673ac4305860d0b8e001c0fa8023093a0de2758c5c30e4e182a757c67f192d29f62b58a7d19260bcc21580af1d5b1b844bb4a7d8ad6390c11c8c8d14fa322c16d80af0dc2212c40e8e6b994639ac751ca4f194139de44d86129cd7328c710ce211c4f286c28588e3140938864c48cf594aa327a53ecc850af2326404e8065053604fc65b82f7046e1c846508cc712eb327c40dc4b71c1d1c8670784b7193e293c6518da10c7f26344f2440b881632422b5c1990a431b9c4bb451b94fa001a11cc6cf047206644bb40ad8016003405642398d9e0274721884b103608e417b842b12ed08e611b82f319261b3c721884b1032328c40d8c8b0a7a3214646809d191208e428d83d312ed08e60328c9701ee061c55e8a9f16fe293c2be8ca1096e08e464f451b8d9e3abc355896c851b002c00680aa813b25d467a828d013a1b3c67e8eac850732442b28e76813b027414a82831c4e18fa141cc99051a325404e8121192e009c070897519ea321437c80650e1e16ec43383d312de24541418c8b027e0a4442787eb1d210a0e04e8121004e0a342dd89750e1e0f4c4b7886110be0a0c007805105aa213c40e895f05120b0c2b5851a851f133426c844c851b027471386f519821b8442a884b05aa0a3439085af1d76388441641d7954e2b0204ec2830a42328404e8c870efe0b9c0e7884f051e207428a8ca3149e324a04ec09d0a2a324a04ec5211942075c4ba809d0dc2083c67a80af0a36132c75841d79c4e38dc759409d99fa075a048c09d0122003a203c4071921276e24d84b91b39075e4ba8cf50506390c4ed81cf03ae1c7475180ae93b725d467a8e431c4e1c8475c8ebd13b63afa206c40d1921276e42a82ed1926146c7358c9f1362276a75fc6f510aa212c16a882c9d7b16bc75dce0512d93ae64ba8cf51d5b390c05782e710a9390e660877f015d33d608a8e4292eb0a0c713804f001e00b4014863f8e42341475643cf87ae0ff44b7428f85321424136428382120a0c14782eb0dce0a643898854851f0424141863f001a002c71380a9014e0f3c66086e1084e3a9417682d519260a3c39085af19ea38144ba4eb7856a0acc0ef8de299eb1484650842719ea05d275ac1e103be3342752c6e11982215231fc2e7039e0a621e7c00d0016389c05480a70c7e0ec41e78865063a16bc44143cf8212002c00680a9014e18fc1d48c9105063304370851b190a389c032834f12e2226c4a188991282184c64c89db19461c7464f829905da0f3c6498cb31d3d25c621389708c7f109c3708cc10506042406f8ea50b5216bc75a863f10ca250c4ba4eb591ca25c2752c4270c260f5c4b8831d1136239443242838a36042406d8eaf01a6390c7528283001a002c05484c901553a9608480db1d4a3abe36d867a9d4b04240698e431d4a0a0e66082829d4b00340058e27015202ac3bf82e7039e08f42138721092616ec18e83849c871b9c2168ea4850700340058e271c861c840e7828310aa1b8437380a89c870424006800b1c86215417582e719fa029a721c00d00161b8437385bb01560c747574e278e221c7c72182e70a363ab42668e2704793ace2908ca11d63298464f4a43903a290a757c00b001a0364055842707ad39065458e409c871c4438d86f51d5a2624650851b0a1214546498e4310aa212c1758cfd015e184c02a896d0d5e226c2f74e438dc21b9c0578cc313c626c40e240b19c860aca057c0b1001202ba756cc9f0a42328428a8eab94c2324a754c1f71d4f1bcc5688c631791397642e8e5d000d3a9617581a69d47003c750c0550c253a7e0a0853b1c1d3a7609f880b1d213a6e3b488b90c190cae235832a96372a3c3038a8d0b32001a549ca9316353a6622281f71d2f2d3c6318ad09d2305fc55b8aab17763a3e34d86990b8a3a2e2e18c5c9d13) (ReplayFast.packedGroup 6 0x1bcc5e68bcf15162a3c5448b55000e0cdc2224dc181c6091c0be80c9156e31dc5584b4b866a0ccc72e4aa7954e2d2a6d2c6730226041c007808b0bc618526c6c1b3050135b629e8d65827e202c15a46b98bb61ae211dc23b190d358661f8cf5980a2afa608cebd0889303e0658e4497431f3c37b4b578daa330442942c38fce01741614aff8356044c0ab81a8953f2d5c22247e785860b2439f820a8dc304f42a58e348a4b0e9c2a984048a13013c06a800e898b01941c5441587160e14015832c88130f1c1e58391072a0c0c1838e7484e3131472f423d8a5614e40e2c2c31915067e284850b0fcd027611e81c50dc21b9c13880af013a1f3c64b87d31912321407b86cf1932211c41d86f51a6a32843d48065085610546498c910282061c55c8a9715ea09f45308245193e067c24d82311c1e14ac29c8946858f009c092423d838a1b843738271015e0a3404e87cf192e1f4c6448c8501ee211c367883b0dea34d465087a9047a0b1c649856b09be1492163c231093632140328a61030e327c55c8abd051e2a5c54f8af516fe09f42be82450a560b1c6458ebb0a7232dc64883a7081108f60e286e10dce09c4057809d108e1bd469a8ca1047a324c5308565833e327a11ec70d0e3208f437a859107f6123c6b04271813a1c5c1388aff0aca327a57fc4e11c6d1596138809d0fa6071442384270f9e1bd469a8ca10e321c342b28aff1742136c7554ba18e321c3437a823d1ac2123c22585910a4d2bfe22384d51b0515963738ca112c20a6c143437b82c6099c2b282c884e302740e286e70dea34d465087cf12c20dec14d8271050e327a138c09d0fa6322437a81c5084e211c1bd834119261b8437387cf19ea25c46428c9701ee1b3c64c883b0e2e1ea40328e3719860dfc57f8c91028205fc1388ab90a562a5c57a827d048a388c1644aff874e0f5a1bdc09d038a1b843738971190a109c3678c990dea34d4650871700ca322c75d813f15fe324c5308c9f1c6e330c1bd82710a5614e45cece8919212bfe04e81c5108e109c37a8d3519421c5c5c18ca315fe38dc6b64b838c822bfe28184ce87f70fec2c84ae5954e2b9253ec4c7143d25de124824719a125ce0f18e2092db2f3437942c5858a322a4a3c2c7191518fe31f8c9e8e430b8442941c592ee251c64a809d0fa632243e78c970dea34d4650870d0df20194215842d082a324c6428c910e42214c4b98c99038a05043f580f714fa25b2390c0650856324c2168c85082a324404e86f51a6a32844a38427015e323438682db046e322c29c813d0e4225b24b9c8190389251e04e87150e1a3a8404e86f51a6a32844b98c9912ee25b42158c93128e07124b9c09d0dea34d465087150e1a1c5c3408e4d193e2984649842b12e502960528c8692e725cc73b85ef0c252aae0f1875504552a6e2c9860c951b35946454a83970618345538ba293c7075c0c349cb8f6a26fe125827c92e3002c6e0467f95462e82290c9c9139618321e7c4451b1a098211cc80b0d31027611c83cf0e1e0b0404e86db0cfe19d44b8810d11ca19121a0c841143d0b063678cfc813b325c1e78d05193e1c3c3888749013a322411c82c1192a14846bd8c8519fa1b3c4248c99068226fc6e48da0850f2984143434180ca0d044dfc42712dd0d062138e2719420d046488dc91b850d063e48915194603dc1ae86f9028239ac0bf8c931576287c54d8841173a322c4568e9d12120d02290c3cf0efe08e416084270016003429080a8879f027464482390582325421386f90dea019472186e70d9e1b6c6428c99192e03dc1e7884f0fd626fc645882d027e29f44b749bf879e213c40e89bf143e324c65189e3089a142c75149e39946147475149bf8472109c1e788411926213c40e8dc49083130c6d243fb8ab6287a1a0c13f02fe2adc55c8aab152e2aa457f8bb10cc2198c31286230b2e166442e8c5d1816304440385c315062a3c7488b15151a001c0f6804d056a11e41f28340879f08e4213896f1c86210436d8c97013a32243738c8501ee1b3c64c82390582325421386f900ca24544df8867063a278c6488d7319463a7464582db181e33d41e783d71bde0fec1d3845d04d6113424482cc99eb009c6e08124981f109c3cc8385004e014c05449e3847226fc18e886110be390c48a86db192e027464486e7190a03dc3678c9905823254213806507b205044af817f143a2adc5558b4113c608dc16d82f3070a322c649832f0a720fc24f1cc89190a03dc0a0817f15762a6c5ce8adf15722a5c5d88af5156e2aac5dd8ab10df2219c748882f190e278c64982f70536303c34b879d101e1d4c395822b13b612e44c6c98d193d303e2e18bf1901e1e7c3ca827c901f1bcc4078bf11791278e43386f905c2322c40388010de62f345458c0f0c7e327c3b488ad18ba217434b85c713c6197c47b85171941278e5ef8d0d07420322456c5c5115a182a31fc4dd0c7d26fe72189150db6325c04e8c890dce321407b86cf193208e41608c9507721be437a80651b42328c6e18c91028205fc55b8ab915562a5c57f8b4117762ec44f18863119633d46438e6b1d4a324c4df82e109ba27944c48c8b19423a743e48ead921239f62cb866299eb050404c82db05e602cc6458c930a96202c742869b049609241f785c30de60e8c73e8bca93c7019465188651132)))) (q (q (q (ReplayFast.packedGroup 6 0xfe464843f587ea32421a4cc91069232321acc35d06b10d461a88c8c86b70f641ad435586aa32421a7c34f19190d361a68c8c86a70d4c648457787b20a6c50e857686af0d741ec8356938327144e0420d85360832105c20f041514a61378a07077214a2689cca31a263242271c20f0af20d742714995940e27144ca44e5938a0d7410784e48a1732842858c8e8a07323c2818c92874f32441d38c8e8a0f32842838c929a4b328c6508d2519211576649855d1945160e2c18c928aff15fc64945679946159c64845579926155c65145539922154c64945599926156464842bf857e322a15dc2bb1915161e2c38c928b0b161464945818b02324a2bac3d90af228742ba457387b215e414d85728ae3328c6458571192115a665185691915158e6498c8b0ac6328a675cc9319d6328a2afcc931916157c648455b9926156c64545559926155464542f784de15e4107817905360bda69ccc9f194634e464d46b78d6e326235fc6bf1931350664d8ca3190a32446a08c988b6f16dc64b45ab992e16ac64a4cb1992e32646588c948b6b16d464b45a9992e16a464a466f8cde325a2d8c5b1192916b664b85ad192916be2d78c948b6716cc64a45b98c8e17c42dc460f8c1e32521c6c38d1919090e1218c86847f08fc64342418482321a69fcc87193634fc64245918b22324a4f0c9e1193d27764ee8c9e8c33186464a4cc5993e331465046178c2e325230ec61d1929186e30d8c949a5b327c64a8c851a5a326a309c613192932ce64a8cb319191bae34089610be2191c0bc86ea8dd320bc0bc86470be21a0437443d787ae323a051cc95190a028c646418b831632121bfc37f1919026e64a809b190d08ce1198c868143325464280a1190d025e04b8c84812732140498c868327064c64240a5814a325204acc8d012a3212044cc85011232320ccc199190906760ce8c84814f0d741078179014d02be1ae820f02f217c405740a982f2083c2f880a888730f644b0817906ba0ee421c46678cce325a334c669192d19963328c968c7b18f464c46438c8e190a69bc6811a6e3242322c6810c8918e664b8639193102ae0bc85f106ba02aa104c20f05360822095c3b904de191c095412384de0ee40bc8122824f0ee43238179024d05be3408179053605ba0b6c3d9053605e40b6417187b21a040bc817082e70f6414d81790d0205ca0d0c1a119090b261648c8a859b0b3464542cb8596322a0d1c1a3190906a60d48c848d7b1af464c45bf8c8e16fa0edc26f03b5076610781d88b7b17c42de4775992a1dd464f477199361dc464f4207840e322a0fecc8b03fa321a1e9c3d3191d14566498c8f0a2a32226a2cc891d06323a28bcca11926145c64743cd879a323a08dcc8f0236322208ac1151911046664b8c850232323a1e8c3d1191d10966478c8d084a3212207cc91191e103c646442b991e324c2158c9c8853324c6428429191d10466478c930822324208fcc8f023e325a088cc850222323a209cc8f190a104c648482d8d02287414d882c82ef0f64340829b02ed05d61ec829b0d0205e40ba443b87b225842bc8179077210ea21bc3d90af20d740bc83b9086d069e0d38c84834b069464241ab8356321208ecc97023a3222363cc97190a1b1c64c46c3992e326c3618c98821b325c0868c8e820f325c0838c848227325c0898c848db3325464286d9192d1b7664b8c9b0dba321236bcc9d192a1b5c64b46db992e327436d8c9a8dbf327464286df192d341664f8d05193519b63368c968fc31f84644466b8cd6325a339c673192d1f4664d87d119411f7e65087df19111f666448ca10fb2326a69acca11a6a326a421c84319351f7664b87dd19111f6e64b87db19411f3e64b87cf193519c63388c968fab325c64d87d519411f8e1378647105e1f8a3f2c82f140e1f92149c29319111f5e64b8c890fae326a40fcca3103e3262409cc991026326a40acca3102a326a411cca31046322a41dc83b193520fe41f8c9a907b20f464d4829905e0a6c3408828905720bc50e829b1055208664588211931209664c8ca3104a322a15ec2bd1915207664d8ca3103a322a65dcc9b1b26322a40bcc8b102e326a42ac855193521364268c9a9097212c64d485390a6326a62ccc91190a32ec647496f92de32723f4ca0704de191c3f449579916327c6508d451935107e6488c93083e327220bc417192510766498c85083a3242170cc9319160b8464d4431992632742188c8c886b3274642843519250bd66428c9b05ea324a4a8c95112ae2192413c827059504566428115191d27964c589e4948b316c62c4a3f948a124451f47e199421f8464b4ea1830e060c03f813d082d277e2868d1f198626c44ef4e89903225646fd4e7f830e060c03f8141082f323420b8c909cef1dfc3b986f69cd7020c03f8c950f131e246434e5f948a27f46618d3b13c938ee4fe8513142e113442789bb1c75393604081869c8b27ec4a68a449c871b243c388529c6f1b2417987891c4f214c42a88131a69388e22b81c69bdf1e1c3c58c950102321a6b4c5070a2611344d88d689b931f543c482f310a9371609f81829b8305044dc4bcd9cfe1a6a551c4d3098e113254bcd3510a12a3e0988dc0951301fc07a817d15122afc1bb8aa316492a2e57a8c6f15b92a2603f817d15722a5c57a827d0502092c12481b30362) (ReplayFast.packedGroup 6 0x179e2f38c989c13392464f4d239946328464f8d231921256664c8c9112b2328a69dcc9f1946324464d8d3b194128f651e8ca2946b28d46514a3b9476328a4fecca313fa32822b7cca30ade322a2b6cca30ada32424ecc9d9193d136e6438c9309b63232265cc9f09963232266cc9f099a321a26bcc9f09ae3232268cc8709a2324a26acc8709aa323226ccc9f09b2321a270cc9f191a138464342318462321a269cc9f09a6324a263cc9f098e324a11ac235190d137e64f8c8709be324a28ecca10a3a323a287cc8f0a1e324a289cca10a26324a68fcc891a3e328228ccca1191214646494a17942e328250cca1919410a2e1458c888b131624649450d99421434644450599121414649458b8b16324a697cc9f192a32846448c851a5e326a3c6cc95193e1e346434325864a323a18ecc8f063a3232191c32319190c861908c8c86fb0df464646158c2a325268dcca11a36327a1c2c38519190e1e1c38c8c87070e0c6464319991a0c64647431b991e0c6c646438b8716323218fc31f1919130e64984c31919133e64684cf1925330e64f8cc3191935566438d551909137664f8c8d09ba324a6eecc9d1bba321233cc679192d19f633e8c9683ff07fc64345e38bc63252100c201190d022e64a808b1909023e64a808f190d0236643808d1919021e64380871909099e1338c8a84c732241318c8a8d531aa464c46b18d62326235ac6b51931054e648815319091a7e64c869f192d056664881591909056e64c815b1909055664c815519091a963528c9882a332140a88c8a82c732440b18c8a82cf32440b38c8a82d332640b48c8a82cb322c0b28c98856f0adc645415d991632440ae8c848fa7326c3e98c889313327c4c48ca08f0732543c18c868f0b327c3c28c868eff321c3bf8c9a8a4709bc2bc83b90a45206664d8ca3103232622edcc990bb6325231bcc990c6e325a353c6a719311aae3558c988d5b1ab464c4cab993232ac64a45df992a177c64c45e98bd232620b0cc991922058464249439932250c64e4d899b12328a4a5cc99193a252c648416b993232440b58c8a82bf3264642815f191525266518c91129232720c8c19119090e061c08c8c831b063464244199922323420c8c84885b323c642842d1939108e6478c93084632326eccc8f1ce6324220dcc91193a106c6464433993a32342198c848843324464e8421190910be6498c85085e3232213cc8f193a109c646458f8b1e324a2c6c58d192519ee33d8c968ceb19d464b46778cee325a677cc9719de326a690cc9b194632146908c98997b326c64f8cbd1929341e64f8d071935342664f8d091945213e4278c9a9a87326c6a18c9e90a3214464d4789992a1e2464d4777990e1ddc64a4779990e1de464f477399361dcc643476f99361dbc64a4cc1992a330464d46118c2232523c5cc9f19361e2c6434781993e1e0464a477d99361df464f477b99361dec64a4787992a326c3c38c9e8f1f20bc10785f10f1d1e46107882f138a1e42090cc89192e048464741179912325c08b8c84852b0a5464443d587aa323a144c2891911042664781091911041664781051909043e644810f190906260c48c84832b065464241039912040c642410b992e042c644496b92d63272366cc95190a1b3464c46c9993632643648c948d471a8c64c46c1992e32543608c9899c732746718c848dab325c64d86d519291b8e64d8c950dc632126c9cc9b1c123272365cc9d192a1b2c64c4d03993a392c64b46cf993a326c3678c988dcf327464d86e719091b4664d8c990da232124e1cc9d1bb23212369cc9d190a1b4c64c42d39926322c1698c8885bb322c64282dd19250b666498c8b05b2321a16dcc8b190e0b6c64d42d79916321416b8c8685ab322c64482d519350b466448c8b05a23212167cc8919160b3c6434845908a326a176cc8919260bb464d42e59912321c1728c9285d3322464282e919250bbe6428c8705de324a179cc8719260bcc64d42df99360b7c64548499092326a11bc237190d0a461488c8885cf322464382e719350b8e6448c8705c63212178cc9b190e0bc464242eb993632241758c84831f063c6424197832e3212423c8471935066e0cd8c848f2727142f8820f0f250c9e1ae83b9064d0cb61dc832c825b0ee413781790c8e04b2092c26f0c8e05e409249619922340c642443d87720d740bc89610af210f2094c26f0772191c0bc812885f709bc417829b02f215e417d42f984de20bc107829b02f20be217fc26f105e05e4107857905fd256e3408961143a256a4aeca1d138517b62f885ec8bdf1a042f745eb8d0217c42f543d987b22584340895c92ab328c4aa8c90932f281c4cb432986ba0ee419445bb8c8e17c42dd46bb8d763262202c4051921179664a85e5192d329e3238ca7193134a664f8d291945280e5038a0299531a04654495f87b21a0450e895e940b28745024d33993e328c6998c9a9a57328c6488c991a56326a135c26f04d5149e503826f0af2149a134c29b04de09a268acca1194634546484d27993e328c6488d271941342e6508c9f1a16328a68ccc91194234646514299853232221dac3b907690eae1d58c8e87fb0ff464843b18762323a1d4cc8f075232421d6c3ad191d0ece1ec83b907650ede1ec83b69437286c6504401880232421ffc3ff19210fde1fb8c9087f3)) (q (ReplayFast.packedGroup 6 0x252c6704ec394de380a665c34919953b066c486be9d7f209435e4ebd97fa3aee6378b369d730e4c5a54eb38e7e34d2755c7490ed20bc442a4ea583fa251a751c78b1b393a862c986629d2f04740074e8b8b2619d2744c0cf001d3a0e0a08e7f970a2b040c14e4586320e12645c447089239144c58cc31b6a2774645895d113225ba55fcabf0796301459e4e778ec61d9c0524e738a5614e472fc8251d19391652a8c8b9916118c22e84471cbe35ca645ce45191539ae4c289d29cd3181c745865e8b7300b42dc4e678282060a730c34b1915397e6458e5b871a3956029835a8fbf1f7c37b4e538d96380a645c45d19153946230846b0709393e3998ca69c97040c087800e9c8b22744b74e43954e0fc2190c4470892262c66189dd19960e346da88a10642257471dcda112dd38de52d89ac9c4f28ac50d4e05945e286a665c38708be0e2a606c85d185631446064ca3879e09f2348c2ad0d220ac2646c6630b2a32322f4c5e91a81328657c8bb5987a2ed25a7cc63169e111264fc5c703ea3a5c2224c998692003a649cccb050132465028a1a991b198c330859718b9322e2318384943b22644ae49518eea1e0437b482f84de38ba413cc9912a23242340ca1d0d0220bc4138c8a93cb327c4f28ca0947f28fc6514c899d42324a4efcc9f1942322465189df1919326e6518c9f1942322464d8c911d1232626f7ce7f1925321e6438e771935375e7358c9a9b93328c6488c8d1942326c72f8c9e9b87324c64d8ca3194238ec6434da5993232847228ca2992b326c64f8c991c8632526b4cc871942325464d8c931c6e326264ecc991942389c64d4c97993e37bc64d4c8f9942328c64f8d691925321664b8ca11926326c6438dc919292a8e64f8aa319252a5e64d8a9719410d766428c971b4a3252195c35d065529f66498c8f14fa327a04ecc9d191e027464d4971993a370c648428f990e0a3c64f463f991a18fc6494721993e322c7348c928d73324c64587211935024664a80911919191e6498c8d1942398464545f19912324c7298c8a858f326435c8c9484df32647028c9c82f309bc0bc8647058d0a1e0bc8647050e326a107c20f02f217c44b84da19946368464e4cfd9c9e321a521cca31936290c64547e7841e1f9c64542c3841e0b0c64542838506322a292cc91192614946474b9d973a323a50fcc93143e323a262c4c519192e0e6498ca3191a2e0c6474341991e324c645834119192a1664e8c8d19fa323a160cc9d191e323464c82c1193519066478c930c82328a420cc8b19362a14651437b99220dec64543fb991e324c1fd8c8a882b324c64588411919010e64a8043190d0ee61dc841519192a1e6498c9b150e322a57fcc8b192e2bfc6424271990e09c46494099990e0264646456b991e324c651856b190d2e8664b8ba11935067e4178647033e323a056c35d0be2083c056428d86ba17c40bc828c96af325c64d8b57192936166438c8b190a39546444ae39b0a321a503cca3140e324c5718c9a8f33323c6488c9d0f3232326eacc9f190e39446504347991e32441a38c8c9af732746518dd7191d32de65b8c9c995f32646578c969ab332146bd8c8c9a6332146ac8c868d8b325c64a8c9f1baa32622bccc85191a1b14645401b905e15e400d4cb59a62327a4e2cca3138a321c65a8c8a998f327c6508cc7190d2a366438a8d190939261078e6699cb32646468c8519ca324204fcc8719223234642809f191535ce64e8c91194635cc6464dad993a36b46424e29990e32146488e5b19150a6e64f829b1c52321a6cacc9f1b2a322a0e1cc97038632820abcc8502ae322a6f4cc9d194237a464f4d83990e0a6c6c14dd1993e374464a4ddf993a377c6424d5f9916321c6af8c928dcb323c3728c8c9a9f325c6a78c949c0f324c7038ca29bcf327c5038ca31bce326a6ffcc891bfe324a6bacca3140e35d464d4db79b6e322a6fccc9d194637e46504dfb991232846518c911bf6327a700cc851c02326a573cca315ce32726e3cdc7190d378664e8ca31bc232626a6cc9f1a9a326a12dc25b191136d66da8c9e8ac3324c6518c9d0ac232526b5cc871ad6326a6c3cc85041e361c6454d4b9a96328a6a4c35d041e15e46a44cf3993a32446798ca29a8f351c64d4cff993a33fc647495392a632624a0cc9d1282328a4a2cc9d128a32424a6cc99129a328a4a7cc91129e328a666cccd193924f664c893d193924ee651893b193928065008ca293ff27fc6504a319462328a519ca33194527ee65089fb19450a161428c88852f0a5c6444a2b9456328a4d9c9b3193d28b65168ca2946f28dc6514a399472328a517ca2f194526d64da8c9e935b328c4d68c9e84cb32241328c8a9327264c65049d593aa327a67bcc9f19ee32324ebc9d7193d263e4c78c9e930f327c4c38ca0942b28546504a139426328215cc2b91915100e2018c90937726ec65149b7936e327a4d8cc9f1362328a102c2051915147e644851f1941262e64f898b194126464c88c9e8a23324c2888c8884db0a6c1364d179a2e327a0e9c1d3190d072e64381cb1911073e64381cf1911073664481cd190d07560ea8c8683a3074464342038406321a117c22f190d07e664381f9191507ee64381fb1915132664684c9190d1ace3598c988d5f1abc64c46a18d4232622f0c5e11929177664a85dd1931) (ReplayFast.packedGroup 6 0xb646af4e018ece3802680c53f1a013ffe3618ffe9ff31b247fc4ed9882e3b62789c2e51e253e662088f989f1f10447c74f8d88223e327b8c41d1ee13d9e16a8f669ecb0b547b24ecf843e3b3a5c1c42317050d0621183408a4b10442924d398ee234e22f8c2d30be1406e6ec8e029cc3106c73050198836380a80bc42b1c0531662098c589a2f112c68b4e23803e388a6a3ca6f1a8d39263a28e48a02b157c736501384ca3a964118ea49e671fac3fc8f32a023059c007500f8eee184a74bc10b1d2d1f763ee86f6a01b07ec165500b8abe05ac205416582ca003a804c70d0fc9401e00285d8a00b0bcc801cc871939400619883769fff0bcc7f08ba10ee63ff640988529ff716a437b4ff999823d7a710caab1c4208aa7fbc04f02da002c0534ff587222d527f9c40b01aa0ed27f8c30306f13fbe0f187f705693fb67f28feb8a26381a7f4c1ed05693f9e28985071c0e133c2c84fe58b22141c1384fe38e461bda76dc48d1bfd3b6676d8ed89bb716944fc8ddb170d2cae6318b2a9fc3321c78e4fdf8e921d8c4294fdd998218527edccc110a93f6613e82b31b362bca7ebc59108ba14a422584e49fab06bc1404fd38b8e182a7e8c663178f2f1c3064fcf9bfe130c2ae85909f9b214c3e98fcb902a1bda7c2c4f11f0a15da7e4c22b045a07840ef81b1035e334270bc6611c2e198a7e3c5950c193f1668e846503b53f0e0d581a702a634c27e0c85110aa2a26399882c8a1312ec5558a8889ff33ac5c48a410816035427f83b4863f0d2c1c2838b07720c7c2844adf95be316c5814f139db2141413845538ab2154c7894fbf990e21527dec63303ea2e9c569cc5115a53eee20280d502dd2e9662f8ba49f7313cc1da4fb7990e3d7a7dac08d06920e2a6d9cdb3030539e642e85d71cf2302a7d9cb9517ee2c627d8c335066239d276cced90b213ebe2958590971333ac2024b4198622e2259bcf7b15722adc6378c77166e2d047d6ca4708112b065c28ac11e4d3d1609f81371e8a18d27d5c07f030d09b6282826c9f5306a40d5811102ad3e9e088800e9f4b04140aa81a6979f2f3c3794fa390321afa7d0c6610c4a188c72e4f9f894e3e760f0822a9f2f0b647cb83fa9f371ddc37b4f999f1a3e5e28182709f2b136c1c54ec999fe02046c94acb9d922b2a7c9c6610cc6188c31285970b3239727c8ca7d07f53c2e43c8f0a936b287c28789b51b46277438889969f1f29f47c6c5910ab2287a722c34b1c893e2e4ee8db512b92ca662f8b289f13157c7c3c2d90b213e1622385289f07332455c4f8186d60f2a7b8c2e91ee13dfe65c8d831efb1d144f04ec58d9e3b127bdc07f02f93de65dc8b3f970a2cfa7bbc3c71eeb3aec55c4f7385da3dc676c8f589edf134c7034f37860e22f479b4f6d866a0dda7b5c1ab0352032c095800902ed3da602781769e6f3cdc1e54f259e4a0fba7b3cd051ecb215442987d31ec7205c37b4f619a0a3d7e42a88530fa63d7640986f69eb73d642ae8dfe9eb316442638dfe9eaf18843128c029eab1e1c30e4f5388a229da7a8c709004207227a7c7a30f3a0aba7a6c391078d3d2e1818a7696ab2d542224f498c26187402a85ee9e8f1e743fd8f2d0c6a16847a2ca9117593d0e3908dfe9e8326c46ff4f3f839a32e279ec4d3132d3cee07c818689f7333c74684fb14053ce60d881b3130537ce6f9869a9763009c0954b9f97fa30046378c3d17622e7c30585c50b86323279bc379166e31bc58f4f3589460dda6ddcc5f1b75146e62f851a9e67158c7464f31935a367a797c5a90c253cb63fd87f71e5718d46fac6f31bea2e9a794c9f91bb62b0a793c13d03053c961f883951d713c8e65c8f2183b63c7e120802919713c7617988549e371e2c42a4f0f8aaa3c3a78cc2dd1e2f1c8478ac5071e27144c2264f1193ba368c4c4878e9e1f156c2264f058c263c1430d4f0d8cc2198c62e83071e1721ac1bc4f0983c608aa783c70d0fc53c1601685be9e071ff42a5813d05653c06116822b106e1c140f181e10f561bcc5e78bf716aa111477fc30307953bf636b8e029df70cbc24d838a9643316c5904ef78a5614e410382cc87a3186c30e889b110221921dbc4f307a219f447680dd076d3bce44085bc9ddb13cc1db4b47987a2d1a55eceed157a3bdc285851d1de6113277cc6991deb187c33d4ef394b629b47798cc31de93bde5338eec97770a144a34abd9dda299c7768d450a1614743df87af0f76113452d8a6d106a20c47018d030dae05040418185157a2adc61e8c7716fe2b845dd89b108de25bc71d8915130e1a6c4ee85c30b8e126c266857d045614e47544ef59362346a779ca5b1c753bc61c58493047d3bbe032808109920e2a776c5170f821452775c6490c0d3ba6235887f06593b9e2a9855908993b96675840a9dc70b4c32341098212046c0074ee1880a100c4b8831d07ae0e1c607c04f181d3b7e1dc887f07092dd65bb8b74865721fc1954ea79d4e07d276ec05b11493b6e2618dfe9db315646ff4509880a14242054ed791320e2c02884989dab04fc34c4eb580ca020c03f86cb1da52bd60be8ab9157a31bc61e8af5160a0a0413e82b5036206bc1238eb498230acc15a82730492078c11686f3095e3042769c78d0c353b462b8840c9d9f005437f8e469d9b22741ac4ecb89a62792764cbf716213b1e4a8861a9d8b))) (q (q (ReplayFast.packedGroup 6 0x6cc3e38280a14306bc03d822ca13f0e4c07483c6a13b1f0413e82810496426e1238d0ea133413433a5097896642560d8822ca1270c6c1c641778012002c0bb50919ba61ee43d6896ca11f0e4c05b83c6a11b0c141e5508b92660fba844c395125a0fba843c81d10a142162d381f715b22e32841c53905660ad41258247049225b459783a31c160fa41988ea69ddb3bb41eb4ebf82be3afa840c5ab1b4141fe0d581a702a6356283ec30506f1134611d84d103b541ee5d0881520f31dcc429507787220e5473a50758dbe380a839c2ed1f9d41c637a870f105a2132837c13f01c204846e28ab71b36366471582b307de3b54062824b0492237c1d1863320db2eac598506b95222eb43194f8d9f1a130c50f50698e921d9426f8d9ca0cf33ac4aa8e6ca0cb141c831cf1515464142830cceb12aa102a82fcfbf10a2215440a870f0f2541762d48cc120b71bdc82cc8151095415e0408769209d415602c80570931414e78a90519362368a827c8bf0c1935860278d60a09b26244c385bca0971f543618637185941265a483eca08f248448d8cdaa08b096478a50438f761ebc37950418d8216ac33a41138012003409141078226041c007497d979e312c5aa897d207f0c0c0d884af155e2c8c1bc503d92d2102481dcb3f188140e62898507089a26c455190379b4640d63bc9022a04b141c55185131c0e323c3bc902492a7254c4a68864a0672f3c62a89a8804b06bc1828024a0630acc15a824704920784668502f8a26141c50b8a3f089940b61778feca057019404282ef035540a61f8837716422d120aac15b02aa003a610c6c31842409e660884a985b3414425881310321bdc4c48a05943613dc502493992722f74616502589be323c811c7850ded40863828bce983b13746da4c158d821adc35f8639012230523edc7db1839407e6758c8ea03b25b43798dd315b204c41238183156e366c15982af0a9207d27fdce09103e333a7eec8b5115239027d4c4dd1b463b2c6ce8e65130e1254450835b1caa0024196838c9f372dbc2e6851a9de7080437b426d84da0a62732ce511b3937de6828c2790aa309c4294dc39b2e17245b74d61805a003a6a7c1a70356056c0aa8cb1812e003a308c67b0c221b1263bc1a7035605546ac4c6f9ac2061261ec8130d561bdc38786748d4f1a9c2ed8c3c98c71e1c4254c618cce311a62fc0ef035e05f462dcf830501311e4a886128c231aac35388e51d5e32bc2d585a90c22014443286f711321d1a622c8bf11861ab626e838c8d531ab462286a90d6e176c5d0867b0cea032c019800e8d5331143548cc119621852622c05b188d1ab640986ad188931462d48674988f330430d46698cd2177c2ed8c4501a2003c6608d4e988b2e8461ecffb0ce919a635d86691fb927a612489e916b130c65e7896d19b60c346e94c2790262e82612cc210d7e1af42ef85db0c72003c5d085ad1d5d30864098ba10dee30762d48eae98371e0c30e410d821a047c0074c1980723bca60bc70f1d5d305635486ad182a32c430b47838f063e6a60ac0590bbe30542d58616982b18dc432861b0c2e22942d48c138e6e1bda605ca7d0b2130260ea86f6980b26c450f4bf78a1e0d1a5f6c7811e5d2dde5168dc2936b217c4da428794ba0a1a142c28905092b365bb8acc96272ddc5894b3396ee2cca56ccb7715b12f3e5fb8bce97cf2fdc5f64bab97ee2eaa5cacbf717292e2e5fb8b8a95af2fdc56b4be5986230825d4cc3117512e4e6188b92961f30c45874b2f98622cba58bcc31162d2f766288e6496bb31445ae444598a211125edcc511bed2f666288c46961b31445864bc998c62f225adcc6316b5001e631800697af318c6304b8f98c63112574cc6315d12b166318ac496df317c5b74b8598be2e3a012cb8500492bf65c28afc809b30140264a9d980a2a725dbcc05176d2f0e6028bc295f7301457d4bd1987a2f4254ccc3d15311cc662d873096bf316c5af4ab398b62aca552cc5b15492a0662d8a8091c331bc470487b98de21ea3d3cc6f0f4d1c2e637870a89df31bc277445b98de116a556cc6f15592a566378a9497a731dc5e94b6b98ee2daa55acc7715692aa663b8aa8954331dc55048e1984a23825eacc2711c1225e60e889697a7306c44b487b982a21ea5e8cc1710f52f2e60c887a90bb304c42e4bc9981621725b7cc0910b91e9e5f287a696db2f9c3d3473197ba1cc25b5cbd90e612da65ed87308e172f4c3854b6197ae1c2a5afcbd50e151bce5e886f296bb2f2c3794b5b97921bca277cb6b09dd2d665b784ee96a32db42774ab596d213ba241cb6109052ace5af848288b72d6422d4ab196ba116a557cb5b08b511165a8844481932ad40644aad95660322554cab101910136557804c954b2ab40264aa195520132012caa500492a5654a8024953b2a840124a99953a0092540ca990049001e540800682eb2a3408282d71a623ea20b9c175001a05ca18fc85f063d26d64da85169a17227c6854de9897237a2770c41b1dc1281e2238a069d2b01ac74a4ed7869e3b5a6e0c9351b8136161e686e499c7338c3734285850a36127a2c5531fc93d0e0608f449c8b103c7224f2d85a63d0a777c79d1e593b7e0418eee9ce714ec7394c858daa32121aec67106b932ce25b8cb29bbf270c6ef4eab8ec63aaa728ce511dbd3a1609e8e849abf) (ReplayFast.packedGroup 6 0xa4c88d8fa91e2a1d2423788370f761ebc8218b5d152631f41a18a730a960fc288dc7fb12de13743e08837149a1d248348da11282368c7328e5b90fe26c472d42938a9a25bc26e85191bfe44647ac8291052619f45268da1136221f44ee5119891a124472889dca22f41d42a6896f1c06340c0a084dd1e5a03d40bf8ab9156e2aec6d88cc91d7636647158e571802436c85691170a263c5488c8e5107722774430885f12be26c288cc54d1f521d9483a8e031a0605044b7891509ba0cbc24a83ed13ba346c1c98395131238ec3c787f90e4620dc34c87af1beb37d43195117a15a1d943e08a4d050209f485888371b4206c43f987ed21a2219c5e786f308862c44578831504c244561c983c0a22726c478a50db85b2437c52690da8a9b29b42a6511192e225ba887c5690ade1132886c24704f90f561ea838ca217171c87750b3a16607d22a6c54d2213297c28b5107a1860d12882c37922072c8455d5101818609f287fc00f0132424a87dc46f143d1536536854ca15f3a4c0c2454d9c06340c3b190751f1203d485787fb027e15340408a5f05f205fc55c8ab7157636c475d8d9b1aee2c8472b8c011bfa425c4568a53106e3f9c3dd88c50976182c55590a106ee171c82190c115260d122a6c54d21f543f61218d1d0e72083287dca5321eb25244b7454da15e41d47018d03027e1fec7c480f50ec63c9c55b8db114be366c7158c01106e153403580771e2a11bc84285c321df43c434d50858f761ebc8218ea71522091c157454da15e41d452987631c06340c7c480f514be3fb43fd8f271b62300441b8abb1cae2adc6cd8ab91d7604fc2a688c521dd15367c490751c06340c85787fb0ec603d47938db1180220dc3dd87af0f52297c09f854d210943a62378f14a15f41d47c480f51c06340c3b190af21d2020487a88c5030e12ec55d8d771642395c116822b21420de41bb88ad0c1a182c0d98307009611fc87bc3450b4e2e2c58c50f5a15e43ce5298d72a15f41d47c480f51c06340c3b1814103062aec6bb8b211cae297c86f808121e6231425d860d0c1608b41bb822b21423c2c2e185c7215d43ce83a8e031a063e243b180f50282060c6d88c0114be437c55d8e57010235dc84b8ab91992153487988370f521ebc3dd90859e2a11bc8789084a1e73c5423790d0a123170c2e39090a10b2adc55d8d991c56395c34d8699115a170c2e3861f179e19f458c8593068618341f688b9072a336a2a6ca6d20ea15348798f8914be421417c8a53129233ac2c88f15090e122c68c84fea10b3e2483a854d010203847018d030ec643d446284bb1f562aec6bb8b211cae4284116822b06f20ddc305860d03660124758830708fe421287ad0f30abe297c3238a531292162c87a50f3a0ea153404080e11c06340c3b18141030e2ae455b8abb1b623aec6cd8d771cae30047c4909714be43cc3fd8a5305f237f441b8fe70f76231425d90a1218143ce83a854d01023e2452f80e1030e2aec6bb8763212e380c6818e57157233240a08f15215a11bc86890f30b8e43c45e650f3a0ea020407081871b6230043b188370f5e2aec6bb90971cae2ae475d8e031a06050487990c1139e25bc11589151d52170c5e650c18f5e182c30685c32086365c71f8b8721823d32879c1af2142089c4e78eb11d51434685688310fe61fb4858827d179e365c3798b55170e093473d85c715213e2652f85188a9b03847018d030ec641d48688f89118a020c7898a5f030e437c55b8abb1b621fec09f8d9b1642395c6008a530c16183441b85c30b8e1c043d790431b2e2dd45c3854d094a0de478583050b4d153675382af056a09242a64f89a1a2380c0708d030ec641d426d8f890ff643cc87b90f9980e075c6e250f7906e294c3e0894919d643d6822838b181e102a879c4db1f6a3a5a7c4c4db1f12434670180e11a061d8c83a814121a22314041818115722adc55d8db11d76366c72b8c0121d21fec52f8a53106e43bc7f650d19c06340c83a814101c21d8c26d90d100ca01ac03b90e90ff63c9c5298ab71b6236647158c01106e297c7f3838b05ca0cbc8788cbf8d360fb42e18393197d43c648a896ea1a3380c6819075028203843b1818115722adc55d8db11d76366c6cc8e57180222b487487fb14be294c41b8fe705ca1ebc3dd90ef117225bc48a8bcd0b86171c78a904312da11bc5498e4106864342877c2e50f761ebc3fd8763115a182c30685c30b8e410c4b68f1508de3a9c15782471522008c2cf90ed878243ae1ca8e40a1d3297c86f50e783f637fa410c1fd10420b2a872c1f9001d438e41086f6a1c3077416650df85b23f942ad8f1493c7278c5d150dd94be3fb286dc5630b2143662758260a1af3aec1e5500b9296402a86ac86110be257a3dcc7b90f5a1bca869c1f7044d43461ca83eca19f2d044b650cd8692059c20550cb8fea1fbc54f50c984ca113227cc2cb09f20b12863cb4d218b2c3c18a4f77826603941c98f770305430e0038b14a18321c42d350bf8b862b3a85ec46f1bfd42ee44d85eea1730c1c1e050b79a0e2e843b8881710a542d60fb834521672c5c56a50b181f63f5227ec4fd076942be19881b3210942b60d987bb05011db65f0876c89a3134412050ab84be175c5c98aec9f870bc47e150a9828a429e12382b2a14b204c5d08c3c8cd721443358e12a147)) (q (ReplayFast.packedGroup 6 0xe328b7c7490c1945b61c3838d090e0d6a8b5c769045545a60d68cb8a2cf020c3d487d71742205413e8853048e0bcc2848769097642828b2c1411016152c34c869b07e2359415987a3018a17142e3847f0c660d0c5498baca2c72e2c2d34d17827a152c0be8d17156e35dc6cc90a11e49458617086db0d72215440b8ba09b9f2f6c6e78444a2bf330430e515d8ede17ba861d0c30685309675786a98cea034432246698d5219a4612515b9982184a8acc78910a913460328dd700fe3c7417987d717421f3c5ab873f0e7613442d68614a2af0b845ab881717423f6a8aac0b31521454e100823ea2a320445f9cb5d17e5453e09a8dd2a29b12341ac514b9cda016420251498016003405351478e9e25b28a2c7a320d53e560528f94a2870f041c98dd2a2830de41bb8307169544fe7208cdb12da095466b513d9b762b0c0e34efd860a0c0c668429385263bf289dc0f5030541d674b85df188d30ae5ae81bd17b524465ee8c2b122140261f88e27968e2c126bdc46708c6220a68bcb4515763c94078817c8a9b0e541f543b7a15a42c466942939c4e43d483a8293157a0edc713854d1c06340c6bd8e3b130e145c6a2851d0a16113423789b113ba367c24d828f1a2e1d2470781850a722aec6d88d771cae3004116822b106e06cc3f987ed1cf50ede71390f512de41d41498abd1c4e15347018d031af624ec1db808314ce29f450f8503030a15744d88db11b4630043a488370fd6280c6b143b794ce0a4c7138da1063a153426e8515143e0e341c289b100a6396c4ee810d10fa0f5c80483b6a26b331c37b513385060d1a898ca4d0a2d389e52d8a4d0a2e0a4e71390f514b6389c14990f49923429c31945fb8b8a171c66d830706f20dd42398344852741d42a685fb0526389c8968c9121be04fc3fc80830a3203d40c38db118022adc7158ab91d7625bc48a89711daa1a6c43389870b8a170c2e39069106e1eec3d7901d179e0c1466d88df0781324683a82930a9a389c04185fb225a146407a81871b6230043fc8765106e1ea44b78971199a261c50d84f715463242896ca4d21e9436e71183c09c4f41d4149808321b617ec52d8141030a2ae455b8abb1b6233247158d771cae300489680f5226a389c3b284b5215a20dc899822a9c4f44d486d912d20ea03d414980830bf605040c28db118022adc7158ab91d7633242a68a5b14ce389c3a58757106a0a04898827ca273208c0e191378dee262450d51319c7625bc4338ae70f4644c2713c8370f5238ec7138987051e27f450d5135a1b644b483a80f50526020c2fd8141030a2aec72b8ab71b322ae475d8cc914b6299c41988310ff61fcc3f6828104fa44d425a81b11c1e14cc8685135a0ea03d40418e3b12de219c48a91310e1206fc0de860d1e4a14cc29683cf07260fb41b183c0a2632d746cb8c2b1586388c1e083cb072a2442896d07521b60a4c04185fb028206146d88c011576395c6bb8ab71c56153452d8a670fc244b43b284b5045a08ac89888370e0a44ce707853920ea020c0a090ef0b8614cc73d879715ce25ba898d0750a9a0a4c86d80830bf6299c52d87e1225a05040c28abb1aee1d9425a822b045a395c3fd87f30fda347c2378e0f0a5a39ec38481b91d2a3a6273dcea91b2e00042e38b871cf5327e3d18257193e1a52897cad103e93fd67538bcf1fea382a896ce272243133468f50dba0ea0a4c041854d0bf60504890912d01ea061c55c8ab71b6233247158c0121b629cc63d8c7d22621d9489787f30fda42b45ae5131a1be1fec897874b0eae20d44df8b5aa25f20dc87787bb0f5e170c5ad50db852641d42a685fb224244b404180f5030e36c46008abb1cae35dc55c8cc902821f04140827d21b61d9485890ad036220dc3fd87f30fda43444b68b5d0886128c5a08aeb045639ec130847b0d1a0e4c71a50db852641d42a685fb224244b404180f5030e2ae466487c104fa0a046d88c01156e38ac75d814109be436c3fd89cb048e20dc3a5875712da365c5d48ac31c460f041e58395121618cc72085c50d2944b60a080831eb60b9416981850eca1fec55b8abb1b62366c7158d77180237f441b90ef0a3244ae0a08083030a2ae475d8a0d1eee171484880f10811448683a85fb02820a4c0418a4d0ff224d428c80f5030e2f347408ab7157636c42e185c71b3636646bb8c011b82291c8908765106e410c71f9095895e4252890d07521be1b842a58f0307260e5415a824b1f7944765788bac9c4f38ec713896e8527153483a8293224202042708a6714b638ec88e9129930e36d40e1512185264484893ca5b1ae5449622883c2a247171c5505121a0ea0a4c2a685fb0282296c5338e3b130e44740e18db50936330c707911f93fa32d288ece3b12de261c50d89fd1456446e66189dc9c4f261c7138d1a9f17396c7324edb9362347a72dc85f1b46396c6ce4cbf8b8a1a5a2fdcd031c050a4e2a6907509ba380c4b78d03122a0a4c0328081071a0e2c197889d1db617ec6b9897104b221fc7c545fb81ea01dc03580810282060c55b8db11b3238ac60090db0ff61a6c65f85fb106d3b6e1728edb0b210a4e2a6896f09ba0a4c6b98971199a32465268507130e36d40e18c90a22f293428c42938a9a25bc48a8e031a0641d40a091170ff6061455b8db11b3238ac6008ed50d36187c2e285c30b8e) (ReplayFast.packedGroup 6 0xa4c0148cc50242047474b810b086e47448f08a6d06fa38bc332850d1a3e147c66183b31362346c4ee832d142a47748ea51e194ce00a28efce0913621bdc4c8844ca3bb0d444d6838900aa22928edcdb50ded47666c491cf9a0638ba662c029239e296c5338a6d0526109c1be8e2f0cde19c43328cc5198627f48ebd1d7143533161498427198a286c4ee89fb135a474c4324cc59312262c4c391d713fa27ec22688650dee26c41a78cc50e6a22928ebc9871316148c6b384f3135a47564778864a3a7261c6bd8a1b13fa148a1bec2931b42261c1be8a1b09ee28ac6618d1a86fb261c33981c311060df46da51d194b600a28e7c029052610dc1e951cd8c3e19d28e5c98711053b1e15a81df20611a9e6c486818dae38ba014c6a70a3200a4763876501c20a4c218842b0d0205047bd8db118022aec72b8b211aee2adc7158d991b362ae475d807f0d4e425489490c11822471a89cd139127d471e8e38292982301fc84a81410ff637f441b8a730f761ebc63d8c110a7e2d3a8e3c5631e2a16248e351b79b42261c50d8a2b0b122772860c765212a231425d860d0c1608b485083771e16170c0d985a7066243045c388370fda365a894c141126a1fe46e08a470d3620dc71f85c320853b1e353851900520a4c218842b0d02044c2f18ec721231b5c7178da1128216ac30b861d0e6a17ba763c293086200a421581130bc61b5c070868102823dec55b8e2b126a1fe434d8a530b823b1a340cd0323560a4c218842b0d4e294c8488d03038619cc717826f130e220c6da803108be0c9a014c6a7052610c4215912900521a048e485190d0205040708083030236c46008ab71b362ae475d8abb0226468c84291b6a3930a4c26f857f1e2a471e4d889dd238b28548e1c9871b4229028e0c779237f38246d150858ff6395c3b188c50c1a182c45688370b86171c8425001894a4002842c7af0f7625b478a846f08124214438830521d946f68dc82caa36f158c16c85071e2a07ec8db81c4a1ab0334807c50104d51a0628c814101c2020c0c08ab71c5636646cd81131f7a468c16c8a5309be1a043bc81fd1e3e02ac12046818a0e144c16c8f0f089a07ec34045bd9c5e43542de86749e43331c6da877903fa36544c58f2080531a9c28c912902821a9c1498431085603840c18ab71b36366471580290ff63ef436b8e2f122a3684573869b0b56187c2e08675201e070a7dec7fb028224d42a58f031daa291c34d8d6507de092c123872d00920e547de4029a2520a4c215811323461a9c01491bb8ac60b6436b8e2f1b4225042d591b90596208c3c1c7831e9146e60fd8f14805344a40a080e103062adc71586d70d4e24d43fc869b0b82294c26f878d20ea3b4c6638ecb0052076a894cd03225246aa8dbc0cd04d546ce717898704dd44a63538d0314a6137c7179091225209ba8d8c5c10d6d42466818e2f127a09bc3d6c98714091a9e149843108560384353808321221d947d58ab9157636c46648d77180242048d987fb236220dc74b803d0f5946ce3b28a4d01c23eac6d88c010ac646cc74b803d236e1fac3d68836a36f0b4c1448dff040a251a8dac49b154608ac0ee85f0a36703847d58db118022aec72b8d77157233243b2808302261f0413e91a3050220dc12281b10fd6434416684a31b7146c63e089cb215a09f414088370492091c0d887f71f922f3c8d7c4a316a946ae6c48e2ea1230a4c21886a7010610ac07090810282060455c8ab71b62332475d8d991c5630048d58a5f0ff6137c8d38e9702160b9401e87ad235e20da3d6c0830282060455b8e2b15723aec50687ad07963ddc47c8305212241ac34a51af8e9246ba8d3c7fb0f82272c47c8281106e1d2c3ab86f312da2b345d48e23234e0f2c4858e40a357297c26f91ab022607e48d88a4d0ac546ae16c808301c205040c08db118022ae46648e970f82293413e82810ac609140d691a305921fac41b8749235546c616c82950512347460781c4a103340c84051af852a33f28d6c7790ded46ae67e828d048546a641186f68d4f1b5c0708a5f1c5e2454353813d23521fec7938ab71c561a6c2e08a4d1b4216ac62351a98dae42067178a4d1b111a9e52f86d71c5e1a9c0a090811d2e042c5268da1127616ac4a88c4700aa1792840c29301c2060c55c8cc90dae38bc218842b02261f0414081ad20ea178c5268da1128216ac30e86170eea17ba83ac6d71c5e0b6426f878d1b46365465c889903f63d244ae90808d4f297c36b8e2f052610c421589431b1209bc2d590750b56044c35385e322f7254430e46a78b56137c3c6917b1b3a368c309861d131a263c4ae86a7004e010c0ed80cd1abd469e49983350d320fb40638632a34b309437b51a3819605c23bbcb170689178e01380a6811f023c3bb85e30c35468614482c4a33f12541ac519d990e09028cdc0771529463e8c78b54a33324c466d51978d021ccc16548f9872a23e41e35195860e0f2a8c9c1dd23231fac4a3518f8726335a8c6c8af1c810a4e14986db1c053e661798f98a317207416d907b10a146264bb8276a30f027437b51859aee395c11586070b8639ea8c1c79f04f94606003839d169d45fe137917d8b56184a8bdc5db0b56403a612c5b5184945e620a8dfe8b7b00cc2de51779d762d0a8bac5c70d2d45ce54881e51c7d45c600780990646))))) (q (q (q (ReplayFast.packedGroup 6 0x16f601486710faa047448a802706ae1b6c3a4877d107216f41a1861f22e930f601486db06ae0a4c338858d141f1f546834671823a2454013835700521b6c0708293141e065433889490282060c6d88b7f187a109c2158d05199a126c2be852b0a72462c40e8d4910962e847048d74987b283c149811d004e065407089150ce225240a081831b622dfc55c8cc906ae00a436d8c3d086e3414666849b198613842be84e7010214e42998f67103a212c3d48ba1050209f439181b103662d545e7879f0f463a02666c845199930f65078293023a009c0ca80e1122a19c44a4814103062aec72b8d77156e366455c8ebb1b42219c1ab80290db610c417682e105e6163c47c8845187a1d24666c84b146e368a61ec08302824254485853f0a8a38fc42e85c51162182a485ce3507e20e447d84845974221148df46718526065401480e10ce2293c218841f05e606240a0885712162cda507c35700521b6c1498c2d141e293c21a4c2d9a0e2e84557c8150ee2214a507c11d00521b6c1ab90b7122a0a4c4058a0f1bb210ac29d906e941f293c08e802705260d5c01486db01c210c420f80830282060455b8d991b82341c01382930862020c20f835700521b6c07087a90fae2e843b88d4322c21fac39e854b15ea1ad626f8da2823b0d5c01486db127a04743ea8c2c823b0a4c6c4811d0ce3293c215466f9a0a212a08ec29300521b6c1ab811d032a09bc433894b1b12245401380e1149e062621882ed05c20bcc041854b027a05f455c8ab71b62332475d8d9911f226e452383f11e4a0cd418281af21622cdc42e8a0f1c7e12bc557411d984e06243b886b517422142013c35700521b6c149811d0cde38bc61e8027199a1f5433883d3032a10dc74b811305213a5e3c387d510963a5c86a82f71ec6205c85d8beca1ab1f540528cee804f00a436d8e2f023a0d5c3c38da1128216ac7aa90a50c26212c02a802702193a2e123906a999b00a436d8357052604743378a4f1879009e14983570cde065401487870db61f5c5d08673022637447aa8741004e368c0078381229208da61ec1950f0e10c4179858f199a368c2f188990c361d042f7466f80521e1c36d8b5710aa2e84339873b1ba1047601486db239e09bc337811d020d0d5e01486db052630f41ab87d51c5e36246d0893b184a3a2c8ad915d21aa0f4a8aec0290db630f41ab87d51c5e362449d8da1184a3a2c148907aa1ab25246c4829300521b6c83d8195028203840c18db116fe2aec72b8ab71b32368443389150226468c86a8cb707de0fc42be839307220e544e884ad094238fc5aa885d067a22b403b8cd6a1ab0a4c01486db20f606540708183157635dc8c5881d0ed2020425c884b0456383c3c981dd0a561cdc16690d51485456e14980290db61f54612858d20f73efc4288855102a1e4a745cc3d00521b6c1ab8e2f127636846c487d50d510d5e1ab829314c210d21abc357187a00a436d8e8b23b238bc01480e1052625246d0886714c205040c18abb1cae35dc55c8ebb199210ac21882ed05c20bcc46280830976272c55587690c1a08b447c88ad0e122b3a745c357187a00a436d91d91c5e29846d0886712920504149891500521b6c070842b08623a2c46280831d2e06046f68ab9157641ec75d8d771cae12ec3b488f9214208b4456860d19b606cc8b1435780521b6c7178c3d23b200a436d82931b4225042d590a516ae065401486db187a47644a08da10b5642945ab829314c210c41798ccd06ad429640a8cc11e9130f61498c3d2083295421a4c3d94aa30f2354c5ab0d513b763ea8fda9a2f1d244254c3d80521b6c5248e2f122a1f540708293085610c420f8c3d02821a7404188c503022adc55d8d9b1b3235dc6e08ded05da0b84179880b0a960acc25d87691f92030c71a469d828232148ab84d10976202c2a5817d156e2aec6cd8d991c5635dc5908d6505660fbc6e08a4707e22aac0ef80c3072a0cd477e837911762f7473c8ba70d3a1e8c3194c3d8526107c218842b00521b6c5248e2f122a1f54070826f1fc2219c25d807f1dba1da461e82ed1a2e0b8261ec7d5193a30f44284edd80521b6c717826f0cde0472745c293122a00a436d80e1085610c420f8113010623140a087d71bdb0604428885515761fac3a48e571d02183430f8e8a999b10ac08982ec8cdf09bc01486db0bbe16ac8ad466b860612c41bc43578bc618748ae861686ab04e40998dd28313309c8528c2710a219ac39a8ba0823b3a5c08685ab22be303c01381230c7241045d08813058d00a61aa811d0052041c14981930866062436f84211c5e19bc6c48da1127625044c387ad1c1236d46cf87350e72018c24383568f5b070c8d2466f80520a4c2b6ca5b08690ece223852286ab00a4149835394ce10d2193c2491c7d0476149802914da10d2014c02906aa0ecc8ea91d11292042c74b811d0526376420d8e2f0cde143468f851f0ada26c41a983271a3247141da8883081a3b7443246718d02199666687ad12e10d5601483b323a247544a482931bb2107c717866f0ce219948eb89fd13f60d5429191d308ba21944d689dc86ab26244c5898723be1bdc22688651a2a0d546f651dd93fa0a3c8edccc7142a476a8eac0290526299c20f51d1852600a4662ca5b083d0ece149802914da107a196c9491c5d04864a591ce8053) (q (ReplayFast.packedGroup 6 0x7124c6c1c3104640ba23eca6d0ada24ec4a4829312d60d4c8ec80a7004e10ac2188519118a020c0a0876301ea061455c8ab7157636c475d8d9b1aee2c8472b8c0121821834842859305b23abc33c81c30c8a32a40fe882322c50d4e1a9847d0dbe38ba477c68d0c0911f6533847c8fbb443c746447da102029c1a9856d004e0a4c2158431083e020c0a0847d0fba1d940c28ab7157636c46cd8e2b1aee395c6008a5f11de26343fd8dfd106e44ac3038e1d8d2a28062c9861f0cf926367a085631d1a208c28286f7154627743888da291df050404181851b62300455d8e571aee2adc6cc8ab919921d943e080f52162425441b90ad21a21fcc3f6844309460cc4379822b22e611ec1c983e88fbb11f452f84df0fba1f966ff89b1206d1f760a08083030a2aec6d88c0114be137c5908ab71c56366455c8ebb19921f0407a91a7050209f416c81ad1b2a1f743f288370e921d2c3ab9069048632e4233828d03f214a40078a0109e60044477861f0d2a171c2fc898d1b730c0c2298378931b38e41278e468fcb158c3f58f33127e13dc47486f723be19f43878d9c8fbb137c16c81410106061455c8cc90f8203d414081ad1b2a36c460087dd106e1d248348da3135a21944c686f68fbb020c0a087c10ac60b640c28ab9199203d413e82451d7623e41408abb1cae2adc6cc87eb0fe61fb44198f33127e46ec16489ad09ee05c443285290166219c2278d7b0b263a543038c2b0d1a2bac86c890a88fb050404187a908fa1d940c28a5f15722aec6d88cc91aee395c60088370fd61fec79985631c121f7407a90950fca09f48688565048a128c2c78db9128d11f652f84df0aca1f948e087dc86a70a4c23e8352984b3874573447d94ce15b44a48d890282029c6d0886712760a4c4b58915004e10ac218808322521d940c28ab7157638ac6bb8a5f234a19ec7578c250c3e21f457387eb0ff611f48da8d9d1b6a1e3a23ec7c108f946960418141030a297c6d88c010eca1ea441b87eb0ff6158c23e87dd1c12358c2828a0288fb020c0a081851b6230043b288370fda1fcc55d8e571aee2adc6cc8ab91d76332467a80f5216242b484a88f91e4a2f3c8688cdb066211f42e288b1112d44a6149856d1b1224ec6d0896b14be137c8e09129234946ee16c81f9128d44a63ee84df0aca1f92053c56d014e252434046d781421e3430e46a792663902053c56d0d4e029c36b80271c5e36842d58eaf038629b44c38e090d6b25446cf46a794ce029e14984350d4e050435a8293086a1a9c218856d08561b5c0138e2f122a368449d85ab1d5e19e43f0861f0c8a03d4654800b001a4244053806523761fec74046b58d4e0a4c21a84310ada1b5c0138a5f0d02368449d89410b563abc33c864512a23184005800d1e9218743a080a70d6943b649f873d14811a9e2b686a6a0eb448466346658cca38ba662c94b1c5d15b6149856d19893ef60508ed29a07053419983f08fb7368c6cf877588c2265a2b6c2930ada296c14984310eea020c2158a53149a340c0a089350ff2009c0c28ab71b6238ac60086990c3e1f6c33e85931f7a1d9441b879720ea14627dec51909be331c0418141030a2adc7158d991b363ef416c8f219e421bda83ac0f50ff2050449a8083030a2adc715869b0b8a170c6d88c011576395c6cc8ab91d7620dc30691290f7622f418190ed12d91f6e68181410ff20a4c21887750106061455b8e2b1b6230046cc8d9b0856294c52687a90fc2070c41b876509be3ef416c8f208eeb0a4c2188a531a06050449a87f9004e1b5c34087750cf6187c472869912be2f1444d81d7030a019403f8ed28eeb009c5268a530dae0a4c218842b1a06050449a87f90f521f840e180f512a21c8c3ba81871d022f3455c8ab71b62187c2e08cc91b32300433c861b1b82291c41b85ad0fb6029c3ad803d050218b60d881af1c7e2d54379862d19ad1f6e52680270dae1f6c3f08a5312a23b2c68181410ff20a4c49a843103861dd421580f51d02187c33c85ad03b6061c55b8e2b1b32366c7de9074a3a738ac8e94ef99c563be23bac77500ca01fc30d84df0e82368a8e9c5c10d35340e8e98a4d10ef340c0138eaf10ee281443e882ea3c3117429151d7860e0de28eac9151c5d32c60458cb0a3a7340c1498a4d0386294c717826f130e36d452d8588a3a3142c14751b78a223c3a8bacbab19b532be1478caea2c7036c162515d9c8222c41bc515b84961e9a657c2cf1e3d1b163628eaf10ee32bc02a85a90b56219402986f71366229286ac4cd04b526f61a789bd11490ece22583b2a1770de41bb906f86663bf261ec9890ded26466898a3b132213644f04a0f985a1f5483d885520be1c4433a8a1b01a223a4322483d8b861d4c3054671849214fc15945bd974220f41e9ce091d190df647c89cb159d0d5e7ed8b57102a2e820cac5c5179900a62158431083e0bb417082f3010624d40a08def1016152c3b484bb1d0238d455d80c7072235dc7e4402780521b6c0138e2e823b3a34295857c804f0d5c01486db052619c43ea8a0f07a60654013894906fa10dc8db402780520d5c33887d50cca30f408e802700521b6c1ab82930ce2283c3ea891501c2050429d843703062adc55d8d9b1b3238ac72b8dc107de0fc41ca916505b6020474f84ab093e2d3458b85bd1096276c74bc9891ec5) (ReplayFast.packedGroup 6 0x21de1788fbe89a30bc4643885284730a4c0148435014e1b6c6098433096e1084013867b1d5e187c2d488770a7215f45bc8e2b20ba304c2688293005210840a78935047134de178915898270a4c0148d37086903a6074910c90ef0b7c7b18b568053029c36d82930052356c43b8de920f2304c20d8141206e37ec82f82d505ce14e4712c4b91c49421e43e8da0982741e46f480a70db621dc6ad8027118a020c81b8eaf0b26417c16a82e7027e304a841c92911c141e643b8de9014e1b6c0148d5b004e0a4c83c841b084e050407a818315722adc55d8db11992366c6bb8e5716fe2954757859320be420c29c82f70afa273c4e884ad09423a54306860500ee170c4bb82b304fa09dc40087051c71420e0a082db097202043b48e0f0c0e3a5484b822b0a6614b42e18e98a0f321dc6f480a70db600a46ad8027052623140418a5520f2376475781410cf6164c0c2861f156e2aec6cd8d991c56395c30687490ed21d443ae884b23161fac76a892d210541e61498029014e1b6c52a8437065941c61a1825f15de2c6281bca5500513d9617391589def0b547b28e7b90a21dec7b14dfb814e1b6c6ad8ded804e3aba6f4c0291ab629544884dbd80ae003a43bc0291ab6298443b91d89ab700a469bc0a714c21f52284c0a70a122e82612c81705b641e260bc0a719821b6c0138e2f1b4224ec2d586790c3a4524322416582d20592284c0a71982176c05386db22fe38ba23ec1f715ae2c42014c0a70db6009c1498431083e11f40148fe100fe14240a08eaf0b2624444628c138ed242bc3064911814e1b6c01387e1a0ba3aba3d6cda1127d1a7617090868a13029c36d80270526362440c88511096161c7578e8d0e1e304a014c47d014e1b6c01385090f5a3abc01482ed10aa21448388d5a8053029c36d847d0526107c2848141126a10c421580f50d3a231404180291bd91a7607a893514921a723d6c47d014e1b6c01382e122c2214460b8f628a1311f4524887689a3029c0138c2088fb0a4c20f8431014e10ac36d87a90faa1f5c5d080f50e461eb440a87e102821344462808303022ae455d8cc91d7635dc59088f9200211f413e91670492091c64384bb217511f64628083028203d40c08abb1642400472b8d7715723324170918b1fbe12ec62f847d04fa093c8a044d181ea0d5c8ab84d105e605f462f8ab91576332475d8d7704fa0a044e588f9048e06cc284896d117646323f0d1d90f5b029c52487d48dbf14e424e84a90dbe092c1598fd91602006c664827a8dbf2f3c6348b5513e20e441248dbd0ce116761bb8379066a0c1c66d456d803609f21a9c97716aa16745e740a78ada009c149835323b2029c21a84210dbe38bc6d0893b14da261c3d68e091b6a367c24d87390e6624443f08d1f0cf6121430f86451952036c77b82cd0afa053c3fd8c2492230a4c0538433086a15b41a986df1c5e36848ec842d127629b44c387ad1b6a38246cf87791a92478223ec22d045606cc73d411d835e374a053c56d06a647640538027052611f4488811d083637644a48de90fc237ec28f8d1f1a2626c468c8a41238a27746cf91dd090e1ccc3c78d370e1e19f26f4c08301ea061c55c8abb1b6233246bb8e5716fe30046f48765096a0bfc84a90ad182208ac2be847b0a56434441b87a9206e078c2978a9ea06f44e48c289fd13f6164c291867d088e1914654800d01b61f9a6f4d08509b20a3c68989fd127e43b44149138823b244423e80a70ada0d4c8ec8141206e04748948081030a36c45bf911f1a3e26c42658de91b6a368c50a8733199d44a61a9856d20eb138483a90c0823b0a4c81b84270ada0d4c8ec8141122211f407a818315722adc6d88cc91b362dfc88f811d0a721fec33882b50afa3a1424d8475049642148568fef09562a7a702c9ad10c90476488847d0ada0d4c86c811d1c0a38244118ccf1d1a27f48878cc3131636d2702c56d06a611f486c8293084e24440538de9135a381489c89fd13f628542918d2910ca1bdc3878d7a9c0b38144c5910e9bd33c446b38cc2823b070c6f48e091046047288fd1d9052625ac6d0893b130e1eb46da849b1986447c2be50d989c2421666390c0a06f0d4c4888293086e351448880a70ada47640a08083030a2aec6bb8ab71b3640dc29c87fb0ce20acc12390850eca12d47e4508592220a4c053856d06a6476481b843708fa42148ee8a1b1312142c14790c1a3821bda842c141010614e40e18975238140de81b89110526029c2b6835323b2050404181851b6230045bf8abb164235dc21b847d210a1d9425a9095182208b485081b30afa14b42998e3f230a2e3478585a6a10b14748ee910f227142062b4828ea06f244414980a70ada0d4c8ec8141010606146d88c011576395c6bb8ab71b32366c23e891512d6368449d89870f5a1c8c7048db51b3e126c3a48779045a08ac84a81b3131a30445e78e7b16aa1fec3384c118fda1ebc41b498d8a660cc41f8491188fa029c2b6835323b20a4c218841f2392020c0a08765030a2adc55d8db11b3635dc60091c71822146223eca6d06a614642b6835323b20a4c20f8141014e10c44628083085611f43b1802701ea061455c8ab7157636c475d8d9b1aee2c8472b8c01218222b430690850b26263433e8f1508de102443890371196244281bc2d90ac6191465480db2372))) (q (q (ReplayFast.packedGroup 6 0x2a0c07a867d082e105415b84030816239c06e8b3d19ea13140c3467d81ea07743a48a5700fe3eac68c8ab9157636c467a8ebb1aee2c8472b8c01187e08ac25d89510cfa345406e82bd0819037606e83b48cfb230c305891512b225a460888f5215d03761c780cf01ba0f1c483867c9507157c20e82dd0b2110068488f1520f2162c16c84010e66295c5349104880341e42c5858d2122146478a85070abe1004166826b01b2100c24a8a5715063aaa200ca57080229a44d844018932100474650798a32141c2af90791e2a4244283873314ae440c5348aa3220b25444d88f10a2071ccc37b90d194d21e12848d091103a3d8c8688a510ef94346848881d14a242447b185071546374285bc98913c1424628b8f1505c2105428c855f21220774244820703f62a1c69a841d109e03d403f87491f562aec6bb822b09763412857c83d179e17ee58c85faa1230b8428c85070abe41e6165894702c609aa20ac417082908d60fe8235208334d4427503795fa3102808c0cd005e003a7e0c70504593be624a88a10e7a2572755c9dd1d1a261c4aa4e9985c232ec1644e718dd632ec4274e55922e23d44b44e1988fe011c74c4ded845620e423f80471ce1287637b8a1d184d1e063c08dd1931236726adcd9f114a261c4324ccd8dee309e3c089891b3d2d5e25d8b56982f177c0074b5780fe1d9c0c38af5845635dc55d44fd81b213f254ec4bb00fe0ddc8818186950729a417049e984d60b32488c7f3106d1dd646280830c191b6e72a83848d570fe41c3468182c64042332c12f059116d638a8612824f032c8d18009024d0a5e6ff82971abd0a4e03a8305220a060211cc08f16a9048631a8660814f400485d408f97161692014c3db06e1009e05386db1c5e029c36d808f005208e42da8877052610cc33280850b1e1084090814f004e3abc2c9842d086a341c1758539096a15f45bc8d99170224546d08d0307de2634433839307223c9477e80fb035e2a72332c5b5047224422dac0a70db600a4047858f052610842da814f126a08e46ad84350a7210cc013867b0c3e21dc25a857d16f2191671586988b6b048411cc0a7011e00a436d8239185a0bc45d088151c121dc43ea8293086610d44228d9f1c5e11846a484e31276280c6a54239814e0a4c04782390869163e16f90b6831312d41bc408f814e1b6c71781890cca029c36d8029011e163c322813f0b6a02040c28ab71c56009c33d861f0eea2b9a2dac0a70db6009c0478eaf0052163c3c5884b102a1bdc2da8da11c5d19962c7808f1221191601480a70db6023c2c7881d0cdd163e32280a70db600a42c7808f149e1992322c0a70db606240478027028224d4355880b13d2191404081851df22ada322c0a700521b6c0478787109627a43558189004e0a4c33d868111ca33bc41686450e7a45241c08da293d30624355880b126a050405386db0052023c01382931e361e2c173884b0cf6187c41689e90d322f140eb8e150306020c07a842693d3029c01486db0f16009c33d8eaf1e361a042d588e519de219411b89b31b451aae0c489350282029c36d8029011e009c3558ab71c5619ec30f86990eeb1fac33746ab814e1b6c014808f1a0e0b6c3558e190f0e16a47b1884a8d57029c36d808f1bd9163e0c4808f014e00a436d8027052610ac218841f028224d433d861f1a0e0bb417082f301ea202c03f8e808313023c090c0a700521b6c33780a70db6009c33d86ab239d023e05386db011e0cb40538293011e1f54527841e811f029c01486db05260624616808f0b1e2112047c1210eea0a4c05380290db606246168141011e02040c28ab71c562ae475d8cc9174238243b887d70faa1ea401389e9084e03d44228e2f1b3e0a0447c849b198624546d081b11c1e139c433887d0a6619e45a6861f197e39024f4c0a70faa023c3ba8081024200a436d8189185a2e8470481410ee212d4707852b0b7a35d46a48ccc8eeb023c05380290db60624616812105261a044228c171b420e042d58f54811f029c01486db031230b409081411742462c1798539011e1dd424d84e10106383a3bac0a700521b6c4228c2c811f029c01486db185a023c8e08237212106260908141014e1f5c3ea87a9052606243ba8a8305ee202c215843100fe03d42a5817d15ea33d41c889e895071dd40538fc08eeb029c3eb8189024224d40a0802917421dc43ea87a90db60a4c85b88530a96202c3ba80811c2a38d455c8ab71992366c7158d6505661a6452781df0496091c46f842b216241aa3bac0a717421cf439d80290ee21f3c3ea86db1ba2367c6d185ab0ee9062609080a717421f5401486db03122d5c5418c138ee2214c39e8d4c96af126c27084df01063a7a284c46d13c1062605387d503122a0c5ab41898052029c5d087710f9e1f5436d873b0e7a37446cf8da30b5613644cb412182424764053802917421dc436d8c270faa3aac6098029014e2e843b886db184e14243eb87d505260bdc2158e2f01ea2454137886703113f063ea8eab949e0b826f4c0ef1fa9304e8ec80a70faa00a45d087710db6309c541ca4f05e508e652787d48053029c36d8027052600a421a8421086612dc11c88c518263aac6f48877010a3abc2c9905f05be14e4541857c9bf7214442a8fc10e1e3d8a6adc7eb1016356a6f4c293005241026adc2df10a1) (ReplayFast.packedGroup 6 0x15c23290fc852b3474120871308ca00bc0ed8294817b006c24d80bd010a019404182ef233902f60428c8701791cfe20e8f4486df10a42878364817b0214041801b05de0dbc1b480650936090c05e81cb03a2074c1b2841d086a10a42b686d10dba08064938907020208044b4456d8e7e214a1b2cd270b2102f6042808300360bbc032849b048601c403e80bd02ae11940fc800f03f6126c787844d04ce0b247b1871f1d4612942588cfc817b0214041801b05de019424d824306de0da41b280bd089e12c42b68f1d10a61c6439f456d8dce1b4436e856d1a4f123c6f2456d85de164420e8429124e241c4b48c371d760f2c0808dff08e3125c6d14365810a020c00d82ef00ca126c121836f06ca11bc2388465089a141c50f850509e2076c2c887190ada107421a8d21120a053c49389691ae20fc22b6c2ef0dea1c644278f1d105a1b42100d03b079502f6042808300360bbc032849b04861194042808300360bbc032849b04860d941b4807100fa02f40e782010ded02f6177849b048606b44bb81db0dea1c6405e856d14961b9c78e499b8ea2170c4cd8b6a8adb0bbc7038fe10b221b9c36e84290f92240c08083cb19e209fa05ec2ef1e3a213c37386d10dba20b4816841d0852053c8948927120e04041e5917707d9006e041808500ca126c24e84b70952006c05e878b048615b4693871917ea29946634cfd83f607e467e4269801e09a40fc4d27810a01943c58243010634fc7d384651a4d45660fe86f69f4f1e2c01386e717ea1fa47594d27810a01943c58243035a020c69f807100fa3e9c8ac86d122e629944bb878b1a4e335c5aa84e7089a45fe10186f69a4f03ac0a28d270e7f1cfc37b4d2783ba213c3d48d3504f21d1457989e11b36284c1568cb50a7a349a8b9c78b1ec607f45329040a2c72edc61f515994ca3aca895c97704f53ace3c58f1b1d66214a7d3c6dd14ca3b3e3ea8f1a8adb021400d8065093612dc254849d00e201f42b64bf58dce215205eca6f017923be2098e28857327f450a8d28818304147d340bd8182006c25484b7093a0da4041807100fa0214032849b2256456405e82450936296c477842d22e6068415c916691df009c080827d15f22cec1e0838f225210840ae89490ae239b205ec57b017920466648ce7050219742ca81c6817b0194042807d00e2020c1b48365093a12dc254801b0182456424d912b004e0dbc8b1810122fe44a41e08b3516722cf46cc8e5715f635fc1f483eb050209f452d80bd1ba6391c7678bf50dda1bbc384883711de20428bfc42102ba296c4a48571038a102c0fd81f906b2217c71d5173820a044400781f922cd458e032849b14ce458c8b3cd1d04821c4c8d651638a3a07ec8b0c50b0899456624d856ca27307ec12d512b804e1efc2b640c189360194042807d00e2127425b84a90036020c1b780c10adb15b481186f6a2530e448c75103930e286a83dc5c30d29408e0e7878504853aae5a78007072e03b41e04cd189da030c6684ab58a72233e0a782b28adb1de41208243040308041018eaa8183019424d80c10ef209043a28da2818329bc032849b0ada2e6c5fe80c1035a408c12140c194de009c3df897701821d5c2ca883719c618143f587fb20f209ec2e08ce115f21adc2168bb50c3e040432e456d804e1efc4bb8cc904f6332401387bf12ee15b200dc4a9096e12741b7808300e201f4042806505e241ec53788cf05e2009c17187bf05ae25dc24d8a5b14ce15ec00d827d15e62be46648d9b176a2ff488f8ab51c7244a489584e716a92ad601387570e1220dc671865d0fd61fec83c8ce10c3e063435e48cf85e20b8c16b8a6f004e1efc4bb80c10eae165413d8af71992395c5fe8605106e338c2e087eb0ff641e4670818d0d7d03063df89770936296c533857b04f62bcc57c8cc91b362ed45fe911f225231a45aa84e722561bcc7538a9122060ab406080bf0cc22ad446789f0a2571fc437b82b113121e140ee89e1047e26c40ea844ca2532b5c5e781f50fe20ac288fc7f70e9620da882c7f1179d440e15882ad0fee02d4669507b8106021425b907aa1232bec5c0507b85e2126c52d91c0a0f31ff43fd8d889d5707340e58cfd889a003c27380b319a1239e447837906ea11cc02585d9124e0d122dbc7950e021bca148c6dd06ae0a2683d8d0683ff237c31a906d0749042e07087df1a3e143414482950a32351414881ff0b6e239c6e38cb919fa019460781dd091e07ec2498497019e042c0c38eab156e366c83c8a6f21221034746813d0a721fac15a50919b1232dc09f87fb056941e67df884f0fd6206409f82b50a7210342018949087a1bac0524eab830e2adc52d8a591b3621546b686ce91cf239c28c4d7b8d9e2a5a4e0c1311ba5239e6438a6d204516de24d828f090e122c24484c9090a239c60785b70475239e07081c511ce08f42be8b7f1b623c9a473c8e7019e0ed452a8d1891cf1034201843d0cfb29544a441ff9a3e0a4428c82950a1a040c7258d3103fe34741478a6b14da1b9c43b45b794da321a262ca4121da270220ac463021a0f5c1d483ab001e21942db8d7a856f10c44b740dd81ba424415b858908290ade78a9091056e162c06e841594d2100652b9052856f29a439040dda12214642898f150a0e145c2af84010912081c0fd8493092e1bdc37c870d0e1e)) (q (ReplayFast.packedGroup 6 0x2e1c2378f15143e243c33185a510b221d452689f914210866385802505f2009c07b87bf133a01fc0398431043e267c4da827d15e633246cd8bfd106e1d9c10c84dd1f5e0ac24dac7bf048e092c6e983c917fa20dc3ad9146933f10c43fd8e528793091c28d8b8719ae2cc412480f70f7e332475d8ce7050242b40d8897708de3c5450f890f1e4e198c2d2885910f20e941e4421f957236c46648c0104fa0a04123824b043e343c3fb8836933b1c2c012802701ee1efc4af8ab9199209f414082470492092c7e4874f1a1d257e0bf8c89119f04f409f873f92961b2c670470b804a009c07b87bf01021d942fb822d045642840d881e103be25dc13e8af9199236c45fe817f055220da2fbc765010203dc3df8add15c235dc6648db117fe37940bf8837223e04dc15287f11a1e09e2290ce3f19050ffe0378fc8832f06cc38540cb886a36b2017c2430482032c0178dbc804b009452981968117353c725808b02b606a214ec52b119e33aa0cbc43512de00941ff8da110ce143c3698949029e245401284351b5a1d8c14e8197004e17dc6038c0117fe2b945e08e6f133e1a6453f86250c461edc2ca885d152206dc03d8b5f0a4208b22fbc8370f7e3e22287c4351c050ffe21a82ef21b90a7621a829c832f065c1778025086a43745298024853b1fec83c86d319c1065e0128a5f0a2e009421a80270a323c542378d2702021efc3b387fb106e2ff45fd8cc9215a42c413e82810492092c0d88e3f12ee1bcc0ef85d3133a2daa012c435004e462c6d687fb07e60ffc14e80250b8a143c3b28197106e30045e090ef029e154a287c7fb05de463c39f902d029e24c428b869b02022ef47158cc917f60a0441b81ad0e923a3a012c29d0a2e009c21a83f31b5a462c1ff87fb053a143c2fb88371802257c0cb899f004a25ee26e91191e29257e013850f121a0ffc080843507e636b48c587fb053a17dc41b8c011782301c5848bfd19ce33248c7873f205a14ac0a7893505660ad434d8a7f050201240de903a8bef1fec3a587570eca463c39f852b029e145c08088fb121a3f64720824b12d9143e14e83ff004e10d41f98dad2316143c3a4874b0eca0bbc8c78e8f0a2e06b40808c8d19420a02287c29d07fe009c1f9918b0ff620dc5fe8c0119ce2f0421a8dad2316009c7e28f930202145a14ec3ff004e10d41f9918b0ff636b42878765032e0a7441b8c01133e17dc53e895e9213242447b885c92bf009c3fd8765106e30044cf85f70b02293432045f78ff61d9441b8bfd19ce33245fd8101121e42745cf8f930b86078c4448b6a8a1f1fec177918f0a1e20dc3a48a4d1d1e1194703450f89e214ac3fd8bfd180e33246738b090a1e287c2268101121e113c13e82811396198c2cc8595206238e40a58fe88a1f29342ae43ff886a0ba41fcd1171eb50a760cb852b086a36b48c5802700ca021426e82b70716245419783ff053a0fce3de87bf0a310a760a7806f00f61d943fd8837180e30045ff8b09154e2f041598fef056a0fcc34d86990422078406185f70b8a18843118cd11ba62a4442e896d12f62d7a0cbc43506ca462c6d687fb0eca009c3df88371802267c14e8a1f0a2e140c2878c0b0b16380c4b789b5032e0fe44af8da287f30fe44afca4d13611c462e181e316d50fe64ee87110f1e265c399873910c221fc24c8a0307ae358c4af83f8933f2f047e2436585d23d6214ec4351b5a1d948c587fb004e04043df883717fa30045fd8cc91782009415b8915216209f41408247049606c41db89770b86078c34d8b6b029e267c6b94025886a36b43b2918b0ff6009c3df88371802301c080829d010a45cc2cc8024853b46148c587fb086a36b43df8101053a20dc3a4876505de137c8c78e8f035a1194140836515f209048158065060a166454c4e8f89be32e4121805106ca123c10684671ef90a768c587fb086a36b43df810117fa30046648ce717820a748c7827d050240ec2cc81bd0cc6243c486873f205a24d40a78e8ea077092c12384f10ff61efc6e99031089e06fc226896d0ab2170c0a790eea063091c6e98ac9020225dc0e3846f20750a766038b0915ca2ff466487fb0f7e04040428765212a42841159031053a09f28c2d18b0ff610d46d687bf0a56463c3b29185106d463e177918d89be16428c2cc0715ca2ff466487bf020202143b2822b053e09f28b9cbb50ff61efc24d91850a56164417791730eca33245fe8836a31710d469351858f7e2ed48158bfd199245ce080827d05021f04123845308de128c723903b9e2a1bb44878e16a0572d1c5da87bf0202447c41b8e170eca243c486873f205a24d4804c14f1e491f0613e87c105013f162e3814b21dd379609880e702fd35c609e81849a4f1b4c7014cfd8f16368a2b5c42b0ad502f62a7844516e5006e67e8295017a021400d8a5714c640e267ec29514d202f25b3d00905692ce653185188e7f0bbc39f47c188a625da23bca631e290a5605e80850106006c177836900e201f4032849b004e10d42c884f119fa1b4c23b8d1d04820a5438984650342381c787844d0ab205dc7e2911688ef126c177806503ba0dbc1b2844f08ca144c28882430f82243c080874907962ce459e8bb70cc2198c70b8f930c4a17dc3f98cd70e622d9c23b899d097d33f6042808305de1644032902b03520a541b2848f0576) (ReplayFast.packedGroup 6 0x4847c48025024205cc7e282a1004e40c426e8aa309be01fc6b884e703be21d43b28ab9156e3d5c6738e2b0cc2197434a8ed5119a21c44478e78a0631d24816d0511bfd40ae7a68f570cc13f161f980269f2b2b540fa4f8b818613b46014f29860e24341e24abd88562af2781c0c3078139de48a8935043d2b060908514938320dc10ccac1180d05ce88b8121804a009c3df80f702421ff410c817303062ae46d88cc918021cfe41b86ff050105ce0b98025027a04fc20f873e8edb04dc4e0421982e6048410c8025004e03dc3df876d14a605cc090821909be1e346ce8295149a261a3b6c7fd027a152c0c18fd9156e36c41258d9b18020ad441b872714a62d6c3b64295883e44420b9c173052a04843fe8219004a009c07b87bf010639dc0c38ab9156e2aec6d88cc91d76366c5908c01133a20dc88f875705023c0c18184531b7209f41e58371117a091c47d8b4b12153c0e0e38e3915862b241258dbb0a920ac415981eb138139de8988120937f10ac4b746e18dda16546e54173937e145c01381730b320a5401280750006048407b87bf030e0c1455c8ab71b622a546648ebb19ce366c6cc8c01037a06ec4ce8663223e23ec48686e104fa242e125896d0782233e59783a48dc304f42a58f031216092c4988ace82e726fc14a802500ea004409087fd0432009c07b87bf119e2adc6d88d9b1c56300441b874914a6137c6ce8cc7130e16fc28b812d0dc225bc717841f0d9604f42a58f03126a05cc71a869b048a3b541c785c10c3e39da370c7fd122a09bc4b88ed5027e3c0c37081730c3e1a6c122838f0b8239de06f80430c31233e54c88cf02fd26fe5268120933f1664306499b83de266a14ac121149a0a52385c24b048e03dc5ef896d2336374a234c46903b50c8645180610bdd0a5610c84db086204844cf82b7198e0a540528f950f1a0c841c6889d208a3ea46d1831b092a076c1ad915312b90a56218899f1c060adc09087fd004a009c07b87bf0dd209bc14a89871b6241a4385499f94a6048214acf271295048610c8025004e03dc14a8749024210c426d8e03137e1d643b18e770d96267c2b0838d1ae625bc71d88811e4e245430c91d3156d26fe2188749180a39dc2fb475988620adc71d8f8b129112c64c38e3a82430a543a48219004a009c07b87bf0eb2137c7e2812107921fec09f8dc5238236746d18ab9156e26c46648ebb19ce31b4715899d137e3ca476a86610d2a2334487890d111e12c2794c74909be36744bc80270f7e18843118f29130e368426f8c8e9e53243c33182810796284437d8f291c4526fe7038a3908da25bc2c38d8282430484012902b027a3f1401380f70106061c55b8e2b1572339c75d8cc9052a1d5c3a5875904321efc3fd89bf0c421bcc5e78acd190229cc48782811c460f2a4dfc6950be61972090c0252056009c3df80f71f8a020c0c38ab91992339c75d82950eae1d2c3ac89bf024140ae10c875909be0a543a4841f129244b480f41ff818e07fa7e2c2190eb2137c14a874918093df62ec85970c112b6656c81f51c7e36f612482ac980b30146d14759a212009414a87631b7a380c365813f0ff61d643a6802701ee1efc0c18a5f15722adc55d81d71992339c7158b21133a27344e882931c363794034866b06ee0cdc71f4e1b81ee31ac379824b0c423b545b68661119a27ca6dec2950eb21d3410c8025004e03dc3df842b083e2a6455c8abb19922c844e68dbd00d201d46f289bf0de537968868a909b7b267409e87590e9a40043358e3f16aa1bcc5a9824b04f2274414981c6852b0864012802701ee1efc14a8e1b1b7a10c4215841f15322ae455d8db119923aec6738b211cae300441b911f0fe21fec6f288c50eea16546e68f7c9bcb020c01380f71bc93ebe6c4896e9efb165404180f706f20ddc711833317be09e270dc025004e03dc3df8e1b1c061b2c3fd90f9106d386e012802701ee1efc54c8db1180226d641b84a58ff60f2214ac219004a009c07b87bf136a20dc3f887f70ff636f4218842b083e2a6455c8abb19923aec6738e570792009c07b8295094a379609085950cc61834487890d11f622c4258ce1b14e5048601380f7179e2d746408ba714e6243c47c8f770241129607b84b1094a1dd42ca85990de62dac71f824904f136f601387bf136a20dc649d07912dd2dae2298e38936b009401380f7180e075c4da8a999e4e107a4dacc0703ae009401380f71e4e43d22fbc96f071a0c746d0422381ee01dc035851b17b62b0c5d38635102108661119079004a009c07b82b704322be46d88faa8433088c3fe87fb10ea41e43fb87f10432009401380f70f7e0adc251807f095e0f242fb895f03661bcc71f899d849209f24afc2790542089a43ac7650791088e10c8025004e03dc3df82230862107c64484a3095e04f455c8ab71b6233246cd8c010ce220dc5aa875b04421d3c13c824b179d088e10c8025004e03dc3df8875027a088c0bf8ab91b6233246008281044220da111c223043a324c41b48758432126c01282f90b2233ac2ac8a4d1e291c2e60088368793362410fc6cb1c5d08663858025004e03dc3df821915ba2b846648db104fa37a44af8067079108663858025004e03dc3df82190002077c09b8067045608940bf875b0e9e06c455c8cc919ce31b413e824904962f3c6cb8c6916aa)))) (q (q (q (ReplayFast.packedGroup 6 0x243c331870905012f8613e82ad04ee1f1475380011c710da607a813f03062adc6cd8ab91d7601d4034836912ee3aac15982ad15a2201c0fa470581ea04fc0c18a6514d62ae455b8db119ea1e2c6648ebb1b362dfc61f8705204215f44558969120e1f545f0801b00ea01a436a897710961fac1594be1827e299407a818319ea30fc55c8cc91d761c1455b8d9b204222ac4b489070faa29ac3c58a5917c21b5442587eb1d0241748e6511791ea24644b450f9920246525f0c13f030a2aec72b8ab71b362ae475d8cc9118603d438290210b8a2f3430586091002201c37d8b5b17c21daa810ccdb1c822d34124899d056609dc400880720411c1648f896319b639041e383cb16a62d342768305133a09dc38281c6a1df0b6c85fc81d109d42762e290be86a709241a950318ffa1fec4ac4ffd8b5e186260bc2cf22b20b2a194c00b065204a401d463d8d7a1afc31e8c169da7186c0cc8e0299571ef448786628e1f186c3878616928703dc28a487da13a43bc1e4821f04de250c8188cab0f1a1b2c769861310fa3a8c6cf84cd046e3ff44ae50ef879229542154cab8d96176c8c38caaa1bb32ec16d8852a13b10ac818821f1b1209bc5278a55130e1e1c6cf8d9d091640ee22e84e299573304655861ca0631b2c717842b14b636226e3cdc704b53b8e2188ee2a05725b45a085a4a00f0b442198578809b077c0368333029201327e2c06d06e138c621a82dd035116ce84f8f4d04c1025e04b86cb1c6238bc1e4826f127a294c2d98987110600ac4a883d09c63025c3bdca4d0791025e10f894b0ef6025c09e86cb001609bc2d98fc51b12152c4338e31122a176c0088027200e02448c380f91e4a38cc7bd5007843e09bc2d986cb22bd3f3e50d84f70a453f1602187890c391dee71885db0ef61bda7cec48b12b91dee10f8e310d5e36242ed86cb0ef61ae45278e7f9a6a212a601d11d0c69025e66086cb1c62176c04b8c030c3938c63658ac119821b2c10f8d8904de16cc30b802b149a220c5298986985f03e46a24c038b621bda560c61b005a184a55eca5b05250a660048e4b03960b8c14c4a9980e23f4a022c6930d3201142eb4a0984922f3c63489f893073d2c437898293832d5477e8cd701fe0f2a4dac07501e6061a149c293004a04f409f874d9296129620f896e85cb29343dc429d883e43d2149c173083e04844b791171291086603f8d7082e70094013817301f22b020b9c121004a009c0b9821905261bbc3db829d0eae1654252808301020b943dc44a582fe2ae455d8db119ce395c600865d0cc6181c306883711a221a444587fb19b62eac5ca90070c690a76013821905261edc0b98025053a1d6c4e0817309490a7601387b702420094172856b1e4e2ae46d88ce7180226d43db86fb0cc6243c28c421982e604843fb8fc5043220dc3a4874f0e9a137c816421984320092149c173004a009c14e829314122a6403f808100ce01cc2188e030d9625bc55e896d1ba618945738e7f17892af601387ab0c4220dc7188ae695332824149829d02e60094013817f15722adc55d8db11d76366c6cc8d77180237f441b87bd0f562af44b686f316b62c5c63d8a73153238fc29f839105660ad41f783e904a6077c448834307820c146e94a99896608b40da845707820e4c7104a0985260a740b98121004a1fac3f887fb20f225b437982b7159a2e4c013807f1ae22ae455b8abb1d7636646bb8b211cae21d45048e3f0a7e2a641e48c030c1618347a88599044e077c6e985d9111e3402601c36712de0fa41c8842a953308b41158f5103be372c1e44a09804e113c2578e07045a3a3422b8379079225bc462842b1e963b6a43ac4a31f390a4e14e81730242009401382e50ad61ee47938ab9156e36c475d8d9b1b32300443a8a090fe21bcc54c8e3f0a8a0a4a54cc12105ca1ee42b580271e961462149c1731f8a009c0128121053a0b942b58f27156e366c6d88c0114121fc44b68c2f16821fec6cc8ab919ce1ee419883f107d20e4c1ca8f8b1dde24dc156865d10ae221c0f584751a1a0a4c2d24a0987e620da43ac443088214fc43a82b3056a095c7fa48758a7e0e441f483ef1122009c3f887fb12da30bc49b88fb078d1ee62188fce853b40ec0138025053a05cc09082e50ad63c9c55d8b21156e366c55c8ce71d761ee43a484df0a321d643de890f1e963d34331866110ea0f2404185ff1412151419882ad08ea0dda504ce3f169e1bcc5b28629097e42ea43ac025053a05cc09082e50ad6009c7938ab91d761d2428c890f1e9a137c3ac8f4b156e366c67381d70f721fec1598a090a8a38fa14ec7b90e9205cc09080250ece21d43fd8f2715722adc0eb8ebb19ce366c159829d0a8a14fc5048e3f0a2a009c54c84dd15463d2c76d89fd2386367a504c02719061bcc3d5862116da19845048a729533009c3ac8da31db61ef44878f4b0cc238fc31086f28f731d240b98121004a009c818903b153221d43fd8f27156e2aec6cd8e2b20562c8415a82b712de1514275807f08563d5c34a8ed5111e0f944969069093612bc6d18e3f1db61ee4601506986ee0dc443683031ce940ae0138d9b1c560ad457384eb1ead300e013842b1912243c55c8ebb19ce40aa54cc121004a009c1728f5b0ad62a6455c8ebb19ce14643de890f1e9a198406287a3180540ee0908f88a063) (ReplayFast.packedGroup 6 0x23265e48c1f11913cae52b8f2b14b20bca795ca5909be295c79580e30f16152c09e8183156e366c7d9906d228e454e38f8d9ca28f137c3c58cb91b06077424b82b513c21fac38b884ea20f111c0ea8d82a0db41b465c84651e4541b652b854b027a077415a87eb2067213c5258d349f671bd426f878b1b463a8c3a284671e453cae5258be794b21462595ca4b0a312ba637a882c9537204c89a48939006097a397c2ed1ff11c0e1258803056503be239847f0449004e52b89250a9604f40098ab9156e2aec67a8cc919ce366c6cc8e57187e0fbc1f887030fd62024401880b11260ab423f872f12d229645288a4b165603bc001800115362ba47ff4a9b80062a6c55888df1e552cae44680010fb20bb464a8d07109e230c03b86c30e920d0c2cc8fb31b951cbe23f8e5714b2294452589670e5e03cc59587d905da325442780770b3245ba595c00300022ac47538ae99a1e09da558c1bd0f8a09e2449c7030542152c09e892500262adc6cc83ef09da202c40188090fd62aec72b8d771572339c0018a5714b2294452588930a2e03c41ca8ab1153618d45d38bad16ba2bc42d0825f0f8a198a558c00300021f547ff86c300e6212c6838749228e0bb254dc65f0cc216643d486c918c527de46f83a320da18d2449c4ed0006259c469872f01e6241c1d18b2d16622d745d58aef0b4218d412f87c50cb91cbe3ea8fff0d86412c0398c63109619d43a48a9a8e07249409e854b00262adc6cc83f107de33d461f8c751c56366c55c8cc91576000c52b82b5056611fc2768a5914a2292c574896911a6387c28c80ef0e5e28a44fb8c6518ce31a42228b2f17522f9c0dd83a3120e0ef4319828124121f2c38087031ffe2a0410b8ab08e5f234c23f872f112626a46278b2b179224041d14ae98a96004c55b813d1b360acc5258a5114b20ad452b896715d2387e125851895d3249455b8d9907e222341f784ed08fe2aec6bb8c750006000470f88dd14521cbc81989a9189e31546298ae9169e2b5c58b825f037607d41a180ef00fe42541b186fb1501387e4928ab71b320fc444683ef09da31d455c8ebb0002387c45a88b70f0e0d0c26e8b151b462f5c4cc89f71451387e2768003000224947208bc917ba2bb458a8b2d04be0d0c1d180ef1f59004e09e8183002635c2058c0b9018602c40c14a0181c614620ecc1d90dee321c5004e1d97861a6a518caa7178928061018240935f19fc5a446c581c63512308c6c10c221b122cdca310e8d038e07080f7004e454c8f38a5914ca1f543f080e101ee03d48a9920d004e479c532920f027e29643ea851d01de038c90b88c30106387c55b8abb1b6233d46cd8d991c562c8472b8b7f187e486c2cd85350af60ddc4d78a011853171c2e29106935f344c0138915123e26bc61485c7220d30a670e86088b3714746898027118630a448a8919123e26bc15982b504960924758857d0952127471f89770de621742e3859b0c1126be3f589af22e63a32614c027118603844b48c290b8e280634b8a010c1130a628d8007161630a458a921d243e0d1442b885b1225487e24e857ca43b0dd443991c4a437230c29c892707de0fc453d8d03066a234c5ed91e3165a21c41d1857d0c12110425a85c32259485e07b80f522a6483401391e714ca296490b521593fa485290cd0510899485e28e850b242b330c22689b11a99484e69986f6a4230e9c202452787ae0e9c293520f8d86483a904c9232411483e3ea904b0cf5105620783d7074e330c1c2825906921054226520d81ee009c53591e68cd31b54334520b8a5e14d45a6520990163b52903c20d047d1ed63da87c7179d415682a8208a40b077c15a52039cde2c12900ccf90d2d47fe40385c31c2147f61f783f107462cb45ee833d17b5479e07a91e70a2d1f8636a87e0a3f7292c01351f99496145a8fbc973055947d65978b4ca3e72c541a151f194ba009a8f3c0f7004e29748f351ef8f52212a1abc6d506ad47b618b91eb962621728f4c6090c161bec2d351e781ee009c52591e698c3176c6304c138f0e1b5417984df1e3a304c5d051e7a2a603d453e91e59a0a30128f1cb6f16962c2c8e251d9909e2f466f38ba08dfb1bf437d8bd0a3a70fa41f888d90745473e5378026a39b298c01351c99116010472e51c784b2287a8e2c37706ea114418b51c3936229028ddc5db0c3546e64d89160a36b25448d251ad827e04f44ac51a780921a6a8d2c9871b3d467607a8516a337234c1d15195856611ec0fa5185961e2d3231dc895009618ea8b9c9b113fa11328afca69004d454e07b80f5004e29bc5318516a28f343c113512f83ea0ab2896c3f107de0cc41998cd1230244bc1564f81850209f41258247049225b40df81bd169a2d2c755c54507e138e6491880b0d35233638480211c711c1625b84b50f150da609f80f506d212d47068f7a86d303d409f8369030629bc55c8db119ea3aec5bf8c3f21f215f438288f51f02445a1b4c0f5027e009c0c18ab9156e36c46648ebb19ce366c5bf857d096e0da475582b3056a092c12382491c7e2d345aa8b2f15ae44b40f6872d1dfa27045e683c1121a23341d28933204144b601381831b62300455d8e571572332437981f50f8a01241408bcd0e121bfc48a88370c0e44766c98e2e9d57009c3fd880b1002201c5f082491c7e320c3798a710f8a)) (q (ReplayFast.packedGroup 6 0x2aa2835c2ad09da1842795c88d112a1822434c4ed0f46237c601825e8e17224c013882d027a061455b8e2b1b32366c2a5880b126a359476a869b056638d41f886250c42171c2e284ed08fe41c2189c02701c605fc55b8e2b0d36170c2e382471a1a171476a86231576395c6bb8ab903c2343c79588690c1a1d7c748870b12e62f3c1898b5490d3339c0718027183e21b4434870b0f8a3e4a60fcbc9183e231a795c7691d36425c73a4dd799ae2cc267dcd93166d28063e48280905b04f42a5882d01c6060c55b8d9b0e0636c45bf8e2b1b322ae46738a1d1126009c6eb82b3056a19c41238f2b140224d476a869b07de0fc431180490e5a33ea795c82d027a038c0c18ab71b36152c4498a1d1572339c6cc8db116fe1c0c6eb82b3048e0ad47158ebb004e3cac49a8ed50d360fc431180490e5a225473c85d7121a2e44003831107953cae416813d01c6060c55b8d9b0a96224c50e8ab919ce36646d88b7f0e06375c15982470ce20ad475d8cc91576364c0138f2b166e38bc73b8a4704de0fbc1f88867072a011c19a8f2510ba3bf403a8e3f03760a0454086551f593cae41680e3027a060c6d88b7f112628746c9854b14aa293c3c3857d0936378e8d98d9c9baf364c013854b0fd6202c5008dd714aa293c3c3857d1096126c3e88d351b3a176c4c38f049baf202c4048d93004e152c59b8e2f1cee09bc1f783f110ce0e4c1ca83351696336c5d58bcf0c6a1f142d0865c87bb0cc41ee8cff9dfa0f0267dc8950746175c5ca8b30943b224c55e482d91262af444980270a9604f46c98a1d101624d44168b371bae1e1c52787d91eca212c5748cfb030a2adc6cd8d991c560ad41f88ed50d36012439688950c46170473c88671e0933ee013806519fe186c07c85c1030633ec34d4dd79126364c4168a55166f10c4701482d943a24d440588931b26009c2a58b3700ca01fc6eb82e710a620b45f3c73b0c352cde09e8d711c6a2adc0588d9b1b3238ac15982b51a060fc476a869b09da0cd4310872d215528763978a4f0e5e29543ec88930e5e364c3c3884b10263d743c08c271a8a122c4ae8a1d0bba3384387843707012806160887d1ca5224e52880128d8b073c1214611855a224c15a40b9969233d40c14013802624942a5813d1e561b1462081d7154e36bc1f8832f1402077c0f080b9030608646b880e701f2430c032821710ae216c8fe84e7198615f4211838a81733cac50081e103be249409e854b0d8a310455383f107de30d471581d70026295c0c180e101c602e43eb82191ae2430c04088951c721842500c925027a152c3628c41154e0fbc58481d71e56004c15682b509da030c401813d030635c407180671bc51b167958013124a152c09e8a4b14021b145f3818315722adc6738d9b1b320fbc1f88b3722e61c0c8f782ad056a202483551ef92e6486c3e288d311be1982835c54b027a249452b8a4b1e562f9c0c18ab71b320fbc27683f114021b1459b91731b361c0c4468abb1aee2ae467380131aca0ad43f591ef23f2234c46f906b0cbe198404085ff243b09cc11351f997ba336c8fe8ba7179e241c31a87c50cc147be47f88b510d61e1c36491ef0cc545ce492813d0a96060c55b8d9907e222341f78e2b1b362ae4673801314ae47e48b9880910062fa490d82ad09da097c5758aed17ba2ea447f886b0c6a197a90dc88d03be078466b90c3242f22dc66d4be991a6237c32f86610e022d745f487cca2e7223415982b509da077c0f08eb722e62a4486186ef0f361e8c42c8b8d118648362d2865ca3f3004c2a5813d1016482415988df09da45ca59bca4b166e311e52c8516966f2804492813d0a96295c5258f2b17ce060c55b8d9907e222341f78abb1aee366c3628013072a47e43818c471d8e0ad421f81df12ce2cdc8614c478faa22343f588091016311c3618081116a3f744258cdb12da1d2466b81b3008e089a8fcc54b027a249452b8a4b1e562f9c0c18ab71b320fbc1ca89b90faa0fc46cd86c51402004c8b9916f14b20bb28b9c88d05660ad475b81df03c6078437790c3116e44fa5f3ca4b01c62f9a8b7c7eb10161b0c42846c5949624942a5813d22de0fbc5a48cf503060394362516f94b20e4c8fc5165979247ca835c7870d92318c3d48d350cba176c2c986129403295c5258f2b002624942a5813d20d625a452c88f3120e23fc500818315722adc6648d9b1b320fbc1f891730162030c68087eb1012200c40582ad22de11fc3648c9518c60bb48b291e7836606c454f51738a960fbc8fe84ed0a2a0ab413e87030f8a25ca8b7c081124a04f42a58183156e36641f883ef1576395c6cd8ab9199223fc4798a57000a02c406187eb1012200c15691450e921d7c10a896d1c824594427889505da182432a8278a2cb1ea413c87d8a28b20e43058bc917221762835ca5714963cac00989250a9604f43ea906b010225a46b88e3514b22adc55d88d31b3636647158e5707e24514361904b0cea164c304860d0ea6145c1c9863aa28b004c492854b027a202c8b2920901620acc6819144a0d7295c52587d51e56004c492854b027a1e1c36a8cbd10961fac623896914b20bb48f38dc5156e366c6cc8e2b1aca1c0c15983ef2412077c12388d320d5311e3ea86d50f0e212c4098f5d0b52311c3c08c27228f17747ce506d8c6e19d27d9c86d111a) (ReplayFast.packedGroup 6 0x2f22186c74910961ea413e40f38e062e54079830d243e2f3c12387c50dc21bfc13c430d90120acc15a82470e4e1cb458d40f38e06001490f88091fd1039e0db882d0172020c4498027027a061455d8e571aee2adc6cc8d9b0a96039c4048803145203cc5778d17179e382c0ef875f20d606cc11340f39452039c40188090fd6224c41680b9010628740db86cf004e04f40c28abb1cae2c8455b8d991b362ae4673854b0f4a38d41f88333066a343418688d311be196c32f87a901e6212c31d87490c0d0c365988cdb074626a445e830d09da18341bc821b055928a60738803101206dc41680b90106224c013813d030a2aec72b8b21156e36642a580051a2e1e9471a83f11a020e8419a8cdb117a282c5238b54941712bc18583788f4b2884073c1b7105a02e40418893004e04f40c28abb1cae2c8455b8d9b1572339c2a582b3056a07840ef81e30f4a24ac49889f71352039c129917316aa336c257830b141527de0f181df1cae020c079859922e6336c45e830d1a7a2a024d4ccd71522336c5cb88bd1ef91e962a5813d105a02e40418893004e061455b8d9b056a078c0ef81e1056606dc55d8e571aee31d46cc8ab919ce38d405883f109da0cd446889f70f361e9451489a922e61984598919a9353020c079817b19ae334462a84af13521da411649f78566234427682b503c6077c68b8d0d16620e8c469865f01c603cc75b48d189da1e8c4fb41b7905a02e40418893004e04f40c28ab71c5636646cd8abb0a96202c49a8d651a063b5434d82b31c6a02c452386210c46170c2768d0d07462cb45698b5d088a2f6c0fa81b7061203cc5404223926a020c07c8181179a2ae455b85c51d76366452381ea83833c9453f885d1502070471f41eb8a32243c20440b991262af40f540b1827a02c407380b907dd07ae111882d03d60204449854b027a1844405893514ee060c55b8d9b1b320acc46880c307dd29de49a880b044620b40f5806b00ee224c013854b027a039c07c88d1160a366c5e08b4716f2145434d83f10afa171423990c291a320b403580771ba62bb456a89351016020444980270a9604f46b282b311a2097c378862103ea3b5423f8e431789234622184ed03ea0fbc2e18e1d169118463678fb6844720b40f5806b010201dc449854b027a038c50e818315722adc6648ce71b36366471587030c220acc15a824719ae2c6411189350d360fc42e2847f0685088e4498027105a28740f580810d9e088c3e49223200a3d7452a898909c23a8a111c893143a1b3c41681eb00d601dc09e802701c6060c55b8d9b0a96020455c8cc919ce36c45bf87030c220acc1238dd315920ad475d828104461bb40f78e230f8215f41608a772009088e0718893004e20b409e8183157233241408ab71b36152c15982470e06339c035808100ee40745ef81bf0cc6197446882228c23009c3f588091016488c13e824717be2a44331865d175a44ba0f5c893004e20b42a5813d0c22038c0c28ab9156e2aec6648d9b1b32395c38181eb088611041248671055a20244058be10492009c0ef8d17054225b45c990ab1b96085413b50ab8b2e3434680831392564662150c7c5036609e20f5c13d0a9618444498027105a061455b8d9b0e062aec72b8d991572339c6648a1d01c646cc18981eb2166202415082ad03be07845aa8d17972a42aa150c8090fd61b3c6bb80270a96091c150921f16aa345c910859717be0cec55283f10b9a24ac66d5221804e48843314d178f5209cc68b8226a1670acc15a824703c2078c5d4d21f16a907ae4498611143a0c4c36791b3027a152c013882d030a2adc6cd87031b622dfc55d8e571b322ae46738cc901c642cc5d482b3056a091c23a81ef03d611fc90f8d0d07e20fa4598892b12620e8c66d890d0cc61ea42be8fe097531fac404922317520a8413e4ba9804e395c859854b0e060ab412392250cc2198c2ca8bdf12da0cec5d483f1125618d2912c247244223341405221804e19744689220a4471b3c01387a90f9240144258a550f15488636780270c3e18d43278ba724420cec1f88aa5122a46c2910cc2b0501487e5d58bcf0f8a1654331865d225f234431a50b38a961c0c5aa8e3f169a2eac56b8b17165e42cc4048bcf0f8a1654331865d11a218d40028247225d42ce2a5870305660ad412390b307e2474c49589310c6a217490dc597121a197a859c047068607d43938838862704f42a58611112620b40c28ab71b361c0c6cc880b126a359415983f1062611fc85951b3827a152c3088893105a061455b8d9b0e0610fc8d9880b126a35948598313056546ce2a58893143a04f40c28db116fe46cc8f7843123f146ce4498a1d087e42cc36791f90862295452784e123663a8a859c82d027a061455b8e2b1b32366c2a5880b126a359434d83f1009217141a185c3216547e63678e028e170c041c246119126009c416854b027a061455c8ab7157636c46738d9b1b3235dc72b8b7f0e1628743678b37150a3edc07c91ef23f21fac4048803243618445aa849f03c208ac52787490fb2212a308caef172a2f3c2ca875f0c0e372c00280490c21486e51089b8a3f3152c15982b503be07840f1917316322d541c889b907d224c41a151ef895615f28b9cb9504aa42ae5e7875f0dc1095612a879b0f46335c2cc865c9f6f0b9c7db507184aa))) (q (q (ReplayFast.packedGroup 6 0x9f46e5ccf10795168e7a186350b4645d26b4c3a516662172092c009001a04926b2c417208a3992540ca8101720bcc69eca57052532166ce91df1b452a0605c82f30526298c81a84db1b3a26248604743848e18ca05cca810e8602e2565d035157902e605c9035159531564d88d629597136c55ecd9d2382368c4d88d830e3e1bda14dc78b0e320a6a3a1ca8101722af45c184db1e4e2ae46648ebb19ce1d0c01384310f7233ec7f385910f92243c70383cb0502198c756844f003e1c2418a8acb038d1d0e54080b9157a29743a189271032315463acc87109d31564938819122a40ba3a1ca81017204f45c18abd1e4e33d461f8a5d156e38ac6cd8ab919ce136c62a8969117e1e240528d69190a090c1208c750f5234d433187430b26186263ac84f0fd6205434d86f70b821c7430c4c55827a240448388f5190a1f547ff8c871637213c3f588150d363b5437b85c70b8a170c37c8cdb213a2b5c7a787a323292b4e3648852957b29a41494ab1922a1012540c41709b62a041498ab10b223d145248cea95631e2c2c88e8f08ca3b9a540c41709b62a0467585909503105c5258f4494ef02941c6438386020e0a426c6c31099076612181cd039e072c0ec8dfe94533f3478e499b8d9246ea497c7d30ded24a616386f68f4b06b4140421f8cbe198438085a4836f02c44a581b70526039e36780e6836f2af43d281b70162252c10f87a519921b3c29e80f90106061c52a8db1149e2dfc2be849b096a1c143088869933a1ea454d884a8f4b2ae43d280831e7506de75d81b68f4b02c44a5821e83eb03e409f81f503062ae4673892e83eb2af4405813f01f202c40fa841f13c6020c0c08ab9156e3aec6738e2b143a21a43d28cdb1c8224a47a5890f169a3e4c3e187b10f922f3c4cd8f72925303e40fa80b1157a278c09f808303022ae475d8a1d156e38ac3d28e41101624a418190e9169924a607c813f0106060455c8ebb143a107c8788bdd165a03e409f808303022adc7158ab91d763b5431283a507811e9640589290c463b520facabd027e03e40c18ab919ce07d409f80f903062ae475d87a5143b0c1c48683ca8f4b04fc07c8183156e366c6b68e2b1572339c40588690f4a245476a869b0c461cb473c492f957a202c09f80f9016224bc0ca89e30a7a1e940c18a55149e25c46d88787130e2dfc6ce89f7893615f20cac0830329278e20f89e290d32af409f80f9016201a40c08ab710d203e409f806903022adc7158d9b10161e946b68915234d21a620f886913c7364c7014869883e38ac405910a905b0cdc55047a5957a44740fac13f101614f407c8183156e366c6b28db116fe07d42be46e1860a166454041f583ba04fc07c8183156e366c1598e2b093612a424e84b50e0a0da42228b5505ce2bac56b8f1f048202ac01e81f504aa170c12f86250d2906de058894b036e087a186c92b0afa12745aa41b781f2020c55e89e30162252c36780e70a7a03e404180b112961b3c07381871b622dfc0db8131026e24ac2be849d088a3bf44e08b2d078223ec1d24223896a15f20dbc0f9010602c44a586cf01ce061c55b8d9b1c1e339c66484a9093a12d45aa80f30c21039e20f8ce0816304f4449882d0172020c0c28a1d156e366407380b10d9e088c0db91d5148d088e36791d5137106de449882d0172020c50e80b10d9e04f42a580e7036e0e4c8ea8e34836f224c41680b90106287405886cf0dc2009c09e854b01ce03e40c28abb1cae35dc55b8d991b362ae46738cc9036e1fac40488030446486c189865f0cba243c3d49005109621443a482ed212a03cc5aa4223836e200c40487eb112620b405c8083143a02c436786e1004e04f42a580e701f2061455d8e5716422adc6cc8ab90c3e088c189830d116238bc48a8e35072a45d431a430d861a42ea189c5990b2a3c945e78312861b182430685c10e921adc429891505e60fc4792822106be2a52111c02710ce22f42cb826f236218220dbc893143a02c436791d50a9604f441680b90106224c0138185156e366c15a82b30162039c07c8abb1cae366455c8ce7199238d41f8839506660cd477e822324363c9466d89f701e606da111cce719921e8c434863501e62e9c5aa8cdb17b6165c0dd8a948163224c3708027027a152c41680b90106039c07c8185156e38ac6cc8d9b15723aec55d880b126a340c76a869b1b82088c15980b1148e3bf431185c30b8a2f7c18646e19126009c09e854b105a02e40418a1d01ce03e40c28abb156e38ac6cc8ab91d7610dc8fc880b126a340c76a869b1b8202c45238efd0c42188c2e185c51a1a0c360e0890d1f5906de09e854b112620b405c8083143a039c0138185156e38ac6cc8d9b0c22202c49a8d651a063b5434d8dc1056602c452386210b86097c0fa8ad315d5039e0db882d0172020c4498027027a06146d88b7f1576395c55b8d991b362ae46738cc9143a152c073861101c61c0c0798b310f4a0c340028e0b06661b848e9844109da2f823d2c6110d9e152c40482b50ce207bc514430d8a96009c30880f316621c0c367830d0dc21e941248a2996aa405c495c4a90af91e9615681f51d4e2b4455880068dc3110c19891d2861b152c0798703048e0acc15687eb061a1b845ad8ea71722291c6e5892b1262165c66d46e18b2a1f14370860d0cba2e4445888bd0c56) (ReplayFast.packedGroup 6 0xf2c59e8ebb19ea35fc5bd86df106d0f761b48727066a3af458382930f7e04043fd814f1fb2092c1248af315f238ac59d8d8b081224346c043698e4e0ccc19a8ebd160e1efc08087fb029e3f6412382490dda0da41408af315f233247158b3b17fa362c20483dd106e243434d87571cf11c9e75e8b0705261efc08087fb029e3f64125824914621c9c1b4828115e62be46648d9916762dec1f8892b12662d34204890d1c810da614987fb0f7e06fc37f8709037a0da441b8977180e3004024803f154e39bc3038d031386475275ecb0705261efc08087fb029e3f641258249066208bc5188b7b16f22e046648d9b1afe0a0415a88370dfe1c9a583c7bf02021fec0a78fd9048e092c1248907124e3af419883f116862d246648ce7160e0a0433182b50e120c3275ec927120e053c0808ed31b36366471582b51a060fc46c5869b1dfa0cd43968201118622dc73c45cf829e1fec08087bf0a8a14e40908907124e3b4c71586990d363f1439285cf106e3af42044fc58de638fc1818201116e22ac62e4ed3966a30d420488ab14f5377e0a787fb02021efc15a8b01160a366c6648ebb1b622f0461d8b4716f22fec1408d8b106e1b7c483892714f60f2c1b183f08dbf0404733814f0ff61efc1498a5b0afa29b4495822f14ce126c25a86df227a1d2c0088ddf13861e044c385bf0dad1c9e0a787fb02021efc14f830d07e224d4499892705263604183890d07962cf475d8d7f16f6299c41b857d0e4e1b7a6c0ce4110ba25b40f787271c7e20dc6c0892a861b04043df8b43169236646648ebb1afe2de414088370e4e08543798bcf159a0c347118121120e0f2a6eec7ab0c421982518c3951b1628c41f44d8b8c4624b434c49b393661de63bc8da287bf0f841ef869899ff165484e49118e962442615c79f0f462b9a19dc5330afa11cc1f8422f893a14cc2be418d9162217202fc621239100568d38e09143634d44d891611e2a3b6c0808a6f0792113427a84e70f5226b44a48a37002a0634097814f029a051c0a082c900be270c6d68fbd1b1606643a48617106e30442c987f30d120edc650865c831b458478a8a1b0f5234d422684e7234e29bc00a83c91292245427a88671bba0634117853920f220dc3a48d9d093615f45bc8d9b1b3238ac15a83ef0d361c9c024839519fd08be8d383c9089a139c080805f045e399c4e18dad08663ef427187810ded08be0808ab9156e3324715828104fa41bc117883718221fcc615833b239108be08087491066367434c869b09c21884392804b076d06368d3916114361ea469a8f15020229bc1e489491bba139c00a891509ea489c299818d196e20dc02f87491b3a08bc769818315722adc6648e2b0d321a6c310872523913b4e4e18ac102ad08be16682c9045e0bfc6c5c9c31da50636299857b079204044198d8b0fda1fcc8e48af715f235dc6d88e67138636b42198fc500be3ef46c38d0f031a4384114405f8bde016c02f82cc9f8b00f42f78fc4a44f04041f88b43169236646648cf516f20a046ef857c9f8b04042bd853323922bcc57b8af91b322c846d88bb507da399c75089c31f8a3ef28e4c281244e09f2837c333066a30ac34c869b106e188c3928e7898571fb43f9826118562baa6eec949122a04044338005072618946ee8b35167a36647158bb707da2b9c34b86610fe6225447d8e789bbb18944a48393000a24540808867213e0f0447d83011106164c32e8bb9175e2a9c71583ed15ce1a5c3f98cff912a39e200ac949122a469c1e4810110ce2ff46038c0119923aec67381d7164e2a9c6d78bc1050209f46ef857d196e14cc73389c31bba005400283930c4a051c84f83ed15ce1a5c47d83350fe639e200ac10110ce33fc837839507b63a841b88373002a472434d87ed0fe6489e13083cf15d606fc5ae4ea186020ef47508882a0df0f0483783ec99ff05341ef8cfe9bbf126c6ce878d043a3cec6ef51618a3a45823efd1a71c12286c69a87df1e0e355c6ce522596de0e646dd522384922a7a910cf4d072a474e7ee8b4c9d27020479d8e930c150e262f6805500c20e228ddd117213946c65d58634a34f469c8d88d9e9afb35f42be4ff39fe610128d9c2eb0dba30b28d8ce090386286c4fe8d28a34f466c0138a6f1a09446e461911aa337444c2839199954627728bac9270b861fcc34d51738a7e2d526d3c3031b4d36a619884a31b5221d26d3c4af212a369c1bc512f93fa155c520510b89ba3672362c02714de29943ea802714ca0bdc5358a591a0a1b144278a1b21d328b46cf46c585ee213c40a86f701c6020409f817f157635dc55b8d9b0fd626243b48dfd14d61b140134e1b903a1f72362c08101ee0bdc09f884f02fe1fac40a8ab9156e2aec0eb86f719ce366c7158d770df226243b484b9212e42845558ec70a5e2d5471f8e1b0f662f3a134c6c5203a0b6c64386f7048609040e981fb04d2099c22650c988621642860c0f7030542ce7c181828d8b407416d8c870d8a1bda855cc97109d407616d81fd0ee6090211ac2db046930266048242a00b090c12081d121c93fa614182cb059207ec86449e38526278a7dbc7970f4609e2745cf4f1d160aba7bec13700ce05fa75bc95d13c13a9e0c1818700e61db2721ca4119d62e2420580d511d60ed2540c25909860e2a05cc0b905e60a4c5348a809c3b)) (q (ReplayFast.packedGroup 6 0x119410643d587aa1de475bca6f085126ce887844d11df13d416447799f2e29bc1eac11111de10b47cb8a5b00160f5477688611c750f561928e3a83a3074468e4351850209ec05b8260869b096c171902322fe459a106d0350485037e2128d5509c20e2c1c6831b01be045417181a102ae08348b340df884a3554270838d06320c6c06f82d702ae0684609810521c9037e6aa84e1084a0f541c68319063a0c6c1c589b321261de437a8785069a003c08280df13c21c7c7789206869b1e1437a84e1071a0c741c5834d00ba0d4411f871f1d6e38ea3bccd5509c210941c5838d06360c640ed820d206a08fa06fc49511421134432835b01bd083602e8493041a1d143bc5093831e01646098493041a43f437a846893670f542128e0287ab355421289b309c20f52609cd1d04821e140ed49b3a12649542708d55084a48cc0d0815718261e2c12080570716124c1ad89b30419424e2708d55084a424a92ad255246748cc17840df876213d427880df11ca39b292ac4e11aaa109492a81a12126258292ac4e1084a04140888fb5001d46660128f18a0930a0413e80c51a1d39f647f8e7c96c316543af81b316c1067e28e819f08993a3e36882f5146f341464e49d58a8a0cc4747848288bf117c44145e7946e27544c589870bce38164a98e8d1b4a38124eac9d514de444c6cf4cf18b2e16547694a339e9a33c44ce49d593aa26c45378f1493ab29bc51b904913aa49545198d6313fa4662519c6c714663c1c50d49d59316261c4ea89531d1a179e5378e06891f254c7468ccf1a2a27ec4fe857310ca1bdc24785e6978f2f1c32d52499c121bda824ca6f0a3128de53788250fd61b1c238851924ba4924824895112a628dc8d2525d903e1bdc4c484dd22262772824c6c7103e1bdc4c48519104a11c43f5924912a2444c897404d829201341999048a4b701b40a481df06662a8292cc1b10501495e78585a4823b38fc5a686f31f6e18a408e44838a8a128c0f08331090544be897925195462782924d249010a230c48387bf0202369c41b8fd117fa301c60085971992339c5728c3b1cde2674330887512d2182c71f88d7111e2172925c08509762aac870d14506ed1b1e01386c714de43822f3c5e70e8d438636390e12496494292acfeb1d19494e4c591a6a4a3009c52b8a69234e48dc4c586f71c0e0f4e40f83d2a49f0d644508e8ca49b29a4238524ba39a1b1a924c7630eca11c2923ca57004d491640f8c3d234d490e3af81b304593c263a98f08a4832994013466f903219ba363c0270d8e29ac01386c714ca1f546828a591a41123624684951d1948fe0b08419035148f689490c307d148ee52c802693ff27fc50d4cf9916a33e291cc4cb04b526f67fd89fb13fa219422685e7137948de4c491a6a46b13741c5523398260b5a63bc42f18ed3f563ea8850803b00747ea519b88520bd40d350eb87e20fbc19a90eaa1c3009c8cd86c714b243844a946c78d8e009c17a8df714ba2944918c7d510322142870c02714b24382917c345245b2a4c42e51ed86ee0de419a8457003e47b25f9cbf3101948ae1258a9ea453009c913ca650fa948668638952a337009c5348a6314ae29bc8cd898712a5384e02780551c2543860138a6514d6431e4c391a6a11310641c350798cfe30fa837c35b091a40e624982cc9f8b2b946204f6d91563db26d5c1df1b553dfe18280fb1b9642c2504c24b14113bce2ed86b69da72f3c8234ebd836208a2747cb4707d524a671f8c6a8f5f092c3d7827c8ccf16a433389289ceb28545204cf99152336a609ca6f08e3009421a842905de11c4482890719f21b746094cf9804a10d452b8025086a10a42388905207115de3028cf90d3511c681a857709be0bbc2388f1f1972144c28c8cc703b536064f087df945e1f7a238c5771e2a137c2384c138f16137c7598f1d10a61f643e88d350e7a3c8c4c589e0892f125c78a45778aee39d426f878d05de02841208da30e8a125c1068057001a002401284291b021b8c609812b034539d60128a630869377e46f83930c6515de012843514c6009426f82ef0f1615dc6c08da30e8a1cf4120819d10a536063c5802509be0bbc4978855033a34fc8118da31de6125c10645778f1615dc01284df05de377c73a8da31e46125c1778f231b02076c004820c9ceb0bbc26f85770f16377c0128429086a10bc461841d0df20a6c42788550fd61b4436e814f124e29ec10081010f9230d41838e2b1be5377e37a8da30e8a3c8a6c0c2ef048632e46c1819d0dea15b22bbc025086a137c177844708ce1194531878b1efd009601282ef0aee144c8c784651d1e298c3c54025804a33a63738e028aef40d48c78ee709be13c4703857717f712446d14b0796a6335c0e3824f14631d4c5e7498587963de433141cd839e07348878c168e7f26145e78c4a8e4f208c66646df93ca48622e7c36b08a2431a1eec5351ce90da6010845710f2431a186c41b12dd04860a787fb02021efc18685450a7214fc0908907124e3b4c71586990c42173c1b4828115f233245da8bfd0cc61bec41b43698dfe1c24674430d829e1fec08087bf1fb209241868ddf056a2c046cd8cc917f61cfa186c7bf02021fec0a78fd9049609241b4830d21121efc08083dd05020da475e87fb029e3f6412382490e4e0ccc77e8335160e0a4c1258d81121a) (ReplayFast.packedGroup 6 0x44f22d1c0e901ea0a044ce8f3b030626d40418069227a379477e8eff171a261459e85a5176e215c42c85a30cc10e0e78a846f0a32145c07a87a907061c8c69a8c890e9e1fdc4ce8281106e06c46038b4d03ae3a9a1c1cf1508de146428b80f50f52441c57c8db119123c9c1c14c8995f236c428c851701ea0a4c17c8a5719123eac7f343839e2a11bc28c851701ea144c28387a90faa1f4469a87230406441c88c8af913c636c459d890719123eac79d83cb09860964032838284070bcc643827104063c8a88cc0f5220e2be46d88e4ca20f267413e82810496479a7a2c2f31e89316e09f80811d3a05fc0d98c5aa1cb162c6ce50c18d86212a558c32f15613a867ae8b758d92212a01fc229045a00fc0fb43bb87760ef433148af872214b41f741f1930e367205ec0271b1236844338941129225ac48a843508560a4c2b1843101f243046648ebb19ce31b48728ab7157636c46cc8d77164230040f880bd05b20fcc28c8f150b1207ec13e8281048a06b44a38cb90fd61d2441b4707866a22bc1bb40bd9b12252401382931b4224541f9807f19ce3aec0a080f910ce306c3c180bd072238d41f684eb06660cd41e0885d060a2a443128aac817b01fc4338b7507e20fb405e84af0e0d2dd6199833506623ec466d885d095e2b5c5ba81f70a9e08940da8f248f0723ec3118660817b0fc41f68707094602f2383c07f01f20dc41bb8ea1077a261c5ab88af08f610220f8cd99028203e448787bd1e9a3d2c6ee86630cc2188c3128fb107e207c403f878318362b3463586f313f21c1c5084acd959a38fc7a884a308f6089260dc7f30e9e20da3c1c27d215a0f3c13084a308f62bac115874f16b907c63de80f9121e198431286631bba1e0c140827d0e1200844668e47079e01a42e881f115411e0e16c85930f7a158c3c1859512221bcc6ff846f1c7d1e0e60d804304c63a943c150e5804e03e473350c1804e03e455c8e66a16f36dc6b150a58b8e01c4550507f94fe201c82fc801179d417621a84711e1e463a805c42d1b5921f6729887d084d3fa67048e1a9f2f14ac29d88251db63624746401594560052799cdb121813bc636790dc9cb724bc7b1884e921713842138025004e380c4b78e3b1b120c741c2890b1cb61ba43c54edd84b21132192c4cb22c10a2e19282d505920a2c71bc2d514ef3414427432587fa059c0b18109001e0c941eb490b89c229da096c8c5249504a60bd890a801704a4005812c9827051460943138b2e0c4a2d1c13f0b4507ae0f585149bf737ec71b4a0f941e0d5a694d1df1a5126466ec896e8c5b06cc31646e180fa1b820ecc2f303b11d6626e87588f0b1e144c8456d85e615b2766c485223139de36a8edc9c9f429440c4e37a0be341a6fbc6d520b90fee16783fa869b29bc1a64dc5886633a25b0c7c516c128a61738a289b0722fc88d4d4f859e3fa269bc13f1c71349e37a910699f71cd47274ccd924a39da617c0f7185d2af65158ccc8ffb1ff48b742918faa0a42516c7fb1e65263e0718dc491a329ac778471f88563e5a2e7c6c32461163e43685ce8aeb29bc893402f981e00ba045c6cd011511a636e858e87631b8c69b429785160a5a1d6c41f20150cae36a9156850f1b0c6fb419b883241fa0c5c6cd1a9d05d652f828681bf030c46840c1852633ea049ca630ef500d601a8468810f165c45e860c804b00942168ce91a4e2af40608025085a349c69881050126037c16b817502ae3e5c37380870316066c0fd823306560eb41d8844d1b4636744c78e3710c9066e0e280d90335062e7cb818b221e296c7cb418b8892111c2ba8e3b12de263c51c89dc810f009421681750dce0304049815705ae1de46938d31020a021c06f83a90316076c141418b9cda100c4a48ecd092a124c8cb8da2804b062c531802487f707ec13181c483b7118c1eb419ba06a0caa012c18b018200940ce8a6f2331062e06080250316066c0ce8d271a62041404980df0f16076c87283fb06560eb406c851d089a07ec0e28f23092242da195c32b1b390fee01280c11a4e076c0cd819d14ca0fea0edc0250182066c693809308e2459c52c8a650f16076c6d1432b86560f5a0edc78b1c1226c469a90411b0628b428e8a1b0e3e076a8b3ca651a8943f63f5884ea1cb0b8c698809302ae098c89c8cb9058a424e0e78f62804b48cc7788024a06720744294fa78f16214a78dc6230cbd0096214802502e93bc6537878b1e35349e693842d051e3bc42854f1b94de3c6c6a388529de3299426f4d2789be0a3c2858a651c06137c147850b14ca299c3734cff82ae0712060ccff0182137c693828e9d6f10148a589ad06b1349e533850a99ff33fc2168ce899ff030426f8a6523a20302609c0eb0c4a1a6434b865d100233fa1a6ca591f9503061a680c1157b11c452d894594ce42123bcc42d1a4d0f564a4894512b90dbe29c814f05690d361a6878b05e234fc121836f17ea1c647d3436f818211c452c82f10f162af4060c2d707aa1e2c69f81f901820dbc21686e703550dbe1ea82d70f16090c69f81f9018240741b7877902ae068452c84288ef31e2c16b81d31ec640ca1b7c3d50f1634fc80e82d7103a0dbc42788531a6a299437343d585ae0d341ea81570ef2304c0fc800f020a068475b842c8ef30b5c3bc4eed88ca090a604d035181107560ea82428ef3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c0fd8fe504823c7c133826b001a1f8c2e982bc8fc7074c13882d908923d8c40e8f150ab63f942188a51198d1abe8ce85188aab309454b444985b2074c78a85190ab61f8a15ec0ab1b2509a616c91bc83a7141c13481d30a0a1abc2aa844b05b20af426f878b09ea287c74c82c901ea3d8c8a9824304ce159478e42bd9492074c357844b08920b6440e89b284d3141c3578269103a155415e8a49231d0af613485070d5e2074525843484d30b642aa88ef03a713d43578c870d5e0b6413481d31ec60af464441d384d2054469881570aaa0b644a381fd138a090c0e986f6938b112c78a84f70aaa271426f42698d5e155416c82691ec645644a34269889613dc78a86af0aaa09a465d8ef121ba1a94525893e84d3112c50f850501ea1abc2aa82d904d2354438c8cb904860af413388529aa3112c50f850501ea1abc2aa82d9109e215415e8267048109a62258f150d5e137c1348719149243ba134c44b09be3c5427b855505b209a44a389c594922712134c4df0896287c28280f50d5e155416c881d057a2944134823a991305440ab8d3103a608ea357c44b1e2a297c357844919124172357c6af1912009a669ca6301b9322653185068d5f112c6ff850714c61aba563caeb158e071a601c16b12964052357c5070aaa0b646018503120a1efc07c84f50aaa139c16c8a5f09be164420f8f770d5e2ae46648ebb19ce0a0413e8f4b0796198c33083050e121e8c0e38d5104c11abe0c381831cce020c09786cb1d6a0b243578e2e921f18843128cd28b632454492893e86531bd4013800903a616c4194885f1ffa17bc04b4905921e24140134b07999209f22e9c43901b9013e02781708adb1dfc3e8884e84d3099c03282f3004e09a40fd8231046615b486485910d72027420f8f150fd620740a08935121e06045e68e8115722adc3128ebb1b323d347a58a471f5a174c4e0426984ce309417989471ec6207464388551a6a1c6465c8a4909bd099e17982671b2609a44a381c5103a321c5838c0389b64322583c04f051a02ac0b88f1f083e137c52490de84d3099c6c9802700ca0bcc0fd823103f243242c8828d083e10ac6ff8f15028205c43e4890f03020b2455c8ab70fd63d8c40e8ebb1c56287437c89351be5099e1798267128e3d8c40e8c8714a2137c8a98cb884cf0bcc0fe81fb046208cc1348591143e3c5421c82670086058c1648a4b1039099e3758ba104cd2a066eb83a484d3029411981fb03fa1bac5d08f1504cf292c87741d58dee321c0ea4099889a099c04c8268942f300c2d949bb918241f2101c957089611bc26387210a32080c28b883f109e26ec3a487870f160774461842f01ea42ac7268ab915763aec6bb83cb078e089c22b9220907f3d8c41f8dd09377145c225851904061c842378957109e0b2c4a387870f16064412288c301ea26ec55c8cc91d7609dc1e381b1244126ee28b85190e420b2c217812f227524c62ad844b05b21f8e0fd80748387146478a850700d2080c50b8a57142e1f8c28c8f150a0e01a4101855b0a2e03d450c87a90386107c86f89bb12622ae46d88cc9180209f441b82450ff20eb40b590389263107c07a81871f56019454041c38fc6146478a80690ab6145c07a81c315f236c40c18e67025e0e0c16c900c870703d458341c3942e1f8c1c181c30a323c5428380690406145c07a8a190f5209f41408245035a357c6f490ad1262399c583cfab1c9a26d2498cf15137614640d8846f157236c475d8c011262432c41b49bb8e921d9c4dd4931848a146478a855b0a2e03d41c88541049a3d341e0890d11f60c0452984c7126210c42c68fab16960b2455b812f1b320fa2498c24d0a820e440d880f519123eac5a58ab71b3237041f483eb1c0604e44988db90d962c1c66d4db99f5636c46008a21106d32261c2849513b9285e3f185191e2a141c03482030ab611bc28b80f5142e1ea46b1902f136224545348d89129202f40a090df030637e455c8ab71b6233246cc8c0104fa0a048568c11183606c45e78b5507222e3627583ee8fc70e0c0e185191e2a141c034820308de145c07a87a9171a20943f180dd120e399c7bb8ab919923aec673827d05020f2c7a68ddd08ae0f3a3f1c069171a209428c8f150a0e080c1c181c30fc61c646ae87eb0a2e03d43d48c891b72399c7d5841f21bd36e628c8f150a0e080c3d48ab91b623324600827d106e09146fc8d5e991310c43ac90df0ece20dc6038e831ae52e3628c8f150a0e01a41018a191aba294c4ddc4c71b3926d62188e528707146478a850700d2080c50b86f50fc6009c1c18a5710450e0e013855b14ae26ec6b142038ab60b843e88d351ec6034e1038075928e0b2c069826a80d3144c2838f150a320e0c03487d1040634d2034c9b50a2e146407a838301723c542378a190a26285c3d48293171a267413e828101d21ebc03a8ab9157636c475d8b211802295c7038ea70dfe2f3c03481bb16a901a607a8c8900d244f477f8db9120e23048d34ea7906e1fac5348c5480eb060c0c3813700ea32265488977037e1bca5c6c2930a2e146407a838315f236c4793898f14ae25645349024936b145c28c80f5070602e478a846f0f521c8c37686f11a6a070c14989070b462be46d88bb51676060c4da8661078e237c7a145a381ea267414085a315723aec1e58eff060a) (q (ReplayFast.packedGroup 6 0x160a307c0d9027e0bcc4938a5d14f61e2c48188fd11e21f5c58d44bf8106009c2b580f9030e2ae475d8a1d0ab603e4041818715723aec4828f4d1e962aec72b8b2119ea0f2c1e3830511f23ddc7d884be8b470bcc06c88c50b07137c56544bfa28237fc2378b4f225207ac5b285c7153224cc25f89c7112d156e20f8f1288cb036414b813f0106038c0bf8ab9157633d46648ebb1cae30fc0738f9919d609c448283cb078e0c14183838f05b2252420f8e6d229605ba16cc9cb120a230c88b8969123e2dbc5ee8b87165a0b644ce80e907490b663e487c7213a169c3044271990e039c1798fed083e0a6c40a82708537214c42786eb0fa909c60738f9901b204fc04180e302fe0bcc7f6841f11862aec59086f71a6a1be47f086eb246e19ac0738f9901b204fc04180e302fe33d461f82f31fda107c4619117156e38ac6cd8ab91d76332478a90f908de2c6c48f8b6f1c8240845618b4d049213a486d827681cf036409f808301c605fc55d8b21156e38ac6cd8ab91d760bcc0738fe104e23fb414280270ad625ac50e8c87109e1fac40a86710dee1be414d8f150b12323c23788c50cd638fc6c58e911266217214dc0d91c0e160c693428585e63fb421c851684e3039c06c813f0106038c0bf8cf5187e2adc7158d9b05e609c4461892714ba29ec3c588fd11e22c6a138c0d9027e020c071817f1572339c75d8cc9156e009c2b587c9143a24144ce87831e96198c7bb89cb05023ec42cc85951c8e08cc0f690a481cf321c3d480d9027e020c071817f15762c8455b8d991572339c75d8cc905e6039c7f68d350faa205442986eb12d615ac50e899d0f0609c429585571c0e160c36f844f118a400471f8b4d10ba24cc8754271902a0bcc8768b771d19039e3d480d9027e020c071817f1572339c66482f304e20a142a280e7004e15ac4828663139616542d1428581b204fc04180e302fe2adc6cd8ab919ce3aec66482f3050a0acc13c81d3100e200426f8a5d04650a1606c813f0106038c0bf8abb16420bcc124824704960a1424d84df118a2974053856a850b036409f808301c605fc55b8d9b1572339c75d8cc905e6155414081dd056a201c11980e794ba039a119c0270ad624147a5823284e3036417985571c0e09c469382850fd2009a14bc2f301b220640e8855704e2321c42986cf04ce0a1652e8aca84cf0bcc40c8c8710a61b3c461884f0f520744703844f0aae09c4295808301b2036c6b88abb16422adc6cd8ab919ce332409e8fff1a6a414c3ec87232002038c0e98249048e092c5d441d3855a09e40ee916883a3321c06d881905e6213c42986cf01ce29740e140e785e6137c8c690510872287a06dc81905e6036467589591a563a340738c87109e2ddc52e84df1c120a6c37b40d985b2074c13881d1050a156c38e829701b61abc2b1881d109e214c2c88931089a287c2328439048632e40fe8ba101b20a34375816b04d60b2206cc6af0ac60b640e9827101b620742ad871d1262287c142844d08ca32e40fc8243052e07442c8843901ea118c233885300861b24307816304ce220c06c8955249e3b42322c5c517a50756120901d03f6075422640db81b6298c142429785b20a5c1a044498f521f24426429781b60a14525828501b6298c224871d03a609c4322829688931124142471f80ee008c306455b8ab61c7614280db14c6321a33bc0230ced1abe1428a4b01b519de07883ca8ab746dc87382d903a609c414280db1972073c2948a631ec514a65dd8cb8857f2e4c2ec4285804e074406d817505090a5e40e82d903a6036c294829718e90a1681a82851e1e074c1388644850b0b640e982710e3e036c142844d0a5207ec14b82bf149a1f9215fc78b109e424c65c428583a2036c01382d903a609c428887c9089e164420f871f01f224141428065030e2ae46648ebb19ce0a0413e83cb0cc619843d185b300461c24563428588ca365460441d183a609c416c81d1050a10d42c842858ab6074414282bf004a036c0e9827105b2298c5258591206614a40ce8eec8c8b119c6ce455b857e40d2119c8cd0cc5074606d8563149a0b640e982711e1e07442b180db149608ca142d1b705090afe15f844994ba036a0e8c1511a62074215fc1d304e20b6421a855b0ac63c3c22486e7151a08cc60781d084673c3c0e9827108ca1b9c16c8e310466321c65c4233857e08cc429455b886a074c1388f868893293406d42999aaa0e3468e82410e2600d2142c1d304e20b646ff8297050a07ec14c8cfe857b36fc2d942698ff205047338645156d036e22490df01b6074c13882bd0a320b6428b80f51e2a07ec13480750ab60fcc8af455b8fd615543a48733106e1bdc603871303ae347403281868aab32e412081ad00ca0a047c181868893074c138851905b23c540fd8513206a331c79142bd8afe437a13fc1410301036e0e98271150609a416c842f085210d42bf85191e2a144c0fd82bd00ea208c15d88250dee434465c82411e3e06b438e819d014234c40c98cff1186091406d86770f7e241c080827f206e29ea15ec43514ae09a215dcd5d19721c6479141d1857607440ab4269a1be0af416c84491ec615540c8857f04d1112615e81d304e20b643bf87d110aa3c542ad81fb1fca067469f42bd83a609c416c84491ec632ec64387d110aa1abc28c8f150a2e) (ReplayFast.packedGroup 6 0x7ac08b46af80b20ba4034842f085206740c986af18821ff4136c0ad03d61f5c136885514a234123fec059033a10a421782e90e3a1f963eb8cbd0fc7297473b471d85d2241c53d8713918211945258d2e8d5f01640c9819d085210bc4938065029e0ba40348b3f164e2a9c30786af196202cc389854b08ca029e25d88c1014d152e483814f124e183c034854b148e340c14b83f1066a217445b8a0b13811c4e30780690fae0d5c2a58a47052e0fc419a885d116e42ec25d8cbc8d5f249c032814f00d202b446181eb0fae214442a87eb0e9238442e2826d0a9608cc14b8a7b12022172136c85505121c4c13641eb918601a4483856b14f608cc2324059829e01a402c86e70dba1b8c49381eb085e10a404288c3120e29ec6208c3518722c9c5538e2b1cae137c2c185cb0de61d7c7e345cb8c1e167c2e584a31c7d183e29f8cd88b970de41bb8307060a0cc4792853f1c7d167e2578ff08b07188440086988ad7241c4618a7b1872395c61a8e2b18822a9c5938085124e053c25d87690cd6400438389bb010e167c82741eb80b21b9c49386e30dba053c17480690a2a241c2b58085118629ec6208c3904662c9c5538e571eb612ec3b489bb010e07ac79280ed0a7e029a2b5c6e708e341cc06cca5106ca3b346ff405985d20164214811503550166174805901b215ac2c184708b470c1c7d845839c9600f408b80e100d20ba43b488c50b06143a2cfc5951e4a41fc8b941eb80d212ec61b8c411d762c9c383900103d5160e0348085029e249c48391ff14f630dc61a8c3919ce38ac72b8e170c1a1ea432488510fd61a622b5c2e901b206ac21a855b94ba1462238cfdb125e1dbc5f38852821f043c0bb81a281b30ba406c8435165611966838aaf125d08ce2a588c3010a249c0a78c4118722c245938aa71cae26e45238d0307e20fbc14b8393217612bc7d8912916aa167c577860d043641aa06cc2e91eb62cac701405985d210bc0d481ab1c96016491a842f20e629442178e0280d303640348465046603640348a5d08e112fe25f83a489bf201c6b744db80960d0a24bc0c7074508ce11980d900d211c45288496897f2ccc635449781b201a4232c29305df10d467442338a3201a41778fed092e119421a80d908e210bc460841d085208cc2b68853109e1bdc14886e30da21ea43918101120e053c4938a7b186e310461a8c3919ce2a9c7158e571c2e198c73e83331a062a6437d8df30556429224bc069086a493406c423380d20bbc7f6843501b211c453487eb08ca01a41778fed086a0364238842f118210742148819046620540a789270dba1b8c37b8101120e1be44b48c37186a3aec71586991b161a6c31090f92139119603482ef1fda10d406c847114d2321a224cc0f0c290bce47486b6852f0e5448d83ee84cf431c8d389b112aa39d2034c0d900d20a4c5348266851b092413b426784ce137c146903520a50a3606c8d3d00d10a1609b813119ad099e06c806903a3298c14941b78162381c1498a630a25039e59c829281b7494c70340b988160354202406981b20bcc03484db0172038c06d80b10f7214642828a5d0f16321206dc2f301b201a405c80e31db101a617980db0f12039c034881915a501a607382f301b60d5c06c81b701c6074403487c914ba15ac4f18d93120a3c9c7f08ab919923aec67387e905020f2c33186f91c460c1418388d50b4908ce1798fe103b3214c0e9c8151a6901a606c82f301ce06dc4c78cf5187e2adc6cd8ab91d7633240e880e3027e036c1ab80691e2a145c7f0846f1b26230448390f9222e25a477f83c7123e390481084e91699074626f80d901ce0bcc56541b781ce0bcc06c85190b06036c0738789145229746c940e781b2036c05889e30f120bcc0738a511496137c7658cc71b46125c79140e781b2036c0588b2b13c5036e06c80db0162039c2ad80e71656036a073c0d901b602c404182f301c6039c7a28f99083e061c4618ab7157633d46cd8e2b164230fc72a81b703a21f547ff87fd241234dc2e185c70bf62eac56b81d30c66000c12391951d15074e06c8e1f232a3d3a0e8c8c301c6020c0c38cf5187e395455d8e57156e366c55c8ce71d763324058890712d22884511891d12460acc0798249048e2cc466d83a51e5106de06c80db0162039c7a28f99083e230c0718083030e33d461f8e551572339c66482f3027e04dc7ff890712d2247452884df0f1606dc3d48a9b109d06de48386631cfa16646f2885c81cf036c52580d901c6036c05880270f923e640db81f5027e202c12485431fb1036e04182f301b20a5c05981d901c6099c06d80270ad61f240c3890515722adc6648ebb19ce26744e582811e96198c11980210e12391c0f6913d026e172c41640db84ce03640ec80e3052e02cc04182f31186061c55c8ab719ea33246738d9b187e039c40c8fff01b6074464384491206297473e813d0a5619844b484df03a6235c823824b2361039e04180d903b2038c0c38cf5187e2aec72b8ab91d76332413380e71f322414138c3cb078e43e418282d884cf0764138826683b30a5c14682851e26107c28c8a5d190e0762142c297051a0a1464382670c2229740ecc4df03b10a1604180d91ae233d461f8ab71c56366c2d184650c1e0a12232c5a305e612fc28c429788ca146423285a301b20a5c17984bf14ba))) (q (q (ReplayFast.packedGroup 6 0x261c8878e048e1f332475d8ce704fa42c41e586630cc221e42d287a3219d1ace051861c8d63176c2ee83c90b6a07c47ce91a48d5f03fc84646ad94b629bc1e446278d8e009c4a98013104d152e46f8627078a365c182854a84db2e2c5e7826d0b4911de66d8b55072a0cc41f640bd8ece02f4263847700bd18f600681510fcd185e1578f4f048e37d22d1c91f1232336a269c8ab242d1006029919e86430e2c1908618817b017c53180bc819f033c07280f106aa374c0338184819f061c0c1807306a902f63b3805f0e92100202fc7670e92033c05e84d300be1d645268fa91ac9134e8988c0480bf1d943b380cb00fe033c05e8e030d9625bc48a802705263cb407b87bf0e9e1d240c38ab9156e332475d8ce71b32168c0f88e3b00be0a52067c7650c2e1dec30b8a4d004e185c3b287670196137426980f7019e25bc4a48e6715723aec67385a314f9033e01387650ece032c07b80cf10ce185c3de84dd0eb61d3c2158def120a2ae47bf8ce70ad5134e0678867004e185c3de87671546139c14987650196137403f849b0eb61d3c16985151eb603e47d58905083e2ae455d8ebb19ce2c847a587830cc615ac7d8802306e1033e01386170f7a1d9c55184e70526134c78787650196137403f849b0eb61d3c14a8141030a2ae455b8abb1d76339c6cc8d77164229346d08e3b1c5e10ac07c89051e96168c3318ddd1e1a033c379888d12662b341f846178ece09a62638f14817b1d943b380cb004e10ac07c84311f562adc6cc8ab91992107c149874f0e9202f46668a4d03e214643df85b500bf05046e08269148e189402f45b58d9620ba05ec7670eca1d246d180cb004e10ac07c84311f562ae46738ebb0526158c05e89b10792323c6ff85a38f7e1d943ad874f120a3dfc1e583070ad7377481586628a972e1c2d2450f8b3e0de42d18376819f01a479d8abb1642167c55c8ce71d7603e416989050f7a198c33083e10d9637743c184950ece033c7ac841f1e9a46bc2ce44958f7a36c460082d314be20dc5268f59017a3d0451643e18f7a36c46008abb1cae1d9437485950c1620dc52687290f3a4542105c28324221132027c04f120a009c07c814103062ae455b8db119923aec6738d9916fe23e41e58f4d04161f24140834f1d5a115c00f833b062a24cc8f5420b809e009c07c89050282060c55c8cc919ce2aec6bb8db116fe3aec1e58f4d04160f843d487c30f7a1ec424a853b103a38da24ac2d501f224140c18ab91d760f2c6d88b7f1576395c2be8a4f1ea60fe440e8081093e213c5aa8749179e20f42e1858f0cee181a1f0c04f004e03e4482814103062ae46648ce7157635dc6d88b7f1d760f2c7a6820b1d5a198c2cc83e10afa299c5278f5307f20c5424f918487c3009c027890501f205040c18ab919ce198431086630b2a16647568cc9157635dc6d88b7f1d760f2c7a6820b078e395c55b8e2b0a7614cc1f083691be6299c1fc880f010220f43a9858f0459082e013849b09c2330c2be808114ce293c2958533103a34141a7826505aa251c42781dd0f52082c112434f8f920a04105c3690cc5013e0a08027084e125407b87c903062ae455b8db11992339c7158b7f050209f452782451c061ba448581b1009e126c26b8cc30afa139c299820b13ae38ec4b7831d110630ac2c983cf0c4a1972105d10f09ee290a027c027084e380c374881d08e20e141c68053041e062c0278da320de1dc4424834f04160b1224aca67149e48e42138471070a0e34029818b1a9911c6213831d1c750fe63c591c1125e43ba0c9cb8b166105560c981d105ea05520c9c6cd0a1d05565258a5d10323252088c0ff01da335a067c75b0e9e2f3a045c51905d2022c21a8a631ff1025e217809705d2022a04bc42f01461b3404b8155034a1b1c088812b019e06a416e82f503260fe491a86ad069611c444085bf10ca209c83386f5105618f2238c6cd22f50fe65348e0283271b1c088842f0d9a028c04b81550352380c0d2812b001a0bd4534819284db06bc7db419389ba48d43568ee913ba062e24a88a106b5025e051842f0d9a002404b818b007200c463b8ce5034a0bd430b85dd0d661ac4534923506b6295c246418b8012028c21786cd03260bd40c5923f006645b42ee8616832701a421780a30d5a1b1c3668193247e162c1c6419380120e1c8b688630bba2274560870f19f61e42088c42902220bd43668e0314d210a43668e03032609b41b2c95118090bbe18e838c84db10a42c5811084673be44f041938326295c17a41eb83c60ac20c9ca570326294436681eb14ae3a3a0f5ca631eba204c65e87870e2e1c543098d9f228e1592088c18b0d9a3e940888cb102aa06a20c9c6cd022f33044294115997a1e1c2da40e7915622dc42e40d987e213a41f6405981ce0162053c059085e0a4c1748a6907f10166177805905d201a406c8115085206740c9826d00b204540ce842901b2029c4938065029e0ba403487fd18822c9c55387130b95045606c81150a3229746ff83650f0e131c5fd40d9885e41cc06c8514814f145405386af08e1029e35782e9022a1b8c3f282e90d5e016408a8cb10dc61454059892700ca053c034871d186e310475d8b27154e183c2a580a71eb5045617481150dba14544618069120e15ac53d82331eb5045602c8069015a3da417481a7022a) (ReplayFast.packedGroup 6 0x2dce3c387d70daa0bb442a485f896e126c42f84b71ff630f425b849b1b392dc669a8b7490bf27f4642441590be103c18e838d070a1054029810c96cb0ab4158814b100e343a569ccc91d7609dc1e581af06292b2e78a89b10aba358a560c2f5085e164249bd221078d123e46184b51afa25a2230ce8f10321b4464e884b05be34d43e88e091b3e368c2308987091d242e0d884ab045235e42be4811900e1a6236dcc251a6a3efa345cc251f7e34d45278a610f1640ca2fbc3eb0d160fa22a7c3eb07d21256499814d1cb90f865aa83cf16a61894408438389da030c1e7436580060c1466a83ce8127296c53688250e2640d46ce405f80d20a4c1b280f9120a1ef40498e67157236c46648ebb19ce30047a686611bba306c312805f08621d9c59b86e9215a1c3a02fc29300d2017c52685630f7a2ae466480190946328c24a409380d20a4c02f836501f224143de8019070610c47d584a315722adc6d88a4d01263aec6738d9918023d3450e86610cc620dc71f8b4d088a1e742cc859518660d545b991510a9e1ca47928e93110e235c49b438380d20a4c52f8f2d01f224143de8e0307061b2c55c80811d76339c1e586610cc629341f08d8906d60ada1b2c18b14ce293452f8563143e26c41b28d891cbd0d965268a5f14ce10ac24d8e030dd20d92238c6db0719062e533829282e71e7c379408d884e11c40b98da3070a02340c54173884e17da00cc01914ce05ca46dc40f1f6a43fa0b9c01914ca05ca3d0c84f237e24ba1fcc2e7159505ce0b98019095212b425584511b8a0fe4308813f159a242a1fcc019095237140b9845108a603dc5008af91b622cec58d84a91b8a263c1604173803212a425684ab08a2114c24d81730f420fe446d890b949e242c4dd48db920a236c6e58a0087f3293c1fc48db81c203e408086e7200d1e86532801888ab02340fc824082e7299c00c40cf82d6252c899401988a211542298441089e126c03484b3095e006478780cf0f7a298c21882b70ece164416e80f705022be46d88a4d1292399c6c440cf9e1e0b8454383412192105c217890501f20f2c59e8b3b19ea2edc6388a4b103a033c3d487c91c6d033e07c890500d2198450888db0f4227e40678c66803301a425784b308a211542298441089e126c56081d102e63b9c20b85911ee60bd407b828115f22bec6d88bb518e62b4c4818a111efa198c3308a4b13ce236c3d08d2b13f204fc3128c6702fe00646e94ad3882e3dcc07b8069056e03047628d73122a3ab462d417383a201a4257817315a61b9c59b4ad3893601a40e884af02e610bc17a8591089e292c70341738936114403484b3095e2b04229813d15a6298c0b94ad3816204f456980f705023ccc57c4b319092301258dc90507952b4e1768b83159b241407c8ac787963dd40c14ac18f521ef43e482ed1db22b0405887b91e822b1c3c38da2958f01a40408903112635c45c18ab901f2435a560c2ed1db2029c3688d06957f39c47df487b8b2e21ea446c02701f2061c55d8e571aee2adc7158d991572339c0a088af1d222afc2cc8ac1111a18843cf86970b8e171442e8a9107262ab2446ce2b1b32009c84e86970c4a2b1c41e87530e5608ac25c84ab096a127c5a68c1f1ba622345504ac7901e3174487853b067a0fc2560c14101f2061c55b8e2b1572339c3c18623072a1e5434b8e350b8614ec4074abf95822afc47d8f1a958318843ca865c957f427430386970c121d4c62e888d101e14ec1f84aaf85c23c5a54dc6931d02171c8a74a39a0d221741a28597117a28a62e38608938f1d7c7e049b98f162fd24cfce57164222c479583748dc303fc37048a39992339c13e865d0f460982426c4351e311d9e16991788ecb01ec4cf475ba492368a22fc0bd14de02f452d845e8e9f25c4186445f91461d9c3b2874908be46946138da31b3e36844c5874f13fa27ec37b844d10ca17842438d5a8e9f228c3b3874908be46946d08da30b37355c520445f91461d9c7048c3d11461d9c4d689b11c121d943a48d9d0b3627f44fd845e8b371d243b388a30eca367405e89db0b36009c76d80f70f7e26c4426875b0e9e286c0cf845d0a46138c2738d731cce2ae46d88cc919ce1c3c5bf8281121a15f40d88533169a2d545a08bcf0c4226e22cdc8a30eca1d9c3a489c70b3628a44e18e2f1b4228e44c381f1002b117400a459b8ece228c3b28c270dee1d9c4e387491b46166c54d873b1aae358a54dc7650e9202f43b388a31536309c8d28f05239d2a6e53789c28b371d9c45189c70eca1d244fe89fb0dbe2a6c61391a51b3e1bdc432898b0bc2113424384890b36229254dc7490ece228c4e3876513f621344d68e0910ca1bdc2d78a2913863d2222fc8650dee11342d7845e951b255451591a49493275c4174a43905a255428e8d1323861132516ca41229610144d689b106b128a653780bc938f296c05e49c58a3a142c76e49bb9bb243d24dccde901ee4832498c4ab093e38fa477c0f106222afc0c348d5924e0fba451ca67017915465a78b710aa10d1e689834690c7247c48c8e40909b02f43b286ac905f27f436f8d9f0916330c28e84e2905b45848d2848b03e120ae4a98ffa8ffb0c748e547e58a161f0e66186de8f2326c412d477b9c822dbc4b68b870f3a48323b8c51d23711c7673684070d7e228c8a647139316)) (q (ReplayFast.packedGroup 6 0x33d46648ebb1cae30fc00080e304e100060138353120a230c3368069010a4734143813f030a33d461f911715762c842cf8e571aee292c000860d0c1617ec5a98f51045a126c072c5051a0a3212000c7d7004e0a1c4618069010a04fc0c28cf5187e25a448f911715762c842cf8ab71b362ae475d874921fa42f407280010b8e14941bb8379068a0c1c916452580d2086c15783c707960c14668400180d2009c4618085027e061467a8c3f12d2247c072875f222e2aec72b883d16422adc6cd8ab91d76182433b8001000a149233bc67706ee3c2c917467780d2086c157867721f244fa072c0271186021409f818519ea30fc88b8abb164203c407285250b8e335c2fd45258ebe009c04288c3027e061455d8e57107a2c8455b8e2b1b36182434a8df51e9e077c10d8a911e1621721a9c66d004e4734034808511863e3c17680e31c9a2ae455d8cf5199235dc5908e57187e149443a90950c1a182c5258ceb132e2a6441e8c4b12d2239c37787010e120d4c13c48e79232038c46189cb179e25b484e8b19172621e44734c4b941a32c24cbcd050b791496034866d239a3e3c17680e3004e393467a8c3f15762c8455c8cc90822021446187490ea61d7c5258ceb0b7a23a44b4891521f6265c1bb832f0172102c292816f1546015c50f89b10931265e03484af0442272c911827691d328344e58cb1050226745e7833703622d522dec6c3103225642de884a8cdb47c433648dd96ea358a336d1cd05c201a4042802711863e3c1438469120a19b4525887f01ea061c55c8abb19ea332475d8b211cae30fc1e583c70c162a6441e91170e3e17ec3da910119ad21fe40e87d71c6d19b601391cd05c21d24525881d23b111ae1988f34840f009c3ea8ba11496379a015c41d034e06ac015896082cf11ac43f899681a71f3c3ea87d717421ea446e8f63245201a42af82e111d2081c097816702c6003c06980f5189623940c186d50cda077455c8abb010233246bb8281035a00ec05784170b22126c8b584dc81a7157c28180d3143d312e01382e114ba350a103c06911d20b842af802705960b241038245143e03d413e8af91b623934525835691d30b8436e815d083a069a472c9470596091409790b304f923763ea8ba111ba48a436386dd004e107417a81a70356054c6b08679195223944748a4b19d643b246ec7d711ba2be46d8922900d2038c5d08e4d1982038c0c3898f00ca312a46ec7d70faa2e8439187a9004e299446e4c4b8d86176c33486150b56209a0bec0e304fa091c4e58281133a32c40d9813700ce2f3c625817c91bb038c13e824713960a044ce8069196206cc0d8813700ce25b45e78b2f18962d542378a1f02fb24140be8ab91d7631b41e383a511ba297442c8ccd9e72284219bc4a3066e0dda658c27d0502272c84d4ca38d8219ea48bc917123a390240fc81f1a1117b64d68e090bd91a8e07b8e4c85f7117c08087bf106e2ff46038cc915ca03a44ce8fc8833f207c37b806914da40d44c490e900d229bc5369035103e1bdc4c48ca3004e36244128a41135a26c450d819f1a3e1c64663806909c20a3c2798e2f12de1b4c351843705f610341ac840100ba08ea651ca3b1b3d323e6c4893f191327f4639c28f0dbd02de140827b016e13ac3cf83ce98e306c4228822c98cf29bc6694c6194de295c5318a69187b036c619d245218e3812615c457003e3642612cf510e1237325ddc33300da0dda4cdc07f01c605f2406c2b3055a078c4064629924a249c48a806916ee06dc40c85e700fe038c09e817d15722aec6738d771642395c4cd8bbb0b0a240c3e486610cc6187c2c986290d921e1c35e86b70bbe05b48a4861c8c532ddc48a8927124a06dc2f380e3133601a403f813d02fa2ae46648abb1aee2c8472b8bbb0b0a1f244ce8ce71206198c3308ab71242246c4618ead0b32217482386290be6302684a88751c7d18a692d860b15221d4c3148d1697f71af435b85c100b6496c8aa816c8b0b2494493881900d224543618be7050e2edc42585bd0b0a21125f3c6c318c62e846308ef2977729744cdc069122a249c4928b77036e179c03f80e3027a05f455d8e57164235dc40c899b0faa1b0c4258cc1176f1d2449386c300fe249440c891b122a230c306860b0b821adc7d1863902da341401e84bb1e1604b24cdcb77122a249c49281b70bce038c034891b176e266c4618bbb2225266e5bb81b7122a249c49285e700d2330449386c9124a206448a8b710bb6266c7fb8fa2976f01a403f813d02fa2aec72b8b211aee24944938819123624546678e8d13f6381c5db8be711822eec3648b710bb6329a5f3c98b225d2eee03f813d02fa2aec72b8d770ed212ec5558a9d010e36ac8a24bb79236249c3a48d05198212ec4608aab010e36ac87045e790320bd436386d110a621442f38d3519f61cdc4fd8cce8bcf1c343f486c6836f298c0db8925124e29a42f38516836f01a405e8b771242246c4928927122a01fc071821915722aec6d88cc919ce35dc6008a6314d2258c0db83d30dee1be491b87bf0cc620dc3f5895f0fe21fdc70281af19e2219c3bd41b7836e2dde03489250ac605a41708b7714d22ea64928927104a158c48a91131d192dde03489250ac605a453182e082d324944938825122a16c47468b751c9200340b4900f05912dd64a3850100e9) (ReplayFast.packedGroup 6 0x1812439c8290002009c5328a59246e494c8878871a42a484a41fc9ff140920a6013873f239e01a404080bd0a52298c63085170282249c07a818515722adc55d8db119ea332475d8e2b1cae300461f90ad22ea30444b6876b12ce3f741ca83c68ed725a430591171202427239fcc67004d14a639f85190a52009c8fd8a5d10fd14a639f91cd0a3113265358d04859f207416a84c903f615bc643852885230b3c0fd856f206a32e414885288e7f009c5358001239e0b543eb92411a3e255c38fc4cb107e38da382cd05217d1bfe40e81cc823f1f54361920f2096047c84c463b85b61e2c427445589c21e2c22a43bd85062e72138c91b12422172000c027000229ac138434da2520fb2148c1cf235109c6013800111860a4413886c714ca296453791a724a60d342e584b5010a053c29c892720520cd4247857d16f22df46cc8b2111aa062446983bd10e630344894631927e43b441445fba34e494c2e5434d8dba0bc476742718522009c00088c3010609c452c8a6f246e469c92985cb1ae204f455c8ab7157636c467a8d9b1b3238ac72b8b7f187e17ec4b48539045e15f44958e3507e212d438288d3066a0d7c199863109be44b414d82e701c62b645f1885d10e2183454a86ff0ed50a6e537834d053518c690c885e8bf7009c041829104e2000452c8a6f234e494c2e58d711576395c5908d770faa249c92286c310962edc3c545cb9a2617ea148c001004e18c401380010b9612d40428a6514b218ec1488141030a36c45bf857d14de207492992371a0a1bdc7048cb51fd227ec4fe83d91136368c22684891a1118c653784688b9709c400080270b9618c231dd253221e30ca318c7d514b204b230bca590521172e0138a6f00010a4691b90c7234e15c48d48955142a24fa138c02714ca000207dccd71dfa03ec1e540bf81761a6405ac0bf016a0f1a05dc0bb018e0f1a096c78b21dd004e5908e57238a0dd40118608800301a400080130b9604b436382710faa1b7417a88551bf62144399879315d2283c757412d8b9601a400984bb0ed2021401388c3025a36ac10c8da9156e2aec6cc8d771642395c116837920ae1c7c22b8f0b0e12169c5c38b8b0a3636ec8238d00825b172c0138069002612ec3b48085118604b409f8185157635dc5908e5710ea08b41bc837720ae22b454c871f1e161c2487b412d84e20a4467580010faa172c0138069002612ec3b4808511861b0c4ac85cf10320bb4746884b01c639344cc87370f262a7455c8abb0df235dc5908e57148a145c555822b212e37b485083790c16274c0ef8249060e18ec39f812d02620e6c3188aac8b97004c00080270b9629a452887d50dba1a722e5c001004e037413882e10522158c40e85170872164478a851909122dd46a54291804e29440094271804e29a4009c00100d2021401388c304e2004c363861711ce01646259237234e25e481f85cb05ea0a422e5c069029e249c04288c3017a1fec6d491ff1c2217142e5911712d224047208b4d18df19c4713860e8b97310461f8b27154e35fc2e59043106d312e0138a570faa1b7417a8d0691cf00044739237234e46a450a8aca91cf004c92384688027009c138800100d2021446186170872239c5578013043204f406d8ab7157630cc6cc8b21124e172c6418a7491cf185c0138271000201a404288c3017a239c0098219027a36a406d8ab7157633d46198d991642395c61f89270c1e167c306860b222e25a45a6887111e3171472048e780d202f413880270c2e000404288c31752318452b81410ac6469c929818515722adc55d8db119ea3aec6cc8e2b1aee2c8472b8c01187e45d4235859f0c1a182c54c911712d221c42e28cdb1c822b5c5a98b4d03ee139c1c880d90456089c226835f1ea2285475382750781185e000851684e30004138841d0c2e0bd42a9826984d2164230bc0270a4b295c133cceb04ce3c52138c001004e03740348085118609c40718187156e2aec67a8d9b1aee2c8472b8c3f0a4a145c2cf86ef027e445c33689231016185c4b481951bfa18344388e41169a1eee12485430565185e3af802711860214071818719ea30fc88b8abb1cae20f409f8b21156e38ac6cd8ab91992482471c8617215e08547db46ef9a0a0a1c36187d510963d7433bc98921c919b667591a70bf7348c2c2c9fd1a751496013800101ba01a4042827101c6061c67a8c3f1b62300455d8e571642230c05e82f90c163e3c63087fb107a304488b85fb106e1eec5e742718a3200060138a5d004e473413891cd004e0004034808511861494482866d04322aec67a8d771642395c61f858512d119b601382e1050e05046378a7a8a4b4734013800100d20214461852504322ae455d8cf5199235dc5908e57187e11ac2c28969141a23c447e866d05da038c6f4827d0502091c8f691e304421f042e6860a8cdb009c00091cd00d2149410c8abb1cae35dc590858519ea30fc4618969141a2adc55c8cc9010a0a1c41e851501c632c42e3925a8a4b47341a9c02705c2292c40e8bd114ed00060138a5d00010b6656481c880034734013800104e31b7417a8a4b185900068e6866d00d202140138353120a292c675800105da038c7268ab9157633d46648ebb1cae30fc1e383cb21f20c1416c899680030d4c482866d004e47340348085050e04fc0c28ab91576)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c36e82f501e22a247ea40db812a014c053803301aa03d400084dd01b602c4217897b1581036e02980a7012a000491b925301b621c2078c09500a6029c3ea86dd05ea2152053c02714d20254029924700660354034800109ba30f48d380a7085e3c5450a89b115963ea43998f10814f03d43fd8033004e249c0a7809500d202f406a8001010235c455c8ab7157636c467a8ebb1b3636647158d771cae300461f8dfd0c1e3b5434d88370b8a171c3cb80a712ce041c1ca862f07da430c07883c6820f009c45a879701aa00cc04a806919f23f7484e8bab169a271c6ef9124814f1834380876a8067025400084170066029c08340338002025402980d500d203d40138081014e05640718e4d15722adc55d8cf519923aec7158d771cae30fc0be8033117e1da484b88ad107a294488b819b12d224047208f1508de441c14687950f2e3b520cdc417122a258c8228cdf171100ce07a817d027e000404a80a700a60564034802701aa038c7268cf5187e2adc7158d9b157233243ea841709ba19b449192091a6e137c30f85c50b8e066c6b2877d0aa616444248032833703d440580271246035404a8069222e25a44808cdb1756066c2a185490c5a3edc3a1827683371c0c648417d80020254053805302b201a401380d501ea038c7268abb1cae1f5420b86c302fa415c2c9906d033633ac4ac8d2b04cf27f48228ff28337009c528817d814e025402986ee8067035404a8069004e19ec33a8113006630640548c4482b30bb476c40a7804e02540298a5714d2099a029c02714ba0254029802701ea0354363817d0002029c53182f50dba13746168f851581041e36e82f50336041c0448159035105f68f8817c850f335c2d1417d812a0004029842f09ba473436e82f503362b040838ee70112332a029c0d5120a025403480f5004e0204029813d1ae22ae455b8cf519923aec7158c3f14ba05f453d8927116a22a426f828701c6428c1be4287a39a025400091fb004e297426e80e483571d242fc90fd0d3505f68e68053077e0a1a029d1fb004e035404a8069010203d44828001082e33ac531907301c6061c55c8ab7157633d46648ebb1c5635dc61f89cb078e0f2c1808a5d09ba06ac09f82fd12d2137c45a8c45070a014c0548011082a31c418a8b0b16222ca43da817c882b1d7c2fc8bcf0d2e237c67c42fd827e24140718081030e2ae475d83c7071e0f2c66489cb1576395c55b8d9b122a25948a58e6d107a05bc05982fd0ebe1f1c2538cb085fb24645ae8bcf165a168c1d28311049213a48fb41ab812a33ac000841709ba265c2c8411984b23fca06ac0950a2e473420a8119012a1b748cd86c701ea0bf4000842305ea06ac7b480d501ae0f5c33d86790f9e306220ac0950a2e009c07a809500d20bf4449800114ba13745c1851505f247921dfc09500021374361802701ea224c422866e85fb025428b8095004e473450f8a4b140e29740008095098615648e3842300d203d420a89b120c2415417e411f84920ab41098276812b009c535811f00020254920923b246e494c8e791b3242a13c490941a5872a0a5c8bb83c282ef490491d8578812b047c08c8001084a1b1c07a8027077e299452c8a6f234e1b743ea8eaf209a05dc04a81a4877f009c5328a5914de14742a3411f804e29ac01380f50b4e224c09e853914ca29bc08f8469010206147078ab719ea127c2558d991c5630fc14b85fb124e2354457839312622d345d68fdd14f624041df885d0b8a1a5c5e688010c6517ee68285fa88d3009c2d3811f087603d4449800114ca29bc8d38539027a13843c585fb124e11a455b8d9907e20cbc72844f189e2148a2fdc7d5248a430208fc02701ea169c449800114ca494c53791a7023e35142858cc3089a26c43628cfc851b25b45a681b30519169e0008027248229642ba85fa8af348dc86391a724a6344c4aa86f7142a43b22a3c5cb234d11a607a813f0f160004270898f030a1f5c1738065109e408c7e54353972a176211fc749047d03d6234800101ea10bc16e864708d2000407a842f239a0d4a234c0f5004e473c53584688a5326b444e8e8c894f01bc7e943538dba0b7c57f85790112041a07ac001004e14a4414887300d20b8404089ff068203d47268abb19ea35dc72b8c3f06a622fc52e8a510ed2415c2e788ad14f6445c4808cdb1716151c25390a12486169a2a3c027000220a443982e1068201a429489ff01ea393467a8c3f06a622fc5288a5d0b9e29ec48080811576395c3b488ad222e21745498e410c16171c49381411aee2adc6cc8ab919921f2c1a180d886a720a443982e106a61f54382835313fe009c439882905c20a1c493814100d214a4000834101ea393455d8d77156e366455c8ebb199202046e08a0f12ce22d445483c707960e547ee885d0f962c4c21f8547062a0fc40d780ee941f21cc41482e1050e27fc0348529004e00041a080f51c9a2adc6cc8dc106a6249c0a08cf5187e2aec72b8d771c562ae4664808114f620f488b89011e2a11bc3e58b411c8217148f48bcd0c161a5c00187ff0ebe37d21a9c87310520d4a3e5cbeb15da2b54294887300d202044148b4d036209dc140879b0f960984376875f000a434a4ffc87310520004013891381ba297447346e58dca100a473c4170abe13745434873804e29ac439487f8b86) (ReplayFast.packedGroup 6 0x2444b78971063a149c1454091800200ac01680cf0dd2027402a840f132a444418e888280ab16e4000402d881e0c640ed83a907563984233845d10ca220c6c2802d193100ae207896f004f103c4b8831d0d560f5a000c31f021a0b1c000802705ea39da013c02700560c7c08680010656224c0488055004e00ac1ae810d00020c7c163832b131e2adc715814f0faa249c36a861f0d321fac8134091821a0b1c3ea80010daa37dc33a402b821a0004083802b063e0bd41ab402b820e0004086831f06ae163402a835d069a009c22c802b01222304083831f00d2038c54e832f021a0b1c3ea80010daa0efc089834b129e1aa44aa434b99d6147a048c10d058e1f540838001063e0d5c36a8417089225542d5834b0b1619d4822838b01a20242224c107069a0c7c20b845919d601541ae83bf0226112428fcfbb1dc9112618f82c720890efe086810700020b1c3ea87e0869b0434000831f06550bf6036807919ad041e1df802680ab0004086831f00aa0b1c195834d05f9015622c810d058e1f5418f805500d21b1c1ae80010892209c083834a88931164086831f00aa01a4363835d00021124163810d0faa000461042fd821a1f5417e4459858e0c7c28b44498226178c33442c7a3e200aa02ac001021a330402a4095836209da02ac001021a1b5402a84591742204c2ed82c7182a112404a917d12a51126000810d0daa19cc224445980aa000408686d508b231447ae44f1878e0f2c1888d688967091c2348973154911a6124824715011166000810d0daa212a1dfca5100550bf600086d505fa212a1aec02b004e0c7c086800105da1f8a1a6c10d0d8e02c440c434b8002043436a85ab1d5d0c7e0138a6b00550bf6000810d1981081e73186988337105c7f3417d8a3e344a0bbc349069617ba086c02714d200aa078c6711c7d01065c98e410bae234c020804b030a38cc1f6409580021b043638ca30cf216a42d685ab104e02c4078405580021b0431b863901221792015c001004e00ac02a810d00d205dc36a809516e630b417a813d01c605f4314899b15722adc67a8ebb1b3230fc0cd820705fa48dc3ea8fcb18c50bf6307890514f63bfc47c90f911563ec47558408840f043428b8177021a015400086d5185a0bd40cd8027005601a45b98095027a05f44cd8ab71c562ae4664807f0c52038c3c3820711960bf42e0925b0d2e2f343ce88df0c5e1fac4038e351096343c15387a904f10bf600081770f0e1b5402a861317da16ac43289ad0fb5081e0138177021a015400086d5185a0bd45b9802b00d202540be8629033604f44cd8ab71b322ae466480e3040e22dc45584d301ce39045998291100e1ed47c04291827a266c55d8d77156e36646cd807f01c62f347408671092e0fb41998fb11cf21c9484a4207827a266c67a8c3f15762c8455c8cc9156e01fc071846b12d2283447e8de9050206cc8f688e90f82174492d419b821a05dc04a80010f0e1b5402a881910962f9c5d086270bb645f20bec055000205dc36a8c2d0f0e043426e8da3108a26b46318df71c9d05de0008951021a01548e69064821b0154000810d0db2473c3c39241246e05da086c0550002009c086817d14de1b5461682f700aa009c53780010f0e1b543eb884b102a1bdc532923682fb009c02a80010f1a299491b8a6f0daa05de3ea905a82471304239847516cd04360138a6f00aa000401386d50f0e489c02940d5899a0a4202ac0d5248e2e8402a923b05ea000436c8d430e7a1cec3e787d50f0e184c6d18d9f0b563cf207ac0a31a5903c687181650ccd035600080550db2491c91d82f5197901560158027016248ec52b80948067335c269402b81aa05dc019866d17a203540bb800100660d5c3c38ceb0b7a00ac5b980690daa318c40a8df70dee015407880f5020f044c2f18cee81eb035400080330fc103c667584dd082e18fc7a48955063d015606a803300021b546fb8eaf021a00cc06a80010daa318c40a86f70f0e33bc02a8f2e81a71374602403381aa00040bb8b73006600ac07180690f0e1b5401391fb0faa318c3f580d301ea01fc0838f5d027e248c5e685c101e2044c2f1861a81e305dc034802b23f6034c07a807f006603540008b73004e1b543ea8c63020e3d7407187eb01e1041e00080d50daa1f5465e81770f0e19da069c1770a2d00ae0bb800101aa1e1c36a82f5197a2e841ae802b01a503d606a817700021e1c36a84dd082e081c6d18e651df2318a078c13f12463bd474040db965a0e9206ac027239e298c29240a7882e154c2c840338e7e00cc04ac0010655014e40e884a8067009c53286168003009c00080f5012a01a406a80530066029c06d80f1020e048c21782f51fcd048e493814f0ed222fc0408d7123fe2adc55d8cf51b3235dc72b8a45187e183c4568a7b222e240442e8bc9189e3e7c71f89ab096608b422c89d2820f03c404a806901b61da401388bf00a6029c3ea80d5006603d436386c30b9e020409e82ed1ae22adc55d8cf51b3235dc72b8c3f212e415c3058593020e183c4b4890111ea19d47578639024600447cf8e3f10ba173444a834c820f009c04a80690d8e020406d8769117e03d40198d711576395c30585c120ae164c053805301e2173c17688190d861f5406a89150d7e1adc31c816d02261a7a078c0a70066014c04a80f50162)) (q (ReplayFast.packedGroup 6 0x407b8e4d19ea30fc55d8e571572339c75d8081103a132471f8b5508b222d44548965126e14943898325089114960a083fc8993000404080f71c9a2aec6bb924319ea30fc55b8e2b1572332440e844f036248542648277050208b4112884112d209143cd87a90e921d4c0ee8ea90bf20b34407805302721a6c3524523877e0b3c16380270807000407b8a6514b2207420184e105b61e2c09690410f5207f42aa44038002296453284030a3f241c40e851d0a1648548878c550899140e24f84ab12622d3442e8b2f0b8a125c34b4403800203dc7268db116fe15f424f84ab093633d461f8abb1cae2ae46738ebb0102296440e8a6508061c4c224896909023d3428e84c9903a485488785b08903127c255893116aa1166000896904e239f42cb87b30f8a28c43064449926e1dc44ee4403800203dc7268cf5187e2aec72b8ab71c56366455c8ce719920204493814111aa29ec1f888b511520ff45498e3f0686139c27685c70f8609f415086970e92192473443fd80022adc7158ab919ce21743118d8b0cbe198434b87290b6d0efe16382cf075b0b545328a5906f71f6438242cf94d60b1e01382c7059e0eb4367831f06f60b040168db116fe15f424d8d050d9e378a1d6c001059e0b1c01383ad01ee399c55c8abb199235dc1df852b0a7614cc29683fd09360fdc27043fd9a0a20746ce81f1142a1eb21fbc001010203dc9218a7118f632045a781b104ee0a04116879b14610efe0008027075a03dc7338db116fe0b3c16383bf0afa126c1fb82db07f7331c79043f7800203dc7338db116fe15f424d83f707f50f5e0008e671b622dfc8f780811576395c55b8d991572339c49a8dc1075622341eb8b5487f734146ce43f7800203dc7338db116fe15f424f91ef01022aec72b8ab71b322ae4673897913162d8429184e712622d546418a71126a0eac44683d78ea6486c3108bce877f000401383ad01ee399c6d88b7f1576395c55b8d99157233240a082cf058e109c28e896f122a0fbc1f8838f065e0f5c285831b0afa0cec661844d07163b7c04e8f63006a0efc16d878b1b2a41021dfc00107de03dc05484ab007a0efc13b82810f360e0a1dfc3f1035e088441c828a875b0b3c16387d91ece1c7c68f43ab8002050449a8dc107de0fc45a78b4d072a2c5441c8e410686165c74a437f8fb20b544278e971b390b3e1638027059e1b3c160835d06960dee29d91aa86bb0b6c36d434b805a12e4706432b85aa1f6442842cf80020b1c013832b01f20b3c7338ab91992295440e834b0a5614cc296834d05b631d41abc2db0f5234d413e82451d490d3625c83568697000407c8e671b622dfc55d8e57156e366455c8ebb028215f425689d1139e12841a5806b00ee44a41f783e9078e24b44998343121a48b21a5c001115a183430585970b3216542e185c718ba44a4145923d125a2ab41278174859f000419580f9004e050416382d50fb2295440e884f0e920b3c040802d0972389455c8ab7157614ac299852d1d7638ac6bb8e57045608b40ee89470596098c0b8803d06962b440fb85c30e560d3430386950b321894548434b969e06d422b9115000d0b3e1678d1e8657000416380270a3a351407b8e671b622dfc52a881d221e142c226834b08de15f4296832b06af000455d8d77156e38ac55c8cc901ee05040408769212e490c1158e3f169e2b441a686f303ee18843d985c723061a521a6c0010ed22aec72b88ad156e38ac41e872b1172362c42e434b89720cae0fd82db00e90b1e00080270056013c36782c11ece03e448287c91eee0b1c79d8ab919923aec673827d11f219843d18a16863f1e2c77842c78102325c778428b87de0fc48c091f282eb00042cb8595159d009e013810d18ce244c086c001082e05d4015864705c23c5412c810d075905d600088e7056e252c086c6e92031041e2b8881d12aa038a048ccdb16de2b5c62181f7087e1204735402b82ea0002013c027083629940834027805602440138a6b14b229bc2b8810c840b0f2c0edc2590e15044e3c589e4821b000416d878b12ae2afc3758d3502d62082013c0910056009c2ba810d09c219f44b7410d9f6a322c14182db12de1b6c4b8917102c6044c291810d10760dea089c3fb1a3d043627b84f514360b244c98f62812300ac048810794d629645378571103a033c0718955099207c2071cd051b91033e000881d0ae2135c66192151a4a34cc69589d91a6a1bac0294091805602442ba896f129225c452a8d0503e10246000802b19160a0c013802d1b622dfc55d8d77010203e424d896f122a25244b8894b10ce15d452a9019130e132c66184f31a3e490c048812f0afa28947484091880613dc27a8a1b108e0b0a015ca650055018e05d83a4805700ac4b7402d8002020479d402b949e2522013c027005a0374207851d0a16113412c806304b20a0c207831d06361a04899840312aa209c1d483ab0056256a031c38514d6330a016c02d0abe018c2078a1f04b2130c3724063881e1a0418d850307ae133c1fb8384805b2994013402b801e226c1028ed706fe018a013c0010056147406780270dd22a12013c02b081e1474141850b089a096477083a912de1e6401383fd091202746a28f6313d100ae80d8001005600b406786e901220b847c64091800200ac01680cf0dd202747b18283081e) (ReplayFast.packedGroup 6 0x409a3edc4d514d6294453481c30ab60b8440e8cc1109d156e28b85cf01ee3c9c5198ab908db332475d8ce708d913565358a5114d203dc28b80dd082e066c2e78267027e3c542c581db158d12465358a510a2e03745348267131e2ae46738ebb1992173c07b899d08db0b942dc43d58a3a344a1a4c8190d920d221dec2e10d9232ec08b4267882e33ac40c89591a56369413343499b4a33042d685db16e1083e0058516819b0b6c270878b1d46236c6d1802f019a083c24882831c8a11b46ca895c841f0b6c2ad8db707aa13520bcc20f02f1046e20d811b02121a041a4899112e20c741c284d7077a330a000cacd0001006600c800085f70bec00047d79402000202fc05f00011f564a1800082230444000434f869e00021f0c3e100011f3e45180008e1f1c3c00047cb995600023bdc77b00011b8637080008a97152c00047c99cd200023e3c87b00011f1651c80008f7f2afc000456b8ad600022c1c58300011ef67b580008ecb1d9400046a38d460002357c6af00011ede5e3800087770eec0004087810e00023dace7d00011ece67880008f632d8400047ad921e00023d5d07f0001047608e80008f071e0c0004125824a0002005c00b00011e5660980008ee7316c000425584aa00023b5cddd00010a8615080008e87345c00041c18382000239fd21b00010c4e18980008e6726a400047259b160002079c0f300011c7e90f8000843f087c000470b943a0002380c9850001048609080008ddf3a4c00041f583ea0002375ccfb00011ba64c180008dcb270400046dd985e000236dcead00011b665f080008dab2fa400046c792120002100c2010001049e093800087e70fcc00046c59e8e0002361cb9f00011b065d880008d7f3d2c00046ab9e760002354cf0700011a9670b80008d3f3d5c000467d9e02000233dcfa1000119e678680008cef3c1400046759f260002339cfd10001190e3218000825704ac000417982f200022ddc5bb000119be37580008cdb1ba400046698fd20002333cc8d0001198e5ef80008cc33174000465f94fe000232ece910001196e74e80008c9b193400046598cb2000207bc0f7000103e607c80008cab195400046498c920002328c6510001195e32b80008ca71f1400045958b2a0002327c7b70001192e32780008c7f192c00046398ca60002310c621000118de3d980008c671ec4000462f8f560002076c0ed000103ae07580008c4b189400045978b2e0002315c62b0001188e311800081ff03fc00040fd81fa00022ccc599000116862d0800082030404000462d8f7a0002313c7bf0001185e48680008bf723fc00045ef91ee00022f2c8fb0001178e47980008b9f241c00045cd8cb600022dfc65d000116f632f80008b73198c00045b18f9200022d6cca7000116a633080008b4f3434000457f8b7e000211ac9030001026616d82c9059608d40fd80988ab70b6c12c81fb0ab6303c04e8f630595156e213838a89ab109c8998e6d09aa0ea446d4119883625242b88c8b108243344fe89fb02120464226410b8fb20b542ad884f0ee6042a2adc8170215152600086210ffe3a0215ec00103022adc55d8e2b1cae3bac34a426f80022dec5bc8ce7155a38ac90d839b213a1a5a101c5c3100a2f32013c001004e024c0348203057a03dc3df826f14c6393455c8cc91d76339c28b89071e9a198c172cf1507960a04237836884df00040498203057a10c417282b709ba380c3748d8904de24f4526898703e23c1c50242e58002024c218820314a6152215ecb3905c9080e000809300d2009c170834101f2169c483855b1c9a33d461f85a9057a2abc2bf856302d2080a2bfc001155e241c492820392d20b8478a857f04050af6000809305c20d0407c8069004e156c7268ab919ce3aec66485a7120e1f2415e45ab862a2c3457545a980d222fc52885a912d1156e2d380930ab6169c04984dd165603922d3c0930b4e0b1a172c2d305ca3b8a2d4c56302d1169e00080f701260b840348081004e10c432383410f92241479d8ab919923aec67382bd9bd20a0413e83cb1d5a19840d883150f460af458542c788621d9a049c2c714de024a1dfc08108be08b2049c2c7004e0efc0498db118022dfc55d8d771572339c75d8cc914ce296c53685590b4e126c842800101ee1efc140845304fa395c040845f1bd220dc109849f0a8e1e7c2cb8383078e0f0447d8369062a0934585851b1f362dbc09c833d1549169e00080f70f7e332413e82450afa14ac86c857980021efc040845f05fe08ac8c98836812700045338a6d01ee1a8c73384e10125156600084270a93380c4b786e91b11151e00086630c1a181c47d890d1116307a024c45f045a08ac2a38f5103ee01243034547845a08ac7a8872d0c0d0efe1638027077e29b45338527800214ec7cb8edb0dd238bc6d08d1b0a3f132c68f43bf858e0efc28f8a6714b6148e06a8d1e8a3f29b416343bf80020b1c0408a6d14ce296c6a28f3b1b622dfc2be849b1db6346c78889dd1b42208c38986e91c5d0b3e0008b4d161e0f2c1e38395059e18343b2859706290b3e000886d0b1e307c2cc888b0c0d0b1e01382c7059e0efc2918459800214ec07b845909c20b6c3c5812d0f5215540fe8a651a691166000853b0a5a14cc2958a650af6147c22c44c9800202040a0883d0b8a1bcc310869688b3))) (q (q (ReplayFast.packedGroup 6 0x229e2088f7289f71e1c40c86c9109624bc2ed8e091ff60bcc27d4037806e15fa451c787223a36848d28e09145634d4881489d8f1a3222416c82d12a9223626c89e49107142c639487b85f2066a439c78705b620742b890411c1234cc5468e8c852301fc0c38ab71c56249c0a085831b322ae46648291100e2f3c1508249054e091c1d188d490e30abc15a84eb048e0e941e340238b9e1e0c4ce85a90b72134c0738c090c4a1bec5c58d6900461692415cd231a6634d450d46cb8f0e20643648b710bb638248d28953105627ec2d646b18d961ac430d474f83e21d3a435c2e10f0e13743c08ecb0a0e368c7b1844d136e41023b3c4dd1aca145a2d7cd931c5e0bb46a18da112823f2c2d78e4e8643364c7b340c1886203043b3416799ee059c190486190320f4c497884a908f2f64596484585b640ca408cd9320351cbe20d8ec480cf019c55c45658aca19a223bcbb915fa09f21fec88b10d623221bec27d08ee0a020b3c71b02cd01060208a6114be00ac52e806913c6364c06084bb00fe04f480b80f9120a3dec55c8abb19923aec6bb8b210d7e3d34383834906fa0ff4397437d9556161c1be45d7800621142d2407390b6246409f86230b522ee45d781d715fa38ac7be817f0b06208c40880730bae2e440038b5b108b091c150402380460f12414c7150cd1208e48c86230d2d1f5607c87d490431eb419c8660902f0b841a048138162278a11cc9051d76036c1e586bf0d5e21e411c40db920a3aec67386bf078e16f422280bb0c46036a37ac6f50afd203e09f880b0a7a366c7158d6d05661a540f086210c4a363a3f4cd930fd1015e02b8e488ec3364c5424477836225da1fed1d509762aec59087071aee2aac1a48ab71c5636642c183fd08ee38fc5e7876110e919e63c482e71f9a3d921dec31706e102962138da112820c748b6404180820ef433c880f14da29546c988130a72351407c8e03086e02923b7c76f20b1204e3ec8d931ded203e33c83bd14da364c52a832c826b04d409d8dd2900b2c641a247ff88be01fc11647e388de347a3bdc45f04551d561e085e5074919e653583bc8c2b46a460b456b8bf6178c66d43bd808214621a4c8bb23ad09b61c983c68087183c549822d0456077c0f083431c7e0fb40dc81b5072625ca020c04314da0102033cce70b7101060218627077a019c07b8069017a12ec03f8a6904da2d5c0c38ab9156e2aec6d88ce71c5635dc5908c010b0e08b43838837035e1cac1a489151b1236840a08c1110ce25b42b5866100821a5a1a4c3c9137e1e0c33c86170ef509b61de804314d20a72021c3bd00ce03dc1368349096e010c5358d9306ba01fc1e481411cce2ae455b8abb1b6233246cc8e2b1aee2c845bf85870c2a24546d0898d10ce15f429687550c461c9434b872917e11d563838bc91c822b445a69095036227343aa8225177607da30ac34914d64472021c067069212dc13683bd01ee14e453580431c1a399a021cd931b1220643f182f70f122dc437a85db1f461adc2d680d710c2010c0b68615001215fa3f1cd930fc50d2613683bd00ce191c6c983490fd3207466086b88693019c13686471b26405c034807f09760ef407b813d1c063dec55b8abb19ea36647158d7716422aac38383491c5e24546d0860f0b06219c2c38bcf0cc231a466d89f50bca0e545ea458783661d8411643499b26362440c83490b0e1f8e6bd876f1939191e034807f097603dc4608629030e2a7455c8abb19ea0ccc1988335199235dc5908c3f12d217ec2e785e323da390466d822d044a2b543b0875503ee2f3c125863704f10f4613e80e90f063bf423483c0843f188c10f426d877a09b44a4911c84db29ac1de806701ee01a43238ceb097601fc46080dd030e2aec67a8d77164230fc555837907a209b431b8653179e145c3edc5cf060e168c4b4426d877a03dc03380690c8e01fc06e8187157233246738abb1aee33d461f88c109762c841bc8ceb07a2145c25d8aab1182173c4ce83070b5216e44b485a30c4a09b43b08fc887a325641a443bd94a629543ed80b100ce01a41de82e114a2364c80b87e30f520f423f1c0f71cce2adc6cc8dc100fe12ec55d8b210e0e050449a8a471572339c664878320d2143c14088bb03623ec23edca5314a22954323cd9313c60b840e183d19cf62152033c64714da1f6c323806701ee364c52a8a850792399c55c80a50a7214cc296835d103a44746d0886707a21ea481343d19d76332407b828104fa37a40d88b4d088a2c3c5a08aeb062a3c0c3f140a58792399c6d88b7f156e36640a08d930afa12e43c480a51c5e245449d83d107e20cbc65947e39d76332414081b103660c542d283c107221f3a323c7db00ce03044da82b7122a050403484310c8e0b8405e862701ee060c55c8ab71b6233246cc8c011836304478a828104fa42b423781b1179e0e0c5c68b548fb7019c3ed8a6d0fc3364c80c47db80ce106c060864721e60b82033ca6b00ce13562e7851680cf1f6c32986370f521354535806914a229a407b87e1124e399c55c8ab7157633d46648ebb1c5635dc61f8a7b114e22cc4e689cf0a4a2c4c578806705c20d042d9827703622b4a033cce71992050407b87e300e6019c54882470c4a2ab434b8811074239e23f1d097045a08ac55581af03be078414687ad1682087a3f0c6c91032) (ReplayFast.packedGroup 6 0x16c407b808f0082003c03483c9017a0df46028905022a1d621bec0bd0082023c00783c900d216c407b84dd14fa241408acfab157236c46648c01215a306c38740bd8082023c00780690b6203dc53c8d930fd231f480b8e2f166e278c2b08f27120a24546d08ab7158e3dfc51988671b320c0c79285450889023e0478a4d14b61464089808f14b629340208f15017a131c0f840bd811e189c07b8a5b00d202f400785b5052a1fe40a08db3106d023e020800f1b26045419080b1198a023c52781150fb2003c6c98f6500820c8405887e1046f12d403f853d038704fc7074115811e293c0208787022a070c1be8a1509ee47846ce41c3822a023c1d98a4f001e364c02087871a6a070c50c8e030e7a1d046da8853046e186a1bec115011e0ecc527800f1b2601043c3884b10aa440c1be873d12ba226444f8ce10cee186c3c08237846e40ec1c0437d811e293c0078d930082309c7b18e2f016225c210fd1a5184e33b433b41c3811e293c69a87d101ee003c6c980410f0e46946d186770936176c71789711cce14ec7064115801e023c5278d9310fa20440588e0306ba109c76484b51d3d023e0078d9300821e1c03488131c0638bc19082e10d7210c420f891501ee1fac7b18cbb00fe05045e685c10229003e02081c3001e023c28c8d1f0a1a29bc4d8837d13f6087a1bec08f001e146402081c314de1e1c68f89b10fb2286c4c48fcb1a96368a10fc787190a469461388650dee12cc68f408f801e070c02080f7011e087c53787870d9605044938e67156e36c467a8d9916fe30fc1ec85cf08762b1c53d837d09e227f450a8d291b3d13c665a8d35226d0f6636587870a3a45844d88439103a15bc70d8d6320a2238c55e83d9096712242f08d38887314e42be849b1b450df61f8857d065e0d8c24d8e64843f01040e1800f03274194089c04112a1034e4fe9062811f03dc00781c30082023c0698c6701ba21cc2b8881d0f0e12d403f8187157236c475d8b7f0226173c21e83c71dfe15f41c784e90aa211bc0c98955207607c20c9ceb71d19044e3c3882d127e161441740d3811e03dc00781c30082034c53787870d96263c55c8db119ea3aec6738b7f187e0a440c982f7113a0df42e7843d078e43e477f86af071e087c0f88955022628b43c28fca82271e1c0f88955113a24fc0898d12843f126c6ab828f0afa28b427385352416245471f8b4112d2087c073437d8a16290a148ca6f0f0e351c69a8e091a4a34ec6cf4193811e010400781c301a629bc365898f19ea30fc6d88b7f156e38ac6cd8ab91d7604fc3c380f7109e43f47e581930b9e10f477f83cb078e43e4357838f046615f4763849b113a1e140f88955145908ce2e7852f2416218c01941938ee2309a069c08f01ee003c0e1804100d201fc0c38ab9157636c46648d77180202fc31380bd106e257c3f887f70366267460486f2817f1e1c832408f801e070c0478a6f18ce21ec034408f8082003c0e187870f8627f42b3882a80e70f1c1d28d6909e22cb41878dce806704fc76a869b017e25a4311888b10da35a200ec28106d216e2007c1c300822994531878700e6003c1768f5b003a10e428a401d89ba40b2007c07314ca01a411a80f70b62003c00e86291f563dfc55c8cf519923aec6738c3f050223e487c85b912d206cc04784d2803b0104531878714ca070c26e910b12f200741708565217d00760078a6500d216c407b8073046a070c09e8f2714662b1c55c8cc91d76339c63682811bd2272c47c85b9142206cc43c8dda801f299403485b101ee01cc0208a630f0e08d40e180d300fe18a40c38ab9156e33d46648ce71b3230fc2d485b912d222ac45b800f103a0b8464a81410c461884312852509a62bc45c5801d0b4a2d2c15080d904c1003e0208a630f0e070c53280d300e601a4314823501ee01fc0c38cf5187e25a445b88ab0b622ae467385a9001e188c29284d316660a42007ca6500e601a4314823501ee01fc0c38cf5187e25a42d88ab919ce16e42c985a90c3e2adc0208a630f0e070c40c86c91eaa184c8a48e130b82003c92d80110326237c0638032832716c407b807f030e2ae4664813d1c6a15141be407394ca298c03980411ee6070c3c38dff0b1241420b3c7090df608b2039c23301f2299403482350b6216040398fab1efe2ae46648ebb19ce0a0413e83c721f216e43c181b309da030c1d281930b4901ce2c0823314ca01a42d880f90082298c3c382350386137447384172216368c732898f027e01cc4bc8e09065e2ae455d816719923aec63680651bd20a0413e89cb078e28440d984b308d2174450445818466299403485b101f2070c0208a630f0e08d440c86c9192a212c17086690e2e442c7d58ab919923aec673899d13960f1c0ff85a88467070c532804114c61e1c53e8c04838701045258a5714b2070c058886b155e174c28b41c394b2295c02081c301f203dc45341c394b201a40208a4b14ae1e1c3b3807f01ba061c55c8ab7157633d46648ebb19ce366c7158d77187e23042e781c31246202c09f920912d21524311851901ce2ccc45b88ab1c82173c011865312da078c43841c39182173c52c8a4b0082295c3c3876700d201fc0c38ab91d761b2464e81c30b0216342c583c71d42212c0f8838f1312209c11984049183292c62348bb81ee3512459c07f0309)) (q (ReplayFast.packedGroup 6 0x19749058e3f11222c5c3e283450c46354a1bec5990b710ca60ba860c82df05bc078832194da01a20b7c0f100d2001c007830d0106231425b818715722aec6d88cc91d76339c5908e5716fe0de41bb8a6114aa0c840b783490cd60c142be852f0a6a38fc5aa830915320ce43ae875110ba2f3c31b878286130f444bb8653227a09da0b7c00701e201a4186800f0106061c6d88b7f14aa252425b8a610642231455d8b2106ee0cbc1bc8e571bb215f429585350172102c0b7803d065216641848f2b0eee482a194c00701e201a4186800f0106061c6d88b7f14aa25246ec88c5096e2aec5908377065e2adc72b837914c20c842be852b0172102c0b7803d080a0e3c29a813f15723324194845704ee0a0412582470ca62a4461486f30ea2182a194c535241625dc6e9862515510c86034894b0d9e20642be852b1b4a3a3464385ad10961d0469a430d800e106c87a80f114aa01a2138c0f114c201a2089c00f0b2a16645aa913d050a1f5c7c1817e81e303c407c80f71a8a03c453087d481e3001c13381130976003c4628769010203c40c38a9d157635dc5908e5710ea08b411583790eea20e40ef8457068a3d445628b1483af107c67589490b2237fc28885150916121c6798a4111d613fa078c1130976003c4628769010203c40c38a9d157636c46bb8e5716fe425c6888dec81e3044c25d800f0102001c20f8ec5027e05fc55b8abb03ae366c7158d7721ea003c3b490a10102425c09f880b01e2150c7634113800e044c133ca6d0525044e003811302b229546b94113800e35cc0078081000e106c8fc813f02fe2adc6cd880b0f76044a107c2490565044e003841b23f2003c040813f02fe075c55b8d9b1c562aec6bb80f10ed2202c6fe909716aa395c55c8cc9022620f430691070b2a18dc5e74113800e003c040841b23f204fc0bf8db11172272418687b1122a196a078c00f0ed204fc040880b1bfa425c5aa924321422aac7e48bcf1d8e091c31286370b06289c5b640c18b62003c3b48081027e05fc55c8abb1992339c6bb8e57133a1b6c84b88ad1f3e026e5a68e3f1c821b1c047c6230b51001e52e86dd000d01fe16d881d0ada21047468b750e8a1bda003ca6b14ba146452e800701ba003c323820f004d001e52e8519001e01a404081871576395c82b8597117e1da4305876519ea30fc6bb807f0c8e2a7443a8839009648bc1a285e3162a25a400388d911ae2a3a03fc06914ba01fc26a813d0162003c0408769030e2aec6bb90971cae415c2ca8597117e182c67a8c3f156e366c55c8ce712d229a453d8271011e37f4078408f8e522fcc31b879d0b5101fe00780690102061c55d8e5720ae16542cb88bf0ed2182c67a8c3f14ba003c45f8a6914a2124428b86372376099a030c88f1271014e675812f235a2fda020c22703be078c2ec400f8082023c029806102263b6c0078da280cf46a43ee400f8226014c0478041001e46946cf8c271b42262c03389fd13f6113437b8865090e178445240678082014c0078113011e46946d0859a80c3014c047804100c21e04089875a80af0b2402b894680c3019c029808f0082003c060895100fe227463984cd09c200542b49161047229048d489ad13ae286c4b78715086e13cc04d86811da210041ac80610c31026e04780c10082003c029807f113a254400a8239235213348b084e109b2026c194407f8082003c04780530182254424d88a30c4e03dc033845f05fe0c844fe87c300fe3eac55c8abb1b6233246bb8b7f180209f4115857d106e09140ee852b23210c86020808f001e014c451845f00ce2544356862701ee005411c87eb106e301c0eb896f1f56399c20d42399aae24fa00acda1130e46943ef80148327262c6cf41678a3a352c22640c189360104047800f00a6228c31380670d5a1fec4c78db116fe300441b845f113a15f42958cb70c61019e020808f0326014e0478041001e014c0338a670f0e364c1be80c11b46367470489ad125e3d24425871b1f950306020800f00a6019c5338321011e0df409f8d930cf2126c06080f9120a060c55c8abb1b623aec6bb8b7f078e15f42748539196e14d4670841b00fe036c0b3823886fb362427d40c189360104007805300ce299c190808f1b2619e443e88111d9204fc05ec5391c1d019e029808f001e010403480c1079201fc2d7862d0526145416980f9120a061c7ad8ab9157636c420f8ebb19ce35dc600805f0d7e1f2c3b587ff18363092029c08f0082003c07b85b1022602f45338d9306fa368c6ce8e09135a0e04482805307923d244c7859300cd014e6c9856500a50e0643e8f49210e38ba1bec0bd14ce126c020808f0226003c6c9837d108a0e04482828f09ce13842d880f707b22ae46d88cc91d76339c5bf82810d5e1afc2dc857d0e1214d489e43d9817a299c0478113001e364c1be8845131e0f221c0c00f10fa20444c785391c190df62d880bd14ce126c1be890501ee0e0455c8db119923aec6738b7f21620a0413e83cb078e16a42dc857d036206cc43c80c309da237c3d185a5170e2d045948dbf241616cc1d24381817a299c0078d9301ee023c7d581831c06106c0a083c886fb003c07b887d10223b243b0827f0282383c55c8abb18be14b429c853319922c8414081b1036611146dd8aeb170e495c08acce70f9e18942df40bd8226) (ReplayFast.packedGroup 6 0x1c28a85170b62239c07b8069008e003a029c00709ba145428b85b111ce03dc0078069010208d4525805319d605fc50f8ab9005609644d88a0719921d4c24c8cb1007a0822035c517003216c407b8007001e01a4040805302fe2ae4664899d21f6012e6dd8b630979011e15b82c11ae60a5448a88670ee500ae2d880f7001e020455c8abb1992339c6bb899d0b5208b4921822b036207840ef81e30239001e0158a6d0056003c3b1804b008e01dc07c818714be2aec5228e5716422ae4673806b00d2001c46284bb0e0e021c3ba8b5708d61bbc5dd85950e5a3aa40fb80910c5e2b543c182be800f00ac007807714be01ac003802700163b8a03bc09914da00aa025c02b001e02041904047805629b4007802b0ec601ac00380690102026407c810d1f56231455d86ef16ae2a7472b872d008e20e423f90b4805701dc01584b70096035c07c800f118a020c3558ab9157636c475d8b2116fe0d2480087070cd60ddc2be84090a5a17947d8402b8056146403480770976003c3b4812700d6158c170881d01ae03e446280830d562aec6d386ef153a35dc11581dd0e5a386427380748097001c093806b103a01dc06b80f9001e231404189490ae23a3413384b700560c8c16a87d9217e1d246438737005a04643c986ef153a2aec37c8895009635dc5908e57068a08b42cf8765162a2b140e44323805601dc003806b01ae049c13384b701f2003c462808301e21aac3b4811915722aec6d3834b0dde2a742a88cc91aee13ac0258587045609f439682718c6e3aa2133c81d129215c4746806905c2107c0eb8a871fae122c78a412794aa01a4093802b0a31049e03b84bb001e1da409380d701f22314041806b0d562aec6d88da70dde2a746bb804b0662161c850822b22521cb47548e1913da15041288b50824f2954003802b00ee035c07c800f118a020c0358069024e1da425d85191e2a1aac2378ab91576369c3778a9d1aee2c8472b85c50b8e170c2c390a1069237b49178661185227ac1cb85e52105049e4a586cf197605ac35e841f0abe300c74c88ed09f9035e06b80f70646351206bc3231a8a0c8c0938099001e01dc041827104fe36c45bf8ab91992099c03584b701ae15f416d852b06ae321c85f432394c20262138c00701321b3c530826700d62074093807706ba035c195426794aa026212bc2d50efe073c04e8dc682db3d8c60b41278132001c52a89ba8233003c3b484b7118a020c54e818708fe2bd2085cdd91d8903c64a4857100fd035e25d800f0ed22314041806b01ee393454e8abb06620ccc6bb8b211cae425c11590a106f2021c30583170e5a11f204cc517005701ac015407780d6001c007802700ee298452a881d0132002c16a811902160cac0408769097200b43678abb024e35dc11581dd234102660358077001e001c52a881d14c2009c07084270582322c8878d73028235140928e6723462aec04c8d7701021da425c822b1c1e11ec296834c80ef01ac0078027000e0b84163800b068101ae007806b010603c409e807702da035c034416d801e01ac462808301e235c455d8b210cd603e48008e571aee2ae475d8cc9156e04f43b484bb0eca2eec3778aab045a183438391290b2a05b44bb827d02df1954204416d839230945618b850a361764312907080ef03c4007806b010604f403b80d78a72206a054c539027a3a1471682ac80ef03c4035800f010623146b88abb1642400472b8d77156e04f4034876909761d945dd87d50c1a021c3058707155608b41bc859508ae0c5c5858b850a36365c6dd85d90c4a0e7412b8aa880d7001c13380f1027a001c007827101f23c9c55b8abb1b62366472b8b7f015214e4259857d13a2128425689cf01ae184403588ad0c1618342e185c70b2e16642ca87ad22520a2c91e892d227e2aa2035c0f10152003c13880f91e4e36c45bf85390afa12b42508ab71b322ae475d813d00ca01ac03b912907820fa4180832f1959035e078800f04e203e47938db116fe02a429c857d139e12b425089d109662aec72b8ab71b362ae475d8cc90162001c1ec86cf103236240b7860b0c1a17042cc8fa30d6e035c0b6803d0f8244a432a83c682df14e409e800f00d601dc3e089770c6e3a1415680c18e561b62054c0f1001e09c407c8f271576395c6bb8ab919ce2adc0588007027a01a4218816f01021da48fc80c1212e22b47f3858b1e2a144c23780a907a2166462f8e9b0c0e18dc32987c90bca4272054c00f010200f42e381df15420cbc1dc838b070a0c8c05443d1801e020407c8f271576395c55c8ebb199225dc89482a104fa0f1c31b85e50c2e195484e860684e30f441388490896703c429c813d1c4a003a248c3d1000e0b045308d4507b303c400785391cce36c45bf857d139e12b425089d109722aec72b8ab71b32366c09e83d9115a182c30685c30b8e165c2cc8ad9051624b442e43d98a72399c6d88b7f0afa2adc6cd8ab9199204f4007806b00ee1f044bb86371d0a201c36c43d1800e03c405882c1084e01a483980f70182145a1c0c8070de50c36795834282df0bb43dc40f181e201a40b780f904e303dc5308d4482df03c40348a6d01e201a4186800f0106061c52a800704e2231425b8abb16420ddc72b8ab71c5605bc17387d90c2204fc707852f0a6a321c42787eb1f961be46a283490cd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf041b886e11d7101ae02580070076017c557841f05c2255c3678141001e01a4040801301f224d42a482030862060455b8d99148e370455c8ebb0e1636c471f8c4d0de625fc3d8405f800e00ec02f8007009600ec00980f9001e01a404080b1083e01ac762813f101605fc55b8d9b018a1eec0fa40c589ba406405388491ac9012e003803b0026003c0258aaf0ba602be013800b0a31012e01d80070096017e68290648097004c007806901021aac67a8c3f1576395c55b8d9b1572339c2e780f91126012c0ac88c31caa25a4491891d1442288c02f80af0de21e6c3cb82b1056616f40ef81310b321cca057c00f0026173c67a8c3f02b2230c4b48e551576395c55c8ebb01f243e448e8923007601a4007891719b62fac5ca87cd0dda16543af8ca480bf004c007806901021aac55b8d9b1572339c2e780f90f6a16e42d48cdb0b32165414282b3056a03143d189728097003c009806901021aac67a8c3f157635dc55b8d9b15723aec2e780f90096230c77f8e5512d22884511805f0c6e194c87c891d122e03944b6824903d5017e009800f00d202043558cf5187e173c02588c312d2288c48e89231caa2aec72b8ab71b362ae46738cc901f21ed42dc8cdb0b320a14079404b801e224c009806901021aac55c8ebb007603e4003841709ba173c1028f148077004c07c800f00d20204482803b0096035c057845f0c5a0a4c16981d70f72017c0c38ab9157636c475d8ce71aee300435f87cb0b521dec1df88370e561e74612410d9d1a3824497870481cb336c42e8bcf1c7e1d4c43a40df9032350a06bca63015f001c025803b05da3d6c2c480e480ef1ea4333404b949a001c525803b0026241407c800f00d20204025806b01623d9c3678141126a0604101854915722adc55d8ebb1b32395c38586bf1e9a291c5aa8e3f179e14942ca875f0b8a181a035c41f1ee5012e0ac80b1058d00ee009890501f2003c0348081001616c402580d701be061c7bf8ab91576332475d8ce71aee0a0413e83c70d7e16a40d980c509da1e8c01d8293079e09842518aeb0ef62d740f38bda8077004c0058905001e16c407c80690102012c06b80df030e2ae467385b90b2602bc6648281035a3aec1e5830100760f1c2d488df04fa1e8c27680c5048a06cc3858abb1cae2adc715806b05c209842b1881d15d62bc41648bdd02ca01dc340406b802603e4482800b00d2012c06b80df001e02040c38ab91d760f1c2d88ce70b52237c664827d0f4613b4062828103661afc3858abb1cae2adc7158f7f12e63d0c086811900d6128c04c41198c3e1b3c40c8d890c6a2fec5d6410d91be1e8c27680c503fe35a4234909d06722a9206fc007002603e400784dd0eb2009c15b8b3708620a4c6b98941235a212456385910602157423840d7809616c40098069120a03e40078081000e1aac55c8abb19ea332475d8ce718da395c61f90b1050209f41e583c70db616a40d981b1018a13b43d188df01ae2c2c62183150dd2230c508896913f218a425f40d7801e02045d28b6f1b2e18d4454883c8097292c2d8801300d2241407c800f0102012c0c38f7f15722aec6648ebb19ce2c84385827d0d7e0f1c2d480c509da1e8c46f80d7079e09845758bdd17b622c419b40d783ea02c40ff404b9496004c005800f004e0adc058804b1295004e009851680a7003c04083ef07e2234c19a83330e86336a023c00f0b7216a42cc859512da0d541f783f1018e237c5a54013808e014c009800f0856380c3368fae80a7298c0094047949a004e003801305c23e44215851501ee011c003801305c23e3c034800f1c9a33d461f8b77118625a411a85168057178c2fd88c308d63db45dd91ed0ad608b41128ad70ea607da009c51500d2003c023802b043233d461f8abb16422adc6cc8ab919ce332409e80b1010203dc029842b1c061b3c28b85b10db601ac4ce84a3095e2d3404d8b0f11620cd42e2801280d7003c10c8abb1aee020492180f71cae2adc7158ab919ce332409e85b1133a01ac92c8099801e1b6c71f809b00ef22c449984c880d716c40f0833110ea42943a98cb080a7003c0348081000e18a4461896908d617ec11a85e314ea31ec5e48f6d066a12bc06c8b4e8057001c20888a700563b1414e85170097003c034808101ee04fc0bf8ab9199216c46c6804a805701a4023802b095e128c00388a701ee003c0408e4d15722aec67a8cc919ce2c8461f8517001e230c07b85b10db608d44ce85a90b7225a45a68e3f0b32235c587885d11224712015c007114e03dc208800f00d202040158ec5027e05fc55d8d7724860a7428b804b801e03dc0348081027e05fc55c8ce70b621b6c32d8915094900ae00388a7008e01a428b800f0102230c07b8e4d15762c841bb8d77248633d461f8ab919ce16c436d8235005616a42dc896914961d4c2cc889111ae208449c4047800e13742118047102e02c45c1806b0a2a011c40b80530a2e003c034808101ee04f40bf8ab71b32366c55c8ce71992001c2d88019046a26742d4804b03c2151423982ad07d20fc449380de80a7011c211800709ba145403480b11706145c029806b9662380a029c00f010203dc09e817f19ea30fc55b8d9b1572339c66485b1046a00ac2d485b90ea617fc4b487b31f6e08547a74047800e14544738517008e292c0358052808f) (ReplayFast.packedGroup 6 0x1abc35f8ab71c56339c003808d0f1614bc29a920b1c7e2cbc3b681130c220b9c06d859502e61ea4319864921fa41ec3794173878e16a43c180628227004c29a852f009603e40078083030e2ae475d86bf120a0f1c1e58ce70b6202f608983ba803f001c04684e10f16012c48280f9001e05cc01d841b1d8a399409f832f0002060c1808ab9156e0e346648ebb19ce01941e3819b07f216c405e87d704fa1e0c23a801f224611a20b9c007011a1384009804b120a03e401d841b1d8a04fc0008183157236c46648ce716fe15f40cd852f0a6a0d3c1fc408d8026012c48280f9000e003c0408a65005a2ae455b8abb1b623aec6cd8e5716fe023409e85391e9a383c8f78931093e12d4167821b0ebe1d4c15a81730559023604680130096241407c800f005a2ae475d83cb1b622dfc55d8d77156e38ac04084b50d7e1abc183857d0a5e14d49058dbb088a1db45618c4318ca075c06d859503d63d44112822d03be078c15585f30f5a1a520f5c00f0336012c0168ab918da339c664890501f216c44e580dd0f0627e20ebc04b01f2003c009802d15723aec35f8db116fe12d42be85350a5e36ec621852b120a0f2c1838a65033625246368cc9000e1b3c69589e701ba341443040dd800e16c466687d6817b16c44ce801c811b004c532819b1ae5012e05e88bb0095015638f8b548097075c05e808d000e012c24d90848097003c02a80830026061c6d88b7f0096023406e89ba83af003c02a80830026061c6d88b7f009602344dd81c38a72088a05ec0bd02ff299c00940bd82fe03dc05e8007011a43541fc417f811a001c05e8077002601540e184a9093a126c0eb8007017a1e2c007808302fe385455c8ce7199233d404683f91b4616c44ce89990db6026c45883351266171444b41c38026075c29c8055001e020c0e1817e817b004c02a84b5001e020c0bf813f017a075e046804b137505fe025808d0d9e46aa046c01314b6001c046878b0336012c058800702cb47444c881f112e102360b28013046e0156025800f084e05fc0eb800700aa1384025878b03d602344dd41eb8096001c02a84e10f1602c40cd874e83af19b47014055801e02040bf813f0096109c0098055137614e40c28ab71b3225bc0098427122a36841f8831d065e25d41c240558096109c058805512de03dc070800704b6132c3cc40558162003c040817f0096001c213819b132224544b889c510ce0c743fe865b070e1be402a419b949e004a0c0c5b1196105fe02584271f5e059602580b1129626420acca5b0025012e02580f7027300ec6a241338f223a32025c01314de012a054c0130a7204f400788c3131a25a41f783f10bf6178c19a83331c8224ac56a8b4d09da02a2093c91510be15f2025c04b004e00ec003807681af1e2c68984d913163602025c01314de004c007804b0106061c25a8db116fe035c06ec5390af9035e01d80d701ba351208fc00f023316f4072c6850c11037601d801305ee017a06bc03b1a8a009c4ac80070076004c17b80c5818a34d46828e091ff6284c6cf40c5903229da025c01314de009c003804b007601da057c9fb129a206451f916080ef1e2c44140538f163a8c4f285ca809700ec6a280270076004c0078081030e36c45bf8abb1cae2adc6cc8d9b1572332400382f7009617ec2f1896300be014c09e853907e201dc5e4885d162a0cec70783431262077c6de4077802614e409e800f010220e4795833d0ea619543318279042a0ab2035cbdd1c822cb45a683a303c2091c156405f8026001c007866f1a0e1f44682829a8097004c17b80270076003c040818719ea30fc55d8e57156e366c55c8ce71992001c025896900be014c09e85391c1e047c240405f801e0204003866f123e20f403b8d068097004c17b80270076003c04081871b622dfc55b8d9915723aec00388a912ca012c40c8053027a14e419d8e0f093612ac2248987131634144a989bd2081014e1ea804680972adc7158ab919ce001c007866f027e341c26f8076808f20644ac80e280772994009402794b2004e01d8519002603e400780690102012c0298187000e011c01d8ab91d761c2c6d88c01157635dc664802708be189c84a883714e631ec63c8c7f171e25fc3d8805f0bca390445886ef2306370a02fc01301f2003c03480810096014c0c38db1000e011c01d8ab91d761c2c22f8abb1aee42540138c010c4e29cc63d8b8f12fe1ec463c883719ce16a43ce8b5b0e561ca43bd86ef09460dac45892250789011e0298047000e00ec009800f00d202042e780dd0d5633d461f88c3175225a2029c0470076004c057800e808f00ec28c8013001e012c034808105261aac6d88c01157635dc55c8ce71992173c013845f007603e431382f9133a20dc2dc911f0fe216543798c090ab6066a013c03b0a32017c034804b08be004c07c800f0102002c3138027030e2ae455b8abb1b62332475d8ce71b32395c600870b106e289451087ef0ff21fd4035804700a604cc09c83b680d7012c034862708be003c00980f90102061c6d88c01106e1fe43a68a570095017e69e804b800e00ec025805f05c22abc4ab896b0a3201ac2b1881d1a0a3a34704904080d7001c01d805f155e004c07c800f00d20204025841f05c2255c3678141030210c455c8ebb0e162aec590806b095e3bfc18181b10bca)) (q (ReplayFast.packedGroup 6 0x312019c04b0066000407c800f0106061c6d88c0116fe2ae46738cc90026189c3d7899d01d2447c06d857d125612745aa8bcf0e3e1d5c66e40db809603e4019800f0106061c55c8cc90002035c313827d1b62300488f828101d226743d78ebb002614d415388370eae365c3798ac31c7e388c77f85e50251035e025803301f2003c04181871b6230045bf8abb1cae35dc55c8ebb0002004c22f84b5010e08ac11681e30afa14bc15588370cfa0bec327862f0bca1954615896d133e3902062c94923ba2902055c17f000102a60ac8000806700042ba80128033000453780128003001c0008019016203143c580330fb20b9c031cedb0156213a019c0a90066012c07c80191e4e36c45bf8ab91d76332467a80130a7202c40008007045e24ac5388c7b17ae018c5a740a9800e03143c580330096003c07c80191e4e33d461f8db116fe2adc6cc8d9b002614e405880010b9e230c0548a7b024d031600c804b002600cc060c0f91e4e36c45bf81c2806700640588001000e00cc039cedb1a3e132c6a64033809603e400c8f271b622dfc55c8ebb199233d400985390162001c000857d093600cc5388c7b19062f5c03189312109018e1c8899d1e9a09245ac86370bca27c2019c04b01f200647938db116fe004c29c857d093633d461f8abb1cae2ae46738ebb027a02c400385cf08762b1c7a6830108a200cc3c584c108de368c02fc9ad08e100ce07c80130b9e3d341e3800f0102127c91084808033001c00080190f1600cc02f80630fb20b9c308884f21fa01cc76d80ab9f96262489089e080e704fc02580f9001e020c0c38db116fe2aec72b8ab71b362ae475d80130a7a07d46b6857d0566110c12981dd093613b41208f1f078202ac182836b007a374c7588f9480c7012c01980f9001e020c0c38ab71b362ae466480190026018c09f807308861104297899d049218dc15680c1056501ce00380010066017c0318073009603e40078083030e36c45bf8013018a24ac2be849d0a4229c2062c007000200cc02f806300e6012c07c800f0106061c55d8b2115723aec00c80130a6a02f424d8052817b003c04180f9000e29c463d8c7f169e3bfc18185e50c2e4572046c8b11c8101ce09f804b01f2003c0418187156e366c009853d03ea202c107406380be001c00c878b0002018c40c80d7191d018e02f86cf009600cc07c800f0106061c6d88b7f1572332400380190f160004009853d0afa126c4348013009603e40078083030e36c45bf853d0afa12744958abb1cae2adc6cd8ab919ce3aec664844516aa2cb40798137026203ec77e875480bf012c01980f9001e020c0c38cf5187e36c45bf8abb1cae2c8455c8ce71d76332400380190f16000400985cf004e230c4b4805f1dfe0f2c1e390f911b2018c3ed891f023e218c5a9885d0b2a482c711857d04ee12741934063922a217c49c889106ed017e003878b0fb20b9c427805f103100ce00380190f160004270874f004e014a00cc0070002004c025800f010200b455c8abb1b6233d46648ebb1aee2c845bf8c3f003212d42be852b0a5e14f429a801f196e34141fb8edb148216146cf401f802603e400785cf118610f41e3837712d20e3c5584019801e012c009802d1b622dfc55b8d9b15723aec00080f90032007c6b9841b19161cbc29e880b027e15f4159849b0066139c276844d03b60f02019c0130a7a003c025802d156e366c09f880b056635b410d81e303be07846d88b7f23de2aec72b8ab919ce020407c80071262203c2228b5518461714575825504be1bcc31285950e7e231c306401f8032003c0258013005a2aec72b8ab71b362ae46738ebb0102000407c80070b9e0f1c52c8c9b027e007c2bd803309da0e5c15682b303be078c40085a70b7a1a0c10d86068067003c0258013005a2ae475d801f0af612ac24f8019000e000452c8c9b01f2173c1e38ce71262111459681730066200440385b70daa018c2de4033827e012c07c801315723aec2e783c7079633d461f8ab71c56366c01982b3123e24640618072803f004c007804b005a36c45bf8ab91d76020452c80f90b9e0f2c00c8abb1aee001c000857d0a56007c2278457242a08b4691874913bd007e009800f009600b46d88b7f0afa14d42978019000e000467a8c3f15723aec0408a59193603e42e783c707962aec6bb8ab71c56339c9058e3f165e2fbc0b989c70f9a2004310873f04650066007804b002600b46d88b7f1576395c55b8d9b1572332404080f9000e0bdc00c8d730e5e14f46b6880b027e15f48f781e103be078c10d821305663b1c3819107051a198c15e8765152a0c445f285c5118d006600980070002296402f895901890006009804b01f2003c482808d003e04f4793853900022ae455b8db114ca332475d8ce71b322dfc1e3857d0032036c041822f060a0c1c20480bd1e4a24cc30840db8026007c29c804b001e03e47938db116fe15f400c849b120a2ae475d8f4d156e36646cd8ce7027a00041808a65000e02c4046878b098247041fc8da308ea0cec2d889ad056a24542d483890fd6187c34386cf0d6d007e00f804b01f2003c0418187000e066c6d88b7f0026036c2be849b011a2ae46648ce7120a3aec1e583c70d7e12741fc80bd809603e42d8899d0179036e00f804b01f2003c04181870076004c4828ab91d76) (ReplayFast.packedGroup 6 0x264367804f00e5026601d8001000e01dc16a801314ca0dea03bc01f000200ec16a800f0032004c0168db116fe2aec72b8ab71b32020407c80070a7647bc0cd8957004e1b3c03b83d70ebe0eaa00fc03b001e0064009802d19ea30fc55d8b2115723aec0408001013212d40258571003e0332025c013000200ec16a8007149e1f64025884f013b3d8c4c48d1f1b3a122c6cf4099807600040098007001e02640668f6714ca19bc64d4099800e3414013819b0076001c28f874e80ef127c29b857c8077003c00c8013005a36c45bf8abb16422ae475d808101f200040058093096a15f401d822f0a5a14ec02d80bd0b9e3db4204405b920a23e420488b10a1d00ee0098019001e00b46d88b7f0002002c04984b50afa14ac67a8c3f15762c8455c8ebb0102001c00f803b103a2524746884113ce016c68282b880b7004c007802d1b622dfc000800b012612d42be8ab918da339c75d8cc901f224142d886db078e037413e85a9018613a462188df16520e9201dc013001e00640168abb1aee0204000800b012612d49218db116fe15f45908ab71c5614dc2988a251446016c01d80ab0ea602942cf405b8032004c007802d1b622dfc000800b012612d42be852b01022ae475d8abb164233d461f801f00671b3c6624019802600646a28a4f0002001c04c878b05b6006401982571cb644e402a831f001e443c7f48d3902da250402d85ea8033001c04c80e100ee0264000800700320274009800f010603dc0c38db116fe08bc55c8cc900660c7c0a0878b05b614ec74f89351256126c2a48e35070609dc0d680f281c3006404e8013001e020c07b8187157233240008033000e026418f878b05b6293c3eb881d035a038424d80f39b2a461c12140e181ee004c0078083030e2ae466485b104fa091467386db0fae36c45bf822f15762c84000857d0a5614b44a382c903f205c4059809b08ae06ec1bc8371169622c419985ef0ce9026e00786db0282000404d83cf12661e7c0ca40b18c4a335a04cc09d000e00cc0098019001e020c00084b501320b547b386cf028222cc6d88b7f0afa3a7c295804b217e24bc7048da31a9235d46a240998026006425a809d0066001c00780f71c9a2ae455d8db1199235dc5bf80990afa08bc296853b07ed02660098019096a003c04180f71c9a2aec6bb92431b622dfc72b8b21156e38ac55c8c6d19ce332404e8007006600042d88a4f0fae15f41178de90db606c4295852d01322d3471f8d89161e313442083171e72279c1b88a110bde3ec204ec0070066000405882db0f16027489c825700aa3d8c06dc2831a9e251c3408265195d027600380b10f1600cc0b2800f0032020c07b81871572332400380b10f16000416d80331bb216c413e8245033620744a4812d0ae223941648e8d03f207ec0b189ad06b219a4105809d09b24012067caef022a03062cc8595227902c605880c11a89033600082d5000e20744a485710219030600080b10026001c0198a4f103a25242b881328163004c00c84b500660004085800f010603dc7268ab9156e2aec6d88cc91c5635dc5908b7f248615f44dd8a230a6e14c4512803b0ea602940c480ab061606c432e8225050204ec13840ab81ee004c0078e4d15762c8404184b5156e38ac6bb924300761d4c052837700022d3471f8e190de6089431081af1535029600788b1117a17e433086928077004c25a800f010603dc7268abb1aee490c72b80872142425432e8135169900ce00c8033015200ec05240a9800e1e2c00082db001e020c07b81871572332401d8027103a04b482087a906ae07f488784d90aa90296003878b00020b6c00787d90f7d015626c8f3e8067004c00c800f0002001c01980550d460eb202ac013096a003c461808300022aec6d88cf51aee2c845bf8c3f00560ddc2be83e512d100ce09c8013003212d400788c30106000407b8e4d15722aec6d88cc916422dfc1bb8189065e009c2be881d08f200cc337804b10961ea413e828109d6115c2a8404b800e3412019c0010ae225640b58ed1079a102a00cc0010026001c007809300320b6c2708455021200cc18f804b009e0fea025c0010032001c0198013001e024c06689ba8067004c00780010126006400382db08aa13843c5803b00961efa00cc0010026001c007801905820154019804f1a89015600c82c1084e004c00780810002024c0708179024a01540a0827f156e25bc6cc8915014a14ec74f8efb07e101562138013132226ec4b8831d070e293c4e240198026459c009800f0002024c013800702f200ec00c84590805012e00082db000e255c3c5802f1a6a20ec6ca81fd20220b12019c013001e0004049800702350066003840f0002003c08380cf05dd00060098007001e012c07c8001006602c479385391b622dfc05484370156030400c857d1d86126c3368d89033e015476d91db199d0156000800f0066012c00980a9086e03e4761866d0a723c9c6d88b7f125608bc6008ab919ce332431387af133a03a488f8054818300cc0258013018202a601980130162000400380a909c22512054c04b001e03e40198f271b622dfc55b8d9b157233240098539027a02c400080071fde15f45338a6f0936127c0548edb1a3627747888da1131626f406bc66d1c5d02a631391068067001c00c80a90156035c0198edb02fa))) (q (q (ReplayFast.packedGroup 6 0x41754141800234c209fc001084904f6000841282770004217408980020222050c0010141028e00080a2827300040cc41378002392a09ac0011b0d04ce00086d082630004371412980021b32093c0010dcd049600089c2823f0004369411d8002067208dc0011a81044e00082d6813f000404f410d80023552085c0011ab104260008418820f000421941058002068a081c001034d03ee000842881f3000417a40f780020b72079c00112c103c60008d2081c300046d640dd80020b8a06dc00105a1035e0008d2e81ab000417440cd80021082061c00119c502f6000842c8157000421a40a9800217a2052c001083902760008160813700040ae4099800238a2049c0011c01020e0008152810300040a8407780020642033c001020901560008102809f00040c7404b8002068201dc001035100b60008c58804f16543af860c803f01ec0378cd6803300043bc40138ea647fa007c00105ea10a47c8400b986e31046648ce715ca16a443a811c800f000417a8f8e8003003c00380130032002c000801f0cda299c52d8ec3004e10dc86c40278026006452d8a6f001e007c336832c800300640098a671a8a004c025800f010600645378a5b004e007c3368141030a2adc6cc8abb005a36c46008e5715723324005800101ee189c488803b10661fb413e8281009e12a42bd8383119a0fa41b3860c809f0064009804b001e020c52d8027003e05040c28ab9199203dc313828104fa00ec3f68db118022444537866d156e366455d8b21005a2dfc7158ce7001600042be852d2392000c31283e10b7e115c1b8837907ca17d434b403b801e006400f80130096020c52d8027028206146d88c010c4e299c0058007106e1d2401d84e718e500ee009804b009e12a400c800f0106296c013801f0282061455c8cc901ee189c1408db1180220dc3ab803a809f0064009804b001e020c52d8027003e05040c28db116fe15f400c800f0026012c0418a5b004e007c0a081851b62300431388370eae244407b8abb16422adc7158ab919920a04027845706e20de41f280a4809f0064009804b001e020c52d8027003e05040c28ab9199203dc31382810a5a00ee537866d156e3664016800b00022d5489e8aef0b320452016d1d51319007e0058007206a00640098a5b0016299c0cf8a6f0002001c647888d221d002e00c8013000e003c00f803b00ce00b46d88b7f009e002c02a84b5086e29bc2be8ec31db619b46c48e7280ab003c033802d156e38ac55c8ce701f200ec00c845f010201dc327862f106201540a082bd0e4a170c2e3909d0c2e1cfc47787ac80ab00640098a6f003e0004412805480ef002c00c845f001e004c033802d1b6230040278abb1cae2adc6cc8ab919ce03e401d80810002001c41b8a6f0fd6151c02a89110f0605043f68175126620e429383f080ab001c005801f001e004c033802d1b62013c76d8b7f007600046c487131ce627dc4ee400b801e004c033802d1b6230045bf8abb1aee2ae466480f9003200040058627012609f425a805480cf013c6a28013009612d400c8001001e03dc31386a315722aec6d88cc91aee2dfc600827d00ab15f4122852b0af1012e009801f0032003c53785588077007c00c800f0002001c2b8804f0076319c4a48edb1d1a035c412403b801e020400c8013007600b455d8d77009612d43bd81dd1b62300407c801f000215c422f82ff0c4e20dc3f588e4809f004c53380188097004c2ba80188077007c013c0190002319c4dd401f82b200660008007003e0b6c3c5804b003204b406a892f03fa01548879013089900660258001003e001c013831f001e00ec0418013003203e4027853b04fe050449a8ab9156e2aec10185491d7636647158e57062637044c68d0307de0fc4795839507263bf458d87d90c761fac7b18e8103821be40e78dd50f5a219c00885ba809f001c000804b003e1e2c027863b03360272027c0070002012c7b3801f0f160b6c41d892f03fa015406d404b801e00ec0418007003e1e2c00082db003203e43558ab91992012c40e812d0f520a040d6804f20820d5c8408d94809f004c00c800f0076020c3558db116fe013c11780f9157233240038001003e012c09687a904fa339c75d8027063e241435f8f4d211e026a027c01901f2003c01d80830d562ae466480070002007c025812d0f5209f46368ce71d76009c18f8571129203c4420890513ce0f1c2dc8a1109da1654374884702e5012e0098019001e00ec04186ab1b622dfc55b8d991576000400f8007004e0c7c07c804b0a7605046e08935067624ac10185491c6a340c8948e3f0dc206f4379404b803e000401d80070032066c1ae800f01061aac55c8cc905b603e402587a9107634d414081fd035a23946b584d90505012e00f8001000e066c31d8f63198e007c0008007033618ec7b18989107e0a3a013c007003e1e2c00082db001e009c09688450cde012c3e9892f03fa207c70480550d42019a025c03b003e02a201dc007003e1e2c00082db0032004c007809309c2002c017803b103a04b40e68d95125d00ee00c8013001e0004049800b000e007c270878b03360dfa00fc0190002001c01d82d5003e013c025837b002612d4007802d1b622dfc55d8b2115723aec04080f9120a3d34117805a809f007c01d80010026001c00780771ece) (ReplayFast.packedGroup 6 0x20c07c8093014e02341558054814f011409d8fe68107011402a8093011a01a43b480f919d602940538591118a021428c85171e2a144c080803b08de122c243812f010634640098fb909fe33cc4aa85cf10ce25a46d38c371872332475d8ce71cae0f1c14d81c1915a0812046c04501f202343e88cc11f96214a09ac0450ac6207407c80690332133c26184f509ee42dc09a416b808a158c0bc809b0596117424489b2827301142b1881d01f21a74429870d0cd21bdc39c87370be235d202bc0571ac5024e52e81d6811b03e47ed4055808a03e440c813310a2214c04687d91a6a1ce404981a700aa3622049c0450ac6056427c807480ab0114046827f01f204cc40c885310a234d439a811b00aa1c8c0348085118a1f6425d87a9012636ac28b85cf0202369c4b486731466002e2ca800a811b01140998a5d0156378202ac0450e1a015409d86691fcd01160468045122a2884511816b14aa2964527812703fe338408180bd020e24d40ad8139030609c20b5c08d008a05ac16d893505c505ae16a808d94b6294c5268a5705260682022c08d05ae0b7410f8a59149e049c0ff853d10160b84022816b02ba1e2c0ca8eb310a61ea43ec8d35020208dc24d857d03822dec0328cc90f4a08ea11bc73d0f1605746b585090575070610f8a4f05ae29640ff808d05ba14f440582e1008a05ac0ae81950fb21ea408081270206053c7ec824b1a6a1c8c63781f50afa2dec5bc8b7d1d7636647158b21051a291c68183f1062642ec77e8335117a07020b5c127020607fc0c181510fb234140b54183896a04042be8b7b16f22df475d8d9b16420b7c14682bc808b087c52c8127149e0b5c3c3804502ba06540c188530e7634d2022c2e1043e293c16b8a5903fe02340938103029e0b7406b880b18de040429e84b50afa2dec5bc8cc91d76366c6cc8e2b046e083c38182b5148e0fc477e81e3066a0f2c88386170ca60112170c21f14b2049c0d4421f85ba0b5c04680f905c60b8410f80ab024e068406582ab8322145a10fc2e105ae0b8c03482dd011a0b9c2e7821f010a230c4b48c3718820aac61c421f85ae0b8407c8787026232f44298d350e7a087a173c2e10a2d0b8e14c82e19496075a16ec2dd14b2063a16ec2d7027613740cc82dd149625ec28b42dd827608ca16bca5505ab29440eb408d85aa0b5c16e82db14b2293c0ad82710066006412a8101096a14ec2be8b7b16f22df475d8d9b1aee2c841468139010a490c16f82bd1012200c5e7896d0b3a22f404642bd810a08dc10782bd22810b7e0d786e084b3021425a81e110ea11ac4c682250ea622c40a18149035e1cca09cd1f90f0e096409c86b085bb0b540998a5114aa073a16bc2d505ae0b6c52c810723f10b6e16a816514960a0a16bca5104a50b5652d8a5702c90b4e72c82b885a30e441ca83931f62185c37242cf87860f042f282c78c2e044466d42c5917a22c41b3907707d50b062fa85bc857f1a6c34981470c46397215ec8bd1162397215cc5c30e96182a15bcad716a60122159c0f701f63e42155cebb19ce2c9c72b883d08d6167c0138519053b04047a68a9f053718dc31085a8853302942a9826981f209a2130c3c107220e4c1304295823e3312146c3950bca0f1a142c13302ba1e2c64e428381f204cc51b427f81f2096213cc1471ba509ce092810284e30574093900284db185c183886f0b2e2f2a133c8570c2e1022081c0cd1c05023e2f1808e8077040c01d80ad0d81096e84a8a8b040d09660988cc1193907ae0f58b5483ff049c0ff4257836600fa12ac1530266255a129c107023e380a11bc143214d08ce0938e028447053c3b48e110b8e07d41118b0516062f047378d770b061d942c38e2084470acc33886631f92183410cce6f15c1083e0a49204841700141ff40458cc225b45c98044841300741e5420782024962102c101220e0a343298e41179e0e645aa420381fe0c520dec625037907fe0a9895682f7078c2e181f5169a2d54720801f0c461a4c5de8bc519922b945848227056a0ac40d7827302f6052c3e041f78b861d4c0f1873083eb18948548145040d07ae00f8fc915c239bc253876519ad070e3118cf8814f042407c81c31aae029a0b9c1730b7216a459685950c422d720e1c0f90b22130c78a41619872395c2534039920a3aec67386bf23ea05ca017c0a3021204c424d802f097200047aa838b071a22040bb80390de900be084813102ba1e240b0802f0385076e2cb83070e0106460348059032202b47b486c10205075e09381cf8156380a0e6c0ed04d9070e09880a3007506f60a28698830f0524705415b82a204de0998f60818f0f1c2d480c71ad1015606a813b030e015409b810b02b600ea0d4c0bd1c0503d692d824719ad000600080f4834f00042f34155800205520d1c00108c10686000884c833f000435940978002025a0cec0012015043e000810e8337000431e408b8002022a0ccc0011581065600089b880b3000402c419180021ef20c7c0011b89009600080248313000414c40cb8002032a0c3c00118ed06160009088830700047de417f800221da0bec001076105e60008a8282e30004268416d80021b5a0b5c00117e90596000918a82c7000475f416180023f0a0afc0011ee1056e000815a82bb000417841598002057a0abc00102ad054e00082de82a3)) (q (ReplayFast.packedGroup 6 0x22a408085cf016a15f429a81d319923aec67383cb078e024c0018005048e05141cd80fb178a017a049c0931ad22b843118bc10b7a05c41b4827683a722d445481010b9e2b745de817101f62ee40e98003000a0514312805f0582208a0e9c1710a6a040404983c7167a2bec13b81b1035e482c5aa8dd302961eaa07dc10115fa2cfc13b83cb036206bc862920a816b04045bd8b7d1d76339c6bb83c70126091c05d80b504dd024e6b48623012616f202ac1010b9e064407d8969186e310461a8cc91d76339c6d78e2b04fa05cc02a857c83230404297899d212215f207dc8b5115204042e781d315ba2dec2be853501f638fc0d8820702f62be45da819083a73aec6738783018d00be022800b0396126c01781d300a500be022800b000e00bc36541d3808a001c24f800b039600b40e98819026602744ac86bd0c3e07640fac7a91a0a03c20ecc1010b9e16a45dc8ce715fa2cfc61b90b1133a0f2c2c7896883a7001c2bd800b039600b408085cf021618dc32981d312d230dc6208c3919923aec5848e57078e075c124839701ea09da0ebc49f095624c45aa86f3100e20f40fa801e83a70114003800b039600b408586530c6e15ec45488b5017a073e2738d050f8502f624f84ab12621bcc3a980bc8217127c08085cf021625a461b8cc91d76339c4ce82088217127c25581010b9e22a445a80fb162624c4124899d1c3a2be418a8bb506f903ee022810118ae21744d2878317722ecc57e817d220d00b619280fb021200b4085838c8397299400341c384f60a7c11241c1800a03ac33a4191916a22a40c88601003e070c2e641919f921d4c33380eb24863f2433085ff0b9905f640381f682f700140758281194219d20b8c2a70546197a09ac0450efa484a07dc04506360c7418c80f312aa0d1a07ac21316c902f6403817a812718042ff8fc880ab0a8c26f400b808a001c07d80f50016024c25b88c5026a054c40e8055024e02f4066835d152e0cac7ef8853010a1c8c39c8737020205fc295857d16f62df46d78ebb1aee2c84522826d051a05f49218bbb0e0e024209ac04501ea024c4628007096e002c07d8055024e02f406681170a721da4042813502a21f6442882890fd6206437c814f1c2217140b84135810a14e409a40f5801600e40a980fb001600e40a8800701be12e4049805504e602f429c857d16f62de46648ebb1b3203d40a78d03131a183c1f783f107260b4477e844f0362081c22d87a912f23f3a07ac045079100e6022803903a603d200bcfc9002e335c18a81df1215060e02286ff0396055a0bfc04511b905f625b87691bd505c62be8b7916fa38ac59083490cbd04d608081830afa2dec5bc8b7d1b5e3aec6cc8d7705be09b411582a91e49045e022817f0fa23f2c0b840fb80aa08ca07ac1311fb5037e022815d02621e240ec817c817f0ea4321409380aa063a041c4df179d01d632c86550cc609f202fc58309be42743d6869680ab29ac003403b808a20740a9894704ca35d201cc131022d003e022840514820e9c501400b94c2001e022806901f2002c0038283053202fc0538085001e03ec05588c30b9e25a461b8c4118723aec6738b271cae11ac01380390b3e20f440e829d0fb238da01cc069010a053c02c810100263bfc14e400f808a3fac1344007808a002c07c8069000e003c40e8139026a24140b58127026604c404288c312d230dc6208c391d76339c5938e5708d6167c41e8027053a38dc6ff8843098e4142003c069000e049c0998131007203ec052813b00b216c401d4039808a001c0938235026204cc00580f900d23d6c01c85b10202015404288c312d200ec61b8c3919923aec6738e57133a20f40b94055808a03e400580391eb6040403485b1000e049c11a8131026613740cc852b19d615742ab8e07029e119c2318a3300be25a41008c37188230d46648ebb19ce2a9c715834f0502272c07488f90b720fc426f8d0f067e05d2003c00b01f201a468387a900aa001c07d80ab014a04ec01d80591ec100ee04288c3120a25a46208b270b3e11ac61b8cc9187230d408082df146640f413e910716aa172407a4007808a015400580f900ea001c01c819101bd00e60228c0b1ede1902003c04500aa01a403a8085001603e47ad8d070f5233ac00381cf0b222414080803b11862a8c097809d12d2004c2738c37188200e46648b27066e32c203ac045001613740cc8e0708ce020c6828074810703e46a1405f808a017c6c14055808a002c07c8d070f0e214c7e587170e2a015203ac0450aae28ec9284055808a1e1c7988e4e8017024c28c804501f2002c40e816b0126029c046812700d2020c04288c500aa12ec03a80fb0202173c53d8c41164e3db4235903c80eb01142b1881d01f22a1c78a8507091201d2046c0450ac6207407c869d0656214c69a87390e6e2372041c1310119002e07c8093014e01540058127026201a40428769117e12ec28c85171e2a04042e78da708de25a479b8c37188230e46648ebb19ce2b9472b83c705362aac0e0400b839e01a402a808300b2024c04680f9014e23140a7808500261da425d800b0f5218dc32988510de62f3c3f58e110446171429f856b18123f1453d400b810603e404980a7011a2314034876900aa016425d8dab029e021400981d701f604042e78da7146619cc0058a7a83af) (ReplayFast.packedGroup 6 0x299400580bb00863524242816709c628bc0c94043808a010a05dc00b1a09024e003800314ca002c0238d4900bd01d64b491630d4901ce5bd8b7d1992395c03a860880bf0114682805f1f9626243b88d9e80bf0114682816713f6017c0228e8d1b3e261c4c5898910ca113437b889b09121d1a02fc0451a51011e00580451a0a010e28586de8007000c0c7402f83960dea00bca910b8a2172001c0070006002c532802f008a20740a98cc313fa15a409a8016805f002c001800714ca3534022881d02a638246829040802f34cc82040038006063a009c15108c9000e005801702a2004c0018136802701140a884e1008d000e00b8007000614e40178a650fb2054401c8013029e173c2be8b7b16f22df45bf8ebb1b3238ac6bb8c3b039a0a5c2c1896919f222a445a81ab003e010c42e4013808a005c0a8800b0936004c023c78b021a408c7e587a0802700bc00b8151000e000c53280390a7212ac24f80471d76053c2e781cd00260e4430783c707862d246cc80ff178630d44b488a9116a0c545858b6f0a36171c41140138b9e14e4255849f008e3aec0e6814f12622d345aa8b0f003e017c7ee8a7b002630d461c8e2b1cae160c01386f280bf173c42c81a504060a32023c14f0b9e2d0c61b860f052e474c4b4402f802e459c0034017808a002c00b87870262067c01786cb105203c2017c00b002e011c08080070b9e000c29c814f00e6299400e849b0afa2dec5bc8b7f1d76366461d83cb07e23ecc4b4401d808a04c43c387811b463f2c7048e7e802f01140238101000e173c00185390016299400e857d16f62de45be8b7f1d76339c7158d771876073414683cb1e9a25a467c88a9116a2dbc585802f050a068c3a48016805f053c26f86670ca61eaa00ec007008e000c2e78a65020214e4005802f050a127c00e824907223d3402f8b35167a3aec0a181491b322bec61b83eb04ee25a40d788a921850076003800b008e000c2e78a65005e0a1424f84ab020214e44988b55169a2eb400e81430292335c2cc809319923aec67390b1051a16f431b863481272c5c2e78b43186e25a44548fdd0686153200ec0450016001c02380030b9e2994017828512622fe424f84ab169a2d54080853900e63f744b48c37188230e46648ebb19ce2b945848e57039a0f2c00f801d004e18dc379880d0ea6078c90e402f8936001c02380030b9e299408085390016053c02f802f02ba1e2c0868243048206b40ee809319923aec14083cb0f52114487e812281270114005878b02ba001c580836f0fd647048204073852e45dc146402f8b9e053c02f810b0c6e194c017405f82023d348bb860e805f14e40178a7b20f2075a023c0450016072c02387870fc9011e0058003000e072c035804700bd01ae022807280bf009429c814f00be17ec2f1806b088611042be8b7b16f2332405d8e2b017a32fa035c05f004a053c29c857d16f62de45be8cc91b3636647158d7707de0fc42c184df00d6171419e86970c9618e4824406b8bc617ec2b5806b17922f3c21f8b150ebe082c1a1405f829e009429c805f08861104124857d16f22df45bf8d9b1b3238ac6bb8c3b055a0fbc2c184df12d2077c20a88a921420a2a02fc53900be35f453d40899b5e15f202fc0250126339c29c857d116a053c5bc8b7d1b3238ac6bb83ef0b06137c20a820b214202248fe805f0ca61e52044c14f0111024e29c8b7b0af9022641183a10bfa3f22023c0450396002c02380739a0a068a023c0070016009424f84ab0006072c03985fb0bc6011c5a68fdd0111011e0a7849f095614e41248047199202ec2e280bd0d2e2f145df8b09154e395c33882ad07e234044038801012502f63258639133902ee022814f19b639046248c5312fe269405d8bc5177e2f04584817d0f62417c33840bb99b6160c26f87ab02ea1d7c3298196808f053c5808b4317362ef402382ad07e234042c184df0127077c10b85a71e550226022814f004a12ac29c893118d6313442e89f312fe171404480930c6e194c325920103ad024e255849f169a2cbc5aa814f0a72024c5e28bbf17822a9c72b87b107de075c24b880122b5024e2c184df0d2e2f3c31f875f032d02265a18bbd0a060fba039c003029e001c0058025093e12ac29c807314f630dc6208c35187233245848aa71c56395c1f8858309be02240eb86f30492340454982ad03be085c2d3830c81131d7c32981b3094e1d948954073808a000c003800b004a072c0e7802e808f2c045a182ad07de03640ef839f22c900be45a88a9029e127c255853912622d3442e8b170c4600bc67380470c6e194c05e4047916a22a4498885d0c4612ac24f8b55029e14e404785cd01fa03ac2ca8cd70f5602f45e288011612083a017cb43177a0fc426d86968007011400581cb00e6011400581cb005e000c2708052805f011400581cb000e1e1c3e1856713fa0a446918a1a80070114017800b039600b408080070b9e04240018047023614ac68985670afa262c26b8b7b16fe3aec61d83cb12d20c046c1838d011217b2001c5cf00aa18dc329800312d230dc6208c351d76339c6d78e2b0afa02d407d8093054e0a8c2e2869a816b04041e384e907962164187873f241602ec467409382e203ea001c1010b9e22a445a80030886110429782490afa2dec75d8ad3078e48945854003916a)))) (q (q (q (ReplayFast.packedGroup 6 0x199c5dc8afd24b248ac13e402b81d630a4304864d02ea200434a4001805e0004035400b8202173c2d48bb917662bf46d78e57050215f41108965043a182a000c02f0006249c48c891f053200b42e7810100561ea431b8653000225940198cc91d76339c1e3800b0a5e02d44318d692416091c04a400b8202002c5bc8b7d1b36395c01c807b00de11a413b82110d2100e641e81750231002e080857d23de127c005807b00de08748c4400b8202002c49883810071002e0808249072e09dc11080f52406002a01cc045093e24c401c8c570de62e644d287530e2100ce0228003124e246448f802f053200b401587a90002259432986370202173c48a8b9b006614ac297853501c61fac01c807b00de00ec2cb80430ea621fa021cbcf0f5a2d5439f830f17722cfc1e5403b808a247c48c85a310c642745e78c530ea6078c4d28b68807320f45e7817519b62d54304830f0d0a0f2c7bc873e80672dec580857d23de127c019807b00de085c4bb869080672e6c580883d00162f3c0ba821b16aa1824124868d056100060228003124e042448a8787026200043b787c302ee159c2798404805701140178003124e0a6401681010b9e00ac3c381310002028c0cf82910b261dbc380817706020612015c045000625940178927053200b42e7891f123224540198b0116f62e6c01d852b0af614bc29a80e300721fac37686f1005620f201dc57d23de127c01c875303c6201c3b284a712ee0ac201cc101220e328433340338202173c6648ebb19ce26743da80c6805f01140018915005e29940d3402f808a000c48a8927005e299407c8ceb014a164455184f709e628b2017c0450006249c5328ceb09ba0662015c06f00f62b745808033152200ac0174033848e05140bd8211055d00be4b98ebd03d500ae3a986f280271edc2538597050d002e41e832880070114005801302a6000c09380079a0a40ca001c0130016001c0018a6504a9000e022801302a6002c015812d0006060c3ec892f1b2a07f470484d9221e00ea001c0450006001c005802b004a173c009878b108a04c44618969186e339c09687a9103a054c0808a6520821c8c0fe80750cce342401e88850bd500ae022801302a6002c0178003000e12d400981530016299401c88c3010a00ac2e7810112d23cdc2478c37188230e475d8ce715ca2c9c72b83c70536490c1bb883d09d211e44be402b8006004c0a9800714ca00e4019802b008a002c009881d02a602ec82080070a5632d402389fd00bd00ae04284b5091e15f45be8d77164200aa019c0450026054c01c881d0006001c2b8809b027a011c1648d4904d602b4033804a802701140058043024e018c40c801302ba3e9a009c045000e002c0218063006614e440c81270352004c0808003096a15f45bd8b7916fa332475d8d991aee2c8472b828d00e61b2c12c8d0510961ea469a8723220d01ce08084b50a7215f45bd8ebb051a2de46cc8cc916fa24142d889cb16361afc7a686af213e0a041838b4b03663c944b981490302335c3728cdb13422aca031c0450016010c09381a9000e004c080800300c605743c58195022e214c3d489050fd620547e586f90e2e1c640398539029e3f641238083093615f45bd8b7919923aec6cc82810d5e1afc6818e46810701144f089b115c501ce0228043024e0cb2031c0450016010c09381a9000e004c0808003096a018c4518103010a14e40a7857d16f62de45be8ebb1b322c8416f828d017a183c45e850e8027011400940638352241425a85b102023dfc0818539029e15f45bd8b7919923664103827d1a0626344bb4043808a002c021815d0f16018c40c813310a5018e022800b00861e2c0ae807303961f6403140738016010c01285cf0006001c0808a6501be230c4b48c371882332475d8ce7154e1abc87c80bd00e61ea469a899d0e4605ca039c045000e000c0058043004a173c53280df118625a46208aa7020230dc75d90f90d5e02f4673829b1dfe30d47158daf19921e2c0ae884f1f961be44c48d9d09360a3c2be84e70a6a0c245aa814b0105010e0228003000e002c021815b00e6173c53286cb091e14ac29c895907a6341469a80f080e7011402181331032000c003800b14ca1b2c0578d0501e234d439180bf01ae14e404288c3096a15f45be8b211eda2eec2b5835300e5035e022800b1a0a03c469a8e09015e04cc40c80030236256468a80a900aa342c2238358817f021446184b512d231045938377065e015429c848e80ab011409e809d12b2101c05f86bc8087000c00384b5001601540a880430b9e29943ec80d7118602144b48c41186a30e45728b27154e38ac72b859f06f20ddc013883d060e0c1441080bd1a0a43f40de86930b8e30a46e982d901dd02f629c900880ab001c53280430b9e02ec02a804500163f2c4c48003000e02f46cf89b12075015602280bb000e000c0218a650016036429c805502620a4442540558a7214d429781010b9e299425a88c3010a3cdc02a89690c6e194c61c897d1cae20f206cc0450176001c00184b5008604042e78a650016123c2be813116f62de44258ebb1b320a4435790f9201102f602280070006002c00e8d9d13ca123c29c85ca8127366471583f10d2e18945a54043808a024c0038a65001602f46828a3d146a28ec2cd8042817b011404980070006) (ReplayFast.packedGroup 6 0x30ec737859f12d2021c305860d1242411c5a98b951ea2010201ec3f3000100ee00080391186021422f80031b52173c41b911f0fe200ec33985950f661bcc4b48c4115ca2c9c553859f184a38fc11382a90c1d00ee00080391186021400e845f000636a42e780ed01fe00ec4b4891b0f6618343db8ba30c6a2c9c5538ba70b3e11145ed853f0722061a01dc001000603fc076808508be310461c8ae5164e395c2cf80270c1a30944b9822680730004461808508be000c6d4801f0b9e189c0808da7036e19cc51989690b2a2d5461f8d7f106e447c882401d803e007402c40338002011400980851186000c00f85cf08be02940af86270202298c3398597003a02744ac8ee5005e1fac41b8bfd1802339c61d8e6f0b5225a430588d700c100be022848d1e29007600080030202189c2e7845f0ff61b0c41b40138002007c00185cf08be04ec00586270202298c0098097014648d43fd9045106e053c4938bfd1802339c5e08c3b0b72023c34d83fd12d1004e0008a630006007c09d800b0202189c2e78013003a28cc017846d17f900be000801f14c6004c00e813b0016189c22f8837223e00cc01780010fe2000c08086270b9e117c01d8bb900722bf42cb80e9076e01bc339403b80021fc408086270b9e16e42d485950f663bbc4b4903701d100e60008bb919ce2bf461b90ad1da625a2017c001003e298c009801d005e000a019c001003e04ec005845f0c4e20dc3f8911f14c6004c00e80030202173c454802f1fba05d44b685b90df206cc5d986f716be25e460e402f8276002c016c0010202189c1468b35167a366457d827d054e0a9414b401d808a04ec04e8959208a3b92009c01f0276002c00086270006173c080845f0ff620dc5fe8ce70b7233244ce8ebb14c6007c1724003800201140018013003a0a4c00c89bb096a1fec6a280010a72117c313802b906e0224603401d803e0072009c013003b000c28b4013800229b4009801f04a5004e0018d4500021fec00e814f027e14e422f8627106e301c6008b09178239bc1078fef0e4a007c54280130249007e5378000803b00040018a6d0059004e4b7800f8002011422f89151b42160c34d81bd10ce169c2e28cdb183e007c306400b808a03547ad400594c60002001c00103a2299c000c001024e47540014001800a000c0058927000201a4099815d0d15002e02280050002000c48a85710016003c03f400b808a0004002881d02ba15c404d82c90c2a353c13182650efe050422e81d4800b00040ae806900060014493813311a10016000806914d60014000800f2242002a007c00114ca01a2003c6490d290016000806914d60004034815d000a04c44684005808a001c000878b000a01a408085cf02ba000c48a88c314ca045c1428919123e002c24d84d9051e133468989fd148226b42798a2d00ee0474206832f06b200e401e805d19923aec11d86af078e06b42348276801701140008052800f0114000806909c22994029400580020094535806880030114001800102a62074002816b124e04cc09c808c800b00040018005124e29ac022813302a6001a002c00114d6011440e81530ae2026c16582c9000624544208e8d0a0238247248d050dee003485f826b0fa500060228003122a00040a880050016249c40c81331ebe214449787370e6a1bac1798cce8017011467580a50b2214546ff8505090e122c7214001808a000400189150016001407c862919d602942c8845d09ca112c243848b171202e452088eb076a003c28b400b808a000c48a800b000a069a005c0450002000c48a8927021229ac6758199099e130c27b8d6709e613144508b88800b29ac000c045000600040a8815b124e057c53287d91a0a213c7e589891db6367a000c02f000a000468280450506000c48a80f11a6a38241e98ffb13fa284c2b9848513c10006022802f000a1b2c1418133103200040018915013a046c35e861f002607d402281010b9e170425a89150322002c2d4852b0a6a2ee47468033007a17b2009c045013a04cc40c8003122a02bc682813d01e234d402a83d301520fd438e4005800200bc00189270532004c2e78101005600141d9903b003900e658f8b7b06e615f418383030a5e0f72019cafd167e03a410386e48057092c31b84770535004e0018927000200bc00980450f0e0a6400e8d49148616145248d9e802700040178003124e0a6425a891f1232230c00986370066001625a88c3010a00ec48f8919124e00146738963096a021401d802b00722df45d1857d15ca2c9c297853500863c245e7404399b6282c5aa40338c6e021401d80fd01d609d44b9822515c22c8c7378379107a00ca015c0851642395c1bc883d007203ac0194005810a12d458f8b7b17360ddc1bc857d107a00cc29a8bcf000a2012009c927027a021446184b5123e2464493891512c600ac6648ce7002614bc29a80470382010a023c04519922004125862104f61e9c0d8892913e5010e01d804317462b940e18fc903621d4c54f4043907a05d407285cc8077490c10c80268027246448f8963010a230c25a857d16f22df46cd8d771642395c9218379107a199c07e80eb00662004125862104f60ac410a8012806705d45148c308057021425a8add163e2dec5cd8bbd24860ddc2be883d065e14ac2978535081604bc07980110056)) (q (ReplayFast.packedGroup 6 0x96c08084b50006304460d803319923aec856827d051a1bcc5e7896d15e216cc30b8e41213a22c42ce860b0cfe2c9200ec001008a299c001801d0a3a443a00ec0010c4e117c0158a67003e067400e88370fd6306c6088013010a06a425a8003007604bc0ab804f002200bc01684410a5a15f45be8d771642395c020402d8002004c04286270006117c01681b1212a2b7456d8cc924b209ec1a880eb048a2bb46e98947066600e200ec0010026021425a845f17fa301c6008cc915ca2c9c6d78bc11cde428484a857d045e021c2968b4d161e0c5c1b883e507c6007201dc00114ce007c0ce802b005e00043138c1b08be30440098085096a000c01d84410a5a15f45be8d771642395c8508041a48608ac0438ea90de60ccc58983bc80770004313845f106e1fac60d8c1100260214001802d0362425456e8adb1992496413d835101fa03ac1228aed1ba60b34199814d00730774891402d802612d40198b55199200b2017c46f22c100b6000862700062bbc5e781b306a100ae00f80450045004e00080450006004c07b80a70276158c2c88a5f09b900760008627000638fc5aa801d0fda1fcc015401d8d361a642e380b0802f1a6c39288f0802700045368001002629bc12940138002005c3f5801f0026299c02281070006322c76d910f0076358c4fe8cc280270004009801d003e041c00b87f30fda000c22f86270202299c7618125005a00bc21f81b1040e2bdc57c8d77176a42841168229007e01bc56a8dd31d5218942ca85be805f00040808627000600cc6648ebb19ce42c4856827d179e1bcc0178b1115e2185c18a826080670004001845f15ba2dec2be852d0a662d3c71f8ad104ae1bca016c0450002041c645849b007626c422689fd0962286c35489da802f0004022801f002e299c02040178002011422f8013003a007c0838627020220dc5fe8c0119923aec6738bc1216209f41468ec3024a00b4310824f0e7e25bc48a8ae70d26053400b402d8002189c080845f106e2ff4664827d050242c41038c011cde2f046738ebb17fe041c001802d0b8600bc30b896f122a1a4c34d863f029a151c30282bf04222224398402f8002040431383cb0b7216cc43c85aa805b0004080845f0c4e20dc5fe8ebb051a332413e90ad18022f0408380030de62bc42d9861712de427448a869b0d260534824402b807202da00ec001003e299c0229161099626c401d40138aea0002001c00100260a4c53680450026000c08f91aa801f1ab40004003800201140078013052600b429c80030ff6053c01981250056193c317801d12da013430b864b1c5e24540178ae6803b00040228033003a00ac3138edb184e3f8a026c001005618bc32787fb00260a4c00784b5000600b429c896d0afa011c5bc8d9b041d011e2be8b7b1d7607343578dd280670004016814f0ff6004c149800f096a000c29c80850056193c3178033008e2f3c021857d16f62df475d8b21051a1672021c8bd1162010a023c00100260a4c00784b5005a14e422f81e31fde2b7c1154043800218bc3278bcf12da336c392892d005f2f1455390ea80570004007802d0ff6004c14984b50a72117c015400f808a004c0838faf0002011400981070006117c023802f120a380c00780430185003e0008003008e00bc009810712de1794016814f19260a4c29c8c0718022c245e08e6f041e3fbc00740478026041c070402f808a00040168013020e324c017862d0087189c020cedb0a3e00ee022810709622772019c0010c5e193c0a780130526000c07680ff0ca225cc1b78b0517821a542e383ae805f00040a780130526000c29c845f106e2ff46038ce716122a9c6d782b5041e3fbc8f781e10d4a03b407f923d2252422a016c0450026008e4a480cd12dd0076000818b00270004534801f003a008c00980590115004e00080230006004c00f85cf08be189c08081b7146600b441b8c0718022b9461d8969005e0e4c1ca84d301ce0bf4604402d8002000c00980230b9e189c0808a33003e06dc00e802d12d230dc6208cc91d76339c5728aa70b7216a4019803b00da4434362403b80021fdc3f880030202189c22f8c0912be00e60d986f2806700040018627040e1fdc0808a3310b621641ca862b0a960f1401982a106c200e2016c001008a1fdc3f887fb0006004c01185cf0c4e0404519801f036e007445588b7005a21742698bc917562e2c62789a3007616e42d486350726175c4ea8af91c7e2cec77f403b8002189c0018bb9176a2bf424182071c7d00b6001802d004500e615383ea806700043fb87f10ff6117c43a8c0916aa2e5c37985d50b42013466b402f8002000c31381011466117c5728b3f154e0f141b1836b06da0fb40a18fc880470004022801d0026007c00185cf014a057c3138101005e2ff467385a90c3e008c0aa8129013a256477286bb0bbe17744a88359098e407a011c001003e057c31380030b9e04040178bfd19ce33244ce8c0118763aec009808f004625a448f90f90002000c08086270b9e031a011c001003e057c31380030b9e04040178bfd19ce16a4312808f180e2b9475d8cc9003a004c45588b700460bf4269402f8002011400f815f0c4e029422f883714c61fac3fd9031013a00bc772401d8002000c009801f0b9e117c46180850066007401c803d0076301c6008ae5164e) (ReplayFast.packedGroup 6 0x8a009c00114ce0012008c0050002000c5368024801f1c9435380168017007c002c069000701140078005000602ac7d74003800229a40008005001e059459c8001008a003c002816500062094531801900020114001800f0ac603dc0028165104a05ac0b482b30202189c00985cf02b20b2412288c312d22c1c61b40058002003c0028f89001e002c05580e1008a000422f86270006003c2b1800b015603dc2c88013000a1174272848b091205fc3f5883717fa339c00881010f063f5c5ff8a45180239bc6038ae523521be425d8085118a0ae445684a70ef6021c04840118002003c8848004801700045348005801e002c0658011000a1462008c001001e000c15980130016032c2e7845f0c4e0404008801d0fd620dc5fe8c0119923aec6738c3b04fa0a3414d8a7b0b662bbc269401d80020114005800f0196298c00ccacb008a25440694011801e000c15980f7013602940bc8721154613d400e400b808a000400780030566158c07b801308be021400880ab0342002c2c8862d120a040424d8aa309ce13cc27a84f70032009c3f5883717fa301c3618ebb19ce2b9459388b100b61dec0f28674804f0114001800f0ac603dc02b401d808a000c00780f70ac6066c0e287e700120144095804a8033011400780ab0006026c4a49014802300040098085001e000c159845f0b9e230c008803d02be249c53d8c37188230e46738b271cae11ac2cf860b0c1a1d9425380870572009c2e291290f5a19ec07681110b4e2d5466d89ef11c1004600080131186173c042800308be189c08086c30ce6319c6088c1b0f6629ec0b08074801f00045368001008a004c001801102b2209400c80db003e047c6c48a67001e058c76d8ccf13f6190c05680d1020900460008a6d0002011400f8019000600443168edb005a000402280030032036c00f801d002218b476d802b0c5e193c00984b508be02140148331045e2df46bb8b21045608b41b881e9185500a60228001002220c400980850006006406d801f003a18b476d802b0c5e193c25a845f005215f45bd8b7d1d7635dc72b822b045a00e42e1802e8073006400984b5000625b47548c2b007500a60228001002220c400980850006006406d801f003a18b476d802b0c5e193c25a8029060600fc0208add15c23aec5918038808301140008013003a0c0c0088831010a000c00c80db003e18b476d802b096a117c115822d03ce06d40208b9b17463aec593859f06e222c401940418002170c009808508be021c15c86071162192432b865507962cd471582bf07ce1a5201fc0010026021425a800308be25b401d8ea90ef62b845e08b231cde0dc404383e507c6005a01dc0010026021422f83330b8e05341b88b1d164a38ac33f869b0e4a021c30588871c8100a602280010006006406d801f003a00443168edb005614b400980850c5e193c22f8b55179e170c0148add15c23aec737802f8572181c458865702dd00a6000852d16aa2d4c0098085003212d422f822b045a00bc0f381c917362e8c08883051d762c9c01483c080230004022801f0032000c5338edb002200b6393802d221e262c35a402d808a3a348da8da08023000402280030032036c00f801d14ce3b6c0158013096a117c042803b106e306c00887ed0a56443c2be844f16f22df46cc8d771cae08b461286070d1e1a34457898d005900ee0098085096a2ff46038c011d762b945938daf1cde15f4117852d005e0c0c01cc59f06e222c4199803387b60b3a017c0010026021400c84b500060adc5aa401180020114001801901b6007c00e8a671db600ac00984b508be20dc60d87eb1ac63a344f389fd122a3684433898713ba367c01987e300021fb43f58013010a0074001801901b612d4017844f0606113424482cb025e055c008803915ba2b8475d8b23168e167c1b888b106660b3c1ed8f24807300040098085096a000c22f822b045a06e475483330b8e0dc458e8b251c5619fc34b84a711621982019c52d072215f45bd8b7909de36641228665115d00be00087ed0fd6004c04280030032036c22f8b5515de2f3c12e86f90b2a1e3c39c82cb025e055c008802d15c235dc73786070b8e1a0c08891290192335a016c00116aa2d4c56b8013010a006425a800308be08ac0248e1917362e8c6738b27154e0dc41dd83ec805701140018571013625240668e6d0816346427e81c509260b0a00ec0011d0e00660008a6d008a000400e80030c4e007c6c4811f02c6187c0ac88251d8217040098019020212d422f8a67001e0a54042802b0a5615f45bd8b7d1702332475d8ce71aee395c6bf827d051a16fc115860b106e1e7c39588b102e900ae0228e8d1b4a17b40068642803b0004009802b0c4e12d4001801d020200b40178bfd180e332475d8daf2162081c856857d045e14b45aa8b8b15de045413385a4805f000408080130c4e12d4001845f1822306c0178add16f600cc11781b1040e0c0c12d803f15f201e40368ad51676450a017c0010c4e306c22f8c11106e00b40808013096a000c6648ebb19ce42c4856828d0e1e1bcc5e7896d0c2e2bc466d8b411266169408a85bf0a5a1a0c344857d01262de2016c0010202004c31384b508be021412d802d17fa301c6008ebb164e36bc737828d0afa08bc043852d1c7e0634287402d8002004c313845f010a))) (q (q (ReplayFast.packedGroup 6 0x2e6c5de836f045e15f44958ff5106a006c2e180070c0d005600280170022004c0068539029e005475d801f180e30045538daf045e15f4495801b00420e4400e88ae804300047378bc1001a005c0a787fb00222d3471f800f189a185c45e8307010e1bf44c087c6803f00040028003002e00443fd8013001a00546738539029e002448888370eae007c5bc8d9b1b3238ac1b78ab50e4a0084310869f088611047fa402180221a542f985c70b8a16fc16385cc803f000400280450ff620dc3a480170026002476d8438803b382c1f4893306be0b3a00cc001000a14e40a787fb00221bcc4b68a910666382c5a28b4916422f0c1ba8307001d00560028001000614e40a787fb00222c045a18b7b177a2ff41b78ab5045e24ac48888370eae327c7fa400d808a000c83a8009800a00045368003008a002c00c8113002600540028001000600440808627003e3324140827d19ce3aec004802700160064009800d003a008c0108443088214b41c88251049a15f41b28b4b16f22e046cc8d7f0bee244446685be80430014000802300220404313801f19920a0475d8009004e002c00c8013001a0074010843f060606ec1e083931696009458e8b25164238ac6bf8b7d122215f48e486210fda0f7a012c37306e222c40388e5c80430004002800300220404313801f19920a040048019004214cc0678b54804300040028009004e008c0108e411266002c00c8013001a22c47d8801d0022189c2be8b7916fa2e046cc8b211afe24440148373131a340c18282788043000400180110202189c00f8cc9050200645648aed022a165401081c6803f000c02280130032044c005801f002b02843c68125004a0054717401f800a0004004801d00222dec2be852d00160064009800d045e2ff458f80270202189c4888023003e2bcc57c8b3b00520c0c1e0839307b60dcc1b888b100e201f472e4029808a2d345a78fb11c82313c45889330b8a269c5e9401f8002008c5fe862712220024013800b0032004c0068011020209f4140801f037e06ec014833516963904127896c8053000400881010c4e0a0400f81bf001600640048013001a0c0c0118bfd12222c7c013801d06e60dc445886031c8230444b6401f800a008c004801d16f615f4296802700160064009800d1f62007a011c001001600640048013001a004408086270c2e076a00fc0050002000c00f8023001200740088b7b0afa14b40058019002600341178b5516a60404313828117fa244458f80290eae44f4711807d06e100a6002800300020114009828f13fa189c008810104fa002400e8b7b0afa14b40058019001a08bc5fe8b43182220dc8e483830fd6051c11c891507d9008e00180010032044c00886270202008a013c0010022040431387831ef20a3200fc001000a000c3138009003a00445bd857d0a5a002c00c8013001a08bc58f810100ca050405990bb1162007c57c8bb516761e0c834833306c600ca00fc001000a01140018141010214ac089862704fa091411e8ea5046244d2006c00309c2003200ec0030002004400c81130202189c24d801d003e3324011c281035a083200fc0010006001400580190226004c24d801d004a002400680110202189c5a1801f0a5a0e44011828115ee2be43708bb516761e0c1e090b906be0fa41f5814709290096001878d024a1e040f88243006e187200fc001008a001400580190012004c24d800d095212745a78c4f169a2ff400881010c4e24444d3857b00460a045798af9176a2cec3c1801f053a185c7d88e41116224cc322401f8002006c3ab8595003d008e002800100062ff431389110016006400480130936003400d801d0952044c0d682430e923044466801e803b001400180010016006400480130936003425480110202189c03280a1028202cc00e852d0722008c6648ebb19ce09f414083c104a20c141b5835f004a2dac1698910804b000400180110202189c3ab85951c7a16fc5d18aa70bed008e0008003000a0024008801d072214b40a080b300160064009849b001a04043138b4300462be45da8b3b0f060f0485c830506be153a011c0050002011400180a10c4e2ff44888009003a14b4273806500160064009849b001a12a4008810104fa0a0412888cd003e1d24639401f800a00045fe8b9b168612a424e80110c4e20dc30686070d1a0b1200ec001000a000c050800b00320024009849b001a12a424e80110202189c5aa8aef003a332408a80c10501007600280010006002c00c80090026126c00684a9093a2d5456b81410166028400881010c4e2ff448881f3003a0a045798af70dc2335c199814d2149007600180190026126c08981ad1b2a44d2006c005008a000c089810d020e322c663838b0312443c8d4852903f207ec1ad4009808a000c00c800b002203344a485710136102c00e8013018a26c44d6840106b20264004800d0255007600184e1008a000c2b88949019a026c736810d013e43341c680311d1100660008003000a00440058017029e14e4090810d09c2041c1c5832f003215f45bc8d9921e20fc200cc0010006001400881010c4e005c09084e10016041c086838d0026331c01a8019050214e43fd814f1fb2092422990f102450066002800100060044090810d0ff6189c5798cc91b362ff41b7883703ba08fa00bc0450016) (ReplayFast.packedGroup 3 0xc000800d002e14e40a780110036127425480211fea0e4415c836707d100660028001002e00443fd8013001a00540038ebb0a72053c2be88350036007c1c880190b8600741e0835f06d60fa44d782b8803b194432b8df080330014000862f0c9e14e40a787fb002225b40218019051a0f1c85c86551c82427400e4019802203b407f8018803f0004002801700221fec009800d0a7215f400d8015106a24ac11780071d7618bc327814f00122d545a6802115de2f3c58285c306de2ad40f6825f02220e4c0e6828d078242e432a836b1c8200764998576800f001400180010c5e193c29c814f0ff600445808b4316f6)) (q (ReplayFast.packedGroup 2 0x2c00480dd00263b6c00380a10f1a049461391a502da043c2bf40078002001400b80110ff6004c006814f002a193c31780071d7600645bc8b7d16fe366c6cc8e2b1cae0dbc55a801b001e170c26f81ef0d2a24cc32586510811003e00080050a72053c3fd8011001225b47c5800f1c16185c023401b800a) (ReplayFast.packedGroup 1 0xb0002000c7174001800201146c44003823e0006000800514da00140008009000e299c00180450a45001e0228003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700083 : (runProg 6 (evenMask 217) (s700083,get4 s700083 0) p700083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  intro h16 h24 h40 h64 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2397,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z547,Z3146,Z547,Z547⟩,⟨Z1193,Z3761,Z1193,Z1193⟩,Z1834⟩,⟨⟨Z159,(R u113 Z2558 113),Z159,Z159⟩,⟨(R (R Z697 u16 16) u30 30),Z3319,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u25 Z1357 25),Z3891,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1977⟩,⟨⟨Z267,Z2747,Z267,Z267⟩,⟨Z883,Z3462,Z883,Z883⟩,(R u89 Z1492 89),(R u41 Z2122 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z2969 u57 57),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1032,Z3618,Z1032,Z1032⟩,(R u94 Z1635 94),Z2263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2426,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z581,(R u64 Z3219 64),Z581,Z581⟩,⟨Z1237,Z3797,Z1237,Z1237⟩,Z1873⟩,⟨⟨Z185,(R u113 Z2616 113),Z185,Z185⟩,⟨Z737,Z3336,Z737,Z737⟩,⟨Z1401,Z3915,Z1401,Z1401⟩,Z2009⟩,⟨⟨Z293,Z2794,Z293,Z293⟩,⟨Z924,Z3510,Z924,Z924⟩,(R u94 Z1546 94),Z2169⟩,⟨⟨Z400,Z3019,Z400,Z400⟩,⟨Z1058,Z3658,Z1058,Z1058⟩,Z1730,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2470,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z616,(R Z3259 u128 128),Z616,Z616⟩,⟨(R u25 Z1257 25),Z3832,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R (R Z1919 u97 97) u109 109)⟩,⟨⟨(R u1 Z207 1),Z2646,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z770,Z3399,Z770,Z770⟩,Z1418,Z2057⟩,⟨⟨Z310,Z2818,Z310,Z310⟩,⟨(R Z958 u17 17),Z3536,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1568,(R u105 Z2210 105)⟩,⟨⟨Z479,(R Z3049 u121 121),Z479,Z479⟩,⟨(R (R Z1116 u24 24) u30 30),Z3684,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1765,Z2345⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2507 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z644 u9 9),(R u64 Z3277 64),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1318 89),Z3867,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1948 u40 40)⟩,⟨⟨Z247,Z2705,Z247,Z247⟩,⟨Z813,Z3436,Z813,Z813⟩,Z1440,Z2073⟩,⟨⟨Z336,Z2840,Z336,Z336⟩,⟨Z992,Z3577,Z992,Z992⟩,Z1588,Z2239⟩,⟨⟨Z518,(R Z3102 u116 116),Z518,Z518⟩,⟨Z1163,Z3726,Z1163,Z1163⟩,Z1799,Z2375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2401,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z560 u73 73),(R u64 Z3160 64),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1198,Z3765,Z1198,Z1198⟩,(R Z1841 u40 40)⟩,⟨⟨Z173,(R u49 Z2577 49),Z173,Z173⟩,⟨(R u94 Z705 94),Z3323,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u89 Z1370 89),Z3897,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1992⟩,⟨⟨Z281,Z2751,Z281,Z281⟩,⟨Z897,Z3467,Z897,Z897⟩,(R u94 Z1534 94),(R u41 Z2126 41)⟩,⟨⟨Z382,Z2984,Z382,Z382⟩,⟨(R Z1039 u116 116),Z3637,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u94 Z1643 94),Z2267⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2430 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z588 u16 16),Z3237,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1241,Z3810,Z1241,Z1241⟩,Z1880⟩,⟨⟨Z189,Z2634,Z189,Z189⟩,⟨Z742,Z3340,Z742,Z742⟩,Z1405,Z2016⟩,⟨⟨Z297,Z2801,Z297,Z297⟩,⟨(R Z931 u81 81),Z3517,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u94 Z1551 94),(R u41 Z2181 41)⟩,⟨⟨Z404,(R Z3023 u57 57),Z404,Z404⟩,⟨Z1071,Z3666,Z1071,Z1071⟩,Z1749,Z2329⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2479,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z621,(R u64 Z3265 64),Z621,Z621⟩,⟨(R u89 Z1273 89),Z3847,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1929⟩,⟨⟨Z218,Z2652,Z218,Z218⟩,⟨Z774,Z3417,Z774,Z774⟩,Z1428,Z2061⟩,⟨⟨Z317,Z2822,Z317,Z317⟩,⟨Z968,Z3542,Z968,Z968⟩,Z1572,Z2223⟩,⟨⟨(R Z484 u9 9),Z3067,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1120 u30 30),Z3699,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1773,Z2349⟩⟩,⟨⟨⟨Z147,(R u49 Z2523 49),Z147,Z147⟩,⟨(R (R Z666 u73 73) u109 109),(R u64 Z3281 64),(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,⟨(R u89 Z1322 89),Z3871,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1957⟩,⟨⟨Z255,(R u113 Z2724 113),Z255,Z255⟩,⟨Z817,Z3443,Z817,Z817⟩,(R u25 Z1458 25),Z2078⟩,⟨⟨Z344,(R (R Z2863 u24 24) u40 40),Z344,Z344⟩,⟨Z1003,Z3589,Z1003,Z1003⟩,Z1595,Z2243⟩,⟨⟨Z522,Z3109,Z522,Z522⟩,⟨(R Z1169 u24 24),Z3745,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1809,(R Z2380 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2408,Z35,Z35⟩,⟨Z567,(R Z3183 u30 30),Z567,Z567⟩,⟨Z1229,Z3773,Z1229,Z1229⟩,Z1859⟩,⟨⟨Z177,(R u49 Z2588 49),Z177,Z177⟩,⟨(R u94 Z711 94),Z3327,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u89 Z1380 89),Z3903,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z1997⟩,⟨⟨Z285,Z2755,Z285,Z285⟩,⟨Z902,Z3495,Z902,Z902⟩,(R u94 Z1538 94),(R u105 Z2146 105)⟩,⟨⟨Z389,Z2988,Z389,Z389⟩,⟨Z1044,Z3644,Z1044,Z1044⟩,(R Z1657 u128 128),Z2272⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z2438 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z599,Z3251,Z599,Z599⟩,⟨Z1245,Z3823,Z1245,Z1245⟩,Z1891⟩,⟨⟨Z193,Z2638,Z193,Z193⟩,⟨(R Z747 u16 16),Z3361,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1409,Z2021⟩,⟨⟨Z302,Z2805,Z302,Z302⟩,⟨Z941,Z3524,Z941,Z941⟩,Z1557,Z2195⟩,⟨⟨Z471,Z3032,Z471,Z471⟩,⟨Z1078,Z3672,Z1078,Z1078⟩,Z1753,Z2337⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2485 u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z628,(R u64 Z3269 64),Z628,Z628⟩,⟨(R u25 Z1290 25),Z3854,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1933⟩,⟨⟨(R u65 Z227 65),(R u49 Z2687 49),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z805,Z3424,Z805,Z805⟩,Z1432,Z2065⟩,⟨⟨Z328,Z2829,Z328,Z328⟩,⟨Z972,Z3557,Z972,Z972⟩,Z1579,Z2231⟩,⟨⟨Z499,(R u64 Z3071 64),Z499,Z499⟩,⟨(R u94 Z1129 94),Z3706,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1783,Z2367⟩⟩,⟨⟨⟨Z151,(R u49 Z2528 49),Z151,Z151⟩,⟨Z676,(R u64 Z3285 64),Z676,Z676⟩,⟨(R u25 Z1342 25),Z3877,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1965⟩,⟨⟨Z259,Z2736,Z259,Z259⟩,⟨Z821,Z3449,Z821,Z821⟩,(R u94 (R u89 Z1474 89) 94),(R u41 Z2090 41)⟩,⟨⟨Z349,(R (R Z2889 u116 116) u118 118),Z349,Z349⟩,⟨(R Z1010 u24 24),Z3608,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1599,Z2255⟩,⟨⟨Z532,(R Z3126 u57 57),Z532,Z532⟩,⟨(R Z1173 u24 24),Z3752,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1818,Z2386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z574,(R u94 Z3203 94),Z574,Z574⟩,⟨Z1233,Z3783,Z1233,Z1233⟩,(R Z1868 u116 116)⟩,⟨⟨Z181,(R u113 Z2612 113),Z181,Z181⟩,⟨Z719,Z3332,Z719,Z719⟩,⟨Z1392,Z3909,Z1392,Z1392⟩,(R Z2001 u40 40)⟩,⟨⟨Z289,Z2790,Z289,Z289⟩,⟨Z920,Z3505,Z920,Z920⟩,(R u94 Z1542 94),(R u105 Z2150 105)⟩,⟨⟨Z396,Z2999,Z396,Z396⟩,⟨Z1051,Z3652,Z1051,Z1051⟩,Z1725,(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z612,Z3255,Z612,Z612⟩,⟨Z1250,Z3828,Z1250,Z1250⟩,Z1901⟩,⟨⟨(R u1 Z200 1),Z2642,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z761,Z3393,Z761,Z761⟩,Z1413,Z2025⟩,⟨⟨Z306,Z2813,Z306,Z306⟩,⟨Z946,Z3530,Z946,Z946⟩,Z1561,(R u105 Z2200 105)⟩,⟨⟨Z475,Z3042,Z475,Z475⟩,⟨Z1095,Z3679,Z1095,Z1095⟩,(R Z1760 u97 97),Z2341⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2491 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z639 u9 9),(R u64 Z3273 64),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1298 25),Z3860,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1943⟩,⟨⟨(R u65 Z237 65),(R u49 Z2694 49),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z809,Z3430,Z809,Z809⟩,Z1436,Z2069⟩,⟨⟨Z332,Z2833,Z332,Z332⟩,⟨(R Z986 u81 81),Z3564,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1584,Z2235⟩,⟨⟨(R Z509 u73 73),Z3088,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1148,Z3716,Z1148,Z1148⟩,(R Z1791 u33 33),Z2371⟩⟩,⟨⟨⟨Z155,(R u49 Z2532 49),Z155,Z155⟩,⟨(R Z693 u16 16),(R u64 Z3289 64),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u25 Z1352 25),Z3887,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1973 u118 118)⟩,⟨⟨Z263,Z2743,Z263,Z263⟩,⟨Z825,Z3455,Z825,Z825⟩,(R u89 Z1485 89),Z2117⟩,⟨⟨Z353,Z2946,Z353,Z353⟩,⟨(R Z1015 u24 24),Z3614,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1606,Z2259⟩,⟨⟨Z543,(R Z3131 u57 57),Z543,Z543⟩,⟨Z1187,Z3757,Z1187,Z1187⟩,Z1826,Z2390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2398,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z548,(R (R Z3156 u109 109) u121 121),Z548,Z548⟩,⟨Z1195,Z3762,Z1195,Z1195⟩,Z1838⟩,⟨⟨Z160,(R (R Z2574 u116 116) u118 118),Z160,Z160⟩,⟨Z698,Z3320,Z698,Z698⟩,⟨Z1366,Z3892,Z1366,Z1366⟩,Z1988⟩,⟨⟨Z275,Z2748,Z275,Z275⟩,⟨Z894,Z3463,Z894,Z894⟩,(R u94 Z1528 94),(R u41 Z2123 41)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z2970 u57 57),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1036,Z3619,Z1036,Z1036⟩,Z1637,Z2264⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2427,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z585,(R u64 Z3220 64),Z585,Z585⟩,⟨Z1238,Z3800,Z1238,Z1238⟩,Z1874⟩,⟨⟨Z186,(R u113 Z2617 113),Z186,Z186⟩,⟨Z738,Z3337,Z738,Z738⟩,⟨Z1402,Z3916,Z1402,Z1402⟩,Z2012⟩,⟨⟨Z294,Z2795,Z294,Z294⟩,⟨Z925,Z3512,Z925,Z925⟩,(R u94 Z1547 94),Z2170⟩,⟨⟨Z401,(R Z3020 u57 57),Z401,Z401⟩,⟨(R Z1067 u17 17),Z3660,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1731,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2472,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z617,(R Z3260 u128 128),Z617,Z617⟩,⟨(R u25 Z1261 25),Z3842,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨(R u1 Z211 1),Z2647,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z771,Z3412,Z771,Z771⟩,Z1425,Z2058⟩,⟨⟨Z314,Z2819,Z314,Z314⟩,⟨(R Z960 u17 17),Z3538,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1569,(R u105 Z2211 105)⟩,⟨⟨(R Z480 u9 9),(R Z3051 u121 121),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1117 u24 24) u30 30),Z3686,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,Z1770,Z2346⟩⟩,⟨⟨⟨Z139,(R u113 Z2511 113),Z139,Z139⟩,⟨Z646,(R u64 Z3278 64),Z646,Z646⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3868,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,(R Z1950 u40 40)⟩,⟨⟨Z249,(R u113 Z2718 113),Z249,Z249⟩,⟨Z814,Z3437,Z814,Z814⟩,Z1441,Z2074⟩,⟨⟨Z340,(R u64 Z2842 64),Z340,Z340⟩,⟨Z993,Z3581,Z993,Z993⟩,Z1589,Z2240⟩,⟨⟨Z519,(R (R Z3103 u116 116) u128 128),Z519,Z519⟩,⟨Z1165,Z3732,Z1165,Z1165⟩,Z1800,(R Z2377 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z562 u73 73),(R u64 Z3170 64),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1199,Z3767,Z1199,Z1199⟩,(R Z1843 u40 40)⟩,⟨⟨Z174,(R u49 Z2578 49),Z174,Z174⟩,⟨(R u94 Z707 94),Z3324,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u89 Z1371 89),Z3898,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1993⟩,⟨⟨Z282,Z2752,Z282,Z282⟩,⟨Z898,Z3488,Z898,Z898⟩,(R u94 Z1535 94),Z2143⟩,⟨⟨Z386,Z2985,Z386,Z386⟩,⟨(R Z1040 u116 116),Z3639,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u94 Z1644 94),Z2268⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2431 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z590 u16 16),Z3248,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1242,Z3813,Z1242,Z1242⟩,Z1881⟩,⟨⟨Z190,Z2635,Z190,Z190⟩,⟨Z743,Z3341,Z743,Z743⟩,Z1406,Z2017⟩,⟨⟨Z298,Z2802,Z298,Z298⟩,⟨(R Z933 u81 81),Z3519,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1553,(R u41 Z2183 41)⟩,⟨⟨Z405,(R Z3025 u57 57),Z405,Z405⟩,⟨Z1072,Z3668,Z1072,Z1072⟩,Z1750,Z2331⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2482 u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z622,(R u64 Z3266 64),Z622,Z622⟩,⟨(R u89 Z1277 89),Z3848,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1930⟩,⟨⟨(R u65 Z221 65),Z2681,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z775,Z3418,Z775,Z775⟩,Z1429,Z2062⟩,⟨⟨Z318,Z2823,Z318,Z318⟩,⟨Z969,Z3543,Z969,Z969⟩,Z1573,Z2228⟩,⟨⟨Z496,Z3068,Z496,Z496⟩,⟨(R (R Z1121 u24 24) u30 30),Z3701,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,Z1774,Z2350⟩⟩,⟨⟨⟨Z148,(R u49 Z2525 49),Z148,Z148⟩,⟨(R (R Z669 u73 73) u109 109),(R u64 Z3282 64),(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨(R u89 Z1323 89),Z3872,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1959⟩,⟨⟨Z256,(R u113 Z2725 113),Z256,Z256⟩,⟨Z818,Z3445,Z818,Z818⟩,(R u25 Z1459 25),Z2079⟩,⟨⟨Z346,Z2876,Z346,Z346⟩,⟨Z1004,Z3591,Z1004,Z1004⟩,Z1596,Z2246⟩,⟨⟨Z529,Z3120,Z529,Z529⟩,⟨(R Z1170 u24 24),Z3746,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1814 u97 97),Z2382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2413,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z568,Z3190,Z568,Z568⟩,⟨Z1230,Z3774,Z1230,Z1230⟩,(R Z1865 u116 116)⟩,⟨⟨Z178,(R u49 Z2590 49),Z178,Z178⟩,⟨(R u94 Z713 94),Z3328,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u89 Z1381 89),Z3904,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z1998 u40 40)⟩,⟨⟨Z286,Z2759,Z286,Z286⟩,⟨Z903,Z3496,Z903,Z903⟩,(R u94 Z1539 94),(R u105 Z2147 105)⟩,⟨⟨Z391,Z2989,Z391,Z391⟩,⟨Z1045,Z3647,Z1045,Z1045⟩,Z1712,Z2273⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z2441 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z600,Z3252,Z600,Z600⟩,⟨Z1246,Z3825,Z1246,Z1246⟩,(R Z1896 u33 33)⟩,⟨⟨Z194,Z2639,Z194,Z194⟩,⟨(R Z748 u16 16),Z3363,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1410,Z2022⟩,⟨⟨Z303,Z2806,Z303,Z303⟩,⟨Z942,Z3525,Z942,Z942⟩,Z1558,(R u105 Z2197 105)⟩,⟨⟨Z472,Z3033,Z472,Z472⟩,⟨(R Z1089 u81 81),Z3674,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1754,Z2338⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2486 u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z632,(R u64 Z3270 64),Z632,Z632⟩,⟨(R u25 Z1291 25),Z3855,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1934⟩,⟨⟨(R u65 Z231 65),(R u49 Z2688 49),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z806,Z3425,Z806,Z806⟩,Z1433,Z2066⟩,⟨⟨Z329,Z2830,Z329,Z329⟩,⟨Z979,Z3559,Z979,Z979⟩,Z1581,Z2232⟩,⟨⟨Z500,Z3076,Z500,Z500⟩,⟨(R u94 Z1135 94),Z3708,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1784,Z2368⟩⟩,⟨⟨⟨Z152,(R u49 Z2529 49),Z152,Z152⟩,⟨Z678,(R u64 Z3286 64),Z678,Z678⟩,⟨(R u25 Z1343 25),Z3878,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1968⟩,⟨⟨Z260,Z2737,Z260,Z260⟩,⟨Z822,Z3451,Z822,Z822⟩,(R u94 (R u89 Z1478 89) 94),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z350,(R (R Z2890 u118 118) u128 128),Z350,Z350⟩,⟨(R Z1011 u24 24),Z3609,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1600,Z2256⟩,⟨⟨(R Z535 u9 9),(R Z3127 u57 57),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1174,Z3753,Z1174,Z1174⟩,Z1820,Z2387⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z575,(R (R Z3205 u118 118) u128 128),Z575,Z575⟩,⟨Z1234,Z3784,Z1234,Z1234⟩,(R Z1869 u116 116)⟩,⟨⟨Z182,(R u113 Z2613 113),Z182,Z182⟩,⟨Z724,Z3333,Z724,Z724⟩,⟨Z1394,Z3910,Z1394,Z1394⟩,(R Z2002 u40 40)⟩,⟨⟨Z290,Z2791,Z290,Z290⟩,⟨Z921,Z3506,Z921,Z921⟩,(R u94 Z1543 94),(R u105 Z2151 105)⟩,⟨⟨Z397,Z3005,Z397,Z397⟩,⟨Z1052,Z3653,Z1052,Z1052⟩,Z1726,(R u41 Z2283 41)⟩⟩,⟨⟨⟨Z87,Z2463,Z87,Z87⟩,⟨Z613,Z3256,Z613,Z613⟩,⟨Z1251,Z3829,Z1251,Z1251⟩,Z1907⟩,⟨⟨(R u1 Z201 1),Z2643,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z767,Z3394,Z767,Z767⟩,Z1414,Z2026⟩,⟨⟨Z307,Z2815,Z307,Z307⟩,⟨Z953,Z3531,Z953,Z953⟩,Z1562,(R u105 Z2207 105)⟩,⟨⟨Z476,Z3044,Z476,Z476⟩,⟨Z1101,Z3680,Z1101,Z1101⟩,(R Z1761 u97 97),Z2342⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2495 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z640 u9 9),(R u64 Z3274 64),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1314 u30 30),Z3861,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z1945 u40 40)⟩,⟨⟨(R u65 Z238 65),(R u49 Z2698 49),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z810,Z3432,Z810,Z810⟩,Z1437,Z2070⟩,⟨⟨Z333,Z2834,Z333,Z333⟩,⟨(R Z988 u81 81),Z3568,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1585,Z2236⟩,⟨⟨(R Z510 u73 73),(R (R Z3099 u116 116) u128 128),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1159,Z3718,Z1159,Z1159⟩,Z1796,Z2372⟩⟩,⟨⟨⟨Z156,Z2548,Z156,Z156⟩,⟨(R (R Z694 u16 16) u30 30),(R u64 Z3290 64),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u25 Z1353 25),Z3888,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R Z1974 u118 118)⟩,⟨⟨Z264,Z2744,Z264,Z264⟩,⟨Z827,Z3456,Z827,Z827⟩,(R u89 Z1486 89),(R u41 Z2119 41)⟩,⟨⟨Z354,Z2966,Z354,Z354⟩,⟨Z1023,Z3615,Z1023,Z1023⟩,(R u64 Z1613 64),Z2260⟩,⟨⟨Z544,Z3133,Z544,Z544⟩,⟨Z1189,Z3758,Z1189,Z1189⟩,Z1827,Z2391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2399,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z555,(R (R Z3157 u109 109) u121 121),Z555,Z555⟩,⟨Z1196,Z3763,Z1196,Z1196⟩,(R Z1839 u40 40)⟩,⟨⟨Z161,Z2575,Z161,Z161⟩,⟨(R u94 Z703 94),Z3321,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u89 Z1368 89),Z3893,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1989⟩,⟨⟨Z276,Z2749,Z276,Z276⟩,⟨Z895,Z3464,Z895,Z895⟩,(R u94 Z1529 94),(R u41 Z2124 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z2971 u57 57),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1037 u116 116),Z3620,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1638,Z2265⟩⟩,⟨⟨⟨Z61,Z2428,Z61,Z61⟩,⟨(R Z586 u16 16),(R u64 Z3221 64),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1239,Z3803,Z1239,Z1239⟩,Z1875⟩,⟨⟨Z187,(R Z2626 u116 116),Z187,Z187⟩,⟨Z739,Z3338,Z739,Z739⟩,Z1403,Z2013⟩,⟨⟨Z295,Z2796,Z295,Z295⟩,⟨Z928,Z3514,Z928,Z928⟩,(R u94 Z1548 94),(R u41 Z2172 41)⟩,⟨⟨Z402,(R Z3021 u57 57),Z402,Z402⟩,⟨(R Z1068 u17 17),Z3661,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1736 u33 33),(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2474,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z618,(R Z3261 u128 128),Z618,Z618⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3843,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨(R u1 Z212 1),Z2648,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z772,Z3413,Z772,Z772⟩,Z1426,Z2059⟩,⟨⟨Z315,Z2820,Z315,Z315⟩,⟨(R Z962 u17 17),Z3539,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1570,(R u105 Z2212 105)⟩,⟨⟨(R Z481 u9 9),Z3052,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1118 u24 24),Z3688,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1771,Z2347⟩⟩,⟨⟨⟨Z141,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z141,Z141⟩,⟨Z647,(R u64 Z3279 64),Z647,Z647⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3869,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,Z1954⟩,⟨⟨Z250,(R u113 Z2719 113),Z250,Z250⟩,⟨Z815,Z3439,Z815,Z815⟩,Z1444,Z2075⟩,⟨⟨Z341,(R u64 Z2845 64),Z341,Z341⟩,⟨Z997,Z3582,Z997,Z997⟩,Z1593,Z2241⟩,⟨⟨Z520,(R (R Z3104 u116 116) u128 128),Z520,Z520⟩,⟨Z1166,Z3735,Z1166,Z1166⟩,Z1801,(R Z2378 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2403,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z564 u73 73),(R u64 Z3172 64),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1200,Z3769,Z1200,Z1200⟩,(R Z1844 u40 40)⟩,⟨⟨Z175,(R u49 Z2579 49),Z175,Z175⟩,⟨Z708,Z3325,Z708,Z708⟩,⟨(R u89 Z1378 89),Z3901,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1994⟩,⟨⟨Z283,Z2753,Z283,Z283⟩,⟨Z899,Z3491,Z899,Z899⟩,(R u94 Z1536 94),(R u105 Z2144 105)⟩,⟨⟨Z387,Z2986,Z387,Z387⟩,⟨(R Z1041 u116 116),Z3641,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u94 Z1646 94),Z2269⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2434 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z591 u16 16),Z3249,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1243,Z3821,Z1243,Z1243⟩,Z1886⟩,⟨⟨Z191,Z2636,Z191,Z191⟩,⟨(R Z745 u16 16),Z3343,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1407,Z2018⟩,⟨⟨Z299,Z2803,Z299,Z299⟩,⟨(R Z934 u81 81),Z3521,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1555,(R u41 Z2185 41)⟩,⟨⟨Z459,Z3030,Z459,Z459⟩,⟨Z1076,Z3670,Z1076,Z1076⟩,Z1751,Z2332⟩⟩,⟨⟨⟨Z113,Z2483,Z113,Z113⟩,⟨Z626,(R u64 Z3267 64),Z626,Z626⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3849,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1931⟩,⟨⟨(R u65 Z225 65),(R u49 Z2682 49),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z776,Z3420,Z776,Z776⟩,Z1430,Z2063⟩,⟨⟨Z319,Z2827,Z319,Z319⟩,⟨Z970,Z3553,Z970,Z970⟩,Z1575,Z2229⟩,⟨⟨Z497,(R u64 Z3069 64),Z497,Z497⟩,⟨(R u94 Z1123 94),Z3703,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1775,Z2352⟩⟩,⟨⟨⟨Z149,(R u49 Z2526 49),Z149,Z149⟩,⟨(R (R Z670 u73 73) u109 109),(R u64 Z3283 64),(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨(R u89 Z1324 89),Z3874,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1961⟩,⟨⟨Z257,(R u113 Z2726 113),Z257,Z257⟩,⟨Z819,Z3446,Z819,Z819⟩,(R u25 Z1464 25),(R u41 Z2085 41)⟩,⟨⟨Z347,(R (R (R Z2887 u116 116) u118 118) u128 128),Z347,Z347⟩,⟨Z1005,Z3594,Z1005,Z1005⟩,Z1597,Z2247⟩,⟨⟨Z530,Z3121,Z530,Z530⟩,⟨(R Z1171 u24 24),Z3747,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1815 u97 97),Z2384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2414,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z569,(R u94 Z3191 94),Z569,Z569⟩,⟨Z1231,Z3776,Z1231,Z1231⟩,Z1866⟩,⟨⟨Z179,(R u49 Z2591 49),Z179,Z179⟩,⟨(R u94 Z714 94),Z3330,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u89 Z1382 89),Z3907,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z1999 u40 40)⟩,⟨⟨Z287,Z2787,Z287,Z287⟩,⟨(R Z907 u17 17),Z3500,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 Z1540 94),(R u105 Z2148 105)⟩,⟨⟨Z393,(R Z2995 u121 121),Z393,Z393⟩,⟨Z1046,Z3649,Z1046,Z1046⟩,Z1723,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z2447 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z601,Z3253,Z601,Z601⟩,⟨Z1247,Z3826,Z1247,Z1247⟩,(R Z1897 u33 33)⟩,⟨⟨(R u1 Z195 1),Z2640,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z749 u16 16),Z3365,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1411,Z2023⟩,⟨⟨Z304,Z2807,Z304,Z304⟩,⟨Z943,Z3527,Z943,Z943⟩,Z1559,(R u105 Z2198 105)⟩,⟨⟨Z473,Z3034,Z473,Z473⟩,⟨(R Z1093 u81 81),Z3675,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1755,Z2339⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2487 u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z633,(R u64 Z3271 64),Z633,Z633⟩,⟨(R u25 Z1292 25),Z3856,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1941⟩,⟨⟨(R u65 Z232 65),(R u49 Z2692 49),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z807,Z3427,Z807,Z807⟩,Z1434,Z2067⟩,⟨⟨Z330,Z2831,Z330,Z330⟩,⟨Z980,Z3560,Z980,Z980⟩,Z1582,Z2233⟩,⟨⟨Z501,Z3081,Z501,Z501⟩,⟨(R u94 Z1138 94),Z3710,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z1786 u33 33),Z2369⟩⟩,⟨⟨⟨Z153,(R u49 Z2530 49),Z153,Z153⟩,⟨Z689,(R u64 Z3287 64),Z689,Z689⟩,⟨(R u25 Z1344 25),Z3880,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1971 u118 118)⟩,⟨⟨Z261,Z2738,Z261,Z261⟩,⟨Z823,Z3452,Z823,Z823⟩,(R u94 (R u89 Z1479 89) 94),(R u105 Z2101 105)⟩,⟨⟨Z351,(R (R Z2891 u116 116) u128 128),Z351,Z351⟩,⟨(R Z1012 u24 24),Z3612,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1601,Z2257⟩,⟨⟨(R Z536 u9 9),(R Z3128 u57 57),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1185,Z3754,Z1185,Z1185⟩,Z1821,Z2388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z579,Z3211,Z579,Z579⟩,⟨Z1235,Z3791,Z1235,Z1235⟩,(R Z1870 u116 116)⟩,⟨⟨Z183,(R u113 Z2614 113),Z183,Z183⟩,⟨Z735,Z3334,Z735,Z735⟩,⟨Z1399,Z3911,Z1399,Z1399⟩,Z2003⟩,⟨⟨Z291,Z2792,Z291,Z291⟩,⟨Z922,Z3508,Z922,Z922⟩,(R u94 Z1544 94),(R u105 Z2152 105)⟩,⟨⟨Z398,Z3007,Z398,Z398⟩,⟨Z1056,Z3654,Z1056,Z1056⟩,Z1727,(R u41 Z2287 41)⟩⟩,⟨⟨⟨Z88,Z2465,Z88,Z88⟩,⟨Z614,Z3257,Z614,Z614⟩,⟨Z1253,Z3830,Z1253,Z1253⟩,Z1913⟩,⟨⟨(R u1 Z205 1),Z2644,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z768,Z3395,Z768,Z768⟩,Z1416,Z2027⟩,⟨⟨Z308,Z2816,Z308,Z308⟩,⟨Z955,Z3533,Z955,Z955⟩,Z1563,(R u105 Z2208 105)⟩,⟨⟨Z477,Z3045,Z477,Z477⟩,⟨Z1102,Z3682,Z1102,Z1102⟩,(R Z1762 u97 97),Z2343⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z641 u9 9),(R u64 Z3275 64),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3865,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,(R Z1946 u40 40)⟩,⟨⟨(R u65 Z239 65),(R u49 Z2699 49),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z811,Z3433,Z811,Z811⟩,Z1438,Z2071⟩,⟨⟨Z334,Z2836,Z334,Z334⟩,⟨Z989,Z3569,Z989,Z989⟩,Z1586,Z2237⟩,⟨⟨Z512,(R (R Z3100 u116 116) u128 128),Z512,Z512⟩,⟨Z1161,Z3719,Z1161,Z1161⟩,Z1797,Z2373⟩⟩,⟨⟨⟨Z157,(R u113 Z2556 113),Z157,Z157⟩,⟨(R (R Z695 u16 16) u30 30),Z3317,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u25 Z1354 25),Z3889,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1975 u118 118)⟩,⟨⟨Z265,Z2745,Z265,Z265⟩,⟨Z828,Z3458,Z828,Z828⟩,(R u89 Z1490 89),(R u41 Z2120 41)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z2967 u57 57),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1026,Z3616,Z1026,Z1026⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2261⟩,⟨⟨Z545,Z3135,Z545,Z545⟩,⟨Z1190,Z3759,Z1190,Z1190⟩,Z1828,Z2392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2400,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z557,Z3158,Z557,Z557⟩,⟨Z1197,Z3764,Z1197,Z1197⟩,(R Z1840 u40 40)⟩,⟨⟨Z172,(R u49 Z2576 49),Z172,Z172⟩,⟨Z704,Z3322,Z704,Z704⟩,⟨(R u89 Z1369 89),Z3896,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1991⟩,⟨⟨Z277,Z2750,Z277,Z277⟩,⟨Z896,Z3465,Z896,Z896⟩,(R u94 Z1530 94),(R u41 Z2125 41)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z2983,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1038 u116 116),Z3632,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1640,Z2266⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2429 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z587 u16 16),Z3226,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1240,Z3808,Z1240,Z1240⟩,Z1879⟩,⟨⟨Z188,Z2633,Z188,Z188⟩,⟨Z740,Z3339,Z740,Z740⟩,Z1404,Z2015⟩,⟨⟨Z296,Z2797,Z296,Z296⟩,⟨(R Z930 u81 81),Z3515,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u94 Z1549 94),(R u41 Z2174 41)⟩,⟨⟨Z403,(R Z3022 u57 57),Z403,Z403⟩,⟨Z1070,Z3665,Z1070,Z1070⟩,(R Z1737 u33 33),Z2300⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2476,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z620,(R Z3262 u128 128),Z620,Z620⟩,⟨(R u89 Z1272 89),Z3845,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1924⟩,⟨⟨(R u1 Z213 1),Z2650,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z773,Z3415,Z773,Z773⟩,Z1427,Z2060⟩,⟨⟨Z316,Z2821,Z316,Z316⟩,⟨Z967,Z3540,Z967,Z967⟩,Z1571,Z2221⟩,⟨⟨(R Z483 u9 9),Z3062,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1119 u24 24) u30 30),Z3697,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,Z1772,Z2348⟩⟩,⟨⟨⟨Z146,Z2522,Z146,Z146⟩,⟨Z658,(R u64 Z3280 64),Z658,Z658⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3870,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,Z1955⟩,⟨⟨Z251,(R u113 Z2720 113),Z251,Z251⟩,⟨Z816,Z3441,Z816,Z816⟩,Z1447,Z2076⟩,⟨⟨Z343,(R u64 Z2851 64),Z343,Z343⟩,⟨Z998,Z3586,Z998,Z998⟩,Z1594,Z2242⟩,⟨⟨Z521,Z3105,Z521,Z521⟩,⟨Z1168,Z3741,Z1168,Z1168⟩,Z1808,(R Z2379 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2405,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z565,Z3175,Z565,Z565⟩,⟨Z1228,Z3771,Z1228,Z1228⟩,Z1857⟩,⟨⟨Z176,(R u49 Z2587 49),Z176,Z176⟩,⟨(R u94 Z709 94),Z3326,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u89 Z1379 89),Z3902,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1995⟩,⟨⟨Z284,Z2754,Z284,Z284⟩,⟨Z901,Z3493,Z901,Z901⟩,(R u94 Z1537 94),(R u105 Z2145 105)⟩,⟨⟨Z388,Z2987,Z388,Z388⟩,⟨Z1042,Z3642,Z1042,Z1042⟩,Z1649,Z2271⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2435,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z597,Z3250,Z597,Z597⟩,⟨Z1244,Z3822,Z1244,Z1244⟩,Z1887⟩,⟨⟨Z192,Z2637,Z192,Z192⟩,⟨(R Z746 u16 16),Z3347,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1408,Z2020⟩,⟨⟨Z300,Z2804,Z300,Z300⟩,⟨Z936,Z3522,Z936,Z936⟩,Z1556,(R u41 Z2186 41)⟩,⟨⟨Z470,Z3031,Z470,Z470⟩,⟨Z1077,Z3671,Z1077,Z1077⟩,Z1752,Z2333⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2484 u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z627,(R u64 Z3268 64),Z627,Z627⟩,⟨Z1288,Z3852,Z1288,Z1288⟩,Z1932⟩,⟨⟨(R u65 Z226 65),(R u49 Z2686 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z804,Z3422,Z804,Z804⟩,Z1431,Z2064⟩,⟨⟨Z320,Z2828,Z320,Z320⟩,⟨Z971,Z3555,Z971,Z971⟩,Z1576,Z2230⟩,⟨⟨Z498,(R u64 Z3070 64),Z498,Z498⟩,⟨(R u94 Z1126 94),Z3704,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1782,Z2366⟩⟩,⟨⟨⟨Z150,(R u49 Z2527 49),Z150,Z150⟩,⟨Z671,(R u64 Z3284 64),Z671,Z671⟩,⟨Z1341,Z3875,Z1341,Z1341⟩,Z1963⟩,⟨⟨Z258,(R Z2731 u118 118),Z258,Z258⟩,⟨Z820,Z3447,Z820,Z820⟩,(R Z1471 u30 30),(R u41 Z2086 41)⟩,⟨⟨Z348,(R (R (R Z2888 u116 116) u118 118) u128 128),Z348,Z348⟩,⟨Z1009,Z3595,Z1009,Z1009⟩,Z1598,Z2254⟩,⟨⟨Z531,Z3125,Z531,Z531⟩,⟨(R Z1172 u24 24),Z3749,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1817 u97 97),Z2385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z573,(R u94 Z3194 94),Z573,Z573⟩,⟨Z1232,Z3780,Z1232,Z1232⟩,(R Z1867 u116 116)⟩,⟨⟨Z180,Z2600,Z180,Z180⟩,⟨(R u94 Z716 94),Z3331,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u89 Z1383 89),Z3908,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2000 u40 40)⟩,⟨⟨Z288,Z2789,Z288,Z288⟩,⟨(R Z908 u17 17),Z3503,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 Z1541 94),(R u105 Z2149 105)⟩,⟨⟨Z394,(R Z2997 u121 121),Z394,Z394⟩,⟨Z1050,Z3651,Z1050,Z1050⟩,Z1724,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2457 u16 16) u40 40),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z608,Z3254,Z608,Z608⟩,⟨Z1248,Z3827,Z1248,Z1248⟩,Z1900⟩,⟨⟨(R u1 Z199 1),Z2641,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z755,Z3392,Z755,Z755⟩,Z1412,Z2024⟩,⟨⟨Z305,Z2808,Z305,Z305⟩,⟨Z944,Z3528,Z944,Z944⟩,Z1560,(R u105 Z2199 105)⟩,⟨⟨Z474,Z3035,Z474,Z474⟩,⟨(R Z1094 u81 81),Z3677,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1757,Z2340⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2490 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z634,(R u64 Z3272 64),Z634,Z634⟩,⟨(R u25 Z1296 25),Z3857,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1942⟩,⟨⟨(R u65 Z233 65),(R u49 Z2693 49),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z808,Z3428,Z808,Z808⟩,Z1435,Z2068⟩,⟨⟨Z331,Z2832,Z331,Z331⟩,⟨(R Z984 u81 81),Z3561,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1583,Z2234⟩,⟨⟨Z503,Z3082,Z503,Z503⟩,⟨(R Z1144 u118 118),Z3712,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z1789 u33 33),Z2370⟩⟩,⟨⟨⟨Z154,(R u49 Z2531 49),Z154,Z154⟩,⟨(R (R Z692 u16 16) u30 30),(R u64 Z3288 64),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u25 Z1345 25),Z3881,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1972⟩,⟨⟨Z262,Z2742,Z262,Z262⟩,⟨Z824,Z3454,Z824,Z824⟩,(R u94 (R u89 Z1480 89) 94),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z352,(R (R (R Z2892 u116 116) u118 118) u128 128),Z352,Z352⟩,⟨(R Z1014 u24 24),Z3613,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1605,Z2258⟩,⟨⟨(R Z538 u9 9),(R Z3130 u57 57),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1186,Z3756,Z1186,Z1186⟩,Z1822,Z2389⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2425,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z580,(R u64 Z3216 64),Z580,Z580⟩,⟨Z1236,Z3794,Z1236,Z1236⟩,Z1871⟩,⟨⟨Z184,(R u113 Z2615 113),Z184,Z184⟩,⟨Z736,Z3335,Z736,Z736⟩,⟨Z1400,Z3914,Z1400,Z1400⟩,Z2007⟩,⟨⟨Z292,Z2793,Z292,Z292⟩,⟨Z923,Z3509,Z923,Z923⟩,(R u94 Z1545 94),(R u105 Z2153 105)⟩,⟨⟨Z399,Z3018,Z399,Z399⟩,⟨Z1057,Z3656,Z1057,Z1057⟩,Z1728,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2466,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z615,(R Z3258 u128 128),Z615,Z615⟩,⟨(R u25 Z1256 25),Z3831,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨(R u1 Z206 1),Z2645,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z769,Z3397,Z769,Z769⟩,Z1417,Z2028⟩,⟨⟨Z309,Z2817,Z309,Z309⟩,⟨Z956,Z3534,Z956,Z956⟩,Z1567,(R u105 Z2209 105)⟩,⟨⟨Z478,(R Z3046 u121 121),Z478,Z478⟩,⟨Z1105,Z3683,Z1105,Z1105⟩,(R Z1763 u97 97),Z2344⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2506 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z643 u9 9),(R u64 Z3276 64),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1316 89),Z3866,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1947 u40 40)⟩,⟨⟨Z244,(R u49 Z2700 49),Z244,Z244⟩,⟨Z812,Z3434,Z812,Z812⟩,Z1439,Z2072⟩,⟨⟨Z335,Z2839,Z335,Z335⟩,⟨Z991,Z3575,Z991,Z991⟩,Z1587,Z2238⟩,⟨⟨Z517,(R Z3101 u128 128),Z517,Z517⟩,⟨Z1162,Z3725,Z1162,Z1162⟩,Z1798,Z2374⟩⟩,⟨⟨⟨Z158,(R u113 Z2557 113),Z158,Z158⟩,⟨(R Z696 u30 30),Z3318,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u25 Z1355 25),Z3890,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z1976 u118 118)⟩,⟨⟨Z266,Z2746,Z266,Z266⟩,⟨Z829,Z3460,Z829,Z829⟩,(R u89 Z1491 89),(R u41 Z2121 41)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z2968 u57 57),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1029,Z3617,Z1029,Z1029⟩,(R u94 Z1634 94),Z2262⟩,⟨⟨Z546,Z3140,Z546,Z546⟩,⟨Z1192,Z3760,Z1192,Z1192⟩,Z1832,Z2396⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700083 ok700083)
