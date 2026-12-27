import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108203214782563847118569510) (lf 57349) (lf 57349)) (node (lf 118207768879239) (lf 3277077) (lf 118207768879239) (lf 118207768879239)) (lf 3825639445) (lf 114912858317001)) (node (node (lf 22541666164741) (lf 62129856929839) (lf 22541666164741) (lf 22541666164741)) (node (lf 6241361947) (lf 3211583) (lf 6241361947) (lf 6241361947)) (lf 516155) (lf 7986667543)) (node (node (lf 42333143965709) (lf 16712130775) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628540203047) (lf 3342687) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 16846135515)) (node (node (lf 6420178585566483398790) (lf 16577716415) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1351104630041640972) (lf 3383707) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 129207314800843) (lf 15101321423))) (node (node (node (lf 2483200005) (lf 62129454227497) (lf 2483200005) (lf 2483200005)) (node (lf 10330573011789929414664) (lf 3326235) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3825655831) (lf 132505178546321)) (node (node (lf 92918464454789) (lf 16040943823) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696870935) (lf 3293509) (lf 34636696870935) (lf 34636696870935)) (lf 8389091357) (lf 66526426882121)) (node (node (lf 86321394720901) (lf 113643491687329514818043960) (lf 86321394720901) (lf 86321394720901)) (node (lf 31338833174537) (lf 3457381) (lf 31338833174537) (lf 31338833174537)) (lf 963883583378350214) (lf 68725987057749)) (node (node (lf 97316511015049) (lf 141303956250849) (lf 97316511015049) (lf 97316511015049)) (lf 61027123585039) (lf 1495245658989821964) (lf 193520556818524))) (node (node (node (lf 1006706695) (lf 7181262891) (lf 1006706695) (lf 1006706695)) (node (lf 972861642219094152) (lf 3211559) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282290327) (lf 6241853525)) (node (node (lf 1006739467) (lf 16175194321) (lf 1006739467) (lf 1006739467)) (node (lf 122606218043535) (lf 3391821) (lf 122606218043535) (lf 122606218043535)) (lf 11732412989545260630046) (lf 136904298930391)) (node (node (lf 17043571204107) (lf 1702428837122228282) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716705222793) (lf 3482023) (lf 101716705222793) (lf 101716705222793)) (lf 12101532526851584983048) (lf 123709890928845)) (node (node (lf 46730922074117) (lf 3449251) (lf 46730922074117) (lf 46730922074117)) (lf 131404458746023) (lf 61028197556295) (lf 1153045214430691536))) (node (node (node (lf 11208351879) (lf 16175112365) (lf 11208351879) (lf 11208351879)) (node (lf 87421711769739) (lf 3408175) (lf 87421711769739) (lf 87421711769739)) (lf 3825541145) (lf 16443482325)) (node (node (lf 11476787339) (lf 139104933028021) (lf 11476787339) (lf 11476787339)) (node (lf 95119098552453) (lf 3391829) (lf 95119098552453) (lf 95119098552453)) (lf 11953940565910847266820) (lf 8265118743802991411352)) (node (node (lf 87420906365067) (lf 17249050875) (lf 87420906365067) (lf 87420906365067)) (node (lf 10994736881380318601226) (lf 3424633) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 972891882211803272) (lf 53332690034767)) (node (node (lf 954862087250813060) (lf 3178765) (lf 954862087250813060) (lf 954862087250813060)) (lf 132503030833297) (lf 122609573945487) (lf 13134604255219358924836)))) (node (node (node (node (lf 1106053) (lf 16577781959) (lf 1106053) (lf 1106053)) (node (lf 118209782210711) (lf 3211543) (lf 118209782210711) (lf 118209782210711)) (lf 3557072917) (lf 132505178595529)) (node (node (lf 40133852274697) (lf 61030076637231) (lf 40133852274697) (lf 40133852274697)) (node (lf 6241361933) (lf 3326271) (lf 6241361933) (lf 6241361933)) (lf 4228341803) (lf 14564384919)) (node (node (lf 42334217805837) (lf 16577781975) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218610196615) (lf 3473761) (lf 96218610196615) (lf 96218610196615)) (lf 12027736546106405347334) (lf 14967070875)) (node (node (lf 7600842271574581174406) (lf 1153058959534047422) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11611234469) (lf 1294366) (lf 11611234469) (lf 11611234469)) (lf 1053955576194228362) (lf 122610245034143))) (node (node (node (lf 9463472261) (lf 66528037642313) (lf 9463472261) (lf 9463472261)) (node (lf 10330573028832560971784) (lf 3522845) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 7986470967) (lf 8855378520966094717072)) (node (node (lf 110512261111941) (lf 16040911023) (lf 110512261111941) (lf 110512261111941)) (node (lf 52231030431759) (lf 3293511) (lf 52231030431759) (lf 52231030431759)) (lf 368669) (lf 66526963769429)) (node (node (lf 112710479126669) (lf 136905775554745) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920724715757726105608) (lf 3211625) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1646665) (lf 68725987057693)) (node (node (lf 114910844559501) (lf 3195139) (lf 114910844559501) (lf 114910844559501)) (lf 11142328850567594852366) (lf 13758980293) (lf 141302345490653))) (node (node (node (lf 1543626759) (lf 1925323) (lf 1543626759) (lf 1543626759)) (node (lf 972878684850651272) (lf 3408169) (lf 972878684850651272) (lf 972878684850651272)) (lf 1515577) (lf 6241820741)) (node (node (lf 1812062219) (lf 16174948529) (lf 1812062219) (lf 1812062219)) (node (lf 999903581552459926) (lf 3359055) (lf 999903581552459926) (lf 999903581552459926)) (lf 105015642808479) (lf 136903762043033)) (node (node (lf 25839664226311) (lf 16980599003) (lf 25839664226311) (lf 25839664226311)) (node (lf 828755251310133384) (lf 3195253) (lf 828755251310133384) (lf 828755251310133384)) (lf 119310502125765) (lf 123709890863261)) (node (node (lf 10182981059645284720644) (lf 3547567) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 8781442908838841073806) (lf 61029271330887) (lf 194620672491620))) (node (node (node (lf 13356032135) (lf 16980418765) (lf 13356032135) (lf 13356032135)) (node (lf 120407060603019) (lf 3162419) (lf 120407060603019) (lf 120407060603019)) (lf 94300641405253634983526424) (lf 16443416725)) (node (node (lf 13624500363) (lf 139104664461525) (lf 13624500363) (lf 13624500363)) (node (lf 99517413499013) (lf 3342681) (lf 99517413499013) (lf 99517413499013)) (lf 112713432342661) (lf 1794139)) (node (node (lf 96216999387271) (lf 17249050869) (lf 96216999387271) (lf 96216999387271)) (node (lf 102815948431499) (lf 3539321) (lf 102815948431499) (lf 102815948431499)) (lf 43435877294091) (lf 53332689936415)) (node (node (lf 30238650343447) (lf 3326221) (lf 30238650343447) (lf 30238650343447)) (lf 1080961229026328720) (lf 113813078204559) (lf 16443547845)))) (node (node (node (node (lf 1089541) (lf 66528037642343) (lf 1089541) (lf 1089541)) (node (lf 31337759301653) (lf 3408153) (lf 31337759301653) (lf 31337759301653)) (lf 12416622741) (lf 132505178595473)) (node (node (lf 79791760605869319544422404) (lf 132507192090831) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 121506572230797) (lf 3440961) (lf 121506572230797) (lf 121506572230797)) (lf 16845889723) (lf 16577650887)) (node (node (lf 81000834017453136196747268) (lf 1117028512710705334) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127004935774343) (lf 3162467) (lf 127004935774343) (lf 127004935774343)) (lf 127007486189767) (lf 9224371956933029609626)) (node (node (lf 1224988445433233416) (lf 17249050865) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11611185293) (lf 1638472) (lf 11611185293) (lf 11611185293)) (lf 51132458688581) (lf 14967038111))) (node (node (node (lf 10000375941) (lf 108807751488355205487820840) (lf 10000375941) (lf 10000375941)) (node (lf 101715094462601) (lf 3473695) (lf 101715094462601) (lf 101715094462601)) (lf 93696104730989123407757334) (lf 745557)) (node (node (lf 110512261243017) (lf 1974385) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551960982613777399822) (lf 3424585) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 11658900732827557789724) (lf 66526426865689)) (node (node (lf 112711552835717) (lf 1153058410315284696) (lf 112711552835717) (lf 112711552835717)) (node (lf 10920940896786378424328) (lf 3211631) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 48933166964745) (lf 105181121531399715726983196)) (node (node (lf 7674638247921714299016) (lf 3260675) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131404458762415) (lf 114912724033677) (lf 141302345474265))) (node (node (node (lf 4764917767) (lf 16846250187) (lf 4764917767) (lf 4764917767)) (node (lf 50029859676187) (lf 3522857) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 5704818709)) (node (node (lf 5033385995) (lf 68727597867093) (lf 5033385995) (lf 5033385995)) (node (lf 1351717) (lf 3490127) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 136903762026697)) (node (node (lf 43433863553039) (lf 16846250171) (lf 43433863553039) (lf 43433863553039)) (node (lf 32438747504683) (lf 3162487) (lf 32438747504683) (lf 32438747504683)) (lf 114912455598217) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3211529) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 12322848423038629232654) (lf 15705358564))) (node (node (node (lf 22541129293831) (lf 1135039063198040268) (lf 22541129293831) (lf 22541129293831)) (node (lf 120409073901723) (lf 3309875) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 5973401671)) (node (node (lf 24740152582155) (lf 1117027413064843444) (lf 24740152582155) (lf 24740152582155)) (node (lf 1368103) (lf 3195229) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 6376087627)) (node (node (lf 113811198713999) (lf 17249001695) (lf 113811198713999) (lf 113811198713999)) (node (lf 129204361715851) (lf 3277179) (lf 129204361715851) (lf 129204361715851)) (lf 50033081278475) (lf 12913153249393756520478)) (node (node (lf 30238650327047) (lf 3408145) (lf 30238650327047) (lf 30238650327047)) (lf 483383) (lf 122609439662223) (lf 7047274567)))) (node (node (node (node (lf 4630585349) (lf 66527500754985) (lf 4630585349) (lf 4630585349)) (node (lf 48929945329673) (lf 3522841) (lf 48929945329673) (lf 48929945329673)) (lf 16443154581) (lf 123709085556881)) (node (node (lf 92919001325703) (lf 132507192058031) (lf 92919001325703) (lf 92919001325703)) (node (lf 120956816408716) (lf 3547567) (lf 120956816408716) (lf 120956816408716)) (lf 1126004372998013082) (lf 1777753)) (node (node (lf 112709673787531) (lf 66527500640313) (lf 112709673787531) (lf 112709673787531)) (node (lf 819750800968704134) (lf 3309923) (lf 819750800968704134) (lf 819750800968704134)) (lf 127007083520135) (lf 53332555816989)) (node (node (lf 149534722342920) (lf 17248952545) (lf 149534722342920) (lf 149534722342920)) (node (lf 61026049810447) (lf 1966192) (lf 61026049810447) (lf 61026049810447)) (lf 1495245658989871172) (lf 53332690051161))) (node (node (node (lf 13221666949) (lf 7449960523) (lf 13221666949) (lf 13221666949)) (node (lf 119307280490633) (lf 3260709) (lf 119307280490633) (lf 119307280490633)) (lf 16577405111) (lf 1794261)) (node (node (lf 7379454317793297612932) (lf 24696987758) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 122606218076311) (lf 3244363) (lf 122606218076311) (lf 122606218076311)) (lf 4228309039) (lf 66526426767385)) (node (node (lf 7527046286980976582794) (lf 1153058410315055288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121824393) (lf 3375473) (lf 97318121824393) (lf 97318121824393)) (lf 57729259970569) (lf 123709890977949)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (lf 131403384971431) (lf 13758931085) (lf 1013431976714764496))) (node (node (node (lf 10134560903) (lf 16980467917) (lf 10134560903) (lf 10134560903)) (node (lf 50031738740763) (lf 3326251) (lf 50031738740763) (lf 50031738740763)) (lf 8120639541) (lf 14564368581)) (node (node (lf 10403029131) (lf 13724918087123332661300) (lf 10403029131) (lf 10403029131)) (node (lf 55528088969221) (lf 3227987) (lf 55528088969221) (lf 55528088969221)) (lf 46734412161093) (lf 123709622395033)) (node (node (lf 25840603750407) (lf 8389615733) (lf 25840603750407) (lf 25840603750407)) (node (lf 58827026554891) (lf 3277175) (lf 58827026554891) (lf 58827026554891)) (lf 7969930299079227113608) (lf 9298167940976811278492)) (node (node (lf 99516339626117) (lf 3358987) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849705) (lf 131405666967755) (lf 7047258149))) (node (node (node (lf 40134925950983) (lf 1135035764260307116) (lf 40134925950983) (lf 40134925950983)) (node (lf 981886983952621706) (lf 3178809) (lf 981886983952621706) (lf 981886983952621706)) (lf 833265998702641304) (lf 7986733143)) (node (node (lf 15944059559941) (lf 66528440279095) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239321546759) (lf 3211615) (lf 30239321546759) (lf 30239321546759)) (lf 1026937276964864197) (lf 6107521051)) (node (node (lf 96217938911367) (lf 16846348511) (lf 96217938911367) (lf 96217938911367)) (node (lf 1417261) (lf 3416479) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 123710025195679)) (node (node (lf 87421443301511) (lf 3522833) (lf 87421443301511) (lf 87421443301511)) (lf 1532087) (lf 8781587041621250719886) (lf 7449927719))))) (node (node (node (node (node (lf 90117) (lf 16577847527) (lf 90117) (lf 90117)) (node (lf 118209782161559) (lf 3293461) (lf 118209782161559) (lf 118209782161559)) (lf 434213) (lf 123709085573325)) (node (node (lf 40133852209157) (lf 62129856897103) (lf 40133852209157) (lf 40133852209157)) (node (lf 1946329101) (lf 3244351) (lf 1946329101) (lf 1946329101)) (lf 483371) (lf 14967054551)) (node (node (lf 42334217707533) (lf 16712130743) (lf 42334217707533) (lf 42334217707533)) (node (lf 10847144912192706764806) (lf 3375457) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 47834058006599) (lf 14832853147)) (node (node (lf 7600770206283894702214) (lf 1153058960071049438) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 1179664) (lf 97318390292621) (lf 97318390292621)) (lf 120410416439435) (lf 123710025097375))) (node (node (node (lf 4630683653) (lf 66527500738633) (lf 4630683653) (lf 4630683653)) (node (lf 10330573028832560988180) (lf 3375389) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7986421815) (lf 132506252353681)) (node (node (lf 110510650499205) (lf 16040943791) (lf 110510650499205) (lf 110510650499205)) (node (lf 34636696838159) (lf 3342661) (lf 34636696838159) (lf 34636696838159)) (lf 434221) (lf 48934106505241)) (node (node (lf 95117487743109) (lf 13872496543862660726840) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999399) (lf 3408231) (lf 57728185999399) (lf 57728185999399)) (lf 1035941177416278150) (lf 53332555767837)) (node (node (lf 114908697059465) (lf 1157563659344281824) (lf 114908697059465) (lf 114908697059465)) (lf 11142112669538808283150) (lf 114912724082885) (lf 193520556818520))) (node (node (node (lf 1543577607) (lf 13355992209000575352874) (lf 1543577607) (lf 1543577607)) (node (lf 972878684850667668) (lf 3260711) (lf 972878684850667668) (lf 972878684850667668)) (lf 16577388711) (lf 5973385285)) (node (node (lf 1812045835) (lf 16175194289) (lf 1812045835) (lf 1812045835)) (node (lf 122608365592727) (lf 3457357) (lf 122608365592727) (lf 122608365592727)) (lf 105015911243935) (lf 123709622509721)) (node (node (lf 25839664226315) (lf 1702428837122097210) (lf 25839664226315) (lf 25839664226315)) (node (lf 6789194545579406164104) (lf 3506545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532535098123534344) (lf 139103322218709)) (node (node (lf 10182836931263069331460) (lf 3457285) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 131403384938639) (lf 61029271330891) (lf 843877))) (node (node (node (lf 13355835527) (lf 16980517069) (lf 13355835527) (lf 13355835527)) (node (lf 102815008792731) (lf 3457327) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 14832803989)) (node (node (lf 13624270987) (lf 136905641205973) (lf 13624270987) (lf 13624270987)) (node (lf 125905692598437) (lf 3473749) (lf 125905692598437) (lf 125905692598437)) (lf 11953940565911115702276) (lf 9150593986187843240088)) (node (node (lf 96216999387275) (lf 16980599029) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (lf 1663051) (lf 53332690034719)) (node (node (lf 954862087519248516) (lf 3244301) (lf 954862087519248516) (lf 954862087519248516)) (lf 132503030800529) (lf 131405666967695) (lf 2007269)))) (node (node (node (node (lf 1138821) (lf 16577781927) (lf 1138821) (lf 1138821)) (node (lf 963870386017198214) (lf 3277079) (lf 963870386017198214) (lf 963870386017198214)) (lf 7852171301) (lf 114912858284177)) (node (node (lf 40134926016521) (lf 61029808201775) (lf 40134926016521) (lf 40134926016521)) (node (lf 10478164980977407000588) (lf 3350935) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3959775259) (lf 14967038151)) (node (node (lf 80999653353768227677749252) (lf 16577781943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005338443943) (lf 3490145) (lf 127005338443943) (lf 127005338443943)) (lf 12027736550504451858438) (lf 16846119115)) (node (node (lf 7600842271574514024582) (lf 1153056760510791870) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11611234445) (lf 1376296) (lf 11611234445) (lf 11611234445)) (lf 1053962173263995018) (lf 14967070879))) (node (node (node (lf 10000343173) (lf 66528037642281) (lf 10000343173) (lf 10000343173)) (node (lf 84122774184073) (lf 3359007) (lf 84122774184073) (lf 84122774184073)) (lf 3691307031) (lf 8855446076609906966672)) (node (node (lf 92919001391241) (lf 131407143362735) (lf 92919001391241) (lf 92919001391241)) (node (lf 10551816850382935736334) (lf 3342663) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1024045) (lf 53332287332377)) (node (node (lf 112711552868493) (lf 141303956299961) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378440740) (lf 3309929) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 57729259987013) (lf 68725718556749)) (node (node (lf 114910844559497) (lf 3219847) (lf 114910844559497) (lf 114910844559497)) (lf 11142328850567594819598) (lf 112713566560397) (lf 123710025179345))) (node (node (node (lf 2617368583) (lf 1925291) (lf 2617368583) (lf 2617368583)) (node (lf 1269787) (lf 3424553) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 7852499029)) (node (node (lf 2885804043) (lf 1153054011731607728) (lf 2885804043) (lf 2885804043)) (node (lf 999903581552459918) (lf 3408207) (lf 999903581552459918) (lf 999903581552459918)) (lf 12819292335) (lf 123709622493385)) (node (node (lf 43431850270727) (lf 16980598971) (lf 43431850270727) (lf 43431850270727)) (node (lf 828759099802173576) (lf 3277173) (lf 828759099802173576) (lf 828759099802173576)) (lf 110514274869385) (lf 139103322218653)) (node (node (lf 10182981059645553156100) (lf 3358983) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 8781505959783715651726) (lf 61028197523471) (lf 1892581))) (node (node (node (lf 7305658333200028598407) (lf 16980418733) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120409073885339) (lf 3195187) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 9003002018649834291348)) (node (node (lf 7453250302387237781643) (lf 139104664461493) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125905692565637) (lf 3359067) (lf 125905692565637) (lf 125905692565637)) (lf 125908377215173) (lf 6376104027)) (node (node (lf 113809185431687) (lf 17249050845) (lf 113809185431687) (lf 113809185431687)) (node (lf 129205167038635) (lf 3187075) (lf 129205167038635) (lf 129205167038635)) (lf 58829979623499) (lf 52232909873183)) (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (lf 1080961229026295952) (lf 122609439694991) (lf 16443547813)))) (node (node (node (node (lf 872488965) (lf 62129454243913) (lf 872488965) (lf 872488965)) (node (lf 31337759301641) (lf 3424537) (lf 31337759301641) (lf 31337759301641)) (lf 16443187381) (lf 123709085556937)) (node (node (lf 84122371432583) (lf 132507192090799) (lf 84122371432583) (lf 84122371432583)) (node (lf 86321998758028) (lf 3473729) (lf 86321998758028) (lf 86321998758028)) (lf 12550758555) (lf 14430036119)) (node (node (lf 81000834017453136398098436) (lf 2039929) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 100617059360903) (lf 3195235) (lf 100617059360903) (lf 100617059360903)) (lf 113812943986823) (lf 1810525)) (node (node (lf 1224988445433233416) (lf 17249050849) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 792728653582860428) (lf 1671244) (lf 792728653582860428) (lf 792728653582860428)) (lf 42336231399437) (lf 14966972575))) (node (node (node (lf 11074117765) (lf 108807751456828358694338600) (lf 11074117765) (lf 11074117765)) (node (lf 119307280507017) (lf 3522847) (lf 119307280507017) (lf 119307280507017)) (lf 12819308727) (lf 745559)) (node (node (lf 6198790635083801870468) (lf 202317723713640) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551960982613777367054) (lf 3457353) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1564735) (lf 66526963769417)) (node (node (lf 112711552966797) (lf 1153058410315284664) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168335525) (lf 3244399) (lf 101716168335525) (lf 101716168335525)) (lf 57729259986953) (lf 105181121517887267174711324)) (node (node (lf 936845489248256140) (lf 3285391) (lf 936845489248256140) (lf 936845489248256140)) (lf 131403519221903) (lf 14832771277) (lf 141302345474257))) (node (node (node (lf 4765048839) (lf 16846250155) (lf 4765048839) (lf 4765048839)) (node (lf 50029725442059) (lf 3244331) (lf 50029725442059) (lf 50029725442059)) (lf 66524279136297) (lf 7852433429)) (node (node (lf 5033517067) (lf 68727597867061) (lf 5033517067) (lf 5033517067)) (node (lf 29140078370853) (lf 3539279) (lf 29140078370853) (lf 29140078370853)) (lf 516153) (lf 119311307448473)) (node (node (lf 25840603750411) (lf 16846119099) (lf 25840603750411) (lf 25840603750411)) (node (lf 25841543503883) (lf 3211639) (lf 25841543503883) (lf 25841543503883)) (lf 119310502109321) (lf 139103053652125)) (node (node (lf 99516071190661) (lf 3260681) (lf 99516071190661) (lf 99516071190661)) (lf 97318524526737) (lf 12322920480632667160590) (lf 1876069))) (node (node (node (lf 40133315338247) (lf 1135039063198040236) (lf 40133315338247) (lf 40133315338247)) (node (lf 120409073868939) (lf 3326259) (lf 120409073868939) (lf 120409073868939)) (lf 136901614280873) (lf 7986683991)) (node (node (lf 42332338626571) (lf 1135041811574325428) (lf 42332338626571) (lf 42332338626571)) (node (lf 30239724216359) (lf 3244381) (lf 30239724216359) (lf 30239724216359)) (lf 117111747289221) (lf 8255168603)) (node (node (lf 96217938911371) (lf 17249001663) (lf 96217938911371) (lf 96217938911371)) (node (lf 1053944579064430763) (lf 3309947) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829174300683) (lf 12913148743045081579550)) (node (node (lf 47832447049751) (lf 3440913) (lf 47832447049751) (lf 47832447049751)) (lf 168229171806260) (lf 131405532684431) (lf 7047274535)))) (node (node (node (node (lf 1409392645) (lf 57731273269289) (lf 1409392645) (lf 1409392645)) (node (lf 48932092846101) (lf 3244315) (lf 48932092846101) (lf 48932092846101)) (lf 1098979476296204436) (lf 132505178579089)) (node (node (lf 110511187370119) (lf 16175194319) (lf 110511187370119) (lf 110511187370119)) (node (lf 990878240020267148) (lf 3178821) (lf 990878240020267148) (lf 990878240020267148)) (lf 483373) (lf 53332287348809)) (node (node (lf 95118293049483) (lf 13872496543863466164312) (lf 95118293049483) (lf 95118293049483)) (node (lf 1035927981128999046) (lf 3342691) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 127008023109831) (lf 68725718605901)) (node (node (lf 149534722326536) (lf 141304224751857) (lf 149534722326536) (lf 149534722326536)) (node (lf 34637770711055) (lf 2031736) (lf 34637770711055) (lf 34637770711055)) (lf 12249052438445024641036) (lf 1585320401457348696))) (node (node (node (lf 13221798021) (lf 7449960491) (lf 13221798021) (lf 13221798021)) (node (lf 119309428007061) (lf 3309861) (lf 119309428007061) (lf 119309428007061)) (lf 12819292327) (lf 1794263)) (node (node (lf 7379454317793767399558) (lf 202317723713640) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105014032031887) (lf 3260747) (lf 105014032031887) (lf 105014032031887)) (lf 4228309023) (lf 103971162662587912732344344)) (node (node (lf 7527046286980775231620) (lf 1153058410180837560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716168335497) (lf 3408241) (lf 101716168335497) (lf 101716168335497)) (lf 57730333745161) (lf 139103053766861)) (node (node (lf 15944596496389) (lf 3350935) (lf 15944596496389) (lf 15944596496389)) (lf 105015105904783) (lf 8117504253868195217548) (lf 1153045214564942040))) (node (node (node (lf 11208302727) (lf 16980467885) (lf 11208302727) (lf 11208302727)) (node (lf 10404369013426501156891) (lf 3391789) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339638497305) (lf 16443449557)) (node (node (lf 11476770955) (lf 13724936101521842143284) (lf 11476770955) (lf 11476770955)) (node (lf 10773348927599102173188) (lf 3277139) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 55530505183301) (lf 136904298930329)) (node (node (lf 43433863536647) (lf 8389615709) (lf 43433863536647) (lf 43433863536647)) (node (lf 10994520702001000833034) (lf 3309943) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 936859236700815496) (lf 9298154428528259072156)) (node (node (lf 117108525670533) (lf 3391755) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849681) (lf 122609573945543) (lf 7852564549))) (node (node (node (lf 13745036271621) (lf 1135039062795190444) (lf 13745036271621) (lf 13745036271621)) (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (lf 1116994424628740264) (lf 6376054807)) (node (node (lf 24740152582149) (lf 66528440148023) (lf 24740152582149) (lf 24740152582149)) (node (lf 56628540153895) (lf 3244383) (lf 56628540153895) (lf 56628540153895)) (lf 1026932878649892996) (lf 104576584825608357357895706)) (node (node (lf 113810124955783) (lf 16846348479) (lf 113810124955783) (lf 113810124955783)) (node (lf 3020251173) (lf 3473789) (lf 3020251173) (lf 3020251173)) (lf 129206509478091) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (lf 12483739828) (lf 8781650092566125297806) (lf 7986798663))))) (node (node (node (node (node (lf 90119) (lf 16040911047) (lf 90119) (lf 90119)) (node (lf 100615985488007) (lf 3326229) (lf 100615985488007) (lf 100615985488007)) (lf 434197) (lf 114912858316945)) (node (node (lf 40134925950981) (lf 62129856897071) (lf 40134925950981) (lf 40134925950981)) (node (lf 51129237020685) (lf 3277119) (lf 51129237020685) (lf 51129237020685)) (lf 483355) (lf 14564384967)) (node (node (lf 42333143932933) (lf 136905775440055) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912193109417990) (lf 3408225) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 56630151028807) (lf 14967070923)) (node (node (lf 7600842263877932630150) (lf 1153058960071049406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686315) (lf 1245208) (lf 11879686315) (lf 11879686315)) (lf 129206509461643) (lf 15101321375))) (node (node (node (lf 4630814725) (lf 66527500738601) (lf 4630814725) (lf 4630814725)) (node (lf 84628054252196339615170568) (lf 3391773) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4228309031) (lf 8855446076609906966728)) (node (node (lf 92919001325701) (lf 131407411798191) (lf 92919001325701) (lf 92919001325701)) (node (lf 52228882882575) (lf 3211591) (lf 52228882882575) (lf 52228882882575)) (lf 434205) (lf 66526426882073)) (node (node (lf 112709673787525) (lf 13872496542763149099064) (lf 112709673787525) (lf 112709673787525)) (node (lf 31338833158153) (lf 3506535) (lf 31338833158153) (lf 31338833158153)) (lf 1035945575462789254) (lf 68725987057741)) (node (node (lf 114910844559503) (lf 3162371) (lf 114910844559503) (lf 114910844559503)) (lf 11142328850567594852390) (lf 14027432139) (lf 193520556802136))) (node (node (node (lf 2617319431) (lf 1958123) (lf 2617319431) (lf 2617319431)) (node (lf 7969822186296669536392) (lf 3309863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16577388695) (lf 7852466261)) (node (node (lf 2885787659) (lf 17248952529) (lf 2885787659) (lf 2885787659)) (node (lf 855771350710796430) (lf 3490125) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819325103) (lf 136903762043081)) (node (node (lf 43431850270731) (lf 1702428286225432634) (lf 43431850270731) (lf 43431850270731)) (node (lf 828759099802173604) (lf 3539313) (lf 828759099802173604) (lf 828759099802173604)) (lf 12101532535098123517960) (lf 123709890928797)) (node (node (lf 10182981046451145187332) (lf 3482023) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 7010555477762724118670) (lf 52232104534031) (lf 876645))) (node (node (node (lf 11208417415) (lf 16980517037) (lf 11208417415) (lf 11208417415)) (node (lf 120407194837147) (lf 3506479) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 16443416773)) (node (node (lf 11476885643) (lf 136905641205941) (lf 11476885643) (lf 11476885643)) (node (lf 99517145063557) (lf 3178841) (lf 99517145063557) (lf 99517145063557)) (lf 117111747322053) (lf 9150562459341049888920)) (node (node (lf 113809185431691) (lf 139105067245789) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218878664843) (lf 3473785) (lf 96218878664843) (lf 96218878664843)) (lf 50033081294923) (lf 53332690001999)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 122609439695047) (lf 1876165)))) (node (node (node (node (lf 1138823) (lf 15503777959) (lf 1138823) (lf 1138823)) (node (lf 963870386419851398) (lf 3293463) (lf 963870386419851398) (lf 963870386419851398)) (lf 7852171285) (lf 132506252353743)) (node (node (lf 40134926082057) (lf 13503516619794991923246) (lf 40134926082057) (lf 40134926082057)) (node (lf 86322065875085) (lf 3375425) (lf 86322065875085) (lf 86322065875085)) (lf 12819325099) (lf 16577716439)) (node (node (lf 81000833945388945089052676) (lf 16577650871) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100616656707719) (lf 3514795) (lf 100616656707719) (lf 100616656707719)) (lf 12027736550504854511622) (lf 14698504347)) (node (node (lf 1187857) (lf 1126035162746568894) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 1409068) (lf 11879686309) (lf 11879686309)) (lf 1053962173398212746) (lf 14967038159))) (node (node (node (lf 11074084997) (lf 62129453998121) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462613) (lf 3408159) (lf 101715094462613) (lf 101715094462613)) (lf 7986405415) (lf 8855446076609772716176)) (node (node (lf 110511187435657) (lf 16040714415) (lf 110511187435657) (lf 110511187435657)) (node (lf 10551960965571011592206) (lf 3375433) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1024029) (lf 66526426865737)) (node (node (lf 95118293049477) (lf 136905775325369) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940888539839889416) (lf 3391851) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 40136939708425) (lf 51132995575837)) (node (node (lf 792713258540826760) (lf 3227907) (lf 792713258540826760) (lf 792713258540826760)) (lf 105015240155303) (lf 13758980237) (lf 141302345490649))) (node (node (node (lf 4764852231) (lf 16846282987) (lf 4764852231) (lf 4764852231)) (node (lf 17044376608779) (lf 3457321) (lf 17044376608779) (lf 17044376608779)) (lf 3825655833) (lf 6241820693)) (node (node (lf 5033287691) (lf 2007157) (lf 5033287691) (lf 5033287691)) (node (lf 999903581552427150) (lf 3440975) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819292319) (lf 136904298930389)) (node (node (lf 25840603766799) (lf 139105067032763) (lf 25840603766799) (lf 25840603766799)) (node (lf 828759099802157192) (lf 3309941) (lf 828759099802157192) (lf 828759099802157192)) (lf 114912455614601) (lf 139103053717709)) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715618958) (lf 61029271330831) (lf 1925349))) (node (node (node (lf 1122313) (lf 15369609389) (lf 1122313) (lf 1122313)) (node (lf 102815008776331) (lf 3227955) (lf 102815008776331) (lf 102815008776331)) (lf 136901614297257) (lf 1761367)) (node (node (lf 1155085) (lf 139104664330421) (lf 1155085) (lf 1155085)) (node (lf 1026919682362613892) (lf 3391835) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111478853765) (lf 6241869899)) (node (node (lf 96217938927759) (lf 16980549853) (lf 96217938927759) (lf 96217938927759)) (node (lf 129204227498123) (lf 3219847) (lf 129204227498123) (lf 129204227498123)) (lf 50032947060747) (lf 52232641437727)) (node (node (lf 47830433718279) (lf 3244303) (lf 47830433718279) (lf 47830433718279)) (lf 1080961228892078224) (lf 131405532717199) (lf 1892455)))) (node (node (node (node (lf 1409359877) (lf 62129454243881) (lf 1409359877) (lf 1409359877)) (node (lf 48932092846103) (lf 3473689) (lf 48932092846103) (lf 48932092846103)) (lf 12148056213) (lf 114912724066449)) (node (node (lf 92918464454791) (lf 16175194343) (lf 92918464454791) (lf 92918464454791)) (node (lf 990878240020267148) (lf 3506497) (lf 990878240020267148) (lf 990878240020267148)) (lf 16845856939) (lf 16577650839)) (node (node (lf 86321394720907) (lf 66528306077785) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005875364007) (lf 3228003) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 53332555817037)) (node (node (lf 1224988445433233416) (lf 17249018097) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1433647) (lf 1687630) (lf 1433647) (lf 1433647)) (lf 51132458688525) (lf 8265145767599913156766))) (node (node (node (lf 13221601413) (lf 1925227) (lf 13221601413) (lf 13221601413)) (node (lf 119309428007063) (lf 3178789) (lf 119309428007063) (lf 119309428007063)) (lf 12416639143) (lf 185823505596500)) (node (node (lf 7379382255801213173892) (lf 202317723713640) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 87421577519247) (lf 3490121) (lf 87421577519247) (lf 87421577519247)) (lf 4228341807) (lf 53332287234073)) (node (node (lf 7526974222789667537028) (lf 9445854497302812229816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919941079177) (lf 3285391) (lf 92919941079177) (lf 92919941079177)) (lf 57730333745221) (lf 123709890977997)) (node (node (lf 936845489248256136) (lf 3293443) (lf 936845489248256136) (lf 936845489248256136)) (lf 105015105904807) (lf 14027432077) (lf 141302345441489))) (node (node (node (lf 79187223900077411688054791) (lf 16980517099) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32437673615371) (lf 3260715) (lf 32437673615371) (lf 32437673615371)) (lf 3825639465) (lf 102762974726248130400518164)) (node (node (lf 80396297311661228071944203) (lf 13724936103172250566708) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 24741763391493) (lf 3162451) (lf 24741763391493) (lf 24741763391493)) (lf 21475344440) (lf 136903762026649)) (node (node (lf 43432789794827) (lf 1135045110511911098) (lf 43432789794827) (lf 43432789794827)) (node (lf 58827026571307) (lf 3228023) (lf 58827026571307) (lf 58827026571307)) (lf 119311039013001) (lf 9298167940976811344076)) (node (node (lf 117108257235077) (lf 3293449) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849709) (lf 12322920488879339945998) (lf 7852597349))) (node (node (node (lf 22541666164743) (lf 1080992568731861164) (lf 22541666164743) (lf 22541666164743)) (node (lf 981871590655615114) (lf 3359031) (lf 981871590655615114) (lf 981871590655615114)) (lf 136901614280857) (lf 5973401623)) (node (node (lf 42333143932939) (lf 2023543) (lf 42333143932939) (lf 42333143932939)) (node (lf 25841275035655) (lf 3293533) (lf 25841275035655) (lf 25841275035655)) (lf 125907840311429) (lf 6376087579)) (node (node (lf 113810124955787) (lf 17248936127) (lf 113810124955787) (lf 113810124955787)) (node (lf 1053944578930204810) (lf 3342715) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12175328519691929477130) (lf 123710025195727)) (node (node (lf 10256777044238889312262) (lf 3457297) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1499317) (lf 8781650092566125297862) (lf 7986864231)))) (node (node (node (node (lf 2483134469) (lf 66528037642341) (lf 2483134469) (lf 2483134469)) (node (lf 48932092846089) (lf 3277083) (lf 48932092846089) (lf 48932092846089)) (lf 1499191) (lf 132506252353737)) (node (node (lf 110512261111943) (lf 16175194287) (lf 110512261111943) (lf 110512261111943)) (node (lf 120956816359564) (lf 3195205) (lf 120956816359564) (lf 120956816359564)) (lf 483357) (lf 66526963769431)) (node (node (lf 112710479093899) (lf 13872496543863466164280) (lf 112710479093899) (lf 112710479093899)) (node (lf 1035927981531652230) (lf 3391845) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 118211393151111) (lf 51133398229021)) (node (node (lf 97316511015053) (lf 141304224751841) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585063) (lf 2064508) (lf 61027123585063) (lf 61027123585063)) (lf 1495237412451287052) (lf 1585320401457348696))) (node (node (node (lf 7231862348606289805445) (lf 8255266891) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 119309428007049) (lf 3326245) (lf 119309428007049) (lf 119309428007049)) (lf 12819292311) (lf 14631485652)) (node (node (lf 7379454317793767399556) (lf 24696987752) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 122608365592731) (lf 3293515) (lf 122608365592731) (lf 122608365592731)) (lf 4228243487) (lf 103972048106303450790821912)) (node (node (lf 7527046286980976582788) (lf 2056315) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716705222821) (lf 3441009) (lf 101716705222821) (lf 101716705222821)) (lf 12101532535098123534404) (lf 121510733389981)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (lf 131403384971407) (lf 1695823) (lf 1153045214564942032))) (node (node (node (lf 13355786375) (lf 15772262573) (lf 13355786375) (lf 13355786375)) (node (lf 10404369013426366930954) (lf 3522861) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 66524279119913) (lf 14564368533)) (node (node (lf 13624254603) (lf 139104933028069) (lf 13624254603) (lf 13624254603)) (node (lf 10773348927599370608644) (lf 3293523) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 42336097181701) (lf 136903761928345)) (node (node (lf 43433863667727) (lf 8389566557) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736881380318609451) (lf 3342711) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 972888033719779464) (lf 9298167940976408625308)) (node (node (lf 117110136348821) (lf 3490059) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 131405666967751) (lf 7852564517))) (node (node (node (lf 22541129293829) (lf 1957999) (lf 22541129293829) (lf 22541129293829)) (node (lf 15944730714125) (lf 3309885) (lf 15944730714125) (lf 15944730714125)) (lf 1116994424628740248) (lf 7986667591)) (node (node (lf 42332338626565) (lf 1684411688424226870) (lf 42332338626565) (lf 42332338626565)) (node (lf 56627600613383) (lf 3293535) (lf 56627600613383) (lf 56627600613383)) (lf 1026937276696404100) (lf 14967087323)) (node (node (lf 113811198697607) (lf 16846282975) (lf 113811198697607) (lf 113811198697607)) (node (lf 3020251149) (lf 3506557) (lf 3020251149) (lf 3020251149)) (lf 113813212455051) (lf 15101321431)) (node (node (lf 118208171548823) (lf 3195157) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 8781650092566125265038) (lf 7986798631))))) (node (node (node (node (node (lf 141837671120900) (lf 16040911015) (lf 141837671120900) (lf 141837671120900)) (node (lf 118208171532423) (lf 3162391) (lf 118208171532423) (lf 118208171532423)) (lf 958517) (lf 123709085573321)) (node (node (lf 22541666230281) (lf 62129856700463) (lf 22541666230281) (lf 22541666230281)) (node (lf 6241361941) (lf 3309887) (lf 6241361941) (lf 6241361941)) (lf 1007675) (lf 16577667287)) (node (node (lf 42334217674757) (lf 136905775308983) (lf 42334217674757) (lf 42334217674757)) (node (lf 100617059377319) (lf 3440993) (lf 100617059377319) (lf 100617059377319)) (lf 43435608825863) (lf 16846151899)) (node (node (lf 7600842271574581174410) (lf 1153058960070918334) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 95119232770189) (lf 1277980) (lf 95119232770189) (lf 95119232770189)) (lf 1053962173398221003) (lf 14967070927))) (node (node (node (lf 78582687194285503361908741) (lf 57731139051561) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10330573028832560988168) (lf 3473693) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 4228309015) (lf 8265082710607389065360)) (node (node (lf 110511187370117) (lf 16040911055) (lf 110511187370117) (lf 110511187370117)) (node (lf 52231030431767) (lf 3260743) (lf 52231030431767) (lf 52231030431767)) (lf 1024053) (lf 53332287332425)) (node (node (lf 95118293082253) (lf 136905775554777) (lf 95118293082253) (lf 95118293082253)) (node (lf 57728185999369) (lf 3178857) (lf 57728185999369) (lf 57728185999369)) (lf 1035945575865442438) (lf 53332555702301)) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (lf 11142328842320922066958) (lf 121509793849541) (lf 123710025212113))) (node (node (node (lf 4764803079) (lf 2056427) (lf 4764803079) (lf 4764803079)) (node (lf 972878684850667656) (lf 3326247) (lf 972878684850667656) (lf 972878684850667656)) (lf 9076653869361651826838) (lf 5973385237)) (node (node (lf 5033271307) (lf 17248952497) (lf 5033271307) (lf 5033271307)) (node (lf 999886538786652302) (lf 3539277) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819325087) (lf 119311441666201)) (node (node (lf 17043571204103) (lf 16980599019) (lf 17043571204103) (lf 17043571204103)) (node (lf 792726454291169416) (lf 3178869) (lf 792726454291169416) (lf 792726454291169416)) (lf 114912455614661) (lf 139103322218701)) (node (node (lf 10182981059645553180693) (lf 3514795) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 8781505959783715651750) (lf 61028197556239) (lf 876647))) (node (node (node (lf 13355901063) (lf 16174915757) (lf 13355901063) (lf 13355901063)) (node (lf 102814874558603) (lf 3522863) (lf 102814874558603) (lf 102814874558603)) (lf 66524279021593) (lf 14295802005)) (node (node (lf 13624369291) (lf 136905641074869) (lf 13624369291) (lf 13624369291)) (node (lf 125906229469349) (lf 3211609) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 9150593986187843141784)) (node (node (lf 87420906365063) (lf 16980599005) (lf 87420906365063) (lf 87420906365063)) (node (lf 129204361732267) (lf 3506553) (lf 129204361732267) (lf 129204361732267)) (lf 58829174317131) (lf 53332690001951)) (node (node (lf 17044108140551) (lf 3293453) (lf 17044108140551) (lf 17044108140551)) (lf 1080961229026328744) (lf 131405532717255) (lf 1876133)))) (node (node (node (node (lf 9262121092) (lf 1108016365720617126) (lf 9262121092) (lf 9262121092)) (node (lf 1253401) (lf 3326231) (lf 1253401) (lf 1253401)) (lf 12416622757) (lf 123709085573265)) (node (node (lf 79790579942186610048679940) (lf 16175194347) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 121506572230805) (lf 3408193) (lf 121506572230805) (lf 121506572230805)) (lf 12819325083) (lf 14967038103)) (node (node (lf 81000834017446539126980612) (lf 135805189939383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875314855) (lf 3539297) (lf 127005875314855) (lf 127005875314855)) (lf 118211393167559) (lf 16846119067)) (node (node (lf 9346855575561) (lf 17249050873) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686285) (lf 1425454) (lf 11879686285) (lf 11879686285)) (lf 1679437) (lf 122609976598687))) (node (node (node (lf 13221568645) (lf 66527500509225) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507029) (lf 3440927) (lf 119307280507029) (lf 119307280507029)) (lf 7986405399) (lf 712789)) (node (node (lf 110512261177481) (lf 8855513644349823500462) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551960982613777399830) (lf 3408201) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8388976669) (lf 48933972287513)) (node (node (lf 112710479093893) (lf 136905641107641) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940896786378440712) (lf 3441003) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 57730333745223) (lf 68725718491165)) (node (node (lf 936828446616682632) (lf 3252619) (lf 936828446616682632) (lf 936828446616682632)) (lf 105015240155279) (lf 14027432133) (lf 123709890961617))) (node (node (node (lf 2617434119) (lf 16040943819) (lf 2617434119) (lf 2617434119)) (node (lf 32437673631771) (lf 3506473) (lf 32437673631771) (lf 32437673631771)) (lf 8120639543) (lf 7852433477)) (node (node (lf 2885902347) (lf 68727597867109) (lf 2885902347) (lf 2885902347)) (node (lf 8191210140077751713934) (lf 3457359) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819226783) (lf 123709622493337)) (node (node (lf 43432789811215) (lf 16846250203) (lf 43432789811215) (lf 43432789811215)) (node (lf 1400875) (lf 3342709) (lf 1400875) (lf 1400875)) (lf 119310502125705) (lf 121510330736797)) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959233624260750) (lf 12322920488879339946054) (lf 1925351))) (node (node (node (lf 13745036271623) (lf 16980222125) (lf 13745036271623) (lf 13745036271623)) (node (lf 120407194820747) (lf 3277107) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297241) (lf 6376071255)) (node (node (lf 15944059559947) (lf 1135043461982748852) (lf 15944059559947) (lf 15944059559947)) (node (lf 1026919682631049348) (lf 3178845) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 125907571875973) (lf 6241869851)) (node (node (lf 113810124972175) (lf 1153060609606975708) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816082649227) (lf 3244411) (lf 102816082649227) (lf 102816082649227)) (lf 58829040082955) (lf 12913153249393756520526)) (node (node (lf 47832447000599) (lf 3375377) (lf 47832447000599) (lf 47832447000599)) (lf 450613) (lf 131406606491847) (lf 7449944167)))) (node (node (node (node (lf 2483101701) (lf 66527500755017) (lf 2483101701) (lf 2483101701)) (node (lf 31337759285257) (lf 3490073) (lf 31337759285257) (lf 31337759285257)) (lf 16443154597) (lf 132506252353741)) (node (node (lf 110510650499207) (lf 132507192058063) (lf 110510650499207) (lf 110510650499207)) (node (lf 120956816408724) (lf 3522881) (lf 120956816408724) (lf 120956816408724)) (lf 16845856923) (lf 9076798002144061472918)) (node (node (lf 95117487743115) (lf 66528306077753) (lf 95117487743115) (lf 95117487743115)) (node (lf 127005338427527) (lf 3260771) (lf 127005338427527) (lf 127005338427527)) (lf 118210990497927) (lf 68725987057755)) (node (node (lf 149534722342924) (lf 17249018081) (lf 149534722342924) (lf 149534722342924)) (node (lf 61027123585067) (lf 1835104) (lf 61027123585067) (lf 61027123585067)) (lf 51132458639373) (lf 1843297))) (node (node (node (lf 11074183301) (lf 8255299691) (lf 11074183301) (lf 11074183301)) (node (lf 101715094446217) (lf 3195173) (lf 101715094446217) (lf 101715094446217)) (lf 12416639127) (lf 1761493)) (node (node (lf 7379454313395251101828) (lf 202317723713640) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105014032031895) (lf 3539273) (lf 105014032031895) (lf 105014032031895)) (lf 4228341791) (lf 66526963769369)) (node (node (lf 7527046280383705464964) (lf 1121531563521802424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716705222823) (lf 3309935) (lf 101716705222823) (lf 101716705222823)) (lf 48933166948361) (lf 139103322218715)) (node (node (lf 936845489248239752) (lf 3318163) (lf 936845489248239752) (lf 936845489248239752)) (lf 96218744414351) (lf 14832738501) (lf 9445746397716005191888))) (node (node (node (lf 9597689991) (lf 16175161517) (lf 9597689991) (lf 9597689991)) (node (lf 50029859659787) (lf 3309867) (lf 50029859659787) (lf 50029859659787)) (lf 3825639449) (lf 14832836821)) (node (node (lf 9597722763) (lf 13724936103172250435636) (lf 9597722763) (lf 9597722763)) (node (lf 55528357437477) (lf 3195219) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 136904298930377)) (node (node (lf 43433863536651) (lf 2072701) (lf 43433863536651) (lf 43433863536651)) (node (lf 32438747488267) (lf 3252619) (lf 32438747488267) (lf 32438747488267)) (lf 972891882211819716) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3326217) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 12322920488879339913230) (lf 7047258181))) (node (node (node (lf 40133852209159) (lf 1135039063197843628) (lf 40133852209159) (lf 40133852209159)) (node (lf 981886983818403978) (lf 3424567) (lf 981886983818403978) (lf 981886983818403978)) (lf 136901614182553) (lf 6376054855)) (node (node (lf 42334217674763) (lf 66528440279127) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 8255135819)) (node (node (lf 113811198697611) (lf 16846348527) (lf 113811198697611) (lf 113811198697611)) (node (lf 1053944579064422538) (lf 3391869) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12175328519692063694858) (lf 15101321435)) (node (node (lf 10256777044239291965446) (lf 3490065) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1532085) (lf 8191291231262545068174) (lf 7449927751)))) (node (node (node (node (lf 4630618117) (lf 62129454227529) (lf 4630618117) (lf 4630618117)) (node (lf 10330428896601853558792) (lf 3293467) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825655847) (lf 123709085524113)) (node (node (lf 84122371432581) (lf 132507191861423) (lf 84122371432581) (lf 84122371432581)) (node (lf 1302559) (lf 3260741) (lf 1302559) (lf 1302559)) (lf 1024059) (lf 53332287348761)) (node (node (lf 112711552835723) (lf 13872496543863466033208) (lf 112711552835723) (lf 112711552835723)) (node (lf 1384489) (lf 3424613) (lf 1384489) (lf 1384489)) (lf 127007486173319) (lf 53332555767885)) (node (node (lf 114908697059469) (lf 141304224686305) (lf 114908697059469) (lf 114908697059469)) (lf 61026049777679) (lf 1495245658989871116) (lf 1585320401457348696))) (node (node (node (lf 1105927) (lf 8255266859) (lf 1105927) (lf 1105927)) (node (lf 828746454143238280) (lf 3162407) (lf 828746454143238280) (lf 828746454143238280)) (lf 16577454263) (lf 1744981)) (node (node (lf 1138699) (lf 17248952559) (lf 1138699) (lf 1138699)) (node (lf 105014031999119) (lf 3342667) (lf 105014031999119) (lf 105014031999119)) (lf 34638576082975) (lf 123709622509769)) (node (node (lf 1171471) (lf 68727732002907) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 3457393) (lf 101716168319113) (lf 101716168319113)) (lf 12101460469257547055112) (lf 139103053766813)) (node (node (lf 46731190542357) (lf 3424517) (lf 46731190542357) (lf 46731190542357)) (lf 105015105872015) (lf 52232104534087) (lf 1153045214564909264))) (node (node (node (lf 10134610055) (lf 16980517093) (lf 10134610055) (lf 10134610055)) (node (lf 10404369013426501148682) (lf 3359023) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 66524279119897) (lf 14832804037)) (node (node (lf 10403045515) (lf 139104933028053) (lf 10403045515) (lf 10403045515)) (node (lf 99517413531813) (lf 3342675) (lf 99517413531813) (lf 99517413531813)) (lf 55530505150469) (lf 9150593986187843240136)) (node (node (lf 81605370723245044522893318) (lf 1711436586065756252) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10994736881380184383498) (lf 3408249) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 972891882211819656) (lf 1826911)) (node (node (lf 117110136283269) (lf 3522827) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833321) (lf 114912858267791) (lf 6778560549))) (node (node (node (lf 40133315338245) (lf 62129856929871) (lf 40133315338245) (lf 40133315338245)) (node (lf 1946378253) (lf 3326269) (lf 1946378253) (lf 1946378253)) (lf 1531963) (lf 5839052823)) (node (node (lf 24740957921293) (lf 16712130791) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724199943) (lf 3318163) (lf 30239724199943) (lf 30239724199943)) (lf 1026937276964839556) (lf 14832853195)) (node (node (lf 113811198828687) (lf 16846151871) (lf 113811198828687) (lf 113811198828687)) (node (lf 3020201997) (lf 3539325) (lf 3020201997) (lf 3020201997)) (lf 120410282221707) (lf 123710025162911)) (node (node (lf 100615582834823) (lf 3227925) (lf 100615582834823) (lf 100615582834823)) (lf 466997) (lf 8781650092016033906830) (lf 6912794663))))))
set_option maxRecDepth 524288 in
private def p700655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec08688e10b1e322a628c09318a131263648c489a2f345c63d4d119a222e12426c84d1705346617883aa9a2b2c0c4e68a5f0755344e0b3800e991b0254646484d970e2e2422481b901da0a4c130870304c634645cd8d131a2a2e141fd8461099a240c5c58d1b0c7a1e4410489871316111c426830f12aa304c3e84d1b8cae24e268cc44908ca118c5c28b8b189e02ac0fe82491a2f195c31e4d1583720a4c131870304c211246898b8508c22e2c3308d170eaa34545c683dd05be0e4c2d9885d036605b41bb4d1785261c0c224866119e218f268ac4ab1739344e688863d0cae090c12481f918a12eae4c3898910062eaa688c6c91a1f07f41214d0d8756342e45c8d0994be2e0459c4d07836606dc0b08c509a0b1124330c6570cc224ea681c82b116934063ff830299ff06641d48cfd991e27ba449cb8f1126232a5b3c7e30fa1285e5b38b0d142d33ee57f8a1e99f3219c5c64cf7829e066267ac61d172133ce5c08a2a99e323846574cef939a27ba676c7531726040c6624cd184ba334431a4ceb97160c1c5c74ce98faa2362673c2f5074526b64d6800697ab0ea45ea83a299cb151429f87f10a19333e003825d199e26b2448c891112e1f42655ccab0f4528864dd8a2099c7286c12e4ce194f612c266fcaf30e6533765ab8ad899b707b41134cd9913a30341e341c5838a1d9c3d04aad95922e045564cbb9976072a310c6b50d6e2e445cd8621015e266c5de8bd299af1a2c4074cd5811a089a447c895111d334e4e38a9509a932ce659825d19a32b64667cb571435226e44d88ca999b31e426a4ccb897633263d08c7398e61352663c621172133164328b8c998725b46574cc194d20fca65fcbcd000d2b563c6889b0be907c625d81f1056507163d287a10c8e1d8c0e288998c6a27ec5b58ad49127226444988610fa132f61208437049132ee1f989fb19732dac5344cb79132224c3e84cb581622e2a57ccb6d15f132ce34f86ab0c6932c663788bc995f24cc343893a995b1e94655c19919532c24653cb4113e931b663689f4994b272454b427d84fa2e1c0dc80ed04960a4a651c32f142a29365a08a4c994321f44c44c9f92722e6a64ecc870f49326e4d38ad50c69326645c8c9798ae1e82447c88f0fa132564988b9a992724ec5cd4c7f8ebe31fc5cc4c919606323e5c08a5e991b02840074c8b8c6e18ec3aa4c898f42321e62b88bc990b2d0459f4c83844e32066348b0698ff1da45ca889b131131f65ca889b173131ee121824900b208324cac995173531e654a8c77938e2c2c3d24c758f3e31ce54a8c71961a2c2a637cb3f18db2d045494c6b952231a65b18a1298cf1df44c3898b109a2552632c6cd120d318e5a28c61865e29464e48a50920f241c49c4c5f8d86090a62ecb3f1171316e4e28b3f188d31665bc8b768147028c5c84c57967e2d045844c558dfa1c044c34c538dfa195c341863c98a3027c0074c4f8892118c625823e989b11242258249189702ac5c54c49920224e24f2c9b313c9311e41688bc988b13a42b04c438d9a24e2620c4390866261a61fc3f707f211e261ec63d185e1d145ce84ad170d30ee61d87bf0f7a1cdc3664c3b8ef21dfc3668c2f0f8130e63c088ad02e2183c2fe4c37895230d61c98b8c9867237c47088dd0c7a0fec5fa877d1202132c4c54c3192de238460d8c0d898a3032601c77d18052e8e5d1858d01d20f3a60cc949183130be3a187370c7930b63be8c2b9202261a60dc8dd18362fd44808984975b187c3a58bac9853187c36b855e984f1e044568988984b12a4435c86b1719308e2548bff05ba29a4610cb6b1469307e4c18bf511ba24c260ec4c51296261a60dc8df11ba18f45fa8c198eee262260bc7810c1e1eda60ac23f1709304e46e89329823228c4a389848f571b343d58949130d1b3636086cc981f260c4c5894b181b132c1fd4c0b92de24ec4a58bbc981309a414a4c0789ba13645e7c007179e18d2602c805130625944984c0392021a5a600c7bd0f821a0c3bb86cd8d9a18f25ffc4a5093a0fca5fec16902c6003a5fdc06d010e02245c58b9107be232c42b886110ce2fb43e88805100e156c1a38659007613fa5e2c3e317892fe642f88550fa12fde494834c97eb228c45487d097e7233c4924bf18ac2157c27384e90fa214640074bef8c262edc2b0855f0f6e1394345863c97db21142b0855f0fca2fae40287d097d32c145f3cb7915812f960b881b097c70b5c1c04be1924a247c40888fc97bf18443ce87691729218e5ce886317252f765cc889d11952f6e58c87c897b32dac5a34bd78e6a18f25eac7f906052f4e5e388ca97a3001c4db89b4976b2ed40038bcf95b62f3659a89b0979723d44c14bc98e4e1ca442ccb9310b22e725e3c845069a0d2c3f388070fa12f065e087a4978b215442f87d1178722544654bc1960a28965bc8a24977f1e8c5158b811605241649d893911c224141fd4bbd88e611b41fd4bbb905224925dcc82b12492ede35f86cb0c792ed638c87230c692ece39487a497631b5c36d8b91170a02341144baf8c96236a5d6c6d7133a1f025d5c44503fa2442478c669083223c2185cb8b06162e3a5d4c60109d217d42be800e86930d245c54ba790521acc29e4ba58a1e13ac31e4ba381c616325d0c5f50bfa038c2c54423924a246c21188fc973f151429e80470a19) (q (ReplayFast.packedGroup 6 0x11ec49488c11309364e1fd846f11df219443088ee9b2324743fe83049b1f140c35089250a8636364e28b6499df06546778ac887ab0f545cc4d8b860a0fcc5208b6d14d53626121824900b2361e014800e814b0264052800e9b0b090c5c247838f061ee26c1c5650ace352631a87c91a922b6a498c9a112613606039807f000d35fe3c2898899a7334c4fb4d7d8ffe1fcc2a148c991922e626bdc1f7044d2f661a983a8940f07dc46d8bd9140d35e62b28569180e16826bbc5a117ce27c258bcb170f912c5658a87c89aeb1e0c5ca4d738a06175a3a6c1b3036e0584646473b8e9a1cec31e4d718136029c0074d6f839626de4db8a029adb14340038aa516da26a26b5c08b033129ce539863513762b7a4d5c3f314d626ac54084c09ad329bc1f94d67800e057c4d48b6d13d5359624d83f29ac720b42a24d61880227ca6afc15103312f365e683f297cb0f5c5f24d5d90fa133c11f4d5b91c2356616f841a9a87350c2be857b0d8a2fc26abcc5d1525355644c81ca9a6f001c69b81ca9aa709b424c4d1382c2344a6a8c8a5171d28ce4e48a329373001c4dd89b89a9f26ac55244c989920fea6a6c8871171352e1f987c914de352659a8b169a8715f42bd857917e22ace368863c94d32f6453449c5938a2aca69dc0c109a60aaa69cc4cf0f260b325e6c007179a29ba1e5c3cb171d1116222820a9a67098414a4d279a4e22ea62ec9c518b9349e48d87f50845345e44388ba815702ac687c3d7134d33e60dc80b09633181451549b5936a2bfc58c4c5b98b62c22676c6d511be19aa624cd29151930ae36a88df12752dde25e8d16959f28c410bcb41159d01360268216967f1b7449c855f048a111434a8513041928ae0b781ae937b280c57f8b4c935f1da415849a782da06b210bc283042d1d66583840196c62ac210bc1b9021b03b4058c29d170d013608680b1009a343c10b4307896612f46158b88847f0f441e683cb060e0d8c1fd421788ca2e6c224823f170d070e43e88b8809b2e5c08680b1042e013410d87130f4a2c244e289f503322cfc58289bd16ee2b042268401173a34ec4d384ad0182006c0e587590385269e69c89e08eb3194432986311172257c2cc849f106e171c1f9857714da2d5c55c404d973201343ac8b8701fe33123acc44908ca2e6c11fc661135d01365cc804d04f603fc67c8758809b2e645ce844908ca2e6c3308217043611343898401172e01342c7801b0f4a2c2424f89c507e627d45348199134e03044f081c389560442026cb97173a1c4c00d8b930eaa03cc37e86ff0f4a2c1c5848d3b093e27044e281cb07e62ac44fa865114de06644d9813f1362001c026814b029214fc5ca8b8f1722227c30485fa81632e5c0868713089206e45c28d33189233b45cc8d271736070c0808b930e9a1cec31e80b11722071641481c4816302c43638248838b1acc64e41c3889e2e143898401089209f400d81b901da2e1c0e187510ea61cfc4fd8b930c7a269c07981c5134a29a45818b09000e0fcc4e689c5007e28ac4fa8b3f047e351c5c880b10d8e09146a181e51712051c1554d47905222f2693cd0f170a11246938b8699db343c6764d4180e634d60a581989a2f22745c74ced99da2e1a687c0ff02023502624c283189132e623483f3197229e2624cb9d170e345c3a7873d189218f211fc4b3096e2e240fe8791059a08fc09f806d03313126200801b038627ec4d38a69189234d20e2cb8503721e940e286991a1e2e226a2c0730a8601340cc4c49970a11246244d178802006c0e189fb134e29a45ce80ed1a2e34d65cd844f1a69350e12480a5001e09841494d17970e11240dc86611a2e1d52699cb8b050634ca6a0cb9310df21bc5c64d3f833234f665487a09a7727ec69cc9a714d234d2690cb931a422e3269bcd2313f534d624f83f29a67118c5cd8b8508922e1c6998d278ea21cfc6934d338802112c00d81c313f6269c53483f3093e2e72086c283021930ae3c88c2a9a630fcc4dd8a728ebb1a0c34782448eb31d7431c87589a5f11fc1fd4d2d91320722695cb031a532e045644d27989218f2692c00713c2348e5b589a49a43219c5cc4d1f848631ec22289389a37221c683c7a51a0b315c45c4cf19176315c3d24cc3938a2cfc45e4c4d9a0e024c0db49af8e7e330c31e436786ce2e3a483c2df11ca0e4c426c84b0fa108460e587c913f62dac588410d970e06e40768d17189a11945cd8d050c7a1124661884d189a26bc1fc8b97089a084410d84651736341431e8217053e2e1c3898401089206e40768c8b120e163c3628b910526043413c49af889a084410d84651736341431e8901042e2e1c22481b901da346c14989390d0633c44d783fa9a372e5c682863d0e26240414f8b87080206e40768c8b0b1e346c362868317220a4c0868279135f125c2478986821b09f400d80bf021a27844f189a7135e269453489ff000e0fcc0e584b70ca21e945818b07139a27045158ab10556013429f4d1d8bee2e5268dc449127131365c18b87170a06e40768c4d08922e6c2318c4f171602ac12486570d1218f468bc703052531365c38b85109a0a7c22481b901da0a4c3818c4d1206346c31e86c90406090a626c4010036070c4ff89af13c627ec4d38a6917062e1422481b91a2e1b2448082430492313449a8201013e0fcc007847f017e) (ReplayFast.packedGroup 6 0x1e9e3d38b968f2b1e5c14f85bd0f291e265c4878917291e3e5c4878f17291e4e5ca879317111e2e3c58b8885830b045c447858f0a2e5a6bacb971aea2e223bfcb890efe2e5a3bccb890ef22e5a3e0c7c1172d1ee63dc8b968f6f1edc5cb47bf8f7e2e5a3adc95704f6163c3ad4c3b97122e6c5ce8c3b172d229645288ab0fa10a763f284fa824f2e0c0938b8c8483073c1fb86390ea223b414b829d0cd603642768d71001e09e40fc82409277263c470893a9c371adc23287a512462c1c5b0cb6316c110fe4c4843f13051d4e5ce8753172525be4c3898912de23fc46e8e19908a1f42559c94712922acc46e88df0fa218f43628904956732bc5598c0a9c2f1d2c3c088ad1862252c4a48bbd18661b3449a897b1c210b261648247059a037c6b84e158d9e1b0c31e4e138116021c5c886d98db22e12708c9891832252c5de8c331275383e044819a9c1b251c45089889c171efc3e0877b185d382636b86db172202245c24e07829e065a677ccef0bad365e28586351b2e2a92702c471039e0922700c99f185e1ef24fbc1411c01271e4fb832f138e293a701c229142e2492700c0ef049a064406a89ef17022762533c2f705ea26d22fbc57d0bed27264e48a6690bb21745c64dff8af617da6fec50f0bed37ee0dc8df984822e126fbc8bb1beb065c6f9cb431be32c344fb4d8791a2234c5394bd781ae361a3a0c74117ad1cd630987bd0f7e1cd45db42c59bd601941624def836e049468981b494e729cc1f94ded8d6e1e8a6f5c2c505961a3c1054de99a120ea26f3c05701c2003a6f2c06d0695378e1a58345005a0bba6f0c0871bbf1adc65543cd8f9e0c541e383cd01c20dd26eec46309a9376e69e819a989b31345c44dd9896612f46ebc2c5171104d601481348cc319845cd4dd587ea11c463d4dd382e609b426182ca9ba312cc25e8d9b9b362e3a626cc51022e31326e7c2291b9b272450c4dcb934224ea127c24f049a2f325ffc1eb17fd2d465b58b5095b72b6c31a4dc9881e0bb2163c2c7171124c61648b88816f02dc3a28b870c6e30bc4984cb5996a2e126e3c1eb0d4a089a6e2c0e3001d370e6268b889b830cfc0cd4c21801630826dfcac316822dea55ac9c7156936ae3068daa8f0b1e145c44dbd973623fc40748e391c62e6a57cc6350ee22be456b4dbb8a0a205c2a14db389b616826d2c4651b31308600680b490cf219c4654bff8c6a2b6c59a81e71362001a556c5d7155a150a557c4db1b2616845f38aae962f17546ce85d690cb30845a840b7816e21924e0c96f173921964328b86936712cc26a493994e62ffa432c865126312b45ce48ef973623fc49c486790c2223a1e4c4b305370f345c74243934a001a05dc00b001a02e205bc24310ce266405b860d1b5636943e040b78486219c5c1829b11de266405b8029001e016c02c863900da2e541e480bb051a19ac3678da5170a0f7c6de8931171209e4249848f078a357c5c7493190ce2e0c4988785059924c6076806d0c3b12cc6cc40bb817602dc14d8029001e016412182c50966219c5c188ef133203b431c806d052e07445c28dbd1b3113265c784c3099102ee5ca824310ce2e0c14d8b171722266407688ef0c7201b45c4814f052e06e40e8865d170a02ec3dd8dbd032627cc4e08a1304521ae45cd893112762ef44bc8981071612621e4cb17053604cc01489b2872711bc23a83fa867f27244fc429b9b7623146dd86170c3a23bc14d8b850d9e0744335802f13650a6e31c824310ce36ec30e820f01760f7c05b83c906760cfc6df839310ae23041b18db3079a0fec0ee84cf04f20a6a6dfc3df0726215c1bb849305310f266dd861d172218e4477824310ce083c05d8dbf17361ae45c18dbd0c1a2e5405b83c89abf12f46698cf687930f7c036829d0372076c114800f1426016c4e0834513e623041c483c91abe2e3a6dfc6cd127536f66d784650d9a2e6a6ddc9990f82197414e4db987be232a6dbc0a9013a003a6dac05d0a4136ce1fa83f9086608fc1bb4db187922e3a6d7c44908ca324a6d6c5f70bfa213c2c54dab87be36a646588611121369e1148c6b09a90f3e1e78b8e9b4b18e45db86cf0175219e0938da4848702dc02b800f005600a414e40b7823602dc1218623052a19744334243823602dc121800d001602d458bc61d0c722edc433c9990f81090e0e88294816f046c13380b707f6077414e40b78236219c06f8da50c72090c58b800d001602d423580b68487219c08d80df1b4a18e41218b17976e2c5a121c00d001623bc05a80b70d9e074412183df0cd6110427d82e30689369631183e103652c5e4cc800d001623bc58b866b03a21f0430e862301692c5e3e0800b0c3a26ce43084fa817b26cc58b40bb817a002405d48ef91de19a414e4da383ee368631a8a091b2f2db456b49b58f9226d40034d938d72208c2a248ef9b2600a408d800f00ba049c32d866511de365a523c41705d923be47780290236003c02d839107be0d12477c0290236003c02e805b0826196c430885711de1f444d08929101e23043e049bb9376291a6cfc3f303ee29ac5b68a08939b064c4f789cd1592175c2ea85051b3b140c6c14d9b86c60f126ccccd30335365e05e861d0aad364e014811b001e19a432d80991b1226646c94d95897a0ac26c9c65b0f8219a414b84131b26104c1fc848f092e))) (q (q (ReplayFast.packedGroup 6 0x22fc5cc47b58f6a2e5a462c8c517311ec63d88b96932b26545cc49979736265c5cb499d97362e744ce8b9692d325a45ce4993972e264c5ce49a197322e6c4d08b9693372e645cd899b1739263e5cd898f173926465cc8991173924ae4958b9a93332e644cc8b96933f2e645cb899f1739231e4638b9891e3244c47846e5922614a410786e49347244c4ab88b10f2e268a177c37905dd04f61bc827b031a163c09e48af971e2ff45c143ed86f20c7c0c688b107d904e613d83790b1e063409c45258a521492293c5bd0a4d148e2de85290a450e561ca88b10b7a22ba5fccb9917f22e725facbf5171d21ee1bc89571162163c43d487192ae22c42c7887090f3255c1bc858f10f121ce4ab8379116221ca479c95711e513ee2c7852909f517e62fc8b9498332e7460c8b96878f0f1c5c74bf197222fc45c94ba18b1e2e845ca487586f2163c458887492ab255c4aa487792ae163c1bc88b110ed30b65cd8c2d172d309e5c78b95184e2e5a13bc27b04ed09d614f827b04e9303e5ce8c0f171d307e5cd8b8f183e2e72602cb9d180a2e6a608cb8f18222e723d5cb9b173a1eac5cb4297852e2e1a149c293170d0a5614a8b8685330a645c3437586f20dd21b9c39506f20dca1b5c36b17190d9e1b38b8c877b0ef45c74385870a2e321b6c36d17190d965c68365171d0dbe1b78b8e86e30dc45c7436986d22e321bbc39506ed0f0e1e18b8e87830f045c743b7876e2e3a1dcc3b9171d0ed61da8b8e86670ccc5c54335866a2e2a19dc33b17150c265c7830917150c6e18f831a862f0c5c5c7431186222e2a1d6c3ad171d0c761ca831c862b0c545c7430f861e2e2a186c30d17150c4e1898b8e86730ce45c54337866e2e2a18cc395063e0c62488c9131221083614f820c8417083c1054c0d981a2e3a23cc20f063e11e223ec913041e11f223dc913063e11ea1b1cb8f06c62e3260ecb9d183a2e3a4a6c94d173909ae1358b8684e309c45c442bd857a2e22262c4c5171d0eee1dd8b8e877f0efc5c743af875e2e3a161c2c317110afe15f8b8885770aec5c444d1872a0a7c26844cf9712133c5c744c7898e2e22261cb8909862e3a601cb9b18062e5a2fac5f5172917f62fe8b948bff17fc5ca4c39972e2e0c5c78c39172913d627a8b9289cf2e4c2738b908b7316e45c94ba997262e545d48b9089e313c45c945478a8e2e42272cb9309ca2e42279c4f3172513e6294858f09f116c62d88b9289db13b45c844e9972613a45c844eb89d62e42277c4ef172115462a88b90869b0d345c54935926a2e6a124c249170909161228b84848f091c5c24bd397162f4c5cc4937926e2e6a499c933173515762ae8b90920b2e6c4828b9c8ab7156c5c845618ac22e422afc55f172130a65cd8b91170630a45cb45578aae2e42605cb9b1716302c5ce48cb91962e62618cb9b171e2e746188b9690d721ac5ce40b9841e14a418f80b88c5316f445885290b1e063431446258f2e16f42c788b10a521892313c797031a163c29485bd0c4d18b63cb88b10a52163c0c6862c8a97152c5c8409d972202745c540af97222e0c0578b8a834f069c5c141a383462e0a053cb91014e2e1211bc237170908ce1198b84815b2e445c180ad1709028e0518b82813f2e0c04f8b8481532e440548b8a996b32d45c840a1971602845c14095970602545c541ab83562e0a059c31f041e063405940b5831a083c29480b487cf0c7c1ca837911620f9a176c31f05d92ec65cb8bb11735169e2d38b928b5716ac5c945858b0a2e522c4c5bd0b1e16222c5c58f0b152e8e2de8ba3171d16362de858c8aff15fc5c945a98b522e4a2c1c583172916b62d68b928b0f16f42c785868afb2e4c2be8b948b47168c5c945a58b4a2e4a09dc37904f6163c09d413786f2163c0c68136830716f40c6829f030506061ca829f031a06020c2c3950b7a06340c24187872a0a7c0c685bd030d06b60d68b8285970b2c5c442cf859e2e22166c2cd171106be0d78b82836b06d45c145fb8bf62e5227fc58f09fd078e13d81e283c3083c0f044fd8a5213f2362cb910d8a2e6a360cb970d822e6a103c207171108261048b8883fb2e240fe8b8490df2e4c4378b9c87070e0c5c6412d971a04b45c34127824e2e1a095cb93170604ac5c643dd971a2e2c1ee8b8287a32e3c5c683d1171504c65c681311725048e5c1812317190f4e5c68b8307a62e3a0c5c3950b7a0a7c0c54189872a0a7c2de818d03110fa61ca88b1031a0de41f443e5872a0c7c0c6837907c90fae1ca831f031a22c41f541b383662e0a0d8c1b1170506de0db8b828b6716cc5c9412f972604bc5c3460597262e0c3028b948c072e4c5cb8603172916be2d78b928b6b16d45c9411f9726047c5c64119972604645c14125972604945c1461597222e0c30a8b928c332e4c5cb86191705218e4318b988c2f2e4c5cc8617172d186e5cc8b830c362e4a366cb9b0d9a2e5a3a9c753170d16de2db8b928e872e5c3a18b9c8ea32e743a88b868e972e1c5ce874b172d30be5ce8c2f172d1ebe3d78b968e9f2e4c3a78b868f531ea45cb496b92d62e723d9c7b3172d1d1e5c98b970e8e2e723abc27b0b1e1e5c3ab473f973a1cfc5c3473d97261cf45c3474997262e1c3a48b968eab255c3cb858f0ea91e363c68b948ef72e543bd8b968efb1df45cb47918f222e223bbc777172d) (ReplayFast.packedGroup 6 0x2e245158b949a1f2e2c5c78b831a1e2e224d3cb83171e269c5c44b1997262e545c18b191711344e5c68b8b171235745c74d1197360a7c68f8b8499eb2e6c6888b888e772e4c39d8b9c98f72e0c6898b88967f2e6c5ca8b91053e2cfc5c24c3d987a2e5a633cb85053e31ea56acb9915aa2e52622cb93188a2e424abc95718ce2e5a5eecbdd171d224e5cc8893171932f665e8b848c432e645c58b9d0c422e0a44dcb9911362e52621cb9b18862e5a657ccaf1735317e5c28c5f172d30fe18f820f187d33665cc8cd9171d322e3cb858f12ae322a627cb85189e2e0a5fdcb9917f62e32453c8a7172922ae5ca88ab171d22a64548b8e912b22545cc4c25984a2e72663cd51172922864508b949147228c5c74947928e2e72147c28f170d07660ec8b8683bb07745c341db83b62e1a47fc8ff1735098e5c38263171109965c38265171123a64748b9c924f249c5cd4bf797362fdc5c5492992522e6a472c8e5173523ae4758b9c91bb2e6c46e8b9c92cb25945ce42b5856a2e2215cc2b917110ade15b8b88878b0f145c7490392062e6a102c205171123865cd88e1173923b64768b9c91cf239c5cd4279853e09e20eac1d5170907365c281cd170d07465c281d1170d073e5c381cf1709075e0eb8b8483a7074c5c2420384062e120fccb8503f22e22115c22b170907ee5c281fb171111ae5c5846b170917ce2f98b948bdf17bc5ca45dd8bba2e5228ac515172114465c885111729146e28d8b94920324045cd4c1b973a2e6c5cb8c1b171d25264a48b9c915b2e544568b8e98672e6c5c78b9718662e724a5c94b173913362668b888997132c5c7492f925e2e6a496c92d173511b65cd846d171511be5cd846f170911ce5cd8473171511c65c28471171511d65cd8475170911de5cd8b8b08ee2e12118c231170908b61168b84846b08d45c24bad97362e445ce8b8717062eb45cb46dd97222e6c36e8b8485d70bac5c642e3971a0b8c5c542e785ce2e2a174c2e917190cf619e8b8a8ab315645c84c13973a304c5cd4345868a2e2a1a3c34717150d0e1a18b8a85bf2e2c16f8b8c85c32e341708b8a86970d2c5c542e585ca2e2a5decb9b177a2e2a625cb8518962e0a5e1cbc317312f165cc8b8317162f145ce41ff83fe2e1228bc517172108061008b848a3314645c8451f8a3e2e5204bcb91012e2e0a04dcb9101362e1204ccb8501322e2a049cb8501262e0a133c267170d09b61368b8884df09bc5c44261970e09845c443b387662e3a2f4c5e9172917c62f88b9482c72e3c0b18b8282d32e3c0b48b8282d72e540b58b8282cb2e540b28b828bc7178c5ca417d972a05f45c74177971e05dc5ca4161970605845c44173971e05cc5c44179971e05e45c441679706059c5c4417b972a05ec5c44175971205d45ca416d97122e3c0b68b828e8b2e5c3a28b8691bf2e6c46f8b9c8da72e443698b848dab2e6c36a8b848d9f2e143678b968a4316f429485208f032e5c3c08b948a1f2e542878b908b0316045ca457b972a15ec5c945e78bce2e522f2c5e5172917ae2f58b948bdb17b45ca45d98bb22e525d2cb95174a2e42289cb910a262e5228ec51d172905c65ca8b8f02e22e0a44bcb95112e2e6244fcb951732227c5c7417f972a2e3c0bf8b8882df2e545c1816f171122765c7889d173106960d28b8287630ec45c7434186822e2a0d0c1a117050f5e5c78b8b07ae2e0a1f0cb8d17060f845cc43d5971a0f545c743d9971e2e641ec8b8a87c72e645c583e317050f6e5c78b9907b62e0a1efcb8d17320f7c5c54739972e1ce45c34579972615e45ca47878f0e2e523bacb950eea2e5a134c269170d30266048b868b7716ec5c94bef97262e5c5f78b90982f2e5c5c18c17172930065cd8c01172d1eee3dd8b968f7b1ef45cb423b84762e1211cc23917091b665c886d9172d08be1178b84847b08f45c246c7970a1b1c5c846c9970a1b245cd46c3972e1b0c5c246bf972e1afc5c84bb797222edc5cb45558aaa2e422a9c5531721153e2a78b908db72e6c5cb86db17091b465cd86d1172115262a48b908d972e5c3658b908daf2e445cb86d717351b863cb820f0a521b82373c7970a52244c10786e68dc7083c3cb89130dc51b7e3cb852912261b7a434cb9310d22e72436cb8d10da2e4a42ec85d17252fb65f68b9092db25b45ce496792ce2e724b1c9631739216e5c6885b17392f1e5e38b8a87130e245c6438d871a2e3242acb9910aa2e7242fcb9910be2e72461c8c3173123064608b9890c32e644308b8c90af2e6442b8b8c82672e1c5c98133171904a65c38b9302522e0a0cfc19f17050e2e1c58b8c870f0e1c5c6439187222e321c7c38f1719046e5c6811b170d045e5c6811717050a461488b86835306a45c1428d851a2e1a090cb8702422e0a0cec19d170504565c38115170504765c9811d170d1cde5ce8737172d33165cc8cc51739177e2ef8b948c172e445c1860b1729181e5cb8b950c0e2e422a6c54d1721176e2ed8b948bc317845ca460197262e443008b9497bf2e645ef8b828c272e4c5cb86131721187e5cb8b910c3e2e0a5fecb9719ea2e62304cb99172218245ca460d97322e5c3068b948c472e645cb86231705183e5cb8b950c1e2e0a458cb99198e2e0a308cb99170618445ca462b8f2e06342c785bd116218aa3d6c7ad172d25864b08b9c917f)) (q (ReplayFast.packedGroup 6 0x84414e82bd0e260a7c705806d033627d45a08b090f4a154635986b719690a7e08183f507ee0c2c4058983130a1bf426887930f22189c14f863c857b0fd41fb89c10832389c185880b1306261426882bd067712a414b429d834e331443181031c7623045fc821112c6259c4a48551053a104420a8e09069a0c4401580b50952073a14ec1030c42189c35983fd053a0c2c188833b0dce1cc40448471069a0b9400780bf1b0226c459a8a6f1aca2a4c5a089f5032e12a40a68aae8e630fd41fb819b1b3227d422484a916820d3458482e50f46003c3af8aaf09a2262a373c4b3097a1e4c4c5433b866a0cec20d429d820618843138e0b101e0a7428d863d0cd61b9c2548e348c431acc484880b0c7a3824705806d033627d45a08b090f4a1c9c14e866b0dce38d230bc0b101b20a5a14ec02f0539154630486171212202c31e8e091c1615542a8866a8c2f0fd41fb861706160c440a8819713ea2d045498a1516121cc452f8471069a1054172800f09522abc31084d10eba262a557c261052d297e2328ded09aa1d7c259898a8e6301b465a83350676119435b841b037208a230bce0b0a9a203a14fc4b302a2065c4fa8b4115261354254846504831b4c12042119c76183430b8bfd034e38e414f8bf9198a2304254808908ca1ae4081819b13ea2d0450a822913e22de456087ed07fa1cc45ca8aaf0b3e1684317856709ba0842398c103033627cc5b18ab113de2e045648a5f13ea2d045b289f116f22b0452d87ed07fa1934398854509b613740e58a0315e62bfc47a8b4d1243236c4904af38a86140471e84b3101e262c18584bd0f091cc632688230e6227fe29f8d9d0b391cc632684dd0b2214ac0e589fb13fe280c5b58b5715fe2c445798a3b0f921cc416d86eb070220ec2e74e3d8fda150c2a2850109b6137440781cb05e20c2c4fd815116d60e8c58883550f9138e671c8e3b97862fe271ccc2f0efa2fe44b388c11212260a14fce391ba21eec3c2877d0c7a075c14f4e3992921ddc4e087bd17f22304713880b130538de14b82651ba138d6058829701b20292719c151032d38c602d831c9c5f1d44716c73f0c79359626a844f1ac938ae3048e299196225c5fc41a7834e2f164c88bc49c4f104c20b83449c4b217c65b4e238c761a0c5d04e218d321acc2af4e1f822a048400744f986162fe20d3ce13034e13e408a8121001e382c1888bf89c3b11c430dc1cf182913e645881a70c3613e42088415069913e60d683f7052602c438180df04f2382c1fa8d0f035a31ec0b382e503b200f418e80b10f961d4427c4a1998e61e8a310c3f507ee13444c589850e0e1e520d3c623116218441fb806d18a2312c0d381a30c42384c50c88e113362ef46498caf0dc21d4470bc65d016128662328a19096613545488a9516c62c345098b0b04521e940dc8e158e2602c250cc46514322a645878ded0ebe1da454bc2610595286654b8a1909aa08a40dc829301ca09845bb84bd0795384e2548cc49c232ef44998e0d91fe2fe2705c347081e0d2a704c411082a0d12702c5c30b3138063af898a9bff048c4574dfd86ca045c61a4def86ca36c26f5c8910699379628985fc9a47236c0038d23168d2e562d084d91729378e28e8c389bab210c59d8b7916592b0e5a08ac29ba7048c6288b9d801e0c241a34b9b9046236a5cbc0ed035929ae5b68a6b07e52e562d0859f09b6360a5c8c2df171f0c2c1a24b8b8d8a1b4431e4b8783362e164fa8b41114b2c243d2458f883219a40f04529972a22945c7429d8b1e14a414e424197222e1c5c28241173924ee5cd893b173925be5cd896f17392ace5cd8b9117162acc5ce4b8997362e745c38b9717162e3c70b8b9485932e445c282c9171137465c28e15172d372e7098b969b932e3c5c58b9d172e38445cd4db7972a38345ce4db5972a2e747058b9697332e6c7048b9697272e1c5c28e051715291e5cc8b971c022e722fbcb930bee2e5218fc31f148d2e3618f8dc8816f2e645c680b7172d32de5cc8cb7171d0e4e5c28393173536b65cc8b9b1b962e5a448cb911b6e2e2a13dcb951bfa2e420c6cb9511222e6209ac27b031a163c09a4c21972a163c6d645bd8b7a14a46da420f841e06342948c20911f223c5cc4d899b122e1214fcb85053e37545c54dab841e37ac5c442c5841e0b145c444c989922e226accb8b1ab22e326a9cd531711366e6cd8b8c989b37945c54b8397062e146268b8c9b532e645c68da9172935fe5cc8b8d17162e546d58b9690cf2e644338b8c879b2e246bf8b9686f32e3c1bc83cc9b732e645c68db91715370e5c78dd3171135c65c88d71170935761bc8de31715356e5c48b931bde2e0a052cb85014a2e2a3c1cb9717121e0c5ca4d519ba22e3269ccb931bfe2e523a0cb930e822e5a05dc31f0a52083c05d473597262e5c39a8b90920f2e6c5c68907171531965cd8c65172d33b65cd8b8519da2e7211fcb8d171e08fc5c54d3397162e6c5ce8d5b17192dde5bb8b98991b2e545c78d39171131465c18c8d17152eae5c18c5117091d763ae8b848f2f2e246998b868e9b2e0c5c5874d171101363cb804c860f0c1c5cd491392262e145d58b8898572e6c5ce8c2b1709350e5c28dc31705347e5cd8b931722350c5ca4445841e11125f2cb9517162e0c5f28b8e81572e145c78b8b170602ac5c44a2b9706) (ReplayFast.packedGroup 6 0x3a1e3438eb89cf726747434e67811639ea68fc6011a3d226e4ca889a972f040c5cb4e279c4e399a5c7c3d7171d36560a68d9486f30fe41bc4c4f88ca313a611c40318452ee62318bb89da7181c7694f1f87ba3c7a787c3dd1e1d3e9e4ca88669f4b18246d44c3b933a30ea7d1c129163132360bf8c8c9803265c6004c038d82300a60cc9931831224e1ea88929bfb0f4c6fe4d3388e634ca616c9971859111634a84449f43350c08c8baa9f3f07bc1134f9d9f1a3e6e1318a5f8f22297a7ccc5151f253e5e6b88bf09f2b05e40074f938d8e155a7c8c17b001d1cc608e87309f1f074431e4f8d8e9e1cf431e4f8b89d2003a7c4c0b105320734130800e9f0f05d40074f85809e368a7c1c57d0bf13e0639b8dd09eff1e043df4f7d85e60cba7bdc77d0e813de63be89091d6d3dde17983a29eeb1ba431e4f738da61b1c7ae4f7189ca18f276bc94b13813b4e7698ed7176d33e667c82289edf0b541c04a1394262d8c4f981989edb0d445384f6b853603841ba4f6985a60cc27b3c1eb0ece0aca7b2c1e505653d8e21982990162123c20883fa9ec325244c14f5f8d0a156a7aec7870c793d6e4e088f1052d3d6636c87c09eaf1f043de8f558eee2eda7a9c5070a853d46113822903d2079c0de81bb179935e66bc859e9e9f3d340928119115e2eac0da4f4d836e06cc0b18baa9e971d042dd45b98b72156a7a4c0970146154c00781190b753d1e42f8cb711953d163598b869e8728bc1594f4186160d141a58d5d05ca379a517ca1316c628ba79fc7bd0f821ddc6e84f3d829e1da47964f3b901a146414d8f39878e03840c14f379da63b5c6e84f358d661e92799c177001d3cc604c830906953cbe31c86de9e5b1c9477c87a09e5713a42ad4f2983ce0c0a6a7c7c90a16353c5894f2785ee0bcc6a54f258e4a1e9254fcb35153d21e63e787cb10f13c8e34186e297072e0c78e4edb8ef23b6a78ec1b51e3a06da790c097014631ec007811703653c7e3a68f0f1e3b048c63d4f139e322eac0da8f13036d3c6e091800e9e33045c0b281b295bb2b7431a4f178f0217f278ac391068d3c4e091816b001d3c462cf85690ace26d2787c1b50366045c6284f0d83d2089a785c1cd05253c266e8823b0e720a5a783c8d109c13c164a2895e9e0730d4149826106ed393e4128bf297f72fec0448bfc94070b747278a029e03021c0cd49a5844e371c11481e903ce001c4d289a916d62db44fd8b5311fa247c46988d1039531360438c4c9dff0b7c1a64d378ca234da77ec59f0b42159c2b484db09ba26d2747c7df1d1d3bee16f8e409df30a7c5874ef786c60f2a77acb090f41287e50f8aff14ad3bce35a80891de31da40a78caa9ddf183444f88ca9ddb13642d04eeb958e297654c8a5c89fb00e427e4ee985ee0cba773c7850f7d3b960db81b501ae04ec004818a9dc7015c0c54c9199220ea2770cedd0d9a1ce476fc7790f793b763e087bf0e8a1ce476dc77f0c793b6676986cd1daf1ce476ac7750f793b4e3e087bf0e8a1ce43bd863c9da315942b48cd09d9b3b343e08ecf8f7e1bf43a2877d0c793b36366873918013b2e36b85608047194401181ca9d931be437882ac94e329c41f94ec78aae158402e85269d8b0cfc5bf4ec39a7a3aea760c26512613afe0e78d849d7b1f8c4794ebb8206066a75cc63b0d063ade4c1898b09222552633c66918cd3ad6014813a9d6711441974cc196d63302121cb6b04853ac65c5863d1d5f13942ab4ead8b5215e4755cb8b0aad33762bb863519ba2ae2754cdc1161d3a9e0a681969d4b0d542bb4c9187560d546484ea39b0a3a860f18e9f848e00ac6c24e9d82ea17ea74dc6db0f813a663ba863c9d2f1d7c47f89829d2b167c3ce85630ebe17d2749c933193e237c3704e2d938232bc3308e2c9d17155c745855e9d23223c47f894b13093a3e3eb83309d1b0bc41944e8b805e13fa744c48f1d013a1e49786cd0e6e25344e04e8594e210141f94e83810e064a740c299052e00c42c7437390a612541b94e7f9522292e5b18a4a94c72d045314e7d869611041224e7b80da0224235834a9cf333143928d209cef1c142fc4e758b2214fa739c4170fd60bba738c5fd0bf21c142c54e6f91220d1a736c853092a0dda735c70f04f12c2e08d812d001d2b065858ac1116539a627f855c97af015c5eb4e679aba1fac1a24a8995162a22732c439101d398e1b387d0863f1fac18f4da19b4207d2730c70b1319379e1e38de70535397e02b800e9cbb053c2ea4e5b8dba157a72cc4cf079d395e16f847106913956403831a9ca7021c4158e51833637cc45d4ac1961a2d0a4d8cb790ac22b044d84e4f95fe28ea534c3f314d2236a726c5130abd392e4c88e3a9c93217c4474e478ab6157c32c84fe9c8b1adc7204e4398fa17f2720cbbd069938fe2d5855a9c7b31f471cc7930bf938d63c985fa9c2302344168331117636765258b63167936062bd851f8a3e1f4252dcb7914b5359642c87d099230d4c5334af39336232a564c6990d661582558c7791ba129be3478c2e94bf07f449849f98db6324a4fac26105250b260fe82c89363135c2d0475d93ea08a45a08a148e6304bc00746218f4632441d141a79322069a15ec06d1b4a32d214fca9913f2065a14ec5bd101d069e0d388e107ee3842108c4b31309069e0d38cc510c6040c71d88c117f2)))) (q (q (ReplayFast.packedGroup 6 0x276c57d50998f0e17d284bcdb10796425621d831aa1270f2c03083c6a123002c00680b2a11f0b1c166848f04ed4236198832f05ae299a845c0bd17b62b6c12b8bd0a11333044fd81c8a10f1aa456d508591a22b6a841c3ab14c628c2840c7a10f461a7481b507f8f1e09ea690c6b7170d218e4318d20a0fb132411f5077a0ee02c283dc75f0bf541e63988f889edb11244994ce79b422b747b68ce6a0ef33d47c65075899205cc1e550738d4e18d2838c8dd0d32324a837c1cf052541b6052800f039a0922835cbbd126541a632d8ebca0cf0e1c1a3506586ca0292831c44f20c312e426a505f8f220b3282ec4c7099a0fea82dc2df068534966928110a01f248c8078542a0b340841825057801e029482ac2e10699414e6b49051889e413e25d84d4a09b12e4539504b84923054344820ca08b234c822504981f626e277cc769029e3be43d150478ebe1e8a822c45d1249410e1aa80bca08307f43c782cc89eb13d4007503f83f2003a81ec7890f1e18f281dc1b9052540e613080a4a06f1c8438b8634a06b197436f502fa05e3052819c9c50a8540c6528837f066140be14682c6a05b0c240bc829aa057098c1fd5029859a409e24782c6a04b34ac2e8502387ee11f2810c0071481407e1b18498a03b073c1fd501b8a06352280ccf31001d405e09f8196a02b1c843b38adca02705040788196a02315f42fd500f8cfa23f26adcd5b012e028c08c8c7b03651de63bc87410d821dfc3df47798f821ef43bc86cca01b0d341708c7aa017124c1ba4fa19f42356a804cae70d79401e62288aea00b2cd41985003836e40060d980a3115d3ffe38682949ffb024c0da4ffb8376020c11444e391b6138c7fccaa11699117e22f81bd04513fde23084d49feb0024005818a9fe7118450c4de598fa1e4c6f24ff191160ea27f7c35513693fb60e582229fd70fe418d4fe999ce0e8c1798da09fcf12dc25d8fe59a622d7447e4fe3897a37727edc2f31fb53f860b78e349fbf12ac254875290c712ac4314fdd811a089c197842b1fb70bdc47e4fd9836e06cc0b18c509faf0b541984fd58e821df47e9c6c30f7d3f463be8fcf8eee18f27e6c08b1ca13f2e55e8a569f9326e455f85749f8f240c64f4fc589ca2edc31e877d0f6d3f0e04486b91f793f06030805f088d3efe18583469f7b20a42a24b7980ae2de26b1c06d012e025435a8d629f7720a40448e509f7322144408bda9f6f1c8c38c8634965f05f404d86010a262cba7dac06d196a3ea67d4819a9f672b046f64119824a04640074fb182fa0c2414d4faf929218f2450c8a711421f427d6c16b02ca003a7d5cac10f412cce4468aeb16650a9604382a49f5320a47bccdf11e932d0c45e45eb8c0217d42fe857d112217aa79dc9010f1a260a748c81f102602f26e9c881117133c63b38ada980b066c0cc80f101f6051c65f4ba984ce0fea5c0c7750af234725bcc02f001d2db60d981b702d605945b5c0a3001d2d8e35a8cf096af06cc0db816518a12d5645d8b519be606625a4c00f0fa21a24403806a9683233c4af4b3595ba2b6c5ed82d9197d2cbe2fc85ab8af216ac591cb2d0ab1047e08f8131001d17ae2f485eb16462ea42ad4b2d8da61b1c31e4b2380c2144c5918b2589ce156a591c5790af61f442af855b101e1394343863c964313943698558963f23f45a88a9a963b152c2fc4b1b98a2003c41680a2962b05f414d80690bf92c4e17388e508350a9635b882b08ce22f45a28b431b9a0cfc638822703320a943d14b118616379c1a54ab3931e2aca586c8051e752bfe4c78c0495fb1f3c7a44af58f963a42545c1171ba529fe5458a7e93d32a2c4f449d79516275a502ca8b140928f65458a3c94b32a2c52c4a0f9516283a56ecaff15b92bc657f8afc95db2bfc57a4abd95fe2af2554caff15512a8657f8aa093cf2bfc4f349d595fe2752506caff14192aee59a8aba954f2cd45534a39966a28e24e9cb3513a5295659a8a5494872cd45214aeb96ae2c524edcb5713b50fce5ab83f2935b2d5c4d64ae396ae2d5253acb6d14e927665b689d8800f2db40034ae196da2d2254ecb6d15e12a665b68a9c946f2db451b49fd96da27f2536cb6b14d928fe5b58a3e81ab2a6406a4a29953228a24e1cb0d13852b165868ac495a32c345684ad796822b5a013cb41004d29de5b18a7688632d8c218418996c6062256fcb7915bd1f865bc87e08df72de437d465596f219524dfcb79137d277e5c089de93972e044e549a9970226a202acb8100a9210e597884295bf2cb44214801964a200256ccb2310011f8658e87e095af2c843f04a77963e1f823e4cb1b0f9129d658987c894db2c443e446fb95da1bea4efcaeb0df51956570865493bb2b8c32a463595be18d24edcad90c69276656b8634886329dc21849cb94ea10c21f9ca6d07e503564ef80d49387277406a49bf93b603524d4c9d901a901564e58054804f270c0134189937e009a003c9a9000d061e0c4800d030d2ace5de8ab29b93263c6e44f418f963d0279dcf3b0a21302e4c78c0a98cb18ec6324c05901230127a4c63b1ef13a464c88e909867263c6194c1f931e307a5c4c997171125be4c7896e92af18ec4ab4c1b931e306a5efcbdf0c4530c64c78c308f57263c3d54dd387ae374a689c8871a252ec634c8bb09e4315547a44eb99e423c725c8c3d11721) (q (ReplayFast.packedGroup 6 0x48e46438d2d8f4a1e8433786a70ec634b291cc7190e4612745388add0ece1a6c91bcc870f4548d6504849d14d548ce3b48c7c95ab260c4288ad4a463073c0e683fb001e11fc05f8bcca45f2eac0b08129245e41740e787971f1a1e4428f522f84c20b2c6eb879104563e343cb522d8dd6192431a522b8c32264c39a9111a222300288fc791223d48a642085771f960d82913caaf1b1148963068a46a447050465f52219292261a90fcab1058d487682e8dd6a43730646e85219915e0f6c14d521790ba21b43e84df59bea22f290ac9491311484e46f8934a42320b445b520f8c9e2472906c1fd046a482e61787baa413098c14b9207839a08b47ca8dd6a40b05cc00752039be22d0c8fc520181b200c400751ff9ef2066a8fec06d048d19363268228a3f702c40dc8229198628528fcc821117947de74089c0a3eb37c45a18c46a3e718a48f8cd750f75367e215804f1b3d362e1138d7d0856013c6c551ef8cf6368a8c0cbf511fe2612346c68d230147b63468695059947ae36888df192547a68f18c1d21e71e2c87951e7992a203c46e87d0a3cb18f48f1c6d123c3237c64a49ed832e066c020815f00f626b44f651df9296354a8eed1811221476e289800ea3b337c45a188b8a3af2c246f641df91da077c20d51d580de01ec5e851d38a4e15728e8c7131a0d473e11391cd98d227ca6e7c1b91b9d472e43e8d04a017039480551c9986a21ac17651c7967a22f28ddc467010e46ec19751c59b9a089a8e1c86b0fa147063b2879ca37f021c0cc51bd9ef23c028ddca4f1be2066a8dcc6b1039546de0f481e71b1546d66538a931fc546ce37f858aa21b44bc080849d221a066a8d8d12f02063aec24d910d832e01fc8868d68a35f20bc0458544a35b38c41a251ab8cae1b7a8d4c1fd224d469e3548bce9f2b05cc7ca51a5827e0b2a27ac17509e9468e35b84651999468606b90e7001204da8cfcc5912bd46765268b64a33701c45e8519986a615da8cbc513232b02742af51938cae1b8a8c8cb0b0525463e230833098871b043df868d188546366e887bea31728340fb51899dba1ef43658edaa30f017c007518584ca2eda8c1c67b03ed3f4e3bf8fd2a3031a541674f8782f63e1a8bfc1f7141a28ea7bec4cf1ef945f60d781cd1f5945ee0dd8cbea2f323fc3e8517791c241728bac4c7072545ce25c82f3075545c649188f5131545ae2518d68a2c71e448b1916aa2df41744c551698eca1d848b4516d872636128b5c51f035d45a63538adca2cf1b2488b51658d161a444c1516383fa44e28a8c70522a1458646686991929457e05686dd0ac1457644580bc9ebf3d7c2b0515b98f6456605681aea2af03bc4dc8fb70f421e943b091558d5218d28a9cb8b192945463858982a29f418c698514d9ae237e28a5c1fd12624526837905ca28f021c35b8caca28b2e4c8a1d05d126142d669490b4a28325544c6513f93121a344c2513d84c60e4a89dc15b05ea0eaa89cc1a1224e31ea89bc2d7065544d624d8a709f3323cc64945b79f1a16dc7cc513384c61262898c263053144be0398149033144b62a88e20a04f1e3c0b7839303fa409c8204b6b85ae0cc228fc1fd175613d613082c689e7025c5b544f189ea18f427984f10a3e003a895c17d001d44a68198b08a1af209c86b5127839a37e2892c6b71ae238827c1c1771f05243e0368b188a3b0c3c487880e89eb146c28e84f50fa1448e63d81f9058d44866228c7aa23f081c16642c98d8e0b2288ecb2d1f2d446e46f863c9ef7140c35185429eab24044c547359eaa3dec39a4cef8a0a33ba88cc8df1db5445e4808c9ea22b30043a0877d0d821efa889c07f17a1444679f87bd0f821df43724f558e6a3d543e0445d85a61174198510f829244360a18cbea217081c035505f83f205e482f81f902f243c46eb863d051a1b546c44cd791be238446e91050c7a0fec3e88c0f062a335a884c925123e205c47e51078daa18f2882c901120618f447383faa2070c4447f834900ba203a880c1f9182943fe4a9870707f6240c4c550fd8f1618f27bec7911315114e2298f7c9d4330ac65786c903fa33d44708ea0a1f714042fa50f98df2368287bc263052d43d636a86c9207a18f413282c6a1e71e4431e50f18f160994760805f059543be44582f70baa0e9c0698574a1db37e465e820ca1d71e2c76050e9859a375c3c5828d165a37e2873c0d7030943965b08922a1c700a405950e198da377286fc8d10d5a249286ec4430635436e47a891ea19f433c53850d983f237e286bc2d70fc1435603f8cbea1a7387482e50d18fa61f42754cea90f45433e1a98bd0a19b1b6465a855ea19739fc26a4a37946e2902864c0a506120b8c1a350c78ef6431605b863ca1872a44860ca4b065d3e4e28784e71f253b7e76f8dd097e7208c5f950bf827e05346ba85faa1770b1c166848f217542f61a3834d086a0c7285dc2c70bee09da85cc09b1ae21cc43cb457f8aa615fc2dd50b7996a0d2a85ac5010ba542ce0368346a16326b40f883f2a04340841814e998ef63a624e3c9c7033142be8408765214f40dc84d90a6a14b42b4852807100fa26e2856c0f1215705140cb50a989562642853d0810ec218d2852c19b033203c407d90a3829626e2850c17f1c71427e0bf8e34a13b04fc0a68e34a1371aa43d241ed993607b41214afb8ee6) (ReplayFast.packedGroup 6 0x1a5431e87030e121eea58cc99d13f1288e36d88630c46268458c8a650f7e1bf43ad4357811a01b436d82490372022c1238079010a0d5c696860f220212b412786db14462f4460fc49d14e1288e07a815514461a3c7e74a23933a07943dd8713185e0a2c34a8a23126a33cc4b282ab060e307a880c6db1db607f40fd83fb08fe29c45e880f50ad23f5487dc99d24153f5639788bd0b3e2b165628b429a5b12b45324a6f932e1efa532c6db133a3a6c53787be86af18644cb8fd518010c964ce87471d3507fe046808b0892032403684630db6091c12481cf039a021403c844b08aa34b4924863d1a2a1ce458c8357064e0c940ff8a649a2b09a4135924483ff07940768e1f024e22f40ff8b3b168a0fec52d8a3308fe0e0453884d324822f4406582aa9633188c4d087c094cb1ce414c42558eee1eea064c45508c6112c0458079010a0234036844904aa43ec0648d2d249218f41328a65163230540fc8e1f05252c66036808d010a01e469692490c7a099404581cf039a0d5c63d82471bae43d42648625035e06d41f3812694cb1124036808d010a01e422584550192118c69692490c7a09540458f8d18a90d5e0fd81f924610c863c58253a0ba0b2a064d0fb04aa115422583270642022c03c808500da032439384a90256289c58c888711762d145a189c918e207247db89b91a620d5c0ab83a683931a6c3b287a281a3296c59d88bc8193021403c844b08aa0724920824b21f6095423183270642022c046806d089212a424e84d314e22f4405f82530192048c00781f922461e2c91a40c9810a01e45e880c9011601b451383a324a629944878c7101a21a6c3d24a2787a6269a0e4c4a921f6095422a844b064e0c840458079010a023403684491a2a0f4c24e8a71136e2aa45e89253144e02fc0e480ed02460a2c00781b92201494e4438ac122d1072658c80f50516072431786a70ca21e945848c85138a22ec4428b9e944f330c5134f1b822e3c6a68ac449093a134c5388bd1017e494c0fc800f0246269c0d6813f02de45a44438d14a4a7305412381b90d321e945828b0f144a272414580ed018203141d189a6a4a307e415a800f024606b28b4c7a122d21e92927c16d134e375c08b8123207d43ee036808d010a01e4045844b08c6115412a90fb249b12a4923524b933630aa923c4ad198948d660a82470cba1b2431e50fb889234b4924863d04ca315439f86fd145212ac1f090cf835a3c2c63d4c5584ca1e2c56cc2991453387c09091228c430d44867425595b21c4c224806d011a021403c844b08aa022c1938463145234b4924863d0dd2491c1908255117a218c392871f1336315470f812721f618440b581b507b612f489a8bd115ba054c1a987670c4143ee43187690f462c2410b849b14e22f4456e8155246931564318d2d249218f4374924718aa1da43d18b0f161228cc10b90fb097a12dc1ed8a71035a2f4456e813f246b15a428185d0a1f70a6412592350561315630881af1f5a05ac0e6904b18aa305212ac7130dd22d1459e8b431466100463887a30ebe1d9c3b490fb0e3e368456e863514e226e425b82550556126c09f8153024e0f4c0d650fb825215e430285bb09ae1f9429e88a121f52b66224806d011a021403c844b08c611540458327145234b4924863d0dd20c841928ad9190e492a923c69b248d492e91c92470f4949260e886d50491491e34c86a7048e092431a81cf039a26e469880bf08fe491600781ff07f5490e4b18932a483122c0678bcc9c5b049c14c4ad990c628a4036844915b238b43b1876701a248f62428a7081a32f4456e80c301a21a9c26c87a517d2166a716c7a1160a2f9c431848514e22f4406180d10b3d2b666968ad90c36305412381d1039a1a6431e87a5161e2c244e28e2ca46b04fc91f815507b62f440d68a710936049a716ca330dd21a644ca9235247a48fc1ed889d115e06b40938c0d21fe261449384ab1c5948fe25e815d056148f64ca861118fa1e1c7d681af0bf6049c8a884ab1c1948d63b48fad0ed2184491987670ebe218c69d8501035e06d42fd853d01da049c1ed8563180e0d4c0a980d495b334b40f2899515b2092434c86d50f4a18f45878a3318aa412c004806700ca017c69d82af096612f45bb92189a771d7c3b486111c8531561fc843d120607fc70f8c55052a30247358709130d2b664ca822f1f8e074411781cf132a218c91883fb00ce019402f847f14e235a45e88d3b193e23d464988cd11e61f4c56c87c70ade48d441f8837247a03b4093859f1dd73bac1c0523d90c606bc0d6861107c21da40aa85d501ee26fc565523590c648d44af81af035a2dec30883e1158603dc7884ad990c602f491a81af035a18441ed83e102aa222c2b4850506a603dc4df8ad8a46b12ac0934d3b9c9236f45fc4d2d8d92091c1248201040648c2514d23510c61c9c5148b051a5a34ea91dc1090b3528a6431872714522f9c4318727132a013491d8cf3160634b291dc24f093a134c5388a0d136e2f440e4862f0ca207d42cd80cd055534ee91a88630e4e28a669d8727145148e63b3869b0f3948d691c923b1a7628a6269824f093a29c45e88a29161e1e943d0866f0ec62b72514ca2914660a2c06082b105561d8c3b38da09a77093c31786a7246a07d424e87a514e22c145878bd1144a28cc69d828aa477))) (q (q (ReplayFast.packedGroup 6 0x21243e84f73805200d42ad43af8c1200bc34180a3075e156a59fc609005e3dcc09f875f0c1200bc34c800b2132156c0368891167e40f46f086d0a1331a0c1d7c4ed1eb90a7e304802f0016218c3e78897075e156c26b84ed007200d49518e230c7a458473b9099027e218c3e7856323661c3414a88630e4e04042cd829f158d39de73b85fca2c318241d7855b006a06dc95192a50c120ebc2ad8035005e13b443187cf112e388c515863d0072135c00583e107b60f8c25e8fe30f3e2a3c3c3916117ce17d42b191b30e1a48ec14a52a58c120ebc2ad84ed10c600bc3e788971c4618f43c38609075e156c2768863005e1f3c44b8e230c7a17d44ca88ff22a14a8e30483af0ab600d401c88970f9e00bc0058863176e1dd42fa91b30e1a0a5443c87bca4670f647df43af912e1f3c304802f0d32002c431806d014e2244051802b005248cc5db87750bfa17d48d9870d075e05fc14a887911960f949234879895a267a1d7c00b001206044cc88631196224c1d78879183148ce431923300224a86431929d8f4a2c3c6528dcd067e1184114822709aa32b40cd8405084e120402480f317994a662fc86390b152cfe4318d3b24663a5444984bd167d3a5675d810313e2329c5f38b091d2948ce3898727016100be2af802f0aad458643187250ebe1da491989910c1245842598c7f1b6e25249488ba0a2c3218c39287690c1248cc3af800b0012458459f8e4b07b22fe40c0923d8a2217f28b0c8630e4a48cc3b4875f0e4e1c4c0048e1f014618244318bf910aa14442ad8ba10bea00e47ff4b3f8f3e48cc3b487670ec61d7c008886322c2040c59f84d51b322a3c5498a9501162f9c6538c710c12065c09f92230bf62b6c2b1871f0b36190c3d24b3fa2c21e7c3b487670ec634ec225846308aa118422488630206004400584a9093607346b48a7124462b740cb871f194e2c243d286a71ae2182459f51618f3e48cc3af8d3b1cf23314430885724ee1f4474b88ff127a3adc380870f22c2135423084ad039a04b414a5161951e2a5462c8c7112be45843d2479f80221e7c5878a33194a4a6426a84490896115494e923d244635a424f849b19894a769269296a5331e7c5878ca51fed1e7e69d929d1526329c43192990f461ad43cf808724de3aec94fccf724f71824449479fa53234ec94e87a30d6a1a64431879f1162028c2b0855f09de223c46583db07c21e84392871517f214440ae8a8d19e649ec15852999a764a745468cf30012218c3d187a10e261c9438f87150e4e073494c8e1f01614a660089299247b218c158923d05654a7643184d51bba11243d187a10d321c94477c8ef17f11e7e38f86ab0f3d48f691e8b0f067e329494d84d5089611542428d68a47b1e8c3d086750e3e1c5456e8adb2536329c54984d50896115491e529b832e06640798071197d4a6634c80110016488c0a78adb0d3635c4949c60925254a5e0e6800b00122eac70f904b01620a4c1fc870304f14a5670f81aea527157c948c51117f14a3e65284d495c32b845a9528d80f23d4a945c8db15ba1f6c2b28598a5130d942c54315862a0f2c1b183fa9a7734ec4c8527b85663d9c0f4927aa2fb02b4289850f21da387c8be527f9f5a06ba93dcadd090a3a362518a709a77265493d88631d1a1da493f86b71a762a546388f24a4331444730c85710c21f4269dd27b1d1a1da430892330ebe12ac1f0899510c63f8c6ee8171096634ec14d83cb0bf62c54406831b01d20d9c2218e610b153a3693d84ab07c212b4093899510c61c94944928b0c6249ec256849f094e2654431872508c61adc3cf8b05161e2c1c6e68a51194a2d847f18ddd1c9e227425984bb14e226dc9468229039600440108e8d24314a365508be70c62218c392808d010201d42708bd10ada1662945c49f094e12b44ca88630e4a118c94586b70f3e2c3c5838dcd194a2d846ee84bb14e226dc9468d87124a247c40c8fe6a51b18bc6e381eb1fdb02047f6528ba4f612ac1f084ad024e218c392899525131e845878ca51fc623147a652878b32167c942c01f09c14a0e5b98944a4ff12ac922c3e1248949ee4ca899124ef118c43192770ec61d9c93d82a909aa2a4c54a8ca718e249cc7929223210d49ee431927b161e3c943548add0c6a49fc5498ca7032e06640798071250349cc4dc527f9bba12ec25b927d894e29c293dc863067e32949398197033237740798071097612dc93cc4a7179949de43187250f422c3c19f8ca51bba12ec25b84a714e235a493992231a7e065c038927581e62f42939c07d01fa066a938cceb069549be04392529e1b11447864cd1865e0ca43ec82d31a95033e067848b19a1488e0a39222a0132764804526d8d6646ba935c4dd0a8949a640680690a4d499e1b58498a4cb34a42eb47578dfa1d5a914c0d32451498e3b487a0a4c30d9c1e5525f80ee3d4292ec1bf0ca9461e124824701ae00c48c3525b8b96150a92cc1b50366025c70f525796da387c04b816b036949560ae8c90a4a705340cc52458c223c4a920c16f036948c643488a0a4172cec6235083a1060aca684cf8d01610d5e2b180ea83ff22dc68483aa81930c9c04684490896118c22a80c903fe0d5c256899d18552c6607681ae9447003c13a81f886af023403686db0492022c1238a2306ae10642568b18a20307f431e4d2d926a) (ReplayFast.packedGroup 6 0x4d7e303935ea6ef1ce43a2863c8c9316742cf864909c14dd64158cb11bb933be0458cee83130b5426e8188a6e70fc417992f2a6e3183479b536f8e5a06fc1454eed95ba1cb4776536d89b616729b5c2570dde1be45e884dd0b354da63f987ff0a8120c653a8b2910614d6636c8cb5219a144c2879358a6cf49bc9b2c46119a54d8e6bf87971f494d86123824903a2073431e8201001d4d7e74c87b8a6bb21649adc8690fa14d6695d93579f1e43b29aac1d104914d4e4108bdaa6a313842cd534f94ea2ca4419448b89160aaa3bdc7750ef630ac31e534d91722b142d0534b883e10ac10f5349829a065c0099252a68f19d40fa50ff933a43fc61942798926039413c534183c218f46e89340a68b119404486b91c054d0e488898ca683080c123533f8e1a09e24bec97d0d2d4166283850520b14cf64a4894b0d9a2ef47e3cfc707f54cee1b183c6a5cb11cc97253398c06265c88a533795264cd664288b48e6b184c4cb8734a66711349765065827e053c0a688ab07a20c2c6d8906506950e361a5838d06914cc6606898aa65f090c4e78090a65b30341e3532b83ce087a994c81d11794c9e45c8862a64b040407f8b78a647207445a5321896e12ec6b4531f917a218a98ecb451179091610682449f8330345fa823f07a2424c1b383630fa20fec485846b1f814c6e0f382b2955b1db42818aaca633296431a531780de32fa98ac1e720414c4e4148d16a6230224987d1d903314c3601f8182a61713a42dd53098c261cd2983cb5b11f94c16309855ea60713a40538558a6030b7451e87c8a5ff371c56e52fd828e4b3297dc2e9001d4be64808ebd19294bde1b18c3495af19143218ad6a5eb2ce445c52f387460eac41d835ea5e328cc5a252ef923a1f7416e52ed893a129453852eb90da2fd2974c3d105364b9e1859216a23b15e42be857b22394b965c89216a5c720ac45e52e19206261296fc7a30f421a6c7db52dd828e01c469f52db8e5232628f2c98f1292479296ccb8b25a54b5e0a7814d11594b5625e88aca5a7237464a52d190820d7a967c8a7242d4b367bc8198a5973ee445c52c9884a0c0a6b6c7ff00a635b2963c94b07f53aae2ff85a50bf92de6256886e854b1da43af8601258a15e42be857b223a1da43af92c50afa15e43008863258e17ac2fe82a51a3e2de475552c78ed24b0a962c6010bea4b0e28892169647180442e886d0fa214442fa85790b522c8a85bc887075622ec1788829216d4b061ef8e4aa57f118c23086daa57b1e143dd501b8a0a406a560cac10f454ae633c87f51a9149de036854309e5476e3b488aca2030b2c1668265220141d615b8e2f052d37162fd85fd0b0a476a463d03d0bf617f42c0850f0c790b0e6e288c7113e0a7c69d8f870c120b0c83a8db1079610ec95c851324ed4ae62fe92b78cb240f283ac2c3113e182443192b7053e34ec7c3884b1ce2003c1b280e9172e17e42fd85110f122fe43e887250fca158434c92a316590b0e44f8609256e0a7c69d8f8710c60b0c42590751ce300342898e70a0eb218c304829f1a76227c95b82c31f0e003c0748e34858701b47c38db10796016c259843b0992003c0599075063614442fe8e77207a0b0c59681d71b0a155c224865f1b3204047b152b7913e0a7c69d8f870c120f6c0da84f3012e06cc83ac0db01ba41d46d885f907ea49de288831aa4831c942d046598abe19642ad5125815a4902854ce1f0365397e0438d209b8b42a4461c29f0c121e5c6d48c7d1cbe34ec73087931bca14447218dc50be91e5e46187970dba182443189951cc2218428888ff0aae3a2c3328c948f2f230c92387969cbf31f472f479798fa0f843cb912524ee3312892cc7d0f2e0a7c3048793224a4adc6ee84b32292003c6f2c17b1bc945260ba8a96a24b1e4c63e8797053e182495c912502ea09848a482caa24b449400752b982362c2c892c51322494ade54a8c71218f39e43d250c584560a4a3cbc6d9053e182495d90c5218e144c287800f161618f40e880b70e8a43b43cb50c7a56e218a862c60910c61f34862855f218e2e82862c6090a1e431495c52bb8eea1ce43dc52999aea1efa461c8c325314ae65db8ba50ac14a6694c8e5f853e18244318e6110c2144472f8bb7256f157c05b8e8a9cbf18e43ba8e7709fe17d40718e5f0ab54a6663e83e110c611840438e79253203f46908d99132a4ad637392a191fe398294cc3e1010e182443192a11cc21a643e787cb0a22157c2ab8e8b21222de494c52b385c242f2277c4ef05d600f2956c5ef0be64ab2958c427226b128c89a52af88ca1352956c2c7087a0b2a955c2c7059610f410552a98aee034c1c052a798f23772952c2b505254a8e5c28f00a53b0f8c3a64b3f8a222cfa7b9cf730f721ce431e523b9ae21b642b0516188220d3284ccc2f0f6d3dce3a287b89d2b1ce41328294853f0a7c2888e61167f12ac5fc43af8e16454421f8910853f1824017829f075e2edc3ba8c7d0bea16043e88bf9095621821d7c609005e002c1d7818d09de156c03680a71122028c43186990022217c392929c875f0ebc3048e950016218c59f85f91cee21242c54e95807200ac2ad43af853e182405183af0ab642642fa4b3f8c123dcc14f802f0d322cfc2fa91610ab601b44318bf910921c943e88e9510c145863048f73167e17d414f909989de)) (q (ReplayFast.packedGroup 6 0x17529f2c269022a0a629f1c9490f16260a64bcc97188d470634d91c0a7c30bd41d353df920223fc3e893dd184a38ba9eec98f138141ae7488d689ac3022475d8d610a8541362268d68995f216465788ff26b532be82684b310c6263c657894912964f4c5c58f6d20d64d769ea84d4995f263c64a898f13821cec3a386c9195e1b12826c98f209a4d7464a4f6b9ed60f1a88ac61922294f5e35a9236a09b4d7434c8863131e4f5c4a4894b0d9a2e2c8838caf0dc24f6c7b6863f10d221bc91b88bd0936128c3af8b45131632945fa88a109aa1d943b0904ca7b720b483553d98eee1b32651c2f308a2328c78653d793824f5c4c34de9910e37a262bcc570f454f5e341873aa7a7263c64a535d91fe4d72657c901131e325435a93d310c62404336898f0d0632bc046882d27aa13542598481131621f470888bb1582100c5a28dcd14a2089c19782a71b3d4f564168cb0995f1a0c63b8bbd195d31de480898f1296307418384d513822a543898c76995f263c65753d3931e112465753d1910e4f2e68287a2a793085415953438f0a45ba2f1c89d181a3062172c417138100c617280311aea022403685e311d23c242568c2f144609c438783fb03f6091c9e487b5087d288e78488e91ba218f4124824703aa07ec511914384da0fea784c8e904ca2e622f1c08905ca022c23583fb04c6125c2478031279e0f322ecca9309ef32149c542e59aea3c241729143011235d427b42e585ca022403685d904910b9617285e3006235d4044808b00da1b6c6e8914303f608d41fd905d05963e1c4a9898d2686202c1a5834907d20b82784cd75011201b49e5937727a24f4c7848f90a7a708bc14b53d180da02249e58d75244a23ac11685d8a79735d40fe86c3244b0b1c8938f868bc7178c044887993324dc22f1c0890bc61b0c6ba860d095a291a2f1c60d10f24a622eccd75011201b447485d926ee2e647c881cd03f607e4007922507f51766036808911d235d42568c2f0bb2264c3dd45d9811235d41179142806301b4044808b0bc617642568030a6ab2014292522582ea160c91282ca8bb323a46ba9377173209947c881fb03f20fec475822f04ca35d43c1906d0bb24524912c4910e213e4660a84f5058e07347c84b999ba24d5431e403180da02242f188e91aea30bc9e881fb03f20fec5cc92251f12098c475803103a2003c31e80dd129a1c425cccb99133a1eea912c0891aea01b42f188e9244a30bc43e93cb05c94f460448d7500da178c4749225185e21f41728c15048e1b6c9e88f87279607329e8c08900da178c1238dd10db635d44749225185e21f417282c704ca4f2e41488bb168a0cfc65290632792180c886c4a522194f264c987bc91d307f436182468bc735d4045808900da11ac1fd88e90bda178c7c393c9279608ec0e69299279f12b44c953cb9bf21b0c6e88271126212443888e3711d54f266ba81fd046a1e0c7b98e37895a30ba474cd75011240a411a822d011235d40368df911d2131c16548eba6ee0a5a474cd7504c613de256899324190f0645d83b198de1352172cd750112022c036817f05ca13249e29041059a0b2c0fd81f907f6370c2498271001e374431e81d504920cec29484f7095a30bc474866a86770f2c19b83ce85cb05fc6ba8089011601b423882e50c360b1c12386c31ba21c34381870f04de12b447542e59aea05fc044806d011607f40fc83c127961b3c238833b001e0b941d891012792347430185ff0a5208bc71b8139279b1f9401e433b811201b40458d7503fa07e41e093cb045e3744238817f04de0b2c1d882df05ce14a42fd87af06750ec69e483b10bfd4f2e238817f0492074c20a81d7279218f42ff826f07620b2a1e0c08903fa022c238806d078209240e981d70b0618f21e0c563011207e40fe808b08e205fc6ba806d0db6374411785830af21c3400782cb05ca4f241d885fd0c1a0f0471bc3d106990f060bf808b011201b46a3810316762f9c2ce84d7007a04e42558e3687630f041d8834283a7092412381d3207d23ae238817f1aea23ac0e9822f082a106400782cd13820c243da8343076217ea475c47102fe30540fc800f05ca106c47585290bfe4f2629293c786160d2271bcd750e964f049e28e3717254f1626482cd059607ec81553c3a1aa03ec65f50d5832e066c02090d4a783073c0e884c9277f40f488053bd94660cfc0a3819900860aca9ddc07d17a14ee600b8380a76317ac2fd85130e624ec237cc6ed0df20a2a9dbc84510e115ce65f857301794ed60a3806f03254ece0cb819b00f6488a9d8c60102ee17a4985800ea75f20a404491fea75b1f2441d93ab8702100c16d53438c761e1c9a1539b90d6216c9cd53a98e4e21ba9d3c7230e324e3a9d2c361274729643e453a196864e3a9cfc7a30f421aa438c8ada909b25244c489850dfa1c2447f890313820fec46e884d09314e7670c8984a7372e443e853998e521e829cbcc93220a327a883c6c9220d319e6499167193e18f44818c66a72b23844995393841a019c02f85fe9a231b6c3318d10a7231f343e58394a71f2b749c5538d817a204445d538b917222f440e8fb8a7131a743b387a2a70f1c5c9c2c7630f414e0e79893829d5301b42a88ea8a7070d3420a904aa70332d41a6537f8dee257a9bec0fd00fa06529bdc6070a1e157a9bcc2670525) (ReplayFast.packedGroup 6 0x1ee2a2cc4ad28b151ae1f3886ea8d312a443754598c0a2d663c0946088472d645cf84230c9e2b6a21dc43b0886262a835ce6d18693e8e91b886296af2d5c254946896af51bca34946b0bda0494302812916ae0f5ca388fa324fe41ac23b9296a0d741ac431945927ad51c6302812916ae0f5c431946b024a51a42f68c4b18a21ad42be90110ebe48dc8358fe0a8df218ca35812528d220a42548fdf025202c4a378c4b18a240443af93d6a8df04a40928863105218140d7927f28c60734a36ccb1255d51aea3486050f0212aca3054698c0a04ac1ee8b56a8cf05c41eb81b4a043188481083a2a8cb079c113546382de12f40b8546193261d1c3de47758af21dd42fd4d818bda181480885fb0bfa36040075423903e508aa2fc80d068d40462f6860502ca4042a2ecafb16c2516e33c8922a0d712f443186b5105241ac3d1945989563c8c657898f11c2237c28e863d1292216474b87d08a3b263c79d894712961f441fd851b0a39515e46f8caea8ab3a4445e545389aa20a4658506b961e2c246528c85094613546e9849b089a41aaa0cc12b283117b645385ec9ac731bc95745ed9ac617b47d1860502de06bc254812aa89f19dc57d51db85ee0caa821c3ab07520bdc82145ed8bda228479184ab242d17b62f691cb825612a409445eda42e049443188290bda1acc6b1887d158222ec8ed8b45097a329425484d5255e112494b927ea17705c41e981b08bdb22842f68ee9895a21a22f6cd630c0a04a43a481af0bda17ca6b1d0bb1ac635d477450bba39602540498461024a218c416887d260222b2774c6052396017402b8d6300b23ba485d82cd0e9225d43de5301897a0f0293bc32f06620bdc20480212601358e431812510fa472c04986b5012a20b401f800d00da118456088bb26ba2d1459e8b431b9a100463882270452358c93b87a50cfe0a9c21386510dd6368a8e5d1cb0af61f4490b9449895621a28e5d4492396513c6255451a66e3f8aa27c605023206cc431921707ce22b2a25cf231141472ea2581250d6a181408c88630be61c4c8e587a4a89b2374450544b8c0a04642f98747095a1d22a24c605023217cc389887d024a218c7d68165013e2c6c42292170fa221a45b184af0e91511e02b805d1a3951166429210a8873a4445d4f2391ba32ba774cf231dd151061eb83469e9722ec790853c9e4704ac09488a1095e21a2790cab516853ba62bc863b0c0a17cc39d84ad1f19169e2d387408be716ec42287e50fa1169e8e8886289e30c7421d8441059d04962d38605024a144c08c84f10be606ba635c1e5044513c62d385130232144428784f10c0a152c2dd8f8d0e7612bc90b4c6398d608a25a4cb4711b122d66e68b44907f20ac2338c631169179e41f89448b4f13c430285e71f5a169c32c8eaf0cae3c822f3c0a31e55169e27886051a3a169c7ae45b9902a3ba22d3c4f10c0a1e3468e44f1824a18142bc857b0bda15f42f384f30ab62fc432c84e909ce2d2431e41258b7218147a581250b4e15ec2be944109e213cc2fe8bf10cb23c8a2d3c5a7024a18142fc85130a1e04642dd84e909ce1394591863c89e3144c08c85110a1e18142bc857b0afa18f43e884f109e6003c3f385610cba00f2a20c57d09e6347a2d3c605024a510c37e85a70b723d2ca2285570a22485c2879440a88b1bf43419193171550fe287943ea887049430285fd0bf6143c2bc857b0afa18f4279865717e104963028fad01460494274855b1ebe17c42f492c50b7651067c6943f895e1ceaa1ec7e70fa13d2e302943d288250fc7d6812509d23d7c7a5543f8c0a50f4a2085f90a26143c08c8741287d51062bc85a9176e1582a1fc5fb0b76139474c543d8c0a028c04b84f31f5a04642be85f90a1e152c7a5543b910222146a554398e4245664af8487128939de56e8fb8964739dc2fd85130a221c2400787d1109603aa2dcc6050b722c8c8ac45b9815a181408c85130b71169e27285a70c7a143c2fc4b23815a18147d684e90ab6143c7d6812509d218142f485bb0e763e342f880ad0be612bc5915437a23a17e2a1ac1270ec61d9c3b4943707ba4dd4a1a86dd0c1606bc7d6816b039a43b464580b0a86f049c3b187670ed206dc0d6860b1f5a05ac0e6943505c2412c235847107f60a4c2498c34a09730548258441068550d63928c47168a2d0c6528c71281a41ce83987a4a8670f4c0b881aca8631c943b187670ed2027c62580ad17563eb46238b451686329463887a50d4e18d4a0684b3097a0f4c1b291db07955036a0684d4a85f1d7c3b488a1130550b64a58392a8570e4c49a542997ea2612a13c121284b0734058542390262f6aa10c3d7283f312c0d6541d869a0d2c171830b2837216c3e85019822e048c80c541987ba06c2a0bc3dd036d50560a9825ca827233464a540d893e129ca06541188960bcc26a8e7f0655503e41a87d0a81b112c698540b82b20bd40ff5409905a3eaa9efc97b27bd501e34a8c9ea80b21041a98574a4ff181493f5403825202c2a00d10718cd4ffe3948c9c9ecb28cc7b253fd8e422b6a9fdc06506954fe6682879aa7ef20b456053f58d462b729f9c1d1039e41748804fe585e60bdc7f253f191b62b745a653ef8f224fb631e93eb931e478a7e3c93b1f8d2bd644e83d9034e30345fc8af5177a3d029f4c7150aca167a9f3c5671112))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb425e8887031639f63b48c43a79622e434c8b451eca091a0c5cfad18f61b6c123805f0316037c14c8739177f4ddc4cb8c42861f049c12281ad027e39f463d8fad115e0c3c01f805f048e48d434c86c90db61ba477f87690532092c5df923e9dff1da425e87131f1a1e745878b09143228cc10b844b08aa48fc159848514e233ec506825d03ea15a433f85d0861f39f409381ad001e0c3c06f906e9cfb049c0d681cd182a073494b92a4861f049c0d6800f01c2049c0d68c7b048a22bc7d681b7027e39f41878887097a22e45a28b431466272463883a9132e1da43d1898f05660ac43d08675270e1c84067430f848a39f4093830f0f961f8c90b89f91926189436e4e7d824e2184187c2ed186909161ee8c4b08ee3bfc1a5834d05c20b8c16f8245024e49240d681b718f622bc0308f61001e091c91a82690d92231473e830f1cc139f618e8299101638bc4798932848b0f746258477069a0b7c170824518f606b48a98117207d2f4e4d0862317a50916625847707ba3bfc1a5927f0c6e1b548f291cb126e19a473e8244a3cb11dc8f2834aa4ff312c23b83dd1dfe0d2c1a682e105be0b8c0f18f61182947961888e60a397202c7304f6180ca110410686950d9224dc64f88f313353d761ee834d05c23eb4308839103613bfe7ae81271ec2045c007847718960f7477f93fb22a7305412386d503c53bfe23b8efea03313541ff841f093a32e27aecf611eba11dc62583dd06960bc40d6813f18f63eb425e88871a193d8623b8c4b07ba41527aec47718960f747ae81ad20aa22ba7aec47707ba406262dc7fb0cfa35224eec4d90d5e06fc4ee4ba590d6506a362c9c1108e21d221dc43b18b6263c7ae8f61174a4b4c36291e520652e9621d8f610f9a049462d8f5d0c16263c480890322a625dc4a4894b17422e2c31e83fb272e2e948bdc41112ce19aa8a9cc5b08763d744809129931e40ca7b0cc5b08763d744c788a11dd23d84480897b206712a47c2ce2f13813d864c789831292454a7aec98f11c2237446f88a11dd241742548d81087a260c4a48b8a9dd322844c7898b1b6e45e221dc4a9087539de26d84d91ced31de3b18e768877316c4c78c7711c2237446f88a11b02262c4c18c0f20ba251c4a4894b09a21f4431e843b28f5360646f88dd11c2240447f89030c7a38bc3e8884912c60fec1358710887b22844c58983181e251c4a4894b09a21f4431e843d28f932c64c789271ec2441a63bc12518b6360471c898f16c625244a5863d0cda31dc38f8715126632542248bbd07261a649ae8cb109662bec96a898a98ef049462d8d811c722d8c4c7894b27b624cc1c986b519392d8e4c78983138221f43898e2f1266325422486990d9231dc9ed8b629c73263c480863d1b4f38bc4a489c09b03263c3a88ed71b0223fc48183fb138207744a387d10fca1f9c335892d083536064c787511dae18fc9ed8933192a11245de83930d3202349ae8c9d117a12cc38a8b45167a262c6e68a51080222b4113832f0a8612f425c867f1f0932c64c793cb27ae21f49ed894b1305316e4c7875f0f1a1e1c31e88df095238bc60f93d30d322e2c91b8ed727b5307e4c7897913812d5e03a815903ce0bd402a490f9a6235a431a86f90ada45ea302c78d1eb904968e581248bdb1d7c2fe4125824a218c6d38b57105a17b43028d81183e05bc4878c5b0d6a218c658875f28b132c689485011c71316e04f8a2a983f04944318da716ae20b462d8c1f206648da60fcc5b24fe307c7748da710c62d5c6c08009024a20b4302809f28fe4a545498a9502e2518c6428c71143247e445d87a5270e1d9c7dc872115b9316e60f8da710c62d5c6c08009024a20b430286b5013e32c260fcee91b4e2d5c09284550896500c3948c5b24fe4e1c91c86a715ba307aa01cd8116ae11842249296a4ff3ba46d3872918b61e92774cb570bda500c7748463131e49fa774cd810c0a04942f68da70012218c5ab8ee9280640cc04f882d196332c4a3fc4d528c612f4a3f9294a0671d7c4318b57024a20b42f68605011a11849ea84d528c60a9c2fe82270a0240cc50a54038c0a04942f68da71b0200244318b571dd2500aa3fc4a921753ba634c86b30d6a263ca2b8f2328f23ba431e878d12023cec4c58c0f128e252c26887d1040651f628d8696a8f7146c407547991c232ba7aac78d1ea949fe43488590fa232bc4b18e96a02322d41144ee98f0e18ec2bc89490bea260c40485249b0349fc7d690111dd23602808d011001a369c7d681250c0a1d7c62d87a30d6a2eac0d754778f1a1e1c88d8cae98b72d5c4318c5b024940464318da724fe2d5c7d68125105a17b4302800f017e15f480885f90ebe1404a3b84011912135c2a0808500f226e464392de9913218c2dd8713191151de8e38862a8eb1ad40469129a2521e8aa2cc5fd0a024afea3a8542a4ff3eb4092886316ae20b42f6860524fe01b495f94590afa17e4280868b1f1a16ec26b854128eb10048e35459a4fe4afc0928da716ae2eac35a875f10c6500e4169236a57f3eb42f6860520224afa6d3c5ed0c0a516409487812022369ca3b52bfa8ea003a6d3cb570c0a51643a487810f724afc34c8129024a500c0dc81cd005602340d794631b4d500ea2c8749280551de7d6800f24fe51d602e85fca8e700ac00754718d5e06fc114546f8f02) (q (ReplayFast.packedGroup 6 0x3d8c0e88cec80730b0411684fb0e9200e49bb818b0db609141c9847508922cec5a28be714a227243478887034a265c3be87be834b4ddc33687490e2611fc30f87a7034a319c0fe902898cf12f40ae913b075245cc2538d791ad2031452a89e502160d7c26e85670b310696093813f034a319c63d84bd07520d3c6fdcc3519971f9c1764c679fea46a2347c12707a60d8c10681ad186a187c45782d105d600dc416832b276e0a4c178848f078d13ee2568038858308b41228d4d041a311c30f420d87a63d346ff81b48073091411686db133a00e43df861f105a1eec30790fb0582062c1c9844903aa289c0fe88871bf222ec5a289c9041a31ec814420d8e9618ec4ce800b211e04fc0d28037186a259c1a783070751075666583b08073062c11686db08de13ec00480391bf21a3c1068784807313ec160822d048a062c1c984490072075476d8ccb076220b430f8eca89f7062c11684fb1bf6319c0e84dfb831613ec1608393045a11d40f1874b05323d8c676c26b092e30b431e44fb845a1b6c6fc868f14ca30bc30f861910d613ec6768fce8583062c116899d0db6091423a8449024e048c78d8dfb185e43ec74d82c10c3e12cc9ae43b1876222f26fdc6370402078c6fc42c18316049c1c9822d02463c6c16086db048a1d7c6338df903ca019402f8a650c3e183c0d48d9b110e200ca228a3098cf267423a839303c6198c3348ed68583267436d8c3b18f607e48148df90f4e3b6c33489c1092e12446eb422d83160e4c22482c1045a03b40958117024e048c78d872718ce31ec0fc90290ebe33243d084b3160a375c512824b04e20a2c8838dfa98cf0e4c4a5844918ce252c4c784b3097a3d841b184990e1209d2116c18b07260b04122822d1c6e289c4c7894b098e3d843af87930f221e2c443863d28ae1c9c5d2940911fe4faa7b0cd15130d355e6ab84d49cd3182c5154e37872611244a58ccb18cf135454a8c7110d6263c4378ba50e4e23fca1787a0845b062c1c982c1048a1124633822d0ed2332c26a8cc914322a4c3898699190a0a64058886b04ce07340e8886f174a13fc0078c470a321572665c94b131e12cc25e83d306c630d43f39181174908b6633818b07260b041318293053208ec11681cd0cc638bc3a98c7b035e40a4312868b10d639a2633c18b07260b0412284492866332c6338b45194a3bfc13190271c5e0a62665c87d131e252c79d8e2f1f0a3d8c494898498cf484436e860b035e396c5158fad02d6143c0e690ec8583062c1228393089212b40938f61199622f445c882d10fe38dc63382c09ec3062c1c98127168a2d0c6528c711ec23d941e98a27035a1da445787a10e26509a7b2c4491dfe098c149822d039a31ec6ec84d49ec3049c224812528663bfc1318293053208ec11686630eaa1bf49124eff897a135271bc87d024e1c4c392829901623d8c092826709260734443800f07a6424a665c4ad024e062c122839308fe11248fc88bd117220b440a87c905821c9409382c118ce221c51384a70ed2332c6984c67824e182ca198a2b097a50d466442c1824a185444383d3036d062e0c582c1095a263a160c18b095a0b0239ec815110622ea160c2c118ce1cf41228da911be237447091670c7a252471b8e979a2a327a71bc6990dba249c416942f158221f44c189850f0e221c6064da99266345647f8ba498cf491c0c54bc187c218446d4494d871636c2401c4bd02ba0aca39ec18b095a265c8b389970db60b0487d877718cd0b0616086db11d2062c4cb87851c6e1eea160c18b048a0b0463d873d129a454c0fc81fd03f6003c1fd811704da0da451381af035a03ac1f0888710060c843af91070c7a09243338669178218542c387cf23a52f0631294090e5232ba4a6c18b129a12b449d494d858231ec0c5894d182a07e40078117035a080c1f0494da20e1e2c1178419058e1c3c38184ad27b91cf61608c7b031604943938793129a091c60a82c70d3206e4125873d035e080c308494d83160b0463d8793100607e40fe800f022e06b44a6826f0b060e14075494da20e18f40ebc1d70491200e82e9153059607e40fd9143001d1cf60768bc105150dae137863c8583048c513836b07c206b40db89950e7a30d44608e6105d200dc47f905d182a0b044c5473d801639b446088571cc20ddc47f84c713090dae0c58123144e002c1018249048e074c0ea81fd03f60fec31e84ad04e225343c5832102de0dac82e849886d7263c4a6848d06d621344c388030729080e12286990dba20b41018c87061f1a649d487a4840720b49ff418b824e062c0e68249220e4a5c13282928317049c0c581af061e0f8468a82030e7a3e2414c81f91a5f099491a473da49234bc88386dd18a61c0c39e86251f2208bc1494d2f8492091c0e7828f03f207f40fd800f0c7a0fec37f836901d5345692486db048e2ea414c93770f66501a5d4c249039e34549b093411751080e18783d3097a049c0c581af07c2091477f81250c1620b46238b45168628cc6528c7109aa112c22a82031a5e1c94a1a87a09a5f02c40e78299049649244c7886b174a228447f8d2f0d32441c91b870f1d2d34be123843d03ca1d7c15742038e261e8464e9239286a1d8c34c86a71c5e09241238635039e080c6978d309dff12f4443815d1cf9062e18783d307c2049c09f81a518f6) (ReplayFast.packedGroup 6 0x221c9084bd387c62f4a4eec72d13b93bb641493da9cd7263c7e34e238d0a388a58cc103163138de080810c8f2f1e5c1ea4c558e7e3152703c7472455379604390b29ab7054484e4d2d82a242fa665d3251c0d2d663018b5898cb265c88a4bbf82fe4f023bac6030ee92e065eb918696db182c92b4b638c1644923bcc6190ef12c4e30f8f58920b002489148e5915a427a382c8ad2141161e2398b1289f718246f2436b8c062e0218cc3d71fb10c3e3058b6c858318546ad424581ce4cfa0eac4971cd5062e26d88270a8900e60c581d50632091401c809f17560f8411682c111260d944578e61118236c4405830f12650b060ea83e109f60c6401c8bab022e0754160818b0ed20dac66288611cf21e845878a33247e092c1498239039e07447cc436b83aa491a18cc039015a075416083e103162eac08b8093013e09145c18c7b06d60c6420a8995120a07ec11981fd16c60b2c2c3836906da0fec64f8c9311ca45e22c3c86301d61c1442b858696c709b413783fb0c7a239c64949059bae03941379107095a2efa20ac261218a375a18cc8c520ba0fd418c88c11cc223fc8b38521101d0dae0ea83e1170600e404f8c7b03162eac1228365061e230473088c51b62202c499430f863e37f2129c87d110e078e1b283ca83ab094c1018039015a09144168bab061e22f45a289c903aa078c1b5812483ab091401c80ad105a080c1298bab03aa0c3c1b288bd168631c407281a3022e24143af84150c4a4e649178038882b04943928414920b0b1c25690c4882b1d7c7d588870f250c3e122803903aa094c10181ab1756045c04f8dfb186a10542568bab022e0a4c058826103c616ca101c253007207540d181ab015a062c5d58117013e0914101898f1bf62d8c4379107188e18945a1858318e203ac18782688407263c01c8bab06d2062c63283fb040624144818934920b080c01c8bab06d20db40c588dd120a1f4264bc7271939080e01c82391756039412981170405319601c8bab01ca094c0c5811716c608e4101c20305252efe6fd8b6391c2324a537c2cd07960f140fd8e5484a7075401c81ab048a062c5d58117013e094c2568357932e1b6c74b425384a60a4c0e7835694cb1d7c4cb87ba86d70d3c1b28887097a05741d44357853237ec3d9937706d231941fd425381ca094c0e78dfa84a7039436d8d850c2e1ecc3a28d2d063e30d20eac03903162eac0ea825306ae09a41b58bbf0c2d0dae1478c0086af00e45d58117048a075411b818b04a61b6c1b584bd015a027c14981cf06ae06840708dfa86af1b6c0e88a6f0ebe3a64443815d24222d1459c89c91a520ea42ea834f06ad0dae5d58117013e31ec13090c51b0a0b1c0e88eda84a700e40ea8bab022e094c130809f18f60a4c0e7822b2439094e12280391756045c11b80ad105a01b425e8ccb04a6221c0ae87692422502c7d593f7168a2ce4320869b146634a4401923f21f21752129c039015a09140ea8bab022e027c0928fad03c6311c5a18c7104a61d7c1b58e2f120225b44b38b6286d721ac14c88a101ce17ea129c98f0072062c5d581170f421e8c389869905324f94133939683c702b43929431192d075601c80ad048a20b40c58bab022e024c04f806d046e075412981a114ca127471b84ad03c6332c976836b1dce263c82e88e11b510dae4439211168631c40e484a51a623edc8b441e3931e36a446f88e107f6078c0fd8cf506d63762773d0410f260b2c0738e3526aa347271bca650db634464cb8ee694cb00e45d58117046e02b4122882d00da12f466584a5093a2992665c44b05e6430c26a4a6580722eac08b8237097a02b4122882d017e01b46b48a7114aa29940928c47095a29545a289c91996056417a92f299972cf42008b4514662cec5f38a0d197e041426e85410a8a19c434c8eed03ea37fc3b18251055d299625e888702ba48445a28b39139234a41d484ad06be21042ea875f0ed2263c36d87be84a7045c11b882d017e3c4c5c1888702ba12f4908940b03fe0f0459d8b4505e611545f389c9075212b424192ed1ad22f4452a886f020a13741af823d8ace16720eac03917560da423f83f7022e02b4122882d013e075422584551a6208f425691c90342321c96f82530ece1d8c7db907284a71d7c1fb826d04a508f61fb818b095a1b6c532899d18763a8c74d86371a21075601c8bab022e08dc05681d5048908de1e98f4c83ab0da49ea8eff09aa12b425991de831700e45d58117013e09142248393047a11d411b82310316332c0d581a126f212b40ea81251bfe38dc393826d205237647b2c75f199137fe4ce8db483ab00e466583e1048a02b45d58231013e0e4c23a818b0342045c11b9379095a20b4224888703aa48441368b451bb24a3a665c2450072027c5d5839308ea0da408b8dfa8d1f31ec6eb418b999637f201cc68f00720f840c58393198a12b46ff4ecb895a049a6ffc12704c6433a676c3c7212623fc18d468f83160e4c01c868f048a34ec160876910c6112466287250f422c1462c8dff19da12cc73088ff130a24f44a9895f220e504a676c8630e4a33b26ffcb77199133b62248cc898cf1c9c664468f80720f8427dc6231f4d0b061f082450c222f045c1822d9a76268201cc22d0db600e430789971efd06964cb8f36807313ec01c818b045a0e4c09380b10532))) (q (q (ReplayFast.packedGroup 6 0x53ec0a88089033227cc6538c691612431c4d0808907be1e1487394fd29fe0d141a6805b1615439e2248473177a417413189310596079402f90e72076087aa7fc9a107be53f41a2834d00b602d4a78802b193e3a5436654fd85be41a2863c6b5218d53ee1ef886329f6189c7d354fb88ee268436d916726ee4af2a7cd4f517b553de08380f717a153d6355869f15b953ce3c991488df306ec37c54f18886202c18e54ef909630d2a76c2e3069953ae0f582ae861f0c3c3058f19024613cc7d681b4a9d3347483f94e78a26082aa72c81510421f22244c3ab09120e9aa71c69f0d56221c23094e313b22b6c56e94e1154a22e403a8081168a2ce49c08cbf13923294694815709aa174c8b984b50a1629c417b881508060caaa71c8870e2a15943b087a11f562c2440a8821042e32142ea85cf1ba6056c6a754e188c21a7c3558add11722d146e68ca509aa12e425a8a71080a100c10f8329009e3bfc6d154dfa3b249baa6ec26329b73a0476b42d385a60fbc9f850bf825213cc130829895772d1459c89c91a52175c2ea86ed13b22b6c5528abb217d4fde35a93f695a32b445a14fb390563ecaa6cc1290c2a06da7b4c8d12141116e22d8f68a9af15943b585d4a9ab0b5c7934ff582423fd40d752db8ed24b6a2bbc9450aee2af45b94d738eda35caa69c83d0dee3522106cf4d041a045c5d554d18fe222caa67c0d306bd5336354871f0f353d3e30a8f4ea99723d44c353e18fc623c285fd0bf280a4f842854f5b93821f8c7ad54c9a4fe2702a63c8bd298b2d145a1833f18e252fc843485190a217d2a61c35511020ea2a60d38915b552fe0cb819b00fa488aa5ec69d246d421e9c487a10f4a1d8c84354bb90563de2a5cc14702822f42a5bcb09296b321497154b38e26327264cc769110e3262a1bc6011f06003c0be943699bf276c66f54b1853603841e354af8f7e52b63be8c2ea95713942dd54a99d5e3a62a53c7491eb1529608191fea947022c8fa819aa9431efc3dd86290e8d527e0a58bce83a7091c0e99482a93b001c4dc8bd113d61f247dc888302bd526e07f91fea9333c842a15497910e05449b354958cee2b6aa49c17306ca0f12a48c07f004a1512a47cab11d823742a46cdd10d86099447540d784c20a4c06b82ca80af361416689311702015c1478f88a8ff07f40fc947ea3232ac46e886c31d82099411788ea856f07e415b9190a80f0afca03548b96ea2512a44d0eb165908ce11984f50149521e0cb9273221d52161248247039e520e0fd83fa9e5f18ec797548184ca2cb2a3fd3771f1151ee60a81d1039a51ec63d863d28fb1e448804edf9dbe1f025ecc0cd17b151ee0e682650d1d518e34e8634a8b32c244159334a88b2d1445c54078576501aa1ccf8702f604bc7c454358e1e1c1c4984d078e4e341aa18c265039e1cfc14b507583fa41d2014c029026d509e0a881948c37073c30d824903fa0adc8838b2d23560a5aa0dcc15083227021b9c58301d60dcc3885407839e501a098c131006e30d23bfcedb0efe07444754f0b82423c2aa09c8e3126d502e63890a6a81307347ca53d594be1e2c7c693d50c79501e1498bd71829500e3808498a7ff443c6b453fb97ce31642d0895f119e138206dc1d1039a18f409b870701b612629edca5f1c5d4f5e165893103fa38bc14b8299039a035c09b53d583a20a5a9e9c9f1194e37c45f38b091686167c3d087a527161bc49e0c69d0d522b729d8c511101d4ea614c82930dfa322c7c753818aca15a45e7537986d206129b3cd6b1be648429aacb0b1e154d0e2b085df0ab94d0604586b3105e1e9458489c50a862c1c5b089230cfa2c3c5288f45195a0cbc07780f902a235b299fcd71165a092299ec0570309370636787430f75288e45c8dc11689075e31e8dd103ad09c61fd826d04e202945114ae58d76326c57251478d6e1e945848c85161e2944415808708ce451c45d839f065d24364868986a5bf24c416680df04ed4b5630387b6a53722e46378efea4ff0a5c30b81d4a4af260c9ee922f8f0e446a8edc2230452010c0fb435186a212d41d442d395ba4fc45ad82d323b623f2915c1fd03f238bc70f8f88a44b2374649521d85ee206419751e58ace167a8efca051a62008c2288427043d369e64a86c91b4e441a8e9cb170eda1dac56e51cb87c247264588fa6892b125461a51b187c222c475c51a9952a31c45498ca710c61aac34f86b523020544719819901fa03cc0378cbf1cf22b6c8c3c7610f4146067d287978f2e0f7a3aec15108ae0664202875ca2c731a4114515392024d0a8a5ceff18da494a8a1c8c11f4d44963069298a2474ddc76d87baa22b098c0e88df9052643fe0fc8b0a9c630d141a684431c6143e623b90699cc2331447f8c9f20d224ca877cceb07f5433e3dd82cb04ca1b32864c62f0d5e35ea18ac3150535430e2538cc49bd711dc9c0487b86c60e245de8344827b0f541b1836507122ef46f541398272002c09e487790f61f3443b50bf8f8e43ba859c4a323613b9e0ba8ee6a14318c4a1c509f8c024ec284ec8e121fd1dee4ce877a99af263c66b505f801a417a4a6c3d51299423e9be929aa0e7458c6a14189810a0622426c98f109941be25e9366875f18ec1d74fd9933a4cf22dbc5b30b6d3f1e3c8914a9f8b00348644ead8c023ab27ccc6131f892ace4a58ab29eff) (ReplayFast.packedGroup 6 0x9ec26a8ab9158e12043cc91f90d561a7c83784b92a2e374c3788f6f14da393454d800301e64d427b7c815110a22ea726c087017a1f245058d69137207dc2029273239a087a55cd1f9067e29440cc819b24e603041548007137227ac0af85b911c7374c3e4427b831a021c23085a90d561a7c5a28b43067e29446528c710332066c93984d5018232fc240800715b627ac38a87a10ec6057c25c839b1ad2100c194418d8d321ad4305818d01a21ad434c8ab904f60b0e161918084f71a6435a80d115723c6c3058e4d04f642ec4718a2a9aef3ee455084e10b31238e23084bd1dfe33245498763190a35da13dce4d0d6a034434c86b71572118430580a309e63eb47b7914104f617f42fd8dc50a1e144407385830c7a1f4447187d324824aa425e8eff19922a4c3b18c852a2d4aa62309141058d4a4e19483fd05b94906222820b086e24da13dc6990d6e1ad40688ab908c239347b7914101463eb4279860b248212f413d524190fa11846ab427b89660b3416588a1088a039c137827b29d218f421b9412a2831d7c66484bd0f253dbe35a80a309e6034434c86b71ede2ae284ac3cb1b6217f440690949edf0d941e98fad1e3637f46fd831f0fce0fd420785291b620c6c40589369c9b1ad406886991572182c2d487270e2a393403680a31f5a3a2c1e990a89d1753d42308d77168a294465294e109aa0e747dc832f0fb20ca2726c0d10b521c9438a86b51e361a6435b8ab908c2182c85d8d77168a329426a8eff1c7b12cc3c9843a9aef22f44109516967f238446e905d1dd12ae678d860b07ba02bc5f2855f036214449598fac8aaf24ac61f9140887721ac774418d812e3932068c0d10b521adc0c685570fbe10ea44bc0af0ac11f7e35a86ab0d3e1adc75d8103294a27c46f894f90fae296c5a18715117253d464d8adb0fde2cac54d80bd1066138441d8f6e8aaf16a40c680d10d561a7c2ab8ebb020652944f88df129f2296c5f38b430e2a167445c94f513b61fbc41c8bdb15721f649544557a52606321a0cebb020652944f88df129f220544108be716861c542ce95331171063606885a90d6a1adc34c8609167e157c2ab84d71aee0d04230818d158e225c08184ab0d6e1ad434c86091c7a16a20c6c29f0c120cfc6528ebb09aa3eb40c687df07b5225e35a86090d32155c26b85a92482217c35a86090d6e1a642d48e8b1c1a478a1a0c6090abe155c26b8d77015e3aec08189f117ce49045fc885f112e3a2c579834123d535de4cd82c30e4a02bc75d81031aed2cfe35a8b3e9c7b0a7c7d685571c7a237c46e84fe9c7b266c64a8e3d12f2390a71ec5571382217c32f8e8a831b232c3f2818c8fbf12f471e40d1843a01b42d486b50d561a7c35b869901a2003401f8513275a040c043807b0abe157430484d709562f3c26a849b094612cca9e94f90b42065c5f3813f160a2cec3d088b90ebe21f43ef85ff131e36dc8d9553d896616a435a86b70e261c54a7a953f14e12f3e5478a9317ce329c2d0859d032e1c540668bcea75b1ad4068851300da1a64305855e81a301b435a869901a2182c9498b3f0abd4a4e35b843b895610ea068c21d00da16a435a86ab0d3e1adc34c8103010e01bc03d84a90936128c25580d12a82065c94993ad158e2f9c6528b05167613543d088b909661d7c43e87df131e3d5471753adaa7a16842cf8b051612033452d8c8517a226e445e88b914761f5c3f793ac8fbf2b1c65284d509661f7aaa0c5a90d6a1aac34f869913e2329c5f38b090f4253e4304829f0ac2003c26b80bf2a721662a7ccca716121e846f88b4313e22f9c45e85a10b3e22e43eb86f110721fbca7c40d18d6a1adc2d481030d561a7c389871529ea18d464d8a3b14e226e454d80bf001e0a7c0688197194e2a4c26a84b32a7f12ec3c987df956625ba068c0cd019603445638be714ba2cec1c088bd0fb20b6a068c59d0c921f7c3eb80d1070154f63d0859f2a770334a9cc6f1179d16a635a86b70d3254e42d495212a7612a4591553b8d6a16a4289953909521cc2591c5110a1e144c3008f8d0be616ec27384e509d21f4431e800f108e09a459185f10e21548668f85790afa15ec44884a92a4116a6a9c86b50c021adc34c85570b5218042ab84e7114217d42559476aa731ad4a9c84e5242e16a4302c6010a22229c30285f4aa731ad430086992586155aa9bc5b10ab954d620388d8a7df1e2c9f746f995422b7437c84e0aa6720e4a7c553190d62fd2a97c989109a44fc3ca552d9202261a6d5c00d02c236aaa95c94b1c5e24a43c88986aa4f1c4c7618752925324a4a93552991ba4b4ca93c9011f0954669378ca71be22c245a19518aa4b53d45385523818e15d26edc7270202376aa90c1250a1e1444289854b1f1a18f43e880b30fc600ac335551fa3f2547645c951b910621fc5ed5353902a4d4aa8cd1f9270e545ea7a92caaa2b144475685f8a1bb016c86e5269869649a42ae5513823a15f47c685baa93f2d145a1833f18e2066c0cc951101f6527aa88c7610e2e1e82a87d50901e203eca86d10f2a1732fc0378198aa13066c0cb807b221d4c5e7538c05269203c498b5507805e3e1aa82ce331be22d0c6a65503909a18f2a80c45b29ab0cc4a6a832ea9ff1bc457d54fb9dba462435f9376a677132499d83faa227052c0ca50e780e6444a863c4ab095a)) (q (ReplayFast.packedGroup 6 0x6640cd92530286052407e89b90c6a1c543d092b30ebe1bcc3ed895f167e38bc60543c987222cec5a28b4317ce0cfc63881990336050c0a480fd13722a8c31a84e10e2a4aca1c8cdd3117a22e4442934e84f706343cb86b50b521aac34f87270202066c8ff89f11be228945f38b4304f50e3e068838f007509ee2d0859f11721f5c37c8fb881671e5c0c6808708c203442d486ab063e208405988b9168a09ec19f8dcd14a200040cc819b009601240808329043e100c50181ca81671a6435b869f0d561ad42d480d1031a057c3cb803b07d60c7c04384610a2221f45d283850e4a127c25380b307220f2420e8a4f14960c6c6f88c71152206643d084d5027e0aa472c40b3802249cc07e80b3136227c21e4c72510fa20544108391083a13c418d8add079205fc72c44f194762d345ed82dd11b220dc194895f084a4a3c5bf43c9a9721d8c69f4391904229c46988aa1169e539427088d9107220dc19dc5991b7e257a18fc797117a06340438461168a09ec19f8a510332012c1974215a9de0b4445e8d9d066100ee35a8511031a1e5c0af80d10d321adc2d4803b0ac201b418f8891042a0cec43e85ef07222e949db88b905c62d1461a833f06ca03941b49253177a13c41a2439190fa06343cb80ed14450cee35a851101a20cec5d2436d9616037483d8dda86771ad428886990076158418f8215112201b40c6879701a216a4392833b0ebe17943d08d3f161e2c2419f8ca5190a066c45c80fd06da135424f84a7089a29c46b494b9221e23921b6c4b30742078a19dc6b50a221a6401d8561063e0854054889101a217ec6e280dd01d21f441718c34842b1ad4054889100da06343cb80d10d6e04fc7c38177033212f44f889ef194e37c462c8cf315262d0c26a8dd3042a2e948e682b2863f01b40c6815f01a21a6435b85a908c202cc84890e3002200ac01694ef174a1f4439287d30fc6127c25384ad063e0db41e4833b07210f260c6879710fa22e45a2827b067e06640a488ac872317ec3af9141079233221b6c31b21ba10d449b433b88c206343cb86b50b521aac09f81991a7e27c46538df117ce2a4c5a184d511720cec3b186f11aee05fa19dc6ab0d3e53d457d84bb14e10c7e2c591b31ffd00ee35a85110f2e057c0c680d10d6e1a6419d87e50fa20e4401d831f05da003c5c683f50b0a0db46498937063622844b8893b12e63a74a8c83c687231ad428887e50fa2143c0af80d10b52212c4228ba510921c941c885f1001e05dc84b45f1806a30d21c8c18d010e11843cb86b520de3a2c8a086e90bf618f42768f8686771ad42a5869917da1ad42a5851102be1adc3f287d1108e212c1c890bd069a11cc606833b0be22634495898887231ad428887e50fa221244258847106a03445d2854b09ae057c2d486b70d320b7c1708391001e13fc32f86650cce2ae48ca93511eca324a9a8c97312e2126406f8dc4a32b057c06882e1001e1adc34c89371ecb11241998f6502ee36c27b2c15f001e16a4392818d0f2e3d947c380df097a3bfc14a8cc9152604049408ca727693d9671a85fb097a3d9255ccbbd07f60d2c22189368f2f1ad435b80d10c121e5c7d349ebaa6a257a0afc0d10d6a1a64289815f0c120b0c8ca415f8d6a144c01f8009031a034434c86b70b521aac34f815f013a157426b928313d6374c59d8b4317ce31c455c92b396921e82941c3d102fa0c241a58347177a0b8c1b185291b6127ae4f586990d6a1adc0af8513013a157426b803f01a216a49409282a5532ef4735528380121c2a940c799031a1adc35a85a90d561a7c5a48be715862dec59d91cd890e393645c88bd110a1f549a744878f32257c37984871b7b53d49414b498b42166407e80f32a7127ae34c86b50d6e057c289809d0aba135c0c6803f001203442d486ab0d3e2d243d08b0516122f9c62c8c851b7a1c2c45c88bd0b42166444280fd01e62f444dc8bdb0c6a1f549bf470b8e16197c4f54dbd87a205f4184834b08922ef466484b31b352d2634c86b70b520344004815f0d6a144c04e855d15731c4c392870a93d721ac27f470b981621ac46f84fe82bf063401f86b70d6a16a4355869f08c2021c13d815f157227ac587870b0f421c944c7470b8f3227ac56391f9117a2054a7280bd0e161bc456d4ab9a3f2144c01f800d106a374c45c817d10fa20e441b898f0e4a2d243d0875f0bfe162c37486350e162b1c6528ab909a91c2e8e6859f01fa26e20afc5a90d6e1ad40c6803f04f647e428980d10d56057c3858e4d106a22e443e8839106e36f43e8886b0e4a1e845a4cb05161e2f9c62c833f0b3e257c93980f3094e090c5a44dbd862e36f2726c18d0b52021c13d91f908c203444f58b0f0f421c9438a94f517b61fb45d249eba3f20cfc528819b24e6490407989b48e1716a40c6827b23f2021ca8b8dd31ede1c543e487a11a7e2c3c0a1833f2501057e2d486b5031a00fc13d91f9010e1184355869f0f321c2c5478a9115262f9c5258ca7239a49040cc9273197e001c4dc8adb13d61f243b18dd302bd1c2e2d486b5007e09ec8fc84610a26003426a8e4d02fa1c2c45c88bd102a2cca385c4b30ebe20d445c887d131217fc385858aa39b47e400180f3033627cc5259241239a15bc2cf5241902a0cbc3fc88baa39b02f45368adb15361bc49a84e4d8b521ad40c68461010e) (ReplayFast.packedGroup 6 0x18540578c7b2831043e4f4810f0aae26e219dc0270d561a7c35b83c92a2253d456d8b4d06750f2658483c9190a2d1c45e88b90fde21fc53644f1804e1ad4355869f09e22a8456e85652a222c145f386f90b324a149f444f1804e1aac34f86b7169a0f24a8887a115b61da419d87d309e2257c20387d50fb61f74255849f14e222f42268b3b168a2f9c5288ca50b42135407684b3097210941958bf50b0b0f44816887106ce53bc1e582e12409155e0378d3489e32dec5be8ac3190a31c445c88bd0f421f5c702433b93d62dec18fcc85031b22e40afc88310fe02f2068c9f11be231645a1833a804f1aac35b85a90f2e1614392831f169a009c2f888bd0aae03444f88c5902be257a068c6b70d6a16a40c687970b0a17c445c88bd0fde1c9418f80270d3e1aac56d855719362a6c59b8b2b01a20e5c44687c5107220cc2f48461010e49cc524849f094e13c22f8c69f0d56009c56d85a90b0a1c940c68b4516860cfc63887a115f64ecc07e80f32446542a2abcb73117220dc24f8944804f0c7c59585a90b0a1c943cb86b70d6a009c37986f7127e1e845828b0917ce32142cc88bd11721f5c3f793531065009e18f8b4d0b52161439287970d6e1aac01383c9960a2c2462c8c850677257c45e815f880e33a2013c6e9063e2d342d485850e4a1e5c013815f01a21a6435b86b50d561e849c3875f0de20f2454d833b1676316437c89ea86772cdc45e88b90fde155c4469353067629b21e4c5a90b0a1c9434c86b70d6a06343d0875f063e2cdc3cb802702be034435585e9167622f445c87ef0aae22349a983c88bd32f9c2f4431f8b5216143928797031a1ad4355869f15422b7418f88b916762d0c5f38c710f421bc437985e98b3e166437c85f0863f1aac34f8add0dd22a842d485850e4a009c3cb815f031a034434c86b70d6a21f42f487a1270e1d7c37886f30aae0c7c1e484cf02fe0f441e585ff06ce4a221e4c5a90b0a1c943cb86b70d6a0f2437c8b3b117a0cee72687d706751be65f38c590b321f6c4af43c98b5216143928797031a1adc35a86ab0d3e0e441e48b3b00de01ec5f384e125650c7e2d485850e4a1e5c35b86ab063e208440a94e5093e129c05e8a751a622d2c59888d9111a257c25c8b7f194a50322abc87d106a2204267817f0bfe162c0738365059e39641e5844508820f4475b898d04160c6c2ab89550c6e1f2c49b83f711e517a65828b0f16122f9c62c833f194a321445e85ef0bd215ac2cf85990be303f427045ef8fae1f549bf85988bd31fbc53a87c916522cc4419888d010e50341d081988bcb2c145848c59190a257c3ea88bc8bbf127c93e45dd86162e922c2c0d10d321adc01385851749176e6068ee88b0b263c3e787cb114e23fc64f8c9523ce10d4470847907f614744a5838f92da495a1c2c86b0a5108566608ce0807722844c78f3a804f034435a8511174a1ad4288818d0f2e057c06886b70b521aac392802708c2021c256849f094e2c2c01d83eb1d1608541a78385063e208440a94e514da34c45a384b911b213546648a8f0de6467a1c2c8811ba624fc2b58dd4842b30d416887e70fa220d410a94e5104234c479384b921960ca201dc0d102be009c253849f031a021c230803b0bba176c2ef86b50a221e5c35b85a90d561a7c18f8821102a16141c283cf0636110c1fc841d14e234c456e94e5131a1ba441a8954870b1a6435b80d102be1ad4288803b0bbe177401386ab0b5206343cb8461010e127c253831f104220542c28385071d161639284b309aa36645488a9301fa292c6538c85033222e427894b9099d13c62788a70871f0f2c14d83670636110c21a87d10fc624da013c03b0bba1ad42a685df01a2009c1e8821d04f7303411f421d87ee0b7c72240278b521c943cb86b70d6a009c5478a93152a31646428c711ba6393410dc4870f41009e2d487250f2e1ad4287818d0d321adc355869f071e115c226821d043609ec1e487c50bde22f472687d70fb2127c6b485850292443c94080fd004e3bd22c2c5a90e4a063405981991d8a121a1c7c7970b520634355869f09aa12d425c84ad094e29c46988d6915ba0e3c45c8b45067e0e5ea8480fd01e654321c7c5a90e4a1e5c35a850f031a1a6435b86ab0d3e220444283a1072e1f2405986f30de21bd41c781990bde27c4726919e871f16a40c687970e4a02cc037807b197e4a0407989c30fae3d22059c7a11a7e2c3c037807b067e32fc0798196807706343cb80d10d321ad42d486ab0d3e00ec05983d1071e01b410e806f00f6158426b85e50e4a1614440928119921e8425a84b9160a2f9c2d080f324f1179606886b50a222e922c2c72511722cec5a18be718e24aca1c7c38f01a200ec05983d10d6a1adc288850f031a1e5c34c85a90d561a7c13d83c90f8a1f4c3e885ef117a22e43eb887d0df227c44f78ca717ce33cc5498b09125616142f2875f0f263bfc25e93c88bcb057c0c685a90d561a7c2fd85e50c7a1ba44a785e90302099457d87110e261e822f4c6e9017e09a466e87110e2616622f2c6b50d3217942b0889101be0a6433182928bcb057c35a865f09da199c00780df0529161628785e90bca16042c28dc50be218f2495c87d1092356a37cc19924a604fc6ad88c70f2616146e285f191220b8427681db007917be59d8b4516862f9c62c833f18e2)))) (q (q (ReplayFast.packedGroup 6 0x44ec2854b2b8892123401386b50d3212cc2198a2308f202bc2af4b299162223c5e28985086611e2593c5010892263c55d8983108a2faa55dc8870ebe4fbc0ae8eff1892175a4bec0a30d6e263c34c86b525a613ac4be91650a2a38624bec6b50d32009c24686b70146263c64f844909d60c1c5118c9511c24b4c2af80af187e11e44be84332739288e45888871aad25f635a85150fda13ac35b80a3131e12341838699192a238464f844925a6087401386ab0d3e4aa41fd8c41086a1d7c3c8880f02ba21f44478a2309aa33241e08a8d157620846478d291ba644ec6a785d689d71adc051898f0d6a1a644a4894b128e39ac27593eb25a6325431e87d111c214541fd8435086e25f440744eb8d321adc051894b0d6a251c9548949091a009c47f8901220a1f4431e8caf09d6288c4588ec6891b1adc051898f0d6a1a6424689491296251c735892919ae325447f890112061f4431e83fb09d645ea494c98f17ea25dc969448d8d6e028c4c78699091a2fd446e92d3120209ca246c6990d6e028c10e848d131e3034470893b095224a464a448d8d6e028c4c7913f04e6238446f950284e7087435b80a32251087635b80a30d3209cc1e9821d131e12345618949128e34549698c9517ea335a561c98f10d62fd44f58c0d25c20fea4f5c98f11c21c2e68a8c94891b263c1fc8c3f06c613149128c9f17ea33b210ec27307a61adc051898f004e1ad434c80af043a4aa4606894b06c621ac5fa83cb2a5e05b2139c6b70d6a028c662898f0d3227ac51180af07ba4aa44a5848d0e16157437e82730696327c03494f08dfb34549f5448d87ba002409182e1068e42f461a94f1100e12344c242738892028c34c86b70d6a33144f58a232552252c1ee80af043a263c55c81e1174a23fc28c8515100a3c6c007863d13062614139875f0dfa12cc633829495730024170945f21792a2e82e894912dd288e01388870d6a538c5258b3d117127ae051886e938704a40d749b187f62ef4938483d933622c41ed8f46816722c41ed925881471ad435b80a3107a12ac1ef80b3239125c607e9274816720f405184ab07be1adc35a8699132a04f40598449193e53f447f8e308167009c34c86b70d6a028c41e84ab07be04f40a889952352430c43187250d561a7c26a849f097229c46b48add0ec202ca41ec4ab01461ad435b91cb0d321adc0518729132a430c23088630e4a009c04391a902a2135469f849f09721d84a924729932a227442b88611cc223fc64a8c9f187e104c60688f3130a18e44aa45f1861202741a5413d932a398409e88ff0616327c2398cd881a311cc5c840a381461c5ca7a87290d3e40dc39280270d6a1adc068849f090e12ac089841d107a2d14652879709aa17c425c88d987a24b9490b88a913d520f641988bd11724d4c43e888707a226c2419c87f1171121e22b844d1a610cee972907c81a3127c068410f910e0ea2068c0a30e2e1ca434f90370f32044c01384bb03d21f145468cf305660abc0aa8cb28147028c01387690f422c3c65287c5090e2c246428217067e2c1462c8be701a21ad434f86990956127c08788b9117a303443e888310fe36f437b811315561f24a7285ef047e0cec09f85570a1617423e2c44d209d028e0518487804e221c24f84a711722d145a18ca518e25444a7a8a710437113483040a381a2009c35a86ab0d3e12ac05184ad12b2043c59d8b4317ce316463895110f42326c2438a9b0f8a20f494386b50d6e17fc2f892e4821f03444ac849f004e1ad4355869f0d6e22f445c87ef10fe086c6de9511160a2c3c5f38c59067e29444b889c314da1f2459381131066113446c810f0df21e5a4e1c5ef10424b924b8cbdb26a617bc972421b951e2a5462c8c710435028e26480d1004e1ad434c80a312e20f444e18a23095a18ac45c887d1a2640b40b98b0b112216143f285609387132449e8027168631c4a8884ad093e129ca7a89c314e1288e4b883d10d6a132401388b910fa344c81681731122003c90b8a0385c23efa4b8c4ad0146034401389710be247e4264893d117221fc2d48113138710741fd8363226517c60438461004e2d145a1833f1b9a294463885570332066ca8880c11a4a127c25394f5003617c49a58a7092e3021c0138971158e2f9c19f8b05167606643d085cd117125c6253849f010e118406880270d6a1aac34f88d9168a2d0c19f8dcd194a31c42ab84d52a221e845a491df0c69236645c91f90e7a21fc53694d315364a1a051c6b50d6e1a6446c8ecb02da0f4c0d680a309e60d946fd48d982da0f4c26488d9015e41f41c3892ba76e2f1c17184f1a5ee2ef21c3cf1b15160c241c383c4867702bc30a90072831034601386b50d561a7c35b84f106761794a8887a129ea1da45a680d1095618d434c892b12e2113408949718aae18d43e98971138622e443e888707a24b940899217083a27ae185933a93872d1465284d5022612e420e83d117ea26c697292e7267525c63e287c3104247e40438b4523fe066452880c1200924ae46c846123f231bc3cb48d98c2a02bc89094188f2f135408984b9097617fa37cc5570336065c03d814517a117fe30a83d31d71044e24f84a71a61043e013846109aa12b424f84a70b5227a469884250be2043c08980c1237d17c6009801d065116a63e4888311710f2600880130332) (q (ReplayFast.packedGroup 6 0x2d42115c9f5023711242348725063a2c3c3d28699171a112c3d0875f07fe12b4161811b045649241248247290a07340fc81fd098e003c7c4863d06d21c046a9422b88921c943d286990f421d7c1ff844b058608aa330cf8727e50b0e3378769270e0b0a115d167095a046c33081cf03a208ac82e8ec10c79198614980b104ca19843aa411b9702046c9f98d88971b0f7ca7e8789193e0d1404c94f0863b11a41ff8449067e127c5bd841d08960f7ca7e8789095a3e9c6f5834500da026431394f1063a066464f9065027e1b525bdcd69197249cc887908e8f130f7ca7e834c8dab441c36a90f50f12440411782b696e744bc4b881970336050c8734a79867e118c22783df14e235a452a8b7302a2050c8878fa501fa4352234cb7b13290b0e24f8113198218d453c86a7058611a25bdcb7b13eb12b4269849f0e4a0ffc2248463089e044c5388d6913ea2c3c3d286990d521a742a88247290a18d40fe91151ee927d652a833f16e604fc0a88143221e1e4c00880fd27e6435427d8b0b13ea003a5bdc72507fe12f40a68995089e127c0898a711ad229545a88b0f16e70cfc4e48199032e03f40798bd1008a4bca5a8d3870f4a4e248aa4b4987a23cc482b4b37a0aa003a595c7690c22226a594c8af28412c9e3dd911726ed095636d916728024ddc12a4aef98962f4a0bac88702ea4fca55dc09903f2091a511d3c502f205cc836483185c2003a3f0c17f113e41f21a8d1f31dbd08f626d87e080ab218c081819b13e6100463489ef1a52323c4f88be702a20d444e6823d09ba288c02a85650dea174c28385050f9226e41a989be80ab34a4431901b0ba615a457c8f7b0d4619ec113846508ae11842268d69106232fc3f9805494470544081819b13de34a44f88be723ca159c37585d30a062be211ecabb047a288a55dc5650dd6166a511d01b0a7e1a8c57c498199a21f2418284db104e1f7e28385408d6f23fc35b877d0eee4f648f0863c8d6f23fc4c1894912c61aaa35ac8ff0f02303c4c188e112921aae3668c948c9b1abc326469f899248222b8c8ff1b4e238446f8c0d2a0513ae2008a4b10364da41964189820e0622246c44b09a90d0609f819702e109ce041926a843b34a497a4219828a00142ea85d70ae2031c4ec8197154a37c42858b4329a1028e62e8a14804f123410e80a3004e1ad4355869f0d6e1a644c784eb29ea08649698273192a0d0447087df0332329c54984d525da12cc25c87f092fb05445a88d168683263c9698a7d0c6a325447083410fbe06644f98ca718d2292c54984d5090212c425983ef080a100c10f87f1097a4fbc6d18987009e25941948ab28fe323844c78c1117ea2614426894b19ad1f7e4c7814f02a24fbc5fa8c0e86830d045498ca70aae42b4824819a8683263c26a8481094629c420e87c5097247a41fd42738d321adc051898f0d6a086496986ab0d3e13ac31a94f5091a0874013808700f601bc95489b908fe252c13990ad194e2a4c26a84a3096629c44c284b917e909ce0a2894b04e613545498ca7032e03cc4374273931e4b4c2598f61130a4fbc25e8bf484331a7c35584eb19362bbc35b80a3043a09cc01386b50d3223fc10c834100da021c95487df0e4e3c8c5e487d08fbf0fdc3898901131e1ccc76b862b11be36045f6863d130221321a0c2190e261adc48088ff0d3e1aac2758c9b15de53d4246821d04e6028c34c87f10e662e9475d81030fbe329c6cc8341152612042518c0b14e2237c6c087c521f91fc635b88ff01461fc210cc6b711fe028c10c87f189522e9210cc6b7004e028c10e8273091a13aca7a86ab0d3e18d43f8875f0ed2086447f8d81174a32bc75d810329f10866480898f0d320864043807b00de4aa44dc894b098e05144be8d811f0925f6077819713e2329c5128a930516135497684a9049612e480f47f18d6e23fc355869f09d618d410e80a3004e1e84587833f0aae1fc403d89b9215a2e923f8c7a1161e0cfc47f8d3f033605144dc80fb174913ae10e80a3004e1adc374876109d6021c3f888ff120218f4a2b87151d862e923f8c6e90d6e028c35a93ed0d321adc051898f25a608742758087004e1d843f88d3f0d6e028c4c7869925a6087413984eb010e009c3f8819913de34a43b086e90e2a1bb4a3c8caf0baa21f4443898f193e30fc23c84331822335a3f8c14f02a22fd47be44eb804e1d8435b80a3131e123413986b50d324aa44a584eb12024b4c37e84d519922a4c38a8c8525a6216445c87d110fa221c185851523cd1bf648084b3060e50a2275c0a30d321adc35a92a912961ba44c7863d11be40cc37e448d81461ad4355869f0d6e1a64224898f1cd647ac64f847f1202121c31e86e90c6909ce05186b713361ad434c827325a64fac64f8c95111e238424689491296251c31e83fb0fa2145421a91e6891b028c35b899b0d3209cc64a88e125a6223c64f8985181a417421984d1091e33144b684a91d0109ce05186b71c19087605186b70fe223fc5fc86b70fe2240c48084eb043a123405180270d561a7c443827311c2237c1fd863d08fe1ba4a7a8635090e22e45a28ca509aa12e474647f18d321adc051898f0d6a4b4c275848d004e1aac34f93eb193e325422488e112fa18f437489d9154a2ca44438b271656261c9f78abb097a3bfc51183c1151a157c3f88c8f015e) (ReplayFast.packedGroup 6 0x13ac0998d6919820cb44fd887d0eea09a435c8ec500463f0c55b833f1b9a32946b5822705463fda134c74901620a640e881cd04d11dd60a7887f1106066490187c884d31d243018e990f723744134912b0ee93b0e0458863021a20b425584ad026613ac3a48299016209940dc8ec51ba23b0c66e4ec58116118c35c901125c533760588f8903a2073c0bc8edb278913ae41686b325c6327459e895d16c22ee2192c17f177e02c43898f8d254e080e2599040821b13ac092810d10c620b47628cdd097a221c7bf83c1168a11845198203064a12a47ef8769025248fc125829899bb3b1466e8f23195e51e461943258c320c9266eccdd168631c476284eb024a04343b4898f1e4651e43d18bf5181a1a640138d352a5d3b16275810d10c620b47e688bd097a2d146528ff71d893f362758863095600e47ba8c64986730345fa8c3289d713ac0868fbf8116218c4168e0526393e96470894b181a4272702c33f194a123443784a3093630146b44dcf890a1bbc539448d89761232275c863021a022c1d884eb11c7494c6f88b430226238a275c86309d6043266ecc4710c513ae1d884ea865b290c045882d11763f345a28b3d067e29441968d6a876320b425d844b076113ae253849f011620b46b48a43188e2d1459e833f14a235ac0cd832d828e488c00e801f065a13ac182410d821a1de62569468821b0434046846110c6337409281291c0a1d4c3bc802712da3dfc0588dcf1689381666e8125021a218c4168fa51efe2d1459e8b431b9a10046388c65011a3dec23080272a2208a42a284a70ca133767df810d011a218c416897d2672271e0468461105a009c66e8e0507420e744e34fbf92da3e960868863095604cc7ba874905323e7613286cd1d6522d645a88ba9eeb129c24f8f65811a11844168027117a2d1459e8dcd14a21004763cd8b065d303e013882d1612303c99a410d9d8e00e4254810d1d8e48ac3a981291de93d860e890f28ef326743bc496da8ae32bc26790f312da3d264b1896e9deb3e2414c809304ca098c1c992349d8f218c763808b021a20b44be8ce9a8f241746744ec79d8e022c431882d293604344c794571e4632bc26790f317ea36044c54ecb81620a5c398826504c607e4883916c9d8f21bc086c10d1d8b12ac01c4741a2024f1423a9248821b12b43a0810d0db6022c431882d0e923b0e4be8e809d831b6c7594741821a1b6c3a087491d67265c95e4e818c061e0a3a0c10d0db6265c3c284cf257a1d040fe8cd7185904360458863105a04344be84ad1d0222f48ff8b45206203ec19f844b08aa066424f93fe9d0304cc3c98e810d92441c7c68265052a08e4117823b1f213a060998e8107263a7e1318e8b9f8e3e3414c4e8182662f4c7c38e9f039a07f415a8f8d05292f4e099879327e641da086c08b10c620b40868e8117a622f48ff869b0d4e03c4a4f4e81895a193e26781330c9e1b248838e459f1a0994875822f052938c65878b4522d2547a327c4cf0c9e11d41c98f9d0d3d193e267864f0e9e3e3487981fd00ae091a327c1330c9e43cc0e8829505723612327c13320ee3e240bc93f2821b1e4c0bf808b10c620b432784af23fe4fcc718810c8c9f12b43274e4184ca441a327c64f1c6305fc3a78bbf1f1a40f467a84752789193e0998bbf0161138e32784e29c33141405e4e05811a20b49fb921126ce3f3459e8b430292050c2008c710a8a150c3d2801f0cee26e49164dff929654ba619cc191836252c6194dd592c654ba6e2ca01039536fe0dc88ea8ccf0bcc75944fd82660a6405882650b1a16ec436866709f92f4e5e9871719391fae20b87eb11e536f6a5a8a9288a313cc27488af03610be622882f9065d17ce30088a70be5367630080a71ae250dc2be854b0b750806100809900d53626185880e86db00e445683d108ee09ec1fb8d9d0132029465a83650796133c1b689970db609542568e6a86db22b41e883651b620c2c036827b05be36243e8886d10c218b41b68c349b130b7c1e88d89095a4e6a6cec8ad04f60b7c1fb83d11c81362658594ee9aef207c64e4d5b9c1a26126aacc7d131234d64a58d13872639aa674d4771e463ba244cc40900423552328c0230ca22262670c4bd19991dbe17a8075065d0ac615882ab03d61dba66ec46126b9335e4989435092e4b7a668cfb9110252e40a181492939238e8fc8f6f11c5319e0cb819b028605249dd438f88c611246338463131e112479d838f11fe240c66888dd11be23843e8863d07f61e1c2c08989091e25b43884cd188c611244c78c92996730bc96a438f931e3cec1c7893498cf263c4a4894b272d312636491071c5e1e1c4a48cb127b9303e58489c5161e29446e6882d08c24d740468229065e1014240839d1b152fb6416846126ba02342a18ab7090237345288229044e0cbc2028d9e97d72a445498a95080232146388543117617243d14bd3a3fe22f464e923701e22d1459e8721067e10046a28543278652525e4c6c1185e1e04366894917922f4c49393dc97a7263c499944d13052f2649793dc96a3183c6ff4a798eda17524fac99f1fa630bc76f4469874a171c1d1431da522390a08dc22b02350b0e8d6834c8457009c39283ff089a1e94587833f093e29c46b4950901fa25c4887806f1959046e39283ff08d2046c227822b097a127c0898a79161e))) (q (q (ReplayFast.packedGroup 6 0x1acc4318829095604cc101866104c63a2c089891b18c622ec59e8b4316c231c4492895d1e693a2e20e84b907f633340e78e14840705fc5df80b10e263e341018ccc8c371de430d8d6b8ea63426a2b8caf28f243cc82e8f4891b313240bc8dd68c37186c1928863093e129c6848089004e23640898d6914d629c4504832d1d2220cc43f8b4527960cfc6e687610eca3504864863491b30c9430d8089021a107446c81510972334c0cc48d989562362693c0891906009c5f584d5084e089c50a8ca7190a06642e688ba9907009c50c87a3084e320a684c4ab021a11dc330826104ca029488393608cc304cc745461b8ef233a41928863021a12ac24f84a70c360224013866117a6044c5358a7114120cb440f8c6311724f2c5a2833f1b9a44bc8c1822697a7009c25c84d51432333454887170e4231a47cf8afa8c3704cc23b907717a607347c343258ef235ac431861b064a113c1ff8d0914f71acc4148d311ad233045a78b5d14f612c474f89f3194e37c45b08b091686072479a9329175e349a74fcd41215a4f0a6b5c863064a1acc414861b089e11941ff84490956127c0898a71065a439c05f87dd110e345c5608b4317db1d94a0547dd821a2d2230dc32508ca11245f6877904671e4c08687dd09fa3cbc119861b20b9342624d886e97db0c9422784650d66218c41484d307fe12ac256849f022604cc6b48a71065a01fc8738bed221e246c63188bb168a0cfc4e48197018a0ea2631c881110a1f2248dc8cf246e22f464e8b3d206e2d8433c891a97db05fc2678bbf20823422192c32517da318c04480271ad61274243896d02a232ac65687651f6d35ae6318bed064a11244318753131e515c657947912da43cc82e8d8112de262c4a3894b072a201c64f8e9307f61a242234c6397da0434a3484490ea61f7476591070472073c0e68265053204cc398885910d21f44177831106912fb619283ff10c612ac256849f17da02242268027090e35a4538832d1d2220cc43f93cb16861d9463890370f492fb60998449021a32e483b841d039e3a7c1fd4325864a33a23eec753157641e2192c3ff10c6043425584ad093e0c94044844d004e121c6b48a71065a3a443308881279622e45a28b43067e3734638819903361e94887903700361d1e33d82208cc305fc45692e504f50cb606087a50f4640dc33b92be81832c3c584833f138a06640cd8d450a8a030400f8bd0864b04cc2249077062707440e6903d0cc104361928863105a0434189812509d60cb4271c9930c321d1c70387c10cba196c4e0886f095249fa192c313065a3efa189c863064a049408683131efe2cf45b08401110e0cb4231882d17da023435c8e11124a3ef420187dd004a138a5f6c863064a0c4c1968bed0c3251ac7d04bed864a218c092810d06263dfc5a18c71167a2d845a28ca508c620b43598925080e2a76359888707822b048318f35039212d43b08a818c9629ca189c325024a0cb408688630626172430c88e38f0a51822e4c08d08c620b4359935d0762303c24084c10f4607242e4431382da21bc2548fdf025248ac05882991f1207440e7826504c6024c31e93c507f61a2c189806a873f150c49289230a06102c7f2432590c60c941969497073e271c5ac462f85a230d21cfc32d16b20c94045810d08c6218c416862f15222a4c5258ca7190a0cbc6b5839f117518be192808b065a04342318863105a377483184b309fa4d04976828918ce39444f9839d218113f63c9875328720b349f981f90e6202c2192c863021a0c9435c84fd0c5e022c4168a91152610046538c850a8635ac2e588ba8c5f0c9408686b90116118c431882d255e12041d8862f094626aa317c32d10dd13f6086886326ea05fc27e832d0e8e0c9408686b90116118c25994691aea3a0416582cd04ca0794344863d044e197450a80b1194e03b478044fd864a043435c808b08c6218c4168c0f26ba37b424083b109fa072426085c997da2a042e48a6b0806384227ec325021a218c6078f350d72022c23184fd11c60a1c63144fd90c604341928c0f1bda3cd4375882d08c6022c35c935d0762120419684c115022a1c54e8af10e6618bc3b94325865a218c41683250e8e13f45498c85117621f4267921b1d3113f6431810d065a0c943a38ec309fa337439881790f0a264c2678dc1220113f60458463105a13f2762c3b113553b0e19683250e8e1a6474cc99325790c96045810d08c6218c41686b3064a2fac6ee8481076213045408a6b0806101c198919d17710c9608686b30116118c431882d064a2a445498a95149610046538c7106620cbc2a18d6b03361e8ca488677018235b2192c10d0d66218c47183250e6207e464648e3905a118c04586b309fb37741d88481094a26aa1d8c42508520cbc8ce8922865b0cb4092810d08c6218c41684ab095a04ac1d884fd0c321d2405888e3134f12f444383c091c70f4c0db81b3005622ba27ec82d09d71acc3b4923687630cb4255812b095a04941d886190e920a64130885d09f90ec6253849f09560cb4092810d08c6218c41686b3076222f45a28b3d168629445b08c7121be393c492892312ba1e6c3b0876519363f9451a832f0656021416e43b1895a0cb4255812b10c60f4c7ba8237134e024c2d98f88865b0434231886301163b0c1d888e3022612ac256849f094e) (ReplayFast.packedGroup 6 0x218c05a882903a622b413486b3117a48dc64e8b450ece329481b853ba0a2044a05ac86303a602d429d84bd029a2ea4044819913de37c46478b43298641925d4c86303a602d429d84ab28f23c8c25e814d09520fa408684771752221c6f48ea713de323c68c8d5c9bd3218c44381d3029a0df46f488b89753263ca3c8caf1e46515ca3b944b1892180e6c0843c8a7721bc05a88630c06221c0e9814d2622129c24f80b510c6180c44381d3097a0534086853b033227bc6538c8f15260eac26a841f197114ee0868477095a04cc036853b0db61d24058824724920a640e68ba88c07180c4374fff8a3a3a4a301c1d3016a12f40a688630c0602247dfc199093e329c6f88a93168613542438ffe8c07074c05a84bd029a0434256849f094e180c29d819913de329c6798c8f15262c2477f93871972107c21083a305660aac3b380cf0d4e3efa301c603034914ee253849f095a02d443181d320f22c3c5a29387117a22e440f853b1f721e8c80a87a4a0f301fc03981d3016a12f40a6810d067e272465281971dfe349465c841f018a0e8a05ac0b50fe3515c7918caf28f230345fa884d0c7a24043f85065917a126c2518089103e204c74894230f9235a424387c51b322a4c07d8ca7297206622edcf2328f2176a82ac0271df1176ea3b85da816b12ac43181d320aa022405a9061829e06646538df115262d0c3e28833117a207c409905782261f2205ac0b5021a1e044cb88ad242e4b9447f9330a0ab0434588c3d108ee21b45a4800b25ca2fd46068b11242d02d625580b485cf11cc705834d06160b9c3e8504f9026207c7488b33279622e43b1876716862b6c6388fbf8e421e92797cc0d07960a6c1b790ee99530aa43d140b59f7e009c05a9325176632a470740b583a63efc04480271de204341e88133115a20c476592e5181a3ec405a921705c23cba418c8ad07a211cc5de827b06c605f40bb883118693efe43181d320aa043443683d11142413c7df5055829e1da47df806d1de2066469f869b0d4e37c438b8adb168620cca2a4fbf821a3efa827c0a502ee0d9490b9049861636c2819c47706da05dc5a44f5380ee3d4a815c4291355407e46984591775023e0208019011d40361ee900d035940166e98e909fff22f440f8c6311713f3645e8dd328453efe23b8ecba5ce3b2a5dac8871a2e2b045a28b430eca0cfc6388e330f4a03bc5da4fb782fe22b43c984cf05360f2c1858ceb07f6252c24991dd13193e7e456817f04f53cbe1858f2e9eeb31c479a40578f0a11ac0fd84cd1262523c02b8f089e9307ec26690eb246a441c6c28f6100ad3cbe1e883449d970f441a54d278f0a4fca684cc85263d238e0a888871bed236683c830902f202640fc806b1c3a23649e2826504c61a2c11994850c7a197460a47799576091c3988f8903fa3e32101c29904c2029469341d3840604340e986191e3e12ac47141d38ef2074a2d2c1ad0596039462841d390c6080c092810d025216942518fdf053209846288d0f110e342441486b311762d1459e8b43194a2d8463881d308ca2a745dd41d382520a641308c5104c6099405890790fba074411981d302ce0c3431e86850401342608682030b4a3f7c2558d088b4b04a478f83dd0b4a06b462882610b660a622d2c5a507ba3c7c0948c7b02c20b8461a94ef0b6644c41bb45a587ba3c7c094816d035a314413083650b4a03aa745c13306c60a6414981310e9e07826dfd3fd0f49080e3bc8202865b05e418483d1065a3cc253dc6db0f75080e4318a7b01123a2c101882908ca1ae45e9897d1b7e2a4c50a92af044e120427e4dbf994e32144e2819924b622ea101ce8b14f60224431820302a2221c9874beb84ca36fa101c2030e9225b45f58eb29d87099414c4e8b94f60224101874910c63a0434c8e8b10521194761813323f53b0e2558b589d171d24740860318762fae36684ab04ca04cc14c4a7b84061d24431810d14f641e404c81f91c3a2bb44148beb1a2e2d1419f8d2701da38ca693c2990fba11ac7844beb83f2337426488d923220a346fc4aed88ee1b6c55d4a7b8e923a04a1c8dd1291a08bc132921e8c9b366c11942038ef2080a30dc67915f50cb62388233064b13246cd42038c361acc4318829064a080c0448bd3065a349c4be8beb09aa12044d5432d90c6186c414820317a60224359832514f60cb424d8cc3152628545849063044e3cd46f68d310cf61bac5808772865b29ec19688630c3620a41018bd301121acc1928aed0c9a2fb6240821497a7101420393448c9b022426a8a19199a2a4454986eb18d2329c113864d225e47ba576c6b307de0fc483184b9190612c45488ccd14fa31a4375864d15da1cca53dc32d0406022430d86b310c620a4192886f0946126c6618a93142a135411384fd884e26aa196c2030112186c359886310520c9408684ab093e129c27e8bd302260cb453844fd82fe22b426792e88407186c359886310520c9410184fd17da221c68b83c1167a120425c8b6114f6101c4924bed89fa1d4c431861b064a080c08684cf10de128c24d8a7b083a1f74398809903f205e470e902b1bad1f7614c80b104c6407227ec8630c361acc41483250406043425581330cc2098413182330fba221c9898e8b15822d0c0898bec846711ac23883fa8407043410184fd0466246e238905c8407)) (q (ReplayFast.packedGroup 6 0x39cc00494f08fe702d43098997294d1dd643181310412180c44384ab02a21da43ba84bd093e129c94d87239972107c210908284131fcc3918209095235aa3f9c7230956082239dcc9508e623cc9c891528413082439d84ad0fe5082667484ad131e515ca3c90f320ba2a2c31e8901130e252c66b820907f533a643787f399d2218c098860302a2221c3f98087261d1fce67481310c06218c44387f31a17476471947f390c6221c68584a7093e05447588ead000a0314063810f074e12e45358a4106061fcc3ff8f239a2e2b4656885d29d6302d443191d907913ab60138d25022201bc4f48cab195a1d9481b4ce999d23ab4256873b931e515c65794790e7643cc4b2905d2a593ab6099905b114e3e341fd82631f8d33a605a86dd19d212b44c7945728f243cc82e8a8b0c7a240469a898699d304cc3ee88a788de3d22301c131016a33a445384a90c0641bc255898f195e51dca258d8113061d4c559460399d2229c25480b50dba3ab44c794571e4632bca3c94770c053ab625588a7816a180445392170f0e1e342888eb099d333a42558793114f02d490b8511114e3ab49624ecb816a144445385ea985302bc6144e8b816a185405794169cbb02d430a8d9da17e270a08cc0b5015e185436e8477188a2aec08c915a9647009c7f947339a621cca436c5010fe334a42e8413182621c8e05a87348bb70f4c09580b50c264004a6c433b98ba218a098c131095202d42ed861502560f4c80141318676176c09288630e4609a45878b09194a321409887c50fe247e4251849b031b06346b447f1825202d430a83188263176c391813108c20cec092826910de16a65848c85161e329409280b510c620cc8fc87970b5104c61e98129016a1854057941925ca26c40b188af06c61144170813100791c8e09480b50c2a1b740569007035d176e19d8723004e1fc49928ef9095a176a3f8c86d09561fc2436c7230676009c4368ef1010e01b482a80ed07a24b944d883631d1630d424792eb1d96279619983c690db21b425585da90db1c8c013833b016a21b404388ad054a32ac09f80b50c02545490b486d826620c405a860110da228490b8ecb0a223e0c4484723867602d4591876913ca4c946658ef9194e2c249cc87a128ae3c8ca3c87190e462fd460690090cda540a4f2c7f109562792588c8b90c82499459c49e586762c8c588886f0eeb02d44318769029e1c5c24f84a71ad21dd445c89e5168a2ce419f8d29032e066472e8013018e044238bc4bb0896123450c8cc9151a1c5c3908cf3201207cc159477590c621fc253849f029e1da405a811314e21dd4a72807d00e222f491b8bd1168a2ce45a1833f1a5231c40cb93870f42031c68fc5d10c8319c4320900896473e5c25488ad016a2c8c597cb2f0e612c8e05a86dd202a143c5918f8d1b3a347a80ac0b50c024c0ca1b4f97915a02d430086dd10ba485c7cb85111f052bde3c289970f6d0cee19d80b50c261b5c688496da926224219dc96d25d60cea509c07b01f6066a501d0ad032e052c997433b867625b6255896c8e6747e441985a88d7b1b7465a8477172649248798a228c9f190405a8ae915ee1af431987328bff02d4160433b90c640544b6833b027e05e40b9816d001e17fc32780871426066463680a28c9f02d41e892171122280a2ffc5ff0c9d0cee4b684ad067517fe256896c867725b44319015016a193c2ff833b1907009c23080871426028c5488a9318d2329c64282290aae06640cd91f9106616a400d81451371028e230802709aa127c25389ab084e028c1134a13810e009c5098a93152a329c63881990b9a1e8a509c08708c2009c26a849f094e26ac64184270b9a284c113504b88c2009c043904b0451419689381cd2549416e0e7847520ed412e141819aa02b02d4300870511ca14442bc8d1f0afa2e2c6b89521242d2d660b481b48c332f44a8d44e38d5e14bc56e85d31082508a211cceb1ed5074e31d86390dca4aea086c13f259902d605a812510c6074c21184eb09c612ac25680b5202a04ac08683dd03a618645ac5015816a108c09281d309d6218a809c3dd089211946258b2900120b840e6904a884702d4632842310c6074c05a81250ed2221c25e815d1dc604940e98769021a218c62584771885108e3f884ab08453eee0948b58884721bc05a8423007204ac08683dd016a0494431888703a612b430c87691dc7009c9e54619824a18643a48299036e06cc06f8ee296b3186418c4423816a043497592e504f622bc05082e125ce5102134c769004e1e8a05ac1d3016a09a47dd84ab180a218c0e98829156e2c3c5a28b692652374c68b88bb1f722d644428aa90d664e243d180bd0ec6108a7ddc86f03a609a425e814d10c602d408684ad093e129c7dd8b45067e2724652912f1d4e4d248288d251ad2031452183a9074622141814fbb90c6351c05a426984d2218c05a882903a64c74602c49b09460cfc65290511ad229c4602901321cd3ce604486b908ca3eec0cd8ba91b3227cc55b8b6917a631a42a189231b8e1fdc7f3426984d221ba6f4c47120b509a643180b503a6346425582689a3320a404486b9263a2ea6232833f1b9a32940cc822705464aba134c10d07a202d443181d3095a04cc13484eb0e9202c40e78c0d242e21b418588a9062a3f0479c44eb905213aa134c4ad0266) (ReplayFast.packedGroup 6 0x2d1419f85571c66031c14483c91a490cee431888706762c223cbc5ed1a561e8a2ffc3d1016a133c90b830b078e0446a5883891cdd03a6086886301d2221c009c01302225112009c863021a221c2a594450232218c009881d102204340a88887016a0cfc4e48e3303320f24063932f008a0e9c24488412746533a2fcc26706374fcc058411190c6221c08c80b5194a418c0a8833f139238cc0888198802704340a88863110e046405a897d1a2e2d1459c833f139232946948e3320c6004c088854b0bae1bc4063932f008a0e9c2448841299e3f2ca9141118026011c9978091018a273c1d38a3f1a0103a605a8cb507a2485c185834b1cae11ac99d40a3821a218c08c80b50a02028c2b181110bf218542ff87690f2e37b458482170b9e1744443813f07a606c4279809701d2094c6d884cb101a0c6a3cbc10d0232218c4158463134e180e05a8615046d17fe2fc811910c6044441580a30ac614040868603004e119c2ff888711762d1459c8b3d168632946948b6118e2173c49287650ec21d3e0138ddd20c61e9425a8407150117fe2fc83d30bfd180e05a86150232218c415810d015a289c0d78887027e2b4445d45f98232218c088882b0146158c280810d030e180c437885d242e202440685f88c07218c08881191056028c2b18501021a02d4152814f0ba234a459c88bc830f221c0a88f228223028c05a81110c2a02bc1ee941900c6038c00782e128be485a088c1110146158c280810d10c6180c90b8809101a061c42e886f021a17e608c8863134617e2301c0a30ac6140408680b5054a053c8128268822302d465a81110c2a505a088c0a30ac61404086811910c6152c088886f10ba485c4d18809101a17e626791511745044605185630a02043408c80b5054a053c2e88ad31a520cfc5818ccb0332065c9c4801310de429c4eb89e901220014088454b90c604340c3c88702a208742e940a3830e152c051886f0232119c08c85f910c5028e2a580270232218c0c3882b021a021c778886f25c648dc9668b450b9a054465280a28a97061c431811908c6152c43785f9a5c62d145a18ca518e216de0868119016a1e5c857454b8232061c43180b510de485c97185150a322d145a18ca518e212b47c68f89054a123408990808a8f0464a5b886284cf3e343a7947c830f046405a826710ba485c28a880d0a32061c448800f17e20e3427482e1007a16ec8c9823a830f485c40680b504ce14040868863030e02bca0c85b3027e05844438769043a175a0c3d217101a02d44378267021a218c0c380270bf2152c2dd87130f4a2c246428d4d02320f44a5884b32345061e05a921710de04344318cb51cae0e342358233030e12b42db4267821a218c08c80b50c2a15342a38267004e21bc90b8809101a14641c685f9001e0b8401e834708220f4423e88870426268c2668e01279517e6013810d10c602fc2d9888702a222e45a28b43067e31c471981991766004c75645b387a20d94705826c84cf02d42a3854d0c2a0434431886f242e16cc40685191cae0e342358233030e003c170803d095a07320c3c36904ce09b40c384ad0fb909b61e8932c84cf0da413d80eb110e09b496d82668bdb221c0a885d68ab309ec2388b48821b218c08c80b5024a1804301882b021a03b408f85130bda026c2d5855910fa157c45d8699168a2b0419f875f032e04fc68e4559816a144c2ac45ab816a18042d545ed821a03b408c88630c0620ac8de81248ab3049405a8601023217d42fc875f0f0e1e3409f8bd70c7a3784590410da59e046443186031056049405a89270af223cc2ac8b2d010e17b43c9810d1d5517b63018119016a1564092869910c620ac15292368ab3249c479857d0af215ec08c88630c0620ac09280b50c022c942ac806d1ae2009c9669237027e17b2592c0b50c02139427484e70c7a003c3e8878d121217f402f8696924f04644318603105602d430092c50ebe1e1c3c68f71191123ce05a92c28c0702d4300860301da047c04e85130fe6181439acb251141181605a8513013a049430081190bd617e43af87930f0e1e340be8ea70c7a329c8eb8b208c074b3c05a86050c0615f439a82088c0702d430092c50f0e1e3462986028fe702d43008e3e8eeb1a2400787d1062201aa302c0b5242e144430083231d5e181239ac89125861c8605a8601023217ac32c878d0dc5193e3c3878d1f1a180ea55863c864702d4300857b0afa22445f8411180260442104c0b50c02447201bce73006e00cc14a413191724f2c5a28b430ec61d9c19f8c71262e36fa08cc20918ca04c44318209024a221c08c802706460fa63b493ca86470c8c25483e88b53263c5c5892724410fa65bc8323841202d41608323095635aa191c2090232009c1ee846110de218c09280b50b5254443d187a50eca1c8431a8add0f2e2a4c642951e8233082401c84a9041202d4056803910c604c409288870c2a04a40d794d9027e0f9c08c8477097a39f2104c131016a180c10483230e6a084e25e8769004e09a47788a19161e084c519880286470824301813110c60fa425e888702a2332c4f78c8f075637c45a18ca715263bfc68b832320310fa605a81310412180c43187f30eea263c657886f07d223cc43787f30ed204c44318887193222e49e5864f168a0cfc85248f38dba11dc7138deb193e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97e05a860102323d7c2ad86e30a22144c32e87d1001e1f9c01e410d816a180447240e9802612a407440ff816a13a44318125110e18542dd856311722ce485a855a81d302d407486151f4232d409489c322b613a40e6803d067a311460a82bf021903a600980e9095203fa0b1c033217903fe05a8cb50e6207e470e905d21e22cb46fc828d27aa4512074c013095203a443180ff110e097c8e880b5053252040b1425f80261a647ef8163816a32d43ee846b0ef103fe00980b5196a046430082090f26058c07f825f054a21f445084e71ebe2b242d342a5802602d4a1f85ea84bf1e4c05a86010be616ec3028e9d1f15058e3c98209016a180409585f311423e4c7c6412b816a18042f585fb0a1e3e1c7c6930a81d303a4009411f899e02d439881f902f243a2086c0b50d8e391459640ef816a0f5c16040e989523f7c46c40c59726288a051c23304c6481c14a4069857237e2009c119021a004c076812b0266028c03487691df2332c2a3869d0d52329c3d08a930e32123449c406990c60464086801301da04ac051882b11c646f408c80a308c6218c009812b1056047c01f813301da043403488bb1ca20f045a28b3d00fa0cfc5288b61032e051424e84a5197e2f446b48a3b08524bbc47940698232028c4318013025620ac076810d00d217346fa406990c621f408c8013014620ac267811f02f202d404d80c50fa603a41c18e5900d23e8c08c80b50d3215742d88e2081d30a6c1e583171cc503164318119014620aca5e8863021a057c0518013026604642a3939e8147004c095813301da043408c80a30ed23be4665869d0d52329c5498b0920a21e8438c89388147218c009812b01da0434a82811f016a027418483d102f2382c1e884c920ce0f12009c8630232028c43e80c5105622ec5a18c71168a329423180130b6e21ba062ce8b0027028c43e810d10c60464009882b08c622ec1e08b45167a2d0c19f89c916c231c424080ef01d205448b9897d1c6601f403880c50f4a24945da895d043103be0868769079103a624088630232028c43e882b11762cf45b080ef004e021c1d8825f1249004e43180a310fa0434009876907925112009c0a3021a218c074887d0676004a074d2eb01470434152876901d2028c43181190b96009c2328a19097a058c415923682c70f4c05a8615015e50640b184510ab5172e152810d10c604642e5882b08c6269c07486028b9703a405a8615015a505a152c2a5004e03a408688630232172c41585f9110e3ecc45d87650ec22d1459e8b43194a2d84638874f177117e607480b50c2a0f4c0b684cf03620f2c1b284f28b9702d430a8f1e854b02d40748615014602b4795915a81d3218c08c80b501d20a942e5882b07924c722e5c0b501d20a942e580270bf1172e07480b5054a172c2fcc7a307922c3a2e5c0b5196a028c08c8699225a16bc2ae43c990c6043408c8ca510de14ec8408b09190a342407cc833102220743e440e9821a218c08c80e9105603e444381511a2e2d545a28b3d00fa01c419f89c9194a2d84719917308c6377425a80c515822ed449287650ec2361c10cc407042903164318119021a345c5a18c71167234a45a289c902a2221c05a869d0d52455c69280c7018a08640c383a70ec21ffc6cb40f990c603a408c882b01de4c74043811908ce009c086833f1b9a155c0cc819b0452051400d904b1a4903be4318119105603e47d1811910c620ac077931c84cf37742148481098223f45718a8281df0464354869d0d3203e42ff8863021a20ac23184cf016a0cfc5288ca51bba120407788bb1f562ce459e8b430e2634a45b08c710432099c09f814b0792142c553939f13ad0f263e187ff0ff60cac197891d080601f44ae8d2284cf218c08c882b16aa065c03e807105123492077c863023202d444185cb0332065c036807d00e2142c5528aab000e276454480bf01de1ba4260866126c2107423d87dd0822273c13340f98232118c431882b079222ec1e08b3d16c2120407c8923124a10a412fc407135503e6431811908c620ac1e483c111762d142408a511676289408687610eca1d7c26786a90f3227a431a813f028a052c51085f9137223cc12f80f900420a2a1e4c11910c620ac98e8a3f021a17344318765023220ac54087a50e260f22540cc8710c528fe08685cd10c60464415931d13d304343b0876502321aa431a8a890d321d7c267833f194a06640cb8ddd00da01f4038848113721304077841d0cc217e43ee828f139f0ad46fc45ff8232118c431882b021a02d42ff88bb1f562b045a28b390d3a1aa45288d290bae173c10c814b0dda18d44dc807d1ca2007419845ff8232218c4159237021a218c441887f023220ac34e86a90bfe05140a585470f42273c98e49d78bf23d8405849cf8e26118c5288ca51bba12044798403166a26ac38c841d0fb923ce1958331084a01f42608cbf150917fe08c869d10c620ac2a387a10e264c741e4c119021a133c19f8199032e01f403891570cc23e24058826502f2447c7c740e981d217fc19dc10d10c6221ca22810d067623cc3b2811908ca05444318887004e02d419f8dcd139232942ab8e3320c64abc1e484b5124e2a9c65f850b018a1ffc1d34927941635a420291da91e70434431854b910e3b8a19dc10d02a2218c4438027016a152c19d87a51172) (q (ReplayFast.packedGroup 6 0x47c1f3811908c620ac05a82c101f6221c4be88e3078201f403880f1097212d45e88e8c81f702d4300879301f61cc4289817b013616ac68e40fb802603ec7c381cd016212ac3a940fb8f2603ec18d411f802612a400980b509561d4c09890b9023e02c2098c1cd039e07447ca90f3278903ee431806702323e3482080ef89664dd2033c06701de03ec08ec12510c6221c0098769023231749e58a9314622c2434e86a920a248fc3d084a31b9d03ee03380ef01f6218c08c812504d22c246428b0f194a004c82893290946126c18f8d6881f703bc1eb80b51e9d03be033801310c60464077814d023a1da44438173079212a407d93890f461e843548cdf0dde1bb491f8acf0ba90476077806710c604641048027023a4c947538ca71be22c245a19389274e1e9208ec0b50c02047419e857d06462244098825f0ab504c605a857d11220c8c273854911421c8208ec02700ce004c05a8863026221f4167806700260474075c0b50c02218c07585eb0bf6143c2898f8d030216ec06f84e509ce18f443988470e210826009820909520f2419ec0ff01da1cc4918860481ff03ac4348ecb1ac903be03380ff01de1da40b940ef802603fc25488ad016a03bc167c57d06462244390854904bf097c289873081df22b405a80ef01d6047607686050e6103fe00984a900ce03fc1e48769023203ec9c487a30f421aa466f86e910d22fd434c8067059e1e5408e863c859f1a6405a8cb502320b3c27385af10b21f4428a912c859f02d443488590fa214542ae411d8ea602d427281d10cd625a44b188ed181a262207dc067029e1da44318013023202d45878b09067e28cc10b8c85215a065c0cc932901f64cbc0238043277a175c2e882ad096e546c764810d99f6097207fc0130952082405a88ad01de2cbc07540efa13e17ac2878f8c81d702d4300864e80cf004c254806701d6004c05a80af0c2a04a44e1813f18f63f7c07f40eb81de019e00984a900cd03a605a86010af6331c2fd406790c6004c0748119016a03ac0768731007e019c0868173110e054471988e30eca1d844f78df1102220746478b431ba62f6c6a78a75157a0dbc5208575280a0b3c5ec410d816a0274300851302f60432033c0b501d61cc404e811d01d204641848179067a05cc3af84cf06e20b34033820507060ecc37185b50cb10ece05a953717e10e0e26787cf1146244472c885313190dc604e851706e10cf60bc80b5013a1804289810d8fe64adc68e40eb81d2043419e80ea86e7218c009811915b64e3c6f9950e867b218c44383b302a205cc3b08765002602d442c886911721f445a287ed067e272450990ad0aae26e45e88aab157e2914285836f1f9250141b9417390c6004c0138173023103ae4318013021a03a4013811901d61d7c0b9cded246e4f2c5878811103a21fc1c140eb823203a408684cf02e603ac19e83c3079221a45fa87d1057e242470b86e2879312ac00943c38232218c4518859108e268c4c4417390c604340368173110e05440cc8df116864c9a0b9c10d016a22440b988630232004c07484cf04c202fc036802705961d7c75492371bbe4f2c07d8811103a052c43f89b487070cfc5ed8a13215a155c5e842a5909216ea075c0e9021a02d415280eb070616bc2af43b390c6004c013811911724f2c5a28b430eca0cfc6388a13215a155c4dc90a68707054443188870026009c280879706de1d8445c8b45067e272450990ad0aae2f447e48a450f8e0d541b9d4c3059f4b241d340eb816a0a9427384e909ca04342678bf521e60b3c2af85a306e618f41b8800f02e60984075868d1b121f421b8c30902f2442a075c17304c20dc40754373802603a419e82650e2212ac4a442cf816a0a9427480e9021a0cf416742a581d2043419e80b5054a157219ec8630026009c08c871329661e9440e8b0f16120cfc6428a13215a155c30c88b8854b14044318013021a03a40138119016a0a9444387970ebe1d943b0836f0ac60cf428a88b9168a2d0c19f8c71142642b42ab89b91f92429c41a935a86df05444318887002604640c385d3102220745698d29067e2ce450990ad0aae374c4da433d90c6221c009811911722d145a1833f18e2284ca8790ad0aae26e456d90a70c7e18f419dc26512921c42152c0b5099e0b3c15287910d261454348833b0fa221a43f382cd067a0ecc1e18346867b046443189a31ef90cee451884713190a960048863021a133c00982a50a4e1f2c454880910e60afc87981db01610b3e26780b506761e443498517001e05cc13082ce86770434152833d001e05cc19d433d802602d428c94490fa10cee0868863023203a401382a5099e004c293800f0f9622a4185880904c221cc1e7836f08ca0afc3af90f31432128c24d89ab052a10740ee83fa857f26344b0898a854b133c3e788a31096149c1848179079d043605a8601021a0a9405488910aa63e1c2be907f2a250a9607482a504bf02d43008f5f1f1a097a152c0b50c0203a408c84e509d2139c2a4903d0dc63e1c69c85f70ee9097e05a86010b7615ec2be825e821b043405a860100260c8c15280a911223e1c83f8f8d2a2617cc58e42a5816a18048cb8c450ac2157c0078f8709ca143c130903d1f1a0dcc31e410d81d202d4086857b0afa0c8c152889104bd0a9605a84e509ce152481e85290bd5) (ReplayFast.packedGroup 6 0x1124119806d10524ebc35c8fc301e603f4080901f025d078600980d107a207840f6907d05be11cc61a94ef069a0d141b28871061251cc2c341ed87a23e541708c35076e21ea0f0c01301a20f44414811905be30d4a77836510e21f8c099834d068a106c18494728267004c1fe8829117a2cf42008b451b9a0cfc224847101124ebc35c8fc301e603f4080812f8452351469b411981a20f4483e813f1f2a0b8461a8363076e0fec73392cc81a3331408c83d1025e224c73088bf061621ec1e380d1099104be009812f0e4a0f443598f35160a2c3c5838dcd16c221847308cb70fda0c2c267902d29620f1c14d800f071204fc0bf801124660d14036802b014a11240958129044e08a4079810104fa129c0588c8b0b7a203c47a891f11a2072c4fd8a6d03da159c3b0893f0df504c64d08892825f04644308cb7133236e208ec0130e261cbc058411980260f4473088c106160464313817f099e0a6a08cc11d1cc223044628119016e2bf431e8701099e0f32095c11f032504a600986b909b62fcc6c68d92823b004c730830b07a2047431381290fc10476730830b1182231408c83d1016e3b6c08e81299c1212b4058411f802627c44f98be718d22e5466d8efc823b398418583d109924cec6f382e1068a10e44c5411987a203c42648e61118248cc1858389078d03c616f92331cc102d60af932080cf20ac8de4013816a004c03389932611019e256806681d713cc5ac40e994b60e02071c8111369027624e84a514d5019e071809d025202d4009861300ce53ec07487ad02560472033c11900ce218c04e812901c604cc076882b029e37dc0cb887f1106329c6f88a93168641446ee91f9096e128c6a540e980261d2405a86130f0a1ee2071c0b5013a1cc4289812f025203b403380130232038c36c8bb706d604fc7c3817d236a3a0a071c09d016a1cc428980130c2652a400980b5013a1cc428993050c2616b4a23409d8026038c04e8749016a184c3be87770c7a139415285bb0b1a039c14c40e3823e027604e811910c6019c4158013016a03a444380f1097a038c36c93371fed03a604e8013016a03ac08e80e30d9603a42558e06824b00540e540e98026038c0338863023220ac0a780e881d704640338863013a20ac00985db023a053c07180e99b964b32071c0130e9202d430987b8813b004c3a480b50c261ee405a80130c262edc2bc85f30b7615242fa406780261d2405a80eb00ce04cc398809d09561ddc4c98bee80cf03ac03380e90232218c07184bd255e2a4c6428d4d023d038e075875f01d2004c3a480b50c263eec08f814f01c612ac4c9877d0eee3e645db863d0ac216ec036856303323abc43689ee81c7004c3a480eb016a184c1e8877d0eee2edc31e813109ca22442dd836501c6485c4549048823f004c3c040eb81d2019c00980b50c2603ac076812902661cc404e811f0a261cd42f5411f90c604640a78197194e37c45498b4320a24abc99484b701ff128c0c640eb80ce03a408c8863023e12f49578a93190a353400980b51d96485c0f080e9024a004c3a480b50be603ac07f411f80261d2405a8613023e12ac4c987b7176e1afc12f8859129221a416087d105ca0c2c7c28413069107862bc8bb70645047e08f81e104110b066068bf5131626244a789530fa2242c1fd41e180261d2412f80b50d9607845db425f816a004c5db86130afe22420f0c0131f7603a403387490582097c16781830012078405842cf8016078460442c187a2004c3a482df22c202c212fd2eb04f508260098fbb0e92047c074814f10c6019c08c80b50c261edc4c9813100da06646538df115262d0c82892af106612dc2538181917a35a40b9c811103a02f2098c0b50026184c42e921711520c2c2d98bf0823f02d490b8511115617aa074c0130f0a047c0748013016a184c3a487b9176e09940958129053104ae4318887025603b4685412b816a004c5db82650e920a6208fc0130f0a047605a80130c261d243dc8bb704ca3b0c3988179099e0b2a07dcc690372088a078c0130e9202d430987b91d862eda074c0130e9202d43098e811aea2edc2bc80e90e62144c0bd8d1c81d302d400987491d022edc2bc8d750be604aa033c0b5196a004c36c87490c261ee486685610d1613947e7401390c6019c08c882b01d203ec3b48013004e48da009c0e900263f7c078811d095202d40568615025206bca1288ae81f70494078c86300ce0464415931d0232019c0748013067e32942468ddd095612dc2518e0514e235a403e807117a203c4a5f40e9802612a4033811901f6119c0138863002620aca5980e9023e221c7d988bb0eca1d845a28b3d168637344e48b6118e2249449187a50c960dcc66f8adb13b2326c72e90451c9e28244fd813f18f6410c00884290396476a08fc86300ce046441580fb004e52cc05a811f0c2a05b46ce411f81d203ec0b987610eca019c08c8467004e218c009882b026212ac5878b690f4a2ee43258cde81d303ec09280e90232218c033914708ce009c009882b023e1bac0988b4516d247e46e988bb1772248c32592b88263021c19f90311e01047e033811908ce009c4318fb31bc20e8450c40e980ce0494431801307da05fc05a860100ce004c267879311ca1c14456829b079603a458a857d0a223fac1ba40fb802612a4009806710c6))) (q (q (ReplayFast.packedGroup 6 0x329c5fc8be71612225447f86e7039245a49f4871f15b916362c380cb132a33148638c7d256915e6009858700ae032c2c681030956266c2d1841d0b56112422685788b5713546cc8a8f15262a54044807300fe2f9c6538c710fba065c38984e68b47004c24d84a32166330453889f3194e27ec634840115262c2426a8cb90112009c3d287a30e2a1c7c56e86770cf614fc01182208b1b004c73c8cc5023613545478a93152a04745f38ca718e23664897819700fe139a08eca9518e21e94013811c8b0f004c02b80cb0d66161c25c84b509a6163425584a3216634c453889f3194e2d3c5b08b091e6a1e8c38a871f15ba19e4491891f10462eba2c6c0131cf23cd4587833f16e6430c538458780ae032c2c684e50b0e128c24d85a300e601fc2d3841d20c61f7454a87131ee9169e009849b094642cc5358d690c4227bc520910f191e2f522d1c01300ae13946cc8f450892113c38987150e3e29c47c480b115ba2aec33690348b0f004c065858700ad163600980570196040c2c3ce791e6a2c3c65284d5023633122bec8a70af3459c2a9ce2f0fb9139e00987a50f421a6c35385372a76166a08ec01308ee040c73c87a50d3226545c640578196047402b84e70afa12e425a84ad094a154c2bc457f802602240a88f7b0a0a18d42b285d28afb139c02b811d019612b42bc857b80260404252849d0ae915e6009899d08ee1b6c1a88ea1185d15d604485491b31156e00988b718c636cc26d871d0e5a4fd42a244e780ae047406584e7096612e425a82e5094e0dcc2a9c5471ad1139e273811d00ae0b9424f84a70196124c54984d508921524a3f83b88a93151c82644938926004a2a3c013072e37c45a18529a00a22f2273c11d00ae0b9424f84a70196221c0a888b9168a0cfc4e48ca50756004c26a8b73083e29c2249cca7190a2dcc7e6405780260474065882900ae12e424980130196015c25a84b9023a20a4273874b07060224a5280b1037208649a244e78026032c02b84b50972047441488bd168a0cfc2538b7314e1015e009811d1052032c02b9453089e124e7bc910c80af047441480568407004c04484650d7213949578e37152206e48b14057917a2d1465292af04064ddc02b8fc706df098c119405780ae51fc1b7820320ba4ddc0e78c5e823b04742548492823b139c08e82a504c609945de86cd0e96267c3dd8517a23236b228ac4a909d31d2c3de44e7892612a4249811d133e1d2c3c287bb0d320e0c04481ed08ca27cc6348cf889cb02246d24493823a3312235c0130d7227cc2008dbb13de34a47bd867b10464f9c3e4411d8196047486389a108a312ac6bf43ed93421b6c892411d8956047211ac7850466098c52f893126ee08d495e411d895a04721e7c01309b613646a443b99aea13d40528f091f210ece16f94ee823b04741b9891b0766029405b82611db64314163940720b90ece474937704050dce160823300ae0dbe16083fb28fe464475f42c184c651fc095c77f12610476065811d025612cc160412b81124abc5498ca7033205444cc8d7e823b1ae423280890196066c4f98c69080226641148d7f037205446dd811d02550cf6a778f028583004c08086b908ca02244cc87851afe05443ae8199093e27cc6538c691526089c114906303ca06e453882cd01ae25c401f81848413133c3c28bf5067904665ed8a6d141a2d1c0fb83ef085e2482065c01301960f64160836f023208241d983b906e6133c4c78c2b22ce43cc31e8949131221f45fa90711a0d0dce1e78373099250c40e7910720ea36121e7cf9502f2073467a8e2f1f110dce1b983c307931d7c7178c532a4e07f48fe43c39f121f7414c8205013234ba1dcc0130206351c41486b309522d14a599237067e1d7c0cb813f278a0fd43ee43b384120b0408c84a907071d2c1014373859640e43a043719aea05fc165431f9f6a065c78491a48583046406583d903da37c45a1831e8197133c06540e999ea38ba065c01302320b04074836f06e20dcc7988103070621f445c8b3b168a296c5f3833f1d76065c036813f069a0b441c080cb093612a48738f8924921d0452b8713207a47941b0438384120b04074836f06e20dcc4c79167185643cc90a863c86e7004c79888290d66325ca598f8886e30b041b78f3104120464254874b1f110dbe08c8233098612a41b5c26306d503a644e80130232082416081a70992040c5fc830b078e0a6ca58834f027e02940cb923313e20b44074436ba40e0a4a19ecc190d9a3722191c0130f0a133c2398bbd1fb230746168c27125a30bc3148af6858304640f68df116860b0418fcd47194e2c2410488b910fa12a417280270f4a1e8c389875f099e0c6e009896f057e252c4a38963120638e4954887507f619742c342e580262674152874b1dc2099431486cd23e10b061608209034e132408c8e25059f3d045fc42c1841238940098209034e132408c84a917f221541858379078e0a6c7b5847d092605fc5798627054b1d2c14c425f9dbe3f4c9bb4209895604620f6c01301123aea099c7b30161046609783d1023230d2097c2df03d904660978ba5061621ac06883d1071221ec1a2882902662fd408c41ed85c60b847ca8bf520f907861dc8c34825f004c06883d103c221f49db88b905c62d1459e833f1b9a10045b08c3506c60ee41a2834710f6) (ReplayFast.packedGroup 6 0x70c7538ca71be2129424e8a93168641440c0cdd30301070e992890f1996329c6f88a93168612a449581c3123524ae1e884b3181a0af495789218bba37a248dc3d10bba0f1c14d94b106ce0d8c0c188910be2018c705886b07f639943e8490f89520e141e89325132617bc2598c0d12130af4479c2df0bba0d1a476c34111b3177414d48bf8a1e14441d78bb7196517be3c086071b6e30642f748ab8f7e1cdc5db484190820d8243dc50f0d2d21dea588e6e8bdf2edc235850f196504d61078134864b0f640968b0b1f2a0c244a68cb705c60d1423983251779004e2f7801290eb2f3c0094873a69a004a438cddb002508ae11580128237046c009486fa566004a1cbc397002521b64b8801290d353dc009486396f6004a42ec92b002521665b980128b0b161400941898312004a429c9ff002508f611e80129097260400945e98bd2004a423d4cd00250d461a880128fe7535c00947e39dca004a139c27300251f86a5280128f9f4f4c00947999a0e004a0c5c18b002500a601480128f2f521c00947799cee004a3bac9dd00251d6e9fd80128eaf4e040094755a3a6004a3a9c90f00251d3e8f280128e931d5c00946c58d8a004a09cc1390025036e06d80128e8f4f5c0094735a752004a398c87700251cbe9b580128e5b4edc009472ba6fa004a393d3e900251c969b780128e434db4009471fa7ce004a38ece470025192632480128e37358400947199ce2004a38ace2300251c4694580128ddf49cc00946ed9e4a004a371cb1900251b1e71b80128d2336cc009468da11e004a345cfd50025198688680128cb346cc009464fa166004a316ceb5002518ae75d80128c5335e400946279da2004a312cf110025186e77e80128c333cf400946159e5a004a2c5c58b0025184e5cb8012827704ec0094135826a004a302c62d0025180e31480128c03189400945ff8c4e004a2c4c589002517e631580128bef1d5400945f58eb6004a2f9cc8b002517ae5ca80128bb721c400945cb90ea004a09bc137002516ee61080128b6f360c00945b5962e004a2d8c9cd0025164e2c980128207040c00945918b22004a2cac5950025165e2cb80128b5f1cb400945ad8e56004a26cc4d9002516ae38f80128acb159400945a18e3a004a2cfc71b0025167638a801281ef03dc00940f581ea004a2b6c56d002515a62b4801281e703cc00944db89b6004a2b5c56b002515be2b780128acf159c0094107820e004a082c1050025137e26f801281fb03f400944dd89ba004a084c1090025166e39280128b331c9c009458d8b32004a2bcc59b002515262ce801289ff1cbc009446b9742004a211c59f00250f0e6038012846b13fc00941018026015c0808139046a3312138c2cb059a48340fd8270861b004c09c8cc4846b12b4080417585be11c41a641018026015c0768101133e1d2c3c284e90f76183434c8235198a46840ba846509ca12cc166808903da07948e741758e961e143dd81751ba250c482e4235933e0f6444e84cf034e0f34816894b128e2c2c21183fa82eb1d2c09591910f7504ae3a58edb156207443bf836f244d040602b817513321144095806d0112040411a81f921a504ae02b80ed02a2509c4f98c69025612cc25c84b509562c2c01f82350d7211943ae8227022629c4235918a846b43c411a8dd1157504ae02b80ed09ca12ac585809903f2387482e948f1bf20a340954195a05208ca0bac05707b22274267902d020312ac58540cb802606544f789f31a52100473a85d080af004c06580570af2124c5498b0902ea04043938f350f4a1e84013875f08ee12a425682012032263c0fb82bb910e05447198cfd0755080600984ad09521c9c79a84770972263c976916903ef2cfc6d441758026032c02b857909262d945848a93040205d415d81030946126c0fb84490a920f0c39f8e2f0792441c0fe8abb20da541427a41f78af20aec0ba80cb00ae124c5498b0916ca080426a84b90afa07da15dc1750196015c2bc849315262c245b282010576112418687a50d32009c1e18abb1c5e41b41308fc6861b004c15d84d307fe11240ba80cb00ae15e42498a9316122d941008a150e261c5438f83c30112009c22687a3042a1d7c23f8483131e21ac18689ef13e6323c200854715f62cfc774867727ba150c4bd8eec8a8f054408744478026124c50a87150e3e022458480270f460c344f984010b2e01342a3853f044219fc56d430d8026009c1cb819b15b601343a342bb82ea032c02b857909262a4c5848b650402285426a84b9096a085420282bb03ef11dc1e1871303ed0aee0448027045105d600980cb00ae15e42498a9316122d9410087250f4a1e8434c80270d361a9c3af847715760f0c83680bf04c20a4c0ba81d111721d5459d8b450dd22f9c19f912f180e4aca100c01310521acc79a87a30e261c5438f82011776248c2038a9d0c35080622484651f121f7414c80b1040a2aec18690350d0a1a1c10082bb088d0866a298bbb096a08620fbc98f0f4a009c0fb45798af212a42c644e798e2139c0cb458da48e15e22c3c5a1002515f600980890936128c8598cc114d627cc4fd8a0918d2100402841f788ee15f2028c0270452089c2c3802303ee014429f45878452089c011867f0a7d15e6009858700ae032c2bc84b9096a26542c681030956128c8598a7113e2)) (q (ReplayFast.packedGroup 6 0x275c0a789ae93af22b41c6494fa65222f424d88b9102235a40c780bc887304446538b0927122a4c8288df1168603ec25984b70872270c77c87690d521e842ce8add14e20ff44e7882b23f2253a4e7c86b139b0f445fa8fc1047e060c5d2830b2961270e45692e3071b32d41e88ba506160e3443ac3c706c608ca21cc4b7194e2c249c48a9320a237c45a189f117ce4ca445e88b91022063c4c68b32831f20e4211859d0b56128c53940fb82221194013806701e603f40c78ccd255e1c4c2ce85ab15221b1c5ff80fa831f040c07980270872063c1548ba9161e1e8a21cc4b7097612cc427802708ca10e40cc91d510d62d6c5388bf507fa08fc43a8269161e2c1c20284071b9a2d8448f8be1134f1a04111487587a23ec40bb800f174a0b841858de480cf213c013846520aa019c45693b3068221d413d83fd2642333450c859d0b5633c243ac84f032e05040cd807b276a26e49d9802708ca266c6668a19255e16ac3b3922d10e9266e25d84b722d5213e013846513e6329c6348a9316124abc3e28ded27121e9425b8763054e16ac56e8e8504451dfe25186208223038c3bf874b022203b41528265176e3a62088c0e30222264ca828ed28eff0444071874b13260cec36c87bb1da63f440e886c72a090cee25e92af1526329c6428ea724a603cc8ea938a80d33b6c3bf81d100d10446071874b022220ac4c9833b075e10e436c87bb1fa207443638df4887320ac04392cc8223038c3a589930676266c08886d90d8e1eec0e88fd08223038c19d899b02060f444358bf50e96264c1d78111033201b42c48ba510b60c2c586880f189a382c21c847c8b130f4460682df0bba379219dc9930e96133c3c28ed30f762edc761833b1832037442785889337264c071874b075e065c6538df102222a4c5a186d9196a414476987bb0efa1ddc7e89357173207441848449046637e426a847f00be26341e88d50875f04fc0a792d70f02181c78b85fb0f6e14441d7411181c6329c6f88a9316864abc3e284b3096e246c4c683d1042a0ff45d2830b11520444136498da65203fa4b6c1b918d525863038d7506e246143dc494d904a2daa49cd27704511f1e2d58ada859305349298cad195637c42ce85ab0ece4e82133c9b906a64eaa071ce1301c620ac1338797168a47e445d8f6f05911e5e2319325067e32943cb89688593118c99288811f7202f46338c6d12d1099e071882b0592166499287c71272099c39e8883168a2d0c7d58e51067e31c43b2876100fa01c40cb87a5028a469a49cc82b23f247fc64e8b3b00fa01c434e86a917ce1d5c211426790561664992826700fa01c449c951b11762cec5f3862492732a845e881450ad2065c4f88ca717ce2c242bc87a50d521382133c96d1056118c2cc9325033621c472889f113e6329c3b285c30ec2057c5f38b611526099c2bc920f15b51f1e071882b0592118c2cc9325127247fc03e80712976065c4a687c30f8e29245278a4b149a2f9c6388b3d16ca1e943d088bb094a1a7435487f52a7624742bc88db1ff213823e3c0e3059224e4231882b0f8e22ec1e08b3d16c2129424e89ab205610944c6832a8f8f4c9407182c90b3224e4231882b23fe01f403894bb032e25343e387c30ff21fd4a4e832b019a26344b08b5e931b4c9407182c90b3224e4231882b23fe01f403894bb032e25343e18923123a1aa420588db169628e425482dc929b20ac231899b131a2d9464291f9129a22ea4cdc82b134e25348fc8c9d168a1a744cd49a7905622ec7d58b450cf2266e6528266931b20ac491891d0d3a1aa44c691f90fb62cec5f38586931b253445d8fab167654ec4b0cbe7084525365998839129a22f249cc82b0b324c94a63439d8c124a4423542c9a64a038c4c982c912c2384c231882b11c624e404391bb1ca60e746cc496181c60b2499289609303002411a4961897a4384753490d837e1ac411442c98592384a3e7caa10ace1922164c99301c625844b68785099e1f3c36c8e990e6e30bc0fe82c919ae4b7c486897187ee11ea4b6c82b1996329c6f88a9316863774252905123f222ec25b815f1ad12586071846313264c943c0891b096636640368dcb26f632ca4a7d51b116d246e456891a929b2b1421147cfa64a019a3c1c6070f0512fe304829f17f2217c288871c81c7038c70941c387b22ff44cf8f46825f12fc241854681c7038c09793250b321f3c0cd8197028605244a6906309722a3c8d18be70385253624e84a525da34c45e880190b0e21cc5f38c6316764ca2476c811103a2f6a097c0e30b324c94476894d09520f442ee812f068d25360368d21196923b6071859911da1da469e8cca91db038c25483d1115a23b465a894d124230324a6c3d11f621774484d4b1001e0b8443b48ed87a21664992802723461e942598b0f067e23b20e1d32f0032161a071d325038624244a7894d10fa264c45089390fa611944b089691526329c642819b032e374c45d807b00de050c0714969a0c6129426a84b51ad125861cb8df11686374c9c6494fa64a54124a6c6071aea264c48d893909664abc5498ca7032e04fc69688bf0bf90ebe1d78bb68f071b643c149398c0e1b6494c491b932617ba484c1c3264a12a41e889090bba04bc4b6834692130f4425989090991243e1e885dd025e21da21cc439121650f41a441c3a64a) (ReplayFast.packedGroup 6 0x12ec25b891b18320ebc6628cf7176e040c4f889ef13e61edc2518be71a5231a4525875f1fa235a45388dc7129a18fc54f8aa715ba1fcc2b285d10fee142c00086488083038c08880d300822cec5a28a5b17ce0cfc51989c9194a418c04892af09aa37742248459196a03ec10a8483090a151c1c68399829a0aac75392532692010c079932e812304440698041168a32948318b4318e22cf45b08b391a5227246e6833f16762f9c52d80e3096612f425a809107321dcc0a888871402253c719819914ae03cc07e84d3077e1a7435486351372011402383a725a2174a1dfca0116b629f43d1876513d10e6625a84bd20c6119401383971bda249c6b4867b080a088a048c4a301f50106069811101c64e2c1df88d914262a3c5498a9514b6329c6388a0114061e4c18980410ee6277415b873f09ea2cb48a64041a7162754081862b032e22e49ba804101220e649dc4a1381c60444069938b077e236483184d51bba35342248459196a270c10a848514260e36189838d0ee5284e0a68a03161e0cfc5198ea724a60aac021886c94074e244eb86a915ba16749c249d78f461e943b187c69387126c0c048d9936e119401392af23462864548859d0b5631a45b08add0cf619e41118227123e01ec206c40d03950efe069811101c612cc25e83bf1a9a13043b9d4f31ae20c4c4ee873f1c5e2cb43a8c1fd1bf10efe0138465096a12e425e938b098208542028407077e28043ae8b0f00de0cfc4368e32877f009c5068af1077e2c3c5838dcd16c2088c8ed8681123d0efe0138ded0f4a16743b9867b0cf20efa260c4b509724ca4251943b117103ee081849b0c5638cc0cb8a711ad2050c55e910f0032005c2c385490702167475240d38222038c07d84cf0ea2270c0698a93152a321450140d381c6044407d80d30ea213044e989d68983133c4e188d9168631c45008a7d150e12042604a0398e210e4500c94f278221024a7c59d230d21063d187a50ec21d943e3c5ab15b91d4606980fb0222038c232802710821f1c95791a314322a442ce85ab16c2253c3a88afb1056516a4a7c765129d27fe5ad8be123b6103453849e989620fbc2038be090832d1459e8b43194a2d8463888408f8f4b8c06980fb01c61f1c4f449ed87de10a4491891f103a236a4f4c0fb01a603e43a849dd955e0a5c0588d7104ca2c2c59690d893af13546ee8449196a275a46cc7c711b1275e1248f610189274e26786d3165a273c13290f126aa3e5246cc4cf138603e607c88bc9083119401392af1bda1e942ce85ab0f8e18d43b286790ea220ac49147c7890229fc54484c189620fbc260475187a2133c0bf88ad11b10e3615b8c1481a703ec071810301a62a3c5498be7194e32140cb819b117a22e441584cf071a270c50185c7003215221c6c0d31526321445e882b1172040c0888ca7032e2a5463880fb01c6009c5098ded0f4a17342ce85ab13da2bec066867b0cf2128c3e340d3820603ec07180d3255e4dd426a844f08b2126c6b489d3071a2d1419f8197033601044208090871b126c4c684cf1385034e08180fb0222038c259838d01a6065c0cd813f00da273c3698751048207446fc93c505720a5a4e7d0f322012106001884081a712cc4f889f31be2296c5f38b6116864ca445e88b9105620444e1815f2a3621fc5428b4b1542126c3e48a3d14b213041f7844f0852034c00193a5070200942c385490b562ebc2db869d123d034e9d5864901a60d824e1c79302fe24ae8808241278924862518d30871b040c07d811101c6119401384a309360e340cb8f01142626ac21484270f8e03344f685c50b8e4f2a3e3c02708ca211c2d582db16762cf45f38b610a92247c3ed84e1153e1f1a16dc5ab08ca4ca43e38a39153e0b6c270892a908f1e945f484228f8f2d2c50080270b562ebc0e583bf923e285c111438d804e27cc6538df118d22d845848b430f4a4ca42d589ab0852109c48f8223044e236c00a8d6f169903ee088838d01fa0efc91180fb152a31c41c2d3890f8d03ee1df814f027e211c1c6810301f6377465a8384877f211c1c6810301f624840cc937500da0efa490c847071a040c07d8ca71526377465a83bf87a221ac5fa8921181a27741df8de8908f12ec259838d020603f407d8847029e051c91194b913ae4c8452284631056270c2038403139d211e08880fb071a040c42384bb09660664036892108c620ac3468071264221b42038403148a273c8fc88bb2a36270a4e7cb45167a29445b08d91065524861e889d71242273a423c4b3194e37c45848b432712270c3b488470f4216744a7cadd087322f445c881d2a350e3607d81110872065c0cd813f029e01b41c6894f13d237741c2c38513b927a608880fb0872065c0cd838d129e01b409f8a9518e24e2496b89dd297e1f1e843859d0f8d27761e8892104f5276682884d508b208524a7c141028e4dd49978019002e126c0a7894f135e2a3c52d8be7070215242c3859d245126be828916a871b044421c8197033603ec25992d7135e0e3441594bf117a2d0ca628c710b3a16aca6049af896e266c4a7c1412446210600c801714aa24ac59d8a5b17ce0e04420854892574ca445e88b9102202f441c883b1dd6152221cc0fb0222038c4f889ef194e37c45f38cf315262c245a19051271210e426a8ddd08b2253c10a84851256)))) (q (q (ReplayFast.packedGroup 6 0x104000882b117a2d1419f81510e562724443917308c6224c59e8b61167234a459d8be70de62ee4727892311a212243198565030e16343fd8b1f09c11226468815109121c7c33c8af889132344443815114ce316c24485ed0cf2361a379c041110e054459c8d2916760004338891b0c62159435d85d515ce1bcc54c85e892372ce46948b3b18b22f9c0008041121623642c688d10ace257c24f8113291524260208001105622f45a2833f02a21cac443846311262cf45b08b391a522cec5f3942700e2242443984230aca15a44dc8aa312162ee47278f069217190c46c49098082000441588bd11262cf45b08b391a52167c2d688d912ba2ee246ccae50ce319bc33885ec912720ac45e8b4318e22d1419f859b193a0e34a8886ef0d3a429c56d868d028a428a412c5fb058e347495694e6903322445ce48098c76082a3d4c699176e1afc13282c712da23aa39acd750abe143c7b946099ad2330465f89fb03ce1822329c0691ee61ee40fe88e91bf2073c147847b086624c2304c21f2372089a2e2c6d919ba51fc1c587a90aa30b348938f9480bf017c22240418082146625680008a232ff44cc83df10cd0106000804113322ff4a7d82b909562ff44cc889313322fec2328d5f26c50ae636c8ecf1eb1010600084ab0081035e2e287a08083010444e83d501ae49ec15c8d3b053e398420a830b0a22379c4b9880e8573182490c870481af0104000859b01ae053c3b487a1161e2c1c19f8dcd194a2d8415c8e610fda10540368cb5112215440c98465017e03f44d244159cc20c2c1ea889d1c1648cc1c4826c877f0c247e28de91f810ae66ee81798d1a052e253932081af01041ea889d099e035c8168e610616242206bc041099e0f5444e800108c6035c0bc84630b36009c0438e5f0f4a32b407e8b0f160e04fc0a58a5116c20a6c4368e4f05e228ec25383be82f3133c1ea889d0136398446289d30716157c28c880d29620a6c832800e8137133c5858179013607e487440d7899e0f5444e80010b3639843f680d70dde0ae41d78027010e397c2ab87a5033221b45878b07027e28ec5288b6105360c5472782f125250efe16e8328875f133c117838b814e35c47ca841485732c2c1c59092845f08bc87981d10da637e415c8734845f262c15e890b0fb9035e000859b13e2329c62c8b090dda54441c687a10d3a2b6c3af8a9f131224f42f4895f119e16da020c0010b36046c020814d097a3bfc6648a93152a1da46538c710c121bb4843868d243244b2020c0410c1231f43c9829f1f0e48f4730409183f6522465e40418002046c2cd815100820efc000811b00820f7c0a883af096612e425a8091194e38cc0cc80f301fa01b4315932f007e218446286530da62cb44e790eb030a08bc87980d68ca709042b0855f222a2ae411a462ba3aa49f21d7d1810002046c2cd815100820ebc1dfd1a31992135465a8765151a2a4c54a8c8f194e31c471981990dda280485380f301fa1a6452b89b90482011423f92f2875f000408d804102a212cc25c84b50122329c719819901da03cc07e806d094e35a45388cbf23aa00fc7c480e31cc20af48798c53222a090215ec98913161c0440485f7165a197c2ae40e387be223c44a82e3217901060a8859b01c6332426a92a70eca1d8454986a9194e0102071c151097212d40488ca70d1a034e2538d6881232c243769511071a044ca3140418d1a2b6a000c3af0082264400080e30206034c25e82bd1c66329c24d8a9320c60244957874b17fa3d6215ec00101a612f40818041132238ac1f282bc81a7040c000804101c6034c1df8e33194e2a4c584906309f3280489a43bf8c121e4c14f8f8706390ebe0208cc4857b0af425f438d8b56426a1c2cf87059a452481f40d38e96267c5fe91888003010466280d3000201040718103070a133c1c684d51b322a4c54a806d194e31c40cb84bf129e04fc1d78087214a24ac4e7875f0c7e518c50c43af913a0f6427c829a870b01044c8810301a600041c283d9034e0ebc606814f071a334c0cb43859bba2a4c54a8ca718e252fc1c243af8c120f6471442418466521206dcdd703fa036a069c04101a6331207dc027010e08a2069c10301a612cc02080e30946227424089ab083a03ec315819700da04fc1df83af139e1b4c12081d108f609221dfc10300823c041ec81a7059f11f416740fb800203ec25180d3008212cc1c684811356109c2128429083a040c07189f113e6329c5f38a4b16c22c244a783bf0ca60ebc03e80710fee1a74354875715b618d454f8cbf1442051412d89bf06f60cac41286488fef253c3d18923123e1e943b288250c964fc2329cca71612253c4f98b6118d2009c6f682231246247c3b287d50ca64fc21dfcca7161228045a6894f13e62d845258c6913e22f9c1c6839d075e2534197832910320b545ed85670e9e19242d58baf1536247c34e8c9a875f22741ec81a7059e0fec13193db0d3d0e760138226871b22742248463059f0f6416741c38b3a04462b2858c81f7034c2598041113e26443c98db7131225241ce40d38002010466284b7097602460818041094629c45018b0f067e18ac0cb806d029e12fa000c0410386038c5fe874b133e3d64043918908c600049578d991526040c653929e800301040e180e317fa1d2c4cf8f59010e462423184b316ee) (q (ReplayFast.packedGroup 6 0x12ac1b940c581ae03121b9c24104c6131c1b990ff2289035e06b86d9004a32d400084491576091c25684ab045f2c2ca3f40c581ae1b640208025196a000406288b9168a329426a84b3095a12ac034824104c60b0487f8930818b035c36c8025196a010444384cf0a3209047cd80c481af01c40208025196a00044d185f90dda2c2464288b910fa221c26784ad0956274c120809b07a208bc2af8263077e297c293407180021a6406b80710e26166c338c60728dd01c606b80710082009400086710d521a32338c6710d1b181c25693588ce31a7433888bd168a2d0c6528c710a764e1c31a46718d3a204440e89150ce24e1c5828b0f18b232944af853b127e1f22338c63515b614ec05e8a8f15263164642895f106e22e206bc07100820094000814f02f208741b08197033203cc07e932f0086011c05180d70b3e16b42ca8ae50eda174206bc0a30ab205e410e80d7117a2cec5a28c591466329429d8b7515d20e8435d863111a245621d0cb750ab218cc3b685d70566220c25b87c9128a2d0206bc0a30ab2204440e8915074218c406b455990fe159c2e940d78f922bac29d8b6f194a127c06b43a1922a207440880a302f208741d085d10eda1dac57240a395a634a46528b3901450e862b285670b6e1f24575876d0a762dbc5468ca519e6035c25b82b286c3329c6f88a931686028a10ec59b24c505e65878b09194a3214051c53b01f101c6038932501da009465a86990482098c0818293039a0fe43ee9115172603f407980010146417416040a38d3a1aa42fb86e90e0218d44dc803f001e0da42638d5280e3009465a800100e2028c3038699095a1cd2051c0710d3201040128001014622f459d8b3917ce34a40bc868b084615242cf85ad1216087457241798082000405188bd167234a40388699004a15940bc85ad09fe2b9446c821d8cda03120bcc5650082000405188bd167234a459d8be700e21a6401285870c86242c572866d095a03169bb8178814701c434c8041004a000405180c50e26167c2d684ff15ca08740bcccb504822e4c2ac40c588462f9c59d88b9110e12b425584cf01360dca051c9150082207440880710d32009465a80010aca159c05e8b71014616b40bc40a3808220744088567017a2dc43e48a3d14b215a42b2891500e21a640128cb5000216dc1d0871309fe090423f868d14ba08741b08cb50482098c3c284c7059603147ca80a300224eac04d421d910e0874338468d8d3232d456988d909fe09045c987130ab31e1434f80c4874301040128cb5000205e6256950504822e4c23f80d7067e065c09f87852789035e5bf8f0480e31a6402080250002166c34e86a901ae05e445e8b3b16862f9c6388071084505e62cd8811103a246448a817908462b1c5f3833f194a2cec0cb84d5117204fc25684ab096621f41d094f30ab105e6354869d0b36534c4af8b7d18e201c206bc0010b3601040128cb50bf205e445e8b3b168a2d0c5f3833f18e2108c06b819682f3204440e85610b6e135c211887317ce546c5828a00804b0004020882b117a2d1459e8dcd14a22d840128467010e0cc41978179208a393c49288d123fe19ce07980fd02064c9416e8a351476090c4db804f039608922e2cd750c0e41fc7b99185104905e60208001105622f45a2833f02f21bbc339456b91a60b720bcc179004a009c3038699010e01044158d7523fe4c947b992bb0a1e4dec84895070b7500960bc8041000220ac45e8b3d16c2118c01280ed01fa4c94339856b124623d42e285ed8b3632722e2c6070db235d4a3f887b1ee515ae01293250002010407e867301da05e434c85c50002010401280fd0ce605e407693250ad617b434c882b117a2d0c6388b45194a2cec5f3859b0f4237742c6875f0966135c1c280a7039a32f4124803d081e11ea2b5c6990c7e1aa476d935f28fe15ac9bb4673905622f45a2833f26ea129c99092230d1917b601285950d324c940768179008220ac45e8b4318e201c42e2c6071aea51fc7b9856b89ea35c49bd40718f421a74a7f402588c605e40208001105622f459e8b61168a294459d8be700e2181c33987830e26161c21180250ac617144728bb91c9e248c46884e115362a8c54f856b0bda2b6a2b5c56b14da23e408945c58082000441588bd16762f9c0bc80710ce61e0c38984230b0e190c2e24673905622f45a2833f297e052c9ba45c58ac605e4000804100e2181c231882b117a2d145288b3b17ce1e0c47287130b0e00942e285ed8cda1e5c9bb45c595ca1aec37b8ae715321d6a038c82b117a2d0c6388b45067e2cec5f3859b193a0e343d086ef0336065c211869d00e254ea0c3c75705fa16da0bcc001008220ac45e8b45194a294419f85c502f212ac0c34179905622f45a2833f029e05e49ba45c588c6021c2ab92af03360cbc2a8c86d093e129c2128a7089132a8c2f441878002010444986d90f0a061c267855109121c4c27f92bd013617122a8c6d901da4c941c5947f0aa112262318041000220ac45e8b3d16c22d14528833f16762f9c2c384230ad200942f6848913722ee47278aa31e0d17b60389112804b01f401283308913190c2b489b90eae2a8c33984e1119e24720c3c46300020104449882b117a2cf45b08b391a52054444389090912167c2d6859511b2061c2ea89230cfa2be2244c90901e6) (ReplayFast.packedGroup 6 0x4a8a054c001095a181c03381a50c0e000436b8461010e066c6cc8df109662d0c45c887d132e1e047aa93770f6d019e256800100ce024434c802708ee32d40548131028f0c4c1244131804e166c0008ea7029a27c430a8be70ece1d8c06bc5870c864022054c0670122009c65a86990b36000406b84d7268602a206bc587158e0cfc1a080a989560db2048c59b00021e942f68847160a2c245f38c850b0e22e43eb88390fde4d3a033c001095a011e4cb8ed280832ff409840258cca1faa00cc17703c5000600c93250002010402380a9003203cc033833b004a040c1e880ed0122028c06b813f02ee05f40cc800f05c23794088c3d101c30edc61a40d78f02181c1e888ad0bf617f413d850f0a260fdc16f9377048a30d414a836503b2003a051c0fd01e611944f98ca718d22a4c82892af096e129c53891d50c11019e2cd91a3004e031425d84b7161e18ac5d440198122011c02080a9067622b400080670c0e1e04051813f028e05042fd856300324ecc0cd807b13722a8c06b8a8f15262f9c64293290c91035e0a592ae803311944f889f3194e37c45f38c6915262d0c21185490a7622f42cf85ad1546207431a801909c1028e023804101520cec23280910002065c4f889f3194e37c45f38c6915262d0c29d88bd11722a8c408881d1666028c41c859f0b5a19242a48635003300646e340a9808e02a4992810301da024401280e10222035c0cc813f0b8a0524267896107a23e7ca7983b30cb10526088804101ae0664054814910da176415e40d7812203843038793008e1194054932501e6010403691d5057a2a445498c69190a4e2c0bf80d6857b02a499280e10122181c023810301da009400092af0966127c25394f314e2418c4b083d11f3e239439c83b30b15044604880a9264a03847698607008e03b40128ca715264abc25994f311221cd45db87b11d8503860238465015203f404880010082166c8d18027018a32745828b0f1612204440e8c59067e37346528c851172127c25383bf11a225640708199044e334427e40e181fa03cc0238001008201bc8ea89b911da2a8c41c85e88153000425680a8819b1c0c5db40a9800202a42cd80911aea1c4c30387b9176e099435f86cb1da6011c02080cd027e05fc0cb8ca71be22a4c5a19063117a22e4089881d18c5033616582c7099a25d410588c70e3102a608880e1008220744088091008e000405487c914ea2cc415e8197033647540a180cd1666108c56288b8857b329c6f88a93168622e40899063111902a60238465008202443c980a90001044604880470002010445e8b3b168a2d0c5f3833f18e2108c0cb80c50ac604fc2e240e181221e4c0238001008223b423280a9814604fc05486070b8a158c2118ac7067e37340cd806d01af1ea439a40a9804e03144238b0910723172051c19713e237c45f38b43084620e445c4091808e010400080d70b3e16b4054881d0122053c1b080a30332065c2ab807100f603cc2ca951b137229e431a40a988ca22f45a28b3d067e32945b08071255e127c253895d14e210a448e409181ae011c0208001102220740488b3b168a0cfc652807114ae2f6ca8d849f0956129c4ad856715be29c4831835b01e642aa048c0010082011c04880c50f0a035c27f80250151035e023804100020444070843900e20d8425680d68223011c2328041000222f459d8b45167a2f9c19f8ca516c2155c03892af093e129c53884291246247435886a512b2044407980fd13721d5c24441118b0e108c0cd80190ead035e0008041008e02440628785004a0384054c8b901ae221c0548891099e3e5454b40e180822074408804708ca000459d8b45167a2f9c19f8ca516c2155c03892af14ae2f6ca8d849f0956129c2b38a7108461634831842901e603f41ad89b915be2a8c4ac84e10d62247a06bc0010082011c04880c50f0a009445c80f910fa221c26784ab0226035c1e8841d176e1afc816820b21d501c62ab807081af12ac1e8902d161616143e587e505c6157443b8c350a4e1a4c1db82cc818b009c3764091961e2c2419f8c850aae10e4038c86d0df1011e00080710e26166c36c8671000201c42cd84ff0db2009465a8b930b5a167c0488041029e0d840518199032e03cc07e8595265e00fc02385d10ab21db40628635117a31bc29d40718122000401280d70d1a035c04880710082000464e86ed102220745828b0f161231646528c850a7622e455187c9077e20dc41c88d10bd1035e04880710082009465a8001029e05e41b080a3032e066410e8ccb01e603f436c8b93265e00fc02380430ab2031445e8b3b168a2cf45f38c59146632945b0853b16ea2a8c1d080d7119e234427081110c69035e492895f09a6127c4a2876b056503161b0814f032e040c0768811103a1f2429d8a93190a22e443e888704f60f44606818301be03842d98ceb06160fec61a849905c625443e84091804a0004048859b09fe035a048c041004a32d400080c501221b643038783057a158499284d70cbe161c43985f5158e21f437f833f202e38d215ecd7506261d447b94091818a01c40208025196a00043768b05161e2c2462c8ca5190a22e4256887d193a207440889a30f260c4c1df8917199a12cc255898b012227742f982bd12210efe4af849f094e20dc3e4914f1665035e65a86d90f0a))) (q (q (ReplayFast.packedGroup 6 0x840d2802700f60ab47199055194e2a4c58487a510821c4c73c85b3096613542269134855b263c63e8e2b097e2fe419c88ff2761069672481a480f7019c0108001113a331457a8461010e01ec7808d990946126c4f98c69034a415427e839c834b263c35b8bf880f7019c0008021198a2bd41fc83ae80430694a82800100ce00842c086dd131e122403d84cf2a522fd489f89890aba3e1203dc021034a01ec1838001029e1da477c819713de329c6f88cf31a522c245a1894f0f4247e439e85ab0c8240242ac81450cea2f6c1568cfb090a0972244c00100ce00840d2807b091212a42f4c4cf0b02263ca988d151309160636e8d348ac31b744c795311a260fdc4a5884d27ba44fc88d4021834a01ec183802708c2021c0cd8d9913e227cc6f88be718d2292c5a18229080a00820d2c07b060e019c00083f90dba160429385610b861e4c18981a5194e37c45498b4309aa47e47b78dd30966120425c87c912421dca2e1cea718da3bfa2b0c98f08920e3c91288a08a4f1b744c788ad0ac238bc29385d90b8630344708475244a1b122ecce2f131e1e1c31e88df1dae307ca15458180020c1c03d83f900ce16042ec8793167e17a46128ee88bd31b744c784c70726324a2eccea7194e37c4252849d15262d0c24691f91ede374c6a545818952149c45686dd0b02303423a893a8b0334542c045c38dba263c7748989285a48922c0c98f27d61d244c54527915a158436e85268ac31b744c78d351e75149e456898f174a34d447f925687f3009c23080870262066c6cc85ab0b3a27cc6538c691612089c3d1867b054e2bea03dc30700ce00044c7807b0dba11dc65a92a922ce47ac9128c93193e24ec1fc88ff0aaa17e472d85611302149a2aac8ff0fa218f445087870b022cfc6c093931d4501ee1838067000201ec2aa90552a0a130e4c784cf0b661cfc7178b8b12021e4426145b395664f744b7855d91be43ca2aac07b0002019c4c783bf0aaa1e4c59f855708e62ef482e952b1dad155e4c791eb1c7224ca2aac307004e019c000898f1d4e12f40a689ef194e33cc5498b091ece1f143d187a513ae44d4389886b15663454a1743bf931e0efc39f8e2f171624043c684c3983a4aa21dfc8ad028630344708ab327b9050e4c78f5515664f74917896e80f70c1c01380670b321e94587833f0336065c0a1807b20aa133c2549531121d050e0a191d5077e12e497643bf8b32009c9998ccc80f70c1c01385990f4a2c3c19f819b00f6065c03388ad077e133c254890e877f009c2cc87a5161e32943e294b925d90ece3d1876713ae4b2a183c00100ce0efc28c83b3075e1b5c4c784890f0a130c87d8e331202329c64f8a931a6a112418384d48a331b5c4c784d78e961eec7e888df1dae344a261c6d7131e1e1426790fb120230b4494898a8913332c6538df115262d0c235c48d23f21096252849d03190efe1d9800100ce0ebc36b808708c2066c6cc89f113e637c45f38c6914962d0c01084a5077e1d2c8378eb2804347e42309241090206342138425044e087c1948647004211ac16e88b9095235bca8d446b946a28ec3e78a6c877f1b5c4c783fd094621ac619870a8767019c00086d72552252c1fb83af2a0a30346168c2f18610ebe36b898f0f02181c3db8cb30e6e143c48092d3114200ec4a3846a80fb01f48cd4145828a0e862b485d0832311d434f839282974a0c1e88b3681af16ac31a409189920f442ee8d9a80cf00042568067029626540488191068212ac2cd88c3026238cc4f88ca717ce2c243d287a12a221d9406b41918296024403381910c3212ac4614191812205340a5800100ce26542568bfd0572021c0c88361994e2a4c25e8ff6812300040338995029612b404883410b3604c4255809b913a026c1d78e6081230004033899506c21864048436180ce0004255804086832ff4770433393423b820a5c067095a00040a583330b3626541a084ab1c66329c58487a50d32009c65a8b9321f10d060008067095604f61ec8995113a232c09e855508290cce03384ab0a21052e0008067132a0246255918080cf12b400080670296166ca828619012204c426786dd0682065c0cd813f00da273c92481d106660e4a1a0c59b13e2329c6f88be716122d0c21187a10b8622e2199c19b034a01b487984ab22290246033814b0c32541425680010122009c35e414b80ce12b400086d70666052a19dd485249209242618edb28124402199d5050666265c2678eb326ee24046168957092e0fdc1fc8c9f08f2297a199c14f0292065c5a28ca7106622f454994e5057b1234089414b895a052c00086d700ce54144cb8785099e3acc9bb8901185a255c7be8c95092e370c5fa893111221fa4349855c8297000436b8067095a053ca8281971be22d0c45c8833117a21f4441934f132e1f4c25583d10152324c64f85f1120223fc58580250fa20ecc44894ef181a0cd4a5840a987a211cc5de8c0d06c609b48498333161630d2012cbf7004a49a2033c4ad0002019c054859b02621b740a58793062606944f88ca717ce2c242c384230f4a1e84321866f29fd06960cb819b027e01b412484750726417413182ca814f1e4c0bf84cf070a029c3a0414b80ce02a42cd8131000205245638b0f0b0e1e943d093870c861d9c8044149867e3294a5f848d01a7127c0694131804e) (ReplayFast.packedGroup 6 0x6162308027010e46fc65589f3194e37c43af8c6915262d0c43580fb073a3fdc8fc8ee9080a109c240818c828f009c04380fd01e6118411f85ab0b3a2ffc1ce8a1518d2329c5488b07237e32a47fb4143931e1b5c3a58c312a6204f67d2870a813728cc9de8cbf042a282c2429347055d01f62308087067e37348df8049873a01246b34045804a00840818cc5000200849928103004a263c02380450dba11dc74b4047931e011c2ab91eb11c243cc82e8d810b52327a023c98f08e62ef482e952b0b6501160228027000200849928025131e011c076821300fa155c8f588dd11c2228428e8e2f0c7a0a6455981430f0e09ac21f84d080fb12f44c780ed08922ef46708a191aae252c389875f1ec63282023c045008e009c010810301da0094992886b0002263c5fa83bf098609b4778939b0aae16246ea40478042040c1e88001004a11dc65a941c808b00940108103198a00040108103264a00944ce874b0dae01141d78ab31816221c5d288df117223fc7e88b45193e261c6528449136501160128021264a1d2c0008ab3186101061b29048804b0084992810301fa03cc0768001004a26548c090c300820544023859b0236011403788a70fba029c0e881cf051e17dc82e83fb0642254c8789379093101be3b484bd1991011e0238041004a00840008995264a2ff41a0906f0571011e0128021020600044ca91810082054486180fd01e6144408d80450dba11dc5c640458b36009c3d28cad161e01bc6528cbf093e135425c8d68808300940108103000226548c090c3264a03f40798041027a166c022809b029e1da424f92dd0e2e2f32022c0010042040c0128995113a398447f813d0082460404380270e523bc436884cf21e6262a012c021264a040c0768001004a011402383eb00f601f445387dd014e0c4c0e681d1039e0a3c6fd90f30bee41741fd82cb06d243c40c240a785260994130826307264cfa03ec025008e0084022807b0b3603cc000814d014e2c3c5a28b7f270e1e843d291f91ba63dbc3b39009017a19145b890a080f7166c0138c790455011e022802500424c9407980ed00021b5c4cb804702a2221c03e88b929f63acc5a29377067e46fca3f8fc71806098c2a683932909011e01093251da501160128021264a040c07e80f301da0004023807b02a2221c45c8b45067e27246528199008a08ac036932f0dba11dc4538241007e492483687dd098e098c1b494030bed01ee01280470b36008499280f300020ab403d822b0dba11dc65a81468457127c2cd802704561e9426a8b0f0972129c19f83971ad10ab65498ca5190a374c24f82ac80f70094023859b00ce053425e802101fa03cc000849f1dfe0ffc65c841f1a1a2204156833f00f64cbc0cc42ad968a2dfc5638391117a39343eb80130b1a15dc4af407b829a4c9408180f3146627249de839925e61d8c50f825c80cf166c013822b19c1011e000802500424c9407e80f30dae265c023888711722d1419f89c9194a01143c287bb0e8a4ddc480873b193d01160a884bd19ee127c1d584d5008a0ffc20f8bcc804b008499280f301da0004012806700f60ab42678c830dba0ce41c59249049250244e742ad829e08740538b0e80f7019c0128021264a03cc07680010dae265c03e84cf0f0a01ec3dd93771202255c61f8c9e80fb053c0538b4523f222e445e88332a36539403e8cf7194e2a4c15e40a7867e32942c24067804a008499280fd01e6000445680670b360cec0538461010e009c3d282ad19590cee0008021004a22b499280670b3603f4079823f07ca15742c289f1194e37c45f38b0916860cea2c2c48d033201f42ef455d891a13f6a5c85de8913324c64f88ff16cd0f962cd8a8f15262a545f38c8518e20cee8fc88b9117a4e1c3d287a10fde19bc59990091072190c2c6423f88c2021c0138ccd195a1e94151823e80cf1b5c4cb87810c0e1edc9bb87390a1e240479d88511d6d00960109325020603b400080250b36019c19d86bd099e009c3d28b0f16120cfc64280711172546c43e87d30b090cee000802101da040c9928067004a166c1e8814f0ed2087469f8b0900da321419d88b90be20d2c1a6887d06160b8c16f82e10fa2303413d89b1001e254406f926680cf0f4445688310be2019c60682df06d730d41da8344804b000401093250dae265c01284cf1d661d149bb890112ae32541fb8ebc84db0f442398bbd181a0d8c4f28c34804b00840768103264a000436b89971da60f44012806d112233dc1b28df1168622e443e80a91926327c47f8907186a0cd41364025804203b4081932500021b5c4cb8ed307a20cec6498c9f1202009219dc3d110ba02a219cc475072613241b543079fee135424f83ff0896218a156cd67009208fe5878dcd073901ee36b838b05820e4c19d406787a20064448800f02960b842398877022208fa010c00100ce263c010807b0dba160468982ad060e0ce47198ca715262c241f29529111e2fe447f8c9f130a112477f84c687cb069436e8d130b02263c2cc87a10ebe1da42638989184a223a19cd18107ca38aa183c00100ce01ec01086dd131e11dc47742ad8002019c03d80210dba344c2c0898f113a13146ad407b8002019c01081a500f6009c1568461010e04c41fc94271b321d742cc8ca7090212e410a8b09108244d2156c00100ce)) (q (ReplayFast.packedGroup 6 0xcfc6e68193073a3feca5c81e925d9047e00383d9023e069c44e8c0d198a05061ec81a717f20de4167411f893e12ac003846500021ae404489990282053c0c989f318d2089c0f484011b76371c5b0889d1cc2105408f8afd061616f42cf880f1b0e436a0a0c00708a104b600086b9011231a45b08227124a07a44698cc113f609b2069c46500021ae4044822703d2371c1148be70846161c25384dd0ca215b430440319ad21d3c05e400781a600c40768103264a001c09682030e960a940a080b119ba098413181cd039e0fac6fd83770f9a0bb4a774203800e00c400088290d66311c64e8b3d0b2e10048d7414180021ae40038463011600c4992810301a620a43a5820307622f4c5f6412d800e118c01880d300020bac0a0812d097a514a0a0c001000e022c41486b326ea4b341549236825b4c94000874b13261b1c79f81d1039e180c7e88c0d025a252c613400780624c9408180ed01a6000402b82eb000e053425e849328a62a4c5188b09089e276423f84851b2a0aac3af867b025a1acc1c687631b4201cc164412da64a040c000874b13261b1c79f87bb039e180c6e883fb129210fc43588a0800f00c4076800100ae0bac06980fd01e620a409686b304323bc40a08aa525fa001a10cc00101a600c4076805705d604b435980fd01e601cc87389b9155605043b48c570871050600080d3006203b402b82eb025a1acc0818829174a22f464e92370fda2cf42cb876708022e7a096c103264a21ac5fa80010e96264c3638f3f039a073c301827b1f823cca018c0310002022c7d4412b832a0ee2018c12b064e00040a080571052238c01887e1161604b43c98219013207e419d42198002124c549906316ca0c9c06986b908ca0862018c00110523de4018433b9c3a41741c24031828204ac1938001011201b42498a9320c62d94584882911c6015c069819710b204fc89a8b0b03f2387401886b30f4608643af8449205d0c9e000882909262a4c7bc8271a0c619840004141825600044148f791d4d04ae09582710002050402b88291ca21f8443e83d116160bf6267902c825709c4000814101a620a445e8001011201b402b8b4516860cfc6388197027e04ac35987a30f4a1d7c38993c5039e11c470e94310c2e07e40fe800f0c7a00cc0ef412b82564f140e7948d172509c6000882904e247fa15ec785132637041e6898b1832335c34a863c84e3000413881c58b320712138c001011201b40a080d30f0a264c26781d702fe180ca508f810f79075e4c98785059a09c40fe920d122625240eb4141800220a415e86b3193a48dc45e85ab0b3a1d9c5a28adb067e050215ec001105247fc00088291bea034c17e874b057a01b40a7899325ae1e043dd86c31ba2252460c8983087e30344888f8508e2105c9e3431f894a247424e8a6885fb000441488bd094a12745a2833f194a050482942bd800220a479c426b800202240cd89f31be231a45258401168608a40c588b7110249da094c6f10845034e000882901a622f45a28b3d14a210045b082bd01da03f408180570116118c1978331025216e422982f510da28ec5ad900f0d4223f448e88cf0ad504a613582bd01da4c9408180d3025251fc0008829117a2cf45b0805708c6437c5a28a5101160cc419780fd01e6100459c8d2916762f9c3c284cf191a523c1668603027e1ee47b987130cda0c7c26d82fd094e0b7217ec001146a28f4121850705fa15643e4431f800215042c680530ead04a60008829117a2cf45b080d3057a03b402b846321be2d14528808b06620cbc6e686b90252407c339424184c6090215ec001105222f45a28ca5067e0af442c849f20c649f215ec001105222f45a2833f032e04fc8ff808b057a034c256826b0f0a133c9e28471063d034e0008829117a2d14652905101a603cc07e832109fa4b32190d0510002439c2ef40d3800220a445e8b45194a414419f814101a50bae68c8000857b4ebc00042ad81da0daa136c0010d720224634840116c208a413990df03950506000819702824352135c00110521acc2f6423fa1e645ba02fc2cb00be24c2115ce0d1305084e4708c94830b27ac62083fa81f72e2c4968e4927c5029e2b48578810f1d2c9ee88dd11be172c7e888451b02260a03ecc2f008901c69ee9177008b4f744b788df1fa10096676898a80430bac5fa40018042040c0128cc5008a00849928103004a03b400080710dba14642c0886b00fa00ec04388a7014e026e2a987dd051e3f1a043c887097a03ea01dc98f0076228471785d924ae36049ee407d80020094010932500e21464022810301fa03cc29385e9029e1da403e8087030a112c22a809b15a62c3c4a787a10b2a347a0c2c4d519922a342ca859d0c821fc207dc0f3010e1da4992810301fa355c225845501365112043c7691de22864193923680fb263c2c0886b09661bf4717856080e301140108103004a0004038807d01f6021c0c281511c79061623080fd1fee355c5498cd1190a47e20a1c4b30875021e0438199030a329c2598a931fed03ee013926f194e37c45848b4323f20eca03ec071008a0094010932500021b5c3a583af1d66221ca6f4071804a00040228021264a040c07e80f30286009c0a384cf030a01c458794450f461d7c2e6843a80e3118419f8dcd194a01f403880fb1fee29f420284810961) (ReplayFast.packedGroup 6 0x3314004800100ae014c2cd84ad16163d1400380090612000402b83d500da3c52029c009000e0004051808b105e040408187851332014c231814505da1d2c2748e990c1a1a640a8942713de27cc6948a4b0802253417591af0a86136402a8dd10dd22be438f901a80ab0004051814500120bb43a58e990d32014c04581010206001c4cc878509d21834a1389f3080246bc26c882f251a0bac2318a4b243a25345b08c69044e0154444811880a7001c4cc80090f0a028c0808103000220bc045889d099e262c231814518320bb43a58e990d32374434381ed03261b9438d91bb13e618fc3ff805318d2292c20083050452116c1398a4113fa072a176c4a9020105162558101800e33140a280070012040499282ed01da2664051849f064208bc12f8069064e4af48918fc704c2098c1478d851bf24cf44e7905d081e232419e43278f5e3b0c6e8432182a2118c000882f01161ae48df89f3149610045b08331073e0cba176c9990f0a183463e8edd0f7a4ddc343868515aa3a1a080c00702023312175c001105e022c35085030a85040605181450002022c41784630202509c4f98a4b065e0bd490e833116c210044f88be7000e2664004849f073e186c34c871325790406003860d05d6001c4cc80090f0a051405189f5020213a2175c00718fa18344cc80090f0a051400084ad10f23b743de84e526ee1a1c373422f83f208ba034c6cf0e8a02dc03487ba85533b6c8804145800e26641548009028a001c44e84cf2322331495e937715fa3982154c007133200240a280070f0a2274267898b079a017c1328263000e215c4aa8cc48327000435c8463105e022c8dd819b0856473a0c1c3d51ddd051600392468203119c00086b9105e022c00493251c1e46ec4f982f305ea31a4525840108be089c7fd83310316150c16e867f22fd028e004800702020002004c0090002028c04591b524a5028e004814d000e000405180f3020605143598e791e6a32b45878ca5064233120a2c0a3020603f40798009000e26646bf8cc5093e129c0a28cf71abe27bc4f9844f19e6323c20081131ad229540c18cbe828b002425e9325020603f4079814d000201cc19090e7197e2a3452b8a71143a33cc64792f30856200c155876b04b9028e004814d000e000405186b3032e329c5498b0920c6280c3d291351cf1028e004814d000e2664051819713de33cc0a284a909561d2c0e087bb1ba2064c7248949087d07063af877d1fa236540e8824b11d5064e3a589991ba239244a48c191eb6123c2684145801205340cb8ca71526001c4cc8d7f20c605146628009029a065c6538a9313e610044f78c8f19e612f424f84a70a7635a45388a4314aa060c0c98567299e11a467f888b0605064e0a68001032e27c45f3854909b613640c9814d0002065c4f78d2919e627c45f38d950e3e1744397901a828b001c4cc8d7f198a0004004814d032e329c54989ef1a5227c45f3853b064215a42a484d90a5a05140c9c76b0eda18d20c1c009097a05340008507009e200c3b5876d0c6a1364356853e809f001402792f2814700240a6800101121ae40c989ef13e634a463484010146119425e849b094608a46e3822703d2079c6b48a711a62169c55384dd04e607046c98ce5102e1f244448754814700040048089000e26646bf84651abd0026003818302063314051800703064c94154887900021acc004808b01fa129c2cd92a7195a488c99042a9800e22740048463000220bc045818302060f5407e80f301da33dc4f98ca714962a4c198832f05a2100c1788c3506ca1354259932105364c3465f40d3913a0f54730830b082a034c052418380020024045882f08c6066c4f98ca7149610045b08a9316120cbc0c186b314064e244918d7d20a24c1a0c1c0a300120004045819b000e060c4c8812d26e21d2c44e882f08c627cc5258331080633144a6849b029e001c4c880010336329c54989f316c2366482884b31a6230645a78dd10f761d7c7e8863f11b616c46c7891d0fea3f9a0c1c00701460024000808b0336329c549889d105e118c4f98a4b065e0bc41988b09080204b42558d9920a2127c1ea84a709664c8453894b10536290c51c8a0313324dc40c1803f060a1f0c9b484dd05b9002609682a9000e0f640d38c0d1322000400486b3198a30145878a030f4644d463f841d258d0026003899101460f640d3874b0bc633146e887bb0efa3f440e880b10c2e029409b800926ad0b3e05f8b488593000403f80730c66140c0a28cce855304b4051800707b212ac20a8099014a2c2c1b28e61186a0c2c16f8cd8854b13742c3426d89764c841278cbf0ad226a2096c0072499034e0bb8dee8147001c069810301463314232932501fa03cc00086b9011203145878b071b9a2d8424f89a5102e04b2051c00701a6040c66280d3000e040c1ea932500020224051899919ee3bba10cc14f00020aac15986f5199e1db412e8507143614fc26c89da8407089c0f4860881a7034c2338001105e1ae40448203033646ec4f98c69149610047868229044e0cc48d78d7d03ce1024182802313fa2902101c0d308ce000441786b90112066c4f98c69149610047868ffb0662047e0c58c2281a7001c000811f01a6331442781ec81a7080c062859b160a2c3c6e6849f01a5080e23280010d7202242cc8f35161e))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc0a3814f10fa4b5c9b3414f829e001c624838f02f9083e69a803a82fb0004416808b188e4b345a2922314a2329419884d508064c820bbc03301fa019c0a78007131e1e0442d886b11421f4477488ff1306252c4a486cd02ee13441fa8433242610f20bbc98f0d69028e4a480a2829f0004416808b032e4b345a2814b994a1572033c033264a00040a580670ed202940a78177097a221c2498d571462200c6ca83ff0842121410a4177a64a001c4c7847710d62e945fa91670ae1053e0a58067014a1da40a78033264a03cc2cd821d02ee34fc584810119850296779800080cf052c019932501e603b40038067014a0b3c0bbc00109262a4c77f8b09146212f40a680070b36127c25387a5270e48e465c86a70842276c67182aa814b11dc1e8836d02fa05dc00780a505c204441a140678002052c3028033000e02240138067131e083c0a68493195a2a4c2238efe841f001c4c780ed000222b4418885b10d612243e8871511fe3a4a033c14b004e0004044803301da001c033859b0bda22b4418904f195a20d409f820f04f5052e0199325000e265c156814b029e001c4cb8033264a03f40798001011233dc4f789f31be233cc6478d2908022d0c175886b174a1fb435b887d17ea22dc3f98d73097a151c1d584e305da122c10c42ed83d24c52175c001011241820a5c007132e00cc992827102960ab623b825484e3265c4358ba511421ada0a5c0010112052c0a684bd1f7d052e0008089006603f40a58b45067e32940cc87c509f9052e019932501da001c41888ad07a2265c00088bd1172207c4098b33106a083c6068fb1184e00647aa814b001e07549bb802b0529083e1e880ed000e000416f8b9105ce241c6ac82ad041e00ac7d8800e806704dc0194197988e00020a2c549025f17042a040a39f4a1aaa019c007014605140cb80330b86053475384bd07fe27bc6478271059e1da4443812f0e450b3e23b898f22ce30ac6d48e2f10d618f445087871292360492b427180023a9c4f78c8f13e22f9c2498b09152612f40a680070b3240643d287a124721a441d586a718ed00ce0cb81450146064c77c869910d6001c23b893b006627320cbc145014600042cd861903263a9c24989f11be22c245f38b430f4a161c29a88bc828b028c00380010112009c82a8145033604b46538b090f4a1e8c2d5859d0ebe1d9c56e863510d63ba42598d99090e120c019814d1f7233fa051c007014611dc0cb835683bf265c74b41bd8db6265c4fc893b244a30ca0cbc007014611dc4cb84ad04a9064e003903281532bac05e8a531ad20d7c0f4824d055500ce1e88c0d006634ca051c007028a028c0008089025a066c6f88b43194e2a4c45c887d015212f4a828c6309aa2f24243847f255102a6003874b015230c49cd8fd88147000404491ff0002028c25e857a81470004044819b1be22d0c45c8813025a329c54989f318d227c45f38193107620e4211854913ee16842d784dd0a6a2ffc05141938f8a10945994145800202240cd8df11686329c54988bd117204b43e28813095a415c00080890336329c54987c513e631a44f88be71072108c2a485ad0b3e14d40a28457022618d40f582210bbe26dc0114145800202240cd89f318d208a411384a703d6194209bd4a3000104060038477059e0402096c001103e47fa08cc3d1186904061e8800100da439c1a6834b28460b8c185940e8183258c499897b12ee25e418d40a3850e088202ac98b1202017c9bb8f9c80a72f6c3e48add1a621a8c78640338bba3822014c0010d2234c4018881b111615fa004c4ff264a000404489f113e628945f38c690942108c1149471044e06f40f481e703d61d4a003c0a308c6002409680a308ca11240298001000e040c08080551e8a1674389819b194e2c241c686b31526418c3768057226a210456e83130cda185c14b9227005204dc13186df182a00cc0ef94828147014c00080070206040402a8f450b3a066c6538b09071a1acc3d18a930946418c37689f316c2100424d91351a622b745a786770cf205142a14007820201540298001000e20bc23180a30182165c9368ab7067e29446528199065e0e6c6ee40c1800e118c000882f00aa014c08086b30f4a32b49538b0f07363182051c0070182118c000882f025a0154080819b1b3227cc25a84b90145001e02981010012001c00080571cf203b47a2410180020464227810100fe01cc045805509a6169a08cc1190202015400080530d66065c4f98ca716c22a4c58484a320c63cd43d1838d093644d42ce8d3115ba2d3c0c94197800201fc02a80090116015c0768053032e443c42c8b4d0232040435984a30c9e418c25c8a91152a28645b08c711e6a0e342ce8adb032719e449181459736247a08cc4ab02030024000808b00ae03b402a808900a601b435980071cf21e94587833f194a38cc0cb8271027e2c2c0fc80d1089208cc26a82631bb103460fc8abb182a0a3432e903d058d015600080530d66002402a810301a2022c41784630936128c7628d9881a3001c1ec80d1034e014c00480011c9617fc7db40d1895601560008009000e015407680d1198a03062318001105e022c02986b30b361bb495380c10762177a02ac05300021acc02a808b105e118c0cd8f451b3227cc2cd859909020ec4051ca4b042a100c1984055800e) (q (ReplayFast.packedGroup 6 0x1b343608beb1761053692380cb800e032c36d8009006605341178135026e03b4453905d05820fea0a6c00701961b6c0048001095a267461d8351185e1e9c0fe8c0315fe2e9209ac4751d7d032e065803308c200044168009000e012c4ce81350e960b9477080ed0c0635d43dd869904d504d6000882d01164c9470784a5093a27c44f98df117ce292c2008b430cce4bb4698855a819700cc06580d380121184000808b000e012c4ce874b18760b9430180ed1aea05fc30e90ce80971184000882d0116065c96691ff168a2944652832f1fee012c2a840cb80660004416808b264a383c4f98a4b231e1184197840118d227c45f38009094a12746c586a31b3e087c0dd82870d220b746118a35147a0be417d82430f9215bc21140338002002402b800700661b6c23b8aed161612b44ce80cb14f60d4428b40cb8012001c61d86db170230bc3d38cf503fa480416340338012001c0008033019626846bf90c71989032e004800100ae03b40198007019630ec30182708197127c25380a5800202240cd8df11686374c2ba80a3897200dea2a8d6880670004004805707a200cc58580370002002402b80ed0112066c6f88b43117221f417e40378002002402b8007064900ce000800900ae12b409a830d000e26741e880090002082419194ec8013002425184a901a6032c01b80330002040c0528ea7194e2c2454989ef191e33cc25e814d0146001c77f848d089205243b48ef9129e072440186a719cd0526706898f18fa312464f40d3806e0024000810302920292065c0a5001200dc08183611d4d00de00380d308ee00240008103014a3a9c6538b0913de34a46478cf3097a053405184ab0952126c4c7814f1c1a492c8b38933193e38bc724863d0d32312465886e90e121da401b8d950f3a2fe42d591030a42203c17883a3019e0b2428180ca829f029400380090956263c25480d308ee00040818ea71be22d0c25e80a3117254142d1887d189210748b38c2b193e24ec64992250aa904766098933193e3a4c447868312c6260a069c0090952000408180a51d4e329c54984bd0146001c3e285a2814b0024052811d014634ec01980d30002047404584610012040c0cd89f318d2028c013822703d6079c114840103163c3452589f117ce12a424d84a3226a35a46c589b715520cbc194802310360b5467285730a91052e706814a81a7001c2548e0d0296303423a80d2829722744c2894b1292441c689411d801212ac003811d08ee02941ec8009034e2fe442f830b1ab9047600480a3014a001c000802703da2bd4653859b114902960048001014a022c41687e0814b029400484a9000e11dc01980d3800e263c8b38c2b0c7a25247c288dd11c22fd4606884c814b028c00481030002022401381ed014a1f8409689f1194e37c44098be715262c245a187c50f4622e424d8767031e2cca051c0090206001c019899d01463a9c4f78cf301a61b6c08e874b03821eea0a4d1f51d4d034e051800901a6000404581031d4e27cc52589ef191e12f40a68033000e118424d81a5105a530ca8040d38066001c08e81a501a600240008103014612f4251849b0ae9051e64f88ff05850476254800881a7001c4ce80010e96034c3018e9a81a726743a586db0f7611dc3bd40a3800e00cc4ce800909521d2c0698e0d113a028c61840d38012034c081813681a70024019800715ea0024254800700662674033c0871fb2252c4a48473009f1b349cb40338956002601980091989009653583f31412294c02781f480130024003803300ce08b4000808b01a61a6401380250236452a012c00700020f547d385ff07aa3e9c44e814b08ea0e4c2378e61181a0d8c18a85e10049034e08e80fd0012166c033800101161e940698cac823b019c004859b0002022c0cd8149194e2c3c54987a5270e48e424686a7016f044c31a40098066331405b8147264a002400386db00ce0004045811d19ee27bc6798033045a095423a81c10f761d1497c9376828f00cc6628067029e11542258449016e001c0a386db0002022c08e8cf713e22f9c6f88033045a095464f84ff094223d4348803110360bdc44585051001053e05b80670002022c6af811c816f051c05b414ba542327a05bc033000e019c11684ad016e095423a8c0c816f0f5444e86db1cc223fc57e8c95193e262c1c98fd106c602dc334909321d9051e0198cc50013019c8378033000e0f547d3889d00ce1184000808b023a33dc4f98c69045a1ca4730869927b22ec43d788ff001206e40a3411d800e00cc033822d198a060c08e84ad10f104760008067011612f49b2925281a7052c58740678066001c00083df00ce053c003811d08ee019c01989a10db62e34069411d80ce00cc1ef8007000204740a7c5ff1f4d04760198cc5000e00cc4d0806700020224069811d1cc22bf447f8d5f095a11247b6937720d2327c20c93d9028f49fc4c1411d87be001c8a140d3800e26840008cc5113a398420a88ff15fa0c2c14e40678066001c033814708ee265466287890b36034c036811b097a366408e8efe828f001c0198067004e051c0768cc50b361e945878ca5029e046c77f414f87be26547308831061653f41a24147800e00cc033802700020224662859b170d019e4d08d7e80670004033808b006647d467b403380664c9407e80670002) (ReplayFast.packedGroup 6 0x1ee3518aac80e71c3416340698002187c014811701d63c6a031c1eb044501863e585da80af03d45e8405580c60184025c001015e0d1c171871c809300040b8860f036500a6000861f20050026000861f1d71001e00081710c1e3c3a000c04b0092002400384ab0952229c014800100ae07440e790f320ba0fec1318746805301240048007009612a44538055095612cc25c806900ae00a480e406980920024003804b095212ac4c783932a560642014c00904c6012402b81cf039a012c0148f9509924f141e480db0531000602581030092001c000844908ee022c6cc40558096128c24d80550052000489a8d691d3e329c5849169129e07243e3405580aa012c0248009000e1e4c18984ab00d245d402b406980120124025800709561d1c89e8057801201240038cf51c5e02c414b8e41244d0156254804b80960004045805500ae05440cc8df116863dfc66280570096000402a8029011605440cc8df116863dfc8618ca716122a4c2cd849f023645a426a84b914e1015e02a804b0092001c034805700e621ac10740738096015403480490012001c4538057062600a403980ed052602c4132826104c617dc1c983fb11ce361420d81f925f501ce03980290b36012c000808b0012066c4f88ca717ce2c243d2869b0d4e04a457d40738052166c02a804b0002022c00387a11a7e2c3c584833f194a124c3778307093e443c25c90c31ad101a6000808b009200a400493250b3221c40cd89f1194e28945f38b090f4a1a6c3538afb0dea1bc41458579094a127426e90890896029202bc0090092001c88386d504ca3e1c0bd935480ab00a4003800100aa17fc03480730092002400388a700aa012c03d813701da026c02b407b800220b404580290b3638c40cb85ed067e2cec5a1869b0d4e47fc6a08be718e221bc079894f078501ce014800100aa17fc025808b000e4c94039806987aa3e9a02ac0490012001c0bf8055177e133c3c98c8d070a273c3a093c5046200b4473841a80af0024024800701da1b1c19c80e880ab012c9239325026d012e02a80010012015c0768007009211dc01480691c66329c584807b16162aec04c81f90d321b248838e1d00961e8c717875f151501ee01480550002002402b80ed00d238cc6538b09152617fc02480070b321e84256875f04024b0480c82ba80d3001c02484770002002402b8069161602640bd80d080d3491c014859900aa00040048007009211dc2498b090f4212b43af898f03ed0156003804908ee00040048057099e015482f8b0a80ab0f440038029000201542ff8fa70012015c076806900e700a42cc8001033604b46538df116122d0c8b4951c80d300a42cc83d1000e000402a85ff1f4e002402b80ed0092040445e800100fe01cc0148b3b168a2d0c5f3833f09cd01560c9804980020224014807b00d21184024805502060024052857c80d300a4069859d0b56000403d81ed194e2c240818049004e022424d80690392210431a9135090e029625c8d9880d302940148027000201ec0f68ca716121e8c069859d0b561c4c025885f00d1029603d81030092126c25180a481a700a4013800100f62e140f640cb8fda2fe203dc07b019601240148001138e331203dc04900f600a2065c0490052009c00080890012015c076819b194e37c45848b43009633146e987a50f461c4c2d5859d10d601a4420942312f901a63af80070052009c00080890012015c076819b194e2c24025898f167e3ba457d8ed727ba19b45de897b1d25012e3768028809300040448029009207b44f98c69009611841ce8ca716122a4c081802707f23fdc42092b08097000402481ed1be22d0c6538b090012133c0148027000e015c09c87a50f461c4c2cd875f15ea22e443e831a809300242678029004e001c00080690092263c6628c0f0f4a1e8c389875f10d625bc5fa894702f9012603484610052009c00080890012001c2cd8cad0f4a04c40258b0f01e603f41ea8fa71b9a17fc02440698012133c01480270002022402b83d101da066c6538b090f4a01542cd8b0b2a6240b202ac029004e000404493250b322e1a019c3f71df500a6004800700521b6c0198ec1114e4ddc0fe813520ba3e6c1fd402980aa00240198001005207b44f98c6909561d2c0a78e9880ab01540198009000e00044cb8ee100d2183486381a480d300cc0048007132e3b8401480010956180c3a58bc91d310156019806901a60152034c033005200240038001132e015477084ab0c062e22019c4a90053002400380290db6053406589a100d2448c117813507da000482e915318060aa444a80630a4500a601981830196001c004814d066618340a891bf13e6292c2308cc5094e127c01480f30382177c6b48a0d10da06ec3b741c1800205448df89f3149627bc647808b0972199c8b993731036209c44493a28053053400480330002060c0658007066618340a891bf13e631a40a78cc51d664ddc3368713093e129c20089ef1a5227c45f386910382044c0148031160218c4445877119dd07060a891bf194e2a4c25c8ff6837727cc63489ef1a521184000808b0012206c41380bd11121c7c2b385d30cee141c2978d7a80ab002400389a10f0a227426780548307001c06589a10012215c3c2889d099e21840bed179131505de2d6859f0c69053e0048461000e))) (q (q (ReplayFast.packedGroup 6 0x437c2008b391a5228cc6e68b3b17ce1ae47a9901f04e6248c4928bf3054e16a447d895d04fa18a22d4cd69197e05542d4427d83d223ec47c827d044616dc3b586510b1916b630d88f70c510a9e25d932114e232fc4db848b03960a9c11145a99ae616963f98d868b4712b4249459f83ee167c2d185a50b4f12ac43345a5897a07dc6818b45194a12b47fb82b88b4712b4014459f895612b429045958e061c0402f89868b131d642bd40d7893634c40e487a1129e035a2c2d1350efe2f440ab83a88aff29444e4832906f60e922bec3a502ae3fba09ac39f2862441c09a457b8a061a6c2a14577941a26dc02843258b421594211428d807212a41cf83251c5e0a321f0c7a30eb2062a192c16f21ea0c943c78321048d0a360b790f507c21574104828d03a240f41864575836e064444f8af28ae71bec5ff45718a0615be26d853c8adb0b5c9f8456b824e0c1a2b0c1bb00e515766fc8aaf0461156e100808d03a609cc2a1832f0a0235b405f85ba8aab2edc3d68265059513ce35684d91772192c2c3446f86ca08c215dc1f7033a0484237429d893a13cc976407383223d1a02ec32f065602146114049841e05446ba82010576012414e83d500ba0164a2380730b7511a60b0839707aa048c234455383ee36d45db87371da915460e08c3a86db067c1b6854f8252059c104414d837605322a6cdd32885151e0fb814c866f12a401c40d1840230ea035c1ad02de0cfc06d80d104120cdc289806a832b06b40fe819511d11036492840d23b5148e0cf81b71c51040e0938102811f023c2a14521824e086421e42ad84020ab2025c0af04320d1c17082e50096147e08d85198a260f5228bc9c5142914460ac931a8993001492f42cf8992054467583fb04c60b12145c1a506823cc410483de824b0e74092822284fb088c13e82ae82d30a2c167816907a9122e2b4848a86b735a452a80bd06b6159c56f44fd85be05c40d481a511e50cb60e683de81570cb41ea80aa89e703ac7a88a15138a3d4c1398bd089cf159ca1144e589b62eba1b8c1a5009208041b883d701b206a2269c8170179130e0c3832e894305441e583c51bae110472a4493834a0b3c08a8209035205a40944369834a0544247414d86d2053412183570242040a247c1f7015e04a2245c1550ba900a60fb802906d204840cc43ad82de07b41b083e7177e02b41a8851303f237e403586d3075a4efa244c50f0a9e3dca237c2e50402067410484698a261c643e6871c88bf06dc0cf845e81a30344104445f82de115404a836a88ab040c094816b0411114610081a500920f5c223c095041110fe093819a808306dc0bf8161113e0e5c730804103510d3e10c812d027e090c08782e1069e30d221ec1f7015e040a215c219057606a4081442196ae09345e8441f8ffa10b482b40018002404a047c001011d106e0008d0e8833000480644178002169220ac001283d100e0008c2887ff00045a843f98002225a1f6c00110790fae0008ff4870f00041c343e5800236aa106c00104190f8e000917c87c3000477a43df80022ca2187c001061d02ce00080b287bb000459543db80021f8a1ecc00115dd0f5e0009466846f000411b43d580023c6a01cc00100710f4e0008f0a87a3000434743c9800251ea1dcc0011eb90e7e000922a87370004a104399800250ca1cbc00121750e2e000944086f300049f2436d80024a721b5c00121510da6000925886c300045b64357800213ca1a8c00125290d060009296867f00045b1433b800238b219cc00118a90cd60008b12864b0004813432380022b62190c0010a3d0c660009072862b000492843138002457a186c00112090c1e0008a2685fb000489c42fb8002493a17cc00114510bde000924485d7000458d42e580023eb2167c00106310b260008fe0858300047fe42bb80023c62156c0011e250aa60008f4c853b000478e429780022e0a145c0011e1d09ae0008f1e812f000404b416b800205aa0b4c00102d109560008a2a82df00040b741678002059a121c00118f5024e000809282430004090423180022eaa093c001024d086600083dc841f00041e9409580020252056c001015902be00080ae834300040d042098002387a100c0010c1d07de000861e83db000430541c18002188a0ddc001116106de0008610834700040d141ab800206aa0dac001187106ce000874c8157000405541b18002350a0d7c00117c906b60008c4a8353000462841a580020f5a0cfc00107c5067600081ae833700040d94199800222ba0b2c00102c9065e0008c16832700045d6419180020f6a0c1c00117bd05fe00083e082fb00045e2417b8002378a0b8c0011bf905b60008b8e82c300040b84151800205b20a7c001189d042e000810a829b00040b041398002067a08bc001022d04de00081a8826300040ce41158002045204fc001013d028600080a0825b00040d64129800206d2091c0010245046e00081b0820700040db4101800231441b283d3186a1f9c19a872d1b6103f6000812707a606b445782e102225102079c4d90d5e1512075c08300ee2f42074c0011e36045c628928281b700040568e6881a700045e040a5800246c204dc001024e0a4c131833c8133000430f94fa811700040938c35052602c439c8278811300043078f3680ff000409383d3009101a600083d300d1) (ReplayFast.packedGroup 6 0x62c5dc8409004626f446d424d82a2133c0d4841b0412049c184902d078a228c1ba40918012001c11d84cf0f0a054416580cd10520b340f28091116a081211dc785099e05441668dc10473244c0fe8fae840b118c35c8cd4812305442678091035a075a048c785099e054416682cb03fe12a404883f705be05c413b41ff8c7618e439b86e51d310246135815104be024420d83fb040a0f52010cf3f0e6e1d0c7e8918c800f002400381c11c75001e003846310564c04010411f83ee3d5a047c82b28a10086003800900421d2c01480250112037c04784a3023e44d441588bb167a2d845a28a5116762f9c23180ed0412047c279803f169a05d4216891d119a236c3e986c482eb13cc415846306560cbc16b82d511b62ee435085370eae152208fc9b7105622ec59e8b61167234a459d8be701da0824279803f038e06245e881550521037e3a58127011f02c40e881cd1fa206643dd82390259009641588bb167a10045a28a511b9a118c0ba86b9011a1e040b08dc70ab50086003882b08c6002401280d511760f045a28b3d096612ec5288b61094a4c842548a430042037c237805c8043009400384631056002406a88bb168a12a4156820d078212ec25b84a514e22cf45b08b391a522944259813f033204e43f98d73011e2b74010863f0d5a0ef47e8917080bb118c254882b025a0f5401f80df06ce047c14d8bf50fa6017418287fd063e1ab4491411f85e20c5c868805c81bf0f141e582f117ea1f4c02e40d583ee1b64a578334804b001c4158463004a1ae40468e1111760f045a28b3d097637342008ffb023d00861e380211869023e17883b70c5e0caa02ac56901a900962548068800f002400381c102f9001e00480551052001c25e88bb16762d1459c8b3d139232946948b61255e0094044815d03fe0ea43f98d73035a1d2c06f835305e202241bd837d011e02c40e8834b1fa208ec3dd408f85e206b45f38829041200fc1e18549069611241198ed7119a249448e823d0d5a1ff42db4025897a20a445d8b45194a4abc59e8401167234a44e48a3316762f9c25484a520a2127404e8d691a62274452a82ad02ba023c1d487f3004a18d415585af049a09fc3a7835e800f015400480070e9611440ba81ad07be045460684cb08e24e0a08ac493022a066409c9424822b0e6c08a820906120f1414d88a306ea402c4a58f5a82eb20a445d8b3d16c2100459c8d29168a32946e68b3b17ce119435c92af1ea641441398bbb124612dc2038a71042a0a9c434864b0b59001e02a882911762d146528b391a52373459d8a250012001c25480e1835a05d40704007a0a2129423286b9255e3fec25b932109524bb42648cbf000e093c07a81550e4a0a463f98d7315b9037e093833b10d604b405880df11e207544e040e182d2097c6068291033204e417080e12a6221d41a14291981a04b41ea83090c9a0d2a12fc1a9034654c479740e183320b840704123869a0d1c675847c816f0e1c0964055815e02dc02a84bd03ee00242a983db1172358c15c405583ee10f424783d50246015205bc02903ee12a40b44009816e002412f85a6851f1e14498826312ad066e3c281c10f7a133c0a8889d0596066c09483cd0e060364148862d092e215c4aa425f895612b41ad830d024e0da412f822f064e4af49bb8fc704c20a3c1188df886d3340c59e8b6108022d14528882b08c61ae40468e1104e6062c80f85b908a60b74432900e86b707dc25694fa861b1e1426781510596033425681638e621e142678151059a340c59e8b61080220ac2318049045e1ae40468e1104e64a340c58923203e20fc6dd82dd085a28dc18240cd8f0a07dc3df80cd0f79002605b8785001207045e187bf0f7a06cc32b835b06d2058c2fa844706d9058e32b81b3178618ec38186e5061a06b40b1812886d31e14267815109260b2c38185f486b707040d9848f015e0da40b3816382c6090a004c4ab016e002441488b3167a2d841ad84ad06e61036232840c86e7049c1358785035a0c9c1b9440d905222cc59e8b6121be10045a28ca51b9a1ae4139840c8b3f26b44f1810a881b248c25390630bbe28344db81cb134e10321adc785099e054405582cb08ca1ae449188f51316261c45184970e1e255205bc4ab016e070443340b78b46118c2cf882f11662d1459c8b3d139232946948b6121be12b4255835b097a3fdc044815d1ae61fcc8b980b686b7168c2cf84ad00ff0d6c03f44c3905e22cc59e8b6121be10045a28a5116762f9c43986910846137429d86a10a6e130a29dc82f251a16c21adc82f11662d1465284ad08c62cf45b090df167234a459d8be7091a14ec24f84a70bbe35a44f38a390b8216f41ad86350ed61594245858d09ba042a1adc82f11662d1465284a708c6127c2468b3d16c22ce46948b3b0d421db45dc8e4f1246122c4ac88f706b517064ae81770d422ee22dec8b3168a294459d8be710e61a4421184dd0ad20b745e880790661168e2d185a78382169a2d1c5a3097a167c45c8b3b168a2ce462c89c9194a34a425692af011205741d485b39ae61fcc831849f0a76361c5ba81770bce257a2d1c5a303822f722d8c5ad1245168e25585a2811f20a435085031ae6023c7a545a38b3e168c10084ad0003049c00085a907bf049c19683df05c2022a2d4c82911662d1424f8b3d16c2)) (q (ReplayFast.packedGroup 6 0xaac2a484dd05d906ae40f881317ce089474881ab16962352112c5670ab214ac0ffc58d051215220d9c15d097a28445168a6115962cec1d487f31ae622dc2528813103e138c054855906b214cc7a8416d895a00040b68bc907fd06ae5ed87f31ae61d541e786af0b5e49720b6c0fd02ba000401c844d08ae12f424e92ed117235a459d8b45167229545f389c91a520ea43f98d7315ba16bc09bc4d90b1a159ca6740fd8002265c07e813702da019a0cac997010f1b344a4808682db000407e8139895204de4cb8031026e2ef42628363129612640228171185a306c38182751f0904de018816d174903f62558031095a03a607e81710351039640f881301ca14e407584e70b1903967a886a30bd603d4a388f510b6e14d42c6403185c20b8c16f819917ea09ea012cf7b0d321b347a985450dd20f0a003c1a502c222b400c80e90352046a000c001000e264c01287850062070428a817e806300943c28031026e20bc23180071326000445d8b45167a3734528840116c203941f381390e9613a40938e99040202c403f86991ea606e40468e111772062c11280f30cce3dec2058a06827304dc0728031105e22ec59e8b61004a1e14003899303fe0652072c001006204dc41788bb167a2d842008b4514a200942318007132608ec10786b9011a2ee40c58923107e03cc22e8d7d11b610b4570900e804b00c40038993000200940e0817f09521d2c047d1110f82197432d94c8804b04dc0478001006204dc0038993041e12a401280e4826f001c4c980310002067c0d28219105222dc5a28b3d139210045b081390f0a06cc3a584e91d3208040d581370d320e0c23282731ea62eec49188cd11ea02c44e086c50cba251c3e987cb0fce0e5411f898b082212cc1a4858505e223e412741b3800212a410c41398002067c10c8031105222dc5a28ca5034a001c4c984bd09524abc072c021026e01fe4c9874b016207447e887bb1ba225249f089c0800f00040728007095a06cc3c28031000201fc09c83e702c6049c1178e951ba237e417e855d06424dda03fc07f000103363c28201048208c40498ee6806300c44c980ab819a52b408f403183ee001c01886d9015a02ac2568652848305bc12a82cd03f20f520b5c1f7015a1b6495d816b26f64d5a055c001000e00c40fb84ad057226646818b45194a02aa018c00708c607dc00084ad036653ec4cc882b1a062cec5a28b3917ce29444e48d2900120f9c0938030847305bca7981d786ae0672018c0090ede07dca7d8999093e129c0eb8239033a01b41ab85b90cce0cc405f82610bbe0a645e88713003a0b640184239827e090c8b980110bbe2a845548af117a215a42e985d50cee142c3b886eb0f8618c4270858c83af07dca7d878502de17140ce835729e6098427a858312ea0a6461e86931e2d00263c284cf02a20024165826106ad06ce003800101562a4c6428d0301cb12ac0bf40ab9fc601fe255820e801307dca7d8785033a0b342aa8209040e3dca003c001033e1cc410c4001800e264c4cc800100fe02ac0728009027212ac0b1822f052e1ecc3da855c82c7349c0e68242827312ac1b440e5800e2664055807f1052264c4598b451b9a00040b1878502a2133c16681e5059608140fc8a6f01ca08c42578314815701fc00080071332264c0558009081a04e40b382430412073409981b2827306b43c2841502520be43da8240821f045c18a40ab800e266403f8829132622cc59e8b6108022d146e68b3b17ce00043c284cf02a212ac1b882cb0156119435c8f531246043c09382610352106a087c4cf06e202ac35c84650f0a054416681e509fe16b411380ed00da106a03fc001000e264c25685468003001c4c984ab000e266400084bd00fe20a44c988b3168a32949578b391a52272459d8c59055a05742d9810e80ff001c4cc8001097a00244c981f711722d1465292af015a12ac0814001800e264c255800713320004004802900fe264a048c127025a01b4118833106ca18ba000c007132612ac00484510052001c4cc8001132500269e780078012001c3c28091038213a42548866812300240038785019a024409c874b09d23a64100869903ae0ce46e841d7905222ec59e8b6108022d14528846504e63d4c5dd892303ae02347088667065e062c6be80f3201e102c57088da83af233441488bb168a27240eb823909661614362842d11f21f4c127c57d075508e646681d711ea262c4c38947072a1f2c36241d7824e0cec4e082611cda06a461a812d05c2090a09cc0910012001c3c280cd105222ec59e8b6103fe04e40cac1d708c61e146e08021032a068c11c8e990e6e30bc0fe88e919ae4b7c620897084731a646e889231292532a0ebc82911762d1465284b31bb9065611c82cc827312a400480070f0a033404881ff035a0084100882911762d144e48195048604e4170834f09660af45d28807068d06560d687851b8204b40ca81d707aa30bc31e905d03f22524238941a83ff20a445d8b3d16c22d146528dcd16762f9c23286b91776248c1e09063094a23d425984b5130e34c466b8b4f03ca088c0df828705061a4446d40cd83ee22ac08f4091800e1e1400484cf02a20b2c16680cd03ca20a411d84650d7207fc048874b04c2098c74c86890c7a18fc126808d1c2222ec5a28b3d1b9a10045b082251f7a) (ReplayFast.packedGroup 6 0x740008137110e05dc0fb888310fe21f4093820f00a621ac42d86b70fa1014e230808d105a311c5a28a51194a0cc43e282d1022653bc3e487d30bb501164cb801d000204dc4438067006203a200ec4ad008a00745e48997000221f40cb8c2f12023d5479d894b12ca13442198934803b12b4022801d095205841008781132e000443e885b1792083c0cb8c2f01fa3d540bd83b5212901162548001110e007425680450dae265c000887d01ca30fc09e8ac2808b00742568001110e1184441887f105a023402985a100e21274252828724162f9c0228ab71b9a294410f91b7065d01c62d0808d00fa041407a828517fe087c50a8a4d138a0cc47bd807080a7129424e846110fe482c5f380530ed609442b286fb0b1a250426d815f16e1014e416808d00fa220c43f888701322adc6e68a5100a60cbc34891b7010d02667bd83cf025e163203ed4710a2e03ca038c3cf0fbe2cd200ec4ad003a12a4138404f83520d32022cf7b079e051200ec4ad0002221c09c40018002011400e81c10aa212b4199401d808a000400e802581a212b409b401d808a00044cb801d1d8200940b1874b26ee33d40fe890108ea4174147402580020cdc00ec0450002265c038801d0e963a643668265129247da00ec071008a1e140008997003a133c0a890cf05960b349bb8263040e11144ab401d8002265c02280710132013c416808d11722cf420080f31ef62d145288b3b17ce1184708876f0b72199c0128eb30e2602a400e87570b1a136c08985df0c6a1f245e88359127e2b7a012c04f011a2cf420080f31ef62ce4694804500021a64366802503161ba40ab8af90b6901c6254804f0002265c02284ad015611843c2807d00e23acc87d87130cda1274252808d105a22dc5a28dcd14a20cbc3b78d9f0152021e141821e80e300040228c3b0d9a1ebc4a4807080fb00044cb804501561e1402784cf02a2083c043807d05963acc61f870304ee02ec08b812c808b000402281c1013a12a40bbc9971d9902760bf8fa6808b000402286db132e027426b8001008a051e2558038813b000419b80458002011409b84a9013904de10089971db1027602282010f02013c0008997095a0ebc42d8bc9032e30bc336808d105a118445b8b45167a29442008331065e0bc407e85b90cce1dbc04e8aa50a1a150426e84db184503f61078161115a36c42fd83650cb101ee1758396808b013c2308001008a01ec255874b032620b404688b7168a2ce459e8dcd14a22724694840108b60cc419780f31ef60b5c16a818701fa0654532848b0b9e141c82c8cbf1b8a4d2a07ec4bd24a901ee022804f0002265c093807b01fa1d2c0c9833b0f762994058882d04961ddc7e8827903ba076c6fd820f116e4bc491f40fd808a013c2308d57117212ec25e8b4516722cf410780291b9a34a4200882d011a38440798f7b05a2044c045863503721fcc151821e80f7013c00086d7011a20b436686e908c222e47088b45167a37342008bb101e63dec44c404589520114256800100f61df47e8897f185e237c9ee407b808a013c2568001132e01ec0ef8c3f0866061423c897b042501ee02784ad0002265c34c86cd0dae1ba439b8949105a023407e88ff130622a40ae8ca300f604dc46689c0826f20b445b8c8525da1dd456e40fd895a2e92022c04f095a000403e8c3f008902a645b8ac50c510116043899701521df47e88c2f11be32544bc80448153021c4cb8185128e2524054898b192a237447088df0fa20fec31e8805086e1a5a054c94711fe470a03ec001010e265c64f8e6b1202252c03e40878d9a1cdc4a48044809f00044cb80a90f0a013c0e08551033e2f0c09b8d111802066c46586cd111e16543f3905d099a11cc161404f8002013c01c84a901f9013e0548001132e013c0a381770e96021c74c41778956013a0a3c4a9009f02a43c28001132e08640278177095a049c0a3846d177a131c13182cb07ca017c121898705c241aa0d5c1a903462a5a0a3c127009e08641358785132e106404a81a90346098416582c720ba133416f81470d82082a0bbc78502ee2ef44a584c71cf630b487d417790b605dc027821904d6265c1a68345012a53c44998c9f11c241743d541778f0a265c17182df0fa241747ec88ff130d013e10c8785132e133c0a882cb016e06a46e1826f177a013a0b6c8a324c102a600080a90382067c0be84ab1f4d04de23b83d881fb265c23b8136815303f40548001132e019e2558066826f1b6c0d692491fa22c9a07ec0a9024e03f4100842a81fb04dc94d80fc826f03f40ae80a90a42000401c84bd08ae11340b688b916762d1459c849f02262f9c4e48d291ad20ea43f98d7314aa18d40bb813682db11240938219000200e44cb874b01622e9447f8f6d0d6e163c0508bc681cb07dc36b899723d6327c7e88901213102a625480fd0002265c10c84ad01521b5c0fb8403015e0fe49548ab910d608d44a5874311be2702054c00101fa12b4138816d093a057401c84bd03662f9c0548d17168a2ce451989c91a520ea41d587f31ae6129407281ab079e07fc2c385490b5e4c64a6741ff820a03d413f82ed055506ae18085051ad2174c52a94ce81cb159c2ac83590a0e0f0c0ff40a9807206cc5f3815d097a204c40f84a503562b4c6e68a3313920ea41d580a906b2159c07282810512)))) (q (q (q (ReplayFast.packedGroup 6 0x3c5c3c28029019a417425681cf291a049c18c8f728053146406d40178012000c000887d099e00a415e8017095e00a600180090f0a133c0a882cd03f207f49bb82091f11005e00487850006133c0a882cd05960004024820f04a608c418a40098006000400488870402008425580168043264c010401780020024443800310fa12b400b80ad02d60aea00bc003007200040048887055a0864415846304021e044408885188e2cec5a28b3d17ce31645288b6121be127c253801709b62fcc46786990d42247411e87b91fca1c4c19786910b1a257c03c86f7018e2cd200bc88118c63c9c51e8011865e0cac00b82dc8013000c0048011005200ac4c980d50e9620a46a38b3d00a6015c3e982d709b629dc46686c480af00a4001800100120044015899301aa1d2c02984631a8e2cf45b08b4514a22cec5f38089110621fc414815f0f922d2c24d84a300fe34c4076820909e600fc46d8175085a2472029c1a5022a1314119828a8053004400189970db600ac3a580290f760e4c7e888df1dad00ae25580088053000c0de401189520026001820f001200444c980de8023000c01c820f00120f7c231806910520ab41068001188e2d1459e8a5116c202440cc81a3002200ac34c8e4f005100ae0e68039049232f423d82e9011500a643f888314da28d46238b3d16c22d1452884631052248c82282dd083e0caa004c0010006083c1568069001221fc01c8829188e4dd45a28b39167a12cc25b84bb14a210045b084a52642290c52a815f06ba136c014813f0332004401580790fbd00ae25b84bb14e2015c1364029807212b4107825304620172004c20f000612b407040038006000443e8009110e08040b78f170a020094014802b00a60d8428983e7041202bc0ce405390521ae46a38b3b167a296c200853d0a8609cc26d808d00ee318c7dc8869147a099a015c029000221f40018009110e05bc1008f170f0a049c0ce8489000221f40018009110e05bc1008029024e0674012826b0592074c05d88490b1500a600180010012221c012887d04020b240b78f170f0a12a4280816f04d60074287851307aa06741ab80e72555007641580988013000c3c2800110fa133c00e84650052002441486b90056351c59e8b61124623d44c584ab132500ae3c28151099e0b2c131826100120b34000887d024e083c21f812d049a016405c8445005604cc4c540298952000c3c284cf02a20b34165800110fa0124107825307960a6c1b1844100ca202413b401d8f0a133c0a882cd0596000443e8997079a262c387849712021114366863d001a3acc13b87448007000c00e802900a6018c7f18a93190a02a41f38c4706c102a6014801d00c63f8c5488401149631a4000888100a608043c08465000621f405483611da6264c05586990f724ddc287937b03423c5a055cfe315222d845258c69097a2204442882b08ca393c82289251246318c53a88d1147a28145a989390102072c16e8223282207ac47e40a990561ae4046818b1271018e029801d005220ac00181b50a02018c04cc6b9011a52646a34063836a05841008781000221f424482ba80a700a400e882b08ca0004443887f1106018c7fb87c5096e014c25584a3117a26bc4c980ab1a622d1459e8a43011a2944200884a80a700a400e80631fee12dc3e28001110621fc443882b08ca000c093820f00d2014c35c808d00fb085420284071c05018e0148dbd003900a600180010052221c3c0820100c612ac4c984e880c7049c2154029803a000c0d280291052018c8e3407182220e2a031c01d0006069401486b910521144000888308ca31a45b08bbb1246233403188bd0956126c5a289930e96329436289af0fa6057a031c8f5034a000443e8127006230d40458171037206a4111812d03d207ac0cc83bb11fa076c5ae8fd102260afa022cbf3203e02d2001c01d000620ac233800100c61e0403e80451fc62a445b0809914961dbc6348a8f17ce289454684bd110a21f424e84a5095a264c2f780a914e229ac6988aa900e22d4c631850901a218cc31888fd0ea624743ed857881a32bc4679846701a202045e8842102a60ac2068c90d25fd02a625e841d03d20bcc268843112962f2a04cc781000221f438984ff1326065c34c8bb7124625245e5407d80020074001806304021e0443e81b500fa12cc254808782c217ec1078019162a05b414d83d50b1620341cb863b0a4a0d5a03ec001003a000c03181610402119c415887d1fee2a446348a4b0132083c03e849d094a0cc419782d10ff205c48db8205010d02665498c850f020804000887d02c217ec0da84ab188e264c45f408786ae11a203ec06d011a021a031c467110e21fc254849d094a4dd425d932125da29540af835d23f22cec5a28b3917ce37345288071064a01f42d7828715ba1a94031407d8846161c2e38e8f09be01d413640718506015c03a932a80af041402b40038952000c038804500f9021e100800110fa147c78b407d84320c3a022c01d097a0112038c0030952000443e816104f612b427e4003895200044438031095a000c0578067974a0016185838a80070074232800110fe221c41486b9093a129402284bb26420a7445e8a550006001407a815516720d741364045905251b200ec997003a0114255874b032a1eec7e888df183e3252022c045132e) (ReplayFast.packedGroup 6 0x11433684d90ec6012656e9134805f263c017878d0f0e18f446f8ed7183e3bb2022c00117ce0014013858d108e136426e853901ee01146668227054215ca022c001000a03dc0138457009a08840f38bff10d2277c12c8a7080830004409881f004a002400284a9004e1e943d187130b5616743af876715b6290c05e8835005e12f46e9804506aa2d144e48ca529860e943e28159060500be4c788ad0636172c26288dd27be3bb2012c001000a009c3b48269246e4f2c587881f102621fc65287c90f8a126c4904009895600160048cc5000a00bc01281270092010402b820f00a5015e25e937480a707b4456839706ae03bc00c40498002009401780051056119c004802726ba023425b84bb00f900be0048cc5000a11840128127005e01040f68049161e329426a8eff0966083c456839700320d5a024c001005e01040f68009000a009c3d1875f10d6228477484b31fee2a4c64291f90766216c0b0923d0fa101060008025000a118400480270ed209a45918b0f161212dc25d8dcd042e321400d91f90e7a08542028223045207ac1518081117221fca8d8d4f07422f42017c00100120014230802726ba303c25982690f461d7c21d40258002001423080270b32338466687a5041e12dc25d84a51612303c6428733061d006e000802700ea5192004c001000a1184004817f003634ec24f84ad004a06ec4334025800203145838b61161227145878dcd004e02344178f0d0452437c13990451975006e000800902fe0014230859b004e08b47d380d30376430c0c18769011a2c145878b0907c22f9c6e689c51e1a08a424f8a711ad226dc25680230a8a206c05e80138ace1632004c001000a11842cd8027004a1e946668c9d041e12b424f84a71612303c25984bb264220544108127190a02f445c818d106a21f40b081ed00321c6403d4005800200240138005097a004c2328cc523464abc50c85ab0b3a2a4c3b38add09ed004e00280090432263c00985230036049c43588a1008202bc0f6811b05ca05941708ab9069a30d4a77802f1cda1c544978f84808300040098009043200144c78523003621ac25e8027008222144408045161e2c2451989c9194a32144e284d50f8a22f422b881f284608546318aa9090612144dd804902a605645e880eb09ba14fc672867729d501261d18f29055501160008881110a1e943d185ab0b3a1d9c56e8adb0ef2508c55388bd1e422e7a020c0011142263c29184bd004e4f2c45c875f0ece2d145a18ee9194a31c426a87c513ae112422b8a7108fe13441fa89031ffd006e00080270b321e94670830f093a1294584844d1aee121c6b48c8518c61532009c009000a331400087690a950016004803110b621ac0b887d103520012004c4ad024e00240098219004a006c0dd80af023604fc020829f05c9010600084bd0ed208745878b09093e129c51982171ece48fc401871f03d233041f985df13c22dbc000821d160a31645f3859b1ed22b74313872704ae163400f810a803700240128013008206dc00480250026010423284ad024e086442b8e610fda006c1dc811b05ca05941708347186a10d48118376803700042cd8f35160e2d845878dcd160a2f9c013806d035208a405f89a500360a92020c00108ca009c2cd8f35160e2d845f98b09042e2c3c51984bd094e127c0ae87690e3e3d9c40181e914d634c45a987c92212222c2d24009895a049c0098009008205a40dd804500da06a405f800108ca08745878dcd004e08a46e38b09138a36ec24f8b0517ce166c2f584a70036080a022c031043203c40914021843206a40d181e28013000425681270062004c2cd8219134600840228009009207b44148e1b11ea05c461a803503520ed41c54049800212b400980210012049c01882190c0202bc1a3834d19d60c2c23e87d102e210449e68818808b00040938031043222b430080af03c20d1a010c4ad024e004c022802102c204040d74045824e00c410c80af023604441a34021800211942cd80270f4a2c3c24f8b0716c22c244e28a331b9a2c145f38829203e16a413980451ea62fcc70d90df02be220c312827d1ad1004e000859b0432009c01084ad097a00947d3899501a60f740dd818302ba2c145878b0917ce31645198217138a48fc40185111ece1c7c0f48e610c521fb4061849f0226177c3e48cfb17a209740098272806b26144c58707092a2552012c0010b36009c3d28b09190a2c3c6528b0518b22f9c25e88b9199a32743e28dd3093e221422b8d691a6202f45ba8013128a1792010c219006212b4093800302320d341b281a88013049c018821929dd000e0938031043213c2000c003038200244cc87850f7e1ef4000887d004a291c34389671305002600181c113320094004874b011e0082004c4a9001100ae0408fd6804b12ac0044021800607044cc811f26ee1df435f87be802f06444654009800607044cc817f10cd000e00080030012005c443820102de00ac010802507ce0b041b54025804200240008017110e05bc1008785000606b409581f906a10086015800110fa002400b888704020b242b18003004200940848049006a0f9c19f40358006005c0048001110e0094100802110fa0b242b1802b021201240d6825501ba04ec01a923a809320a4345402b8006000400b88870402008443e800902de)) (q (ReplayFast.packedGroup 6 0xc2c8e14025800a09aa010c4cf02a2227483e8169004203c2004c1a5000a133c0a8816d0062000c057834d07160e1c21a8309061611f43e8841109de05c40074003800a000c0048793004a00cc25484ab0936128c4c78b3f008e00bc38993dd1dae2ef40604033833e0162012c001000a00240b78003043201640128599095a1274252802f015e07b408d804b07aa0c445d2402f8002009c3d28b09190a374c01780a3199900be6e9844d006d009610c800502de1e4c093843f025a02540d480a1035613d482e84cd098e082c22282df08e60cf4344858f126d00260008003004e0024012875f095212ac017888711722d145a18ca518e2210410d9134805f067c002814d132a069c706905d00a6261c4a58bbc804b00040048003000a009c00b819f132a12a42558047034e383482e8053177a098ca9594da802f4f4400040098002000c0028027043200243af8025132a219c66281bb0b361e945878dcd095a049c00b812d083200cc0b38bbd20ba038c131805f131500960008003000a009c443879900020864093826b0c0202bc096816704860b8485e94ef00c2011a004c0010432000c00280270012265443381bb198a166c3ce8b0f1b9a12b40938017006604b482e81670486038c17090bd29de006e47f8034802f0004002802700da06a4050826105260a640dc86630b1e17cc11486e11b5d0026000854b0005001e0d28151099e0b2c13082630499000e0d2800502a2133c0018793115a3ec41e580070952082420b4007915a06940a884cf000e05b47cf802105cd000e000800502a2133c00184a90956011c00b8af4800706940188009177a000c1c38363186d005e3008492801306940188171009d001600080050036010469d8009008a005c255875f18fa06dc71584bf17f2068491e4017800201143b3802f0082005c7f18a9518e22a445b08a4b18d21194013882f14060092022c0010082019400bc0010036002463e81b7008234ec00b40098002006c0208d3b000a00bc23280270ed209a40048a19161e2c2425b84bd0946373452889c50ac220bc0468ec68083001400d8041036e0132020c001005e11941348b0f194a002477f801b113a067c0178005034e30340a0402f80821d7c00d806918fa00bc4ca80091c1a260c4c5894b09a210cc9214041800201a4020801b00f6166c03e807f000207ac03d859d0b3201042308005005e12f4031839d008a054c0ac8a15149a128c24d825d199e286c16a83f305e60ca203ec001003601a403d859b0b3a16ac020800513b62b7450d849b226a01f403fc06d011a12fa03ec00103d201ec2ce85990082118401784bd00fa5054022407d8002010401784bd004e07a47a18f0c80f70004020802f097a009c63a8ff680d300040208769005e019625e8b2280c700040208461005e12f401381eb1ece28bc113405d800216742d58add15b62f6c38f888915a6272482140418036067c0208059836e226a020c041003600140dd804d895605f2020c001005e006c0cf83dd132a0134389859b0b32392c7068053177a3b5c4608e890081014e000899502390136000815d000a12f4013879d160a2c3c5f38a3313920acc2888f67094607a431480f7020e40843108ff0805f000400d8995005e00242ba87691c1a227402084b3164501160008027044e28bc1574041800226144c5894912c61e543418c94805f006c00284ab15e900964918b5b1fb9006e00284a90082006c414881d10221194415802f161e2c246528c850f8a4abc77f84b71336263405e8835004900be0008041003620ac4148005095209a450188ed106a0094029938a804b07b40578161115a06bc38c8208803700040208005004a20544108461005e01143b3804d160a2c3c5848be71b9a3294642801b0f8a3bfc45c849b226a2ccc434818e809b000401280411042009c0268053076501360008041004a01143b3802713ae4d4c41a87a50e261d7c416802f03da0014255898f0952058445685fd0bf61c6428782090b9623742ab8ed727ba09144a48295171618f40ee92d3120611e2022c001005e11840208821102a20b400280270f462c8c9e58b05161e12ec25e8a5b17ce3734599801b107220ec89a8aa110d20e0416a8648805f00040208821000a1da41348b23161212dc25d8c8501fd00960008041000a12a401380250956263c02283bf00a60e443ea87d700b21d8c3b3805d160a2c3c5f38ca51dfe00bc56e85ab0caa01342c3405d800201643af8041000a009c01284ab095201141df805307221f4c4c787a50e261b145598d81285d00be017800480b300040208005004e009425584a9008a0efc02983910fae1f643e988b910fa374c25e898f0f4628645828b0f0892113452d8be71466155c8f5851111c244d428e8abd10d218f41c085490dd24662029c001000a009c5a28b43194a31c43e287a3226a1d9c4eb40458002263c3b493cb10fa221c43f87ef269e1f4c0228bbd08e613146ff4045800206944c780af0696155c18588e10fa230344a3952e808300040028027117a48dc5a28b430ece329463889d7005f1f1489a4025800a207c0208b0f1612329464288b9004a3bfc631849b090d0096000800500822c2464288b9161e32943e28dcd160a2f9c5818813103e0094004898f09522ccc41a8837107200bc3898e2f0b1a) (ReplayFast.packedGroup 6 0x55c79380bd11160e9a009c0010036009489a8a01161e29446e68b0517ce26dc24d84a31a620084001800708c2009c114894d243a008c00987c8804300040108003004a128c24d801b000a001c230802702a202cc41588bd26ea2cf44d5842921c900860008003004a128c24d801b011a20bc02685ab0b3a00840158a7120c639fc229402b800228042c48adc80430094251849b0956006c00284cf02a2013c44e81911322008414d91ed0886202c48840258036001400180250056029401b888728b100ae000801b00061184013808d105e00ac1148e03142a31a420389c5160e062c079857b018a253c9f8402b8002001c093801b0372101405887132346120402640258002001c093801b000a000c2678151041e05b4028843f025a172405d889d0536016c007802d198a2314730880b0069006e0008007000611840028027003612ac24d84a3005600940208887008a22e45388b4509724a3a020c98f1c1a0102022c001110e34144204025800200ac00d84ab000e009c1f68045083a009438987a51902017a012c98f004a23844e086c512921f945c5855725a610443358e3880bf0004022801b095600ac1f6800308c2009c66687a5193a109c5828b09102a20841ce8be7190a020403a88b90c4a21a4a8d40458002006c251849b000611840028027226a26ac63988408057000400d84a3093612ac0018461004e023402c805f0056285410b8a4d14c627140c5804509720bcc333832910360b541bd83a3074a055c0ad8889136901160008027000602340c5859d0b56128c24d91351a622b743b285030af614fc40d85910f9222242e7402b8002017c2ce85ab0e26011400d84ab0936128c02c8003011a001c23080270452089c0dc80b101da00ac17981ef15ba194444c8bf9169a0ca43f688d71492293c86b8be7156a214a015c001000e017c0018461011a009c114859d0b56006c255849b0946016489a8d31006626dc5ba8ab70802072c4a18a5105aa00ac19488271e4e159c44483551085017e00d849b09460132029c5bf0b1901360008003011a1184013804c808b000400d84ab0936128c02c8003011a1184013804b002e311c9ae80530b5616743b28b45097229440224059931e013c7068020809f00047b28002803700040028007000611840138127009e1c4c2cd85ab0b3a02c466281b9003601444438053044608a403a805915ba368c53e83ef07e212c202cc0010eca4f2a029c0010006009c50a8c69190a2c1c39e91f91ba621045ed4051800a133c028401b8002001c027859b198a049c38980b10372000c2308027011a006c8088f7e809f0004002800700061184013804f014a33343d284b3161232146a68051824e00140018151041e04b41ab809706ca0984250404f8002000c2308027011a012c662849f094e01363d28b0f1612373465289c5044e00cc21384d4809700040018027181e1e9200dc001000e049c00284cf02a2083c0b6843f0c022654662889d079621841c4801b0fa1011e2178fed073901160008007004e001400184610c6a283c8ed8899044e0ca417a8da280834fbc020905d11c2155c07d8c94808326544c3898b12924b6444740338002000c046800708c200142bb8a70804300142678151113a06441e5829b1822402c6eb84410589001e25684a9198a00042cc8021004e1e945848c85161e32942548005000e1e4c0018461181e01040f684cf115a021c38240218002001400387930b32000c2308027095a12a40a18ccc802b06dc04e4007a49a00042cc800308c2009c3d28ccd160a2c3c5848c0f093a12945f38dcd190a1cf48fc818d084e0e74111808100ea06fc141874f14da1f2454d89b909c2029a001c001000a009c0018465000e00cc3c9816f008a117c00a8b0f1612329464284d5096613048a48219024e06a409640158002001c0198005004e000c232804508be05bc6f680c50f4a0e34389859d15f619ec33c80210946011c25c9063151a2a4454989cb18d2321417f839d0446351c9c58869002a0b6a023c001094611940139135138626dc5a28dcd0249008610c81270676008409640458002166425484ad0f4a2c3c5848ca5190a01040db92c08083374c4b48173117900ce0008007000611940028027006601040cf814d008a2c145878b09160e2f9c6e68ca5138a2d8402384ab0936128c83191351a6233ec50689b7169e2d74028807701d6020c434862102ae15a44df825b0c6618c42ce87112211011e0008045161e373402080050066001c0018465004e049c023806d035208a4130903a808f09ac093819f025a090c170809b118a230473081db03b20d1c405823e808b0004020819f0066000c0138a01018a1e946628991034e1c4c89a841d004901060038003110e341401bc00108ca00140138a011bda0e344a784390eca18d45a28b3d141e37346528b6120c6135425a89fe806700040038003004e166425484ad0f4a2c3c5848ca5190a3314017c8872646418c2124025800a53741fd40098bae1c7c70c4007800600142678151034a002425484ab000e1d7c87987930c7e009444e81a7059e0a6a012c001004e1e8c5838b61161232145878ca5093612ac232932927964abc4c6815f169627b2010c2610351002600081a5000a0544267816d0012008401286010f2622b4003829b095a))) (q (q (ReplayFast.packedGroup 6 0x16643898011015a0034093833b0162092c0e680150ed2003c91f8a3119e632145818a030871003e1078199025900160018011015a003c00e80130956001200ec4a90009003e002800d0042001e5878b09194a321482884a301f2126c6984005800600440568005001e001c009c339165a0092003c0010006001c006802102ba12f40378b0f1612112423189c9190a086485b4007800600140078011015a00342b58007296e0082007c001002200340078013003a2d145a18ca518e2418c50092ec803b0004006843914022c3c652802e8027000c00080ad099e0544183820f0026005c17d80d910561d7c3c58fab04ee21f477b400f800a00440068021161e2c246528c8508d600bc003c003015a00c4033400580060044056800d095a049c00e8015004e001434c8cbd049237e423d81f9056e0a4c20782b504c2273c00784ed007900160018001001a12b400e8011015a15ac44388b9168a009c4158463167a2d845288e4f124a0014822892311a21d843b28006804f000c00880ad0ad600540938219082a090c170809a803b00340bc8020802f000c2678151060e083c17d810f0599004e0018219015a133c0a880b68023000c00086010022005c013801500260074389859b155e08c400f83e70a9e06c200fc003002a2abc118839f182a43dc119401d8002000c0098011002e00540068829004e221c45d8b4318e22cf42008b3b17ce1acc3cd801d0ebe06b4255839f1c3a305482e823304c624c2009c011002e00540938e150025005600181d10029004e00080170c0209ac00f8001001a1acc4148027110e22ec5a18c710f361d943b08b3d16c2118c4918bb908024a3459c8d2916762f9c29d801309b2136c1e1859315ba4fc40ab85d316b60fbc28288fc803f000400686b31052009c44388bb168631c43cd87650ec22cf420080170c0209ac946846316c22ce46948b4514a22cec5f3904521be2fcc261801315b6007c1e185931472055c2e982dd0a5a0cc2013c003000200344148011002e054445e8b4318e21acc26780230b360e7c82382cc80471e940004017800213ac006401180020714006c0010006003400880230b36167401387690056221c0ae8b11002d00ae00186dd1a26000c0008581131e1b741fb84c52a522fd4a9740238006004436e80ad001a00e4011802109560096001839f004a00546fc40238006004436e800d00722c2464288b910fa221c01184cf02a2273c25580248047000c00086dd007212ac4c785811a260fdc262952e8023000c0008011001a00e46238b451686329463880230b561674013848d03920122013c0010006166c3898339073e441c2ae80250029008e0008003007200446238b4318e22cf42008b3b17ce20b4300800d003a1a6c010802307ce06c40768209007e18a2011c003007200446238b4318e200844168b3b17ce2cf4200801d0d3200342678151139e008c012c00303a218dc1cf8e2f0ab9008e00181468043498c000401d80024a343cd87610eca004c31480f7078500460018001001a06b423b924900221b7412480150ed2006c443815d097a310a00dc003034a0cb479882088023000c000800d035a11dc92486010926221c45c8b451466006c34c91070022166c1f483388037000c0008249048e079400a87691005005600181cd21e6090c9f9401380a614f2008c001001a180468d8492801b000c19b40078c6a2b7451e8b5b1fb60042002d3f90001000e002801302de1e4c00a84ab003607b418e8001000e16742d58003001a004c2308005004e20ac45e923728ba2cf200dc001000e16742d5800d000a004c0b7879300061184013808d105e006c0db8e430a0251d42a18afb156e19ec8e2401b80020034001882f011a00542308027117a4d745a28b3d0936128c1d88024800f000400a800d000a004c0b78793000e468c2598481094653cc165804d04ca07b411c85bb0a26082200ac005002605bc0038127002a006c389833b04c200740f681d6803b00040038127000a004c00a801b0b3a16ac001800d003a303ca278dec802b05bc0db817f087d00360108003002a004c0038461004600341f38361188e4d745a28b3d0936128c25c80259b9a1004019400d8002166c4c78005002605bc3c98007036e31f47068e430592262c4c193e3099a251c2c58bf9001a13d428d820a8047008400a8013000a001c00184ab00460d841f3804080470054255898f000a004c0b787930006012c0db8c7d059238348a88983128e162c05d80dd03390086002800700261e4c0b784cf05960994a7980150956126c251898f1b6e01642c581ed11c90056000800500261e4c0038127002a006c389859b131e2cfc43589c11dd225ec7b18932803700040018013000a001c2308027009633340f684b30471004e000800700061184013801b004a12ac2518021002612e483191a316462a4454a85ab0b3a1d946348b6118e218d43fb8a05008d004e0008021004a126c00d80070006001489a8cfb14022c3c009859d04b6008c04080750efe21a45e8815700a9008e00080130b3a009489a85ab15ba006c5008b0716c22c3c5288dcd0936128c6988b4f000612ac2308027044e25343408baf123d004e000801b004a44d45008b0f13922c145f38a5b0946126c6b480210006004c04080750efe21a45e8874f17c6) (ReplayFast.packedGroup 6 0x1e1a03cc0050a2501de0028c7c80eb0014456407380063052038c00303f101be0018e1c80d3000c23b406780060e4a032c0050f25018e0028c8c80c300140b7405f8006024a02ec0030461016e0018df880b3000c5c94055800602b2029c0050bf901460028e42809f00140f6404d800a06da025c003035901262f98000808f00140b040458d660002021c6a7000101062d58000807f167400040378d36000201ac767000100ce00181cc8063000c0fd402f8ec60002016c59b000100ae2cc800080432e9c000401d8006027a00dc79b0001004e3d18000802300142fd400d87ce12a4005c00506c100263d08000800f000c01c81ad08ee12a400d8248800b000400180050022002400581bb000e166c2d5859d132205f4006807308c61da47f1815d097a2864546869d19e6323c401923f019e3fa2003c005001606ec004800700262c3c65284ab132205f40068fe300e5004e003802109560036001800b015a0044009400b803a002c5488b070055002e000859d0b56001c25184ab001a0024005882f08c61acc5258b611246249401682f311f615b4195402d8002002400584630d6620bc5b08925080216742d580070946126c25591351a6200b456e402b8012002c231802b09a900b65a785030ade2eba015c001001a002400384b909f10076000800d0012002c4178463000e1acc00e8b05161e2c245838be714a227145b0928d0a760dfc434832b05e644d200ec0011e6a0022006c00709360004004800b105e118c00386b30956128c0068769003a1e8c50c85ab0b3a2c2458384bb138a2d8489a8d31124a2b745a7857111b500360018005000e12ac44e81910022003200ec001000e0024005882f08c61acc3b4802114322c145848b0709762f9c4e28b61226a4a3449188690b5900362678151073e0f2c6eb88552015002e003849b0002002c00e8007000a067c00486b3002212ac0d3800f0ed212f43d18a19161e2c245198217138a0034401400f800606b4007401d800600140cf81ad002204fc0ae8415002a082409081f91c3a305482e823304c60f42007c01f073e417471783c906de297a005c003000a067c0048011000e22742558991034e002c606913f12ce0452005c003000a067c0048011000e26440d38e2f181a0452004c011000a2654004800b0956001a005c003002a229c09a8339073e41741fd91070aba54ac6c240098006002c00289950022001c2558e0d005a000400180070956007400280111c1a128c24d800b097a05743b48995005e16ac015803100661a6c281800905e607cc40190831462222410b8a4d14c627146d385d1074623342c8856906f600d429f8085001d002600580071a6235a45a788d7006a002456989c9208622248ae4033800216742d58007094612ac005800519362d1c46b803501960172018c0010b3a001c251849b097a05743b48011145a29845658803247e00cc2818030806700042ce85ab1b9e033c7bb402b8002001c255801d0946126c3b480c9089600ac06b402f8002001c24d800b02ba1da4008802f0c6648e42818b0f161228cc10b8803247e00c62e881f30ad2043489a402f8002002c00384ab003a126c251802f00622f9c019815d0ed200dc03c80850eae163429b852d204a1e7201bc0010016001c255801d0936128c017803117ce00cc25e815d0ed200dc0e184dd09b600fc5698d29146629444e48b03247e32443ce8257111214d4846403f800215940ae87690e3e00243f985d116e2222c283894121161bea01bc0010006002c00384ab003a126c251802f00622f9c01984bd02ba1da40088adb19362b744fd8b47226a071c46b82f3006a00245698acd146615fc0c4923f03e22224445908a806b209c16b823c8067000400384a3093605743b480110c621a9c26c879d0b1a2c3c58485691466085c4e2923f04ba286c50e90b1001202140c54031800205743b48007002228b45248acb160a48fc38f91c10f3a1a9c31385d10a5e14c4a6a402f800e12ac00e84a309360324225802100572c140158b08805b02b436e81bb23c64b4c18983eb046900ae00089c5042e0074005815d0ed2001c6b48d3100122d3c41382d703162b5c46b823c803b000c00280111c1a265400381ad08ee067c1a681a718260d04177400b800e12ac0018005132a38340058475272900462548006801f0cac194881b00f226d2005c003000a2654606814a800f00040028e79000a331400080030016001c00a8127000a02940bf8039052602c413085f304620c548d58df88017000c01c800502fe00845878ca5000e049c0058fe3035a040c0dd8cc5000600043598021161e28cc3b4923f0496200c0ae8b0716c22c244e28217093e129c1498299001a07445f985f700121ba46b4842f03e6421448f400b8002000c01c8005000e00442318127046e06ec3598021160e2d84417892311ea2c244e2928d113a2c145f387690a76002c007806d0462151405f84dd0b3d002e00180011a76002c1e9879f03aa0842008c003035a05fc093812d006201c2006c00100061acc38f8459089e35a45388a0d001a002426d85450a7a010c28181f480131c7c8ae8008801b208c2694007a48e00160018001002202b4002859b0b32004c000801d001a00ac0038a02805700740068439168a3294013d051226900760018001000a)) (q (ReplayFast.packedGroup 6 0xc007800d07820052001c003097a0012001c0750005003e43e8002801b003c00a882d0019000e001800c800f0174003400f80aa001a006c04b000f002c00880010012003c0038003010a237476b8067012e023431e894927b9000e00a8005002e0064001800f0002002c00680c7105a311c5a28ca5091a44d456e8035006e029a006c003000a0054007800b000200346238b45194a3bfc06180c0800f00040058069012e006c0088013001e0004609803d001e0014008800100d2001a00dc013001e002c0008d811c710056009800f0002004403b8e0d1316260c248894900ce029464f40138002003c005807b00fe029406840118002003c4c7400580020012001c03900030024005801100ba0004032826101250006008804b00aa20bc022846300da000c02b808326ea311c00080ab097612dc5a28b3d16b629c45288b612212102c1984003801e000c008804b00aa20bc0228463003a022c0368cc50026165c8188ab70a89004600780170032002c004801b00c2019404980150166025400f802504c2053c166806300e61a64044905d0062104c41783fd0022351c5a28b3d14a22d845dc8923093600849f88fe5226d0086004800b001e000c00d80b30062019403082cd002a053c00f8095004a0224049826100e6417420980111a8e126c34c882f167a2d844918bb908020ff447d867d1a6200845a784e480230024007804d00ee264400889c1128e162a00dc00b0012006c01380290056049c011808a804f006c0418001005a009c03e8a92805b002c09380ac8057006c015802980522c3c5848ca5190a0162015c00b0036049c09680570431006e004800b009a034c00d808b0262008e01980b08037003c662804d0dc6010c009c00b002e003c00c803b005e3f8c54a8c7115222d845258a8f17ce118c0268cc500ee011441780ab00262494491875f05a600442b18720803301040014017807e000a007c02d0005002e015800280131c4c0014007929202ba001c0090006018c003800b095602ca005c009000612a4003c4cf00ea0194107801700320172001c00900c2001c00580030062011c00380090006002c0118829008a351c00d8b45167a2944200800f00da012c02e8fbd0a86118c05f84dd0cee0274197400f8016001c00480030062351c59e8b6116762f9c0118045003620a4030800f08c60f9c49186130cf213cc21186f10151003e0038009000600c425580b300de003a018c01500ca049c066804f0062133406280b500b6026c343804912d6259c435803d810a260a018c04f024e005403280610596028c06482cd04c600c41fd80c505d2197c01e404f824e019402e8261016e0242011c061161232140118d47008f013c02a80d506a201c40354023961232140938d470199000e0058009000e011c04080230d3212a402a804f0006157a023cb0f1612329464284a520c612740c0400b8012001c005805101020134030804680a3002c004808f00ca018403b804d0022001c04080cd01ba027c09d400b809a00240308b0516122f9c4e2924d0016011e02a808706a1002e003800901ae01940308077009a00442b180510a02023c022882f0a8601b437184228013001c005804700ea017c04180810012013c02a875f00a601e41a884a901b1020e584807d990a351c45e804f00aa20ac05c405f8016493401dc191009a011c094803b0105002e00384bd00162c3c5848ca5190a3f8c02580590432017c83184d5089211640c0849d024e0284045812c80bf001c0058b0f194a3f8c5848c8500b20864025804d198a12b408140599fc6128c83184ab138600be026817c801712f40038081005e023c000938b168a32946ee906304324bb4005402f800e00a4040802e80870154067402f80aa12ac067402980024e2c5a28ca520c644d2003c029161e32945848c85000a00bc003403b80be0822003c075007212ac25480c301b6001c62380c6805f00e477f84a9095611244c780cb117221f40618c93011a327c0688d80805300e40028023095612a424d84a30d3200a406d80070012031c337802f188e010c31a8b451a62329424640298072001425480230d3200a40278055017a01f2014c039000a12ac4c780230d32128c24d84a90132010c004875f005e2b6c31a8d31083a00a45498c850a5201dc05d84d1092208aa014c41d131e3bfc2468449009601641fd894b244a00ea002c0390956037a001c005000600a206fc003000a0a3206dc0050ae90366002846881af001422f406b800a000c03540d5800600141d640d3800a1152068c00500061762067c005097d0336001800501b500ee00180050075032e00180050291006600280188193000c00283848003280c00040c78006001429340c580061f72061c003000a3122060c005071d02f6001800507c502ee00180051aa902e600283d6816f000c8624039800600e205ac003056d02ce001839e815f000ca0040ad800a0e62055d389000102a60028afa814f48dc00040a58006441a051c003220102860018340813f001414f409d800a35b204dd1ab0001026691c8000812f000c924409580060ce2049c0030645024600284f4811f000c00282f6811b000c8b3408b800a0b92044c0031659021e00284fa810b0014450408380060aa2040cf35000101fe002878c80fb000c72d407b800a) (ReplayFast.packedGroup 0 0xe00040088005000602ba003c00900160de400340038892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700655 : (runProg 6 (evenMask 217) (s700655,get4 s700655 0) p700655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h16 h24 h30 h32 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s700655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2600,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z547,Z3417,Z547,Z547⟩,(R u25 Z1291 25),Z2057⟩,⟨⟨Z155,Z2791,Z155,Z155⟩,⟨(R u30 Z681 30),Z3608,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u30 (R u25 Z1448 25) 30),(R u41 Z2186 41)⟩,⟨⟨Z262,(R u127 Z3031 127),Z262,Z262⟩,⟨Z954,Z3757,Z954,Z954⟩,Z1765,(R u105 Z2308 105)⟩,⟨⟨Z347,(R u127 Z3256 127),Z347,Z347⟩,⟨(R (R Z1118 u24 24) u54 54),Z3881,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1911,(R u127 Z2416 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z587 u16 16),Z3449,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1344 25),Z2075⟩,⟨⟨Z179,(R u127 Z2827 127),Z179,Z179⟩,⟨Z736,Z3639,Z736,Z736⟩,(R u30 Z1510 30),Z2231⟩,⟨⟨Z284,Z3076,Z284,Z284⟩,⟨Z997,Z3780,Z997,Z997⟩,(R Z1813 u97 97),Z2341⟩,⟨⟨Z385,Z3307,Z385,Z385⟩,Z1168,(R (R Z1950 u40 40) u54 54),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2700 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z613 u80 80),Z3500,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1381 89),(R u41 Z2118 41)⟩,⟨⟨(R u1 Z195 1),(R u118 Z2869 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z768,Z3672,Z768,Z768⟩,(R Z1579 u63 63),Z2255⟩,⟨⟨Z302,(R (R Z3127 u57 57) u63 63),Z302,Z302⟩,⟨Z1032,Z3830,Z1032,Z1032⟩,(R Z1841 u40 40),Z2366⟩,⟨⟨Z474,Z3333,Z474,Z474⟩,Z1192,Z1989,(R Z2487 u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u118 Z2773 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z646,Z3538,Z646,Z646⟩,(R u32 Z1411 32),(R u105 Z2149 105)⟩,⟨⟨(R u65 Z232 65),Z2985,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z921,Z3708,Z921,Z921⟩,(R Z1736 u33 33),Z2271⟩,⟨⟨Z328,(R u118 Z3186 118),Z328,Z328⟩,⟨(R Z1068 u17 17),Z3860,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1870 u116 116),Z2384⟩,⟨⟨(R Z509 u73 73),Z3372,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1243,Z2012,(R Z2548 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2615 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z557,Z3424,Z557,Z557⟩,(R u25 Z1296 25),Z2062⟩,⟨⟨Z159,Z2803,Z159,Z159⟩,⟨(R u30 Z691 30),Z3612,(R u30 Z691 30),(R u30 Z691 30)⟩,(R u25 Z1458 25),(R u105 Z2200 105)⟩,⟨⟨Z267,(R u127 Z3042 127),Z267,Z267⟩,⟨Z968,Z3761,Z968,Z968⟩,(R Z1788 u33 33),(R u105 Z2315 105)⟩,⟨⟨Z351,(R u127 Z3261 127),Z351,Z351⟩,⟨(R u118 Z1128 118),Z3898,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z1920 u97 97),Z2423⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z591 u16 16),Z3458,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1354 25),Z2079⟩,⟨⟨Z183,(R u127 Z2831 127),Z183,Z183⟩,⟨Z744,Z3649,Z744,Z744⟩,(R u32 (R u30 Z1514 30) 32),Z2235⟩,⟨⟨Z288,Z3082,Z288,Z288⟩,⟨(R Z1010 u24 24),Z3794,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1818,Z2345⟩,⟨⟨Z395,Z3319,Z395,Z395⟩,(R Z1172 u24 24),(R u118 Z1956 118),Z2464⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u118 (R u113 Z2713 113) 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z617 u80 80),Z3509,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1394,(R u41 Z2122 41)⟩,⟨⟨(R u1 Z205 1),(R u118 Z2882 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z773 u80 80),Z3680,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1596,Z2259⟩,⟨⟨Z306,(R u127 Z3134 127),Z306,Z306⟩,⟨(R Z1039 u116 116),Z3843,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1846,Z2370⟩,⟨⟨(R Z483 u9 9),Z3339,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1197,Z1994,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u118 Z2777 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z653,Z3553,Z653,Z653⟩,Z1418,(R u105 Z2153 105)⟩,⟨⟨(R u65 Z239 65),Z2989,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z926,Z3732,Z926,Z926⟩,Z1751,Z2276⟩,⟨⟨Z332,(R u118 Z3195 118),Z332,Z332⟩,⟨Z1076,Z3864,Z1076,Z1076⟩,Z1875,Z2391⟩,⟨⟨Z518,Z3380,Z518,Z518⟩,(R Z1251 u96 96),Z2016,(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2633,Z35,Z35⟩,⟨Z568,Z3433,Z568,Z568⟩,(R u89 Z1317 89),Z2066⟩,⟨⟨Z165,Z2816,Z165,Z165⟩,⟨Z706,Z3616,Z706,Z706⟩,(R u89 Z1486 89),(R u105 Z2210 105)⟩,⟨⟨Z272,(R Z3049 u121 121),Z272,Z272⟩,⟨Z972,Z3765,Z972,Z972⟩,Z1797,Z2326⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u127 Z3292 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u118 Z1140 118),Z3907,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1929,(R u127 Z2427 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2650,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z599,Z3464,Z599,Z599⟩,Z1366,(R u41 Z2086 41)⟩,⟨⟨Z187,Z2840,Z187,Z187⟩,⟨(R Z748 u16 16),Z3654,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u30 Z1525 30),Z2239⟩,⟨⟨Z292,(R Z3099 u116 116),Z292,Z292⟩,⟨(R Z1015 u24 24),Z3820,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1827,Z2352⟩,⟨⟨Z402,Z3323,Z402,Z402⟩,Z1183,Z1963,Z2473⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2724 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z622,Z3515,Z622,Z622⟩,Z1402,(R u41 Z2126 41)⟩,⟨⟨(R u1 Z212 1),Z2958,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z883,Z3686,Z883,Z883⟩,(R Z1600 u96 96),Z2263⟩,⟨⟨Z310,(R u127 Z3146 127),Z310,Z310⟩,⟨Z1044,Z3850,Z1044,Z1044⟩,Z1857,Z2374⟩,⟨⟨Z498,Z3352,Z498,Z498⟩,Z1228,(R Z1999 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z147,(R u118 Z2781 118),Z147,Z147⟩,⟨Z660,Z3560,Z660,Z660⟩,Z1434,(R u41 Z2172 41)⟩,⟨⟨Z250,(R Z2996 u121 121),Z250,Z250⟩,⟨Z936,Z3743,Z936,Z936⟩,Z1755,(R u41 Z2287 41)⟩,⟨⟨Z336,(R u127 Z3243 127),Z336,Z336⟩,⟨Z1084,Z3870,Z1084,Z1084⟩,Z1886,(R Z2405 u63 63)⟩,⟨⟨Z529,Z3393,Z529,Z529⟩,(R u25 Z1261 25),Z2021,(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z580,Z3439,Z580,Z580⟩,(R u89 Z1324 89),Z2071⟩,⟨⟨Z175,Z2820,Z175,Z175⟩,⟨(R (R Z721 u80 80) u94 94),Z3620,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R Z1497 u94 94),Z2223⟩,⟨⟨Z277,Z3072,Z277,Z277⟩,⟨(R Z983 u81 81),Z3773,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1801,Z2333⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u127 Z3298 127),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1164,Z3911,Z1164,Z1164⟩,(R (R Z1945 u40 40) u54 54),Z2436⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u49 Z2693 49),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z606,Z3493,Z606,Z606⟩,(R u89 Z1371 89),(R u105 Z2102 105)⟩,⟨⟨Z191,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z191,Z191⟩,⟨Z763,Z3665,Z763,Z763⟩,(R u32 Z1558 32),Z2243⟩,⟨⟨Z297,(R Z3103 u116 116),Z297,Z297⟩,⟨Z1021,Z3826,Z1021,Z1021⟩,Z1834,Z2359⟩,⟨⟨Z459,Z3327,Z459,Z459⟩,Z1187,(R u118 Z1969 118),(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 Z2768 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z634,Z3525,Z634,Z634⟩,(R u32 Z1407 32),(R u105 Z2145 105)⟩,⟨⟨(R u65 Z225 65),(R Z2970 u57 57),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z899,Z3701,Z899,Z899⟩,Z1723,Z2267⟩,⟨⟨Z317,(R u30 Z3165 30),Z317,Z317⟩,⟨Z1058,Z3855,Z1058,Z1058⟩,Z1866,Z2379⟩,⟨⟨Z502,Z3361,Z502,Z502⟩,Z1234,Z2006,(R u49 Z2526 49)⟩⟩,⟨⟨⟨Z151,(R u118 Z2785 118),Z151,Z151⟩,⟨(R Z670 u73 73),Z3581,(R Z670 u73 73),(R Z670 u73 73)⟩,(R Z1441 u96 96),(R u41 Z2182 41)⟩,⟨⟨Z258,Z3008,Z258,Z258⟩,⟨Z944,Z3752,Z944,Z944⟩,(R Z1759 u97 97),(R u41 Z2294 41)⟩,⟨⟨Z343,(R u127 Z3249 127),Z343,Z343⟩,⟨Z1095,Z3875,Z1095,Z1095⟩,Z1899,Z2412⟩,⟨⟨Z543,Z3399,Z543,Z543⟩,(R u89 Z1277 89),Z2026,(R u49 Z2588 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2612 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z548,Z3418,Z548,Z548⟩,(R u30 (R u25 Z1293 25) 30),Z2058⟩,⟨⟨Z156,Z2793,Z156,Z156⟩,⟨(R u30 Z688 30),Z3609,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u30 (R u25 Z1452 25) 30),(R u105 Z2197 105)⟩,⟨⟨Z263,(R u127 Z3032 127),Z263,Z263⟩,⟨(R Z960 u17 17),Z3758,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1770,(R u105 Z2309 105)⟩,⟨⟨Z348,(R u127 Z3258 127),Z348,Z348⟩,⟨Z1124,Z3893,Z1124,Z1124⟩,Z1912,Z2417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z588 u16 16),Z3451,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1345 25),Z2076⟩,⟨⟨Z180,(R u127 Z2828 127),Z180,Z180⟩,⟨Z741,Z3641,Z741,Z741⟩,(R u32 (R u30 Z1511 30) 32),Z2232⟩,⟨⟨Z285,(R Z3077 u64 64),Z285,Z285⟩,⟨Z998,Z3786,Z998,Z998⟩,(R Z1814 u97 97),Z2342⟩,⟨⟨Z386,(R Z3316 u96 96),Z386,Z386⟩,(R Z1169 u24 24),Z1951,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2705 u54 54),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z614 u80 80),Z3503,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u89 Z1382 89),(R u41 Z2119 41)⟩,⟨⟨(R u1 Z199 1),(R u118 Z2870 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z769,Z3675,Z769,Z769⟩,Z1593,Z2256⟩,⟨⟨Z303,(R (R Z3128 u57 57) u63 63),Z303,Z303⟩,⟨Z1036,Z3831,Z1036,Z1036⟩,(R Z1843 u40 40),Z2367⟩,⟨⟨(R Z480 u9 9),Z3334,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1193,Z1991,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u118 Z2774 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z647,Z3540,Z647,Z647⟩,(R u32 Z1412 32),(R u105 Z2150 105)⟩,⟨⟨(R u65 Z233 65),Z2986,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z922,Z3712,Z922,Z922⟩,(R Z1737 u33 33),Z2272⟩,⟨⟨Z329,(R u118 Z3189 118),Z329,Z329⟩,⟨Z1070,Z3861,Z1070,Z1070⟩,Z1871,Z2386⟩,⟨⟨(R Z510 u73 73),Z3375,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1246,Z2013,(R u118 (R u113 Z2553 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2616 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z562 u73 73),Z3427,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1297 25),Z2063⟩,⟨⟨Z160,Z2806,Z160,Z160⟩,⟨(R Z693 u16 16),Z3613,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1464 25),(R u105 Z2207 105)⟩,⟨⟨Z268,(R u127 Z3043 127),Z268,Z268⟩,⟨Z969,Z3762,Z969,Z969⟩,(R Z1789 u33 33),(R u105 Z2319 105)⟩,⟨⟨Z352,(R u127 Z3262 127),Z352,Z352⟩,⟨(R u118 Z1131 118),Z3901,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R Z1922 u97 97),(R u127 Z2424 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2646,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z593,Z3460,Z593,Z593⟩,(R u25 Z1355 25),Z2080⟩,⟨⟨Z184,Z2832,Z184,Z184⟩,⟨(R Z745 u16 16),Z3651,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u32 (R u30 Z1515 30) 32),Z2236⟩,⟨⟨Z289,Z3085,Z289,Z289⟩,⟨(R Z1011 u24 24),Z3799,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1821,Z2346⟩,⟨⟨Z398,Z3320,Z398,Z398⟩,(R Z1173 u24 24),Z1957,Z2466⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u118 (R u113 Z2714 113) 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z618,Z3510,Z618,Z618⟩,(R u32 Z1399 32),(R u41 Z2123 41)⟩,⟨⟨(R u1 Z206 1),(R Z2891 u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z774 u80 80),Z3682,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u127 Z1597 127),Z2260⟩,⟨⟨Z307,(R u127 Z3135 127),Z307,Z307⟩,⟨(R Z1040 u116 116),Z3847,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1848,Z2371⟩,⟨⟨(R Z484 u9 9),Z3340,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1198,Z1996,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z139,(R u118 Z2778 118),Z139,Z139⟩,⟨Z654,Z3555,Z654,Z654⟩,Z1428,Z2169⟩,⟨⟨Z244,Z2990,Z244,Z244⟩,⟨Z928,Z3733,Z928,Z928⟩,Z1752,(R u41 Z2277 41)⟩,⟨⟨Z333,(R u118 Z3198 118),Z333,Z333⟩,⟨Z1077,Z3866,Z1077,Z1077⟩,Z1879,Z2397⟩,⟨⟨Z519,Z3384,Z519,Z519⟩,(R Z1252 u96 96),Z2018,(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2634,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z573,Z3434,Z573,Z573⟩,(R u89 Z1318 89),Z2067⟩,⟨⟨Z172,Z2817,Z172,Z172⟩,⟨(R (R Z718 u80 80) u94 94),Z3617,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u89 Z1490 89),(R u105 Z2211 105)⟩,⟨⟨Z273,Z3052,Z273,Z273⟩,⟨Z979,Z3767,Z979,Z979⟩,Z1798,Z2329⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R u127 Z3293 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1142 u94 94),Z3908,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1931,(R u127 Z2428 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z600,Z3467,Z600,Z600⟩,(R u89 Z1368 89),(R u41 Z2090 41)⟩,⟨⟨Z188,(R (R (R Z2861 u40 40) u54 54) u64 64),Z188,Z188⟩,⟨(R Z749 u16 16),Z3656,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1553,Z2240⟩,⟨⟨Z293,(R Z3100 u116 116),Z293,Z293⟩,⟨Z1017,Z3821,Z1017,Z1017⟩,Z1828,Z2354⟩,⟨⟨(R Z403 u80 80),Z3324,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1184,(R u118 Z1964 118),Z2475⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2725 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z627,Z3521,Z627,Z627⟩,Z1403,(R u41 Z2127 41)⟩,⟨⟨(R u1 Z213 1),Z2959,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z894,Z3688,Z894,Z894⟩,(R u32 (R u30 Z1607 30) 32),Z2264⟩,⟨⟨Z314,(R u127 Z3147 127),Z314,Z314⟩,⟨Z1045,Z3852,Z1045,Z1045⟩,Z1859,Z2375⟩,⟨⟨Z499,Z3355,Z499,Z499⟩,Z1230,(R Z2000 u40 40),Z2522⟩⟩,⟨⟨⟨Z148,(R u118 Z2782 118),Z148,Z148⟩,⟨Z664,Z3561,Z664,Z664⟩,Z1435,(R u41 Z2173 41)⟩,⟨⟨Z251,(R Z2997 u121 121),Z251,Z251⟩,⟨Z941,Z3745,Z941,Z941⟩,Z1756,(R u41 Z2288 41)⟩,⟨⟨Z340,(R u127 Z3244 127),Z340,Z340⟩,⟨(R Z1090 u81 81),Z3871,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1887,(R Z2408 u63 63)⟩,⟨⟨Z531,Z3394,Z531,Z531⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2022,(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2638,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z581,Z3445,Z581,Z581⟩,(R Z1340 u94 94),Z2072⟩,⟨⟨Z176,(R u127 Z2821 127),Z176,Z176⟩,⟨(R Z722 u94 94),Z3632,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u32 (R u30 Z1502 30) 32),Z2228⟩,⟨⟨Z281,(R Z3073 u64 64),Z281,Z281⟩,⟨(R Z986 u81 81),Z3774,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1808,Z2337⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3301,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1165,Z3914,Z1165,Z1165⟩,(R Z1946 u40 40),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2694 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z607,Z3495,Z607,Z607⟩,(R u89 Z1378 89),(R u105 Z2106 105)⟩,⟨⟨Z192,(R (R (R Z2865 u24 24) u40 40) u64 64),Z192,Z192⟩,⟨Z764,Z3666,Z764,Z764⟩,(R u32 Z1559 32),Z2245⟩,⟨⟨Z298,(R Z3104 u116 116),Z298,Z298⟩,⟨Z1023,Z3827,Z1023,Z1023⟩,Z1838,Z2363⟩,⟨⟨Z470,Z3328,Z470,Z470⟩,Z1188,Z1972,(R Z2484 u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 Z2769 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z641 u9 9),Z3528,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1408,(R u105 Z2146 105)⟩,⟨⟨(R u65 Z226 65),(R Z2971 u57 57),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z907 u17 17),Z3703,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1724,Z2268⟩,⟨⟨Z319,(R u30 Z3168 30),Z319,Z319⟩,⟨(R Z1063 u17 17),Z3856,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R Z1867 u116 116),Z2380⟩,⟨⟨Z503,Z3363,Z503,Z503⟩,Z1237,Z2008,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z152,(R u118 Z2786 118),Z152,Z152⟩,⟨Z671,Z3598,Z671,Z671⟩,(R Z1442 u96 96),(R u41 Z2183 41)⟩,⟨⟨Z259,Z3009,Z259,Z259⟩,⟨Z945,Z3753,Z945,Z945⟩,(R Z1761 u97 97),Z2300⟩,⟨⟨Z344,(R u127 Z3250 127),Z344,Z344⟩,⟨(R u30 Z1100 30),Z3877,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z1900,Z2413⟩,⟨⟨Z544,Z3412,Z544,Z544⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2027,(R u49 Z2589 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2613 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z555,Z3420,Z555,Z555⟩,(R u30 (R u25 Z1294 25) 30),Z2060⟩,⟨⟨Z157,Z2794,Z157,Z157⟩,⟨Z689,Z3610,Z689,Z689⟩,(R u30 (R u25 Z1453 25) 30),(R u105 Z2198 105)⟩,⟨⟨Z265,Z3034,Z265,Z265⟩,⟨(R Z962 u17 17),Z3759,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1771,(R u105 Z2313 105)⟩,⟨⟨Z349,(R u127 Z3259 127),Z349,Z349⟩,⟨(R u118 Z1125 118),Z3896,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1913,(R u127 Z2418 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2643,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z589,Z3452,Z589,Z589⟩,(R u25 Z1352 25),Z2077⟩,⟨⟨Z181,Z2829,Z181,Z181⟩,⟨Z742,Z3644,Z742,Z742⟩,(R u32 (R u30 Z1512 30) 32),Z2233⟩,⟨⟨Z286,(R Z3078 u64 64),Z286,Z286⟩,⟨Z1003,Z3791,Z1003,Z1003⟩,(R Z1815 u97 97),Z2343⟩,⟨⟨Z389,Z3317,Z389,Z389⟩,(R Z1170 u24 24),(R u118 Z1953 118),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u118 (R u113 Z2708 113) 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z615,Z3505,Z615,Z615⟩,(R u89 Z1383 89),(R u41 Z2120 41)⟩,⟨⟨(R u1 Z200 1),(R u118 Z2880 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z771 u80 80),Z3677,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u127 Z1594 127),Z2257⟩,⟨⟨Z304,(R (R Z3131 u57 57) u63 63),Z304,Z304⟩,⟨(R Z1037 u116 116),Z3832,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z1844 u40 40),Z2368⟩,⟨⟨(R Z481 u9 9),Z3335,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1195,Z1992,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u118 Z2775 118),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z648,Z3542,Z648,Z648⟩,(R u32 Z1413 32),(R u105 Z2151 105)⟩,⟨⟨(R u65 Z237 65),Z2987,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z923,Z3725,Z923,Z923⟩,Z1749,Z2273⟩,⟨⟨Z330,Z3190,Z330,Z330⟩,⟨Z1071,Z3862,Z1071,Z1071⟩,Z1873,Z2387⟩,⟨⟨Z512,Z3376,Z512,Z512⟩,(R Z1248 u96 96),Z2014,(R u118 (R u113 Z2554 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2617 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z564 u73 73),Z3428,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1298 25),Z2064⟩,⟨⟨Z161,(R Z2813 u63 63),Z161,Z161⟩,⟨Z702,Z3614,Z702,Z702⟩,(R u89 Z1484 89),(R u105 Z2208 105)⟩,⟨⟨Z269,(R u127 Z3044 127),Z269,Z269⟩,⟨Z970,Z3763,Z970,Z970⟩,(R Z1791 u33 33),(R u105 Z2320 105)⟩,⟨⟨Z353,(R u127 Z3263 127),Z353,Z353⟩,⟨(R u118 Z1134 118),Z3902,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z1923 u97 97),(R u127 Z2425 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z594,Z3462,Z594,Z594⟩,(R u25 Z1356 25),Z2082⟩,⟨⟨Z185,(R u127 Z2833 127),Z185,Z185⟩,⟨(R Z746 u16 16),Z3652,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u32 (R u30 Z1516 30) 32),Z2237⟩,⟨⟨Z290,Z3088,Z290,Z290⟩,⟨(R Z1012 u24 24),Z3803,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1822,Z2347⟩,⟨⟨(R Z400 u80 80),Z3321,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1179,(R u118 Z1960 118),Z2467⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2718 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z620,Z3512,Z620,Z620⟩,(R u32 Z1400 32),(R u41 Z2124 41)⟩,⟨⟨(R u1 Z207 1),Z2946,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z775 u80 80),Z3683,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u127 Z1598 127),Z2261⟩,⟨⟨Z308,Z3141,Z308,Z308⟩,⟨(R Z1041 u116 116),Z3848,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1851,Z2372⟩,⟨⟨Z496,Z3341,Z496,Z496⟩,Z1199,Z1997,(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z141,(R u118 Z2779 118),Z141,Z141⟩,⟨Z658,Z3557,Z658,Z658⟩,Z1429,Z2170⟩,⟨⟨Z247,Z2991,Z247,Z247⟩,⟨(R Z933 u81 81),Z3735,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1753,(R u41 Z2281 41)⟩,⟨⟨Z334,(R u118 Z3201 118),Z334,Z334⟩,⟨Z1078,Z3868,Z1078,Z1078⟩,Z1880,Z2400⟩,⟨⟨Z521,Z3385,Z521,Z521⟩,(R Z1253 u96 96),Z2019,Z2575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z575,Z3436,Z575,Z575⟩,(R u89 Z1322 89),Z2069⟩,⟨⟨Z173,(R u127 Z2818 127),Z173,Z173⟩,⟨(R Z719 u80 80),Z3618,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1491 89),(R u105 Z2212 105)⟩,⟨⟨Z275,Z3066,Z275,Z275⟩,⟨Z980,Z3769,Z980,Z980⟩,Z1799,Z2331⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u127 Z3295 127),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1148,Z3909,Z1148,Z1148⟩,Z1933,Z2430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2681,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z601,Z3488,Z601,Z601⟩,(R u89 Z1369 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z189,(R (R (R Z2862 u24 24) u54 54) u64 64),Z189,Z189⟩,⟨Z761,Z3658,Z761,Z761⟩,(R u32 Z1555 32),Z2241⟩,⟨⟨Z295,Z3101,Z295,Z295⟩,⟨Z1018,Z3823,Z1018,Z1018⟩,Z1832,Z2357⟩,⟨⟨(R Z404 u80 80),Z3325,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1185,(R u118 Z1966 118),Z2478⟩⟩,⟨⟨⟨Z113,(R u118 Z2762 118),Z113,Z113⟩,⟨Z632,Z3522,Z632,Z632⟩,(R u32 Z1405 32),Z2143⟩,⟨⟨Z218,(R Z2968 u57 57),Z218,Z218⟩,⟨Z895,Z3697,Z895,Z895⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z2265⟩,⟨⟨Z315,(R Z3156 u121 121),Z315,Z315⟩,⟨Z1046,Z3853,Z1046,Z1046⟩,Z1862,Z2376⟩,⟨⟨Z500,Z3357,Z500,Z500⟩,Z1231,(R Z2001 u40 40),(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z149,(R u118 Z2783 118),Z149,Z149⟩,⟨(R Z666 u73 73),Z3572,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1436,(R u41 Z2174 41)⟩,⟨⟨Z256,Z2999,Z256,Z256⟩,⟨Z942,Z3747,Z942,Z942⟩,Z1757,(R u41 Z2289 41)⟩,⟨⟨Z341,(R u127 Z3246 127),Z341,Z341⟩,⟨(R Z1093 u81 81),Z3872,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1896 u33 33),Z2410⟩,⟨⟨(R Z536 u9 9),Z3395,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1272 89),Z2024,(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z585,Z3446,Z585,Z585⟩,Z1341,Z2073⟩,⟨⟨Z177,(R u127 Z2822 127),Z177,Z177⟩,⟨(R (R Z723 u80 80) u94 94),Z3633,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u32 (R u30 Z1503 30) 32),Z2229⟩,⟨⟨Z282,(R Z3074 u64 64),Z282,Z282⟩,⟨(R Z988 u81 81),Z3776,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1809,Z2338⟩,⟨⟨Z382,Z3302,Z382,Z382⟩,⟨Z1166,Z3915,Z1166,Z1166⟩,(R (R Z1947 u40 40) u54 54),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨Z87,(R u49 Z2698 49),Z87,Z87⟩,⟨Z611,Z3496,Z611,Z611⟩,(R u89 Z1379 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z193,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z193,Z193⟩,⟨Z766,Z3668,Z766,Z766⟩,(R u32 Z1561 32),Z2247⟩,⟨⟨Z299,Z3105,Z299,Z299⟩,⟨Z1026,Z3828,Z1026,Z1026⟩,(R Z1839 u40 40),Z2364⟩,⟨⟨Z471,Z3331,Z471,Z471⟩,Z1190,Z1977,(R Z2485 u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u118 Z2770 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z643 u9 9),Z3534,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1409,(R u105 Z2147 105)⟩,⟨⟨(R u65 Z227 65),Z2983,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z908 u17 17),Z3704,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1725,Z2269⟩,⟨⟨Z320,(R u30 Z3177 30),Z320,Z320⟩,⟨(R Z1064 u17 17),Z3857,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R Z1868 u116 116),Z2381⟩,⟨⟨Z504,Z3368,Z504,Z504⟩,Z1239,Z2009,(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z153,Z2787,Z153,Z153⟩,⟨Z676,Z3603,Z676,Z676⟩,(R Z1443 u96 96),(R u41 Z2184 41)⟩,⟨⟨Z260,(R (R Z3025 u57 57) u63 63),Z260,Z260⟩,⟨Z946,Z3755,Z946,Z946⟩,(R Z1762 u97 97),(R u105 Z2303 105)⟩,⟨⟨Z345,(R u127 Z3251 127),Z345,Z345⟩,⟨(R u30 Z1103 30),Z3878,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1901,(R u127 Z2414 127)⟩,⟨⟨Z545,Z3413,Z545,Z545⟩,Z1288,Z2028,(R u49 Z2590 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2614 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z556,Z3422,Z556,Z556⟩,(R u30 (R u25 Z1295 25) 30),Z2061⟩,⟨⟨Z158,Z2797,Z158,Z158⟩,⟨(R u30 Z690 30),Z3611,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u30 (R u25 Z1454 25) 30),(R u105 Z2199 105)⟩,⟨⟨Z266,Z3035,Z266,Z266⟩,⟨Z967,Z3760,Z967,Z967⟩,Z1772,(R u105 Z2314 105)⟩,⟨⟨Z350,(R u127 Z3260 127),Z350,Z350⟩,⟨Z1127,Z3897,Z1127,Z1127⟩,(R Z1918 u97 97),(R u127 Z2422 127)⟩⟩,⟨⟨⟨Z61,Z2644,Z61,Z61⟩,⟨(R Z590 u16 16),Z3455,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1353 25),Z2078⟩,⟨⟨Z182,(R u127 Z2830 127),Z182,Z182⟩,⟨Z743,Z3647,Z743,Z743⟩,(R u32 (R u30 Z1513 30) 32),Z2234⟩,⟨⟨Z287,Z3081,Z287,Z287⟩,⟨Z1009,Z3793,Z1009,Z1009⟩,(R Z1817 u97 97),Z2344⟩,⟨⟨Z392,Z3318,Z392,Z392⟩,(R Z1171 u24 24),Z1955,Z2463⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u118 (R u113 Z2712 113) 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z616 u80 80),Z3506,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1392,(R u41 Z2121 41)⟩,⟨⟨(R u1 Z201 1),(R u118 Z2881 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z772 u80 80),Z3679,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u127 Z1595 127),Z2258⟩,⟨⟨Z305,(R u127 Z3133 127),Z305,Z305⟩,⟨(R Z1038 u116 116),Z3842,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1845,Z2369⟩,⟨⟨(R Z482 u9 9),Z3337,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1196,Z1993,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u118 Z2776 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z652,Z3543,Z652,Z652⟩,Z1414,(R u105 Z2152 105)⟩,⟨⟨(R u65 Z238 65),Z2988,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z924,Z3726,Z924,Z924⟩,Z1750,Z2274⟩,⟨⟨Z331,(R u118 Z3192 118),Z331,Z331⟩,⟨Z1072,Z3863,Z1072,Z1072⟩,Z1874,Z2389⟩,⟨⟨Z517,Z3378,Z517,Z517⟩,(R Z1249 u96 96),Z2015,(R u118 (R u113 Z2555 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z2626 u116 116),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z565,Z3430,Z565,Z565⟩,(R u89 Z1316 89),Z2065⟩,⟨⟨Z162,(R u127 Z2815 127),Z162,Z162⟩,⟨Z704,Z3615,Z704,Z704⟩,(R u89 Z1485 89),(R u105 Z2209 105)⟩,⟨⟨Z270,Z3045,Z270,Z270⟩,⟨Z971,Z3764,Z971,Z971⟩,Z1796,(R u105 Z2321 105)⟩,⟨⟨Z354,(R u127 Z3291 127),Z354,Z354⟩,⟨(R u118 Z1137 118),Z3903,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1924,Z2426⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2648,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z595,Z3463,Z595,Z595⟩,(R u25 Z1357 25),(R u41 Z2085 41)⟩,⟨⟨Z186,Z2836,Z186,Z186⟩,⟨(R Z747 u16 16),Z3653,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u30 Z1520 30),Z2238⟩,⟨⟨Z291,Z3094,Z291,Z291⟩,⟨(R Z1014 u24 24),Z3805,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1826,Z2349⟩,⟨⟨(R Z401 u80 80),Z3322,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1182,(R u118 Z1962 118),Z2472⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2719 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z621,Z3514,Z621,Z621⟩,(R u32 Z1401 32),(R u41 Z2125 41)⟩,⟨⟨(R u1 Z211 1),Z2957,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z776,Z3684,Z776,Z776⟩,(R u127 Z1599 127),Z2262⟩,⟨⟨Z309,(R u127 Z3145 127),Z309,Z309⟩,⟨Z1042,Z3849,Z1042,Z1042⟩,Z1853,Z2373⟩,⟨⟨Z497,Z3351,Z497,Z497⟩,Z1200,(R Z1998 u40 40),(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z146,(R u118 Z2780 118),Z146,Z146⟩,⟨Z659,Z3559,Z659,Z659⟩,Z1430,(R u41 Z2171 41)⟩,⟨⟨Z249,(R Z2994 u121 121),Z249,Z249⟩,⟨(R Z934 u81 81),Z3742,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1754,(R u41 Z2283 41)⟩,⟨⟨Z335,(R Z3207 u94 94),Z335,Z335⟩,⟨Z1082,Z3869,Z1082,Z1082⟩,Z1881,(R Z2403 u63 63)⟩,⟨⟨Z522,Z3392,Z522,Z522⟩,(R u25 Z1256 25),Z2020,(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2636,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z579,Z3437,Z579,Z579⟩,(R u89 Z1323 89),Z2070⟩,⟨⟨Z174,Z2819,Z174,Z174⟩,⟨(R (R Z720 u80 80) u94 94),Z3619,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u89 Z1492 89),Z2221⟩,⟨⟨Z276,Z3067,Z276,Z276⟩,⟨Z981,Z3771,Z981,Z981⟩,Z1800,Z2332⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u127 Z3296 127),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1163,Z3910,Z1163,Z1163⟩,Z1942,Z2435⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2692 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z605,Z3489,Z605,Z605⟩,(R u89 Z1370 89),(R u105 Z2101 105)⟩,⟨⟨Z190,(R (R (R Z2863 u24 24) u40 40) u54 54),Z190,Z190⟩,⟨Z762,Z3660,Z762,Z762⟩,(R u32 Z1556 32),Z2242⟩,⟨⟨Z296,(R Z3102 u116 116),Z296,Z296⟩,⟨Z1020,Z3824,Z1020,Z1020⟩,Z1833,Z2358⟩,⟨⟨(R Z405 u80 80),Z3326,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1186,(R u118 Z1967 118),Z2482⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 Z2764 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z633,Z3524,Z633,Z633⟩,(R u32 Z1406 32),(R u105 Z2144 105)⟩,⟨⟨(R u65 Z221 65),(R Z2969 u57 57),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z896,Z3699,Z896,Z896⟩,Z1712,Z2266⟩,⟨⟨Z316,Z3158,Z316,Z316⟩,⟨Z1056,Z3854,Z1056,Z1056⟩,(R Z1865 u116 116),Z2377⟩,⟨⟨Z501,Z3359,Z501,Z501⟩,Z1233,(R Z2002 u40 40),(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z150,(R u118 Z2784 118),Z150,Z150⟩,⟨(R Z669 u73 73),Z3575,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1440,(R u41 Z2181 41)⟩,⟨⟨Z257,Z3007,Z257,Z257⟩,⟨Z943,Z3749,Z943,Z943⟩,Z1758,(R u41 Z2293 41)⟩,⟨⟨Z342,(R u127 Z3248 127),Z342,Z342⟩,⟨(R Z1094 u81 81),Z3874,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1897 u33 33),(R u127 Z2411 127)⟩,⟨⟨(R Z538 u9 9),Z3397,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1273 89),Z2025,(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2640,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z586 u16 16),Z3447,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1343 25),Z2074⟩,⟨⟨Z178,Z2823,Z178,Z178⟩,⟨Z724,Z3637,Z724,Z724⟩,(R u32 (R u30 Z1504 30) 32),Z2230⟩,⟨⟨Z283,(R Z3075 u64 64),Z283,Z283⟩,⟨Z989,Z3778,Z989,Z989⟩,Z1810,Z2340⟩,⟨⟨Z383,Z3304,Z383,Z383⟩,Z1167,(R (R Z1948 u40 40) u54 54),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨Z88,(R u49 Z2699 49),Z88,Z88⟩,⟨(R Z612 u80 80),Z3498,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1380 89),Z2117⟩,⟨⟨Z194,(R u118 Z2868 118),Z194,Z194⟩,⟨Z767,Z3670,Z767,Z767⟩,Z1567,Z2254⟩,⟨⟨Z300,Z3113,Z300,Z300⟩,⟨Z1029,Z3829,Z1029,Z1029⟩,(R Z1840 u40 40),Z2365⟩,⟨⟨Z472,Z3332,Z472,Z472⟩,Z1191,Z1988,(R Z2486 u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u118 Z2771 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z644 u9 9),Z3536,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1410,(R u105 Z2148 105)⟩,⟨⟨(R u65 Z231 65),Z2984,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z920,Z3706,Z920,Z920⟩,Z1731,Z2270⟩,⟨⟨Z326,(R (R Z3179 u54 54) u64 64),Z326,Z326⟩,⟨(R Z1067 u17 17),Z3859,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1869 u116 116),Z2382⟩,⟨⟨Z505,Z3370,Z505,Z505⟩,Z1240,Z2010,(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z154,Z2790,Z154,Z154⟩,⟨(R u30 Z679 30),Z3604,(R u30 Z679 30),(R u30 Z679 30)⟩,Z1447,(R u41 Z2185 41)⟩,⟨⟨Z261,(R u127 Z3030 127),Z261,Z261⟩,⟨Z953,Z3756,Z953,Z953⟩,(R Z1763 u97 97),(R u105 Z2307 105)⟩,⟨⟨Z346,(R u127 Z3253 127),Z346,Z346⟩,⟨(R u30 Z1112 30),Z3879,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z1906,Z2415⟩,⟨⟨Z546,Z3415,Z546,Z546⟩,(R u30 (R u25 Z1289 25) 30),Z2029,(R u49 Z2591 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700655 ok700655)
