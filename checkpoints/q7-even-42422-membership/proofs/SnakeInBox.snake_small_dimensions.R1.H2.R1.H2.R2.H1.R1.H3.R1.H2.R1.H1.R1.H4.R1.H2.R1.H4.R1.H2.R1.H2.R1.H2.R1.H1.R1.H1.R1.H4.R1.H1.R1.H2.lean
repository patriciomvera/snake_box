import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s684305 : Store4 := (node (node (node (node (node (lf 57349) (lf 58827026554891) (lf 14564368581) (lf 3318163)) (node (lf 10403029131) (lf 4228325431) (lf 139103322218701) (lf 3326259)) (node (lf 29139004497941) (lf 106115691405471) (lf 1108016365720617126) (lf 3482023)) (node (lf 15100797085) (lf 12175328519691929477130) (lf 1657386792662171752) (lf 15100797085))) (node (node (lf 11074117765) (lf 96768634470540) (lf 16577716439) (lf 3440913)) (node (lf 42333143965709) (lf 3825639465) (lf 69825364451359) (lf 3293509)) (node (lf 10256777044238889312262) (lf 1613893) (lf 7449960523) (lf 1294366)) (node (lf 1008893188419813520) (lf 121510062301381) (lf 13798732086115580952630) (lf 1008893188419813520))) (node (node (lf 1122313) (lf 132503030849709) (lf 6510288969) (lf 3522841)) (node (lf 25839664226315) (lf 12550758555) (lf 15101305049) (lf 3359055)) (node (lf 32437673631771) (lf 43435608825863) (lf 68726792429645) (lf 32437673631771)) (node (lf 125906229469349) (lf 113813078204559) (lf 16980590812) (lf 125906229469349))) (node (node (lf 92919001325703) (lf 168229171806260) (lf 6107521051) (lf 3506473)) (node (lf 113810124955783) (lf 1564735) (lf 6778560549) (lf 3375457)) (node (lf 10478164980977407000588) (lf 114912455614661) (lf 132507192090831) (lf 10478164980977407000588)) (node (lf 1384489) (lf 132506252353741) (lf 8523620417) (lf 1384489)))) (node (node (node (lf 1106053) (lf 96218878664843) (lf 16443416773) (lf 3416479)) (node (lf 13624270987) (lf 12416639143) (lf 139103053717661) (lf 3244349)) (node (lf 29139004465157) (lf 140200686117047) (lf 57731273269289) (lf 3252619)) (node (lf 15100797073) (lf 128656552321162) (lf 132507124760752) (lf 15100797073))) (node (node (lf 1105927) (lf 11142112669538808283150) (lf 1777753) (lf 3178773)) (node (lf 42334217805837) (lf 4362543129) (lf 105785658228184424664186958) (lf 3227975)) (node (lf 48929945346069) (lf 46734412128261) (lf 16040943819) (lf 1572928)) (node (lf 29140078370853) (lf 936861435992506508) (lf 7852466233) (lf 29140078370853))) (node (node (lf 22541666164743) (lf 132503030849681) (lf 123709622509769) (lf 3391773)) (node (lf 25840603766799) (lf 35738222026781) (lf 843877) (lf 3195219)) (node (lf 50029859659787) (lf 12027736550504854511622) (lf 62129856929871) (lf 50029859659787)) (node (lf 25841275035655) (lf 8781587041621250719886) (lf 140204578889967) (lf 25841275035655))) (node (node (lf 110511187370117) (lf 12483739828) (lf 53332555816989) (lf 3309867)) (node (lf 7600842263877932630150) (lf 35738356211743) (lf 15369543845) (lf 3514795)) (node (lf 990878240020267148) (lf 972891882211819716) (lf 132507192058031) (lf 990878240020267148)) (node (lf 10920940896786378424328) (lf 132506252353681) (lf 925793) (lf 10920940896786378424328)))) (node (node (node (lf 1089541) (lf 1053944579064422538) (lf 5973401623) (lf 3514795)) (node (lf 15944059559947) (lf 4362543159) (lf 53332690034767) (lf 3375425)) (node (lf 10182981059645553156100) (lf 140200551866527) (lf 57731139051561) (lf 3219847)) (node (lf 12953297041) (lf 59929625468997) (lf 13724936101521842143284) (lf 12953297041))) (node (node (lf 4765048839) (lf 91277957943849737030778894) (lf 48934106505241) (lf 3326229)) (node (lf 112710479093893) (lf 106115288703145) (lf 140202833862863) (lf 3375433)) (node (lf 48932092846101) (lf 125907840344261) (lf 62129722712141) (lf 1835104)) (node (lf 55528894308389) (lf 1695823) (lf 13872483031964266987576) (lf 55528894308389))) (node (node (lf 22541129293829) (lf 132503030833297) (lf 123709622493337) (lf 3309861)) (node (lf 43432789794827) (lf 35738221977629) (lf 1925351) (lf 3342675)) (node (lf 102265051635850) (lf 127007083520135) (lf 69826572574767) (lf 102265051635850)) (node (lf 30239724199943) (lf 123709085573325) (lf 1148555360443547838) (lf 30239724199943))) (node (node (lf 7379382255801213173892) (lf 3557072917) (lf 53332555767837) (lf 3440943)) (node (lf 1224988445433233416) (lf 34638576082975) (lf 7047274535) (lf 3228003)) (node (lf 52228882915343) (lf 972891882211819656) (lf 140203773485263) (lf 52228882915343)) (node (lf 828755251310133384) (lf 185823505596500) (lf 3187075) (lf 828755251310133384)))) (node (node (node (lf 4630683653) (lf 11068532857727317475340) (lf 103367511432038939215052822) (lf 3358987)) (node (lf 15944059559941) (lf 35737953542185) (lf 69825498701903) (lf 3522881)) (node (lf 30238650343447) (lf 1441187619047702584) (lf 7047028777) (lf 3383707)) (node (lf 15100747921) (lf 12249124504285601153036) (lf 134705476960436) (lf 15100747921))) (node (node (lf 13355786375) (lf 8781505959783715651726) (lf 53332287332377) (lf 3293463)) (node (lf 7526974222789667537028) (lf 4094124075) (lf 1008928926440472734) (lf 3244363)) (node (lf 10330573028832560988168) (lf 1026937276964839556) (lf 59930564993069) (lf 10330573028832560988168)) (node (lf 10773348927599370608644) (lf 12322920488879339945998) (lf 140204713140411) (lf 10773348927599370608644))) (node (node (lf 22541666230281) (lf 7084346957107568115856) (lf 6241869899) (lf 3309863)) (node (lf 43433863667727) (lf 33538661785629) (lf 7047258181) (lf 3539291)) (node (lf 51129237069845) (lf 12101460469257547055112) (lf 69826438291503) (lf 51129237069845)) (node (lf 100617059377319) (lf 132506252353743) (lf 8523849825) (lf 100617059377319))) (node (node (lf 2885902347) (lf 12148056213) (lf 51132995575837) (lf 3195187)) (node (lf 11879456909) (lf 69823216672815) (lf 6912794663) (lf 3539301)) (node (lf 10551960982613777399822) (lf 58829174317131) (lf 140203773452463) (lf 10551960982613777399822)) (node (lf 32438747504683) (lf 6241820741) (lf 3252619) (lf 32438747504683))))) (node (node (node (node (lf 90117) (lf 10994736881380184383498) (lf 16443449557) (lf 3326211)) (node (lf 11476770955) (lf 4228309015) (lf 123709890863261) (lf 3391797)) (node (lf 46731190542357) (lf 140200686117051) (lf 7584161895) (lf 3506545)) (node (lf 12953313433) (lf 12175328519692063694858) (lf 132507191877809) (lf 12953313433))) (node (node (lf 13221601413) (lf 95119165653132) (lf 16577650887) (lf 3457297)) (node (lf 42334217707533) (lf 3825639449) (lf 52232641437727) (lf 3342661)) (node (lf 10256777044239291965446) (lf 46734412161093) (lf 7449960491) (lf 1376296)) (node (lf 1008911880251736208) (lf 121510062301325) (lf 140204310323383) (lf 1008911880251736208))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 53332287234073) (lf 3244315)) (node (lf 17043571204103) (lf 16845856939) (lf 15101305041) (lf 3457359)) (node (lf 50029859676187) (lf 56629748359175) (lf 59930162339885) (lf 50029859676187)) (node (lf 1026919682362613892) (lf 122609439694991) (lf 16980541660) (lf 1026919682362613892))) (node (node (lf 110511187370119) (lf 1499317) (lf 104576584825608357357895706) (lf 3522857)) (node (lf 113811198828687) (lf 35738356244527) (lf 107598678076773038304034852) (lf 3408225)) (node (lf 10478164998020038606860) (lf 119310502125705) (lf 132507192090799) (lf 10478164998020038606860)) (node (lf 31338833174565) (lf 132505178579089) (lf 1024113) (lf 31338833174565)))) (node (node (node (lf 1138821) (lf 129204361732267) (lf 14295802005) (lf 3424517)) (node (lf 11476885643) (lf 16577388711) (lf 139103053652125) (lf 3326269)) (node (lf 46731190509573) (lf 106115691307167) (lf 7584161893) (lf 3424633)) (node (lf 15101075615) (lf 128656686538890) (lf 132507124760752) (lf 15101075615))) (node (node (lf 4764803079) (lf 11142328842320922066958) (lf 53332287348809) (lf 3195157)) (node (lf 95118293049483) (lf 3825541145) (lf 105785658228184424664186910) (lf 3260743)) (node (lf 48932092846103) (lf 11953940565910847266820) (lf 16846250187) (lf 1638472)) (node (lf 24741763391493) (lf 990906280989769868) (lf 860249) (lf 24741763391493))) (node (node (lf 40133852209159) (lf 106114751766697) (lf 123709622509721) (lf 3359007)) (node (lf 43432789811215) (lf 33539064438813) (lf 194620672491620) (lf 3227987)) (node (lf 50031738740763) (lf 118211393167559) (lf 62129856929839) (lf 50031738740763)) (node (lf 56628003282983) (lf 8781650092566125297806) (lf 140204578824415) (lf 56628003282983))) (node (node (lf 110512261111941) (lf 3825639445) (lf 51133398229021) (lf 3326251)) (node (lf 1187857) (lf 35738356146207) (lf 134155788124324) (lf 3539297)) (node (lf 1302559) (lf 7969930299079227113608) (lf 140203907735759) (lf 1302559)) (node (lf 6789194545579406164104) (lf 8265082710607389065360) (lf 925761) (lf 6789194545579406164104)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 6376054855) (lf 3547567)) (node (lf 42332338626571) (lf 31339772715033) (lf 53332690034719) (lf 3408193)) (node (lf 954862087250813060) (lf 140200551833759) (lf 7584161865) (lf 3309947)) (node (lf 15100780689) (lf 12249124504285601153092) (lf 139104664461525) (lf 15100780689))) (node (node (lf 79187223900077411688054791) (lf 131404458746027) (lf 5973401625) (lf 3211543)) (node (lf 112711552835717) (lf 106115288703129) (lf 140202833862815) (lf 3424585)) (node (lf 10330428896601853558792) (lf 112713432342661) (lf 62129722712109) (lf 1966192)) (node (lf 55528088969221) (lf 61029271330887) (lf 13946306041455445884986) (lf 55528088969221))) (node (node (lf 40133315338245) (lf 132504104607913) (lf 123709622395033) (lf 3326245)) (node (lf 25840603750407) (lf 35738221912093) (lf 15705358564) (lf 3424597)) (node (lf 102265185853578) (lf 1035945575865442438) (lf 62129856700463) (lf 102265185853578)) (node (lf 56628003266567) (lf 132505178595533) (lf 1148555359906676926) (lf 56628003266567))) (node (node (lf 1138699) (lf 7852171285) (lf 68725987057741) (lf 3506479)) (node (lf 149534722342924) (lf 69823216705583) (lf 7986864231) (lf 3260771)) (node (lf 52228882882575) (lf 972891882211803272) (lf 140203773485231) (lf 52228882882575)) (node (lf 828759099802173576) (lf 1761493) (lf 3195139) (lf 828759099802173576)))) (node (node (node (lf 4630814725) (lf 11068532865973856059404) (lf 14564384967) (lf 3391755)) (node (lf 24740152582149) (lf 35737953542169) (lf 53332689936415) (lf 3547567)) (node (lf 47830836387863) (lf 12953575609) (lf 7449976939) (lf 1179664)) (node (lf 15101075609) (lf 12249124504285601103884) (lf 2023543) (lf 15101075609))) (node (node (lf 11208351879) (lf 8781505959783715618958) (lf 5973385289) (lf 3326231)) (node (lf 7527046286980976582794) (lf 4094124059) (lf 1843297) (lf 3293515)) (node (lf 10330573028832560971784) (lf 1630279) (lf 62129722662989) (lf 10330573028832560971784)) (node (lf 99517413531813) (lf 12322920488879339913230) (lf 139654822969530) (lf 99517413531813))) (node (node (lf 40133852274697) (lf 450613) (lf 6241869851) (lf 3326247)) (node (lf 113810124955787) (lf 68723570745373) (lf 7852630117) (lf 3211615)) (node (lf 51131384569883) (lf 12101532526851584983048) (lf 61029808201775) (lf 51131384569883)) (node (lf 96218610196615) (lf 132505178595473) (lf 1040497) (lf 96218610196615))) (node (node (lf 5033517067) (lf 16443154597) (lf 68725718491165) (lf 3227955)) (node (lf 14026940557) (lf 69823216607263) (lf 16577847527) (lf 3506539)) (node (lf 10551960982613777367054) (lf 43435877294091) (lf 131407143362735) (lf 10551960982613777367054)) (node (lf 25841543503883) (lf 6241820693) (lf 3260675) (lf 25841543503883))))) (node (node (node (node (lf 90119) (lf 10994736881380318601226) (lf 14832804037) (lf 3350935)) (node (lf 13624254603) (lf 3691307031) (lf 139103322218653) (lf 3424565)) (node (lf 29138736029701) (lf 106115691372719) (lf 7047274569) (lf 3178869)) (node (lf 15100797081) (lf 129206509478091) (lf 16175186128) (lf 15100797081))) (node (node (lf 11074183301) (lf 96768634421388) (lf 16577650839) (lf 3490065)) (node (lf 24740957888517) (lf 35737953443865) (lf 69825364418591) (lf 3162439)) (node (lf 1253401) (lf 55530505183301) (lf 7181262891) (lf 1409068)) (node (lf 1008911880251703440) (lf 121509793800333) (lf 135805122822326) (lf 1008911880251703440))) (node (node (lf 22541129293831) (lf 132503030849705) (lf 6510288921) (lf 3293467)) (node (lf 25839664226311) (lf 16845856923) (lf 15101272273) (lf 3539279)) (node (lf 50029725442059) (lf 56630151012359) (lf 110016824868412175078228012) (lf 50029725442059)) (node (lf 1368103) (lf 8781650092566125297862) (lf 2089087) (lf 1368103))) (node (node (lf 110512261111943) (lf 1532085) (lf 1810525) (lf 3244331)) (node (lf 6420178585566483398790) (lf 35738356244511) (lf 16443547845) (lf 3440993)) (node (lf 10478164998020038557708) (lf 119311039013061) (lf 140203907735783) (lf 10478164998020038557708)) (node (lf 10920940896786378440740) (lf 132506252353737) (lf 1024097) (lf 10920940896786378440740)))) (node (node (node (lf 1138823) (lf 102815948431499) (lf 16443416725) (lf 3449251)) (node (lf 13624500363) (lf 9076653869361651826838) (lf 1008927826794610844) (lf 3211583)) (node (lf 46732801122309) (lf 140200686117039) (lf 7047258185) (lf 3449251)) (node (lf 12953297049) (lf 1679437) (lf 16174940336) (lf 12953297049))) (node (node (lf 2617434119) (lf 11142328850567594852366) (lf 6510288983) (lf 3277077)) (node (lf 112710479093899) (lf 106115288719529) (lf 123710025162959) (lf 3293511)) (node (lf 31337759285257) (lf 11953940565911115702276) (lf 16846250155) (lf 1671244)) (node (lf 55528357437477) (lf 990904631520952460) (lf 860217) (lf 55528357437477))) (node (node (lf 40134925950983) (lf 132503030833321) (lf 119311441666201) (lf 3178789)) (node (lf 43433863553039) (lf 68723570860061) (lf 1892581) (lf 3277139)) (node (lf 10404369013426366930954) (lf 127007486189767) (lf 62129856897103) (lf 10404369013426366930954)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 140204578824383) (lf 30239321546759))) (node (node (lf 110512261243017) (lf 4094074917) (lf 68725718605853) (lf 3391789)) (node (lf 1224988445433233416) (lf 69823350956079) (lf 7986815079) (lf 3162467)) (node (lf 17044242358287) (lf 936859236700815496) (lf 140203907735727) (lf 17044242358287)) (node (lf 828759099802173604) (lf 712789) (lf 794689) (lf 828759099802173604)))) (node (node (node (lf 1409392645) (lf 33538124898341) (lf 6376054807) (lf 3383707)) (node (lf 24740957888523) (lf 3825655849) (lf 53332690001999) (lf 3440961)) (node (lf 1237015) (lf 1581121) (lf 7584161833) (lf 3342715)) (node (lf 15101075613) (lf 12249052438445024641036) (lf 139104664461493) (lf 15101075613))) (node (node (lf 9597689991) (lf 7010555477762724118670) (lf 53332287332425) (lf 3227927)) (node (lf 112711552966797) (lf 106115288604825) (lf 122609976598687) (lf 3457353)) (node (lf 10330573011789929414664) (lf 125908377247941) (lf 68726792478797) (lf 2064508)) (node (lf 55528357404677) (lf 12322848423038629232654) (lf 13946306041455445753914) (lf 55528357404677))) (node (node (lf 40133852209157) (lf 132503030800529) (lf 977398781112287384) (lf 3211559)) (node (lf 43432789794823) (lf 68723839311917) (lf 1876069) (lf 3473749)) (node (lf 1286173) (lf 1646665) (lf 69826438324271) (lf 1286173)) (node (lf 10847144912192706764806) (lf 123709085573321) (lf 1148553160883421374) (lf 10847144912192706764806))) (node (node (lf 1812045835) (lf 93091568025198314593222676) (lf 53332555702301) (lf 3522863)) (node (lf 149534722342920) (lf 69823216705567) (lf 7449927719) (lf 3309923)) (node (lf 10551816850382935736334) (lf 1663051) (lf 131407411798191) (lf 10551816850382935736334)) (node (lf 828759099802157192) (lf 1753300) (lf 3219847) (lf 828759099802157192)))) (node (node (node (lf 78582687194285503361908741) (lf 11068532865973856010252) (lf 16577667287) (lf 3375377)) (node (lf 42332338626565) (lf 4362543157) (lf 69825498701855) (lf 3178821)) (node (lf 47830836371463) (lf 12953575601) (lf 7315742795) (lf 1245208)) (node (lf 15101075601) (lf 121509793849541) (lf 8523800679) (lf 15101075601))) (node (node (lf 13355835527) (lf 97318524526761) (lf 48933972287513) (lf 3424537)) (node (lf 7527046286980976582788) (lf 4228341787) (lf 1585320401457348696) (lf 3342667)) (node (lf 1269787) (lf 47834058006599) (lf 62129722662957) (lf 1269787)) (node (lf 95119098552453) (lf 100949364644899552838074382) (lf 68727329235005) (lf 95119098552453))) (node (node (lf 40134926016521) (lf 483381) (lf 6376087627) (lf 3424553)) (node (lf 113811198697611) (lf 95509714830349899919687724) (lf 7315693637) (lf 3244383)) (node (lf 51131384569877) (lf 12101532535098123534344) (lf 69826438094895) (lf 51131384569877)) (node (lf 127005338443943) (lf 123709085556937) (lf 1040481) (lf 127005338443943))) (node (node (lf 80396297311661228071944203) (lf 16443154581) (lf 123709890928845) (lf 3277107)) (node (lf 1220629) (lf 96114251522628260181950494) (lf 16040911047) (lf 3244397)) (node (lf 8191210140077751713934) (lf 50032947060747) (lf 140203773255855) (lf 8191210140077751713934)) (node (lf 58827026571307) (lf 5704818709) (lf 3285391) (lf 58827026571307))))) (node (node (node (node (lf 141837671120900) (lf 102816082665643) (lf 16443482325) (lf 3391749)) (node (lf 11476787339) (lf 7986405399) (lf 139103053717709) (lf 3178813)) (node (lf 46730922074117) (lf 106115691372703) (lf 7047274537) (lf 3211639)) (node (lf 12953313425) (lf 113813212455051) (lf 16175186096) (lf 12953313425))) (node (node (lf 13221798021) (lf 1433647) (lf 9076798002144061472918) (lf 3522833)) (node (lf 42334217674757) (lf 4362543145) (lf 69825364353055) (lf 3211591)) (node (lf 13745439023113) (lf 42336097181701) (lf 109412288176133265261412394) (lf 1425454)) (node (lf 1351717) (lf 990906280989769924) (lf 7852597305) (lf 1351717))) (node (node (lf 40133315338247) (lf 132504104607919) (lf 5973286937) (lf 3326235)) (node (lf 43431850270727) (lf 35738222026797) (lf 1013431976714764496) (lf 3162451)) (node (lf 32437673615371) (lf 12027736550504451858438) (lf 1957999) (lf 32437673615371)) (node (lf 30239724216359) (lf 8191291231262545068174) (lf 69827243663423) (lf 30239724216359))) (node (node (lf 92919001325701) (lf 1532087) (lf 53332555817037) (lf 3260715)) (node (lf 7600770206283894702214) (lf 35738356211759) (lf 16443547813) (lf 3473761)) (node (lf 14832345229) (lf 114912455598217) (lf 132507192058063) (lf 14832345229)) (node (lf 10920940896786378440712) (lf 132505178546321) (lf 1024065) (lf 10920940896786378440712)))) (node (node (node (lf 9262121092) (lf 129205167038635) (lf 1761367) (lf 3482023)) (node (lf 1155085) (lf 1515577) (lf 1826911) (lf 3350935)) (node (lf 10182981059645284720644) (lf 140200686117023) (lf 7047258153) (lf 3187075)) (node (lf 15100780697) (lf 59929625469003) (lf 2007157) (lf 15100780697))) (node (node (lf 4764917767) (lf 11142328850567594819598) (lf 5973401673) (lf 3293461)) (node (lf 112711552835723) (lf 106115288719513) (lf 140202833862871) (lf 3342663)) (node (lf 48929945329673) (lf 117111747322053) (lf 15772246187) (lf 1687630)) (node (lf 29139809902597) (lf 990906280989720716) (lf 729145) (lf 29139809902597))) (node (node (lf 13745036271621) (lf 132504104607917) (lf 123709622493385) (lf 3260709)) (node (lf 25840603750411) (lf 35738221977645) (lf 1925349) (lf 3293523)) (node (lf 10404369013426501148682) (lf 113812943986823) (lf 62129856897071) (lf 10404369013426501148682)) (node (lf 56627600613383) (lf 114912858317001) (lf 1148555360443678910) (lf 56627600613383))) (node (node (lf 6198790635083801870468) (lf 4094074901) (lf 53332555767885) (lf 3359023)) (node (lf 1224988445433233416) (lf 69823350956063) (lf 7047274567) (lf 3195235)) (node (lf 52228882915351) (lf 972888033719779464) (lf 132507191861423) (lf 52228882915351)) (node (lf 792726454291169416) (lf 745557) (lf 3162371) (lf 792726454291169416)))) (node (node (node (lf 2483200005) (lf 11068316684945203691532) (lf 5839052823) (lf 3424519)) (node (lf 42333143932939) (lf 3825655833) (lf 53332690001951) (lf 3473729)) (node (lf 17044108140551) (lf 4362575929) (lf 62129453998121) (lf 3416479)) (node (lf 12953264273) (lf 12249124496039062568972) (lf 139104664330421) (lf 12953264273))) (node (node (lf 10134560903) (lf 8781505959783715651750) (lf 6510288981) (lf 3277079)) (node (lf 6346382602072256233604) (lf 1531963) (lf 140202699514015) (lf 3539273)) (node (lf 10330573028832560988180) (lf 1026937276696404100) (lf 68726792478765) (lf 2080894)) (node (lf 10773348927599102173188) (lf 12322920480632667160590) (lf 140204713140459) (lf 10773348927599102173188))) (node (node (lf 40134925950981) (lf 132504104607889) (lf 6376104027) (lf 3260711)) (node (lf 43433863536647) (lf 68723839311901) (lf 7315726437) (lf 3359063)) (node (lf 15944730714125) (lf 12101532535098123534404) (lf 61030076637231) (lf 15944730714125)) (node (lf 10847144912193109417990) (lf 132505178595529) (lf 1040509) (lf 10847144912193109417990))) (node (node (lf 2885787659) (lf 12416622757) (lf 68725987057693) (lf 3162419)) (node (lf 149534722326536) (lf 34638307647519) (lf 7986798663) (lf 3342691)) (node (lf 10551960965571011592206) (lf 50033081294923) (lf 140203773452495) (lf 10551960965571011592206)) (node (lf 1400875) (lf 5973385237) (lf 3227907) (lf 1400875)))) (node (node (node (lf 9463472261) (lf 96768634470564) (lf 14967038151) (lf 3408145)) (node (lf 24740957921293) (lf 31339638497305) (lf 52232909873183) (lf 3260741)) (node (lf 47832447049751) (lf 106115624272048) (lf 7315742763) (lf 1277980)) (node (lf 864778000343957648) (lf 112713566560397) (lf 7986798679) (lf 864778000343957648))) (node (node (lf 11208417415) (lf 106114751783085) (lf 5973385241) (lf 3473689)) (node (lf 17043571204107) (lf 3959775259) (lf 15101321437) (lf 3391821)) (node (lf 17044376608779) (lf 56630151028807) (lf 62129722466349) (lf 17044376608779)) (node (lf 125905692598437) (lf 114912858300559) (lf 16980590836) (lf 125905692598437))) (node (node (lf 40134926082057) (lf 483383) (lf 6376087579) (lf 3457321)) (node (lf 96217938911367) (lf 95509714816837451367415836) (lf 7852564517) (lf 3318163)) (node (lf 10478020865789331144716) (lf 12101532535098123517960) (lf 140203907735787) (lf 10478020865789331144716)) (node (lf 1035927981531652230) (lf 132505178579145) (lf 1040449) (lf 1035927981531652230))) (node (node (lf 9597722763) (lf 1499191) (lf 139103322218709) (lf 3309875)) (node (lf 15944596496389) (lf 106115691405487) (lf 16577781927) (lf 3285391)) (node (lf 12953313437) (lf 58829040082955) (lf 7584194665) (lf 12953313437)) (node (lf 32438747488267) (lf 102762974726248130400518164) (lf 3293443) (lf 32438747488267))))))
set_option maxRecDepth 524288 in
private def p684305 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cc225fc4bf0e6112e625d816b076212e225ac721096a1cba25bc72f0e6e12dc39044b38e621cdc2598720898f131c398457b8b0e1cca123c7270e52091c399424384861ca20c5c7290e42062c39842538e521ccc129872284af1ccc38d82570e51067638d8731033a1ca22bac5750af6134a312c70d0e15122e39a848b0e59114607b80f300b20334121c72304861c9a225c45108960fd2229c4530e39184602d80f68ba716dc2b885d28c1309c40874601819603ca2fec0cd05e501d603a83ba812302fc04845fb80b2027c16d80ed0bf618940f386110cc117ee02c80ed0c3e1824324816302ca050c0a0810302020fc436686cf0bfa18042fd867f000e07341304091812204fc076807d0c3a1c6430c46758396072437a46138c2619d23d8c0cb094e05ea1e3c34b078d1ba6374862480cf01fc033447d88fa0fd2340c68104c11ebe10382ff046d0ace10d821d03f207f40d481ad0e810abe15782b28f5b007c05c46418c2619023d5c141027e1c023d4c11b0f411ade36683f08333066438d406d80da1c7234cc11b086604e22d4c69906be184c35b446d88da050c0b1419f82d6067a038c00b00e1169e2d385a906bd1e9e25383b88f0b0f643a746db8bce1e12255c3f109561b6c36447a5867e14141ae47a38a820c941cd4071801a01c23d0c3f10d9a1bfc08b85fb000d17e61dd85f906b91e7e0a1813f0ea91e561dc879507750ebe1d7872c847708ec39345ef8bde001a294c3250f3101ae309862680cb01ac032800e87130f1c1e685290711159e0bd8179022e159a2e8c4b30ba11bce2fe86f28c8b19140bc479d82461e6e1f886330e221b2237ac4cb0dea001a3ccc4470a1a0d7a32dc27b038517fe30083590bfe0c9c00346058c0a196a3cbc261024619e438886328f2b0cf43c7479385d605e2360c3b900eb03c403a86c084830904399479183ae098432a87110cf1019e00f800e80c30184033800e8f1f0ddc1bc86b587e2132c35a86cc8f1b154c2c0478b8ba61cda3c4c08f0146089611287248f0f13e4278835c8f0b1c840c5872885f3071c17c822e8f0714440f442f383f20bcc11646f38de6132a3c0c6f109950ace159826880d3121c1fa406380c601a4007477f8c0218ba3bdc349000e1a9c38885f28d031a041f886050da119f633e82608c5b0cb4088862d0d3d1de6122877a8c5b17f431640c7818e0d0407a83590eef1acc31045d58baa1cda380c70104c1180e00386050c051d161ac835d09b20cb22bbc5770e6d17d62fa86a68e830984265867d0d6b1bfc379460f8c1e1ad2380c0070e8a19f211cc2390e4d173e2e787368deb17fc36f86f48af315e439142ef85de0bac3a046c38e021b0a3b9c3f70c451ace38686b283b308f411d823903b2081c13447418e821c9a1e9c3d30e5d192e3b9810e8c8b030c30e463d84c2181434046238ad2043a30ac6e104171c643604157882a048209ec20b0e4d03f61e3872e802b055c38f8015032a1ca400a81570e3e04f407e808f02d212142f387348c1b03d4116858d8cde18722c2c58d0e6512262c2873287cb1b7c322419387ca1caa0b6c71f03261c6a061c7190c95005639880150bd21cca03ac6150c3900563bc816d02ae1c7c07e808f027a1ddc0b4848b0e5a028c39284890e6205fc390818d0e3a01d400a824f044a11142ee873702e217c43918059018517c60df81bb0d6105c614782ab063e1c8c0dd830282db1cc42f287348187030c07a86210c461834307863d0dce04e408b816f000e17c425e40c3818605b400381390be218f438686210dca03d40b884bc8b17032406587270e5e091c2b683d70b1515ae2a3856b07721cba3bec1c9045117de2fb80068ef715b42c3477581ea1d863b083188d630c0c18f82ad0b3216e42df430386060c2413444df845a137c114468786be0d6427783488acf001c0a687750bed15862b0856709a5191e3028646850304640bd828102710b7e34382de8bf31b0438c86b08be3116c1fd85ef0bee17c42fc86290c86053412e81108ef3055c38f871b03221dde39485ed0e611d962b2876482531c9409487228eeb1c2432143e787ce1caa33bc67704c11dce31686c78e8a001a2b4c3f10c521c3c36345638ad2158c269406d80da1c8a36dc7110db51dc607a876f8dce1db638086228ec31d84311476b8c261a623b4c049039204e432fc1e70c7f18fc380865e8ecf17c436383f08ecb157c269466f8e3219ba3b1c72f0ad61cca3b0c7010d2d1d7e386863c8cc7184c331475d8ba21cda0dec33306e504a60de8224824f049c094835e8eb711fc1fa4759896215f42e9475385a61d4c0dc86770e1e19323abc2e506311d5619383230e8f001c3a383f08ea70b4416482608ea307fc067822c8e9f09342c6457984aa16322b9c5730af2134a1a8c37306e20cc419984d306a2003a20fc3dd089e0dcc1b884c7065e107c1fa430d861a1c9a35fc7170d7d16262c487328e9b1bd4265474b83f208b226fc4f503a9136e26d84df04391d2600386010bfd1d1e36687458dfe17ea156c2ad056209a23a1c7170c911d062b68736889f112422783f48313062438d473f881a09f42cc41f1855207c4036871c83bb1c8c0ee87268e7b0f3c19983c5070e003a0f8c28f054e07c4391473b8e461c940df8224877f0ebc1df83ac8e730f141e680890711) (q (ReplayFast.packedGroup 6 0xd8413b8427007e077a394c5df0e521c9a2c8c5910b611ca618a85848e4f170c2be871c8e4b0334079472387ae1612390c5470af51c7e2b685ed07d11c76366857a8e3706ec112427783de09dc0f9470b8106087a37ec1bb03e91bc61f385848db7130c2c4467988ca170a32dc4cb0dfa1c2437845d3898215ea2b1c39b0646158a2bac7110cf209822b1c39b07320c943c7440d82aa122213ec27d081a044a2b0c72f0aea1c9a228c4510e51112e38e844b0e610f1e39787350ba61cda0f0c1e10cb50e3639985630e4d019639580650e450e2639783c70e55055639785610e6503ae0aa80eb071a1eb21aac6db0e610496397838d071101c609280eb06aa01c2366c7370eca1cca2e8c7370e62174439046b18e4e1ca43d787248be31ccc391874f0e49173639987250e461cbc3c2873080c71cac031871c855f1c74157872880c31c74030872288fb1cb423e873083b31c9439381d90e450bbe17787328b971ccc39387370ef21c8a034c72d00d21cd22e4c7290e6e1cd439185f10e4905c6394873702e21c920dec72d037a1caa181c72906061cda2b5c7370ad61cca2dcc7350e521cdc35887228b171ca439b87330b161caa2bbc5770e5d159639985650e6d15c639785710e6d157e39b855f0e6516de2e587368b47173439b45978e6a16dc39b45958b921cda2c9c5a30e6d160e2c987348afb165439a4235846a1c9a0b5c5970e69054e0b58152869b1cac1a6872e8af31cbc393857d0e6d15be39b85b90e690c4e39b83130e410ad638e8729056a1c8a0dfc725037e1c8a0e0c1c10e450dae1b5872a83db07b439141ef83de1c8a0f5c1eb0e4506ee39181bb0e4907ce0f9872285631c8c1588728855b1c8c15687288adb1ccc2bc871a87530ea439643ad875a1cb21e0c3c10e5d0efe39783bf0e59037639380dd0e5d037e39380df0e41038639780e10e41036e39080db0e5d12c6398873709621cba1a5c72f06961caa1c2c72f070a1cb21e1c3c30e5d0d3e395834f0e5d13163b1873689871cbc399856f0e4d038e397872701c61c82260c7370e4e15b439942518e4a1c6c128873284971c94394824b0e45090639282410e4d09163938733048a1c8a12ac7330e46095438d42498e4e1ccc124871a849b1c94399824d0e450eae1d5872c874f0e9c396441f8e5a1cc420f872a88a71cac229873086cb0d94395444d8e3a113439544498e621124395444f8e56113c398436386c61caa05ac71f0e5a02d439240ab8e4a02ac38f40f981f21c6a056c72d015a1c7a25dc5830e650f56398872f07aa1caa1e7c72d0e560f3c39743dd8e5a1cc41ee872a83271cc40c9873287af1ccc39583d70e5d0f4e39983d30e590f66399873107b21cba1f4c7330e620fa438d43e78e660f9c38d43db8e661c6c1ed872e82ff1ca4390817f0e3d061e390871b030e1ca20c1c7290e42060c38e41858e421c740c2873083031c8438f81810e6111562608730832b1c7c39481950e61063638f871d031a1ca20c8c71f0e36064439441978e361c740cb872883371c74394819b0e61062639881890e410ec62628730831f1c7c38e818f0e61066639881990e3905b60b6873081f703ec38d431589861cc2109c355024a115205ec21302aa03ac1c680bc817305541c680eb017102ee0aa8213071a03ac05d41a382aa12ec0b580eb062a068a0d2c12509760c54075816b034906860aa84bb024a05ac07581a086a70ec41a945738e6e15cc39343c987921cba11bc2370e4d0d4639583510e5917161c687390e5d16ee2e285ba84671cdc393872f0eb21cc20a8c15502a105a60b4871e841f083c392413d827a1c92113c2330e4d082639282090e4d083610687248423089c10845bf8b7e1cd20edc72703b61c8a0efc22703bd081e39382070e490c2639483090e6d0bfe39382ff0e510c1639483050e4d0c7618e872886370c6c39443118e6e0c44390430f8e521c841878736861b1ca4186873686171ca4390830b0e4d0c1e39483070e410c0639483010e41067e0aa8315024a03ac0cf43c5878a1cba1e6c3cd0e5d0cc639683310e551926396872f0e7a1caa19ac3350e590d861b0872a865f1cb4197872a86671cb4199872a86cf0d9c39541f583ea1c8a1b7c36f0e550db61b6872a86e70dcc395437186e21caa1b4c3690e5507c639581f10e45087e10f87248447088c39245c38b861cd22e0c5c10e6908861108724863f0c7c39443eb897603ac1c6835507620faa036c06d0e5501be0f0812501d601ba0e1c1e103850e761ce872c873f0e7c396438b87620e2a1c3c72d070e1cba05bc155042603ac05b40e7876203ac0b580e681cb089c0b580eb01c903a611383b101d603a20bec17d0e410f2e1e5872e86730e3419c4113824a044a19bc355066d08f63938725047a1c8a127c7250e52093c399423f8e4a1ca411f872681671c94059872c84b3089c18a81e101d6084c12c40b18e5a02c438f43d18e5a1cc41e8872e815f1cb4057872487bf1ccc39583df0e590f86396873307c21cc21f1c7330e360f8c39643a187421cb2245c48b0e3d0e961d2872c88ff1cc423f8734890b1c7c39a84850e61161e39a875b0e61121e39684870e690e8e1d1872c82cf059c38f44818e5a1cc42408734891b05541c684bb0919120e396871f09061cc2256c72f095a1cc2257c737095e) (ReplayFast.packedGroup 6 0x12f423283c28e23123c24a8491063e0a3c1e082b1055a04ec09c8487056e15bc08185b90f1614bc26a854705821d34142871887930f8c2c283d302fe032c22085dd0792017400cc0f50c421d7c05586b3003206321e4c5e509160f22316c05b0bde18843af80ab0d660062180c46906ba0d7c19e86ad0ece18f434e871106010f261e487270605006628c82ab06be04ec0f4811307fa00640d4862c8e671bac03586008e5b1b2415744b5896a0fd238fc4c30e651c660fe822a81bf076c06f823a8e2f001c32a471189ba0cb2387c33d0d691c3609181d70e1318ac31b40a5814a1b6a36fc1c702061b7a37fc10308e2059237dc22103ee08b237cc13f02f11bde07f805502751bbe15186ed820204ea36fc32d024618ec35146d985d605e40bd8143027e050435b865704061df411481c707191b5e19886cc87c70f8c2c244af86420cd41af8429095d1b5634286688da70cbc22784af87ea12bc263423580b6111c3694037806e08d2369c51306bd1b462a7854b0e991b2e2e185c1063e165c181857d09a51b262b785c08d770c3418f46ad88e211a41f846ab879e0cc41d345778012003405b45718aee15c426946a182f205ec09f814102321c02324c3d10d4211de22784c68793122c1e1c31f078317042b782ac80770f3c1e283cd070e019401d439f813203fc076847702c900f61e1803d073e0f141a5847d07560e9c03f80238046003a1cfc03d0782113c324836a807b00f41cf43c3895a0f0c1e446a9865e0e9a1cfc44f06e106f61cf834f06960f24042800f089e06f21e4c47d0e5a0e9a1cfc3c9073e1c7a352c6a1079a0f2c1a7834b070e003c23e8333075d1a86256847d07ea0cbc1d74501815e02cc007403b87820f0c01d864906d900ee01d834f0a020cc41b64501870a134c1b8836d0a020cbc347c41d07e9076638d81d88b93092c2e44037847e00da133c24304cd1a2e347868a8c631a3c31846538d1e194a335c68f0cd518ee347863a8a5f1b7c29746858dbe1aea341c6df0d5919ee36f86a08c731b7c31c46678dfe1aaa327c6ff0c9d195e37f86668c571bfc32b461b8e121e02268c70909a1098638482608bef1c242fb46198e121aa2303c7110c0d0e8e38883a2800f1c4400346178e2218aa2fec70f0bf9182e38786a48be71c342f943618e1a0d82019c70d0065098e386826284eb1c5c13a407d8e2e01f200ec7170039106638c841884cb1c6413245278df6149a271c6f909c5132e37b84ca8c0f1bbc26545fd8dda132a231c6d908c5106636b841887ff1b541ff45f38da60ffa1f8c6d107e1134636583f087471b241f842758d0609d21b0c68504e9098633d826080fb186c03e42658c3201f2019c61700650076303801c84c7182c00e40078be6001a0b3c24d0e3606ec10f808304ca08442688263007e16142ca85c107460ab407d81670172002407581df03d505c61548170818f011c063423d8aba17f20eec23d03b907c615381f0860b11041b0426784ce0c12213c241084d19e623d86788e9f03243c9473f85e21d42097c26d0ea5004e09780128e7b09142c24739849e1612304c0170c111cde18582388e6b037c007444d889a0da2058c0ad01611cce18580e30475036e06d800e8e6300141a4472f838e079a396c32f07e91cae34c87a102711ca601a80e5001601ba180c2cb0601047608e817a8e3f113c1b546db81fe0592367c34106b91ac609c813b0232045c08080ff0e0117ee15586990bf51a7e1c081210d7218d638486348d3708dc04380e68cff1dbc07945f589960d1c2fa86ee8cef072c0e387408cbb1bfc34f462f85f20aca2f7c05901ed176636f843b0a5f1b3c1f844fd89620f3227dc29709b3046409c43a183720e8431741dd855a0774358411389c2044a23bc7430c3d102e1ec86da86cb016407641ed83da08b2183c3fd00320442180c1f904350b0633f826084fb028c07b42798526079a113c70f0ced083e38785ee841b032407941ed845e07f41b241c386020c1c134416987320e6c3c781ad022713640f440b5893a0bec064817881571c3432e408b86e20dcc27e84e909a500961ef8584804317b423280250b86022c10f8221004207840f6408b88ca00942e085c301561654005808303c20892012c46508e611dc05a8221044a02ac012808b0422133c29783ad004e09e2045c00b011a022c1d583ad02d20f7c274840b066d009613282c1041e08340b4818d004a044c0e18335075e0eb41c583d283db02ac2bd821f037e177436640b588e611dc05a40ab8af602ac2398477016a08940df85d90d9902ae23285850b8617042ca800b01060234055822508ea06fc27d40ab8b2a022c055816904fa063201bc13d03b6081c11382ad03da06ec0df8269006e134a336c2ad063d192e186823a8c4f1cfc0b445958a5a0b0c10844278156109a033c03500cd13ee1d683df0813102419b4305855a0c1418f44eb815e109e1048220825302cc09441e189ce078213cc1c304f205a40a9817e871b1e6c090428d8e760e3201bc4fb03e600dc146440581960ee2009c01307ee192a1d0c6df0ca10d9e38b866c86cb07ec33a4361888e0662058c0b1001d09de34d862701e50706220844500d900fe39485df0b0a1c7c13185cb0af6131436685650e4e15f40e084eb0b7e0e8420285b70b2a0fac1fa836506ce))) (q (q (ReplayFast.packedGroup 6 0xb6c29b846d0d6901a61278253048e06540c5819b00ba15740668451094e0bec22382ab0d821834310807b03f21d7c358401f80d20f840478025003e0db4240848909821314366855f066a0ef407c80cd01e6188435981bd015a02d405781d2815b01a41f0801f06da120424484c5015a074e25d85c2816b1304262802501f2033404780f30eda1a5c31086b30c3a19bc36684d50a8e15dc16980e9016a0bbc116822f063207ec0fc81fd0b5e0a74148863d0582132c0e987a500a61d2205ac02500d20f8407c808f01e618843af81850966111c02d82a9098e04e43ba8213022a0b8420e817d0ba2020405a41bd804a01a41f0848101f2094c28c805d095e06f21dec01f00d20f841b684890abe1b34262848107790db601280f906da007c03483e10c5a1224034808f004a130436684d50bce033407986210d661d7c30f83670e86093c12981950316066c28c805d05560b6c2368699088e0d7c09d85370f4a0ff435a436d80d20f84244802501f201a41f0801f0c5a15943668331004a179c129819b0d420db200fc02501f2177c00f43bd866206f21c0c429098d007e03483e10912151c0478025049e094c123801f019a026c02e80f10c3a1884061866f0ebe08f40ca818b0336129c17d81790556111c35880790c19026e066819b03160ecc15584a705f603b430e8621018619bc105875f01561ec40bc822d047a0be41178699022e01e40fe81cb061e07a4287861b0bea1ae41de84610701007e012824704a6093c03483e10912151c0478155033613541558059003e111c0ca809b0315007e03483e109120554224801e8d43093c2bb81948893055403483e1069e0cc4227836886e706a415081e886db1a941b9844906d9030606280b181821b1a00fc0b10a020cc424a8067003e02dc1c386ab08fa12b41c44069804a03e401280690bda091a34fc4c1091112ee01284bb0d9a1394376462d898a0f4c24440698bda01a2238c17b022e1a82226c4c508370f7c2444069811e0094127825300d2106c221862d00d2106c047802504a6093c36e80cd06ca1db437386210d6602ac3af861f06ce0164180c44305fe1464155835f06ba04ec37b81e702260cf4081832d038e0c0434e84bd09221d9a20dc6dd0bca0f7c20d848b015a177437686d70911106e034802504a6093c36e85770d4a17741a9c3df09121b342b2833106da0dcc20d835280d317940128253049e1b74034818d019a023c02e80f10eda1b9c30e80c30c4205de0c1849b0d6602ac220851906ba12f419e834108ca11c423486ad0b86163c0bb838d06c30a54397417782f605dc17b82bd027e05640ad863d061e0a841b040b5858a0542034c18d0dba03342f2802504a6093c04780f30c3a030c337820b0306126c05a83df0912151c366856b07760cc41ba833b074e113403440b5893603342ae82fb016a101417c83bb0f6208b40a1813f082e00bc0fe869e8dbb0f4c36e470986760f1237dc4c509111bb624483a70abe0e2a03fc07f01c91b7624485dd098903a603f80e88d7b18ac0eb46a5803e01ba344c68905811a8e2ac874c8a6f07f429b821a8d1307ec3a446718a0e1bca012c02507c216120f7c1bf03dd191e2ae86fa88bf117c0b144eb800e07fc2ba44e186620da219ac33507c512660f781f50512077a04dc0c905f603b404d861d0ebe19bc37b81ec892b113c1b9444988920d4a243c71703a90f8e1d781bd874e02141c5403d807a06f435243c9895a0fd21d9c059033500de26886dc804b00dc012431383d2079c0d686748623089c314810e861f06ac0d48700813719c431081ed013603b217fc29f0dd9076e32386bc806f17b401b412986220c4c134403787c600dc02d805d056a01041e4830f0252099c18f84eb001e0bfc0ed8269037607aa187c3e3006e016c02e83c90bca0ad40b3831f0bba0c0a01bc3e30b0a0f4c01b80cb08820f2424d87710bba12f401085d284631c841dd41d98e12048206fc71703ad00de2f2858507920f4c01b808f0442089438c81a703060f8c06680df0a320aac07a81c383d202ac31040df82ce06fc0e1831f055a0b0c2e085bf090e166201bc183079211041f180df061605fc18f828f006e146407b86210ebe02ac35986ef02761bdc0f4835f0206138419681b90ca61a8a01bc4eb006e04a439a40df8bca060c1e4858507a611041f18021019a03bc30f861d0c421db43a1866f0ebe1acc37384bd09321254248830f02fe0c7c377828f027604e437b810309a21d9c1f886890d3a1d141a083b30c061e7412f8283050a0b74118807902c500de18581d90a02076c01b80de8dbf06fc38e428d851e0c7a0ecc28d03b10f262f683c88d971ddc07a43c987c60f2436f81a10d961c662ee85d28d971b7c1f1858507a6126c1e4809f08821774106876d0bca1b9c25e84650e5a1b2c266c4cd0e391b7e1f183c9013e16141e984410dbe060c02d87190a3203dc15586210ebe02ac359813b02721bdc0f481e70f4a0d7c1ae8103035a00c4142872783ae0cb433d86588e331b7c388c5dd0b951b7e1f183c9013e16141e98441019a03cc310875f01561acc0c1805b0e221464155835f06ba04ec0f381390dee044c19e83410dbd1c461f1858507a60f24220809f019a03cc3b686e70bca060c2ee830f0c421acc02d87a50ebe1bbc30e866f0e22) (ReplayFast.packedGroup 6 0x10020f2c1a1014a0064050847503ca0a541508253048e095c30f86210eda1d0c05586b30dce12f41e984930a3201a4191856905a90a8615082f7898a15ea16ac32300ba02840f481e70c1207243cf816085430a54052801907d6161214ac0a50032028423a82950b0a0f5c24d873309790a560528019014211d412b876d0dce12f4135c49b032d07960d080a50032028423a81e5097a124c24b849b05aa094c12b861f0c421d0c359819700320284150829500d20c8c19383f104d618f40a0816085ab006423a81e5052f12f41d9857a84d709ac31141e5814a006405086eb00d6079412bc20d048d0796375806b014a0064050820d051e1aea0d0c1a10149065e262819187ae12220b8c25309361c8a052c5dd014904b62df85c1080e123207dc5bf0b8209ec27382d481ab0b841ef830c814b095c2bd81970d9a135409683db098203642a382570de2110407d80a50032079437586e70dca1904361860f01aa0ee43ca837b06f211bc19184cb0c06041c02a85f30b4e04ea096c2570b0903ee12b80fa814b02940cb40fb89360ecc1ed8588814b17942ee8257014a0d1424d8445025a1bc40c885050b7e17042c78465097a1b9c372860f0c4a1e942d8805f02e203ec2b6419184ae0d14378833f088a08542838721032103ee07d82248323126c0c8412d84ae0d1424d84450b3613cc09640a5888a095c1a2849b014a166c279859d025b13dc276812d042a06462c2857b07ce130402f80d90bf104b624d85c108ca12f437386c30776036418684c10b9d02962ee80a504ae0d1424d8019088a15b40c883e708ea02a428284bd0dc61b9c37287430c1e035431287a500aa08542df858f0b6204b415182970f56058210ac56f055a0c7c2d1857a814b095c1a2849b0032111405281e5897a11d40c840a584ae0d142ee86eb0cc6184c2bd82ab0a0e00642a384c101b2072c11581e5045e064410a82f701490d161ed8584814b02a423a8445093612f437186e10e861bfc052816302ca05040a181010c7a1eac1f88117068a167c20c44258a8214d426540d58d860352200c2cb02c508c60b1840102c903561a080d50461108606480f4881b07dc10f440184d61eaa1fdc1f90d110f8615f80790e010f7e06c817887a7125c21584bc8767127424d84c4873f115c1fc83f086db1b342e1858307e90d5e2e783bd0b490d4e1868243063d0c1609c8787050a00b43c842ef88420d4a12ac2ab04a90b56203859884b3010c027874884ab016422280f7038704e43af8620818b0aac02c80c503cd06fe0df821e818f17a40c540c58cc21ba407b40b1896211da04cc0c5014609f416380f300a602c433e40698a3201741af402580a206ac0e180f0803f026436d401980320f8400f802500d2095c128824904aa0a9c12c8519018e0c140cc805f075e0c840c4816d05d60b4c2d4831884b301a400c816d004a01a412b801907c2031c12882d304aa0a9c124801f07560ebc1ba818905d60c64348820b0da6031c1b6802500d2092406c855d0f4d031e012806907a6095a04ac095027e058a034c01907c2009403483df05de0e7c0638259048a0934066840d080206040c782eb0552016c3ba82d50912170c27286cc84b3031c1cf801907c20bbc1ef801f0a3201741d783210302063c06583b2818f0bbc1cf801907c201a41ef801f004a0964122824d019a0b4c04f80f30c3e1874310876d0e86030c3af86b30d2e0ebc190842505d6067c18c85ad0b5e0a7414880c706be0d5c029833d0f5605e40b1815f093e0fec3114425819a0614154805b088e1dd41ac80c70dde04e417382e3067a1e5a12cc2ef073e00641f0806907be007c012851900ba096412083af019a0eac19080f506ea187431080c30cde082c359835f0852111c217843b098e061424784050aae1b6212cc02500d200641f085df04b21a7a20dc1d5029a0f9432c440d8bbe01a2200c01907c20f7c00f83ae873f01a41ef85df073d0bbe1ef80690bce0bba1efc06907a700642f3848086a710940be40e18a8e122206dc0e101b5026e09186390ca101a600c83e1003e0094129824706a601a40cd8059013603341d78321073e14641d9c4470d960d7a1cfc01907c2007c36983ae813700641f0801f004a131425884c7063a0ebc2ea84010d1d01a600c819500320094123839f04a6093c04f8069013e157404d439f86a6175c177436d8032007c3244353804a091c1298019049e1194240848308fa103c1a980cd013e0b6c0c583b3033603b41cf861f0c421d0c1b3875f02c605942368537027e040c2fd86b70a1e19c21a9c62d0032175c2404019804a00642f68256860303fc3634177892211a425e406f85ce071c11740198bda01bc22085dd0c5a00941278253048e017406680190bba17943168025048e0334037825300ba093c04f80f50c3e1874310876d06ce030c3af80ab0d661b9c180817680df177403784c1083501be2f6802504ae0db406685e5004a095c1b682530bba093c1ef801f0912151c366855f06620ebc1d4848b06ea0e2c04f800b001a0d4c03780410306126c36043bd8f1610842e7436d8bba113206bc0d7039208ba19ac20b06760eea177c3d3003e0ebc2e184e50819031602380c501e9074e0d681e8837b1a143a640f983d2079c0e4830e816b0cf4218835c815b0504178817880f7)) (q (ReplayFast.packedGroup 6 0x3d430e820b0cde030c17d84a70aba1ec41dd822f005e0cfc0ea833d03b10fbe1ec858485370a6c167831882931a0c0a483ed8a5e10f408741498292116c2308749064e0e520f2c5db03ca17741d6c3d90bbe0f7a194c14904c908760ba82bf0759069627884f906b5053615f84610a4a06940a641e58bb6006402880c901ea1874105866f01860bec253855d0f6210141dd81790c1a08bc1bd837706820cfc15f82850835070600c802701de187410583bb067a0d0409f8755067e10141bc86210d661d7c08c84470f321bbc3a041b58e9219a20c8c19307bd014606482fb0382009c079861d01860e2c105866f0c3e1afc0b885db00320ca40bc817b015a04fc02881910aba10141dd822d045e0de4017841707d901460e080c9004e03cc30e80c305f6176c0b8861f0d7e19bc1c5832902f204fc056817b04160d9c00c80510aba10141dd822f06f200bc20b84f9050a17d41a385430d4e001c2ba81b505b20872028c1c10192009c079861d01860bec2ed81710c3e1afc337838b065205e409f80ad02f60d9c3a18621032600642ef83df0912079417c8155045a08bc26a81fd005a072c0f684cb061e014431e810905b2059413183910c5d0ca625381910bbe129c252819300320bec1ef848903ca0554116822f09aa07ec0fe81cb0cea1d34342852f070611e4194839487db13e410183470d0619a20b8c5db02e107062ed817103810f7e12985848323064439143ad82ea0eb40bd43db8ce61ba407943d78902170a1e9c32b07290ece3c3835d0c0e1a9c1a443ad894205321c5c143094205e2085c10b08f2058203cc52504061b541c1407780ee01e432280f281bf0d0419f80de86db040c3d4402781420cdc013403d87ba00f21a2c2e505d219f219bc5eb00310cd608b817a856b128c19e85f8813f0ab41a940278142023c04f82b5004d088e32a81d4804f09ec2408223004d09ee2f18018811b06e432984ca804f0d14046802682d708a411785230405023624085c30b820b0c134827b02d615f4112823f0b2a002c04683ab075a0cdc1ee42238b8617040138595001602341d583ad07ba13942044027890217042e182210446092c0f0800b004e0eb41d7852b06690d1611f8221027a082411f8481044a170c13381e1004e0eb41d7833587160f4216ec2c905a20b0216ac51f04050aee27c80310ef50ad605082af8bd2006214bc4c104821622000c16302ea057c23c838d0002188a13bc4a3024109ae29985490b01095e19f870e8323093c0c885df0989076e35b865d065507062ef8194834b076c1c141a1834a004a0c6c4e70c4d05c62f08012809b013436740a585820c3c3a480a70439004e00980a50192032c2618021848e15ea009c013048e1c62009c0a50032004c051824f004206840b8844300b610843b686e7052d05c60d080a50032004c051808f049e089401085dd0e46126c22284bd0dd601ac36f810580b21082009c013014a00640b8810507de11bc0e084350646095c02d818c84af03bc30f86210eda1afc35986e7072a0e6c1ac835f097a147426b84ef09361d3434286830e620e0a0e0c01902e2041423780a5034210e40e085dd04d505c62ee849704ae05c433f80a484af103c052801908ca11cc0d085c10b861b241b680f30b2e18841fa875f0b0605ac269830304d2164c2ea84b9032e016c34c828f0556094c18f41058bba029400c825703420abc082805900b6010c02782530b0a0f5c2bd82b50d6e1b1c1bd856b04ee1b1215ac01908ce0ddc25e86150ad5041615781a104ae029400c80ef0c3e1874310876d06ce030c337875f0dce0a0425e846700421adc1f8862b020a18f417881f902f205ec11682290576051c08b84f503aa085c0d586c6820b0a8c09d826f020a09c410b81fb0e550abe0d082570bba004c052849309360ecc35b83f1055e094c2bd42af8c62199c02c84210c421d7c05586b3055e0aac09d8139060e045c3438196855f0a7c09d827103d214640cb42a18526136212bc013088a0632010c24f004107d603c821683cb151c2ae8190838312f4375806b04190686009818c82e310b425e410f87da0c8c34340d5864e0d7a009c5dd0342029400c80a103ca10a40098253056a161422081c107ae05c42c581f50b9615ec38e84e9041a151c1b783350c3901161a4832506b5009631d81210c7a05040ba401383ca029400c80a108ea11042168437002616141eb849b0196174c07985e50c3e187403580c3041602b416a8743004a02940f28441002616141eb80cb093610dc0d08019014211d407985e50c3a188406180ab0b5616bc02282b702820abc06a831e808b1a2c08781e9008a0144301813f02c6058413782dc821f1a2c318860902ca09b416e4025814a079422080130b0a0f5c065849b086e10b40d08019014211d407985e50c3e1874310806b0e861afc10580ab052a16ac2d7802504ae043c022837303ce073431e425781421c541f8814306ee101423183990a3616ca009c1e5086e10b40d080a50032028423a824f048e095c064861f0c3a18843a180ab0b560a840228051021e0fc40a1816302c20b6400981fb06fa0992087c6310c0604fc0b1816105b2043a16ac71507e2050c1bb840508c6155c2d942a1852a032421b842d06c20dcc31e82c107e21dfc0a181610b5e009408742958282) (ReplayFast.packedGroup 6 0x132a00bc1e703d2072c1388017011900de01b84a8806b00d401c80fc8257045c3b44045865e0e7402241278bda004a090c46706ee0e6208fc3790aae0ee208ec32304ad043e02d827d0eee0d72086c26b04ad04260d481088217071c149865f0541042614f82ff0c7e07a207cc4b1098d03c6009802e813b116423081608127086410d826d036d01e60cd80778bd2004a03ac2050cd6132a006c009001a02e2028c3d506960dc2022c38907e900ce1cb839907f20caa017c2470326161200ec1ab064e098a00ac0c90bb60144017805d01ea05c430e866f002a01d41ec8033003a038417c403387b20384179401d8bb60144017805d02e201d41ec80c905f6005400e81fb01c2183200ec5db00a200bc02e817100ea0f642ef801901920bec00a80a301ea1884359875f0c3a19bc061861f0d7e1d0c022848f094a128400e81c100f20e54232819b098e10a40ca82ff00660b0200ec0450942129424785db00a200bc02e817100ea0f642ef801901920bec00a80a301ea188435980ab0c3a19bc30f837500ee01e400e85090912151c30681fd037a0e0a00ec01d01f101e6193832303da14bc0b7401d86b60d7c19d83c50a8e066c11781ed0262078c00e407780321354288832502aa1c241ad40458bb605c403a83d901c20bec0648051005e01742ed801901ea1874061817b02f201d400a80a30c421acc337861f0d7e1d0c306822f03fa07240e5830f00f207040f6874d008a00cc03b40798d7e1d0c230814d070600cc35c82c10e9a17dc1928109003901d62ed801901920bec028802f002a129c03a407782e2063a00ac07700a200bc02e85db0032032407a876d0d2e1884359861d0cde030c30f86bf0e8605c417d8015031e009c1c580330cd2027403c80050efa0724049816b04ba0ae415f8000813b063c1ec82fb094a05ec056811f058203c4085873880f30bec00c818f006619a41c583d900f2024c04e8141058203c40cd810b85320c62078c2d1033502760ba8121071a18cc08580068127097c0e3816a80f30bec019838b000604fc0bc8175091e01e404983a3071a1a9c17c86870aaa1564192874c81270c8c23c810f06be0e5435385090a220dfc30340798852131c0cd846502c60584168877280670e2c341803300f20a6c297813f08f2043c1fb816080f312940bc817b027e104420b85fe80670e2c002829b094a047200ac07700a200bc02e85db0032032407a86210d661d7c30e866f01860bec00a84a50942024c01983e502b214bc3be8117087a087408181348067024c00a84a1094a123c2ed8051005e01740b8807707b2006406480f50c421acc055861d0cde030c30f86bf05f601e4306822f0392072c3aa80330a3e14941c9839708ca027426382bb08520d62019c6690e9a080c019851103660afc1af81e9025605d2049c0150942129403b8051005e01742ed8019019203d431086b30156187433782fb000a056403c860d045e1cfc10081cb0e9a144404982f90581024e14f81b103d101e62ed8051005e017400c80c901ea188435985550ab214a43a6401580ee0144017805d0bb6006406480f50c421acc055861d0186187c35f82fb02f205ec08c8117023600542aa8559008a00cc049814702920b043a6829f03621e0a022c11b022e1acc02e809d064e05243a685110366049c13140338e92180c3a686af0a22011200ac2fb01920144017805d0bb6006407a861d018605ec08d8117023205e403b86210d661d7c30f86bf0c1a00cc15f807901e2116c00a8149073219a416a401580ba027400a83e1053e111c09d40f182f201e415f817b0236045c0ac87550cd2080c28f8397004e02742b34079857e118403c407780a200bc02e85db0032032407a861d041619bc061862105f6129c2ae87b101ae10141dd81790c1a00cc17c837706f20cf415f87550406199431a84d104c217dc0908107035e027413140758aba017405180f10d8201d430f861d0c4201ac1bd837706f20d0419e833f06ce1afc337820b0eaa08f417c830f00ee14442a1862f0ac6138c232858f0b7a170a03bc1ed0f2a132c131810d0c7900ce064807701260f6c116402f82e20144017805b080100be2ed801900a20bec06481e5004e05c407a861f0c3a18843a180c30cde1acc1c5802f04be09740a080ad02ea1294253803300020b240cd40338282006408b815900661adc33381d1088e1a1a0e8c3250eaa1cfc0b7c5550d4500ce23c810302c100be06482fb03ca176c00c805101ea1874061838b0c421acc337861f0d7e05c401381d9005e101c20484a5006605d408b81190582056634183ec8067129424783d90ebe006417d813f02de0a6c160815907020c943cf81d1006608bc1a185550e990e0600c83ad073505662328159070204d2204c17902f604fc08c811b05360b02203c17108010eb600c83950a3a0eb2200c5df03350eb61ec837507061ae41d681d1045e00cc2a38708875b134430c86b308761a1a14dc6850a5e11e4191839b072a14741c141c1864a150c1cb402f81920bec0f285db00a203d430e80c3071619bc253855d0f6205e411781c1050a00ba0ecc0c905f607942ed805101ea1874061838b04b60764253855d0f6200bc0e0817883b30bec2ed8171019203d43b686970b9a076414d825307dd07662ed817104b60eb4017c0510192)))) (q (q (q (ReplayFast.packedGroup 6 0x61406dc2a9022500e600c80a30e4a1db434b86210d661874337861f06ce0b4c0668319053a16bc2d6829101b6011c02983fb045a08a410d85570ab607542a1803881b700643d2835f06ba0c941938323067a0d043c783fb01f204c42ab807d028a036a050c0190336019c1268181014203f409ec4cd0215044e00c86210ebe1874105861f0e860284066805b088e1bbc09a81390c7a15d4319811307e2048c1bb846b0682117c1da41138032111c31086b30f4a187410580b5082a143408f84ca82171cec110822509a614b407d40fd8e4a187433780cd05da191a07cc22d045e13ac11140db80320c9419186b480cf019c06380b78316090c00c857b09860fac39e40b38e9a17f431c87050246096c143859080cf019c2f5824480cf17ac2bd85df0981011600c805b04f900d6020814900c9006614c803500320abc1ee827b090217042cb81bd07c500f6186869b0c9500d61578337006a09ec0c580db008900ee00a818a806b00f4157827b09020cdc01a807901fa0a4c00c803b0ac202dc2bb86a5083d00ee01e82af066e00d403c80fd0526006401d827b055e120400c8648808b0abc240801907ba11da01ec2af04f6120419b803500320f7411f83d70166170409e8207089e16ec07c403b8aee1a9401e403580320abc2278019055e0f7401a810b08fa12b41a583890076019c02284e10ae1019e00c82af07ba0e94033410b806a006415783dd02161aa41e4410b80320abc1ee84c6820b050409f81b481eb0b241688574817f02fc37c40db855e03f400a84b0816f006415783dd06620eba057c15105dd02b6056863c8057199c37983470a3e00ac01880f50b1a08aa022c019079e03f413183a9065e0ccc1988561002a12d406d8044806b00641e78385070e01941a840198032084c19b8079006a0a7c15780af016e06742a980d9088e144c02d8421056a187431086e90cde1d7c35986250e06080c3d2878d04d614f426586070e0e13ec31e85a1054604ec13985b0816f0cdc03c84470032144c13d82af090200d414f821301fa0f4402d80c9032a108430e86210dd219bc3af86b30e061bbc11a835d0642041410185810a7a14cc1d383af070e02dc00884fb0c7a132c1a184f90225041600c833700f203f402d84470a26084c14f84210c421acc1ae833b046a0c84157827b015e065425883d1090200d42a383cd078a0e1c0728577077d02be157829f066e084c00a819c813f0c34119856f013d00d607e8337020a092c03c82130032016c14f85db0192108430e86210dd219bc359870304f600d42f484810782144c22387a5063e1e34170810b04ad00d619b801904260a7c2ed827b020a092c03c805b0842187433780c9055e12041e883d709620f042e084c7063e15bc20182e10b92089410f8501015e07dc1088229070a071401a81ea853f0cdc082801904f617a4240829905370f041a94293866e0abc0ca41e58d6e19f408181e4821700642bf851f02160d7a025c04b0d9d042e26e810a84270cdc149412b8a96153c2654105803217ac082411387f608aa085c65b0a89041607e829300f20aac223805f0032145c109812b020a042c30e86210cde1d7c05586b3027607a411a801b04e2044c1fe832d0d3a19ec10782270da21cfa109c293003201e4155844700be145c10980cb01ea18843af80ab0d660a8409d81e903ce08d43d2804d0036044c1fe872684270abc14c830d04f6120403c83d10af212c42ea84c7083a084c20183d68533176c00c4293818e00620bcc14105ea05e213cc1c704f10a2e18683bc84c70f3c1d540ed8a7614fc0dc40bb860e0ff42b44049839201240f340518bc601e42a98551018e17a40ce8059004e032407686210d6602ac3af84b100a212041e884c7089e10a42a983d100b21544258854b0a8e145c1af835d06760f1427e838701ca00a415581130175014606385530bd2067401380790a96014428b826280a3031c2f4819d00f2113c2a983d50aa212c42a381c10696014439484fc84c7016406480ed0c421acc3af844705561a64062817102560eca12ec2cd0282058a0e0c5870381053e25183b8814f0d041ad401d814e007206ac7430d7e058c1ca8461029d015602a80d484af154c116423d8aea1a3417e4239844e0b7a10ec3a10221086637985fd0d6e1a7422e83d281670884059821e813b19ec297809d0655076e2a685490e99048609081db0735027607f809c840b0a2c27f81de84070bc43a5418386ee127c1dc406780ce0daa03cc079030507960a0815e810f08ec043823683c709b40b2401b80a6006c1af41e18cce0d220ecc0e309861cda0e8c37706f61d1a096c12d003102ce05981e0836b06d410241c187aa131a0a3c1cb0a0e079a068c53906f20e6205ec7950946127c29740bb8a32051a04cc1610206058c1378680801702ec00580bc812f034404b4057859e026200ec057003906f61ee86d282b311e40ac41b3804e18020d8c2470e3d06a633c8018833717941aa4191802606420a9c2c502a505c6192851106bd04761048238812f025c1bd83b9076e0e5424f811c82df0bac06c817a82b30c8c21e810307fd055616c810102c9053631e867d07e202741be8300829301cc358414780be0aac34c83b303cd04d621e8103027504c61fd8487045103f61578337033902360eb80398c0a) (ReplayFast.packedGroup 6 0x1db4337869706320b4416480650a8e1b34037822f045a135431e81cb0cee147c033400983261314258819f08a607041f9834b09fa0f140a08089099e018c072836b001203f2011c18b003e003c00b81930e7201e402c82ab0066009c064858506ca187431086e90cde082c3af80ab0d32051c01184890a8e1b34101818309aa00bc297829f0e261d342da81eb03fa149a017c103087e04ea011c4c5063a021200bc07900b20aac013851500a203dc062861f0c421ba40e481c703961d0c3af80ab0e06160410881b5037a005c379874d027604cc31b843f0866048c297814304c6058200cc163012a03441878105042d003e019800f09820192007c5eb0066007c0138079005e0c3415580590a2a031c07b80c50c3a188437481c504161d7c05587030d3207a401a80cb001e098c14386b70032151c2b9858109aa06f413986f309f20eda00cc079004e016407b86e90e0614bc00c823f034e00f40634019836a06b40ed8580801f007c017851500f20164155802701ee188405581e90c3e1d0c007810103c5003e0198027003e01e40178059018e03dc30f87430d7e18843af86e90e06145415580ab03d20c3401a803b018a08fc01780c7061a00d406581a700f2009c02c80f70dd21c0c30e820b038a008c18a83b1009e151c2b9858109aa06f4112821f0b860034352820909ca003c1b78011067600641db864d0ca2095c2fe81cf0e91013e11f803d807a00341124023847e01e4112821f001a1a941048023092900ee15586990a2a06d414a81ad026205242c081db04ae027421f86b0806b15e404240338bba177c01d85dd0bb6177c017401f809e17b401a804f0066009c0c985df0be2065c16987250c3e01b417582e705c6061425980650d9a135400f846508ed007e1b38743004e05940b1801f020219f4130864f0cba190c0db81f500f901b60cb87250eda1a5c30e866f019a064c18c82a908a601b424485470abe022c11781c503e101f61b3874302ca040408181b70656085c0fc80d480cb064c244404f806606440c585dd0316010e1298215025900d601980350bda064c39e403580660644388818a8067009c2f485eb0bb6024c01a8465006606d4125806507821c9418f861d0cde0302019c0b1006a0a1c1318465012617ac03c85db0bd2009c03285530e4a187c30e86210dd2082c3af87030f1a140c28585ab0b5a02840c586bf0e8603340138033009e010c301813f04ae01f41db814f040217d2019c6ef027604e434c80ff022e04640f281d10cba00ca058c03508ca024c2f585db0bd2009c0ae815b00ca1c9430e866f016206d412580c1078502c639286e90e0618843af861d0416187c06685530bd601e43c685030a1616ac2d680a1027604dc02780430c06095c03e83b9076e080420a85f480cb0f5405840358126176c2f585e9004e00d40da8083049600340c5820d00fe1874032866f01820c7c15682b1078215bc25f847f0b0e115418a875d0b7e16e421184e506d1030612582e1060603040dd840c83670c7c15683c10ade0ef42c340358bd617a40c580930bd601e401380c9041a187c30e86210dd21afc337875f0e060524098832106ea00d43c6826b0456095c281850b0b5616b43a68259027604e407f836c806b17ac03c85db0bd20f540d985470b02140c2d585ad092a010401a86ef027604e412f82f101fe045c07c41b389620f5404283c506060c241a5834d069e0ac40e081df06c60c740f940938bd6176c03a8465053501d62f585db01da031c2f4809f03661ba438186210ebe187c35f83670e8606d4186824300f2009c14a813101a2095c18f81bf051e151c2b9858109aa140c2d585fd00ea1ac4326804f0125021625883d5010906fe1a982ad0ade0a2c2c385c081db099c121830d06a60ab4103856f037e15cc0ee8356810b0f1c227814106960702041c24b0e360894110830301f60b0c336406584960f5425880ed00ca020c04281bf0ae20f2a076c24b01d60c7c156856f0eba1e2c10281ef0ae103ae125830306361bf2038c07101d50066076801881ab035400c42198432006200ec01d0031048609080188307060c00c405580aa00620b8c171003105660ac801883a3074400c40bd817a00620a6c14d003103460688018801b003400c400b8016006204bc0970031047e08f8018806700cc00c410f821e0062052c0a500310ad63d180188003000400c42af884a006213ec27d003105a60b48018817302e400c40eb81d60062151c3eb003104960928018853f1e3c00c42998f120062051c0a300310a4e1c88018850f11e400c427b86460062139c38f003109ae1bb801884c711ac00c425b88ce006212bc37b003108ce192801884570de400c4229864e0062054c0a90031088e23a80188427150c00c42118a7600620f5c539003106f62988018836b14fc00c4149873600620a2c47b003105062e2801882630e6400c41138eaa006207ec339003100e607e85e9003200e412980fd0bba16141f582f681fb00e40c540c1819a095a01cc5ed0071015e00c82c7059e015c2ba867d07f6187432a80c10cde137a050c0cd00cf006430e820b0c3e1afc2658379023e0e5c1cc83b708260e7a01cc5eb00ce00e41ec85cd03020b4c0c2804505da1bea022c04505521d8201cc01900ce0284051818105a61c9401c82e705c6)) (q (ReplayFast.packedGroup 6 0x19bc06180070b9a063c003824d002201e417580c9002a002416b82d10592059c266810b001a00dc01d826904fe0b7407a867d0c7a18e432a8657000a00d4001822902d606940ea400580220bac0648009068200140b7849f09460fc413d843b06b100d603c82eb01921eac01a403b849a1334085856f006603ec3858060806f001c126807905ae004400a84cd021600340b382d105d603240048041008e014c019826904fe0b743d58639006b1d3c13b817480670934266856f01f61262002c005005a05aa00bc01101920054003800900b6111c077861d0c42082c3af86b3002e00ac0ca82a905d60b1c167813b0d3204e408c81170cfa0b0431e80570cce08a402a81070f321a1c28284cb0aae02f2015c2d305b6094c2c28019842a0c542e0401780120044064805b01de18843af8447000e093400b819505520bac09d81390bce09bc08c823905721c843064017800e004400a85cd049a0024064805b01de18843af861d0186187c3a184470dde003c2c28167002e0aa417582c90d6204ec34c81390dee11c409f815d0232127c04c401786060c7c18a83c08023005c03c8011004e17b40c74011802e01e42f68017031e004400b81a300f1004600b8079000e0024015805d0a320a9c07b861f0c421db43a183670d7e02ac359869703d2079c2f385df00660044169802106e606ac18c82e505d218f41608019009a073c21d842f099614bc13180d0803301e416980190f560a1c188815e8023001c00b80790056002402e80f70eda1a5c2ef84c1054e179c01985190c4202ac0f381c503d21acc30e80c30482004418c82e105d2021c11d80e7005200d411481af034a1af41a24035800e005c03c802b0012017407b876d0d2e177c26082410a320a9c31080ab03ce071430e80c30d6607a42f3803300220c6417080870476039c014823703ee0ba4065861f0e8600d4138815f02ca050c09f82870c06037c1f8842f06b900d617483450f561b1c12b82648023001c12081c5034e002428c805d002e01e4112821f001a082405c80e7002208ec170803501ea04bc32a84c90466029c0eb40358196002414281cd02ea05ec0a1813f0946180c1f88113087601a2019c07909860f6414b84b105a60c6417083c70baa112c0a084c70846161a015c007048a174c00b85df00f1005e00381a1000e005c0518241004e023c0158485084e170c2e0829902a60632015c0170bce007a00bc007024e00ac15580090a32111c02d801701ee0314310875f01561acc150813b027207a40348787022e09c40eb83070c2e195200bc02b0556002428c844700b6005c07b80c50c421db43af80ab0d661a5c15086ef0dee07a40b88305025e1d5a00bc02b0556002402d8007048e102c06580ef0c3a188403580c304161d7c2e98009088e1bdc02d86ef0196129c00b82f508e100ae0038127000e00ac01981948057001c01580338bbe172a015c0070b96002402d8007048a0fbc06580ef0c3a030c25381790012016c003824507de032c07786210ebe111c30e80c3094e0a0437786b3041601ac3b682c1002e00ac17087b1071602fc08b811b0a5e044c2d381588057001c12283ef0012016c06580ef00d61874061820b0c421d7c14680178012111c065805b094e0a0437782c1026a1bdc34c86b10a5e11c409f825704c6060c2e38462801f0514004844700b6032c077861f0c421d0c35f875f0d66097415a86ef0f4a13ec33e863d0de60abc1158130800f17ac0038027001d001e2f580c7001e002403c805b01ee188435982350466144c223835d00aa1ba4381875f0056005c06282a10f0e00c404681d7037a19542c080070a461484048402b801201e402d8513088e03dc31086b306ba0cec11a82330ebe1874105861f0d7e178c0158015006606d40de82930106092c038800d0bd201fc075831f03660a3c15683c10a8e0adc25f83150d6201cc04b81248067032400a800900b6111c07b86210ebe1bbc359823504f608cc289835d0dd21c0c30e80c30c3e1afc2c085e90f1a04ac0198281015900ce209803704c61174098402b801201e402d80f70c421acc11a827b0466144c223835d0dd21c0c2f180090a2617a42ed807501da098c086809e801300242f385e50336178c03c80f103260644155805901921ce405183650c3e18843a183670ebe02ac0a38021032a1a64017807a8047037408e401f804e0652004c009003e008c2f685df032612142e0844f098e16dc24440238bd6007a010c50f03a5007e0048195003e004e009817e803f0024007c5e90329002600485ed0012088c019801f004e01e422282ab00b217a4007825501ee187c30e86210eda1afc105875f01561b9c017813b028e12f407f84150042151c26286cd019a05dc26a86b702420a7c01583b68043065c010824f0af50086068816904260862007c033001217a42608020801300cc00f8027001e008c15380090bd6061402c8197019a1c9430f861d0c421db43a1866f04161d7c0558697005e051c01a85470d9a01bc26a803b06320b8c01e822b023e0edc20984ab04c6117a01ec1470c0e1bcc319867d05fe04042d5843302660124091403b804e1c9430e820b019a0b44164867d0c7a1bcc033822b023e0edc209802a806b008c2f580648013007c01182a7001e00cc01380c905d617ac00487250c3a) (ReplayFast.packedGroup 5 0x177c001400d80020034002818500160602006c001001a0602007c009088e0a9c28c805d018a03dc14281c2801b001c120800500060a9c004851900ba000401380f70c421d7c05586b303d2079c20581850012146402e8001088e1bbc09c8055009602d40b881b9050a026a005c2ab0012111c28c805d0002009c30880c50c42071c0e4875f01561acc37781390dee07a40b8835d0372105c04d40058002002401c800500160602002c0010006002400385df0072023c2e685cb019a060400287250c4206143af805b088e0aa409c877505060b8c06d4005800e000c00080090bce177c126803f0252172c2e68039011e1c94310875f062e12cc00680e9030a016c2238071027200cc08a817d01020542001c18b0003001c09380030002003c03c40018012000428c805d0022108431080ab06e6028c1b086b30ebe187c1b387430c3a032422382ab00aa0124087869902760d7c0a383fb04f600543d5800502c60a4c1594015822202ec314860b041e0d2412b8328800b028c165814d01221ac2001c003000a003e0c780010022002402e85190842188405582a703ce07240f480c905d61dd413683610d66187406182dd0c72003c0a187ab003610bc2ec400f85d603243a7815702e9001600880010012017421086210156146415381e901920bac3ba826d06c21acc3af844700aa04ec1af817104f604bc10e400380220004004805d0a32108431080ab06c21acc3af861d019201e422382ab00aa012400f835f02e20d740a38699027607a413d827103721934305820f0ece089c1a4825703fe052c1324001800e049c001800f0056063c0088009000a028c106876d0d2e000c00782eb063216b414e82910b5e00ac31086b30c3a030c30f83670e860054003801907b212c4262800106ba0d7c19d822909fa0f1404480e5005208c41fd82930435000617580c90012011c02982310f56098c3a78175082a0002007c011000a028c00a800700f2094c0ca83ef001e0f7a002c011002a001c00b8025011e0012015c01105d60324004805b05521dd2012c011002e0bac00385cd00061c943b6869706320aa40c780198022002400182eb0e4a1db434b83190b5a0a7414885af05521884359861d0cde030c06480190f4a0d741af833d068208cc114802501f2155c265401985d61c943b6869706321874061861f0e860324004804700a608c43d582630e9e128c0004017800e004400a85cd049a01e40ca83df004e003e00780188007001c0938003004e028c0478011002a001c0ca80058bce093409e4003800e049c0088015000e005c001802b031d000e00880c9002e03cc31086b30c3a))) (q (q (ReplayFast.packedGroup 4 0x84189401d81fe0072012c5dd0bbe000a011c1f903fa07ec33b82130149008628885090de9006e0fe81eb0435003e007801a803f084c0d684db0466138a00dc00b0b09006606786f8802f034c19a401581520552000c0010331004e0008188802300041f4400f80020f9a006c001030d002e0008248801300041284007800215b2002c00102d9000e0ce8001800617b400180090882003c002800b014603dc2f286210c4a1acc055861f0d7e000403c80070a320aac0a3817100d2095413c810f009209ec20b879d024602cc12d863701a20782005c00d000a000403c8007001605fa003c007000600042f285dd008605fa007c00900b6003403c4005800617b4002400d8bda000a002c00900061104000800700f2016c00280a3016e17bc28c8621021e095406286b3082e00b43c382850e19001600380010616091c001800900260c7c00284c1052e0a8c07184b703b206c401185d5040e0a2427f80af0b4900162ee8003800206040028003054e003c00680a30012146402e827d05a6187c310876d06ce02ac34b802106c2051c1b981e706320acc17181eb0ced003e0008181000a0004006801103160a9c05180090a3201740c2827d05a6111c007861f0c420424022810f018a08f43a1875f057a00c4017813902c6105c131879c8023) (ReplayFast.packedGroup 2 0x7406c80d700de080c116822f03f6008c1878101002a09d42c781a8803b00940cb401781520b4c00b83190d261a4434a876b06ce19bc3af801d003e04e40b981ec8033006c00c400780360044003401b8bd6000a00cc0110b09005e15282d301520c6434986910d2a0d9c06180ab003a006c02f8019002e)) (q (ReplayFast.packedGroup 1 0x146400182a70032006c004800b0002111c002805f05d6005a007c0130032001400180010552001c00d800f00120bac16983190d261a443a183670cde) (ReplayFast.packedGroup 0 0x8003001900060008077000717b4000c01b00220384009800f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok684305 : (runProg 5 (evenMask 217) (s684305,get4 s684305 0) p684305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  intro h24 h40 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s684305 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1058,(R u105 Z2145 105),Z3326⟩,⟨(R u65 Z225 65),(R u25 Z1342 25),Z2369,Z3561⟩,⟨Z471,Z1582,(R Z2626 u116 116),Z3830⟩,⟨(R u80 Z807 80),(R Z1896 u33 33),(R (R Z2863 u24 24) u40 40),(R u80 Z807 80)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1145 u94 94) u118 118),(R u105 Z2208 105),Z3394⟩,⟨Z262,(R u60 Z1409 60),Z2398,Z3639⟩,⟨(R Z536 u9 9),Z1712,(R u49 Z2693 49),Z3898⟩,⟨(R u80 Z825 80),Z1961,(R Z3025 u57 57),(R u80 Z825 80)⟩⟩,⟨⟨Z141,Z1231,(R u60 Z2240 60),Z3439⟩,⟨Z303,(R u89 Z1490 89),(R u80 Z2474 80),Z3680⟩,⟨Z621,Z1772,Z2751,Z621⟩,⟨Z924,Z2016,(R (R (R Z3208 u94 94) u118 118) u128 128),Z924⟩⟩,⟨⟨Z175,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u41 Z2294 41),Z3514⟩,⟨Z344,Z1553,(R u49 Z2532 49),Z3758⟩,⟨(R Z693 u16 16),Z1845,Z2816,(R Z693 u16 16)⟩,⟨Z989,Z2070,(R u64 Z3274 64),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1071,(R u105 Z2151 105),Z3331⟩,⟨(R u65 Z233 65),(R u89 Z1369 89),Z2374,Z3601⟩,⟨Z476,Z1586,Z2638,Z3854⟩,⟨(R u80 Z812 80),(R (R Z1922 u97 97) u109 109),(R (R Z2890 u118 118) u128 128),(R u80 Z812 80)⟩⟩,⟨⟨Z88,(R Z1169 u24 24),Z2223,Z3412⟩,⟨Z267,(R u60 Z1413 60),Z2403,Z3645⟩,⟨Z569,Z1730,(R u113 Z2719 113),Z3904⟩,⟨Z894,(R Z1973 u118 118),(R u60 Z3068 60),Z894⟩⟩,⟨⟨Z149,Z1237,Z2254,Z3452⟩,⟨Z308,Z1503,(R u49 Z2490 49),Z3699⟩,⟨Z633,(R Z1791 u33 33),Z2790,Z633⟩,⟨Z942,Z2026,Z3248,Z942⟩⟩,⟨⟨Z182,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2333,Z3524⟩,⟨Z349,Z1559,(R u113 Z2558 113),Z3763⟩,⟨(R Z722 u94 94),(R Z1865 u116 116),Z2820,(R Z722 u94 94)⟩,⟨(R Z1015 u24 24),Z2076,(R u64 (R u60 Z3281 60) 64),(R Z1015 u24 24)⟩⟩⟩,⟨⟨⟨Z35,(R Z1094 u81 81),(R u41 Z2174 41),Z3337⟩,⟨Z249,(R u60 Z1401 60),Z2384,Z3614⟩,⟨(R Z484 u9 9),Z1595,Z2644,Z3868⟩,⟨(R u80 Z817 80),Z1941,(R Z2971 u57 57),(R u80 Z817 80)⟩⟩,⟨⟨(R u1 Z104 1),Z1174,Z2232,Z3420⟩,⟨Z291,Z1431,Z2416,Z3652⟩,⟨Z581,Z1750,Z2737,Z3910⟩,⟨Z898,Z1977,(R u60 Z3076 60),Z898⟩⟩,⟨⟨Z153,Z1243,Z2262,Z3495⟩,⟨Z315,Z1512,(R u113 Z2511 113),Z3706⟩,⟨(R (R Z669 u73 73) u109 109),Z1801,Z2796,(R (R Z669 u73 73) u109 109)⟩,⟨Z953,Z2058,(R Z3260 u128 128),Z953⟩⟩,⟨⟨Z189,(R u25 Z1296 25),Z2342,Z3539⟩,⟨(R (R Z376 u24 24) u40 40),Z1567,(R u49 Z2579 49),Z3769⟩,⟨Z739,(R Z1869 u116 116),Z2827,Z739⟩,⟨(R Z1039 u116 116),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3318,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1118 u24 24),Z2195,Z3361⟩,⟨Z258,Z1405,Z2390,Z3619⟩,⟨Z518,(R (R Z1627 u16 16) u24 24),(R u60 Z2648 60),Z3881⟩,⟨(R u80 Z821 80),(R Z1948 u40 40),(R (R Z2996 u121 121) u124 124),(R u80 Z821 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1198,Z2236,Z3428⟩,⟨Z295,(R u25 Z1452 25),(R Z2430 u109 109),Z3665⟩,⟨(R Z590 u16 16),(R Z1763 u97 97),Z2744,(R Z590 u16 16)⟩,⟨(R Z908 u17 17),(R Z2001 u40 40),Z3135,(R Z908 u17 17)⟩⟩,⟨⟨Z158,Z1248,(R u41 Z2281 41),Z3505⟩,⟨Z320,Z1517,(R u49 Z2525 49),Z3741⟩,⟨Z678,(R Z1840 u40 40),Z2805,Z678⟩,⟨Z967,Z2064,(R u64 Z3267 64),Z967⟩⟩,⟨⟨(R u1 Z211 1),(R u89 Z1322 89),Z2347,Z3555⟩,⟨(R u80 Z393 80),Z1571,(R u49 Z2591 49),Z3783⟩,⟨(R Z748 u16 16),Z1874,Z2831,(R Z748 u16 16)⟩,⟨Z1044,(R u41 Z2122 41),Z3322,Z1044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R Z1067 u17 17),(R u105 Z2146 105),Z3327⟩,⟨(R u65 Z226 65),(R u25 Z1353 25),Z2370,Z3564⟩,⟨Z472,Z1583,(R u60 Z2633 60),Z3831⟩,⟨(R u80 Z809 80),(R Z1897 u33 33),Z2876,(R u80 Z809 80)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1146 u94 94) u118 118),(R u105 Z2210 105),Z3395⟩,⟨Z263,(R u60 Z1410 60),Z2400,Z3641⟩,⟨(R Z538 u9 9),Z1723,(R u49 Z2694 49),Z3901⟩,⟨(R u80 Z827 80),Z1965,Z3043,(R u80 Z827 80)⟩⟩,⟨⟨Z146,Z1232,Z2241,Z3445⟩,⟨Z305,(R u89 Z1491 89),(R u80 Z2476 80),Z3684⟩,⟨Z622,Z1775,Z2753,Z622⟩,⟨(R Z933 u81 81),Z2018,(R (R (R Z3210 u94 94) u118 118) u128 128),(R Z933 u81 81)⟩⟩,⟨⟨Z176,(R u89 Z1272 89),Z2300,Z3515⟩,⟨Z346,Z1555,Z2548,Z3759⟩,⟨(R Z695 u16 16),Z1853,Z2817,(R Z695 u16 16)⟩,⟨Z991,Z2072,(R u64 (R u60 Z3275 60) 64),Z991⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1072,(R u105 Z2152 105),Z3332⟩,⟨(R u65 Z237 65),(R u89 Z1382 89),Z2375,Z3604⟩,⟨Z477,Z1587,(R u60 Z2639 60),Z3860⟩,⟨(R u80 Z813 80),(R (R Z1923 u97 97) u109 109),(R (R Z2891 u116 116) u128 128),(R u80 Z813 80)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1171 u24 24),Z2228,Z3413⟩,⟨Z281,(R u60 Z1414 60),Z2405,Z3647⟩,⟨Z575,(R Z1736 u33 33),(R u113 Z2724 113),Z3907⟩,⟨Z895,(R Z1974 u118 118),(R u64 (R u60 Z3069 60) 64),Z895⟩⟩,⟨⟨Z150,Z1238,Z2256,Z3460⟩,⟨Z309,Z1508,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3701⟩,⟨Z634,Z1796,Z2791,Z634⟩,⟨Z943,Z2027,Z3251,Z943⟩⟩,⟨⟨Z183,(R u25 Z1291 25),Z2338,Z3525⟩,⟨Z353,Z1561,(R (R Z2574 u116 116) u118 118),Z3764⟩,⟨Z724,Z1866,Z2821,Z724⟩,⟨Z1036,Z2078,(R u64 (R u60 Z3282 60) 64),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1095,(R u41 Z2181 41),Z3339⟩,⟨Z251,Z1402,Z2386,Z3615⟩,⟨(R Z509 u73 73),Z1598,(R u60 Z2645 60),Z3871⟩,⟨(R u80 Z818 80),(R Z1945 u40 40),Z2989,(R u80 Z818 80)⟩⟩,⟨⟨Z113,Z1189,(R u60 Z2233 60),Z3424⟩,⟨Z292,Z1432,Z2418,Z3654⟩,⟨(R Z586 u16 16),Z1751,Z2738,Z3911⟩,⟨Z899,Z1994,(R Z3127 u57 57),Z899⟩⟩,⟨⟨Z154,Z1245,Z2267,Z3496⟩,⟨Z317,Z1514,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3710⟩,⟨(R (R Z670 u73 73) u109 109),(R Z1817 u97 97),Z2797,(R (R Z670 u73 73) u109 109)⟩,⟨Z955,Z2059,(R Z3261 u128 128),Z955⟩⟩,⟨⟨Z194,(R u25 Z1298 25),Z2343,Z3542⟩,⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z1568,(R u49 Z2586 49),Z3771⟩,⟨Z742,(R Z1870 u116 116),Z2828,Z742⟩,⟨(R Z1040 u116 116),(R u105 Z2101 105),Z3319,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1119 u24 24),(R u105 Z2198 105),Z3363⟩,⟨Z259,Z1406,Z2391,Z3620⟩,⟨Z519,(R u80 Z1638 80),(R u49 Z2682 49),Z3893⟩,⟨(R u80 Z822 80),(R Z1950 u40 40),Z2999,(R u80 Z822 80)⟩⟩,⟨⟨(R u65 Z126 65),Z1199,(R u60 Z2237 60),Z3430⟩,⟨Z297,(R u25 Z1453 25),Z2435,Z3668⟩,⟨(R Z591 u16 16),Z1765,Z2746,(R Z591 u16 16)⟩,⟨Z920,(R Z2002 u40 40),(R (R Z3157 u109 109) u121 121),Z920⟩⟩,⟨⟨Z159,(R u25 Z1256 25),(R u41 Z2283 41),Z3506⟩,⟨Z341,Z1520,(R u49 Z2527 49),Z3752⟩,⟨Z681,(R Z1841 u40 40),Z2806,Z681⟩,⟨Z968,Z2066,(R u64 (R u60 Z3269 60) 64),Z968⟩⟩,⟨⟨(R u1 Z213 1),(R u89 Z1323 89),Z2349,Z3557⟩,⟨(R u80 Z394 80),Z1573,(R u113 Z2612 113),Z3808⟩,⟨(R Z749 u16 16),Z1875,Z2832,(R Z749 u16 16)⟩,⟨Z1045,(R u41 Z2124 41),Z3323,Z1045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z1068 u17 17),(R u105 Z2148 105),Z3328⟩,⟨(R u65 Z227 65),(R u25 Z1355 25),Z2371,Z3566⟩,⟨Z473,Z1584,(R u60 Z2636 60),Z3842⟩,⟨(R u80 Z810 80),Z1900,(R (R (R Z2887 u116 116) u118 118) u128 128),(R u80 Z810 80)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1147 u94 94) u118 118),(R u105 Z2212 105),Z3397⟩,⟨Z264,Z1411,Z2401,Z3642⟩,⟨Z565,Z1724,(R u49 Z2700 49),Z3902⟩,⟨(R u80 Z828 80),Z1968,(R (R Z3049 u121 121) u124 124),(R u80 Z828 80)⟩⟩,⟨⟨Z147,Z1234,(R u60 Z2242 60),Z3447⟩,⟨Z306,(R u89 Z1492 89),(R u80 Z2479 80),Z3688⟩,⟨Z627,Z1784,Z2759,Z627⟩,⟨Z936,Z2024,Z3211,Z936⟩⟩,⟨⟨Z177,(R u89 Z1273 89),Z2329,Z3521⟩,⟨Z347,Z1556,(R u113 Z2556 113),Z3760⟩,⟨(R Z697 u16 16),Z1855,Z2818,(R Z697 u16 16)⟩,⟨(R Z1011 u24 24),Z2073,(R u64 (R u60 Z3276 60) 64),(R Z1011 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1076,(R u105 Z2153 105),Z3333⟩,⟨(R u65 Z239 65),Z1392,(R Z2377 u109 109),Z3608⟩,⟨Z479,Z1588,(R u60 Z2642 60),Z3861⟩,⟨(R u80 Z815 80),Z1924,(R (R (R Z2892 u116 116) u118 118) u128 128),(R u80 Z815 80)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1172 u24 24),(R u60 Z2229 60),Z3417⟩,⟨Z282,Z1425,Z2413,Z3649⟩,⟨Z579,(R Z1737 u33 33),(R u113 Z2725 113),Z3908⟩,⟨Z896,(R Z1975 u118 118),(R u64 (R u60 Z3070 60) 64),Z896⟩⟩,⟨⟨Z151,Z1240,Z2258,Z3488⟩,⟨Z310,Z1510,(R u113 Z2506 113),Z3703⟩,⟨(R Z643 u9 9),Z1797,Z2793,(R Z643 u9 9)⟩,⟨Z944,Z2028,Z3252,Z944⟩⟩,⟨⟨Z187,(R u25 Z1293 25),Z2339,Z3528⟩,⟨(R (R Z374 u16 16) u24 24),Z1562,(R u49 Z2577 49),Z3765⟩,⟨Z735,(R Z1867 u116 116),Z2822,Z735⟩,⟨(R Z1037 u116 116),(R u41 Z2085 41),(R u64 (R u60 Z3283 60) 64),(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1100,(R u41 Z2183 41),Z3341⟩,⟨Z255,(R u60 Z1403 60),Z2387,Z3616⟩,⟨Z512,Z1606,(R u60 Z2646 60),Z3872⟩,⟨(R u80 Z819 80),(R Z1946 u40 40),Z2990,(R u80 Z819 80)⟩⟩,⟨⟨(R u65 Z115 65),Z1195,Z2234,Z3425⟩,⟨Z293,Z1437,Z2426,Z3656⟩,⟨(R Z587 u16 16),Z1755,Z2742,Z3915⟩,⟨Z902,(R Z1999 u40 40),(R Z3128 u57 57),Z902⟩⟩,⟨⟨Z156,Z1246,(R Z2273 u124 124),Z3500⟩,⟨Z318,Z1515,Z2522,Z3712⟩,⟨Z671,Z1818,Z2802,Z671⟩,⟨(R Z960 u17 17),Z2061,(R Z3262 u128 128),(R Z960 u17 17)⟩⟩,⟨⟨(R u1 Z199 1),Z1314,Z2344,Z3543⟩,⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z1569,(R u49 Z2588 49),Z3773⟩,⟨(R Z745 u16 16),Z1871,Z2829,(R Z745 u16 16)⟩,⟨(R Z1041 u116 116),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3320,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨Z61,(R Z1121 u24 24),(R u105 Z2199 105),Z3392⟩,⟨Z260,(R u60 Z1407 60),Z2392,Z3632⟩,⟨Z530,(R u80 Z1640 80),(R u49 Z2687 49),Z3896⟩,⟨(R u80 Z823 80),Z1955,(R u60 Z3004 60),(R u80 Z823 80)⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2238,Z3434⟩,⟨Z299,(R u25 Z1459 25),(R (R Z2457 u16 16) u40 40),Z3670⟩,⟨Z618,Z1770,Z2747,Z618⟩,⟨Z921,Z2003,Z3177,Z921⟩⟩,⟨⟨Z160,(R u25 Z1257 25),(R u41 Z2287 41),Z3510⟩,⟨Z342,Z1522,(R u49 Z2528 49),Z3753⟩,⟨Z690,(R Z1843 u40 40),Z2807,Z690⟩,⟨Z969,Z2067,(R u64 (R u60 Z3270 60) 64),Z969⟩⟩,⟨⟨Z218,(R u89 Z1324 89),Z2366,Z3559⟩,⟨Z459,Z1579,(R u113 Z2613 113),Z3813⟩,⟨Z776,Z1880,Z2833,Z776⟩,⟨Z1046,(R u41 Z2126 41),Z3324,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z1070,(R u105 Z2149 105),Z3330⟩,⟨(R u65 Z232 65),(R u25 Z1357 25),Z2372,Z3598⟩,⟨Z474,Z1585,(R u60 Z2637 60),Z3852⟩,⟨(R u80 Z811 80),Z1901,(R (R (R Z2888 u116 116) u118 118) u128 128),(R u80 Z811 80)⟩⟩,⟨⟨(R u65 Z71 65),Z1148,Z2221,Z3399⟩,⟨Z266,(R u60 Z1412 60),Z2402,Z3644⟩,⟨Z567,Z1725,Z2705,Z3903⟩,⟨Z883,(R Z1971 u118 118),(R u60 Z3067 60),Z883⟩⟩,⟨⟨Z148,Z1236,(R u60 Z2243 60),Z3449⟩,⟨Z307,Z1502,(R Z2482 u128 128),Z3697⟩,⟨Z632,(R Z1789 u33 33),Z2787,Z632⟩,⟨Z941,Z2025,Z3226,Z941⟩⟩,⟨⟨Z181,(R u89 Z1277 89),Z2331,Z3522⟩,⟨Z348,Z1558,(R u113 Z2557 113),Z3761⟩,⟨(R u80 Z712 80),Z1857,Z2819,(R u80 Z712 80)⟩,⟨(R Z1014 u24 24),Z2075,(R u64 (R u60 Z3277 60) 64),(R Z1014 u24 24)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z1077,Z2170,Z3335⟩,⟨Z247,Z1394,Z2382,Z3613⟩,⟨(R Z483 u9 9),Z1589,(R u60 Z2643 60),Z3866⟩,⟨(R u80 Z816 80),Z1932,Z2946,(R u80 Z816 80)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1173 u24 24),(R u60 Z2231 60),Z3418⟩,⟨Z283,Z1426,Z2414,Z3651⟩,⟨Z580,Z1749,(R u113 Z2726 113),Z3909⟩,⟨Z897,(R Z1976 u118 118),(R u64 (R u60 Z3071 60) 64),Z897⟩⟩,⟨⟨Z152,Z1242,Z2260,Z3493⟩,⟨Z314,Z1511,(R u113 Z2507 113),Z3704⟩,⟨(R Z644 u9 9),Z1798,Z2794,(R Z644 u9 9)⟩,⟨Z946,Z2057,(R Z3259 u128 128),Z946⟩⟩,⟨⟨Z188,(R u25 Z1294 25),Z2340,Z3536⟩,⟨(R (R Z375 u16 16) u40 40),Z1563,(R u49 Z2578 49),Z3767⟩,⟨Z737,(R Z1868 u116 116),Z2823,Z737⟩,⟨(R Z1038 u116 116),(R u41 Z2086 41),Z3317,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1116 u24 24),(R u41 Z2185 41),Z3343⟩,⟨Z256,(R u60 Z1404 60),Z2389,Z3617⟩,⟨Z517,(R u64 Z1619 64),Z2647,Z3875⟩,⟨(R u80 Z820 80),(R Z1947 u40 40),Z2991,(R u80 Z820 80)⟩⟩,⟨⟨(R u65 Z116 65),Z1196,(R u60 Z2235 60),Z3427⟩,⟨Z294,Z1447,Z2428,Z3660⟩,⟨(R Z588 u16 16),(R Z1762 u97 97),Z2743,Z3916⟩,⟨(R Z907 u17 17),(R Z2000 u40 40),Z3133,(R Z907 u17 17)⟩⟩,⟨⟨Z157,Z1247,(R u41 Z2277 41),Z3503⟩,⟨Z319,Z1516,(R u49 Z2523 49),Z3716⟩,⟨Z676,(R Z1839 u40 40),Z2803,Z676⟩,⟨(R Z962 u17 17),Z2062,(R u64 (R u60 Z3265 60) 64),(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z200 1),(R u89 Z1316 89),Z2345,Z3553⟩,⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z1570,(R u49 Z2589 49),Z3774⟩,⟨(R Z746 u16 16),Z1873,Z2830,(R Z746 u16 16)⟩,⟨Z1042,(R u41 Z2121 41),Z3321,Z1042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1143 u94 94) u118 118),(R u105 Z2207 105),Z3393⟩,⟨Z261,Z1408,Z2397,Z3637⟩,⟨Z531,(R (R Z1654 u94 94) u128 128),(R u49 Z2688 49),Z3897⟩,⟨(R u80 Z824 80),Z1957,(R u60 Z3007 60),(R u80 Z824 80)⟩⟩,⟨⟨(R u65 Z128 65),Z1229,(R u60 Z2239 60),Z3436⟩,⟨Z302,(R u25 Z1464 25),(R u80 Z2465 80),Z3672⟩,⟨Z620,Z1771,Z2750,Z620⟩,⟨Z922,Z2007,(R (R (R Z3206 u94 94) u118 118) u128 128),Z922⟩⟩,⟨⟨Z161,(R u25 Z1261 25),(R u41 Z2289 41),Z3512⟩,⟨Z343,Z1525,(R u49 Z2531 49),Z3756⟩,⟨(R Z692 u16 16),(R Z1844 u40 40),Z2815,(R Z692 u16 16)⟩,⟨(R Z988 u81 81),Z2068,(R u64 (R u60 Z3271 60) 64),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),Z1341,Z2367,Z3560⟩,⟨Z470,Z1581,(R u113 Z2616 113),Z3823⟩,⟨(R u80 Z806 80),Z1881,(R u64 Z2851 64),(R u80 Z806 80)⟩,⟨Z1056,Z2143,Z3325,Z1056⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p684305 ok684305)
