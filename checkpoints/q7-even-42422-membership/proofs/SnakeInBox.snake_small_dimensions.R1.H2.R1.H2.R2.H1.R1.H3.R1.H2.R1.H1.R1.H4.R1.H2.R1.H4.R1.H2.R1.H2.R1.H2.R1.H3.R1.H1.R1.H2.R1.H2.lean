import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140202699612367) (lf 57349) (lf 57349)) (node (lf 48929945329673) (lf 1144052860663316666) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424645268) (lf 3293511) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 129207314800843)) (node (node (lf 40133852274697) (lf 16175128777) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960965571011592206) (lf 70927023841345) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8254890043) (lf 3457383) (lf 8254890043) (lf 8254890043)) (lf 8781650092566125265038)) (node (node (lf 81000834017446539126980612) (lf 69826572574799) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617059360903) (lf 3424519) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705583) (lf 1179664) (lf 69823216705583) (lf 69823216705583)) (lf 14967054551)) (node (node (lf 1140957193) (lf 69827109511223) (lf 1140957193) (lf 1140957193)) (node (lf 105015105904807) (lf 3162407) (lf 105015105904807) (lf 105015105904807)) (lf 125907840311429) (lf 16846119067))) (node (node (node (lf 4630683653) (lf 1585337444088922200) (lf 4630683653) (lf 4630683653)) (node (lf 50031738724379) (lf 114852675792889672658288700) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577405111) (lf 3490125) (lf 16577405111) (lf 16577405111)) (lf 59928551661581)) (node (node (lf 110512261111941) (lf 1117024664420122792) (lf 110512261111941) (lf 110512261111941)) (node (lf 15100797081) (lf 70926084087873) (lf 15100797081) (lf 15100797081)) (node (lf 1548349) (lf 3408241) (lf 1548349) (lf 1548349)) (lf 123709085556881)) (node (node (lf 6346382602072256233604) (lf 140203907735783) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524425) (lf 3244303) (lf 12416524425) (lf 12416524425)) (lf 140200686117023) (lf 66526426882073)) (node (node (lf 46731190509573) (lf 135805189939383) (lf 46731190509573) (lf 46731190509573)) (node (lf 7583686701) (lf 3178801) (lf 7583686701) (lf 7583686701)) (lf 118211393167559) (lf 51132995575837))) (node (node (node (lf 1543626759) (lf 1892581) (lf 1543626759) (lf 1543626759)) (node (lf 33537051025429) (lf 2089087) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524816023605) (lf 3490133) (lf 66524816023605) (lf 66524816023605)) (lf 990906280989720716)) (node (node (lf 5033517067) (lf 16040943819) (lf 5033517067) (lf 5033517067)) (node (lf 1008911880251736208) (lf 141304224555201) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 95509714830349899919687724) (lf 3277175) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1794263)) (node (node (lf 25840603750411) (lf 1974385) (lf 25840603750411) (lf 25840603750411)) (node (lf 129204227498123) (lf 3227927) (lf 129204227498123) (lf 129204227498123)) (lf 12953575613) (lf 136903762043033)) (node (node (lf 30238650343447) (lf 16712130805) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583834129) (lf 3473719) (lf 7583834129) (lf 7583834129)) (lf 12101460469257547055112) (lf 139103053717661))) (node (node (node (lf 13356032135) (lf 1892455) (lf 13356032135) (lf 13356032135)) (node (lf 12684861581) (lf 141304358756543) (lf 12684861581) (lf 12684861581)) (node (lf 106115288703145) (lf 3440993) (lf 106115288703145) (lf 106115288703145)) (lf 12322920488879339913230)) (node (node (lf 42332338626571) (lf 68727060930605) (lf 42332338626571) (lf 42332338626571)) (node (lf 125906229502117) (lf 3260675) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 3309947) (lf 139100905971869) (lf 139100905971869)) (lf 16443482325)) (node (node (lf 113811198713999) (lf 68727329169461) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915460010125) (lf 3391773) (lf 103915460010125) (lf 103915460010125)) (lf 55530236715013) (lf 6241869851)) (node (node (lf 100615985488007) (lf 69827243630651) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074917) (lf 3350935) (lf 4094074917) (lf 4094074917)) (lf 58829174317131) (lf 69825498701855)))) (node (node (node (node (lf 1106053) (lf 122609976598687) (lf 1106053) (lf 1106053)) (node (lf 10330573011789929414664) (lf 68727732084845) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655831) (lf 3424585) (lf 3825655831) (lf 3825655831)) (lf 981897982156300426)) (node (node (lf 79791760605869319544422404) (lf 15503794345) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10671546511) (lf 70927023743073) (lf 10671546511) (lf 10671546511)) (node (lf 8254873627) (lf 3457387) (lf 8254873627) (lf 8254873627)) (lf 132505178595533)) (node (node (lf 95118293049483) (lf 69826438324271) (lf 95118293049483) (lf 95118293049483)) (node (lf 1035927981531652230) (lf 3293449) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69823216672799) (lf 1376296) (lf 69823216672799) (lf 69823216672799)) (lf 16577716439)) (node (node (lf 9731956873) (lf 69826975162455) (lf 9731956873) (lf 9731956873)) (node (lf 131404458746027) (lf 3326247) (lf 131404458746027) (lf 131404458746027)) (lf 1630279) (lf 68725987057755))) (node (node (node (lf 13221568645) (lf 15101321433) (lf 13221568645) (lf 13221568645)) (node (lf 50031738707979) (lf 141304224768245) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577388711) (lf 3440975) (lf 16577388711) (lf 16577388711)) (lf 12249124496039062568972)) (node (node (lf 110512261243017) (lf 1117024664285675688) (lf 110512261243017) (lf 110512261243017)) (node (lf 10537345169) (lf 141304359002305) (lf 10537345169) (lf 10537345169)) (node (lf 33539064438813) (lf 3506545) (lf 33539064438813) (lf 33539064438813)) (lf 132505178546321)) (node (node (lf 7527046286980775231620) (lf 140203907735727) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 32438747488267) (lf 3440913) (lf 32438747488267) (lf 32438747488267)) (lf 105015642808479) (lf 66526426865737)) (node (node (lf 10182981059645553180693) (lf 1144050110474928310) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4362461201) (lf 3326257) (lf 4362461201) (lf 4362461201)) (lf 118211393151111) (lf 123709890977997))) (node (node (node (lf 4764917767) (lf 1876069) (lf 4764917767) (lf 4764917767)) (node (lf 33537050976269) (lf 69827243663423) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953443865) (lf 3424599) (lf 35737953443865) (lf 35737953443865)) (lf 43435743043599)) (node (node (lf 11476770955) (lf 15772246187) (lf 11476770955) (lf 11476770955)) (node (lf 55528357404677) (lf 141303419248833) (lf 55528357404677) (lf 55528357404677)) (node (lf 139101174472891) (lf 3408249) (lf 139101174472891) (lf 139101174472891)) (lf 5973385237)) (node (node (lf 43432789794823) (lf 16175194321) (lf 43432789794823) (lf 43432789794823)) (node (lf 1053944578930204810) (lf 3375385) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 17248559295) (lf 136903762026697)) (node (node (lf 30238650327047) (lf 16712130745) (lf 30238650327047) (lf 30238650327047)) (node (lf 450613) (lf 3211577) (lf 450613) (lf 450613)) (lf 1477229061188648968) (lf 9298167940976811278492))) (node (node (node (lf 22541129293831) (lf 6912794663) (lf 22541129293831) (lf 22541129293831)) (node (lf 1302559) (lf 140204310388927) (lf 1302559) (lf 1302559)) (node (lf 136901614280873) (lf 3539297) (lf 136901614280873) (lf 136901614280873)) (lf 131405532717255)) (node (node (lf 15944059559941) (lf 59930162339885) (lf 15944059559941) (lf 15944059559941)) (node (lf 1026919682631049348) (lf 3326211) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9298010295745849426076) (lf 3416479) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16443416725)) (node (node (lf 96217938911367) (lf 139104933028069) (lf 96217938911367) (lf 96217938911367)) (node (lf 103365704237196) (lf 3522845) (lf 103365704237196) (lf 103365704237196)) (lf 11953868503918762827780) (lf 8255135819)) (node (node (lf 963857191877664902) (lf 13946297033705294348346) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 7852171285) (lf 3473729) (lf 7852171285) (lf 7852171285)) (lf 58829040082955) (lf 69825364418639)))) (node (node (node (node (lf 1089541) (lf 9371954918371161194654) (lf 1089541) (lf 1089541)) (node (lf 14563877015) (lf 68727732019261) (lf 14563877015) (lf 14563877015)) (node (lf 7986470967) (lf 3162443) (lf 7986470967) (lf 7986470967)) (lf 51132458688581)) (node (node (lf 92919001325703) (lf 16711983305) (lf 92919001325703) (lf 92919001325703)) (node (lf 14966841503) (lf 70926889590881) (lf 14966841503) (lf 14966841503)) (node (lf 12685107355) (lf 3162479) (lf 12685107355) (lf 12685107355)) (lf 114912858284177)) (node (node (lf 112709673787525) (lf 61029808201775) (lf 112709673787525) (lf 112709673787525)) (node (lf 10920724715757726105608) (lf 3457291) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691405487) (lf 1638472) (lf 106115691405487) (lf 106115691405487)) (lf 16577650839)) (node (node (lf 14026940553) (lf 13798732086115580952630) (lf 14026940553) (lf 14026940553)) (node (lf 1071961176664260774) (lf 3162411) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 56630687899719) (lf 68725718605853))) (node (node (node (lf 11074183301) (lf 15101305041) (lf 11074183301) (lf 11074183301)) (node (lf 10404369013426501148682) (lf 139105067049149) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35737953558569) (lf 3195219) (lf 35737953558569) (lf 35737953558569)) (lf 112713566560397)) (node (node (lf 1006739467) (lf 7315742795) (lf 1006739467) (lf 1006739467)) (node (lf 15100780689) (lf 141304358904033) (lf 15100780689) (lf 15100780689)) (node (lf 68723839311925) (lf 3228021) (lf 68723839311925) (lf 68723839311925)) (lf 8855446076609906933904)) (node (node (lf 25839664226315) (lf 131407411798191) (lf 25839664226315) (lf 25839664226315)) (node (lf 10994736874783114616842) (lf 3178773) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 9371810785588751548574) (lf 53332287234073)) (node (node (lf 99516339626117) (lf 66528440164409) (lf 99516339626117) (lf 99516339626117)) (node (lf 3020234769) (lf 3277107) (lf 3020234769) (lf 3020234769)) (lf 1035945575462789254) (lf 139103053766813))) (node (node (node (lf 10134560903) (lf 6778560549) (lf 10134560903) (lf 10134560903)) (node (lf 10478164980977407000588) (lf 69826438225983) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94298575369917379513745432) (lf 3473755) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 61029271330887)) (node (node (lf 13624270987) (lf 62129722712109) (lf 13624270987) (lf 13624270987)) (node (lf 10773348927599102173188) (lf 9482770504547611443392) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557138605) (lf 3506553) (lf 106115557138605) (lf 106115557138605)) (lf 7852433477)) (node (node (lf 87420906365067) (lf 2007157) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094009357) (lf 3490073) (lf 4094009357) (lf 4094009357)) (lf 17248559289) (lf 8265118743802991411352)) (node (node (lf 10256632915856673923078) (lf 17249018041) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1499317) (lf 3506491) (lf 1499317) (lf 1499317)) (lf 14564270279) (lf 53332690034767))) (node (node (node (lf 40134925950983) (lf 1892551) (lf 40134925950983) (lf 40134925950983)) (node (lf 34636696870927) (lf 9445881521099733975230) (lf 34636696870927) (lf 34636696870927)) (node (lf 136901614182553) (lf 3260771) (lf 136901614182553) (lf 136901614182553)) (lf 131405532717199)) (node (node (lf 42333143965709) (lf 110016824868412175078228012) (lf 42333143965709) (lf 42333143965709)) (node (lf 10847144912193109426215) (lf 3457285) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 69823350956091) (lf 3539325) (lf 69823350956091) (lf 69823350956091)) (lf 5973401671)) (node (node (lf 6420178585566483398790) (lf 139104664330421) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228243495) (lf 3473695) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 14967087323)) (node (node (lf 1253401) (lf 140204713140411) (lf 1253401) (lf 1253401)) (node (lf 12416622741) (lf 3178821) (lf 12416622741) (lf 12416622741)) (lf 12175328519691929477130) (lf 105785658228184424664186910)))) (node (node (node (node (lf 4630585349) (lf 12987084341976450695256) (lf 4630585349) (lf 4630585349)) (node (lf 17044376608779) (lf 68727329235005) (lf 17044376608779) (lf 17044376608779)) (node (lf 93696104730989123407757334) (lf 3375437) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 51132458688525)) (node (node (lf 92918464454789) (lf 16712081577) (lf 92918464454789) (lf 92918464454789)) (node (lf 12953313437) (lf 70926889394241) (lf 12953313437) (lf 12953313437)) (node (lf 12550758555) (lf 3285391) (lf 12550758555) (lf 12550758555)) (lf 123709085556937)) (node (node (lf 95118293049477) (lf 110621361574202983892762670) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416524455) (lf 3244301) (lf 12416524455) (lf 12416524455)) (node (lf 106115691372703) (lf 1966192) (lf 106115691372703) (lf 106115691372703)) (lf 66526963769431)) (node (node (lf 29139004497941) (lf 136905775308983) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 3326251) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 47834057990151) (lf 68725987057741))) (node (node (node (lf 1105927) (lf 843877) (lf 1105927) (lf 1105927)) (node (lf 981886983818403978) (lf 9445872513900345000124) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 66524279136297) (lf 3342675) (lf 66524279136297) (lf 66524279136297)) (lf 990906280989769924)) (node (node (lf 1812062219) (lf 8255266891) (lf 1812062219) (lf 1812062219)) (node (lf 15101075609) (lf 141304224751841) (lf 15101075609) (lf 15101075609)) (node (lf 33538661785629) (lf 3162487) (lf 33538661785629) (lf 33538661785629)) (lf 745559)) (node (node (lf 43431850270727) (lf 140203773255855) (lf 43431850270727) (lf 43431850270727)) (node (lf 96218878664843) (lf 3293461) (lf 96218878664843) (lf 96218878664843)) (lf 70922862583865) (lf 136904298930391)) (node (node (lf 954862087250813060) (lf 113643749955258445950812216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7583670289) (lf 3424565) (lf 7583670289) (lf 7583670289)) (lf 40136939708425) (lf 123709890863261))) (node (node (node (lf 11208351879) (lf 1876133) (lf 11208351879) (lf 11208351879)) (node (lf 10537361549) (lf 115457138711704186097745982) (lf 10537361549) (lf 10537361549)) (node (lf 106115288719513) (lf 3211615) (lf 106115288719513) (lf 106115288719513)) (lf 12322920488879339946054)) (node (node (lf 7453250302387237781643) (lf 68727060930661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125905692598437) (lf 3195139) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472877) (lf 3195259) (lf 139101174472877) (lf 139101174472877)) (lf 14832836821)) (node (node (lf 96216999387271) (lf 66528306045013) (lf 96216999387271) (lf 96216999387271)) (node (lf 90673421238057828838834188) (lf 3277083) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 55530505183301) (lf 9150593986187708924056)) (node (node (lf 100615985504407) (lf 69827377979483) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 3277117) (lf 1482805) (lf 1482805)) (lf 13490495625) (lf 69825498701911))) (node (node (node (lf 22541666164741) (lf 16577781959) (lf 22541666164741) (lf 22541666164741)) (node (lf 52228882882575) (lf 2105473) (lf 52228882882575) (lf 52228882882575)) (node (lf 9150449853405299277976) (lf 3424613) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8781650092566125297862)) (node (node (lf 42334217674757) (lf 62129856929839) (lf 42334217674757) (lf 42334217674757)) (node (lf 100617059377319) (lf 3547567) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356146207) (lf 3441023) (lf 35738356146207) (lf 35738356146207)) (lf 7986667591)) (node (node (lf 1187857) (lf 1135041811574325428) (lf 1187857) (lf 1187857)) (node (lf 7449468943) (lf 3227941) (lf 7449468943) (lf 7449468943)) (lf 117111478853765) (lf 14967070923)) (node (node (lf 31337759301641) (lf 140204578791643) (lf 31337759301641) (lf 31337759301641)) (node (lf 16443220149) (lf 3293509) (lf 16443220149) (lf 16443220149)) (lf 113813212455051) (lf 140202833862871))))) (node (node (node (node (node (lf 90117) (lf 122610245034143) (lf 90117) (lf 90117)) (node (lf 48932092846101) (lf 1135045110511911098) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 3342663) (lf 1499191) (lf 1499191)) (lf 120410416439435)) (node (node (lf 40134926016521) (lf 16175128745) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777399830) (lf 70927023808625) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341803) (lf 3539303) (lf 4228341803) (lf 4228341803)) (lf 8781650092016033906830)) (node (node (lf 81000834017453136196747268) (lf 69826572574767) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875364007) (lf 3457287) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705567) (lf 1245208) (lf 69823216705567) (lf 69823216705567)) (lf 16577667287)) (node (node (lf 1224988445433233416) (lf 66528440279127) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 96218744414351) (lf 3211559) (lf 96218744414351) (lf 96218744414351)) (lf 1026937276964864197) (lf 9224371956933029609626))) (node (node (node (lf 78582687194285503361908741) (lf 1585337444088905816) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 32437673615371) (lf 114852675792889672121417788) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819292327) (lf 3539277) (lf 12819292327) (lf 12819292327)) (lf 59929625468941)) (node (node (lf 92919001391241) (lf 1080990369708572840) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953313425) (lf 141304359002361) (lf 12953313425) (lf 12953313425)) (node (lf 35738222026797) (lf 3441009) (lf 35738222026797) (lf 35738222026797)) (lf 132505178579089)) (node (node (lf 7526974222789667537028) (lf 132507192058063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 828755251310133384) (lf 3326223) (lf 828755251310133384) (lf 828755251310133384)) (lf 105015911243935) (lf 53332287332425)) (node (node (lf 46732801187861) (lf 1144050661371723990) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362461225) (lf 3211569) (lf 4362461225) (lf 4362461225)) (lf 127007486189767) (lf 68725718556701))) (node (node (node (lf 2617368583) (lf 1925349) (lf 2617368583) (lf 2617368583)) (node (lf 33537051025421) (lf 69827243729007) (lf 33537051025421) (lf 33537051025421)) (node (lf 31339638497305) (lf 3539285) (lf 31339638497305) (lf 31339638497305)) (lf 1695823)) (node (node (lf 80396297311661228071944203) (lf 16040943787) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1008911880251703440) (lf 141303956250849) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 95509714816837451367415836) (lf 3309943) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 14631485652)) (node (node (lf 43432789794827) (lf 7584211053) (lf 43432789794827) (lf 43432789794827)) (node (lf 102816082649227) (lf 3277079) (lf 102816082649227) (lf 102816082649227)) (lf 141300197744829) (lf 123709622493385)) (node (node (lf 47830836387863) (lf 136905775554745) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215908652483279650832) (lf 3506487) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 1477220814650114056) (lf 139103053652125))) (node (node (node (lf 7305658333200028598407) (lf 7986864231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 14832345229) (lf 140204578824415) (lf 14832345229) (lf 14832345229)) (node (lf 106115288703129) (lf 3473761) (lf 106115288703129) (lf 106115288703129)) (lf 114912858300559)) (node (node (lf 24740957888523) (lf 62129722466349) (lf 24740957888523) (lf 24740957888523)) (node (lf 125905692565637) (lf 3285391) (lf 125905692565637) (lf 125905692565637)) (node (lf 139100905906333) (lf 3342715) (lf 139100905906333) (lf 139100905906333)) (lf 14832803989)) (node (node (lf 96217938911371) (lf 13724936103172250566708) (lf 96217938911371) (lf 96217938911371)) (node (lf 846771849111306380) (lf 3440925) (lf 846771849111306380) (lf 846771849111306380)) (lf 55531042086981) (lf 6376087627)) (node (node (lf 118208171532423) (lf 69827243499579) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074901) (lf 3375425) (lf 4094074901) (lf 4094074901)) (lf 43435877294091) (lf 69825364451407)))) (node (node (node (node (lf 1138821) (lf 140202699579551) (lf 1138821) (lf 1138821)) (node (lf 10330573028832560988180) (lf 68727732084829) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7986421815) (lf 3457353) (lf 7986421815) (lf 7986421815)) (lf 1053962173263995018)) (node (node (lf 84122371432583) (lf 16712081637) (lf 84122371432583) (lf 84122371432583)) (node (lf 14966579351) (lf 70927023743041) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550600218) (lf 3506539) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 114912858316945)) (node (node (lf 112711552835723) (lf 61030076637231) (lf 112711552835723) (lf 112711552835723)) (node (lf 1384489) (lf 3358987) (lf 1384489) (lf 1384489)) (node (lf 69823216607263) (lf 1409068) (lf 69823216607263) (lf 69823216607263)) (lf 14967038103)) (node (node (lf 14026940559) (lf 69826975162423) (lf 14026940559) (lf 14026940559)) (node (lf 131403384971407) (lf 3457321) (lf 131403384971407) (lf 131403384971407)) (lf 47834058006599) (lf 53332555816989))) (node (node (node (lf 10000375941) (lf 15101321425) (lf 10000375941) (lf 10000375941)) (node (lf 10404224882845128286218) (lf 141304224768189) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16577388695) (lf 3457359) (lf 16577388695) (lf 16577388695)) (lf 12249124504285601153036)) (node (node (lf 7379382255801213173892) (lf 1925227) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953297049) (lf 141304358969585) (lf 12953297049) (lf 12953297049)) (node (lf 68723570860061) (lf 3539313) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353681)) (node (node (lf 7527046286980976582788) (lf 132507191861423) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 58827831894059) (lf 3457297) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833775) (lf 48933972287513)) (node (node (lf 10182981059645284720644) (lf 2039929) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7583834159) (lf 3162419) (lf 7583834159) (lf 7583834159)) (lf 127007486173319) (lf 139103322218715))) (node (node (node (lf 4765048839) (lf 7852630117) (lf 4765048839) (lf 4765048839)) (node (lf 51129237020685) (lf 69827243532351) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524816023593) (lf 3490135) (lf 66524816023593) (lf 66524816023593)) (lf 61029271330891)) (node (node (lf 13624254603) (lf 1126030764498567338) (lf 13624254603) (lf 13624254603)) (node (lf 10773132750418941878276) (lf 9482770506747171700960) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 103916399599773) (lf 3424633) (lf 103916399599773) (lf 103916399599773)) (lf 6241820741)) (node (node (lf 43433863667727) (lf 141303419363537) (lf 43433863667727) (lf 43433863667727)) (node (lf 1053944579064422538) (lf 3408153) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12953559225) (lf 119311307448473)) (node (node (lf 47830836371463) (lf 16712114393) (lf 47830836371463) (lf 47830836371463)) (node (lf 483381) (lf 3277113) (lf 483381) (lf 483381)) (lf 13490512069) (lf 9298154428528259072156))) (node (node (node (lf 40133315338247) (lf 13208400242012120989734) (lf 40133315338247) (lf 40133315338247)) (node (lf 17044242358287) (lf 140204310257855) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115288604825) (lf 3162467) (lf 106115288604825) (lf 106115288604825)) (lf 113813078204559)) (node (node (lf 24740152582149) (lf 68726792233005) (lf 24740152582149) (lf 24740152582149)) (node (lf 1368103) (lf 3350935) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 3441021) (lf 1564735) (lf 1564735)) (lf 9003002018649834291348)) (node (node (lf 113810124955783) (lf 139104933028053) (lf 113810124955783) (lf 113810124955783)) (node (lf 103365704188044) (lf 3359007) (lf 103365704188044) (lf 103365704188044)) (lf 11953940561512800755716) (lf 6107521051)) (node (node (lf 963870386419859607) (lf 13946306040904549089338) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 93091568025198314593222676) (lf 3506497) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 50033081278475) (lf 52232641437727)))) (node (node (node (node (lf 872488965) (lf 9371954918371161129118) (lf 872488965) (lf 872488965)) (node (lf 14563877013) (lf 68727731888189) (lf 14563877013) (lf 14563877013)) (node (lf 3691307031) (lf 3244363) (lf 3691307031) (lf 3691307031)) (lf 59928551710789)) (node (node (lf 110511187370119) (lf 16711983273) (lf 110511187370119) (lf 110511187370119)) (node (lf 8191210140077751713934) (lf 70926889590849) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845873339) (lf 3211631) (lf 16845873339) (lf 16845873339)) (lf 132506252353743)) (node (node (lf 95118293082253) (lf 69826438094895) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168335525) (lf 3522827) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405471) (lf 1671244) (lf 106115691405471) (lf 106115691405471)) (lf 9076798002144061472918)) (node (node (lf 936828446616682632) (lf 140204444672231) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071952929991475342) (lf 3244331) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 47833655336967) (lf 53332555767885))) (node (node (node (lf 13221666949) (lf 17248821469) (lf 13221666949) (lf 13221666949)) (node (lf 102815008776331) (lf 141304224522429) (lf 102815008776331) (lf 102815008776331)) (node (lf 35737953558553) (lf 3227987) (lf 35737953558553) (lf 35737953558553)) (lf 121509793849485)) (node (node (lf 1812045835) (lf 8255299691) (lf 1812045835) (lf 1812045835)) (node (lf 15101075613) (lf 141304358904001) (lf 15101075613) (lf 15101075613)) (node (lf 35738221912093) (lf 3277173) (lf 35738221912093) (lf 35738221912093)) (lf 8855446076609772716176)) (node (node (lf 43431850270731) (lf 140203773452495) (lf 43431850270731) (lf 43431850270731)) (node (lf 10994736881380184383498) (lf 3195157) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1581121) (lf 66526963769369)) (node (node (lf 810733705035423876) (lf 66528305946681) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7583670313) (lf 3309875) (lf 7583670313) (lf 7583670313)) (lf 1035945575865442438) (lf 123709890928845))) (node (node (node (lf 11208302727) (lf 13134604257418382180388) (lf 11208302727) (lf 11208302727)) (node (lf 10478164998020038606868) (lf 115457138711704186634747998) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94300641436780481776877608) (lf 3490139) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 52232104501263)) (node (node (lf 11476885643) (lf 68726792478797) (lf 11476885643) (lf 11476885643)) (node (lf 10773348927599370608644) (lf 9482761497348356702400) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115557138589) (lf 3539321) (lf 106115557138589) (lf 106115557138589)) (lf 5704818709)) (node (node (lf 96216999387275) (lf 68727597867109) (lf 96216999387275) (lf 96216999387275)) (node (lf 7315365933) (lf 3522841) (lf 7315365933) (lf 7315365933)) (lf 1153027620231151800) (lf 9150593986187843240088)) (node (node (lf 10256777044238889312262) (lf 9445854497302812229816) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1532085) (lf 3522875) (lf 1532085) (lf 1532085)) (lf 119310502125705) (lf 69825498701915))) (node (node (node (lf 13745036271621) (lf 1892519) (lf 13745036271621) (lf 13745036271621)) (node (lf 52228882915343) (lf 9445881521099197104318) (lf 52228882915343) (lf 52228882915343)) (node (lf 9150449853405433594008) (lf 3309923) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 131406606491847)) (node (node (lf 42334217707533) (lf 1957999) (lf 42334217707533) (lf 42334217707533)) (node (lf 10847144907794660253702) (lf 3482023) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35738356211759) (lf 3359103) (lf 35738356211759) (lf 35738356211759)) (lf 7986683991)) (node (node (lf 7600770206283894702214) (lf 134705544077493) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449468967) (lf 3490079) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 14832853195)) (node (node (lf 13745439023113) (lf 139105067163867) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443187381) (lf 3195205) (lf 16443187381) (lf 16443187381)) (lf 12175328519692063694858) (lf 123710025195727)))) (node (node (node (node (lf 1409392645) (lf 1585320401457348696) (lf 1409392645) (lf 1409392645)) (node (lf 32437673631771) (lf 68726792364093) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308727) (lf 3391821) (lf 12819308727) (lf 12819308727)) (lf 59928551710733)) (node (node (lf 110510650499205) (lf 16174882985) (lf 110510650499205) (lf 110510650499205)) (node (lf 15100797085) (lf 70926621089889) (lf 15100797085) (lf 15100797085)) (node (lf 16845856939) (lf 3309935) (lf 16845856939) (lf 16845856939)) (lf 132505178579145)) (node (node (lf 112710479093893) (lf 140203907735787) (lf 112710479093893) (lf 112710479093893)) (node (lf 11342766217) (lf 3260685) (lf 11342766217) (lf 11342766217)) (node (lf 140200686117047) (lf 2031736) (lf 140200686117047) (lf 140200686117047)) (lf 53332287348761)) (node (node (lf 46731190542357) (lf 140204310323415) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154485289) (lf 3391789) (lf 3154485289) (lf 3154485289)) (lf 56630151012359) (lf 53332555702301))) (node (node (node (lf 1006706695) (lf 876645) (lf 1006706695) (lf 1006706695)) (node (lf 981886983952621706) (lf 1153060609606779068) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 66524279136281) (lf 3391829) (lf 66524279136281) (lf 66524279136281)) (lf 936861435992506508)) (node (node (lf 5033287691) (lf 7181262891) (lf 5033287691) (lf 5033287691)) (node (lf 15101075601) (lf 141304224751809) (lf 15101075601) (lf 15101075601)) (node (lf 68723570810909) (lf 3211639) (lf 68723570810909) (lf 68723570810909)) (lf 185823505596500)) (node (node (lf 25840603766799) (lf 9372026984762366017742) (lf 25840603766799) (lf 25840603766799)) (node (lf 129204361732267) (lf 3326229) (lf 129204361732267) (lf 129204361732267)) (lf 4362575929) (lf 123709622509721)) (node (node (lf 954862087519248516) (lf 13872496543863466033208) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362412049) (lf 3506485) (lf 4362412049) (lf 4362412049)) (lf 48933166964745) (lf 139103322218653))) (node (node (node (lf 13355835527) (lf 16443547845) (lf 13355835527) (lf 13355835527)) (node (lf 10537312397) (lf 115457138711701987074490430) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184567) (lf 3318163) (lf 136902151184567) (lf 136902151184567)) (lf 12322848423038629232654)) (node (node (lf 1155085) (lf 62129722662989) (lf 1155085) (lf 1155085)) (node (lf 99517145063557) (lf 3219847) (lf 99517145063557) (lf 99517145063557)) (node (lf 139101174472861) (lf 3219847) (lf 139101174472861) (lf 139101174472861)) (lf 14564368581)) (node (node (lf 113809185431687) (lf 66528306044981) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460059301) (lf 3293467) (lf 103915460059301) (lf 103915460059301)) (lf 42336097181701) (lf 1794139)) (node (node (lf 118208171548823) (lf 69827377979451) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094107701) (lf 3309885) (lf 4094107701) (lf 4094107701)) (lf 7969930299079227113608) (lf 53332690001951))) (node (node (node (lf 40133852209157) (lf 16577781927) (lf 40133852209157) (lf 40133852209157)) (node (lf 52231030431767) (lf 70927023841401) (lf 52231030431767) (lf 52231030431767)) (node (lf 1531963) (lf 3506533) (lf 1531963) (lf 1531963)) (lf 8191291231262545068174)) (node (node (lf 42334217805837) (lf 69826572574823) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218610196615) (lf 3358983) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823350956079) (lf 3473791) (lf 69823350956079) (lf 69823350956079)) (lf 5839052823)) (node (node (lf 9346855575561) (lf 2023543) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585067) (lf 3260709) (lf 61027123585067) (lf 61027123585067)) (lf 125907571875973) (lf 16846151899)) (node (node (lf 48929945346057) (lf 140204578791611) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148056213) (lf 3342661) (lf 12148056213) (lf 12148056213)) (lf 129207314784459) (lf 140202833862863))))) (node (node (node (node (node (lf 90119) (lf 140202699612319) (lf 90119) (lf 90119)) (node (lf 48932092846089) (lf 1144052309766652090) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228325431) (lf 3375433) (lf 4228325431) (lf 4228325431)) (lf 129206509461643)) (node (node (lf 40134926082057) (lf 16711999689) (lf 40134926082057) (lf 40134926082057)) (node (lf 10551960982613777399822) (lf 70927023808609) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228341787) (lf 3359083) (lf 4228341787) (lf 4228341787)) (lf 114912858317001)) (node (node (lf 95117487743115) (lf 62129856700463) (lf 95117487743115) (lf 95117487743115)) (node (lf 127005338427527) (lf 3178761) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638307647519) (lf 1277980) (lf 34638307647519) (lf 34638307647519)) (lf 14564384919)) (node (node (lf 9731956877) (lf 66528440279095) (lf 9731956877) (lf 9731956877)) (node (lf 131403384971431) (lf 3260711) (lf 131403384971431) (lf 131403384971431)) (lf 1026937276696404100) (lf 1810525))) (node (node (node (lf 9463472261) (lf 141302345490653) (lf 9463472261) (lf 9463472261)) (node (lf 50029859659787) (lf 114852565098911132447113276) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819292311) (lf 3359055) (lf 12819292311) (lf 12819292311)) (lf 12249124504285601153092)) (node (node (lf 110511187435657) (lf 1117019166727536808) (lf 110511187435657) (lf 110511187435657)) (node (lf 15100797073) (lf 141304359002353) (lf 15100797073) (lf 15100797073)) (node (lf 35738222026781) (lf 3457393) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353737)) (node (node (lf 7527046280383705464964) (lf 132507192058031) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 3375377) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 66526963769429)) (node (node (lf 10182836931263069331460) (lf 1144050661371723958) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3154452497) (lf 3244337) (lf 3154452497) (lf 3154452497)) (lf 113812943986823) (lf 68725718491165))) (node (node (node (lf 4764852231) (lf 1925351) (lf 4764852231) (lf 4764852231)) (node (lf 51129237069837) (lf 69827243728991) (lf 51129237069837) (lf 51129237069837)) (node (lf 66524279119913) (lf 3359063) (lf 66524279119913) (lf 66524279119913)) (lf 52232104534087)) (node (node (lf 9597722763) (lf 16846250187) (lf 9597722763) (lf 9597722763)) (node (lf 1351717) (lf 141303956250817) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 3342711) (lf 106115557187757) (lf 106115557187757)) (lf 1744981)) (node (node (lf 43433863536651) (lf 1657395039200723052) (lf 43433863536651) (lf 43433863536651)) (node (lf 129205167055019) (lf 3293463) (lf 129205167055019) (lf 129205167055019)) (lf 12953575609) (lf 136904298930389)) (node (node (lf 30238247673863) (lf 17249018103) (lf 30238247673863) (lf 30238247673863)) (node (lf 11216124835161132335144) (lf 3522871) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 12101460469257547055112) (lf 8265136760400524181660))) (node (node (node (lf 1122313) (lf 7449927751) (lf 1122313) (lf 1122313)) (node (lf 14832607389) (lf 140204578693311) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 3490145) (lf 136902151184565) (lf 136902151184565)) (lf 131405666967751)) (node (node (lf 42333143932939) (lf 68726792429645) (lf 42333143932939) (lf 42333143932939)) (node (lf 1026919682631073957) (lf 3293443) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7084401006900703232156) (lf 3375485) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16443416773)) (node (node (lf 113810124955787) (lf 13724918087123332661300) (lf 113810124955787) (lf 113810124955787)) (node (lf 103365704237220) (lf 3473693) (lf 103365704237220) (lf 103365704237220)) (lf 46734412128261) (lf 8255168603)) (node (node (lf 118209782145159) (lf 67627146502203) (lf 118209782145159) (lf 118209782145159)) (node (lf 7852236853) (lf 3408193) (lf 7852236853) (lf 7852236853)) (lf 58829979623499) (lf 52232909873183)))) (node (node (node (node (lf 1138823) (lf 140202699514015) (lf 1138823) (lf 1138823)) (node (lf 10330573028832560988168) (lf 68727732084797) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309031) (lf 3490121) (lf 4228309031) (lf 4228309031)) (lf 1053962173398212746)) (node (node (lf 92918464454791) (lf 16175112393) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819095695) (lf 70927023611969) (lf 12819095695) (lf 12819095695)) (node (lf 12819341499) (lf 3244397) (lf 12819341499) (lf 12819341499)) (lf 123709085573321)) (node (node (lf 86321394720901) (lf 69826438291535) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751782921) (lf 3391755) (lf 2751782921) (lf 2751782921)) (node (lf 96114251527134608856891438) (lf 1425454) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16577650887)) (node (node (lf 9731940489) (lf 69826975031351) (lf 9731940489) (lf 9731940489)) (node (lf 105015105872015) (lf 3506473) (lf 105015105872015) (lf 105015105872015)) (lf 56630151028807) (lf 68725718605901))) (node (node (node (lf 11074117765) (lf 17248821471) (lf 11074117765) (lf 11074117765)) (node (lf 10404368998033204142090) (lf 139105067245789) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653869361651826838) (lf 3490127) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12249124504285601103884)) (node (node (lf 7379454317793297612932) (lf 7449976939) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15100780697) (lf 141304358969569) (lf 15100780697) (lf 15100780697)) (node (lf 35738221977645) (lf 3178869) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609906966728)) (node (node (lf 1171471) (lf 140203773485263) (lf 1171471) (lf 1171471)) (node (lf 10994520702001000833034) (lf 3490065) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 140200551833759) (lf 66526426865689)) (node (node (lf 10182981059645553156100) (lf 66528440393817) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 7583686673) (lf 3195187) (lf 7583686673) (lf 7583686673)) (lf 1035945575865450695) (lf 139103053766861))) (node (node (node (lf 79187223900077411688054791) (lf 7315693637) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 51131384569877) (lf 69826975227999) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524816023577) (lf 3359067) (lf 66524816023577) (lf 66524816023577)) (lf 52232104534031)) (node (node (lf 10403045515) (lf 68727060930667) (lf 10403045515) (lf 10403045515)) (node (lf 10773348927599370633253) (lf 9482770506747171700928) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 139100906021037) (lf 3449251) (lf 139100906021037) (lf 139100906021037)) (lf 7852499029)) (node (node (lf 81605370723237347941498886) (lf 17248952529) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 3424537) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 136903762026649)) (node (node (lf 47832447049751) (lf 16712114361) (lf 47832447049751) (lf 47832447049751)) (node (lf 483383) (lf 3359035) (lf 483383) (lf 483383)) (lf 110514274869385) (lf 9298167940976408625308))) (node (node (node (lf 22541666164743) (lf 1958119) (lf 22541666164743) (lf 22541666164743)) (node (lf 34636696870935) (lf 9445881521099734106334) (lf 34636696870935) (lf 34636696870935)) (node (lf 136902151184553) (lf 3195235) (lf 136902151184553) (lf 136902151184553)) (lf 131406606491851)) (node (node (lf 42332338626565) (lf 110016824881924623630630956) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540137479) (lf 3416479) (lf 56628540137479) (lf 56628540137479)) (node (lf 35738356244527) (lf 3473789) (lf 35738356244527) (lf 35738356244527)) (lf 1761367)) (node (node (lf 113811198697607) (lf 139104933028021) (lf 113811198697607) (lf 113811198697607)) (node (lf 1433647) (lf 3408159) (lf 1433647) (lf 1433647)) (lf 11953940565910847266820) (lf 8255135771)) (node (node (lf 963870386017198214) (lf 140204713140459) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685090997) (lf 3522881) (lf 12685090997) (lf 12685090997)) (lf 58829979607051) (lf 69825364418591)))) (node (node (node (node (lf 1409359877) (lf 9371954918370892693662) (lf 1409359877) (lf 1409359877)) (node (lf 7969822186296669536392) (lf 68727329366109) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7986405415) (lf 3293515) (lf 7986405415) (lf 7986405415)) (lf 42336231399437)) (node (node (lf 110512261111943) (lf 15369576617) (lf 110512261111943) (lf 110512261111943)) (node (lf 10671595673) (lf 70926889525345) (lf 10671595673) (lf 10671595673)) (node (lf 12819325099) (lf 3244399) (lf 12819325099) (lf 12819325099)) (lf 123709085573265)) (node (node (lf 112710479126669) (lf 110621361578709332567834670) (lf 112710479126669) (lf 112710479126669)) (node (lf 92919941079177) (lf 3178765) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117051) (lf 1687630) (lf 140200686117051) (lf 140200686117051)) (lf 1777753)) (node (node (lf 1220629) (lf 140204444672215) (lf 1220629) (lf 1220629)) (node (lf 1071961176664260750) (lf 3260715) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 56629748359175) (lf 68725987057749))) (node (node (node (lf 13221798021) (lf 15101272273) (lf 13221798021) (lf 13221798021)) (node (lf 981871590655615114) (lf 1153060609606975708) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 66524816023607) (lf 3277139) (lf 66524816023607) (lf 66524816023607)) (lf 121510062301325)) (node (node (lf 2885787659) (lf 7449960523) (lf 2885787659) (lf 2885787659)) (node (lf 12953264273) (lf 141304358772929) (lf 12953264273) (lf 12953264273)) (node (lf 68723839311917) (lf 3309941) (lf 68723839311917) (lf 68723839311917)) (lf 712789)) (node (node (lf 17043571204103) (lf 140203773452463) (lf 17043571204103) (lf 17043571204103)) (node (lf 10994736881380318601226) (lf 3227925) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 4362592317) (lf 66526426767385)) (node (node (lf 954848893111279748) (lf 13872528070710259515480) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4362444817) (lf 3326259) (lf 4362444817) (lf 4362444817)) (lf 1646665) (lf 139103322218709))) (node (node (node (lf 13355786375) (lf 2007269) (lf 13355786375) (lf 13355786375)) (node (lf 10478164998020038606860) (lf 115457138711704186634747966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94300641405253634983526424) (lf 3539291) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 61028197523471)) (node (node (lf 13624369291) (lf 68726792478765) (lf 13624369291) (lf 13624369291)) (node (lf 99517413531813) (lf 3162371) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472885) (lf 3162491) (lf 139101174472885) (lf 139101174472885)) (lf 7852433429)) (node (node (lf 113809185431691) (lf 68727597867093) (lf 113809185431691) (lf 113809185431691)) (node (lf 7315234829) (lf 3162395) (lf 7315234829) (lf 7315234829)) (lf 1613893) (lf 9150562459341049888920)) (node (node (lf 10256777044239291965446) (lf 2056315) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1532087) (lf 3178813) (lf 1532087) (lf 1532087)) (lf 13490512009) (lf 53332690034719))) (node (node (node (lf 22541129293829) (lf 16040911047) (lf 22541129293829) (lf 22541129293829)) (node (lf 52231030431771) (lf 9445881518900173848766) (lf 52231030431771) (lf 52231030431771)) (node (lf 9150418326558640242840) (lf 3342691) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 122609439662223)) (node (node (lf 24740957888517) (lf 69826572574827) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912192706764806) (lf 3514795) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 35738356211743) (lf 3383707) (lf 35738356211743) (lf 35738356211743)) (lf 5973401623)) (node (node (lf 7600842271574581174410) (lf 1135043461982748884) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4228243471) (lf 3522847) (lf 4228243471) (lf 4228243471)) (lf 112713432342661) (lf 16846135515)) (node (node (lf 31337759301653) (lf 139105067163835) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058213) (lf 3227973) (lf 12685058213) (lf 12685058213)) (lf 120410416455883) (lf 140202833862875)))) (node (node (node (node (lf 4630618117) (lf 12987084341976450695256) (lf 4630618117) (lf 4630618117)) (node (lf 50029859676187) (lf 114852675792889672658419804) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639143) (lf 3440973) (lf 12416639143) (lf 12416639143)) (lf 59929625468997)) (node (node (lf 92919001325701) (lf 16711753897) (lf 92919001325701) (lf 92919001325701)) (node (lf 10671562897) (lf 70926621089857) (lf 10671562897) (lf 10671562897)) (node (lf 16845856923) (lf 3342703) (lf 16845856923) (lf 16845856923)) (lf 114912724066449)) (node (node (lf 112711552835717) (lf 132507192090831) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416524453) (lf 3293453) (lf 12416524453) (lf 12416524453)) (node (lf 106115691307167) (lf 2064508) (lf 106115691307167) (lf 106115691307167)) (lf 66526426882121)) (node (node (lf 46732801155093) (lf 140204310323383) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362461229) (lf 3359023) (lf 4362461229) (lf 4362461229)) (lf 12027736550504451858438) (lf 68725987057693))) (node (node (node (lf 1543577607) (lf 876647) (lf 1543577607) (lf 1543577607)) (node (lf 1286173) (lf 1139548161054572732) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 3424597) (lf 35737953542185) (lf 35737953542185)) (lf 990906280989769868)) (node (node (lf 2885902347) (lf 109412288176133265261412394) (lf 2885902347) (lf 2885902347)) (node (lf 1008893188419813520) (lf 141304224686305) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 68723570745373) (lf 3228023) (lf 68723570745373) (lf 68723570745373)) (lf 1761493)) (node (node (lf 43432789811215) (lf 9372026984762366017710) (lf 43432789811215) (lf 43432789811215)) (node (lf 102815948431499) (lf 3162391) (lf 102815948431499) (lf 102815948431499)) (lf 8657575993) (lf 136903762043081)) (node (node (lf 1237015) (lf 13872528070710259286072) (lf 1237015) (lf 1237015)) (node (lf 7583834153) (lf 3522869) (lf 7583834153) (lf 7583834153)) (lf 48933166948361) (lf 139103053717709))) (node (node (node (lf 11208417415) (lf 16443547813) (lf 11208417415) (lf 11208417415)) (node (lf 12684861589) (lf 141304358985967) (lf 12684861589) (lf 12684861589)) (node (lf 101717107875993) (lf 3375457) (lf 101717107875993) (lf 101717107875993)) (lf 12322920480632667160590)) (node (node (lf 15944059559947) (lf 62129722662957) (lf 15944059559947) (lf 15944059559947)) (node (lf 125906229469349) (lf 3227907) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996946589) (lf 3244411) (lf 103915996946589) (lf 103915996946589)) (lf 16443449557)) (node (node (lf 96217938927759) (lf 66528305913909) (lf 96217938927759) (lf 96217938927759)) (node (lf 95119232770189) (lf 3326235) (lf 95119232770189) (lf 95119232770189)) (lf 55531042054213) (lf 6241869899)) (node (node (lf 100615582834823) (lf 68727731871803) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639445) (lf 3211583) (lf 3825639445) (lf 3825639445)) (lf 1663051) (lf 69825498701903))) (node (node (node (lf 40134925950981) (lf 15503777959) (lf 40134925950981) (lf 40134925950981)) (node (lf 52231030431759) (lf 70927023841393) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094124075) (lf 3359079) (lf 4094124075) (lf 4094124075)) (lf 8781587041621250719886)) (node (node (lf 80999653353768227677749252) (lf 62129856897103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005338443943) (lf 3383707) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956063) (lf 3506559) (lf 69823350956063) (lf 69823350956063)) (lf 7986667543)) (node (node (lf 1140973581) (lf 69827109511271) (lf 1140973581) (lf 1140973581)) (node (lf 61026049810447) (lf 3309861) (lf 61026049810447) (lf 61026049810447)) (lf 125908377247941) (lf 16846119115)) (node (node (lf 48932092846103) (lf 140204578660539) (lf 48932092846103) (lf 48932092846103)) (node (lf 16443154597) (lf 3211591) (lf 16443154597) (lf 16443154597)) (lf 120410282221707) (lf 123710025097375))))) (node (node (node (node (node (lf 141837671120900) (lf 140202699579599) (lf 141837671120900) (lf 141837671120900)) (node (lf 10330428896601853558792) (lf 2072701) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655847) (lf 3408201) (lf 3825655847) (lf 3825655847)) (lf 129207314768011)) (node (node (lf 79790579942186610048679940) (lf 16711999657) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10551960982613777367054) (lf 70927023808577) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8254906427) (lf 3391851) (lf 8254906427) (lf 8254906427)) (lf 123709085573325)) (node (node (lf 112709673787531) (lf 69826438324303) (lf 112709673787531) (lf 112709673787531)) (node (lf 1035927981128999046) (lf 3211529) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 69823216672815) (lf 1294366) (lf 69823216672815) (lf 69823216672815)) (lf 14967038151)) (node (node (lf 114908697059469) (lf 66528440148023) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015105904783) (lf 3309863) (lf 105015105904783) (lf 105015105904783)) (lf 1026937276964839556) (lf 53332555817037))) (node (node (node (lf 11074084997) (lf 15101321437) (lf 11074084997) (lf 11074084997)) (node (lf 50031738740763) (lf 114852675792886373586534460) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454263) (lf 3408207) (lf 16577454263) (lf 16577454263)) (lf 12249052438445024641036)) (node (node (lf 110512261177481) (lf 1117024664419893416) (lf 110512261177481) (lf 110512261177481)) (node (lf 15101075615) (lf 141304359002337) (lf 15101075615) (lf 15101075615)) (node (lf 68723839311931) (lf 3482023) (lf 68723839311931) (lf 68723839311931)) (lf 123709085524113)) (node (node (lf 7527046286980976582794) (lf 140203907735759) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 3408145) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866527) (lf 53332287332377)) (node (node (lf 10182981046451145187332) (lf 1117028512710705334) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7583686697) (lf 3260721) (lf 7583686697) (lf 7583686697)) (lf 118210990497927) (lf 105180088500219139439820828))) (node (node (node (lf 2617434119) (lf 15705358564) (lf 2617434119) (lf 2617434119)) (node (lf 51131384569883) (lf 69827243728959) (lf 51131384569883) (lf 51131384569883)) (node (lf 66524279119897) (lf 3408215) (lf 66524279119897) (lf 66524279119897)) (lf 61028197556295)) (node (node (lf 10403029131) (lf 16846250155) (lf 10403029131) (lf 10403029131)) (node (lf 24741763391493) (lf 141303956119745) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115557187741) (lf 3375481) (lf 106115557187741) (lf 106115557187741)) (lf 5973385285)) (node (node (lf 25840603750407) (lf 17248952559) (lf 25840603750407) (lf 25840603750407)) (node (lf 129204361715851) (lf 3326231) (lf 129204361715851) (lf 129204361715851)) (lf 141300197744825) (lf 123709622493337)) (node (node (lf 47830433718279) (lf 16712130777) (lf 47830433718279) (lf 47830433718279)) (node (lf 11216124825265393434640) (lf 3178809) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 1477229061188665352) (lf 9298167940976811344028))) (node (node (node (lf 13745036271623) (lf 7986798663) (lf 13745036271623) (lf 13745036271623)) (node (lf 8117414155484147122316) (lf 140204310388959) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101716973658265) (lf 3514795) (lf 101716973658265) (lf 101716973658265)) (lf 122609573945487)) (node (node (lf 42334217674763) (lf 68726792429613) (lf 42334217674763) (lf 42334217674763)) (node (lf 1026919682362613892) (lf 3318163) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9298023808194401697948) (lf 3391869) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14295802005)) (node (node (lf 113811198697611) (lf 13724936101521842143284) (lf 113811198697611) (lf 113811198697611)) (node (lf 95119165653132) (lf 3490077) (lf 95119165653132) (lf 95119165653132)) (lf 55530505150469) (lf 6376087579)) (node (node (lf 819742003801809030) (lf 13946306041455445885018) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557072917) (lf 3440961) (lf 3557072917) (lf 3557072917)) (lf 50032947060747) (lf 69825364451359)))) (node (node (node (node (lf 9262121092) (lf 8265145767599913156766) (lf 9262121092) (lf 9262121092)) (node (lf 10330573028832560971784) (lf 68727732019293) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309015) (lf 3539273) (lf 4228309015) (lf 4228309015)) (lf 1679437)) (node (node (lf 110510650499207) (lf 16175112361) (lf 110510650499207) (lf 110510650499207)) (node (lf 14966579343) (lf 70926889590897) (lf 14966579343) (lf 14966579343)) (node (lf 12685107371) (lf 3342701) (lf 12685107371) (lf 12685107371)) (lf 132505178595529)) (node (node (lf 95117487743109) (lf 69826438291503) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825541129) (lf 3440907) (lf 3825541129) (lf 3825541129)) (node (lf 96114251522628260181950494) (lf 1572928) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 14430036119)) (node (node (lf 14026940557) (lf 13798705064517816729654) (lf 14026940557) (lf 14026940557)) (node (lf 855780147877691534) (lf 3522857) (lf 855780147877691534) (lf 855780147877691534)) (lf 43435608825863) (lf 51133398229021))) (node (node (node (lf 13221601413) (lf 15101305049) (lf 13221601413) (lf 13221601413)) (node (lf 10404369013426366930954) (lf 139105067245757) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515577) (lf 3162451) (lf 1515577) (lf 1515577)) (lf 121509793849541)) (node (node (lf 1138699) (lf 8255283307) (lf 1138699) (lf 1138699)) (node (lf 12953297041) (lf 141304358969537) (lf 12953297041) (lf 12953297041)) (node (lf 35738221977629) (lf 3195253) (lf 35738221977629) (lf 35738221977629)) (lf 8265082710607389065360)) (node (node (lf 17043571204107) (lf 140203773485231) (lf 17043571204107) (lf 17043571204107)) (node (lf 10994736881380318609451) (lf 3522833) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551768223) (lf 66526963769417)) (node (node (lf 99516071190661) (lf 66528440393785) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362444841) (lf 3227955) (lf 4362444841) (lf 4362444841)) (lf 1035941177416278150) (lf 121510733389981))) (node (node (node (lf 9597689991) (lf 7852564549) (lf 9597689991) (lf 9597689991)) (node (lf 10478020865789331144716) (lf 69826975227967) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524279021593) (lf 3391835) (lf 66524279021593) (lf 66524279021593)) (lf 61028197556239)) (node (node (lf 11476787339) (lf 62129722712141) (lf 11476787339) (lf 11476787339)) (node (lf 10773348923201055662084) (lf 9482770506747171569856) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 139100906021021) (lf 3473785) (lf 139100906021021) (lf 139100906021021)) (lf 6241820693)) (node (node (lf 81605370723245044522893318) (lf 140753663541456) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7315234853) (lf 3473689) (lf 7315234853) (lf 7315234853)) (lf 17248559293) (lf 9150593986187843240136)) (node (node (lf 47832446984199) (lf 17249018073) (lf 47832446984199) (lf 47832446984199)) (node (lf 168229171806260) (lf 3391803) (lf 168229171806260) (lf 168229171806260)) (lf 14027399367) (lf 1826911))) (node (node (node (lf 40133852209159) (lf 2023655) (lf 40133852209159) (lf 40133852209159)) (node (lf 52228882915351) (lf 9445881521099734106302) (lf 52228882915351) (lf 52228882915351)) (node (lf 136902151184537) (lf 3228003) (lf 136902151184537) (lf 136902151184537)) (lf 122609439694991)) (node (node (lf 24740957921293) (lf 110016382146554406048989228) (lf 24740957921293) (lf 24740957921293)) (node (lf 10846928735012546469894) (lf 3449251) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 35738356244511) (lf 3506557) (lf 35738356244511) (lf 35738356244511)) (lf 6376071255)) (node (node (lf 113811198828687) (lf 139104664461493) (lf 113811198828687) (lf 113811198828687)) (node (lf 7449468971) (lf 3440927) (lf 7449468971) (lf 7449468971)) (lf 11953940565911115702276) (lf 104576584825608357357895706)) (node (node (lf 963870386419851398) (lf 140204713140443) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416622757) (lf 3547567) (lf 12416622757) (lf 12416622757)) (lf 12175328513094859710474) (lf 69825364353055)))) (node (node (node (node (lf 2483101701) (lf 1843297) (lf 2483101701) (lf 2483101701)) (node (lf 1269787) (lf 68727329366077) (lf 1269787) (lf 1269787)) (node (lf 7986405399) (lf 3342667) (lf 7986405399) (lf 7986405399)) (lf 59929625469003)) (node (node (lf 84122371432581) (lf 16712081609) (lf 84122371432581) (lf 84122371432581)) (node (lf 10671595665) (lf 70926889525313) (lf 10671595665) (lf 10671595665)) (node (lf 16845889723) (lf 3260783) (lf 16845889723) (lf 16845889723)) (lf 132505178595473)) (node (node (lf 112711552868493) (lf 110620845065368920025317422) (lf 112711552868493) (lf 112711552868493)) (node (lf 11342766245) (lf 3195149) (lf 11342766245) (lf 11342766245)) (node (lf 106115691372719) (lf 1835104) (lf 106115691372719) (lf 106115691372719)) (lf 53332287348809)) (node (node (lf 15944596496389) (lf 140204444672183) (lf 15944596496389) (lf 15944596496389)) (node (lf 1071961176664227982) (lf 3309867) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 56630687948871) (lf 53332555767837))) (node (node (node (lf 7231862348606289805445) (lf 9445746397716005191888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 981886983952629915) (lf 1153060609606975676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 3293523) (lf 31339772715033) (lf 31339772715033)) (lf 121509793800333)) (node (node (lf 5033271307) (lf 7449960491) (lf 5033271307) (lf 5033271307)) (node (lf 15100747921) (lf 141304224751857) (lf 15100747921) (lf 15100747921)) (node (lf 68723839311901) (lf 3342709) (lf 68723839311901) (lf 68723839311901)) (lf 745557)) (node (node (lf 25839664226311) (lf 131407143362735) (lf 25839664226311) (lf 25839664226311)) (node (lf 102816082665643) (lf 3277077) (lf 102816082665643) (lf 102816082665643)) (lf 4362592313) (lf 123709622509769)) (node (node (lf 954862087519273109) (lf 13872528070710259515448) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7583834157) (lf 3391797) (lf 7583834157) (lf 7583834157)) (lf 48933166964805) (lf 139103322218701))) (node (node (node (lf 10134610055) (lf 1876165) (lf 10134610055) (lf 10134610055)) (node (lf 10478164998020038557708) (lf 115457138711704186634616894) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115288719529) (lf 3178845) (lf 106115288719529) (lf 106115288719529)) (lf 61029271330831)) (node (node (lf 13624500363) (lf 59930564993069) (lf 13624500363) (lf 13624500363)) (node (lf 95119098552453) (lf 3187075) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557073053) (lf 3187075) (lf 106115557073053) (lf 106115557073053)) (lf 102762974726248130400518164)) (node (node (lf 87420906365063) (lf 68727597867061) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926403915789) (lf 3244315) (lf 59926403915789) (lf 59926403915789)) (lf 46734412161093) (lf 9150593986187843141784)) (node (node (lf 87421443301511) (lf 69827377979499) (lf 87421443301511) (lf 87421443301511)) (node (lf 12483739828) (lf 3244349) (lf 12483739828) (lf 12483739828)) (lf 14564270277) (lf 53332690001999))) (node (node (node (lf 40133315338245) (lf 16040911015) (lf 40133315338245) (lf 40133315338245)) (node (lf 34636696838159) (lf 9408965512754617893054) (lf 34636696838159) (lf 34636696838159)) (node (lf 9150449853405433495704) (lf 3391845) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 131405532684431)) (node (node (lf 42333143932933) (lf 62129856929871) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912193109417990) (lf 3522821) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 69823350956087) (lf 3408255) (lf 69823350956087) (lf 69823350956087)) (lf 6376054807)) (node (node (lf 7600842271574514024582) (lf 1117027413064843444) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7449600047) (lf 3178789) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 14832853147)) (node (node (lf 48929945346069) (lf 139105067032763) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058197) (lf 3260741) (lf 12685058197) (lf 12685058197)) (lf 129206509478091) (lf 123710025162959)))) (node (node (node (node (lf 2483200005) (lf 1585337444088922204) (lf 2483200005) (lf 2483200005)) (node (lf 50029725442059) (lf 114852675792889672658419772) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416639127) (lf 3457357) (lf 12416639127) (lf 12416639127)) (lf 51132458639373)) (node (node (lf 110511187370117) (lf 1117024664420122824) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953313433) (lf 70926620958785) (lf 12953313433) (lf 12953313433)) (node (lf 9224227824150619963546) (lf 3375473) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132506252353741)) (node (node (lf 112711552966797) (lf 132507192090799) (lf 112711552966797) (lf 112711552966797)) (node (lf 11342749833) (lf 3211535) (lf 11342749833) (lf 11342749833)) (node (lf 140200686117039) (lf 2080894) (lf 140200686117039) (lf 140200686117039)) (lf 48934106505241)) (node (node (lf 29139004465157) (lf 140204310192311) (lf 29139004465157) (lf 29139004465157)) (node (lf 3154485265) (lf 3522863) (lf 3154485265) (lf 3154485265)) (lf 12027736550504854511622) (lf 68725718556749))) (node (node (node (lf 4764803079) (lf 194620672491620) (lf 4764803079) (lf 4764803079)) (node (lf 15944730714125) (lf 1153060609204125884) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953542169) (lf 3473749) (lf 35737953542169) (lf 35737953542169)) (lf 990904631520952460)) (node (node (lf 5033385995) (lf 16846282987) (lf 5033385995) (lf 5033385995)) (node (lf 1008911880251736216) (lf 141304224686273) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 95507501207548606221221916) (lf 3252619) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1794261)) (node (node (lf 43433863553039) (lf 9372022478413690945710) (lf 43433863553039) (lf 43433863553039)) (node (lf 129205167038635) (lf 3211543) (lf 129205167038635) (lf 129205167038635)) (lf 11806492703664705601592) (lf 119311441666201)) (node (node (lf 17044108140551) (lf 13872528070710125068344) (lf 17044108140551) (lf 17044108140551)) (node (lf 7583637521) (lf 3424567) (lf 7583637521) (lf 7583637521)) (lf 1477229061188665412) (lf 121510330736797))) (node (node (node (lf 13355901063) (lf 15369543845) (lf 13355901063) (lf 13355901063)) (node (lf 14832345237) (lf 141304358887647) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297257) (lf 3408225) (lf 136901614297257) (lf 136901614297257)) (lf 12322920488879339945998)) (node (node (lf 24740152582155) (lf 68727060930637) (lf 24740152582155) (lf 24740152582155)) (node (lf 99517413499013) (lf 3252619) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100905971885) (lf 3277179) (lf 139100905971885) (lf 139100905971885)) (lf 14832804037)) (node (node (lf 113810124972175) (lf 68727329300565) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460059277) (lf 3375389) (lf 103915460059277) (lf 103915460059277)) (lf 46734143692805) (lf 8255152219)) (node (node (lf 118209782161559) (lf 69827243630683) (lf 118209782161559) (lf 118209782161559)) (node (lf 7852204085) (lf 3326271) (lf 7852204085) (lf 7852204085)) (lf 50033081294923) (lf 53332689936415))) (node (node (node (lf 22541666230281) (lf 16712081639) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551816850382935736334) (lf 70927023841377) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094124059) (lf 3424615) (lf 4094124059) (lf 4094124059)) (lf 8781650092566125297806)) (node (node (lf 81000833945388945089052676) (lf 62129856897071) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100616656707719) (lf 3408135) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576082975) (lf 3539327) (lf 34638576082975) (lf 34638576082975)) (lf 103367511432038939215052822)) (node (node (lf 1140973577) (lf 69827109511255) (lf 1140973577) (lf 1140973577)) (node (lf 91277957943849737030778894) (lf 3326245) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 117111747289221) (lf 14698504347)) (node (node (lf 31337759285257) (lf 1144052860663447770) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443154581) (lf 3260743) (lf 16443154581) (lf 16443154581)) (lf 129206375243915) (lf 140202833862815))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x288c29f848904ea37c274ec23f0166006c25884b5094e03f458a8b191c9f2b5c56f8b55166a380270bcb1516322b5c56f8b5517562cd472783c9079a380670b81ac9beb08fc059801b06aa37d41e583dd1c0137d674d89ab035a2cc459c8ad715ce30bc66a8cb51d3a208c62f8aed19ce289c5118df512ca12243b6883b13d53a761018e77044e380274dc7270daa3a664118d5f144d3a5e1f486d5035a2cc456b8bab185e0f3c11386ba9d2b12245104e93966e3a466b280069d1f2fac1438b7395ea2dca6bdc88d1af53a3627a81c9050d3a2e411881f0d921f540d38e898d763a1e5988cd7185d36be492891f1b5d3a161e78b3119ae2eaa741c925123e211a740c0a91a1139fe1e083bb1a3239f644c8d0898b3336c62c4e7b912e344273cc1ad16622ce456b8ae716aa32d411584891bf139de38d87270d7539d66848e73913239c61e08d189cdf06f41064e6d98d2398429f4e6b8d7606b4734c76d07d22882733c1ad1ccb122436a8a209cc7318c595cca7165538ae7158b2a9cc32be45f64b8b994e2e2a72fcad7185e1aea6c6cc651b1a288a704c9211c11397648d88469cb7381468d4e438f9e390c68c4b9d99ea2e72711ce230a7d396604c800e9c9f2a6472c84851c9d396654c8e57079e06b424487270daa28846af88229caf0f2c1ee822f0a7e1f5472acbed103e2be46344e2397da388c5104e01953237cc13682751c01394e11783cf1ca32d5c725ccbf175d380654c8e4a9be714fc7008be515da339c5118df3144d393e13a822f079e1db41f48a2119ce2bb462f881e9c9b2c6456f8b35162a2b5c5aa822b045a0f2c35b81ac9be31ccc40e8c5f15da339c5118a270eda255c6f84e4b9c8e38ca724cca71949391e6d28897113234446848731089220741068e459c523182721c7e10fbe347c68a892714e5245e4eb89169c8334544938d189c7f137426583d69c7b0fa45134e0187ba0fa429f8e01144d2aae5558d1a9be71db46f94e3b9c6a346a71cc53f1c6f2fac57a8c65104538d67028e33876e3462718c26f03ea07dc717c53f103a2fac716cc6718c938ae6538be89c0b22647024e29999a2d32713c7f914e229d445f8a029c4b2be45c74e2395f233c2710c9991c21387e67a8cf29c3b276c3b6822f16ae2b7c5d78c33079e067435d4e1b99d2339a70ccb1516322b5c56f8b55166a06940d383cb1c2f1adc117409b8136344270acca5194e318a709ca711a3d357e6af8ce69c23274c370885512f1383e3b886d90e021b0a706c097001d382e4df8d1a9c13246c703c88b108d38161d78d089c07295c52c8863131d38066738ce917c937fe2e48d109bfb106c1eb4dfb814634226fcca211446212c4b24df794b2295c47d898e9beb288c51389db13b20fa46f9c6d51be308bc0d68def96aa335c5984ded93a621b46f5c855108d37a6210841b14e134d669a89449bcf1fec49c81610d2a1a026f2c3631a15371e47989011b8e0e526efc997132a264c1eb86c31bbe211a6e8c5251ba137263fc8dc8873334a430680d7073137664f78dd88f571ed43d586c29bc71fe44ca8a709bb725a46ed8dab132a29ba6f0c7fb127229ca6efc3f710ae1baa6eecddd14e229b42958dab07ae25a44e983ed146d377629289f114e1376e4b589690d8636ac6ecc7f514e5133e27084cf07ad375e49789ed14dd1d1639c87449bab22144438d11010634226e9ca6d14ea27c46e8c52b07ad29964b48a3e94c7299453183969b9f065c0cd8d669b9b156c2ab8d67800e359c35d4dcb90e216c26e4c9950e25371e0b08d148e8b1d143614dc5895e12941e74dc38aae16fa6e0c15902a6003a6dfc12d02c20a143f78d149b7701fc0408dba9b0b223c4468d849b7b01ec03c8dbb9a2236e644d8d089b6f21b431e8641118236d642b88469b6736a46844db19106253c48d8daf911e211a6d6c891110a211a6d5c92f126a211a6d4c8991a35369e68d8da5912e22646c24da392a626fa6cfca27137e367c6734da196c2367e6748cc89b3b00dc0074d9b8a3e34326cccc5f1b2f33a460d4d9582c2064a6c9c9f1146d364649c8a749b1f2d9c6c6cc6719dd362e34b881b1b131f7c68a4d87910622046c2cd09010a34426c1c88d108d36064a78d189aff34646bec929129d35ee44088469af331cc41f4d4b8f3a352c3668c2f1aef335c6564d75924e253a6b9c89d1a2135c63fd88369adf1ea43614d6d800e2b9c5724d6b8fc220826b4c82110461f7c3cd8d150d16344a6b3cc351acb32645704d6394da347a6b0c45708c20f5a6afcce918bd357648f8d0c9ab7317c6accce916c1355e4a7888f1106211c48e891f123634546868d1f0fbe052c54282851aab20846a9cb6b19ea31726a8c46908be0f5a6a7ca9d137d35362b886408e6f1cdc3a186c29a971e2c3cb86ba854b0a946804d498f3a208a697c82310421e5c6974d4789e22a3429f4d45810a083a366c6cd12cd350e082833906cd35062fb863c9a7f13bc3ea8227050634f6142804103a534ee37483ff12ed34e639789b49a6f0ef41d582fd9a120bf46864d3591b6233c41f4d338d0a15d433c8d318bf2003a697c7d10fae1aea696c72f0b7d34ae6848d0b05b20daa694c0d10c19198e32086630c7d349e33c868101a2182a692c6810d061a2c3054d23937e26d420589909a4317242df803f0b3d) (q (ReplayFast.packedGroup 6 0x6b40be8b3115ae2d545d5822f079e1f54201881f18ba2bf45b5828709d6141428485531a1a347c2328e1707ad2d7639383cb044e06b47438e76963708fc68281a71a1e0a6468382ab1a0609d468b80b30036036c68e817d03022d7458d847f07c60d4425f8bd51c9e2f5a5aecd05042e06543c287950ec23afc1338e770d7638640e187db0806208462e8c6115fa2bbc5b58b4d050e083424283dd045e37bc5ae4b1b9636208c62e8c5f18c22bf45768aef16d6339c5a684c30fc209bc3ea87db041a0f74732822f16aa2d6c56b8ae7166233840d686d51d362884733c8af13d539961e68ec6898737c42618ad716621c6c5ae83dd07d2083451081bf0eda3936003822f1d422b7258dc72716361f5475e8e76963707dc40f8c5d18be2bf45768b6b19ce0a1c58d848507d228843b68ea89247247449188469b0734646888d15129e24744918d829c33131c26983d69be30704143840504192d761e781ad175e1adc56f8b57045d1c6e1e58e6689872b547348007090a06fc09a8286845b2f5426141a781b608fc6828275034e08ae68e81c587820ed41d483bb1a32342c6868d0909c60da41b5833b05b23a2a0d3c53304ea05e468b823f0166006c0d381f1058609a472683b50302040c3cc822d18c21c6c577847f07c637c429d8b4d04560f3c5aa8b5715ae2b7c5988add035a001c39381c4845b207c4118767045a3a9c73b4999997e30ca38dc79918be31846328aed15de2bd46738b4d17d6266456b8b3116ba14fc242822b16ae2b7c56e8baf1866001c70c819d1cd61c6c70ec1c7041938662428b1b079e103c1064b5d8f32266456b8b3118be2bb46738433087e06b435a86b70daa3a6c1168a2111a62d742448e1d1d9926665aa8999079a08aa4cccc6515ea2fac62f8aed19ce2d54734822d0796121435b8e7909c3113429f41c5838a08320d3c2751a2e08fc68280b30036340c70c82951a0e26641da817d02061e642708c5d18be319457e8aed15ea2dac6738beb1cca13f40d34e658a7e3b241ee87d50fb606945988ad716aa30bc1178e650d75069e24284f51cd22b5c59881a5034e0fa435b8a27144208bc4698b5d1d9b27ac765caeb19c539a65aa8bab045e39a41e74ec98a7e0a1c1ee8409034a2cc456b8ad51756001c1e781cb1d8f122474b8a209d8b24a46e883909d870cec760c88f1d17220c4234999847e341468182951a0e006c05982751a2e085c0ca80db094211fc1f18df104ce06941e78785166213d456b84e115aa2d5462e8007045e2bf409a81c90faa2dac14344e19d161f6c40f42759a2e08fc6828217032a036c68082af1a1e2664133827514f22a8454c8a8d1a32347468f84e3099e1384685839d075e3acc6868d0903160be47234e5b984a33d46024da58ec21b3c56a8da515b938c62fa863c84eb08fc682819501b6085c4cc82671a2e34041548d03055e343c14b8d0704ea347426784e31a16138425080b3003638c436787611d7e39dc35d87db104231846328aef15ea30245f583b7073a0ebc68c8d0d1a120be472d818b0d461a5c3548e471a2634546888d1f0c3e162c27e85c103fe14fa72dcd0b076e346475d8e5a9d0b3a140d64ebf8ec21b3c75ecc2f1866369656b8adf16622d5c6d24e319a16341414b8d07055e343c1548d03076e0e741d78d191a1a342417c8eb91046319457a8beb1c62062c7238e5b9a3e13f429f844d1cb5391e6e88929072d38c668583b71a323aec68f87e109fa38c429f844d1c8d3aee5528eb29d731cc43998e9d9d3a3442702c147078d09d670282749d6f346475ac44d1d5f11246d94e2389fa38747114e05847e02cc00d87950f321d8407f8b1516322b5c56f8b55166a369611783cb0359266611f8d051a020a5c68382af1a1e0aa46818d170166006c4cc8aa1153e346468d8eaf14f22a8468c8a9f1a362a3468f8e5d0f0a34047598e051b1603f46308b1515de2b5c5a68ad51b4a06fc0034eb39b6234241d18d7d1a193ac6042820c9b4b36941064e5d889239f2490c9211cb93abe68187311cf5266611f8d0504ca340414b8d07055e343c1548d031332345a756cd0b1a123aae16b836a9d5339dc1178ea798663a8665f8b569b23201c6c84e9d912e346a723ce471a35395e66b8cd496371c9c39981ad16622ce456b8ae7185e32d473b876d1bf126663c2823f0166006c13a899908fe0f8c1a880fd09862c6c64c8bd89be30f8c23f8df0933308fc682878504ea34743e087b10d861bb400d89991a361134399882318c231945778af519962fac29f84f51d2e26fa71ac6a91a21266600d80b3047e1e1468282751a3a1f043d886c31c6a342c07e8b1516322b5c56f8ad516aa2eac59a80071d3a100c4cc8e57104631846328aef15ea30245f58ea1035a0f3c36984850a7e11240ff8ea59a123a8e44e8dfe9d43208c6308aef169a06fc1ee820d00da01bc74fcd731a11395e3c287270e6206b46888e5709d613f427c8d1f1a1a2a8c6eb8dac9d3b065474e81ad0d6e1c9c117882308f6121463283d715ea25b45f5853f085e112420082d51a113a7610b83d91cae0f5c27584fd09f2347c6868e1793e20cdc24f4e0197560f3a6fac3cf1be32eac5d78ad715be2cc45ab8e0084eb08fc059801b1d3a385c07f80fd11d63a6c6fa8d1b089a1ccc4118c5f18ca2bb457a8ce717d6) (ReplayFast.packedGroup 6 0x345456a8ae11b4a1c54390872d0e6a2b5c5718d11166230d43468e6b0d7620dc68e875b0fee138c3618d0b01e635346894e239a1e08fc6828ec70f4e3b1c7678ed11a0e130c68f8d0f09fa26ac73984a10a7e2f8c57e8cf317ce2bbc5a68ebf047e341458dc0b300361c6c6f983b51a1638fc2018e971ae2388a38dcbe515da339c5f18afd16d608fc059801b00ce2c6c38d4d718d9e1d846b84ebf847e02cc00d813504d605ec1398007041a2b5456c8add0d922b5c56d8adf166232ec5ab81ad07920f2c11786b90eda380a739cd0f1d9e11246848e731d8d35c675f86ba98af05f476344c3847e34147638d0f09861e9e3d38d1c96ab1b544df47a789c60ed468544c39da2341c7678ec71a1e069c40b823f1a0a02cc00d84c30d9e1d8475f8da50d76001c0e180671ae213ac24284f509f237d41178d0d07ba0fa45aa8ad718ae1e9c0798d0b1c7e0f0468c8ed712f6265c68d8721137208346ffccd116a3319c5a84d719da2341c76380b3003608fc2618da5000e04d476780670d9e1d8475f86bb0942343c6f983c1089a34646b88d1a9be7070c29f8be317ce2bf45778b6b169a0a1c377820c9ae33b3c72e8d0e89873b3c68784c3089a39fc68d44c39da2341c7638d0f047e3414059801b0986121427a84f91bea34341ec83c1076a0eec68c8d0b1a123b4c71f44c3847e341413284a11da2341c7678ec71a1e069c059801b0a7e2f8c5f28afd15da2dac6738df31daa344c38d84c30d3e39c2261c53f17ce2bbc5a684c304d604f46b8820c898714fc5f38aef169a2f945768ce717c62bf45b5826f0e2a37fc3e7883684df083413784c28e3708fc059801b00ce05ec0f98007050e2b5456e876715ae2b7c5988b570e3608ba76ac23f1a0a3b1c68780f311be342c68c84dd1daa38fa6b8cd150e2a35c25adcc5b16b53b5e4948a751056253a73fcec71cfe343a6f9ca23091237ca76ac3a9077634346848ed385f23b0c7624ed1834e08fc14d8d049b7736ec68c46a58d4a3442767c1a7047e3414766c2ad1a053b261dd8d089d8f069c11f82b19a0a0ac46804dfd87da12346fe4ea78ff229c42498e269c2338441fc89d29d1f13f46ff8be317ce2bf45778b6b169a0a1c6f881f51d2e388a6ffc20303ee147e747853e84eb33d45b541a7847e345c13a81a714f237fc753851f1a322a6c5448d1b1a3e346468284db1c170efc1d68d091c163432743c2271b9939ee6d689ed146e27344b68e7a8a3f09d4753823f1a0a065406d82171bfe136c13387c31a2603cc68587c10f621b0c68b82ab034e29e40bc836b06d23a1c68d8a851a3e3b1c68483a51a1a147c494833b0aa6253c1f7847510b210844238dd31102201c3574ec785b20b546c94ebd885e113c2a98d0905aa39e2754ccbb131d3a1e11f82751bfe341406d8e869d4f08fc6828dff034e09d468b80db1a3a2a545488d191d0e346a750c22f1d4e1aea74dc42d1d17342417c8d0c9d0f222c44c887f1a12211c1d883a51a16343426b833b06d139f640d8c5d18c22bf45778b6b169a37c273dce790aa539de47989270cbe345270bc5c91cf537fe0d382751a2e343c5508a9f1bdf34646f78d1a9bef274c5178a6e9bdf0eec73e4b5d95ba001a58dcda5000d069e13a823f1a0a02cc10b801b032a036c0d38d0f05560a646818d071636136c13387c31a2603cc5ae8def1c2e06046828195042e343c26d82670f0a345c4118c6115de2d346858df70fc209bc68f820d155239dc28a842f0aa537de0ca82171a0a345c68784db04ce1e144118c6115de332c6048b4d18ba2bf46798b6b0f821ec436186ed0f8637c474b8df507b20f74106826d037e001c56c8add15ca2b6c56f8ae719762d5c639822f0eda37fc68c83bf075a37dc4df8d091a1a347c68d8aa91c17147c23685529bff342c6878abf06d20dac7278d0b1a26343c6888dff0ab23a1c686833707ae145c2a9845b1c153a1e1d28d0905b2364c68f8a59121e242441f4d939cf2154c2368d6112ee364a73cc5150a360f5a6f7c23f1a0a065406d8217034e343c58d84db04ce1e1468b827516ba208c6308aef169a1f0c68980f31a160a6468382ab1a0611ec6f787e104de347c0c08e779552083421785530a3e146c68683d7074a39a668482d506d537be00d823f1a0a2c6c0ca80db042e069c68784db04ce1f043d886c30dda0a6468383cd1d2e1214244847b07961e1468b827516ba208c6308aef1996302462e8afd19e62dac1558d030166385c14381f303ea06fc0038ad515b22b5c56d8b31197606b43698dff1c9e34641df83ad1a1234346b08def1bef26fc6fb4e4f912e382a6c8cd911a1a0e946dc4e1782fa09d26f7cd1f1552147c2a94d91957e1a3c5eac92b129d2d7613a8b1b047e34140ca80db042e069c68784db04ce1f0c68980f31a161f043d886c30f0a345c14c8d070556340c059801b0e621ccc0fb8d1116ba2f541e483d91b221f547544d919a362aec68284db103e317457e8b6b19e6364414384eb0aa6116c23683d71a120e94686833706d1364668d8abb0dda04d409d813d04e2001c6868d1515b22b7456d8adf19762d5c117876d112e34646fb8d1f132a147c6c84bd5803608fc68b8d05034e343c1558d030532341c5ae8b1b0e66346c55d81f70e4e09d40ca80db042e136c13387c31a2603cc68587850166))) (q (q (ReplayFast.packedGroup 6 0x2dac5e78ee5050a1f7c68a868b1b29335638a872f042a3444387869d0bb6064c2ba8dc097231e143a08b9119aa08540de8e229a5f342468b8d071a06028c11e878507ba10bc11f801b032a344c3e280e50d7a1b1436c81ab042a2cc45998ad715b62b5459e8bab185e2f24003803903de100c22a83cf1dae2dac57e8c5d1046207c3ea8b168f9b1c043858214816b340468185391a12028c6838249047a1e1468b823f0036036c68e8e090f9202d43e386c10eb61dc43ba87cd09ea102421a8d1b14e2208c62e8afd16d62f3e141827f0fbe04b468a868b032529c61ee8ee91ae51f3611f8d17085e34046848d030146279c68c860f1a160f7400d819501b634bc3e6845513562c5c4118c5d18c22bf45778b6b19960eac6868bcf0daa26d44bd8a711a3e38fc6df81bd0326085434e874e94e329c45368dd107120b541b34bcf847e006c0d58b31166a2b5c56f8c2f16321aec08087db01620a1258bc6c90e323b9a3e6c23f00362f1c5e48ad715b62cf458b8b33020206ac00280b10d6a1b240e98e7e816b183c6808d091a06028c683878507ba10bc11f801b032a036c35e86c50db206ac10a8b3116662cd40de8ad715b62b7c5d58c2f17922c6408080b1016a1f3420184f503de09fc02b8b6b03262bf43458c5d1b12207a3e6c3cf08aa13bc13f8b6b16da2bf45768c5d179e122c4ee88230e321aea3e4c7cd0d7e1f22704cd071a2e35f611f80fb1a2638cc4f3c6a31132223c441889b1a36211c688894f0e5e246c6ab84fd1a3d14e66838d010f0a0f7468b823f0036112c21889e71a362a8454c8a8d0a72346468e8d1f1afa1d6c3b887750f5a344c07d8d0b1d9e225c6888ee91c0e362c34b8c5d1a2a2bf43ef8b6b050a052c68689291ba229ca703ce09129d35f6681823d07ba10bc00d8d7d1a261f1407d86c50db21b8468581ab13a62cc44c9899711162b5c4238bab13da0f3c767847b07ad35f63de86c30e821ef435186c3132a274c4b4887f108e246c4a749e79a0e34043c2801b13ce1d6c6be87ad1a2603942258d1b07ba345c1de83a31a32343444b8d111dd2208c6308aef18123b544a7886d123e381a774c6c90e2e3b9e74481aa9afb279c3b986bf047a340406d8d7d0f9934be00d84eb09de13f427c83cf1a3e34345d58bb314e62b5c57388f312722c545988c371a2a04040d587df016e02c43648d2f0cbe3b7662e8db599ea30926bec3bd0746346468686a3129e18ec436891f1b69279e2258d1b0862340c11e878507ba10bc68b823f003635f44f386c30f8a1bb43a0860f172233541d78edd0d92207462e8afd16d60a0c1428ee581620104771c1011dc3001c58a8edf99ae2b5276ec01b03562cc456b8b3d175630bc1e78d3f16d62bf476dcc5d103d335627584fd09f2347c68689951bae274c6f68a2d14dd2e463e787e10fbe347c68a899513a628b4536892d1bd9279e503844b1a3610c4124878507ba10bc11f801b0d8a1b6437087bd0356274c6898b3110de039407d8ad715aa2cf45c88bab185e335400383cf09de3b5c5b58b6d15fa2bb462e8bcf077a0e8c68c888b108e22ac40f83310fc21f544f3848a9daf13bc76b8d3f9a7e1aea6bec249047a34043c2823f003634743e387c90d8a183c0d58b31166a2ce456b8adf15ce2cf45d58b19196a0f3c27783af020200140588d7d15fa2dac13f82851db31bdc0e94d7d99ca37e41de83a313b634646868d1f0d4635f276bc7db03960a0a76acd131a220ef41878d190b92171c34b8d150b1e162c6e64ed38fc213f4711ce23103d3b46681829d1a013b3e4b684df146d3b3626f82e69c2b38544114ec789d629ca72ecd0f1a0a37cc132844d1a3611246848e5d1a32224c06d8887076e211c685836907563afe19d8d0c9d4f2264443889d11263464688884711be22ac4118c6118c62bbc5798c09194a3a8c2e389450da6156443281ad107e2cc4747ccd718d50dae1b58d0a9cff09fc6a988229ceb0da46854e738da6208c62e8c6115fa2bbc5b58c0904fe01142e04e658cf6345272cc8991c6538fe3f084fd103a388e6a982829c1b02c413f4df39a0235c668282a91a05315e0458e0c933f341468082971a0d1e9e0ab800e8e37023472c426f876e0e7468c8d0d125214bc539423f847e34140d382b304dd130e3a2845b1c410a6e73c899f1d4d09be0d3823f1a0a085c0ca80db1a1e3b1c261883304ce1e9c11f8d05032a036c10b84c3034e20cc13384a10536341c7678d0f1d8e39fc68d8e2314f202cc00d8e3f1a3e13f429f871b17c62f945f38afd15da2bbc5b58ce7169a315c6f98d711d1e399413787670e5a3a8271fc4c3034e343c7638ab11ce1388e2268ecc9b5f38fc68544c39d8e343c0d3823f1a0a085c0ca80db1b5e08fc6828d0f09863b1c7118d1b15261e9a711c23f1a0a343c7638e230f4d39ae43f8e069c4708fc68281a71a1e130c7638a81152e347c68c83b50752342c68684dd1ba238fc4cb8ed69a83350468a44c39d8e343c0d3823f1a0a085c0ca80db098636be13388311b4b0f041d483bb1a9b34644a78d0d1b5e342258dc44d089239d468d44c39d8e343c11f8d050f4e3b1c7678ed11a0e08fc68282651c46346c687844d0986347c27e84a10a7e2f945768ce717ce2bbc5a68b1b0942069c11f8d050166006c06d813504d604f40bd8007041a) (ReplayFast.packedGroup 6 0x17042ac862112ca289a051c05f1a1e279c44b8d011a06345c1de8d0901460f7466a829d1a0e0aa4682824b0a6e006c5508eed18ba2bf45b58d01047e036c1db83ab1afa343469f81929c0b221c449874d13963b344234cd59a02340c68b83bd1a12028c55083dd047e006c06d829d1a0e335468d84350552341412580e51dda31746308afd15de2dac6048ccb0a6e0eac6978d0d0fb61f7c3f087d51a7e3b9c68a8b1703261b543698691136a34446968e0510ce2b5c65c8d2299ab34245508d0307ba08fc00d89ab110e224c42382a91a0a092c0728eed18ba2bf477b8b6b19aa0eac3e787df0fc2343468a8d1f127227b477a8a6c94df29bc68f4ee595ca316c6394d71966a32fc58c4d4195de30242e44c919a82344a44bcd1913ce340402f8d0f01b6225c68986a31b6e253a44bcd011a2e3b946838d711922342468c88991a362a7c44b4e599cb23432648c44b1a36036c6808d1901f6342c6488d03085e065476b82151df2347c54688969df339ac48d89ed14763b3c51a84cd13820f5c2128a6e9def13ac27e84f91a3e34344f68dd71deb270451a4ed78e823b5a648cc911a053bce5b88ef1994e30aa777c6d30b813b9614e8d029daf39ac3a689cb1d9b1b0c4f98a349923025c0518c571a12112c68d8e6b11160d041b38ecd06d1279e68b8d0f1a3a279c68b8df304962a646818d0107ba08fc00d80db077a14dc1db83ab1a123434051829d1a0e34fc0c98eed18ba2bf45b58c911afb340411f801b01b6344c5e7868b1dca34543ef82849923006c1ee8a9904963bb46318af3194a317c5768ce718ba2bf45b58249047e039446f8a271446251436a88b303562cc459c8ad715ce2b5459e8bab185e324465a80071dae102421a827f050625940a487e11af93bb640f88230dde1f543648ee69a7f04b40b08d150fbe207c6a9828493cf34746878df315323b4468388979a32340411f88971a26279c684844b0746346c6868e6b123e1a8c4a748978036092c68c88971a22381456b823f01ca03ec69f4e0587ba2c1459881ab0d921b4c4118c6115de302477685c89a7f346444b8d1115aa001c69f86c90da6208c6308aef1812172401f85be9a7f30bc5d58b3d0a6e34641ee81ab16662b6c5d18d3f1046317457e8b6b1dae10242188e0504fd3b5e76b83ce9a7f30bc5d58b3d112e34441ee87171dd21cbc3ea8d1b103e226462e8d0915fa10c45b58d3f079d3bb62df830f007e021a775ca211cce289a76fcc611137333460448979136225c684844b1a35362620284ef079d017e687805f1636362276ac397072a0be419b83d69d9315bc749c0071dbe2fc2711c3cf0be62ebc65f8c129bbb0b644234d899a2e343c02f8d891c4639c43c283dd1132346c54f8ddd01e203746898a9f0036226c688872f104631845778c090302369472e8e338d1234526eecd1b0f0a006c68281a50f862cc46898ad701c22b546358ddd000d26564ca8d1e9c47345c3c28d1d1c4608f406e87c91c660f0454c83dd003634640c08da50d361a246888d150e5e208c6308aef1812397273fc7dd14b539762e485c70da6163c6ab4e599106223c423891f06760e4418b83669c6736a47384e239a2e34743c28d051c461efc3d786c307821bb430783dd0036069459a8adf191a2cc456b8c2f1756346444c8d1b086a0f3c2538d191532223c441889b108e3444455872f1046317c6308aed15de339c60483b51c66277435d86d303021722719ca211446212c4774e239ce20f7400d81a516622b5c56a8d1301c2001c68b8c6b1a3a2a643c288991bba346a704c68f1a21377644788831136211c68888ab0e5e01ac4118c6115de30242e385c90b2a156441f4d8980be3b246874d7d907224626b9ce1f17c5355e74981aa8d531a242fb863a80bf343c6808e5d047a017c0f8844d0892346c68482bf1a1e355c06d88991a32221c4498847076e342c354815d06760da41b384df099a0c5c1eb8529071d35a66308c6315de2bcc6048ca501b6221c4498ea3108e18844a288f3075634340ae833b06ce0c5c1c94d57847a2e4606d853890f30f3c5758bb48a73343c44c88871126396468c88471a1614e4354c3ab1a1914e60ae833b06d20d9c1fa831709ce148c1c740b58e360c7c1a0836680bf397468b8d0f1da214e4684805f15422a7c6d48d1880bf340468185391a12028c6838785085e036c05a8b910d7e1b043ad87710ee61dd43d68d1301f6342c02f84eb09fa13e468f8d0d14e636ac16c8323070a0d9a02fcd0901ca340c0518d0707ba345c11f801b0d52346402f89ab086a2c5c41183ab18ba343457e8b6b1a5e1f843ef8d1f1a2a058449c8a6d14e61a0c2958879134d34be14182850082001c56a8ad915ae2b6c5988b3f03561ad40e9405f9a12341c68183dd085e065468d8a711046317457e8b6b0756343402f8cd50fc21f7c68f8d151272271c5364cd585060a14204804108aa001c76f8bc680bf341c10a81bd050638fc13f87df1a3e04b468a8ddd1272265c341805f03dd1aa668180a307ba10bc68b81951132346c58b8d571ad21aa434b8c5d0e9e345457e82150fbe2dac0de8282972302d46808d030a7234240518d070f0a10bc68b823f032a35f469787bd13ce1b0c68c8b911a3614dc3078d011a06028c217823f0036065406d83ab1a1a33544118c5d15fa)) (q (ReplayFast.packedGroup 6 0x3fe3428e30815325b426f8a3e80bf343c29e8d0f1a2e017c05180ff1a2602a40eb8179034a08f416041a59a26341c1da828907ba08fc00d80db1a0a069458a8b31000a2b5c59e8bab185e36241ca8b6b15fa301462e8eed0d9e06040e28da51a3a1a6c34487891a22345435d8ee90ddf162c2e3439584fe0a142048ed8851304ec09e8bd483af340c2178195052a34140778d0b03ae2a6454f8a8d1a3a346c68f8ed71df208520edc12d027e34342978929072a0cec73541d781b6340c14a8d0501ba092c1ee801b03ae31845778c0903020eec6d28d090d361a246888d1515b639720ebcd0307ba10bc0ca8823103e1c5436487cf0dde085477381db03ae0a243ad87d10fa61b0c68a8d1f0d12249c32086810ae2372a5eacd151a1a2ed63448bd496372ed435d8aeb187102a66878d1700be028c07f8b1b015134c65718c9797620f3a599c3d7099e25b451f4b17800e053c56c8cdb163d02a66878e711a06344c1ee801b01b60ed41dd8d090122027400780af162a092c0544b158036040c6b881a491332b7c68a40a99a06024404e800f015e02a4688806507ba2b6c44c8d1b153e208c6308aef18122b7c72e8d1495bf1a2453a4adb8e5e36a253ac6410c7a00a46984a719a822ca214bce071a3d03fe68b8d0f0146017c11f801b01e203840798297163603fa22aca751a3d03fe68583dd034a2cc456b8ad5000e39c40ca842f1a0a340c14a8d07026a0f740d28b3115ae2eac6c48b3315b62f2461783bb1a1203fc5388a99153e2a3468e8d1b08aa347c2718c97080628ec4f883d694e3341c1ee8a71162903fe09a8c5d15fa2dac142827f0fbe00f468a80ff1c123692538cd071a060f7421781950e2a08540de827f16d62bf462e8eed0f0e2c5c5388d1a852f028c6878e71014603cc68580f101c2017c68b8d0f047e006c06d8eb5052d0da64f383ce852f019468283dd032a340c0d28b3115ae2b545d58c2f000e00e41dd8d0901520274688800f052a341c6c4813501fe0a5c54c83691a390a5e58a8eed0f0e3ba207fcc5d18c22bf45778b6b18120a1413f87db0faa012435d8ee91ddd028e14b80ff1a1e028c2248d0903e2340468b80db1d6a34645508adf1a2634fc6838e3f1a2a1a2c1db8d0b03260afc0ad815509c63aac0074d3f9a262a842248d09089a346c0ff82031a0210bc00d819501b634fc125882318ba318457e8aef184a30241db8d0b166a34541d58d0d02ba064c34e8d111d9a02dc0588c971c1a197c3ee8d1f0a5e3b544498daa9c1b23cc4808ed50a5e347a64bc96d05aa137c2004bcf816e02c432f4b358d16057c0c94adf9a1e345c68080a3052e3ad468c8aa1089234242268d1b03fe080c0fa81f1179e341c71f8d15076e325c6808aa107ba006c06d83ab1a1a05840c986911a222c5462e8afd16d614dc11f8e0d15bd2c5641188210d9e1e1c3ed8e8903592b7e11f801b01fa2c5458c8ad715be2b5459a81ad000e1b3c7394bcf9a2e2f3c68c4ef58466127a3d3c1510f4d2f3e5508bce9d4724c46864e3f8fbe080c0fa83dd047e006c7518821016231a41408d5595f22dd2574c007053b2bac57442979a02343c05184491a121c6c057820303ea017c1ee8d17047e006c06d8eb51a322a8414e8d13052e341c7518d551a290a5e6898aa11a021124684871b015e029c68881ff0406006c06d82971a0a092c4118c6115de302471f8d15076e3b360808b1515ae2b540038ea78b1e171a747cae70b1e2b940034e3f8e36355634585f90c790a766878d1700be340405180ff1d6a346455084491a121c6c057820303ea0f7411f801b01b635546838ea31a2a0554747824b01f638fc6858d1f0756343449c833907260e5418a829d1ba13a8e3ef882118ba2bf45b58283050236240a489e69d1f3414680871b032a036c1db8d0b06d3138c13380d306d124ce4998d1e9aef2b6c5fe4d698b1217026aacaa1089234242268d1b03fe080c5e7c2971a0a092c07d88231ad2342a5c8c52907ad14e61e7883f17620d8e64c8c70853b137c1b140ff853a345c68780a30892342422681f10a7203fc11e82bf047a346c5c88d00913b35dc5d540ff9a1e347454c84491a12113468d81ff040607d41ee823f0036227468880ff016234fc6838bcf0f2a1e240d68b3115ae2eac6178d890d7609fc3ed8d54979f344c54c8d01047e036c4118c5d15fa2dac29b8bce9a7f340414b8d048a730a7468780a3089234242268d1b00be0f7429c4cd58ade172207fca99003603fc58c8adf166a06b436786d310462bce63185c915db2bcc60545399a021c6c0578099014e344c0f888871126211c2ff853915da325e11e82be95db344c00d80db01fe2c6456f8b35035a1b142c2863e8a73036c14b8538853b335468c8d171a1e347405184491a1207fc1018433089a0f7454c87991046318c5798ca518c22bbc6048c5f15da339c60d88df1a36006c443889d11263a9c75189451a22211c124819b01ca15641d585c71156289c511829d12ca219469f8cb312320aa65718c96853b0a7415483ce9afb25946b2c83f1d1e32b269fc9db13b2275c1e78bab175e2b5c56f8cad182625942f9884f0c4933566878eb50145279e0038d651761225e1ca8d0c83db10ac0f642a98b92171c310858f0b16288c4ee8dcc853b2eac5d88ad715c632b457080070b1e) (ReplayFast.packedGroup 6 0x78e0f18d0689af343c68584d71a09137668284dd1a15138e6828d0b09c6347226ccd1d1a1e136468541199a16046468241138226341208bcd131a02045c685435f86be342a08ecd0b023a344a087cd01021e342a304c6430c1e18220bbc36d0c8609a40bb41938326340208dcd1302363412345cd131a021a2c68a46879a26345c3438d148217344c0858d0a820f344c0838d008223344c0888d008d3b3444680869d1a251a866898d170d42340234dcd191a221a6c689469f9a26346434f8d168d47346468086a31a251d1668d87451a2d1f0e3e18d048c6718cc68946378c6e344a3dacd170f6a34723e0cd1d0f8234123ddcd051a3a1eec68b47ab9a3a1eac68b47ad9a261eb468e47a99a261ea468b47bf9a261efc68247bd9a261ef468e47b39a261ecc68b4825904a345a31ac6351a25098e1318d048f6f344c68b87b71a391f1611e860f102e1f123e3c817140e08f43e347b19a3a1ec468247af9a261ebc682426584ca34123dccd131a0a1ee468b47c9940e08f440b860f0f9128ce5198d1c906720cc68b48079a3e201c68a47f79a2a1fdc68b47f99a3e1fe468b480b9a3e202c68347f59a3e1fd468b482b9056345a413c8271a2d20a64148d16901f205c1348643101d204e3218817148209a44094811902e290413488109007341c4018d149013341c4048d14901b345468f880d1a0d201668f88051a0d29865308d1e85230a44683428f851e341a416c82d1a2d1ffe68b8d1f0ffe341a344cd170d12341a41bc8371a2d350e6868d011a86342a3e5ca07047a183c3e54acd940e26ac2998a4112822b32567ca07148214cc40b89ab159d0a9e6878d07054e345a557cd1b1a3e2abc6874ac79a1e346c5638d168577340468b82bb1a1d24de33e882b0d0524c64988937108d3e4e1dd83af022734040898d0a9f23289c51189571f1f276c1e74f8d8e6611344118f8b937a3e266308a73999a332a536ca73084e29b23e1cd1d0f86344a7c3c2990566341c6b58d168e771d1c39d86c29f0b27b44968a729f070f9c0d54df7899213541eb89971bed3e063bd8a04872f0e3c1cb88c31ef93dfe232845b07ad3df6436893a9dfb25fc4be859d0d760be677e8bfc83b3076417c845d08593dee4aa89531dd13de64aa819b0e5a3dca7bbc253040e3dd65b08ce916953dce1078dff137d3dc625084bd06d519ee2fc867a95f32be45cf4f6f8336095a40ac89510293db627e8f6b827a1fbc1434f698b4219ea7b3cca9165b319c5964f6584aa094c07480dd1ec706641b44f619eba26dc4da84470e5a2c6a7afca23144e276c4ec8f5d92aa255c58d4e09818a38226b7c7b31add3d6e436886f14ed3d66421884511413d5e12a82510976066c58dcb1b079d2dae399882095fb1e6453f881e95df0cdc2888390834f31746308afd15de2dac5a68281034e08227aac04f019e003a7a9c06501020c8c68882d9102b2224423481390261b0440a439588b20e527a8c02502453d3e16a84009e9b156c6ab4e479a1a391c68f4ecd9d9a343223cc47907a211da7a5caf916a53d2622d8ad69e8f086c10c83689e8b070c7944cb999ae32e27a1cc350d753d066068a229ddb29ec7764e819d02340a79fc1c30e420832783c8e51e0d247e2aa85c88677247c19d4f3d97da172457c8c0e9bbb014c02a8ddc9e771e4479cc21d04a92b7e7048ade9e6f1c6c08280b51d8102ae00580aa9e6b307c6538cec981b275c4ec836295eb2bd46064e51936617221c9c3cf1ca208c219dc33b07253c367608f0d0c793cce349894e95b72a4c56d4ec789f6296262ccec71a3d1fc635d87f118b230c2798c58d0b8d3cbe4728f2d8ab218b2055c00d01553cae44d8be69e531aec61a8c99037e2b840034f278cc2396c2e34f25843a08646e64f238ab23be43168f219b2e301a76bc65f1dae1982320c1170c8128e651c8d1c9e3f013c0b946f58b161bd42e34f1d8c82344a78dc3971a193c6656a80069e2f002c00680ac972334342918b909c5714fc71581829e2b2be45974ddd872619f419d860a924b0e4c48f89251bba0d92294c5291a193c4e60285c09e23138c51f40a1814202540074f0f87263432786c8c9063e0d9a4a7c88f1246253a785c67b0d0223043054f0992f610b256eccbf15b93c1e4a98a269e0b241c486883e9e07234c571cae30ff93c060ea8eff8d762cfc77eccdb18613b9641f8ee5000d35ce543853f1ae63bb277dc78d13b2288276cc13d0fde3b6277cc7350b912e261fe82e695d72bac5c44ef7879e0754777cbad19b62cfa776ca5914b6275c4ec8ee992fe25f41b14ed983062c9457e8c250cc2197c2c68ed78b1636a2766c337071d3ad62ef8dcc9d57162c38e89bf0b8e39ce5768cce9ce3309467a8cc69c7f0bdc1e78e319706383666d8bac9c1300940074e07812202740074da98bbe17841b1c6bb107e0d8c61a4d8980d601dc0034d718ffe29ca69fc7cf0fde2f565398d1e967b273442a88a49673036c079836a962b342c463836495cf21a42e34adb9a0e0a9c6874ad7898a13441eb499b8f5627b44cd8846924f31c44b38ae319651ff6638883e8d9f31bc41f46898ffa3452231c58b0cc10e5623183d683af177c2f18dcc838b1ef43d686c2834b1f8427e82848127024c04f800e81472b9c59c405f9a1e028c7388d0f1d6a343c051805f1ce1)))) (q (q (ReplayFast.packedGroup 6 0x346468086971a290a666878d0705323412151cd071a020a8c687429f9a1e341c14f8d028543341c68182a11a2d37067688d06852b341468382951a0520be4178d1684bf097c68242b39a0a343c1598d168557341468182ab1a1d0abe6828d01055e343a15acd011a060ad468742b99a06343c15c8d16854b345c1528d06906b20d468b418d831a34020c2c1851a01096612c8d0484c30984682425d84ba3412156cd051a060ab468b42b79a2e340c15b8d0085630ac468b418b831634020c7c18f1a0120c64188d168323064468049c5938a346a4e7c9cf1a35150e2a18d0e945728ac68e494d929a34624a5c94b1a3115362a68d0e93a3274468d4a5d94ba347a52fca5f1a3d251e4a38d18955734645558d1e955b346c68b8aad1a3d2ae668d8d1d1572345a553cd1f1a2e2a9c68e4ac59a3634645628d0e9587346468d8ac31a2d2ade68c8d1b156e3472551cd1f1a362a8c68e4abb9a36347455d8d0e9553343c68f8aa91a392a9668c8d1f154a347255fcd191a3a2afc6874ab39a32347c5598d0e9563346468f8ab11a2d2af668c8d17157a3472560cd0f1a3a2b0468b45518aa2343a2a7c54f1a1d2b266878d171592346255acd0f1a2e2ad468f4d3b935634ea4d1c9ab1482268a4baca07135625d23aac9ab0b6a07c43aa4ad39356281c4a08533102e2b4a44fc5b51356250444f42e9869a0ba2095c34d047a05e4307812a824708f43078179024526a66868dc11a01049e11e834d0c1e05e409342c1847a205c13481790a660b02161c1f1102e14cc0bc826905850af611e881703e209a40bc82bc9277190c4a08a411275269652089a8914716d44a0830b114516c62da85b08b5b16d432185ac8b67190c2d945af8c8616d42d7493d935629044d2436d86da2504520893c9b57347c6d58d0c92f3281c4bc42e586160d341724977935625da33ec67d1a29376668e8d1f1bb2345a1c8c3911a1936b668d8dad1a21349e3078d271a29377e68d8ddf1a3d280e5038a0293ff281c52089fe9a53190c694493f86da190c520893e9a4b34046928d14940b29045024a7794ee347a6f1cd1b1a3e378c68b4de19a3e343468a8de11a2d08e611e823889cf281c11e853309cd08de11e8269046d08d6134823d046906ce11e81f103650afe40b823d03e214cc13482be9ba7347468f8dd31a19375e6868d1d1bae347a133c2671a090d161a28d0c86930d341a4433f867e342a75fcebf1a150e2e1c58d0c87130e2468643418682342a19ccd0b067234321a1c3431a190d1e1a38d0c867b0cf4685434b86da0d2a51eca3d1a3928de51b8d1c946b28d468e4319863234221c1c3831a190e161c28d0c87030e04686431b86363422189c3131a110c5618a8d0885f7343417d8d08860f0c2c1834305860a3432184c36d06110c0e1818d0c85ff0bfc6844301860234324d3c9ab134d07be13481ee83d707c413481ea83cf07c413481e6836f07c411e81b689d308f4503834d09d1374668f8dd11a1911ce4d581f10a6611ca23ac9ab061607c423a44cd9a3a133468544c59a16131468743379a1a0cdc68544c99a3a132468749fd93fa347a4fbc9f71a39146e687851b1a3d149668f85251a1914c62998a4104d214c21c3c3871a19145668785151a3d0e361c68d0c8a2334342888d0e8a2f343c28b8d0c851b0a3468345498a92343a2a3c5471a1d15162a28d0e8a831504687452f9a3e341c2978d0c8a5314a468345279a3e149c68345239a0e148c68645219a1e341c2908d1e9b37343c6cd8d1e8a3b343c683851d1a19146668785191a0d144e68785131a0d11de4d581f1061614cc23b4dc99a36347c6e48d168cf319e468a46818d023452341c6831a29379e68b8d1f1a0234346f38d148b03160468945739a2615cc6884d339a2634546998d108afb15f468945719a2615c4688457f8afe344a2c1c5b50c1e160a2bcc5791a2115d668985751a2115de2bb8d108af715ec68845cb8b963442565ca071356205c520894115952b464d58941102e29042998ad09b7f34046df8d0c9b8f34046e38d0c93a7274c68d4215842a340a1b2c3651a1528fe51f8d1c947728ec68e4a659a36299468e45538aa6343a056c1f10b6a0c2c05646ad902e190c30789410b6a1ab2453c5b51356250418588a68d63205c0bc8643128216d435848a9861626ac2da894111511abe40b81790c1e16d432186ae8d67205c4a085b50c1e05e4359436786ce342a2e6c5cd1a21025668880951a11029e6888d01014e342204fcd11013e340a052cd111a020294681409b8136340204bcd01012e340a04ecd09013a340a0c4c1891a013a067408d108133342404c8d00811b34040468d0885cf0c2c17348a5935616d418588a488f30c2c29989ab03e211e2450c30b13562504450462f8c5e344a318c6311a2518163028d148bff17fc689460b8c1e182a1ccc64307323432306c6430c1917f62fe8d128bf717ec68946038c0634522fccd130bf234520f4c1f104d207a2094c34d047a183c0944121847a0d340bc8120824b0d343078179024905ce321817904d205ca0b8c36d04d205e40b8417586da09a40bc864302e90a4e1498d068cff19fc68a45878c1e161a0ddc23d037506e60f881b8836b08f40f881b48b0b16d42c24759902e26ac0f885b50eb11cf6688873d1a351ce668b87391a35) (q (ReplayFast.packedGroup 6 0x347c5038d0f0536345a735cd0b1a1a3b5468441db9a32347c68d8d0703b6342a054cd1b1a3a02a468542899a260a2468c4e599a3239ac68d4e059a32342472c8d0a94eb345453a8d129133344c44c8d188e37340438d8d0898af340462b8d028f9b1f3468145339a3a342468d8e051a0503fe6888d1501fe344a02fc8170a66017a599cd1b1a0a2ccc68e4dcb8b6a372a354cd151a321aa468940b59a16342405a8d00966b34546838d13166a34025dacd191a1a34545da8d1284df347c1378d0683db07c40f64d959a2a34046ca8d0c9d8b346c68e8ecf1a15071668981c51a391e9e68087a71a0d0a5e68c82971a3535d668f8d151aea3462757ceaf1a31385e68c8e171a353a967528d1a9c9f34447278d189cf7346c68f8d111a3a39ec6874ebb9a32347c75d8d1c845708ac6824ec39a32342c6868ec31a113af66878d1f1d7a342a705cd0f1a3e382c68d4e799a1e39e468f4e199a0a38646874e279a3e281c7138d169cef347c73b8d189aff347c6bf8d0c9c43346c5038e209d733ae468c4d939a3a343c68f8d931a1136466888d1d1a2a34646c88d0e9c23281c7088d1a9b5f36bc6824ded9bda346a6f4cde91a3d3ace68c8d0d1d8a347a723ce471a313a8e68f8eb31a3124ce4998d14926b347c49a8d0c9d3f3a8c68a492d9a2a24b468f492f9a1a24bc68f4d5d9aba346248ecd15123a346248dcd1f123634624fdc9fb1a3d27e64fc8d1e93e727cc68e49f593ea34724f6cd1d13da347a0d8c1b11a09299e5338d1e94d329a468f499d933a347a4c9cd1f1326346a4e0c9c11a35270e4e18d1a92df25bc68e49699a3625a468e4a2f945e3472516ca2d1a3928a65148d1c871f0e3c68649979a36265c68f41e183c2341a4b6cd1b12da34724b8c9711a39134e68784d31a0928065038a41140108ee134823a835f06bc68141df83be340a22ecd0908ba340a108c2111a0519de33b8d148ce719cc68a46658cca34522d1cd110b4634524cac9951a35376e68f8d1d1a36345c6ed8d0c93df347c4f78d1c9273345468689391a3d298e68f8a631a1929ae5358d1e93e3347c4f88d1c8a5b347c2968d068a57347c2958d0c88b3343c22c8d0288d7340c687846b1a11117e68d845f1a1111a668d84691a11119e68184671a1111c668d8d0908e2340a232cd1b08ca343a22dcd1b08b6343a237cd1b1a0611bc6874db79b6e344a4e3c9c71a35272e4e58d1a9123346c4488d1086430c8468448899a22222468448859a22221468d48959a2222546844dd59baa346a443cd1b110e34224e4c9c91a3527364e68d1a911734644458d1a911b34644468d109b0b361468c4dbd9b7a34626d3cda71a3121fe68c887f1a35220668c88811a2125264a48d189b0f361c68c44df9a3a137c68544d19a16134468744d59a3a135468744cf9a0a133c68e44db9a3a341426d8d0e946328c468e44cb9a0a132c68544c79a0a131c687454b8a96343a2ecc5d91a2117562ea8d109d3b3a7468c42e385c6342a16ccd0b05b2342218ec31d1a110c7e18f8d0885c30b8468542dd85ba342218bc3171a110d6e1ad8d0a85bf0b7c68545db8bb63442449cd091126346a6fdce9f1a350c8e1918d0885ab342416a8d0a85af342c16b8d0885b70b6c68444619a12118468744579a1e115c6844d619a1235846874d519a3635446844db99a0637ec680446d9a3634242368d0e911f34644478d089b6736cc68c4db19a2236e468c48839a12220c68c496b9a32347c6d88d088c7718ec689463f8c7e344a0eec1dd1a05169e2d38d108b5716ac68a408f9a22023c68040919a060244684408b9a06022c68042338466341a335c66b1a2919d633a8d1482a734340a98d008cc734543318d1282b334340ac8d0082b734540ad8d0082ab34540aa8d0082db34540b68d0c82cf34340b38d1482a334040a88d0682c734340b18d0682d334340b48d0682af34040ab8d0682d734540b58d0682cb341c0b28d1482bb341c686815d1a010a2e1458d068e9b346c4b58d1c8e9734443a58d028e8f346c3a68d0289cb340c3a38d16869b08f4299834d09c91fee68b8d1f0ff634522d0cd150b423442300c6011a2917de68a85f71a2519a63348d148cdb19b468a466f8cde3452338c6711a29169668885a51a2916a62d48d1482c3345468681611a0139067208d1e9257345468c892b1a1905be68a8d0d02de341a0afcd151a02057c68349299a3e34344948d188beb344c2fa8d149003347c4008d148fe734543f98d168c7b18f468946398c72344a109c2131a05175e2eb8d108e7f340c39f8d108e83340c3a08d1a8e6f344439b8d168ba7174c68847499a361d2468845d18ba234423a1cd170e8634423a8c81703e216d43a84757902e16d44d581f10ead1d4e0f8881713561d4a3a7c8170b6a26ac3a7411f9a0a344c08f8d0a822b341468981151a01061e0c38d0086bb0d74685436186c2342a084cd0b02123412082cd0b020a340212dc25b1a090436682810d1a01173e2e78d108d23344468086911a291a3668b8d150d1a3442333c6671a291a166898d110d0a34526c5cd191b16340234ccd131a2e1a6468846a79a2e34443538d008d4b345c3528d188d1f3464688868f1a2938ce68c8e331a251a4e68c8d170d263452355cd191a2e1aac68046959a2e345434a8d009c6b346471a8d008d2f) (ReplayFast.packedGroup 6 0x4341f8caa5146e0c864f6823c821b06c41f883ef075e119c1f683f308d210bc1db83b5073a2a1c6d8888f047a0c8418c87351d0634244638a37147a2af44a68785021a3c6c0c984eb04c612cc71c410d8f0a05744d484fd104631a45f78bed0a7e12cc3e087c3021a160c01b4d0987a20f4c1c88f0f0a620572514c97d14a51d3e51b8a3f0eea28123a4c6b512fe259c4dc426f89e228a20d8c3af076e0ed41ce8db304de1d243a78947036128a627b84fd1ded06c61db839d076a0ebc6d9826f0e921d3c55e81b112a228a41fe83d91b62253411e8d0f1a220c8c684871a9a231cbc5438d111be6267c3f08d0c9a2312cc18d819305f61cbc54383d107a6344468d85f711921e6c44b882309d614c46348dc117de11345f6853e9a2312cc06d88ab0e5e2a1c1ec83d107a61f7468688211b82317c6348c6318ca13f42988ce917de329c633889716c2306c5f68c0b19a20d1c29f89b5001e10d400881110f36095c12a8d1d1a2d343e3978a87025a05840ae81530fba13f438d8d0d10420c8c6348c6318ca0e0c5f78ca718ce232c5ba8c2b19a217746df82870cb626fc204858b0b1e074c6f98b3f043628ae66d8bad079d06c61ce83b5076e0ebc6d9826f0e921d3c55e81b1150e0f641e88d0f1a2204b40b0815d13521f7427e82db08020c8c2508a2b099e36c411e838311961cbc2ee882118d2318c5f78ca717da2dd4615853f1b7e0a1c32d844d086a086c2c5858f1a3f074c77783ce9a230e741da83b7075e36cc13787490e9e25346884d1985f6003a688c39d076a0edc1d78db304de1d246888d0f0e9e2af40d88a8707a20f4c0c98db1047a1cbc68c88c71192347c18b83f51e3628f4275853104c6370414884b3089a19fc29f87dd17d638b44104d1f876e0ebc11e839d076a064c6d88d19119222ac39780db150e0f641e884010646128426782fb001e0044088879b1046317c6318c5d18ca33a46538cf518ce2d8460d8c0b19e6334412b82551a361f7468e8d1f137a3e3429b8dc10356295c10d821d16763b2c4f44d1f9302345a68ec557033617242df8627007e02fc003808715aa335c5824d1b8cfa19fc3838dca9a331cbc54383d107a63c3c44b831705f613ac2988401001e37044cf84a102221134689c79b1c7134466878db30e9e2af40d8894d032608f406580c911963c3c5158317080106c654381b11a1f1c6c0a98d09847a0c6c68841b187f606541918db1129a0bec39781b10326036c12d802b0966003c083879b104624f66ad8256836305744d481af057e06c23a7cd4d0d461aac49e823d0e9e0fdc51b8a3f13e61b8c3e2825e8e9f24f46878db3150e1d3c2268d089a230d1c7874d0f92923532684cd4d0d5636cc34b87dd16d631946338cd118be33a460d8b611c6a1cbc35183d907a208f44de88ab1a26260425084cf01f61e6c12a82570336345a3a7cd4d129236e449e8d4d0d5638d43518db307a208f468984cf07ea0c8c17d874f0d7a1b0468487c5118e28d23a7c3d11a221d3c36c8d0f1469345e4bf897d01f63454474883f1dd231c41108d309a2b18b431585591b51344e51b8401118e0c5c16d89a91e1d24f66a68e351b661aac39786970fba1a8c54383d112a20fe41ff896f12e20ff4741823d1a1a36e449e83230e9e0bec688c21503de370249eca871a1a24f451d8d0f918e3422686c44d16d6342e7c489be9a130f441e98dc1031614c444b493d8d821e143e2881918ca319c66889bf115311346f9474987a22a94494896b1b62223c11e86a30d2e1aac6eb89ed0e5e2a7c2978d630fbe20846328c6719a21d244a883f91a7626fc51d844d0ee236e43e6880e8e9328d451b8771099e203c35e87c484df0edc1d78db3076a0f444bd8749154a25ac6d8886f047a1a5c35589a713da1cbc54f87090e221c0c13787df104231946338cd1137a26d422689511b7208541fb8a368e9336cc1e8886f12791cf639e87490d8506e61ff86e90371229e4548841114d24de68b89371a2924c668a89311a1934167c98d0494db29b468f4d039a0a3e1c687473b9a061cec68b4a419a2a34747c28d1e9283347468f8d1b1bee343a321ca411f010e5e32189411a1a29041cb4d079a363dfc6874b89928229043218f7c83b3340c6848d0d03b2341a33dcd130cf6345259ecd191af6344240acd11102a3422185c30b1711205e6878d0b1e92346a2dac30b0b6a2cf20d3c817034d3a0e68c8e831a19028668880a11a112b7e68a8f691a21248e6898d1515be3462307cd151246346211ecd191d8234220bcc23d02f2183c7a84adb95b6345a0f8cd150c1e3c2a055c1f102f216d405549219a3e248468c4f179eb6347a5c8cb911a0d3c466848f4f1a153bd677a8d0695df34346878aef1a153b367668d0a924b34646868d09124a342a56bcd0f15ae342a680cd011a12346479b8d0a9e1b34746858f111a093b566848f531a15253e68c8d09129e3452768cd191a1234547998d168c83344c68086411a1537766858d0d1a2a183c6ee4ecf9a2634646848f0d1a1535c66838d171ae2347a19dcd191a160cec68640939a22024c68143959a060e546874e079a06381c6844d6f9a2635bc68b499b9a3a345c4cd8d1e935725044d5830b1eb139a618585b503e23c5a134c17904d2190c78f4a079cd2342a261cd1b1a2e343c50384c28537))) (q (q (ReplayFast.packedGroup 6 0x37145d88c9918e220fc427884b0c59078e08684df07e60fbc1b5836503c60ef41d183bb1a0a3afc08b87f1061a2cf23f8c7850f362af451f430d821a137c1f781e306ca0e8c75f83bd07e60f4c3f8874f14f22adc55e872f1046366408684df07de0dac0f18d05077a0f4c1f9836507463afc3f8874f157a2adc3978a7901920eec087800f0072045c06d842f07b20c34411883b18be31946748c6716c233444df89bd130225fc23b862d1162189a23bc5570ab6259c6568cd7185e3c7c35d430d821a137c1f781e3077a0f4c1f9836507463afc3f8874f157a2adc3978a79077610bc18684770fba207c6328c6719a226fc4de884b12fa23b460fc83f191a32fc6374ae58d562af46c04749950e25f452d447789be0fbc1b2836b0192043c00789a9022e3afc06d842f07b20f441e9892b0d2e360472c8a79157a11dc397882318ca319c6e08cd10a6226fc78d864500c2155c33e85dd0c4d0c363f8810d09be0fbc1b2836b0192078c1dd810f001e00e41d189a9022e3afc1de80db085e0f641e883d30c5a18ac2ee830d12561a5c33e867f00c23c6c2988290861b156c2ab8559077a177c2f18dcd000e162c56a8ae519ae316c6568c7312ce20fc78289891cb22a1c38e87491d56333c1868c09994e320443547f1821a137c1f7836b03c60eec1de818f1d751916425896711da32c465f8c8c87e317843158627115a3c942c5865883c7043426f83ef06ca0c941b580c901b60fcc21783d907a611a423383f1153a0f041d5810f0226045c38d8ebf1352003c40a83190e6a343c77782390c8a078c41e88cf0cae208c5538a37147e27543d586ed1e92178438688f7117a306467a8c848caf317c6318ce9194e306c6528d3083c7191439a83ab07822a740f188f312863c6c275852f0cae208c7c68c5f18ca33a46338c1b19a237dc6a746578c8a1cd401c8a9d154e28fc3d586ed1e9223f43868c23183e306c5f78ca719d22da45f68b7516a6333c603853f137a1fc469a824104fe195c14147f184a208644f3470d8c5a155c68a41e38c8a1cd401c83ab07822a740f189451942328c6528ce9199a329c60d8ccb18c618b43158d4f104615642ab855b154e259c51f8cad0f56335c7a48ad50bc6001a0f1c6450e6a00e41d583c1153a236c0f18ca11956327c6518ca519d22fbc67a8ccd194e306c5a98c251812318c4118aa7147e1eac3768f490e1a370c3f8470d8b12018c0de820b041a066c76041e391b6191439a83c1153a0c940f18c23183e306c5f78ca719d22d4c6318ccf180e208c6a789bd154e28dc4ea8ecb1cc519163c2879b154e28fa0f1c8db1dde1cd401c83ab07822a740f189bd1f1a332c6698ccf154e33345f78ca7146e28fc6148b531816275453187ab0dda3d24322870d1a6a083476087f18b7e184c32c865d1dee37340a187f09def3d243f282a49d8316e42c68da90c4d34d60de81f300c616242e3470d9e921bb46678ca71816334c5f78b53199633346148cc919d22d8401c8251041606f403185890e1a16fc79986131b9a02e432e4645999e329c6058ef719a5078e777873500720eac1e08a9d1e16208c5538a37147e275453187ab1e9234d42ab819b0c4e178c7608ce916c2095c29a89e7169a2d3c6668ca716de302c6e185890c92191403181bd050e078a4f3c20b041e105c03d89e71b893b060cd8b4b180e3b0269ac6ed154e25ec39a8a9d064a398c4df8cc9199633a46668b6117ce3ccc35d8c3718b631cc5d98d35130a37141e78255090a14fa799ccd317de2d4c6658ccd185233246748c4f1e923cdc79985df0c4e19643b785b90482083a7a4c5a91bcd3cce79983890a5e1f9434a85a91a4d3cce22a89390fca3cca79bcccb199a2f9c6648ce916c2095429f821d09d63cce0f182929e3f2b545d580071b8a087c12a4e63953a259c7318cad19ae31ac5d58d35130a37141e7822104aa2d7c67a8bcd091613bc1524f0b8e6a2a7462f8c6519d2319c5b08cd11a9e3c2c4b38e63195a335c6358bab1a6a26146e283cf04420952785cc63194e302c6348ef797de2d4c7654eef8e6a2a743ad89ef146e28f4553878510463e3462f8c6918c631946748bef194e319c60d8b53194a302c6688d4f1a6237dc4a288db1cc63b2e0cd8ec19b86082c2c481bd00c5398e4b38cad19ae31ac6178d3513061aea6fbc94310c618b42ac8557124f249c41f4d31919e251445a862a9a1f043426f83ef06ca0fc41d58ebf07e60f4c3a7846708d2043426f83ef06ca0fc41d58ebf06d603241e08815022e0c64087800f13521c6c089832501b60fcc21783d315a220cc51e89d5140a1b043ad82a50e6a00e41d58a9d07a20f4c27e853103d60e5c78d8063126223cc2c488491a2e25fc6988d0e9af72d946adcca7183d34c646789451942328c6748ccd190e302445e85bf0bd23732687c7351dd2343c6e18b6119d2301a68bc9bd14aa34466658ccd19f1343e4be89811dd220fc3d0819b18e2095c64c8bb11b890fc62338469021a137c1f7836506d6032406d83f3085e0f4c1f88a871a1e13ec1d4834b0226045c45588c7146e28f455e87850e6636c44118f8d18be31a4632897d130233a45f78c6718362fb4668853f137e37145d88c9918e220fc4258f2c9a1f137c1f78ec306c9160e09e8d6b0363398c0c1410d876e0ebc0d883f307da) (ReplayFast.packedGroup 6 0xe4634897f17de09bc5a9820c9c6f1ccc3ce8a991c6d2eae06d8f331756003c1d78104975700e425b879d1532208c62f8c6919d22fbc5b08c1b19ce2fb412b8255032e066c54c84491a8e14fc27b83cf17562ec45d98cd71932316c5f88cad18e22b8461b8df9000e275c4ec8a4b017e1aec40e8c63194e302c3138f69107e15b42c880850b8d3da64728f5b909e289a6f5c297096e1e7454c84490f4e036c23c8733075e0414007882318be31a46748bef16c22fb412b853f032a0e8c2758929112e3c6c1af8ebf060a37ac2004f598b4a0a2a7a9c3af022d3d264a889be852f2aac14b4f37937234665228a2080bb0a940c782a300ba29e45468aa112d501761518d1918d22fbc5f6805d096e043268cc2a51b823c2c41182a505461e74086428b9c821a0202ec2dd0f4e3704152818d0546036c1ec8f37021a1e746d88db3111e08f4398844d0a7e13ac68c839d06ee0dd427984fb09da04141e78921001e2ec47c68039193225ec5708f4900ba0a2c1f68b1514ed346674188971e36032468c4f5193b2288a7a4c82318be318c6748ca716c230ac12b8255032e085c0038293017e1f3c32f880c9e6f0edc0828117001e1e6c79b853f021a0eac27588df05f63c6c19188f308d225143998e149e6f10bc19183ab05f50b766e082a505463c7c79b82d5076e0a8c1528dc11e3e3cdc16e82d5096e1e743d38f49062e36cc23b84eb073a3a0c78d4f4f901a19fa7a4c7331b653cde25b879d15321e9c22483bd1d7238dc29f83a3075e13ac170835d1d06225a799c7311d393c7e08682a29e171ccc3988dfa9e0b1df47324ef78bee3bbe2d58846973733a45cd4ecb889a37ea763cab71b013b063978db09d572bcc4104e6f8bba19f2731c4df07a60b54503836501920d2a718c72f0e663a02706c80d08a937de2008195041d37164b389ba9b87358c51b8d3592f625444dd4d158f6e344e6db8d809a130b541b28d81118608f2637c2d513cd1f063e087b10d852eb62fb867c973f254420049e79d7e0d923fec9131d8d19161f983fd06450fb61f683f5064511de2268a9f1c710fc653c8ab7157a11343978d1283c70ce40828de4828b0bf4191886d0e36054c19c8f0e821b043426f81e3028a0f041de83ab05aa0c361b58d43021e1c6c00782fb0645051608684df07e20b541b28ec307a604340f1830d07e20b5426f836b06ca11dc19280c901b60f641d4834b021e045c089871b1156230c464800f0f360c8c01c8db305d601640308a9f0e5e208c62f8c6918ba33a45f78cf518362e7c5f68b5319e61ff4552894d09f619f43ee891314b60dfc3a4897f029605143868dc1089a343429f89e7033619123fec18f1b0111de0648ec307520d2c4618ae487e3043426f83d307460eec1f886ab157a2b9475d8e831aba21543a743f187760e8c18681e3021a137c23b87fd07e21e143cd8a3f022e2e3e1fe836a87e3137c1f8836b06ca045c75f8b8f1cb22a7c397844b104631946338cd1137e254451b8a3f080227bc37187c4971f0f4c546874f12a225b4397844b1a16208a1f8c4df07a20ff417082df146e28fc74189a90eea360435186970f8a1af436c83f11e1e21cc42388a513da249e4d289d287e3137c51f8a370eea1f143628e8307b20f4c19c8ebf001e1d3c4238e59007221841828a9f0e5e112c78d882309d614bc62f8c6918c631943ef8ce917de329c6338c1b17da2dd46158cd10a7e26fc4de83f10506105c37e89911b8a383465d43f184860fc4322862d0ab2249a3fec47707760e8c186810d09be0f4c682836b1cea0ff417082df06723afc51f8e831352003c3a788470f0a36041828e5910e23c6c397844b0a5e362c63481911be62fbc031808516a639ba23bc3bb07460c340f1810d09be0f441e98aa508ee34141b58e7505c20b7c19c8ebf1d0626a40078847060a3c6c298899e88ef2a9426f83d308ee1e143cd81170d460dac73a8f1d07fa0b8416f8ebf0b0a28f435f8a0488ef2adc225872f154a29e426f8477022e1a8c1b58e75058a0b8416f83391d7e3a0c4d4800f108e064c01c886110e601940458f1b09d6208c7c68c6913022fbc5c78bed062214fc17b8e311b8911de55b844b0e5e2a9453c882318be31a46318c6519d22fbc6538c6716c2306c5f68b53181633444df89bd130225f44bf87fd12a22adc2258aa514f2137c1ec8947129a22944398d0906722eb416f835d001e26a401c81931e36019404584eb0b92083c29f8559049211da5d6cd0906720f441e9836b0802036c0878195001e26a412b80391e3637142988bad19b62cfc0ea820b1b811ff64a884df07b22124170836b1a86100406d810f032a003c12b80391b8a11dc5d8862d0c4e326445887fc861b043426f8d151a6a36c46378ca5157a1e6c1864ca5911a3292637c3a31a0a31ba69acd151b620e8c1dd811718dd34561de83ab1a1f0b541b28ccb9d7e2052652c3a307763a0c71a8d80861b36c41d183bb061a38d4640cd8118e72234741430d821a137c1d1830d18df39d475f8b3c861b2a941d183bb1c6a043408789a9020a003c6378a79103e317c6748c1b061931be3e787dd12561fc62d28680861b0eec1d1810d021e26a406d8ab708962a9453c83d107a631a46328bef18ce2fb46688b3d128e22ac75f889709d614c429f8dc10e663e34727898112fa)) (q (ReplayFast.packedGroup 6 0x13c17d8c2b1efa0d9416a82d9108e3dfc4368aee9eff35847bf83d69efb0cdc1ae8d899ac20c8a615c36b1cea0b5416c8337070e211c1eb8d611ef90a7614e823c8c2304244a542e182323ab214ec11b0f321e6c271812d0f0a357475f8c6f1cea036c0848119001e00e417d816902da3acc1c882e113ea0f5c28b8a8d05390b864218a3d1476232c55b8f850c110a7627587e102361e4c3c384031b6636c43978d6b18d2318c5f78ca716ea2cbc6158c0b1ed6060c0408eff0df6196c30885be82371e1408d879d05c20a745ef84d9099a137c1e083a907ae362411e4e6392fe2c6a704c04f1c1136267458d5d1d7e0e441608b9097bf0ee41da839f157e132426a8d4d1ac20f5c745851717be28d46d9823d111e25244bb8f1b07221b9406788c90c7e0484016802506452f7e1eb8e8b05f208f2365c0c5071d0be66ae88c707210a763c2811b0f3a0b843cb878b05f20ee41da839f157e28fc51d8d4d176a1a6c6d9823d12921cbc4fa89ed13e635847cb87dd150a154c1eb882109d614744b88c6918c604f43618bef194e1bb45ba8b2f18161aec14286cb1872086414e8d888b072f845ef44cb918e08f217cc78502361e7417087970f16132c49182f9147e160c007810b17da39d41d680d70c7a18fc34d8b158dca16122c1c78502361e743c5879705f228ec51f84cb05c2160c1d483ad162a08f44fa88c707ae35841b28553063e36cc2128519057a34ec4bb86dd04292c5673182d51629160e08d879d0f0a1e2c3cb82f9147e0b8417d858307e60434322855301220af428e4583801a1e1408d879d0f161e5c17c8a3b05c2248c2658f9307ae3e5c1e085829f2f358428b85529f270bec3ce833713ea125c4238e3190da0e4217cc2e112460be455f83a917da160e00782fb047a0cec160816885f329e4170892309960f041d68abb15522fb4007803905f6160c1e9846105aa31bc1b58323108e036c03280a1009e0154718886110da3d5428e8d6b18d2318c6328bef194e319c5978c0b19a2060c2e3813d1f1228f44a88d3912fe0be27c4c643140a1df43414583801e0bec2c18511066e2bbc766893102d23e2445f8b889f13127c51e82351f0b1afc4bb4583801e35841eb85170b05309675f884697db042c4a5c3391ce9248e08e8eac8b073a2c7be8847113e3afc0508391071e22fc02b8169147a0af469d89770e960852265c2e11086210416c836b06ca0474085800f0996223c1e083ad15762aa419b82fb1ac20c8c048805110aa28f450286c10d7e268c0da8f1107ae145c21644cb90aa28fa1cccc69027a3e52170c3bb07620e941df8abf09b228fc51d8bb505c2036c08e810b001e0c2c1b283371d7e21547418847110221cc72c80830e5e0e641eb83f30aa6366c28e8a850b050e6628b8f1b0aa605a415e84588617217418542e186d639d41fe885d066e3afc1eb8e83108e0c2c28b8303006a18fc3be839882371e147c0811b07760ec41d2811f09ae0dac73a8337099624ac741892907121f74170885d10be0f5c78e8f8512963094786855319ea29fc22c8d0718ba2daa265c11f09ae39d419c8ebf066e0dac26b811f1cb22cf442c88a510e6132c16f803500620f5c78e863f04ce145c719877f0731132e17383fb04ce0a6411d86bf0efe161431f411b9f021e1408d83b50752047c4918f870942138c6d784cb09ba1e243ca8a9908063a2c7618f0f1d660d9c1c8812d05ae0b642758b910fc236cc11e8db1159e1cbc5da882118d2318c5f78ca717da2dd4615853f1ed611347c485dd0cb6162c2c78eff9dfe074a7c4c63f1196161435f8a009f0f3b0c73a49238f0a248a08dc7851246046a7c2c8f30c7e17746f58298986b02040c149239f02251c4a48db71a9a0e7c08f411b9f021e1408d839f023e135c1b58e7505ae0b64263823d1b6223241a0863f0b0a1afc373826704760a62263c33f0479046e7c0811b1ac2144418c823d068a0e4208dc11b0a22131c491411b82363a2c70c83d7124613ac6cd851d0fc23a2c70c8f811f0d248e7c087850aa60a641558a79158a2acc55f87330f121e54491823d1b6202046b58c6918c62fbc6538b2f1816171c2e485890aaa3e1478e80db0305248e3f08e330d3635ac09e808118d22fbc5978183034e070c0df86bb186230d466d8c9917462b841e280eb01be001a08dcf810f0a3e241c88f1b019e08f475f88c905323e4c447823d1b66046c191804f04d2248a08dc12d0236003c174816d07ea1f7c2a982ab14f225345b5863d18d2036c7cacbef165e060a08dc009023600d40b986a89f271d846d84f899f0213ac6cd85170a3a38641eb87e11f0f36cc11e8db1150a31bc3978d6b18d2318c5f78ca716ea2cbc60586cb0ec3020415546cb8b8e17242c486cb1f0a0a1c142818300921bec3b080eb01be359a7c2c12d027a38cc5d64f5587223d5478d4f81877e0f041dc83ad09ae047c73a836b066e0ce475f82d705aa0b646b083d7001e211c7bfc5171efb3a2c4368e6b00ae3d4e437842c9e3f014421642f98d760be42cf4e37879e27a45d78cbf19b937ae09e865e85bb21dc183405d854601741de82dc9b8f240c6e3489d879e22744b34bab85d6018a16ec2a31b82017422482dd054a063c1ec8f1f15321e7425b8f531bd62eac3998acf1c6e14fc1d78ca5020a021400788231f1a) (ReplayFast.packedGroup 6 0x1ccc7fe4781831239a433e878105152b764f5800715ba337280fc219201d2dd626a84c907ad2d8677489bc96a7406c40e821b0432317c6348ce917de2d845ba8b5304ae0a1c0f9900ea03b1cdc2ed501b84aa0a1413a8b5ea03315647838f350c5931962858a7b103a2ec462e897d121e33d46325017832e095a80ac62d20273c842e4501195221f7c5b5500f841a083c0e081bf0332065c1b441d78c56075c316500d8aae1722801c92b20053e4653d844f0e661f845d88f5f903a25f47c54cf394f63d7a673c9551aad31c64c089bc98cb33cc52d4bb194f61ccc3f0879d103a317c6328ce918ce339c6688a271446254c4aa89d913ae3ba441f8c7119322ec47c8843b13792d361408b4d199a2dba5a0ccbf1681304666b8c10a0171cbc411500982ce003a803c5a1134d40164be89bc9aef20fc2ce8d7718d9400e33e8f0f112e1694800c517060d3ffe548879910453ff65428d6a9ff704b42c4867c9ff3366c1c84bf799322fda7fbc13d026a3ee42f94ff5935e295a7f9c95518193fc638088109fdf043c0074fed986e1aea7f5c957144d3fa673c85529fcf08747a24fe59e7e083c7f1c1bf1b9d3f8631585e30bc23b927efc9d514b13f7621d8fdb838208327eccf5d144d3f5e19b8e749fab25542b64fd3933a2b5a7e8c12d1e353e467c884ab09760f3a7e7c7d30fb237327e6c9d512f629ba56ac20d1e7e083c0e081bf000e2b5456c8cd719b62cc465d89911372255c4aa81ac9dab01fc76a4fcb9ac20bf45774fc98c5618b42f085e30ab2156c7724f8f838206fc0e1800715b22b8466d8c9919762ec47c78e029f8f08641f48d5689d30f541e8851709d13f166ac8b269f872f742864fc19c32154a7dfc1611e1e19f40308d1a9f7b01641834fbb8da600840d647638ed61d8c1404bb397660f3a7dccae9182d3ede6b18455092e280a60dc19903362592274c4e90aa5302e62f8c6319d2329c60d8c0b0b8e16342c5870c9c03335c7004f1999ae3c624ccc5f30d7626646094fb58fe61b0a28cc5130a31392e1e78e4b17ad146628c83d69f671b643a88fb18d821f127d7c7e10a1604ec1424fad92da39e27d5c97714793ea642288a49f473e8c247835f0c7a232406b834a9f47215c7d1811d019216147cf86e514793e8e31e836b1192035c01a823d1f3e0c2c51e4fa1891e0d2a24cc36b01a600d41a5858509321b9c133485f90be16126eec5f711952cbe02b821492e32164173464386160daa069c00b01ae034c31e863f04ce1a6c42f86e70b0906e63cc879d023d049626b811b823e39d2066c78502361e643cd80cd07520e7c1d683a509b62afc14c8a3f14760b8409d81251cea036c6d9823d1f4236c2092cf9f01a6042413381b905550336066811b0f0e1e6c3cc8785024a29e44b883bf07820ee47d18abb1552136c170800f05f63e9c75f83371ac2190c78d851d0a2e1f841eb82d516720c8c40a8065012201543598b6b18d22fbc5978183027a1a046ee8f058ef219f2321c2fb1f4e0cdc6b08ebf0712205443683970d66211c16c8855064628f402a86431e0a28127d3c365071e0b541cc49718f0a046c3cc879b0f0e03340928abf076a0eec27189258c222492092c12512e20ed4271861092e304947d180af09b618441d880f309b628fc51d8d4d1292132c14c8f0f112e3a2c6cd85111b6608f46d883d7150a27cc39782ab12e21b0c68180810dda31a46318bef194e2cbc60581830b9204d46e64fa587fa21741744fa387820ee426d8610873314447d14125824a0efc1e083b907320aaa6c8c6810cfa1e063bc860a8733136c14c8a3f14761e0417d8fa51d7e0cdc6c88d611f2e3c6c76a83d71666366c16a864515361f8459c805516d60e647c44fa586ca0e3c16a84971f47145c1eb4d91866e0e2469dcd610aa5049609283b50776138c492c2e1001e116617d823b867608f2092c4db024a3c3451d8781001208ec1858b3906ca3afc19b84591b02215459e88470d5e21cc4388f89092b366c78d445989b628ec3c080091e1a0c2c1b283371d0624a4495838914ca25bc54287dd0aa60f5c22c829900fe0e645b5423b89960bec4924125876204920bacf0f1e3612541a44125853203cc26d8a3f147636cc11e8db10e5e27b44f989f50fc22a147cb882107ae31a463182ab12e22fbc65380810d862cbc60586ed0306172409a812f1b99033608d879b0f321e140ba83b9076a0ec41cf8abf09b60a640668a3b024a08f451d8a3f108627cc4fa823b1b66096669d8266824b2afc0928e09005a08f44fa8d6106460e342a940cd89b62afc00580c5019a099c15581b9147d05d608d879b0f321e14271825907520eb455f8a3b02ea04240678e7482eb0ea41d283ad0532138c0968f9f1cea036c0ba8d911b6608f47d0c72f13da1f8454282ab104202040d84f9f918e126c1a5425982361e643cd84e30f0a09641dd83bf157e3c3451d8781001205b418583651d7e0e2c6c086af16791e063088c2b001e0dac73a8031066e099c14c829d8f0208ea12cc11b0f321e6c3c2829d078209627cecebf1ce9096612c8f9989c63e6416b8f9b8c22003a7cccc2b1f27138c1b54c2b82120464007425980ae0bec2718c2b1086211475f8c6f1cea09646b083d70a2e3e5c1c8842d15762aa445f89a3147a1af44bb425993ea144412c849e9857))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec4f88d60a0bf1a146438678997b1a1465e81c501fe1b0a65ec7bd1979417655d8d9b1282154a82dc995100e358a82ccbef0b2a3c6282bc4d706d541563f985f51cc9414e36c87c70d821d42828ce5f0b222fba827c029001d413604d808f0312003c2fc863b0dbe17343e387711cc9412e04d800e9c2b1cc470a8944a0931c6c04c85f90c761b7c2c24cd5889e1cd47bc8cd4a05b19a42d08639005e15cc2b8902d0d8522862ed886d10ae2282823c21d0fce27641288b69187141167ae8f6118b6334c5d98447097606641f5502d90ea1694423800f117e031c3c1501d918236b2389c4a1097a39d2337c66f0e2634cc33c85a11ade18f431c80c5005e003a699c7130bea19ac39b8d330bb51c4e02d80570e2519be3fb866f0fe635bc3618fed8ae218e2389c6790bea17dc39b85db10ae15c442387130d8539ee2818d689bab37542d285a30b4235bc73d80cb0bea17dc318800f0e6e1b0c423802b10aa1baa73dcd6f0cfe18e43f9902c9bab1a0433e87f30c6240726b4c21b177534764a98a1c977712ac4ed8bba9a1b224c443884699eb1c84674c97f1379336e31e867f0fee35ba66cc5f70bea16a42d58d6f0d86211c2be8f1c99af32fc340867f0b4a16842fc800f1ade33362ba8f1c997f1fdc3f98d6f0d8632f62b88f1c996315d431d8f1d0bea19ac657c7c70db2176a653c67d0bea18c43a585da9933042c08e800e90bf00d442f4c8b90b20ba2644c8931baa211a3a5c74b0e7e1b0a642cc850c7618f42ba85730ae21f1c3b887750cf2016c2d1800f108e033c6ee4c858bea17dc335866f190a1f1c3618f1d0e7e15cc699884700ae1c4e4378712990f17dc40a4c858ae21d2c2ed4c838c7618f433f857118ff1dc43e34c7d8e661e748058c6315da17242aa8f1d0c7617d43e386c50d7a171c2c48c6114e631a47a58c7d0d02113c4088f3f137a083c1068da310ce065c0e0856f132232e45f84c7d83261c6c2fc863b0cfa15546b44c7b8326026c047800f0bf218ec2e6867c98f311bc55784550aa6265c56b4c7782da3c6c030868098eb39ac636c4d1140d31ae31e867f0cfa1c1c81a46c983421b223c0c6970f010fc61f88abe8a671d042994c67955239ea261c3d109852f863998d0c85372ad414d4ba997c22ea2591cbe116452cee5f08b3a96ff2f845bf4b9997c22e625a3cbe1168d316e62d8fec982b316c60a4c0198b630025fccc5b17f12c7662d8b1c9613316c5844b4598b62d125ffcc9917fd2e9e64c8ba696f732645bd4b9599322e525c2cc9917091b3e65f86ce977f32fc5df43cf997e0f3a5aeccbf16b9315665f8cbc98a732fc6584bf5997e2fd25bcccbf16f1310666d8c40977b336c5de400799b6001a628ccdb19b130fe66d8cae97e7336c5f94bef99ae30fa5c0ccd71701122e5f7848a88332fbc20c43eb97de0faa061cbef0185008e5f7802296d32fbc5b4476f98ce1dba37fcc670dfd2f366338bcc9843319c6104c2d98ce30b25b3cc6716cd31366538c4c9617329c585404d994e013256ccca715b131266668c48988733346214c31999a30c25e0cccd17812c4e6668b12961b33345864afb999a2bea45ecce91179214e6748852987b33a461e46d799d21b5a588cce916212c066748b00989733d46254c4799ea311a619ccf518652f4e67a8bd2977333d45dc4aff99ea2bfa57bccf515ed22f664388bc989f322c45e4c4d991222f2625cc85117921ae641886a989331fc4354c4798fa21aa429cc7710a5311663d8852988731e4429483f98ea20fa620cc6d107d30fe635883e8edf314c3b74c3d989e1dba61dcc510edd30e662a876e986731343b746ff98961bfa618cc490dfd2f4e62286fe97a3311c37f46d798761b5a5e6cc410dad2f1661f86d69787310c36b4bc1987a1b5a35dcc390d752efe61986ba977b30c435d448b97a6122a5ddcbd109152ee65e6848a88332f1420c4bb7978610625d7cbc108312c4e5df841887d72ef41f54b11976e0faa587cbbb07d52c365dc83ea879f2ebc1e740c39626030a585cb1101852c0e58780c296032c340614aff9616030a026cb0300992bee580804c95ef2bec0264af195fe0132011caf700452b665788022800f2b640034d0989be281c16a836501920f4c1a5884507a2043455f8d091f3e28ec31a8d61031e098c091800902f20c2419146c98d9234723c0ce410f01406647290189b272aa46c940d38192034a299c1c50a65076e09e81da92832a8c4a04e7b89b239ea261c6c109853af62268ebc88ef1ccc23b4d0d953e34325efc3b117bd0a6e1e8829a9c170f047055043954628ea713c6c11c4d41061fc8a069f1b2a7c7c64ddb9546376a6c5cd8b0d5538861e88e209b7f36fc0ae4ff781763fda7cbc3d51f2d35d634b8d749a732a6c69c503f8d1e360a0ecc52903b1372634d8d80994b0ef465247398e7237226eccaa71bb119063518640a07b2a944b54de3955a378a7c1c01f1f0507b638881eca077147444b503994de11543bd8a02a06f05a400750358f7e1ebc3614c379eba26fa570cc9918b62b8461b80070b261aea819c51d02de3c6a0b2c165001d40c62fc867ca05f304c2f8502d8ae21b0a815c99d14dd3ca679f8f2904190d2678d80cf069140a60e187db050d30be79f820f0d7630bc66b9027966240967dd85c8a04725ec0de8712a043) (q (ReplayFast.packedGroup 6 0x1efe1d7823c851b300466141578d462c1c08b87bf051a431c86e899f054a2a9464781930f4e055c0a890ed8aea18ec3b990bb0f8e211435e86d9219716cc2ed4c8f960e0a3408b8c7b8d4631ec59e428d8f7e0a943df8b072196045c3518c8f0d462c1c3df8dc1052e430486587851f1a25ec39a8a9f1046318453990db137e318c5768c691e96045c6c08aa512a6255487487a702ba0544147828d14ee3e7c1d190eb85ae0d9a871d0e306cd43a60c98065133e171c107820d0b92162c2c78197082e15bc872c1d5168e2fea3dfd0c10d462c1c3df90c7154a045c6d88b3d110231ec0c983a302b226a475f8e7506ce099416f84e71d660f541834c7b811e026c2ec800f0bff17fc31d47bf98f62c1c08b86a30f7e323e490891b10ae216431d836701ae42ea3dfcc7b160e045c3c290c10d460a5c6c08a7915622a943ef872f103a317c6348c6318c2386c7308d551e962bb453990e5032604b46a2823d11561efc64784eb09f23812647cc8f05091efe25084b71cea0dac3df88c910be18ea647c53f08ee110421a8df3043a086c43c8ce3191e27ac5118a2112a623ba6a2c12d0896368c1d189bd137e26a44ab8955002243a429f8285050e12dc37e84171be63a5c6a250e989de13d443c8bfb0ade16fc2c690e78b164382872cb070d46360455882970e5e29e4860878518f61f7c40e8c6114e6318c5768c691cc22a9408b80651a02172479885c7089615542c589bd137e18ec4ab83a321c214fc2508e7517da438e46490baa1c313bc27a8879198a264263dcb07022e43046ba8aa518f60554837815b02c243841d1888305ae248c1b38265091e139c1e8830907d9438682780270d5239a61b38fa106d531ee5838d7515621a8c720811718f643040c990d721a6340481a87af18d6099473488070bee0dac69280270b52003a86fc15f1e9d43763518e4102be31ec3198f4e960f430458387850d46412455890dd1b014126860904921bb0e7449450db889a370283fc4b509661f0a824c6a321820a5c6c08aa5096a0ebc824811121061e9c6e0847709d60e7483f5049873a0574824831b0325432e3518e4102be20346c08f4f05162ac455285f50c6621c459a8055133e432c2d84b07960e436c6d850cb8d7a1f1a63dc6a31c8231ec59e906f0aea1aa2824c1931e3636e42758476960f432c86086a3160e436c4479049073a365286dc3af218143661ce8160a1af064c15f90d2a1ab22cc51150d398ae022c867c155219b17e468d4b078f0a43043518297219a29e45588aa50e5e402c3ef84b518c62bb41d78b071be608f423b8be1115613bc27a895312ae255443c8bfb107e163479885bf00f615ba583c6a3052e43048668aa515621e1453c900b075e31845398c6315da1cbc865839d047a22ac15f8db9032626a400890cf0aaa16fc2e4858d0b16163c0438b07160a310465c90d192a6348a867c23d0c761dcc46487c70dc600dc16d83171d65433686086a31d45432e3c290c10d460a5c06d81150222041c8418633218a43261d78db0a18f360448d8b3ca18b430c720906f1b0219fc33e8a6100c20e7478d50c3807212cc7518a7915622a943ef872f103a317c6348c631ab22e6c7308aed04aa095c10c821b075e0234861839d1252056417d8f1b1e1e391c0ba84eb064a0f6423388ab0a7e0c8c21a82c5192e0d6474888e7002a3cc457150c388ee065c0cc84f506d143063518ab31b0224a4490891b047a215c860839b0c8143063518ab31b02248442b891b167a08f47208d292182045a694c63b0ee642ec694800b001a064c05682b4a1832acc3518d81123608f485fc39b125142f65fb8c96a1771dcc30650b985aa0d847f450b78ff21fd436142619b3636ac13080591ff22bbc1af90a4a16b30545cb50b389b228fa858c5111d9928a66b690af1af2276451450af95d2305c2f850ad97322ba410c8b01050a120c19742e985d20c8a855c6cf0b362d72854cebf015213641738364a14f208440f87310f3a0aaa84dcd9b1b56225a130caaf1b3636ac851909b112e0c14090884704c20d14852cd070aa5428e6cd8dab1e3542862b887370d861fe441b509f81023be26f6c05900ae10b24a0cb75132e2aa46f689409e3f014c78f4f178c1a211c3be87791e2d413e027904e90ef0e3c44b887712754276032808f0e62172284dc8971e360cdc1808d0721332b5c2a950978b422b7c38085daa12b23fc47c8d78a1272aa451f8a3b0aa627b473c896f108d4186554854b20c142464f88a3aa11f2aa46cd8e8b16ea154a26ac4d5005a0c8a846c7970f161aea845cd1114a5398e4df89b50876398a844c6850ae618e2843c2fb08d60244842c85906450486004800d0241420e0888107001d42060b6907f85f63c6a83ec9ed1a1924ce499892d108d135619188591f4a0ba426a8a3ea0f7316c661898e858f065c1638022a0f320746348d5520ef0a141438219043641d60e08368a0e7113c106820f137e26f40df8197109e25f42cf906717e72fcc5fe50718d163c746db857520de31ea7d6cabb1f5a28ec4f88d06a0df056c0aa800ea0db35b45748d7913be1aea835c9190d9e32527d6cabb0aa63eb451f506995121f8440f50678da215ba832c4d9124534ce26c8e751f3e28ea65fc6870c7a17e46db8cbf014234cc66b506395521f0c26d855320c3) (ReplayFast.packedGroup 6 0x207a1b9cd130f3a2ada132c6a306ae064c032815704ca323c15a82af150a0dcc4958bb518fa2afa1b9c6a304ca323c3978157150a0d5c15a819300ca1f842858373157e344c6c087850f7a0714479891d0c1e08f442b881d0eb2113c31d8c6918ba19a43368f4b1c3e0834811d02314b50dce0ab850b0d460994647872f150a0d5c15782b5032601943f0879d103a31a462e8c611c4a3d2c70f8a7320920dcc479860f14b62964424898112fa275c4ed8eed107e066c43c904f888e083a1b9c6a3055e0ad4647819300ca055c6c08b070a9e113c6d1836b1ef20b147768373062141260ab87e10d4609946478a8506ae1cbc157879d103a317470f8c691e96142c15a819300ca12f463288d511ce41244798eed14b629640cd898112fa276c107883f088e21e2824c6a306ae064c1cd8b078e36023486642658d460d5c0c9815704ca24ac5da90d7209231ac56785f50f863c7444c802910ae01542c286810d7a2042132c6a306ae064c13283a31b72023415f87c314e909961ce835702ae1a8c0c98b0704ca0e8c6dc42658d46064c15f90490c1e0e8c04682d914ea09941b5504998d617dc72c457f875e36e21abc1570d4604b41ab857f209e4124542872f2182054c4d490c30a9e1902860c7e11f462082827c57f06ae04b40ab87e10d4613f454690c118d2318c7d18e611aaa2bb40a989a91b7e0a1c00890c30c82128429f904f081236cc224830f087a1bd46f9821d0432086c5d98d6d18b6163c39185c6a09f10bc5678a3309be133478e83d70896413c01a90c59d160c8a320c6a31cea0dac75f80350c7642ec32050c39b023a0c1c5885906cd43063518157151a207c41090798f0a1cbc3988d13156e1e746f94fa398d2318c62e8d551de23e8670f8fa08aff0d5c09681570d4641bc0b080110a1615fc15a82af0e623e8c55f84d91b020dac171860e9f47055c3518c8f150a0ad43f08af3103a31a46aa8285050e08640df907916ba111c25d8b1902022d4a2bfc1610afe3a8e1d18db28aff1a8c1ab906f02c23a8c2bf83a3129e28cc491457f9e3a15fc42f8fa306cd3a8e0ab86a302c22c1e56783a3129d0d5e3518b071d460d5c824507f90ae1612824cac51a2636044458e591d06230431d86df0b0a0024005817686af3a8c583812d02ae1f843518a850e5e20846348c6318ba35547788e1f1f420d5c7b1cabf1a2636046a68d5d1d063aae42b8d2886af0d5c25e82ae86af1f840968a850e5e20846348d5518c63bc462e8e1f1f4226a400882b51e96317c70d8d5906ae140c28482af0f3a3aac140825304aa06fc0cc80e306d13aae284850304da087410c8f63088e3aaa7b1d00f041601bc7b143579aaa1cbc54287e1050a0a1c81481bf03820abc3ce821d043641e41ab8cf29f43244c28586610cbe2964142858d0b1e177405f876b117218ec31e85f1215e1b7c60980110d9e21242c24ea3960e055c3518d451d463b1c445839d1d053a8e54684fd025a1f84397882118d2318c7308d551de2069410b839d13520044751853f089a110421a8df3043a086410d8eab90f22ecc60b8d6d0b1e198432d89070be13a8e25084b320fe099c0198f1c9a8b351473bc3af1b6535163518157159e0e741d78d4c960f1a8c86c8b07157e3604338860f10ae18ea583c6a321b2323c15a906f00220584096815715e62c1a647cac50fe31fc46c04b078e5e0abc28587e114fe20746348d55050e07040df9029050a12f4632821b043a41e41abcf5d088e06641f5835716a52bce3ce82ae8fe3222c30745c5809217123dfc6a302ae2a343978acf103a1e1468944999c8220343f84157893243040ab84e1a192045a0abc49902ae1a8c27086410ae615d431e8db1167a23243abce7506ce1b6e1fa82e689c31a8c24c84e10c6331ec0c944e18d46430424c81571e3a15d41ce89a88933055c35182970c62190408b85550c7a344c53c8ab1154a126427087a702ba054401a836706d623247d044e18e5e064c032899f0f3a2bcc80544998d460a5c0ab8631022e344c558872f21822a9453c863d0c82155424c8c8f0fbe20840328c6918c631840c98e611aaa3d2c5768a7301a2351411e88c91cea0d9c25082d7063a217c00789a90db61b9c02b84f909c2085224cc6a302ae18c408b863d0c8232442fc849920de058401a8e6889331a8c72081570c62045c648823d052e190442b88a510e221cc437863d0bea17e46898ab12182064c86b8d2514ea434c0288a6108f210b478d8daf093239d2318c7bf054a1a8c0ab8b07020e18c43ab87bf022a1e748244757954a3604490891b10ae215431c8a3513de1832318cb0702221efc3d39083022a055c35182971c8220346c090df0d022ac431885f50bee21c42d4823d114a1b0c42a8dc100ba1d5c0d986ea8f7f430458381152106041c06d86a3052e1efc8618ea315621e7455247bf960e04548609083020e044406d86a3052e39046c08ab1154a1e7486285f70f7d2c1e0ab86a3160e344c5588aa520921e744cf4b078d46430475586a302ae18f414b90c11e3a15542ee8b0721ba04b454f87df0e5e20846348c6318c239846aa8f4b1de22bb4539865f1cee196c6c0858d0b162a946a2823d073a22ac48a8c93192a310462a90d0a1bb064c0328c8f1d572ac47514c8f953e1f7c3978eaa960f1a8c0ab90c11922))) (q (q (ReplayFast.packedGroup 6 0x54c87642c9812e1384164466d85d63c3a320c9e914ad0b260ab86a3012e0d3c1ab8acf0592175c3e18a33057e02940c989a902a6432432045d78d463c742ba89a90c610d5e6398dc8869f175c15a85d70d46025c1a790830072045408b80db02ae142c54287e10e6619b41ab814b157e37246d88b3d111a113c45f88c116321e1440e8b5318c212845398a3712a22d0258cca35147618e437283f912ed175e2bf834f869e0ad458c8157012e0d3c57289130296204c2858a850fc21a8c3998c37157e37246898b3d0f0a0714460881d0c7631a462e85cb0bae355470f9023050d30de399850b150a1f843ce881d18d231746308d551c3e29cc14282872052296410d876d03823d745a0cdb1089e393a58cc34f055d2b96351907102020abc55f904d032632c4837473f968e338a1a7c09706570e8c6d842c9812e055c351907102022b3c65e87c30b420afc052873f0326176c2ba906e8203372448e8b3c812f1a8c04b82c902020c9e561834e8203025c15d82c9012e055c351810101b6045408b82b7064e0cac55e87b715ca35742498e82865712cc54384fd089a14fc5f3873514e62f946ac8d251e76413a193c101022a045c2598157150e13f404b82c9056e113429f8be714e62f946ac8be30e6a036c4958ae51e7626f44df8cf513023d747bd821b13b60c9c5dc410182ae2a1c27e80970d460ac419587ef056e113439a8d291a2a12dc29f8be517c62f9c6ac82751c5229cc5a08eab186e04b40a4814303263a445ae80651632083c080819b1e763d0a694c6a3012e0adc39a844d02ae0cac3f782b1150e13f4259853f17c62f9c13a8e1f1c5229cc5a08eab1a2a349446a88e71a5230de1428287043a086c0e08c369a531fbc54384fd025a05240a181931d2235b40328d29121a35e2692c7ef150e13f422687350a7e2f945f18be71c3609d47148b4105d241e435d8f6319b7050c66cc21905090cae16480970d46058449581931b02336c419882d0bf217d42fb8a7519b23492164c097057615fc351809705920e745618d811a2639643d988c311820caa164c097057615fc164809702ae1a8c1588d151ae60ada195c32b0c7535ce543844d02961fbc28584b70a7e2f8c13a8db51f410cae42f83668593025c15b873502ae142c04b86a306560e7408b82b7059234542268a87096e14fc5f38e29113629cc75589bf137a33d44aa895312fa35cc4848d7917f230042b78d20a0f31e447a8432b812e055c35182c9073a045c15b844d1a2a1f9c3f68a870a1612dc29f8be317ce29cc4df89bd130229147bd8f5d04360cac5dc449390ae2154249504f91aa239c5b0819b0f46095a68acabd1a293e464df8f7b13793d8e2268eab15d201bc7944eab832e01ec10742e992aa1e8c51342c98562025e35182e90592025c3accac5069f1d646c0409785d21a8c04b908305920ad4398834f0072045408b80db02ae1f845428b6b18be31a46318c611ab23d2c5768a731682319455f8d811a9a3a0c22780851092083c4df85c91fe6065c0cd8d4592ce15bc5fc8cb498cb1e7425e825504ae08745d8c2191b9d2d060e1858b12fe30c2164c34f012e420c01c8115022e055c164839b1b650b26489814b0a161f84542872f104231a46318c5d18c235547788e1f050a0a1c330865f14b6296410e821b04321bf42c688b9130242bc2f88c1316821b3c5df83cf03a60b240cd8959088e12e4586434f85d2025c8418039022a045c08880db02ae1f84351906f191e0ad4542872f0cda24ac5da8abf0f3a12f42a4881d1e36420463482eb089e02147c88e25069e0c42336c1570d46323c1ab8abf1b0224741cd823c892728d431c8a3f0efa124c50243578a162a143f0879d097a319440e88d511ce317c62e8d591c3e095c12a8197033608645748eed121e20fa174c097022a420c08b81070222055c3f086a309fa2a3425983570cda247c397882118d2398429f810d075e10bc38d82fb111e0ba2336c0970aff0e7408b4357812e351408b4265832a085204bc6a304ca19b404b8f6306ae025c15a87310cda09940ab87e114fe20846318aed0afe357472c866d06ae099404b86a3056a1cc40ab87e114fe20846318aed0afe3a0c4248d5d11e6317470f8c691e960abc0c980651e623fcc82485030a12325c5718bb11b6e3aac6804bb1897a23545d8504994b234a44eb8ae29fe7111c757c199041d34a652d8a591dda26044ed819b209e325a2bfc6a3032601946c085490b923c6c44b8555063618ec78e88c91a51025e33686a306ae064c0ab87e109fa2a3404b857f123f3b1c3accd5d1cb115fe397882118d2318c7308aed0afe315c6dc844b075e14fc2508bec8aff1cbc03282bf0f86247c78e409782ae13f433682650d460d5c0c980650fc21d642bf8731012d15fe0ab87e10d460d5c0c9806504ca19b427e87591d5e025e62b8db9012e15fc5f68d4307ea222c1734eaf84ca055c54686a306ae1f844108c691cc2064c032866d09fa1d64757853f094212d463ece750f7f3afc72c475982ae2a34351872f159e1efc6c08d4d18c6317463088f31d06112c5768e1f14e6296c52c8849137e3cc44bf8ff28cdb099435183570326055c0a5866d056a1cc48608a79150a29fc6898d810f7a222c72c88c10c7600a42c2466d84ca052c35181570fc22a347d190c120f2) (ReplayFast.packedGroup 6 0x2bb404185c90aaa18ec2ee85c718c229cc7788c691e2a38b43f08a85030600740f78f310b1e197c483854d089e111421c82ab01ba2d746b68b9317660cc473d454d9b4626fc2a3cd7917f2419a0f7c72f1ffa31a478a80830306318c57685c90aaa18ec3b985dd0b8e16246aa8e2d0fc217dc2fc89ff185e0aac11a87c701ba1af436286d90dc62044340816d001e07bc1ca85470a9a0cdc24f41ef803a15540f7802715c3153c1b541ef842a00dc0de81ef058a0a1c14084030a06087411f8243186a325c5708bb2986b255c2228b0e985f318c576872f0b8e17246308a7318d23d2c62f87e1150a113c0d381c31b4626f44df820f20e625f44ab8955047e30bc6068c3c80671f343978097045618c47fe8c691e2a00cc35180db19320bec61b892b1d0604f461a9086986f3534577823d1d7e0e4428b854318de0f5a351cc371a9900ce3e68097019a1cbc11586311ffa31845398c5d1c3e31a478a8d5518be35643f08a850276142c7d782870066036c08f8c990306086401c808100ee3a445a186a311e6296c4c0897f03a51a8e5e58d81157e08f445586a30812114425d83dd04ad00ce397822b0c62025c09d8ffd18c62bb43f08a851f4600cc58cc23d0b9215543544033929e18c404b8065010211ac447823d128e00ca3e6c0970e5e08ac3188ffd18c62bb46348f15073e0ec46a6823d128e2c6406d87cd0306171c096813d175b16245d647cd9632036c04b83b104561cbc3188a850fc23ff462f8d591c36318c77880cd047a22ac1cf8d4d157e05fc040806b00ee1f34115809707620204235807700d6019458c80db073e35343978631150a3ff462f8d591c3603344a3823d157e17dc6328121097a346c12a8257018a0864007802d06460e0c6ee89d51442255c6734c658ec2025a58cc097076208ac3978631150a3ff462f8e1b18d23c5463180cd047a22ac1cf8d4d128e2afc5768b1918ca060c2e485c706a20d542aa8a2709c21aa44a989551e6231ce2c5836298cb025c115872f0c620ec454287e11ffa317c6ac8e1b18c63bc4066823d073e35344a38b191156223c55f8aed00ca02040358077030211ac01987cd855612f412a8f3b04323a446b690af1bd6196c486858b1af23d0c3acc8e705d100ce2fb8c910d52155436f85bf0b0a162401986790f9a1d6261bc23d1d7e38142a18e74963304b409e85f7192219fc33e87070eb31dc440846a3968626f44df898112fe255c7bd8c9703a6089c1414631812e2acc6c0892912420e94447422b812e18c41da822b0582047a115c097058208aa318c0970c622b3c6d24631812e0ea41da83bb047a15fc75f8c9905f60cec7598e0907da31ba2bfc23d1c0a3afc6e8837385aa0d9a0abc5f90cfd040637c8990812f025c15281011d3a025c08082a3133e055c0ae835706e60444841805d1722251c78d8897167a0c041a283d686e7025c35181010546055c0ae863082af055c5428101012e1a8c86d84fb073a045c1b9853f09420e8c49180a70f4e064a1b9cbeb1c5a040463d86a3012e37043998157150a04040c98b350f4e1f742ba881d038f1e1478e4101812e0a94351810116321d6458c81010d46247c35180971b822c640ae857f022e267c0c98065020236cc224873102ae2a341b9882318d23d2c1078199041a318c5768e6118be386c25b81c70a7e001413786fb0b8d2eae3ee88208aff0ebc2bf43738f0a0dca07ac0f5202d071e3ce8a8d0e6214fc6a3820f041a3aac27b819903362ecc43c8d6d196e071c6fc89d918b52c6604b82a3074615fa589c3d109cd15fe6d98101812e04041514115a17a15ba080c1010afe045c1d7809702ba420c088811505f601745c88f1b15cb357411e457f8afe04022ebc19b0f2e095a080c6a3012e436c3978157150a37042eb815d032601944cf81010fba20846348c6318c23d2c5768a73041e066c2e48be1137a213c8744899a17618ea080cae5012e1a8c2eb815d032637040ab892b176a2b3c680810d17223c6c02980ad1132009c0804ae5812e1a8c2eb815d133e064c0328dc121b61cbc0ab8a8509662b943ee882118d2318c7308f4b15da14fc6a38eab1fe613dc1d78bb30e36171c0578e8e95cb025c35185d702ba064c49583af160d175e3518157012e0e742eb872f21b6267c27d8dc1150a1f744898821074631a46318c5d1cc23d2c5768e1f0a7e296c25084a5095e26044bf892317661e9c5a2819300ca083475381d48baf025c59a83a31a010406519836a812f025c0808e9c89c31e247a841eb93b6295a080c1eb02020aea1a7c7b71631040604b84e102010b264868748820307ac04b810106ae20cc2eb41018afe07ac15b86a3012e07ac68a8c7b0d46064c096844d012e07ac1588157150e13f425b853f17c609d46da8e1f05921cb408087ef12260a1c1428a5b037e087477e8660859311340ab8a870d46025c0f582b109fa12dc29f8be714e62f8c70f8275032604b408087ef12260a143fe8a5b043a275c7bd8b408203040433788331b6d07ae04b81570fc22a141a7835705922afc57280db022a044408b90830f3a26a425e8039011e0ad4399881d18be31846ac825704aa31940cb81990436086437681c312fe35b45d98c31080610ec2848b130b1207ac5d54ae585921a8c04b834f06ae2afc2eb8ae5055e31ec0c989a902b2)) (q (ReplayFast.packedGroup 6 0x37c077829f1b922afc2a8851d06d22a144948883047a27b46eb8bd510160a3c4d38e8b1e350da60198e330aa2147404b80df01de0a7c6e48abf010237dc3978b6b18be31a462e8d591e963c5470f8ff303060334096813902661bbc2c583ff06d224a42a98bad86323c6a377c097053e020439786319962318a1ffc72f1fe6162c32a83690aa610bc6b0820d1d5611ec7488c971302103c52d436989422dd407a85d704aa100c5748e910d76088464b430195223522075c9570601037e04b83b10aa2037c5428a911759037e04b82ab0102154414c80331c6604f43ef83690e5e2dac62f8c6918c631840668e1b1aaa3d2c78a8aed14e6060c79880df01d6069c1a88355037e2ba45fd86ef07fe18c45138ad5093b25544a9856f1ca10ffe3e184db1f2e28fc51d83ff0aa610bc6b0820f093a065413343ff89d6144414283d7042e0ffc13346ef95662afc318c7df0e5e20846318aed18d23c5462f8e1b027a060c79880cd06a20d545138a2312aa254c3778c0c89ab04b40c14369812e0ed404b84d518860af404b83b10aa2147404b80331c66036c26a8c431b922afc04086350e5e37dc3188a8516d631a46308f4b1e2a29cc7f9818317be04e40998553147e10bc6b089511d5611ec1b489b88c632afc49490610c6137de3e787dd12520c845ea4dc981021cbc54884bd0f3a402c62f8c6918c6356470d8f1515da175c12a80f503063cc409c813315d2171c2c586bb0eda2884511895311aa20fa621c551012e1354040803301b638cc1d88299027a060c5958c63204240445d6cd9b20c52b86441909289ab025c1d884d48d473bfc14082870436143226ac551006618d406d8e330e5e025c235829f0fbe04f4155894d0d46317c6348c6318ba31846ac8e1b1aaa3c547788e1f03060334032806b00ee2b845ef84d51f2e154c51d908f09d614444ea8a85050a0f5c52b821904360f641b4c98106d12b8604b807700d600cc719813d0fbe036c54884bd1e76095c12a8219047a22ac857865b0b7216343accd6d097a35e43ac8c428d47206c7fe879d1252366c318d08f09aa382478d4551873e025a222c3950a964242180c445137d00ce04b80330c621a8c0418bad060237dc2a88dc9074a202414c8ae11b02344c741885710b22ed631d8367067242ea570c44f0e5e2acc55f87dd104231a46318c611e962bb45398eab041a171c67a8da3137a3354024898121c915461808bad0c621a8c019855112562ed48198873114a21645704df794f22a145488d8109b2248442c836a92e70e9404b4551812e0e943514301975a18c404b86a3010600cc39780db023e326401c83a506020a7c22785511b0224a47418a850fba21244108c6918c63d2c78a8aed041e3aac0c185c90da604cc7644551889e020c3978a7915662afc3ee882118d2318c6308f4b1e2a2bb45398eab0306368c66a81331d250c060198bad1932025c31886a301060e940b4851d0e5e24ac5da9033112e31dc53c887306020d7c1ae83370f9e200c45283d7104225cc634829f0aa23d2c2278df69013210c7d44803900620243614bad8d462c661d8809692eb177431d46a3806618c404b89751a2a2a143978dc9175a1a8c066882318c62bb477880811632244c040813f0fba197c2ee863b0aaa3be25d6c0970102036c64c8bad0a3a35344a38c36975b025c066882318d2318c78a8aed030604b409f894f047a251c5d685c692eb18c404b80331dba25d404b86311a2a2a14066872f1046317470f8c6315da31a478a8f4b18be386c6ac839f1a9a2afc019851d053203bc25e825504ae060c6e48197025a3a3c44b823d0b9223247d0c5550c753d8e4ab8f5193b6275c29c4975812e18c401989751dbb020414f4d7387ba26fa621cd6d1aae35e44ab83e711ce310a4bac0db012e18c468a8a85019a1cbc4118c5d1c3e318c5768c691e2a3d2c62f8e1b1ab20e7c6a68abf006614740c1812d1ae612f412a8257032a372407a85510a9e3a3c78d8897111e08f418b8e8b11920d142e483d70aaa100431c86e112e93a3e05c84bd150a1cbc479892b1d061f747988139109241245ae8d6d090a2d5c6bc823111aa13826e4c63100660a7a6b9c0330c620a62694c92b206534964218841127d3456559896a9a03083c21d81d50411339e42790668c63025c1dd863099632bb42e34c7b8ade30d65fb8f428c63025c0198c350c6232641d48c6585f605a411d4c3785f605a478d4c35986a025c4a38da4986b00cc3188d810f9a15fc7028acf021a2e423e6c3a9012d18c61da809684573b7432d41ef992e2dec16840338e5e025c1158631150a1f847fe8c5f18d2318c62e8c611ab23c545768e1f14e603343e6803301060e942e485c70b1207bc06d811f1932060c01c812d027a04bc144892b157e19f434085dd0bea20443768c2f0ac200842af8251208e09c45de8eed17fa21942cf4c2f800e3c645fe8bf10b3e20e44be9067136907be01980970e5e08ac3188ffd18c62bb404185c90aaa0e9477887e10c7617740f788f31bd624aa0f7c7cd0066025c397822b0c623ff46318aed010617242aa8f1d0c761dcc2e38589074a03346308a7318d23d2c7128a851b022afc0f7812d027a04bc09a868110221af43e3905705560b142278311137a083c20a8ae705ee00844ffc007170507be3978ffd18c6) (ReplayFast.packedGroup 6 0x31746308c6d1ab2386c6aa8ef11c3e29cc14f87df05560374133800716ba35b42808ab3167e33742a984a115ae100c228821d04360fba228c2850502094c27f81d317661bf44ab83dd13710ffe04b813f019a11ac55f84d9053e34242a987df055613ac73c881b150a244c6348c6318ba35547788e1f050a37ac52c821d0432127214ec09701be033405e8081010611ac03b806b00ca00cc719872f1522402c62f8c6918c631746308d591c362be46aa8ef11c3e29cc06987df0556099c559829d18da39e42a984a115ae095479d84030432086c5ae8d6d19ba0fbe5d989571dd50a765598097027e326485c8323047a0bac17f88ab15ae154c1b284eb064a0a141bf821d0432244485780071ada196c65d8d790b164342133c3ef04323eba069c0971dba02f606f80331c661cbc04b80bd0fbe04f42288abf09b20ffc6348f4b1e2a060c06d8e7506d6034c5f68ebf066e141c2a9842f072a0af410787c3032a28ec14e82668a0f366c28b874f07fa0f5a069c097006638cc05e813d0e5e037c3ef845107fe31a478a818301b6317470f8c631de2355426c8abf074a141c68485b9057a13641b58e75157e1f0c0698d328b73025c0198e33027a1f7c155846b01d2154c2758e79050a2a14489821d1bd6198452c858f093b22e485743ff87fe025a228c097006638cc05e813d0fbe037c3978a911042033462f8c6918c631746308e1b1aaa3d2c78a8aed14e6060c7988451093a069c6f881bf038616e422785c9041e368c4df801d047e1b4c8338bf119723c6472f8101016e276461945b981b60f145d1858301d20374003458389ae3e1a24ece331e62025c09e849d0b8e17242c5858f003a0aac06e800716ba3a4459f8cbb191a160c140821d04863d0c17489550aba23bc51089d71a45160e0e984390b7112761e28ba3055603a406e8bde88a3025c0198e33017a04f43ef872f152220846348f150306318c5768ef11aaa037c22881a7037e141c15e849d0205141e09e80b7016637ac1bb828482073b84081449d803a1722228c097006638cc05e813d0fbe1cbc548882118d23c540c180db01be0e946368c6315da3cc46308a7318ba387c7788d5518be386c6ac80cd08d60aac07480dd0a020fbc559855309422b5c2018ea71d222ba466f8bcb19822fec2288101937a04042e3445188a212741e583dd1442289c129876d1ccd0fbe09e87df12263ebc28583ee8a0304f42758e79050a244c1f7c21d1bd6198452c858f13ae42ba05ec0df006638cc39780970a022afc26c829f017a036c73a836b058a141c28e86a30532154c22780e901ba0fbc23a84030dde2e3418880cd0b0631a46318f4b15da0834798804713fe0bda377c501053e00cc06f84d9017a036c73a836b0a0e1a8c227851d05321cbc5a88e2d041e092c2c14507812e0e9426c8abf1a120b6428c85531ac2126c51d8a370f7a25da05ec501053e037c26c8abf006638cc3978097017a147414c8553085e1a8c0668507041e0834755819b0b0631a46318e251e2a2bb40c185c90dea04e40998e9115d22d0c5fd81d50ade104c42883108b072afc06f84d90aa600cc397900b10362a143e7892908aa21bc2da88a52166216431a836a8a0f2d3c7148b2b15da31840c18507103502f6280829f01be136455f80331c661cbc04b80cd027e060c5938b2516522cac6ac8b9d1c52226c631881b0fba1f5c3e885210532154c7f9842f041e0834755819b177e1aec5eb85c70b1e19445748f01079a103c20984c106fe02f412a450181be00cc719872f012e2a44066882318c631845768a730a021d6406d829f0b060a6406e8c43089e171c6d1858f0ddd310e28e8e0497bf3a9c00348d593b628823acc501012e2a4439780cd104631845398c6315da31a478a8f4b01be00cc7198183027204cc14f82990d46113c6d18eab0ddf3a4c66a46a38a3a381464c8949186d141e32985c68a03025c548872f019a208c6308a7318ba387c6318aed1de231a478a8f4b18be386c06f80331c6604fc1d2818301b61a8c14f829901d203747538c6d0a320a6404b813f1e622ba47488b430a022acc283820d0b8e162c0ea85b9882e26f2283cbfb085e154c250849d1442289c457883f109a3be2280ce911fe6244c330865f0b1616e43b48a590a0e140464b46a3812e2a4439780cd104631a478a80331c6604fc0c18c6315da3d2c3eb87d1053e0a6407480dd1d4e16e65748e910d762d0c0cd8d008b0703a414c40df812e0ed406f455192f626f21b4c58d0b7d077e20183d681bf00cc719872f012e037c07783690fbe04f40ef8081088b060c5958c6307ff033440d41df812e00cc7198369027a1f7c06f80ef0e5e15441ff8065010601ac03b846b088a2afc066881b18be31a462e8d591aaa387c0ef85531b362a142c141df88d603bc250854117be2dd412b81c51d1606540ef82150e0610b22c1cf970aa613ac288828507ae087410c821b07b22ba46b68bb319c6260452d8a57120e27a2222c7df0e5e2a4425e879d0602317c6318c611ab2386c778825704aa3cec10c84450cc2196c45a90ae888b2ba425e85b90b1a162c3ac86bb11aa0ba21ffc13d0fbe1cbc0c18b2516522cac13a889b18c63ff4180881b1566366c3c2878b0f2e11142a985c716ea162c2c78403211a160c3514369812e0ec404b80331c66)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c6ac82751b6a387c5398f3b050a0b2410c90af215a196c41f85bb1b4517ee25b842f088210d410a81950bf62d7c7a3824e8bf710d4220813d0fde13f413a8e1f1eda0a1410c849c89cb1cec27285fb0b0a18e2767c13d0fde13f40c18b2516522cac13a889b17d23db4142853f0dea086c22084351a3d20963e6803315922c6464c80970d3e24ac0b688251d9e17dc1dd823c9d9f05b44958b1900661a7c33e86390b56018442b833b108d20966b788250b521a021b9c7cd1e9e00cc5648b190d3e025c7de83bb1f0e38147678b9106e60fb23abcb190aea15cc59e8db11d7e1d5a36dc6db1ce93ef604b803315921f3458c8c9902d20eec22c4fb580662b241a380969f5301fc6d84f4f806620ca76ec2e71b613b261dd85289d5f41fc31c47cd80661f345644e33864a3c3a6eac9bd137e29344aa89531b91335e2c78e909633025c1da8b18869f1a7c11e888f069d124e019869f1b0221b43db88a51012124a58cc09700662b2434f8b19073e3532477c9d714450d3e45f88c1069d1aa65ae8e8d079d1a6e4eb8a588cdf19bc6ea8cd681271fdc7da4033812e00cc34d8093218e0d1c559411b894212dc08d45ff82de3d3a049c033012e38cc1ab8093157e0d1e1dd8db0824b00341a380c51e1e225c2118306812700cc74e8eaf006638cc1ab8a79012e2b3c35487dd1b622cf44a388ab1d7e2f7c092879d103e317c6348c611c363d2c78a8a7301261ccc03f844f1b46099c4de8183041e27644be82490d9e288c64688ee8127025c75786a90fba00cc34d8e3306ae29e45678b3d1d7e04943ce881f18c63bc44a38bdf111a36c404985750bfe39d41b384d105cd17fe01983571932152402cc89700b20e42049cec90126042c2ff4ec99dba32647648ebf0c72232c3ba874b1402176c0308aee9f47121412a46a980661a6c7198357159e24ac6d88b3d11023afc2fb86a920063dfe2ba8ee182da402276ec63b1d9317742fd865b0e9616242ed4eaf8066025c1d88db09d1f2d7c13a82809c6700cc04b8caf874a36c2354c5f70d361aa431c811f1932169433e86791c121dc46574df79e962f0a6f7c50b14b537265718c0d192e34ce4c08a569a032dcc67e4cb995c635e47a182251ad932c670088e7966206aa3acca21148e26d2133cb3d11563a744de8f7b1c9d09864a988e7144d06865df81a116b9040e6268cec8067025c081826700660a5c7198aab0eb224a46d9888b1cb23afc1308e7506ce0fd46e882e705f2225c004800b02e60a3a130cc9907760982621c46d0aa52e365c8889684cf099c04b80331bdd27fe5c88e6a8c6b123470242678eb2040c0198ac51b66099c26c888b1cb23a0c75f8ec71cea047431a90a884cf025c01981030eb236cc04182670fba29fc05e8c5f18d2318c6ac8e1b1e2a2bb40668b8d111639644558ebf17be060c06d8e7506ce128426b8ad709a2150417380e901ba100c44b8009001605cc14f87311c2e171c2c6858f1d2235b45ac8d7913fe21345114bdf825a04f481d4b8d8fba2b1405e8c5d1c3e318c7788c691e2a29fc6d9808311e63a0c4248b8d027a37ac33081830b1a162c2c780db016e2f7c26b8ad701d2100c7488d6d198235e44c789d714a52f7e73a838913812e3606687dd017a317470f8c631de231a478a8f4b18be386c6ac8a7f053e147414c8b8d0cbe19840c1858d0b1e036c05b80e913823a446b684a115ae2d646bc840313fe22c45114b8d8e62033453f87dd02fa04e40998b8d0aa6128456b85d704ae100c0cb81991d22325c6598bcb93b637e25c6c42f1a0e083c1068eab08f606647488c97081e105c52d49ff93b627641188f64938339d42a983371a0d1d6601980970ddf0e946d946a393b241e44258a208207025c1d881028b7325b44e08dd11bad15fe70f8e0285f321fc72c8aab125211545ea8997118e0be47de88968a5b33642f84501967e074a14ac4431d5d099e7198c8e820700cc6d940df9722058c44b40bd94fe429a019c097017a0eec04b80bd00660b04081403384ce037c01982950a0214a2247c367091e0e0c1f684e68a5338145c8852785aa3b0c1b3437397220e041b9450199320d7c17d816912923c3a14acc6507dd040e05e80970776037c08f82671f0e138c13380df023e3e1c6d78403094202f454f8097006638cc3978103010201ac03b894d1c0a15fc14a828909d61f847fe8c6918c631747308d551de2387c29f8f6d034a110424e80bf0446196c5d9858b168a074a24ec0071ada2cfc5d981d313b611464bf8a568207099c06f8ec3012e02f40198e3308a204f454f872f0fbe20846348f150306318c5768d5504ce037c08f8f871b5e3a2c26e8eb3034a02cc2e385c90b1e0074081445184ce037c08f8f871b5e14a470243ef92462fb400742678f9a02f2069c5270a5a0f5a05ec097017a0204041846b00ca037c13383ef01a6036c1ff8ad70a2e38121ffcc6d12462fb473a836b001e3afc19b82d91efe211a1f7cabf09b241947cb855317da003c28882fb07ae0a7616a832281a7037c04b80bd0106099c14e807700d600cc719872f01a61e7418087df027a317c63483c51ab235545d1800704320a1412a8281081e12ac25d8a2a853b047c2c14267812e02f4040808308d601dc03580df006638cc39780cd027e0ffc548829d2016036c62f8c6918c6) (ReplayFast.packedGroup 6 0x3a743cd82b50e62206c6348f4b18be35643cd80fb010a1cc414a820d081e09b40e182550b8e075c254858d11ae23a429c4d539ab61f7c3cd842f1aa613ac2a982b5227e1cc489ecd5918be206a6a9d1411aa644f28a0c79b01f644f462f8d59056a10dc2219125226e12a464b513f81f6128412a8257224a08641ee8403086e355c5ba86b511d6075a89ec79b2277206c89cc7310569449612a912504ad44de83b81431d2144d609780e1030544ce019829f055603c47a38254a263140c5d9512f8d2e323a896c5e30cbd44ae49986710b0218ea894c1c5147d449e1ef83db144d44961ee8f46a24710941eb51218e3a162c4bf8bd2a23f3d1c129497993a621544bc511d8ade16fa7f7c1051fdd446e6ac8d9704ae189c2ab81aaa233156447651178b16196a848caa31666133c84851159ada316c05980bf0e46155c4118d990c4d444e27c911182960a12887cb4518b6074c3ea8282a21b1f6c38b881aa2170a0c13f87db0162359a85ac7e10fbe390245dc8bb0be642d419a5109825e3a42883caa51bad44165379023134d440e87f8390a2030d9c87fcebf1a1943f66cd8552a0bb240c480816e92834174497894097572a245d54e3f82c6003a402c42910f61c244d24413841a2b9c20980471c7d1c4638487108c6b201431a50fb92d2211a012c02507720a8a87cc6c10c150d0e4b48a3681bf0f541e9800d02c60d0c06f82dd071d43de2d2800ea1df1b844bb4ef5912a24c2371c06700e635b21abc20d1c522ca2012c02500a30efc1514025a1de136428e80251dea0cdc19c8ebf21da3584007855305f630dc5548299053e0e5c436893105b22154191805121ee10b41eb8f11036a1afc3718356a1ef268c360870904720a4a77ac02509b214741c7903b1d160bf417d800f21d2211c45f8c6f1de943a616c8364804b136416b83650a3a0b5c87880251efa3a2c87a802b09b20cdc75f838507ae211c4b790e89efb3df41c750f189b20daa877c4d902d2058c00790ef21e143d617e832310da3f2a879c081102943c616b836b06ca00941c18f7ca1df0efc0ae50ed9a0e2aec2a950e993fe358478850e5837e3b9286ec72d0359436e0e081bf1c7d43663b9860a9ff7060c7fd85c69d0f3a1c2e450d781061722869c4eb112d43360198db111022cf475f8e7506ca0494864c02d024540de0b19036a187255462d46d98db21d4a860c0e9202d42f63f7865e81c7038c85dc21904a92ffe2cf8bff166d42e643788a4a15b429c7a14e679c36356479d825504ae086c10c90871ada289c5108ce11ccd42a60408db08e231c44149416582d60592853c79118d71f9c63550939ab2094a146c59f051a2642846cc3f12cd421e36a83e91dcd41ce7a38bb30abe316a838c0211aad41b60cb8e90a0cb26f44bd845498b3275462c50639dce087c6ab504f9522402a826c72318b540d64aa8d228ef31de481a504b92222b8a81ac77d1ac5408e5ea870914dd40764108edf1c2d40260cc8dcf1d22278c64b50038332065c43c8bb30d7617ac6b64ef59dea0f5a7dec08f20953ed68368c3c9eff407431d4f4f982a35e236fc63b1efe1b7a641c16d001d31ae4ec821d18791b7e6418c6a823b17e431d85730dbe40d43618c7f19061dd433c80cf0b46047279ec16720613c260428df29dbb25f45714ecf93b6276458d4ddd93b2295a692c74d0d85344e2c5871f0b8d335610d84ff05092fce4be898105ed2ed65718cc0963308648574b1380ee35b24b9ca7b1dda296452d87490f46276c4c0883f04ae068c43c493f826e04c4748491b8f5a27bc51a434d87a20d323a3c7470d8520964fe877b07ae202e4cb84548f9b27bc51d4757850e06fc83b473b837a3c2234fcbf30b3d05c606281708c6b202c36145fb96c638a410445bb94e626f22c2cb8505ed13964eb890714b1124e38e8ce886e7255439489be86af281451e434f8b1625fc3308a5b185a33f2144ceed121e35e208ecddd108d025e4aa86d6806700cc34f8b19023a36041a7892b1aba3a0c42b8859012e2ed4689409780661a7c08e834f1a9a025c1dd8b19023e036c019869f023a36041a78929125635341ab8d5d1cb2124c53d8e831092025c04188f3054e0a243f78183164a2ca413a8db51c3e38a444d86610b1a0ae439a844f1be23aac8248ff319aa140c85e434f80661a7c58c811d1b0221b41b9834f1a261ecc272893f1a4a230c46083671cea18ec01a83f50b0a3b72272c34f163200cc34f811d1b02248448d885710b218ec1b380d71cd10d3e04b811d00661a7c6d280970dde2c6408f809709ca326401c80db06e604fc019869f023a360447989731a2a0d3c6d8823d0a161fbc53d88ab057236ec39a81831e4e2c94594858d04ea36d470f8e2911364124142865f0b92087410c8561215d139601982a686e700cc08e8097074a3b4208ecb1900661a7c04b8a7915922b0c558837309fa047427287b91e3a15543e6875707763e1c25082ad089a020439a8f3d0a7d13963e684e5023a0dcc0198abd15622b2458c8f871c0a18d4589853089cb00cc56483bb012d047604b803315920dcc55884fd157a2b0c53c8b190d3e036c08f811d193212dc01c8fb50f9a209409e83bb05f608f4447833b009e015c272844d010238aa272c8ab027a1fbc25b84fd14f23b3c03b883309ca17ec29f8be517c6)) (q (ReplayFast.packedGroup 6 0x30ca70bc957137d31364eb88d3189937168a0883f13ae31362f089071899361e4848eec9b0b3c1c5118f63144d2d5647989131b0924864c08f50890700cc70b9003056a2acc5aa89210d2e0b1c85f872f1ebe0dec019881b18d2318c6308d5515da354c5398d87055e344c39785c90ab2155c6d4855b1aaa3d2c7f98f252222154c217820d0382120c65b8cc5020226445488dc489073554574887902860394061848320ed361e55990bf0066021403d8d87047a22ac15791432222154c22b8d6113f64412888c4eb2222366a801c2b515662d544908697058e42fc3978f5f06f600cc25091371036317c6348c6318c235646aa8aed1aa60abc2a0818f0316400c042807b047a22ac89d9143843208746b68e911af215642df858b1b9e3d0c4ac8bc0a277095412980fb03e631d40a58280a273111c21d81ff223d400e1578ab3056a42fc7af89210d2e0b1c3978033226e206c6318d5315da31a47a58c5f1c363564250837b1a2617242ad855920063c942278255047a03944558ee4a26f1e643cd84daa0073cfc250872f1e4a095407d80e50c4213646e6900f152227745114b55929224861638ab3217e1cbc7af837b006634546c088f31c8224a4490814b1092215415a844f010a2d54548900318c6206c3c2879b09b628fa801cef115da403476b4b558e5e2dac6348c6318c23d2c7788a73041e2d5476b4f5f8fc21f7c85a8ab31b090dee1bd82b49d6b00cc3cd8eda934b1e6c40e490f921e37ba1bdc2c700661ccc1bd8a79157e2acc3cc87e1103a31746308a73134a387c4be8eb511e637bc4954eb58d2e387c4be89b5137a255c4aa844f087608f46d88eb51d9e294c52b890f09d6058484088971192346a75ac1c30b222f4a1bdc37b0fbe42d46c2c6971b010dee163837b00661e646c290bf209e318c5768ef10e663d7c4318867130616fc2e3808500de345475a86969ebf0b1c1bd80330f32361485f904f18c62bb47788c5f1ab2317454887331a2e10bc22784470876345434b858d1aa63cc42df807b03fe07e45e98eb5122243f4250911f055d3ad6330865902863ad26c2ca9100661e6439987e112fa207462e8c6114e626944de8697089e253a4d2ce1f12fa1f845488733121a39fc52985090a0627647b0859722750dee163873306f613644d287df1b0a2a14486897d16d631746308e1f14e6400c73f4d85858e0dec26c89a50fbe1ccc7af90bf1b0a28dc51d89510f0a206c6318c6115da29cc79889bb010a3af489b903c9b0b0b1c1bd84d9134a42fc2c6873310c227b46c28846a26f063c1b550bf9c6a431a6c2c7df1b093d7e163837b09b226943ef873310c225ec43190be86f70b1c399886106f626943ef8f5f12f6218c4be90bf90ce42fc4f688471b0b2cf46c288550b8e28fc44d878518c2206a85fc7df14761e1440d8c631de219840a58d9b125229ba7afc2c706f626943ef87331ebe2a144868b6b18ba318470f8a7314b6400e52984eb13aa154c51b842f12a226e27afcf5f058e0dec4d287df00661ccc81e82af1c6a1e6c07d881b18be318c6308d5915da354c5398f3100f60c8451b8951137607fc223843b1f673d1c1284f5f858e0dec4d287df00661ccc7af8e1710353d7e163837b134a1f7c2278d17150a1ccc4308c6318c22bb453989bb12a228dc4f68847217e360471a8d851e61345e3998f8b16d526963998697129e360422788f31c8224ac3078a850a1625f442a8d1713aa28da1bdc2c70e6600cc25084db16ea1e6c201837b0d2e253c6c0844f1c8242d45428f5e86f703ec3cd87330fbe206c62f8c5d1ab2175c07a825504ae086c10e819910f23d1c35d81bf0b36260c5e942c7856a00cc70b8e9d225e0abc3ef9139103631a46aa8f4b18c60dec6d38d5309d60b1c217846d1a0e0834755829508f6070489b8c96858f0dec2758ac5225e3a743ef80331c2e0abc80191391036318c6a98da7058e2bb46348d55134a052c81482851e4a17224d2c4d91b36145c28883d712da02a4762874f1f661dd442289d30f8a1af44d242c78066385c74e912f055e1f7c89c881b18c60ad46a982c6a0070abc0198e17225e1f7c74e82b50e62369c40d8c6315da354c798900301ee03945749143228b15642e45143907e22ac72c514191ca234c41f5003a25e3a743ef80331c2e0abc15a87311b4e206c6318aed1aa63cc462f8d971ab231747e4914100663a748978d13200545066ac87310aae066c2eb8a170dad400e47288d315c636a47a1821d1866284479d4e178f360aba1bdce9d1b66021456282af225e3a743ef873100661e6c40d8c631aa636cc5768ef118d235547a58c5d18be0a5470b8553085e341c755820d041e11ec0e081c30336400c43c8c97201e3d1c64e86bb226e050c0728c3d0b8e197c57f88b30b1a29241bd89149c2f44bc74e87df0e6200cc157879b1036318c6a98aed18be35642508e591c2e171c68988ab0ab61564792858d04aa35e40728d6ca277070c5e94d5395da14e60378ea6858f36cc5628e9d0e6244bc3ef80330f36206c6318c6901f614e40428d530ab60b1a29cd12f0fbe3a743cd913b056a1cc440d8c5f18c6365c5768538a27744bc3ef8e9d0f3644ec8978e9d056a31a46aa8f4b18be35643ef879b01f6021439882951d56083483b9137038209ac64b913f8952095229cd12f0fbe) (ReplayFast.packedGroup 6 0x3c41ca8db31cb2222c04189bb07620e9475f86fc937700ec1ca8db300661e6c5958c6310361f3c1d28d9b05f11bf60c183a5025a426a1cacf4d1c823d245598b23007600cc0788dc30dfa020c0c183b1074a04b46cd8f1b112e3afc19b83950aa6136456b842920711bf65598f4d1c8236045b08b23007600cc3cd823d1ea2206c6308a730dfa27b47af89bb12f6390c5374f5f98be356401980f112a228dc2508b5307d2095a37ec0330f3600ec7a8881b18c229cc6348d5518be365c591846b1b862acc7a68e411b023d245b080f1152226f44df895716a6128450b855321fa18b4275813b050e0a140c1803d0dfa3c927a8cab31e9a390411e88ab1b023d245b08b23007600cc3cd87cf0faa1f6c7a8904f1522318453983731b4626f44df8c5b12ae35e45a9898509563d727a8cab31482390e6cd8e79073e34226e1cab31e9a39047a48b6100661e6c5948b2b14e6318c40d8823209e1f3c721823d1b7a27b42a08dc29c8700cc3cd803b1656318c40d87d50f9e3d24827910d165229cc44d8b271ab22acc7a68e4116c22c8c07890d70ab60e946cd8e4308aa27c44bd83951376154c84384a104ad3d367a4803b006603c43cd86af0fbe04f468a881b010606c27a4cb6115662c8c01d803301e21e6c863868f0fbe04f440d8c5f18d2318478a8a730306252474e8db1167a22047a483a5076201a403a8a911b363afc7278ff9112e01640b9812512ae0c1c38984031ab244ca7a4cab3129236c459e8881074a0ec44f68d9b220e136488284210aa5354e36089a696c300cc3cd803b16c2206c85a87df0fb61f543e7882315662c8c0788d810d1e354c5938b291ab2226c21c80831b6608f44418dbd1522146c4f68b75146e28ec6b186e11f62269a21cc0330b92171c2ac85570ab61aec62d8f4904ae09441ed821b1e4a21e42ca8d791156396421c823c9e930f747734d53956610bc01d8d531b36154c6de82f907622a4426c4dbd956636cc11e8a911481354e01d842f156604ec1cf8183061e36cc5488d0909b23fa25b0cc691e2a317c6ac842f156600ec01980f10f362d8409d839f030601941878db1110601dc0358d530aa6146c73c82d518da0d9419180c9061200240914d5389422b5c201912496c331a478a8c5f1ab210bc5598b23007600cc078879b1b3624a42a98d810942095c1ee8b530d5e04f46d8830f03052d4e62f8d59006603c412a821d0432095c3478b610106400c5a94b6198c62bb46348f150306172409a85571e992d4e078807700d63c645ae8b31182617cc88d4b23857a00ea4d2c3c5174e325a307ca851d39120e3f087df0d1e34521becebf112d0dee1b2836b146e03247cf422787ae0e7c288403b80660b1c7af8483150a0abc5918227157e00ec15a8733134a3184539837b080626042848b7514ae27545a9437b80660b1c24182af044e2afc307803b056a3d7c5428733134a31a47a5837d1d56317c6ac879b06f6128412b82550332086410d8f47135f01bc807437b80660b1c24182af044e2afc307803b056a3d7c5428733134a31a47a5837d1d5631845398c6315da389462f8b230f360dec4d78b5313aa26fc4a88a3f0eea1f143628b610d2e3604479892b0a1629625b0ca7309262bb46cb80331aa61c3447488d71b52450c61e8b6096a71ccc5428b40935f2afc4d78b419e9228da4d7cabf13aa26fc4a890b30eea26bc24d88c7140926be55f8e7506ca0414087800f135e0c742a9818f09d636044798a58935f0b140428311041a171c17581bd0b1206140c680628c1f036c07d84d906d639d4254849b118e1d3c50283fd10ba3e12254ca3714760ff442e90ee86fb00cc7af82c709062a1415782b50e6626946308a730076089c55f879b1c6a36045a08b3d111a183c4a88d5d117e052c51b850b0942136407d8b5280770ad40198f5f058e120c54282af085e0df44d28c5f1ab2318c1138abf0f3610ec227803b09d6142c2a98d4d0942136471a869701f603d46a9912480770b1c223844f087600cc7af8483150a0abc1be89a518d235541138abf007607d40cb8283050e3d1c0a381490d2e353201dc2c70876111c7af8483150a0abc019879b1646089c1be89a518be35646348d5509520f3c5eb8bb31e962afc7a889af050e082401d8dbd1e8d26be10e844708762a144d28c5f1ab21e6c0e181bf1e8e316c2b280f70dae175c4a889af094228dc4ea8a569ea3094c12880fb098112a62178abf08f6086c281828303ea094c12884a10952120406d855314b20dac73a8b551d7e141a113c2c71ebe120c1578b2300661e6c542837b044e0df44d28c5f18d231846ac8d5514e60ad421d84471ea2450443c821b0a0612ac83bc25303ea0a0a7a8c0331c3610ec223844f1b0a12ac43c8db11ea228744a9883f200722ac11e4f51895627644eb8a0d107e1564731819b012d3ad606d86269bab21e48a04b23950a387c75a4227858e3d7c1bd8483055e089c1bec7330569089e019879b150a269462f8c6918ba31847168d5514e6368c70d8d591ea237544df8b230066255c4aa8eed137a26041138879043639ec255825505060a141be80e5008205327a8ce1b0066450441f89d7143a25547a88f6399d21aea7a8c5e518d53756284850310f212ec4ab8a21148e26e2113c95312aa290c4bf8e1f120e36a46ea8f7b044e))) (q (q (ReplayFast.packedGroup 6 0x154a18ec86f10e611543338f1a839b1f3c3f087df216a2acc6cd8d8108aa0be442c90b90d1d01d601d83a500ea0ca439881cd01b601a401d803301e6415c06684d718da0c743f0881b18d200ec01981cd01e6033403a83290e6201a426b80db20ae31b418e87e11036317470f8c6315da020473e850b1cea03840768f4b1aaa3ebc1439029047e06fc1078d6d088a2b142238e87176511160198db3047a172445588c70aae156414484a8863b2acc73c831d0aa50ca6657803a839b01a401d80330652073422287230aae1d84237ca71030511160198329039a1e4c01d80750e4e111440d8c691e2a3ea40c1444580760e9424143298fb60ca4222910d0ef51116034803b18d23c540c18dbb05550ca6066803a839b00ec03a8dbb039a11bc222803a839b01d423781cd007600cc3e787d50fbe3d0c35d8c5b074a36cc2418081047a060c4558b2516522cac5ce889b14e6171c2e485590ab635e457388650b2a219c74883290c1e21e41ec84471cf236f44de460f8382141421d8bae865313fc194837e886f10dc7ed446f9d7201d21cac997132a1f0484841cd80760e940e68b2b18c61f8401d80cd103e2a146d941cd80d200ec0c182ab215200ea03ac2ab00d31c6423782df00ea07341ca87e1007600cc078879b0c1e317c6348c611ab23c54539818300d20c3c48b8a850e4a26fc4de895d0daa26047d9471988de1adc16f8075072a1f8401d803301e21e6c09d8135025e04f43078ae912561a3c62f8c61191e36046cb8a73150a1c9455f8b3d12aa22ac4da8ff712fa4504315446f85be0e543f0803b006603c43cd846f0e3204ec09e860f12561a3c62f8d811ab22afc12b84bd0942433238cc46f05be01d40e683950fc200ec01980f10f36183c62f8c6918c2356478a8a7304a2060c10c821d00d20c3c74889171e862a1438c8ce888df01d41ca87e1164600ec4dd8c93035706ac0518bd9166e280414382850432086c6ab81cb08dd324e1ca87e100661e6c13a8c5d103e2a1448b4bd98a1244c2500c135221126ee16f8075039a0e543f0803b006603c43cd83e307d20f7448b8a85103e317c6348c611ab23c545398255043208744dd81351d223d0c38c8e4e9377060c0348e91136e26fc3798f42922f0b7c74e477b90361c6474e42df839a00ec1d882de88df06ac7738b31166e0874700850905060a140e4910885bf073401d808300ea0e543f08b23006603c43cd83a505be317c6348c6318ba31846ac8f151c4a2bb470f8a7303062d4c89a812d027a3a440038bd919261dec806846f04360874138826b1e86280412b89bb1e8e13044c68a7f17a6296c52b8591122d26ee1f083db137528067488b371aae3e0c1ee89bb93762a1424949bb9cb20c44175833a8ef73a4438b87231e860874237c25504a20f8c6ab42df80661e6c40d881f0e5e29e453f846f09b2154c288851714020f5c4b682df035e100203ac1cd072a1f84591803b00661e6c008877b157e01d42ad89bb09b23d242378553074a280626c8abf0a22145c1eb896d0e9e35745004f49950a089c76f881e940300cc43f8e591d7e39d40928122937726ec0e640758ef62afc0e6803b00ea0e543f0803301e21e6c5008b2b18c6183e307881e9403060c09e903e8ef7073401d8075072a1f8401980f10f3629fc40f8c5f18d2318c6cb8f1515da0ec40c183a5025a04f4495877b207e43342a1890f86fa2cf23bdc92b00ea00cc2ad86270bba089c72c85c31d7e162444b88cb0d0614443bd8a00844f1cbc86b41cd872a1f84019879b0076089c53f881f18c62bb46d88db30e5e243c0e68077134b156c2e4490f806600ec3cd80f11646089c1ca8a7f0fc2207c62f8d591b2e386c6d88db318d23c545a98f491aaa04bc10c828504aa3ebc2848503097626920e6c03300761e6c0788b23044e0e5453f87e1103e317c6ac8d971c3636c46d98c691e2a2d4c7a48d55000e2e8c0e68faf0789073601d803301e21e6c1ca87e1044e29fc40f8c691e2a36c45a9800717462ba45918c5f1ab2365c70d8db31e9208f4455872f18c229cc62e8e1f043a3e440e6914112fa243c1e241cd843a2ba460b862d0c56449c6e685f31e8e07348904f4991d612f4316825704aa289c174855b1f8d3b0656b8d7386720d925a9c13500d6060a1fdc3fb0375204e19f849e8f07204c3c142279b662afc1ca87e1164600ec01980f10f362a1440f8c5f18c235645398ec11b6208f47a48d810d5e089c2508b5304ae0fa46b94227807600cc3cd80f1072a1f84542881f18be3564591846b157e08f46cb8c691e2a35546d888ab1e9236043578f4d1ea21bf47608c6315da154c7cb84eb044e0f647af897d12fe260443c8c03107e15646904f5f98c229cc62e8e1f136a295c4ea8f5e9ea313642a98c6f1f2e14441eb4f4d806603c43cd813b073e3ebc0c18219043a01dc0358b5d182632342f9862b2232189a7a4cabf1aba22fc461839f09b2370e2548364872b0e546e18ec11b65370e01d83b11b8522ee06088ba9b872c8c6e1803300760a5c4a48e9d1cb21abc1d28d9b1d7e31e433388969c872d1c0e98879043609fa6e1c39500761cbc4dd83a516c32acc863868f1b3624a459e8881111a3afc44b839100b20c1c0b983d100160314173836693770ec401d488b8fbe207a37ec21b227d0e567a4803b0066) (ReplayFast.packedGroup 6 0x177c31242f98076112c1d783a3017a29e4019832907e613f456782f9021a31a46318c611cc22bb4539853f094212bc2528445167a1cbc24989bf137a26044be8a2b1c022ff46568d210aae15644b3444590863afc7ce8365021e0b9a1f9c0bd00760e8c0b0892b0d2e0ebc1f9884510123afc19d88970a5629847ac830687e700ec05e8329154a12dc019879b0746058434b844b075e29e41f98589167a1cbc7ff8c5f18d2318c6308d591cc22bb4539853f0b8e03ac1b984f509de021403e80711c02239c88f43298746058434b83af0226064c18e8acf06510fce4958033051619f45308801112e0ce430543039c8e37441818897072b0cdc1eb43298d2e05840898df3032624ac01983291b5e13742958e47112e014c19c8ebf167a346c3c090f91b950ca634b8161022637cc0c9803306d618447ce802710b22cf400788470b561e0218ec3af021a138c1b58859004e0b9a17cc7e114f2098e019879b103d097e10d8c5b19c227aa113c1c1050506c625b8df2817b0eec01d408389622eca03ac0e11ad900ee01d8075027604f449581b101061a3c2a48d80810700ec03a813b03620e641ec80690a2e38646cd87e10a2213ac05e812f0066020c1138843108a097c1558731114a098c5998a7f203a156c500831d05f1098e131832885f31f8453f8afd18d231747a58e1f1f1e082212fc227115600ec03a813b0362366c3f080bd00662afc56282f90f3215647a44227806600ec03a813b0362366c3f0822715fa318c5768c691e9602f4041839907b201a415587311cb2435c227825e863b2cdc7dd422780d200ec03a813b0362145c70c83990a22366c05e8abf0e9e0aac4a8896d20421cc42278a851a1506c605e803b00ea04ec09e892b025a01a40198f1b112e06c455f84db1b02154c3478873083a16d41838a3f146e003403087b10f82126c4638f890c16201c34141b1807601d409d813d125604b444b80bd025e04d403480330f3206c446988e511d6135c75f8b3d01060be415585530e6239642178fff152231a46318c5d18c23d2c5768a73041a3cfc11389bf04d609e46e68613141230ca17cc0bd0076020c019879900ea04bc09a8a7915662b143f0881f18c631746308aed1c3e29cc3978f490b8e03ac2ab855b1ada35e45ec88651dd906c601d8075027604f4495812d112e02f401981b11d7e0c7453c8ab3158a2cf43cc87e1103e31845398c5d1c3e317c6cb812f026a1cbc7a4855b1ada03ac5ec817d05f10c7601d8075027604f4495812d112e06c475f806909ae00cc3cc8f1b017a0aac81f855300fe21cc72c8731085e10744528475209e21641ec8c6916723d2c80a825f841e156c7dd8a01166d06c601d83b1017b00ec03a813b027a24ac0968069006602f43f081b1157e2bf462f8d9704bd0be6797812f026a18b431585570ab63bb46b688b51af23fdc4be8ddc84bf00cc55f879904be24ac6d8823d129a0be468d854921010be62ee88c90c56225c475854305cb31bc1cc41b180d201d4096803b027604f449580bd0fc204bc09a8033055635346d9868f047a1ccc8108a85010222ac6318c5d18c22bb470f8a730b8e17242ac855b1ada35e44be886514b626f42238bd8817b2acc6cd8f1b06323a2c7e0407580d201d405e81b1157e136c6d98f9705ca366c494888306424412172c075017a01a46d982ab0076097c1729020836301a415580330f3200ec0348075017a097c6d98db1010206c482742e598d23c54854818284bf00cc06d80f30b0507360df81a6817b073401d803300ea02f403482f909a62ce41e883d305ca060c1558b2b18c60c742a98d9b0fc2408457e896d1666097c200431d807600cc05e806905f2134c59c81831656318c5948e2905ca0aac1ec842f08ca0fcc39990211e7e083c7ff8a3f146e1e144f6881b167a1f5423785571d123eea17cc0bd00ea01a401d80330732073417282ab063a1f3c3f087df216a11541ca8eb91b0225ec3cc82f90d1e113c5488f8b209d0c761558399006611144948d81072a1e64241873315220c7440c4483925200cc17c8e9d1cb21cc4357881b0cce31a444b8f151d7e03cc0c143959252360415583990066136c2a9839508ea108420e8dd708aa391c59e86af0ccd0e5672c8395220d11162228a8514fe136c2a990ed139a28dc4fa8e58888b0aac019844509b62ce40c18b2b18c62dac7998820888b2bf418ecc6907623c5426b8b3903050b96034803b006629e455f8ab3158a1f8417241cd80d20c7401d40bd80ea01a401d8033039a02f453c8abf15662b14172831d80fe0aaa172cafd18d23c540c1913501da0aac6348d551e96317c70d8733089e069c10781bf047e35b41428bd9033a255c1f18efb1e5102f603a806900760aac05e8b3d1d3a0b941d88b6085cb01fc8108c691e2a0ec40c184d701b63e7205ec07500d20aac398803b00fe073401988591d063604357831d017a4084542844f114a317c6348d1710c2033478a8f4b12fe3d240c19135041a083c2ab86150ab2156c0df823f1f6a3ca205ec8591d06360401986af063a0aac03f887f1cb20b9428885171c320f5c1fe80bd06530ec47ce40bd81b6098c0c18a3f1656318c05e42e586520e4402c830707a2116c17284d70aa50c7642c8e831b360c74452884705f2199c44b83299d7e0d141728d0709a6)) (q (ReplayFast.packedGroup 6 0xecc86246f782221a7466646118e6202142278a9b041e391441046018c02008400e8257049e1e2c307c21b20e518067a386010f2e1e2c63d460184aa094c0cd856f17e2380478c8e5f17de02dc4f28c328b0b01942e38fbc8b071f843ef89388af719fc340860521ed035606a82928a8700342d28d9089331e64475862c890705ac24c447992fe1bdc52d42e38af60b8c01b44758f32138a12ec25d006d10c65fa8b56861f1df43bc8a6d134d0c0e3cc8a7f1045098e782868084b3011c0e5803b074624a46c083bb075e043c131825918d23984187853f094206c41b58f9d021a0b8c423818b06050c3e02381cb00760e8c4948d8107760ebc087844b18fa396475f836707ea374417cc18b112d098e12c8c691cc23d2c0e580470076112429f83bb194a1cc40428437041a06fc6ba83bb075e043c65283a3094231845398c6315da31a471285c70b1a31f41b5831d058a33042c2831084b300ec02382630776329417c8df28397011c01d8a8d0fc2072c13a8c5d04b2329417cc7311041096601d8a8d0fc2072c13a8c5d04c60eec6f941cb806600ec17c81a50776085c02383a3075e043c0e587850f321e6c78684e318fa0dac42e8258839700cc01d8011151a1f8417c81a5050e0eec0238ca5103e31a47a58e61039637cc2249029038206fc39880850a7e083c23f83e3176611d46fa41cb98ba387c6348e6100761f8417c8287034a2a340088219043a086c0e58e9119be0c3c7a38431082e14fc52b8a5b096e22cc4f4430f887a12bc29f41cb80760be40d2821b043a318c5768c691cc22a343f0828707760ebc0878047194a0e8c01e80491d1a072c187853f094212bc25b8bb3021a316c63e836b1f3a134c36282e312ee1d3a187c43d0b8e41345d942f980760be418783bb006600ec3f0844b09062a3402383a3194a0ebc086872f021e134c41083d718d237cc2018e610a7e12bc23c4483951a2bf46348e61036214fa187c2f9025a00ec54680110016011c019848318be31a46318d591cc22bb41dd8ca5075e315c08781930d2e37cc0a481430f363a445748b430a86160c25b853f061e10c421e8e5d223d160e019879b00760eec1d7810f07460044023810d09a60f5c2018c7d094214fc892843d00be447a2a1c0330f3600ec1d78047194a0e8c3f087230e2e1aec10e85df050631ac0e9810d08060f5c269c4cd1fad120e3f0803b151a00cc410881f0f261e1c3cd8df3002228047a187171d3911e60968011001612cc2528bb3192e280462b810f03261a5c0a481431ad90be601d8047194a00ec22487e1151a011c0428731104231a46318c611e9639845768a73086e083c29f83a307760ebc250810f05f239d47ce83370e9e25444df8e5885f30f8c25b82f888eb089488a42f9894e38048134047808e0be472c44398382070c5158ea885f300ec05e83af008e2adc1d18ebf07e635744558aab0fc213f4019879914f22bf462f8c6918c631746ac8e1b1aaa39845768e1f0a7e0c3c218843d089211e474e84750b8e0be42c481611f7e1a042ee86050c0237cc6358c571022064c37680db087111e601d80bd075e011c55b83a31d7e0fcc53c8aab09fa00cc3f08afd18d2398429f8449087a10c41878c5d1c3e318c5768d5518be386c45587991c6a1a5c17c84758e461c5c7678e031bf2105661f8cba85f300cc2e380710b9216342c585570ab2156c6bc8cb9221d011e01d83af074602f453c803308960be43ef80471d7e11d43cc83f3103e31a4730853f09ea13bc75f8d5d08960fcc0198799103e31a4730853f09d6225c4d4810f06ce0b14008812d07220bac62f8e1b1e0e31845398c631de2389445584150e66345c0758311176621e4036883f1ada218c896447580760ebc02382f90fbe00cc22583a3017a29e4552810d09fa111425084e30a7e1e6c72a44159d7e21143cc881f18d239841f9853f09d60e4444b805913520c1c0878df307aa0f442738f9c87e7128425b807d822639d2023c2f90fbe00cc01d844b075e02f453c80470f322b3c40f8c6918c6318459e8e251cc23bc45768a730e5e03ac4de807d0a7e128425b84a702260dac16283f3082a3c2418843f394f228ac65d8f09063901f6038844b137a13d42778a2b176632ec18e807d1ada178c0a1865f0cb6218c873431d9e620402038c0711d4d011e17c87df006600ec22580bd14f22a9427e80470a7e2fac7168b6b103e1e6c6f9404780762a9427e810d05f21f7c22583af074602f453c84a1063a04b44d4810f06d639d41628387066e0e0c1eb8403167a1cbc4108c6918c235547128a731b7e0a1c24989bd137e11fc0de897b07ca28ac2168b3f08f2074c038804706210c7601d8aa509fa0be43ef80bd14f20fcc71a831c88df196432f80450b390fce2508aa505f21f7c019803b08960ebc1d180bd14f21cbc4108c5f18d2318c6308d971c4a2bb45398493137e26f41f2898107e61e6c2528a2b1c022ecc59f8cad0652155c2e4808500fa01c40e98f471da50fce552803302263c241b585c70b920b142c785570ab20c444b38bf3170232b218ec03308960ebc59e872f1042317c6318c5d18c2365c5768e1f14e60b2424989bf137a26041f98113063a064a1f9c3e50e5e1e6c2528e01176621e465683290aae25642e4883f00ca178475a81928653259c62d884f1096) (ReplayFast.packedGroup 6 0xb642be83671e3a18fc19c89ba9907366c6d58aef0722358475f90fd108e280c8158ad68dcb03c407780db03920c2c47288af14c22b1c23682b90dca366c87e8ad7098a265c713842d03d2224c02b90a28dcb22bc07781c9158e0ae406d80f1061623942368a6102fa060468688931bf622ac75f8f9d06ce2b5c2a08403072223cc49888c1098636dc31f855510be1b143728c83106a25ec4e94c838fde03c401980db01de07241858a7d12ee03a406e8c830a0632245b48f4b1aaa3214140821d047e082438f8bbf0d76304c57485f10b1e197c647ce5b0b85322653e8c0f195633fc68985c3128a294c2c688d91819321613681bf1e8a1e447b24c838fde296c67f8d551ed63f9c14244c3958e130c6b74c7d99a633fc77687e718b63ba45be8a55059e28244ed9045087626da63dc7ed0386296c680828698f31e4412287a31e8a09fa639cf45041931ae1748f40987f230c40a4bf38876081a5f5c27f050e087410d8f611eba346242dc2d706450c2e3db8ac109b2216c1854baf8332081a5cec1c31e852e3e5ae8ae918262e3c35d409f8aea027c2ed4b8f8bde429a5c0ca4f1486293450f828716c335546784b158fce08748538b6d0501273619b8de486170c2c4e68e7492ef25dc07880ef16292cce82f8b23912a24ca58ac039094200cc1df83ad07dd2b9e4be886a93cb2dcc13f497781b603bc2508e7501b603c407781c901ba03a46b6897713c92aae70390f493cb00cc4f283d7075a0cda4f2c033077e31b24e6c7b7158242cc51d849b171e0f5a4bbc4a1080621743db8ac10616216e8598a3b1cea3e7c00580d70c7a18fc34c885b16290c2e1858e7490bb12ac25d8bb286173afc19c83d107320f543db8ac121da0dac8598f9710ba0c2c4bb80350d7e18fc78e89bb8c1a1a1a48bc4a5095e2eca0e4c0f100660eb40e448af81e21de61d680328e2722bc47841c981b603bc47281c901e200cc1e083fe8d630b5426f836a8a1b0c8c40a8c8905ae0b6444f800f10de37b21ffc4d907fd0726472877901e200cc07780db152a1e7440f8c5f18c6386c72481c911b20f041d6850d144e254c4a288f318da29841cc91028a1b037447280f100661de454a879d103e31a406d80ef03920f040be83ad1092318c7788d5501d2090c25584bb050a0a044dd8a2b09d6325c5ee8e910a1a0af401c80490e4e24c448b41c981e200cc1d680f100660f0407888e501de036c0e486b11ac2298457746b198da29841cc8391067227341ad83fe83931ac40e488e501de03c43bc80e901ba036c389873b88ae358456b8fd68e2731b41cc8a6100662a543ce881f18ba387c6318ef118d2355462f8e1b13ca0e3c1b38e750e260b6456b893111de04b432f86610e7629c2477c8cd11dd29c6855902e8e7727643b1873b14a527961c58339139a0b641cb8930939b0c8c15e8e068d63072447280ef01e200cc3bc8a950f3a207c6318ef101b627346d589390f020b6432f8a6106ce177419c83371ac20c8c05088570d6218ea4e6cd9b0392239407780f100661de454a879d103e31845398c6315da39246348d5501d2037406d8c7518da29840968ff915de0ce475f8d6107ae273442382d9064601940508e0711261cc42e485c71c2a069c46681bd20b210b45f8897b20ce34e24e6c12d006621844e68bdd188223344a241c991ca03bc07880330ef22a543ce881f18d2355462f8e1b01b623cc0e4894d1b3631d40968c6d14c22bbc4f28d6107ae21844e6899d17ba37b462083ef094222b2530c2fb1d162b5c1f749e581b631b44798d9b18ea04b40198a950f3a207c6318aed18d23d2c62f8d5918ba3fe457783391d7e35841eb884708060b641918f7100ca028470388930e6217242e38ff3034e219437d80490c0127366cd8fcb05fa2bbc1eb8403133a10b40de8281050e121428649bb850a103c140494d878200ca456c8ad21a9072607880330ef22a543ce881f1c5a03a407780dd11ea23ec41f8ae317322ba41988e7b078204d401c80f1006624044798779152a1e7440f8c691aaa317c70d88e501de036c4a181c9122e06fc14382811492090c511491788d631b473581671c0e003c473c2d706460e0c1b341c989d60e6414383d90392325a472c0f111670efc01948a5955e366c2a984a115ae265c53789d313aa254451048598cfa3cf46414809899a0f5a3c0c13d027624e23bcc0f100661de41d685828ef3036c07880ef0ec21de43978033075a00cc1e0877a8ef306043bc477b8fc2366c3c0477981b603c407780e901ba1de43bd47b189420fba3cbc12d027631d23bcc7610fc21f6c3ea87cf00660f041df83ad019a366c3bc882318be318c6308e1b15da29cc3c085c90f2e1b442ae89b512f6219c22a8a771a462aa44ea8cbb143a233462047979e86316c5fb8e91198615bc2ca884f1a451e063f087cf0f011dee06d80f101de1d843f087cf00660f041df83ad019a366c3bc877b0f030af463c477ba0161cbc6318aed0302171a3bcc03314f22a8454d8a9508da13646368fe88ec31f7c3e7811d0bee00cc3b083bf20bd1d863ef80330b46211c1df8894823b1a1433c85a50b4218ec65e863d0aea047400745cd8d0a19e43b085cd0c751d86342867f0cf218f464285a103891c9e48087ef0cc11c9636980211dcd0d361ea834c8e33163463947178742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c2a5826900661b94547897701d2037438481bf03822d746098663050a140c5ec8c8512ae2d9c6778a208cc7276410e87e7006604f4331827719ee296447a88fb0bde35e46198ce50d451c260e48103156a1b944bb82830502140c5ec817b0b3606647bb42ed8a9609a40e48103156a1b9445780db01e203bc18588e512ee00cc07480dd1e8a316c7a18a011d22019c38482ed19e22da47a58253040e086c2cd42ed9e863a4462d8b9716fa3d1454788ef066227942cd820716a20bb42848bd919e63d7446c82cf161d1c2611f819917b209fa2cdc43b088e2eca176cf4b16a22a3c477859b19e6289c511898108762edc4a982ed1819166e54788d91af223ec63e454b84d207240818ab501e200cc06d80ef06161b9454788e512ee03a406e8791048a092c7a28c5b1e862df45008e9118f20a0403385091496140c5ec8f5d088e081c5a58e1b1622287c46c82ce84d307240818ab501e200cc06d80ef06161b9454788af11ca25dc07480dd16da2dbc70d8e290b36198c13487e71e8a3d0c2a58e91119a275c4778067143e092c10489b3040d198e70d8033027a04d45008b8f1e861e44477426981e20374074897701b603bc0e4830b0dca166c5b98cfd16de38a45b68e1b02062ad40198a8f115e23941348f451e86152c74888cd11ea275c477806714a6287c12589ad0411166e5b78e2916da386c6ac8d5500662a3c3d1895503361cb41748bc304a623642b58209038215f22b5c08100ce3a4c2b5457d84123fcc2b4c1bf1e8d152e5b78e291e8a316c72f8f43172e2fc4748833100ce27942a58bb3088e2eba2a5cb7d16de38a45b98033079214244c0843b176e0bb4165900f1af21cd446c89530ad23112134cb7319fa2db470d8ab500660c2c54786b713b21e4483c90a711de1a8c2a58eed0a1209a22a5c943006509a60198a8f1dda294c514850312fa019c0df8662820703c401980db01de072418586e5151e23944578a6112ee03a406e82b90afa040c45588451d7e3e741b38ad70a961504201838f072204b44798e9f11821fbc3be86bd0dda210442f86990c7a1e14134870916e22dcc7788cfd0e4e37ac8558a7114522e4c35b8067037e166c19889e50cc509a606d80f1039203bc18588e5115e040c75f8a611f3a15041c888c11082155437282b901ba03a44bb857d108a2b5c2a5838f0efa1bb474f87ef11e604b42018367058a22ac019826911b21e5c35b821d050a0a0428181bf190a35b45b18bd912ae111c0cc8b0c8f2f1fbc01987970f4625540cd872d0dae309c3938a711bd5210631d88310c7d1e5e5478f451dd20a0410d90448efb268c21687559bda07a2134c0db01e2037407780e9039225dc18588e5115e1b942be81031d7e29847ce854107223a7c3f788f3071e04b456b84030a96211415c8033151e09a417490791e8a0a041228a2719e6255c3768f47134600e4641426984d200ca39dce491289040e06d80ef11ca22bc39d88af01de036c472810315ae1d52382c1bf050d07965768b70820703bc07880db039223944578a6105723b5406e80e912ee1b9420185171f2e040c423877d0dda268421681bd0e161c3c382879703ca0c94718479781b603c406e80ef01d207244bb830b11ca22bc372857d057200cc3cb87850f221e8c41b8f430d0e1a645008e910fde240439a858f1e4d1e5e37280f10066036c07781c90616254c46c80dd01d225dc47288af0afa0ae45478cf319d629cc38488f31202417c3cb8735170226d2384c8d919e609a66768e49151e25120f2ca610572145c7cb88470efa268421681e5037a100c76a82691029198e41f8d7910f2316c2238199043a3dda134ca611c6200cc53082b90efa1bb42be830b151e0ce41ad800f21ea00a443682688207100c07780f101b6072418588e5115e298415c8ed501ba03a44bb86e50afa212442082d906460d9c42b8815064a0ce4331897b13461bb43818709127604d40df810292771cd40198a8f1e32324c5f886b7043a1e442b7909f180e2bd46ac8e7b1ec9040e45785170806036c07880dd01de03a40e4897706162394372857d057200cc547893b020631d2331c0ef115e03c406d81c90616239416c836706720c94530881510ae0c8c42088490a2e100c15c8ed501ba03a44bb86e50afa00cc547842d1e3e06f40f486ed0e161c1449d826998ea04b4081c2690d0e198c31d87850bba2c5447a8102927722bc07781c905721b94078803301b603740748977061623942be8a8f11e624ec34388370c761e142ee810302fa2c564f28b1500662a3c644897d15c63ba47bc8447192d2796281821b13ca39ea081c8cd13ae040c4774c898e6a00cc5478c931912427c2e38595186a26d46648cd31c363d2c4778a211fe620fc4ed8878986b255461a906699132bb457a8ccf1cf63d823becad70efa0d6c7184c8383d210b23bed0f510de10b478f81e88eab154c63683988afb29841858d9b0afa36ac6418aef07221fd46b08ebf08aa43f47e988468afb15f46cd82b900660c2c547884310820b641b590f315ae2254201873510ae26ec360875b0fea1ea43aa88370c7e1a1c2ee877d061e04f470988f312f63224649858f0b8e396c32e4c9395d21aec6e787a312aa3de44da844719923d1c8494c898fd6162c79349bb85361b0a2beca6106161afc3d98c831086) (q (ReplayFast.packedGroup 6 0xbf487a809d10da3d5202bc2ab0572015c3ce803b018e2a6c23582d50732022442282fd1112402c6348f1510da0c7c735839115de04b419c83d70a1a060a044c2d507320b6415582b900ae1e74063803b08d6211c75f8317113e0e3c1c8812d1b5624c456590690aa6317c6348c63094224f46ac8f151de209540c18727043200540444057818e0ae401d82ab05ca0eb4274831705aa0e6416c82d708d6015c19c8ebf066e003c42383d703ba3d4a02bc2d507320b6416b846b09b21d1c73a8fa70722382406289310246003c4368b8900ae22fc1fd842d07ae204c11a86bf0f5a3eaa1fdc9a30d7a1c0c1fd821489d30ae401d846b05ca13641d684e906ca1f2619c83371c0e43141eb44e989b20aac23583d106d63b046378e0715560c8c4238a6110aa13a40914783926239aa3a3caa921f9181e41f8211930221e2063c2b900760ee406341ab952a3522063c1ab0d7e0ae401d80c7075a08421fcc009001a048a108caaf08d6366c3a390fd15ae13447458997085a08444bc40c79a1a26cc3a382b90fc206ac3ad803b08d625041cc80c709422b5c1fc8e8b0422271c21640c7936606ac4a083991d7e0ae415587470d7e11ac2a98f9d06ca00b40dd80c71c0e003c17d8f7d139e2cba063cebf0216181c06280c70f92225c45f87831d3d25064d9877b89a231ba3a3c46b15761dea0d5c46b0e8e26cc0d58abb05ca1dee26c8553073210ae6378d0c85cb0ae41dc803a835734341558747136606ac25084bd05ca1d1c4d982ab035612f42508c6f085513a60d78f1088570aac15c803b0e8e26cc0d584a1097a10ac3f08c7b18c6392454484e909aa39aa274cebf18c6392462282fb06ca0b5c00780c51f3913564798944885711ac2a98ebf11be10ac1f78bed14c2016411a838f138a22fc6f6881307ad06ae15c82ab00761d1c3f08c7b18d2355478a8c5f1c3635643ce89b315121d042358f3b04aa095c10b819507f213a41cc83b91d7e06ac46f83ef14c20244597838e835726cc75f8a23144e275436a83e9102606ac1eb80151d161352274c1950856289c4a883b91e2110ae4708c6e87f322ac15c82ab18f6318c7788c691e2a317c70d8d590f3a2a24235854f0a8210ac4e9895107f237ec513897911b2238446f86c51d7e29841c78391025a23cc74f87190cc110ae3ce8257032a10ac1dc8ad6885711ac745842b09d2085475f806509ab13541c747478e820ae401d82ab08d62abc3a390fd128234344978c7d07721dea63ecc7b18be386c3ce8a95125e0ee445249419b36250263dca950f3a207a3a3c2b9075a00ea3a0c7410e8d31e64398308927b128426b879d127a41a263acbeb064531164a288f307212fae1c08364979b30046b6855b0b86172438e859e978700ec5644baf9d3e3432378c0071ada2ff46bc859d12a625fc37889b4971f176c42b8586962b2b2458a4b8195be1b0a58ac6a519012c467a785f2961b167c2e14b058f42066c1284af5982a316c3d085570c5a189c45885f293cb1cac2e449c18e5217224d9c3ad075200ec15983ad075200ec1d28ac91da200cc4d9813b01d236cc4f280810e6a060c4e08b290ab235024f2c3ad075200ec15c49c192260eb401989b30276060c76c8b290aae1ca46a049b3875a32ba4d6c7a511d6288a4d0c7a504ad1b1e36886c7136925de1d6893b875200ea044c03f011123964bf87ed14b522be4c084071379025e3d1809691471cb462d485f942e26fa420c19b03322c6a3cbc21d0fce0a123bec97f18f51a8e55d86a307a63b147ce8a048e1303a47c046e580c6003a351c399138119be4498daa8cc70d9c1b5833709cd16664218845114509a6480826881133c6458280888afb37441c8456b93f6232a074c0f100660f04074454b8d3219ba176c4ef09ea325a134c7ef1bd5092e16b81c98d62134c1eb8e8b08ba0c8a0bdcdd11b5639ac02c8ebf066e211c1eb899d08ba37b2074c1c901d20ae2081ccd70b8503be3c887a318b503a60e48103156a1b9407880db11ca03a406e82690dda25fc3f68721038635bc0778d6d026a019c1258b6f050e0a04284823f0afa2d240bd8bd284971bb46b78c3102f716642c98cbe81df09a437287210392040c55a87ed12fe03c401980db01de0c2c547817b16de2dcc5398cfd137a111c2cd8bd903d505ee13481c30dca1c840e48103156a1fb4078803301b603bc1858a8f05da09141258281050605ec2818bd90b36255c7b942ed84d2070c37287210392040c55a87ed0d7203c401980db01de0c2c54789770e1208fc10d859b04162d2c5a88e1b19a223bc7c842698392040c55a80f10066036c077830b0dca2a3c45788e512ee03a406e826905da1adc3d1895503361cb42a58b7d0cc606fc0e0856b11de288451389db11b2166c5d982cf162233247c8456b8e5a066c6788cef16d23d2c5e6825304363d1c2be859b07d621442b546638e5a066c3d180330cc6019c3518cf116d23d2c89c820a8d471cb44aa8033151e288451389db11b2166c2b58df70415198e396819b0f462a3c1048b4b1ab2094c10d859b1ef1152e396819b12aa1e8c0198a8f1ada00e409a8067037e08245a58b511c3633441f78ad708061d645f542ed84d207240818ab501d2037417687e7043a152c6b68135037e0a022a5c0db01e203bc0e4830b02062ad417689d9043a) (ReplayFast.packedGroup 6 0xcc6ca836d0326230c875906e8b0b0edc01944e980660eac49c43438d1641bc0c2912a809f00cc1a182bb151624cc0198a8b190900a6014808d009e045601983bd0575013e0198029011a31e402783a70b05013e014808b18f200cc2e688f306860454398808d00a6013c01c800d00ca13a43458969074e208449c89310766317c6348c6318ba38b44248d591e9639245768e1f055e0a5421b8945213a16142aa8f1d038e1a8c38983251cea15041c746a38d8a066c3e3861109b21a8a389c7130042007410482510df6086c10e8b1a8e273d1c2b78bf117ea2fe47008c8d17b22eec3898a5898f300cc0148115054525a65c08032822b0ef40464029806600a42fc871b077a420c345811514e915a63ce8e14822b25a41a180290bf2315c2e687310066003c01380110bee211c424871b210601943c282af0546208c6348c631c5a3d2c5768437052a0e9c2e483b312720dac1b384a109b20c942b48e7b0da604524b4c2bb005217e438d8771877a00ca014c0291b7200cc1de82b480531a2c841863d0f0a01942e680290e620d0c4118c6315da3e842e4434380662a6c54a8a8915420d0c4b4893280531a2c2e690830c7a1ecc841802920fe18ea014c0290c7513a663c85f50d1600cc274808d009e01547328771170218f2274cc790bea1b042e6868b0066420c274863d0ee239948378161074e026263ccc7918fa045c01983b7056932160198a97153a320e4b4874098fb31e463e86bf0d1617342fa81110d8235bc7574c7d98f2045c2fa86c111e617343458033074224e44988c7d10ae18e263ec03315121e140e288e11c2931e60198c7920de05540b083a707420b5c1b388c31cd131e634581928c5f18bc3bb85750ae6003c42388c301b115a662f8c691ab23d2c1298569041131166aa828297133d2c67f45cd988a1734345803317120444841906f0b4a19f42fb83b3102931d61058e2916052e26622803317120e840b04c458d1600cc08b8b8920de05842ba863b0bee0e9c40a4b898d162e240c94bed8b9618ea5c4c5cd0d163ef42ea90308f2b0a0c120820a84bf087412f46d98f2a289c338ca1d0c6712044f545d998b642522e8c1990415173634585cd20de19c408885750c75173634585d910ae22442e88b890b9a18ec2fc8fbd032517362e6868b210618cc04790970bb61b646b74b898bb2225434580331b6e2e061d98116965f21e465b4b1990f2338a3c5c21d0f1609522ecc9310bb2045c555c3a10065176643688470bee1a2c31d85d9032519a60cb90088ba31a2c2ea85a50b96174484186688e9709d470f828314b2296c10d89e919ba19ae5df89890d9d17362e6874b0cd603fa4e2cd1114b51ebe76e8c968cd7045c01983b30e9619ac34590830b4a098c08b889512620e7415a474b8cd6029434580330e9627142b985710d8616843d78117194e28c61d08930938b1734052868b0bb616948418f1c8b9b029434585cd0e961ebc84186370b4a176a3d7c66b0d1602940c946698c7619a42ed462f8ae218bc5c045cd8cd61a2c2fa87a90f5e1dc43bb867f1cca1694841863b0aea15cc00789310b9a0362335c68b20de04442ba866b013e27143a5466ba0de15d4088868b0cd618ea517cd7915c6316c66090348b9b18ec2b980330b9a399449988c310ea0db24e2c5f50c75268e5178a6e92f3086453842e785ce210c43b49418e76318a49ec3a71bf5246e47088df022e39d2485c14b0cbd21464b38c5b196907be01083e710a207ba439c7870bbe18aa3e4c5e11216197a3c1c25704aa08c41c98b5703462efa3b1c21b16351d0649e87c906862a8c4f68783146e246c0e287b7132a37f44e9873d0ec61d023e4c34300662a8c439894113a61f241de8d5082170ce4085836686930d241c847c993e20d0c0198aa30f9125065518995038a1e0c48d8a3f146a27c46ef4873938e0d0c551894110e627bc3a2873d0e821d8c8944941954625043c1893d868600cc1de8d0c8feb1fd43a24343954624f41a189ed0f0628dc2648b751a0e146c4a089d286870d0c68684d9076600ca4a0c1c514621c047094343868624f40198aa313462504683889312f2154a1a1c3431b5925064238941110d268e4f8851510e728e44398e129283211c49e8033154621b44a0870108aa25e61d38d9a92832a8c89448738e0207122ccc9f10a2a29ba1a1c93d00662a8c43989d31a0e16644f884c90a2a0d0c537886d108d24f65518997132a2dd48944873954611b44e989951a1a07143c14763932a00cc551876313a60ef46a889f10f9328dc1db84cc8ec71cc43e48033077a00cc5508aa30ec6343427589ed0f0628dc3c284a11c711f260198995154610bc22489d31126343438089ed1ac60eac6d5478393da28d23b1caa30e02265422a8e13117e34323a8c6c10d7e1d423aec6ab1b011d1e43983228e0731e4191450d95d24502274c8750b6111ae01d8b1487f71d743b5825086331d8c58c828085cb294c4be897f0b3906be09a80670305031e02c8391001e3a2c0628ad71ce9027616a82d907321e0a044c3190721015e15c803b075a0ee4044854100ae11ac04e8e0718e90276044851700ae3b02044c05708d6022404e8e8b15ae0bec06383391d7e1f240078847035e215478840c788d602747458ad706c902761918e0706720e3c70483668113))) (q (q (ReplayFast.packedGroup 6 0x133e6c08e5907463572248c6970fe111c627c814b050d109e12b8253016608c21aec97106cd08560188db283770b540bd403188e236e436482b51b820adc6f98aa10062045c082810f030a1e6c00782fb210a0c8c4438dfb1a1a0b541ae836102f61a2c787859320d222fc74f8c631c92251446f81bb146e272c26781bd03ba1a7a018c6c91be60adc15a84711b72124419182d705aa37ec68689a91d7e064c787868b1d3e3e74356848d07ae139c2138425037614cc01882150dd2274a248c6c9056a34dc74582fb22020b5c16c82d51352003c42383d706823e74248848d01b2230444b46c987560ad2351c2d50e051a7e2758d0d115637ec6d984711b723afc7a884e9021a0c8c1eb8b911ba20b5c26689f509a62a2c4d48593147628dc06d811702263c3c3c289511d3e0adc3ef90691da6317c6318c5d18c208746cb8aed0bb21d2c2ab86c90e462f02345c323071e0b5c4d445f9947628fc4f98d248bef219c37c83628bb3236c79645cd8aae1cac0cd8bc48b2723cc4808ee11e1d13a6211831706ca123426f83d68377273c4e88aa315722aec53c84eb075604341db83bd07822e4468688871bf61f844558ebf016a06ec7ce8365022e0414089810f062e1e6c00789a920d23c3c6318c5d11e63a7c7248aed1c3e251452c88db057e133c0de8ed3043608744f4874b19ba1c8c2ab83690d9d133e03180310d7a16b20ddcebf172228cc24684e30a621094211832305ae0d8415f89a9032600c410a8f0f0dce230474f86ad0c7d02d638d8105016900c66dc8215064600c40dd44b9956e28d208ac7c102290aa62ac85570bb1055e8098624822b133c51c4107897202b60cc825680c321e464b86bb07f6179c8364027806601845c0802680a716243e78680804f00cc030802700530ef41514027806601841de8053006601843458029074e05840c98027076643c2045cae31982348a014c11515e604540198a9500a600442e68061055e0ad439880851046317c6348c6318c2386c7a58e4915da29cc14a84370b92171c04580290b2606fc2ca8209033602b441d88d9109e251450e83a7144e120476789190552325a014c0610b9a00cc0298011022a2a5415782b50e6202144118c691e9631845398c6315da17242e3808b0b1210dc14a8d5518be386c6ac80290d163d1c08386ed0fb6070c1068281050610bc09684eb04c61a044088aaf0aa6128489280b1000e3a4458f8c9709fe0532083c55500662a5408380ad10722364427859f144e300442e41078d8a3c7431d85f50f8d02b62b78bf117ee2fe47008e5f196621744ee8df88117113c6d18f79041a3cfc4de81bf0ade219c34f4053924e0a8c555811501161e740198a95124e41bc2e6806100521a2c15a8731010a208c6318aed0b8e162433e85f9001e00e40c980530d1600a42e68033022a01840428731152a1e744118c6315da171c2c486810f9e19f42ee82630b9231a47a58437052a355462f8d591c5a02b41d38811214e3c6c78786ed09d60c946b4907314560a147ab8b1f01620532056c033074e1252045c92720de1734019806100521a2c04586a302ae041c55d8193056a02b41d3805500a63c6c28883990cfa15044b685f70e9d05d61d3802482af00cc40388010d86229c2c1408ba0de0454345803302ae320c54d808a82af41bc08a868b00662a24045c19301161554345906f022a00a42e681570f9e05d400685f914ea19f438381c482eb003c62b8731213a3b7c410408b8d16210c493906f0b9a00cc03080290c7617e4007819300a6022c1d3817509d2136485885490a0e0daa59ac731010a18c6318882095570abc493c033077a0182274c0ad00a63c6a0abd06f00521a2c0ab800f00aa1a021b6c72b0336083a0adc5f50f5218f208ac11500c1041e01985cd114e0186274810700c20aea083c4e9055d018601485cd0d1600cc59a815b00c2249c0b08d9506da041c5dd8174924f00cc1d0815a8b5333046908d230da23d0a214c42308521152030c0611a190db63458d9505f6420a030c4e908da056c59a82a3056a00a42e6868b108621142fb8c7d0222420c0c286a30cfa01842d483231f4a322c1e88aab1e36428c2a4836d124d31f60ad8b3500661a2c184c3a11b29056e2e684e9166a0ad434581171b2a0d0c837815502b60b5c63e846d06461d1c68683090852248c64884d90a9e414c7084c7d806631e67348bbb9086211444f4b3580521734345871b011a433a50fc731153618c45b5475f943e1d7c4f54b07837e0832518c15f09f205823a8c7351f211a8e014868b02ae19fc3408ef7001d055e014868b02aa055a2c1c74d0e8113a601984e907560582274c68b006613a41db834289d31734014868b160d00a6436802886db1d447f84343822e064a027c01d202d00a60278029166a1a8c151804f80521a2c019804f06860e9c6ca43438686013e27482af056a0db42e68bbb0066013c01480db2106045c1d98a310e5e00cc4798849074224e42c182fb1042317c6318d591c9225141a988d10f16175c7748d17085e42125ddc4e905750db6014868b00660db41d983a7022e36521b6c0330686045c1d08bae868700a43458033032636541a183a106d91a8e351803292d31b5412b4713843a1d7c12a44e9806613a4351c3b7022d13a627480330b0a0ef41b6c0290d16) (ReplayFast.packedGroup 6 0x366c02c8ebf0a8505360b08733004e1e6c032818d014e3ef422780af06723cfc106820f201e06fc0cb847b0436373c003875b0faa2c7c11b814d01b20a142ee848718650ff634882a315d637ec1d38dad110a22446fd869102c224c475f8f0f112e151428b83070b4a098c39e8dad11221a44579816112623afc7878897213615242a083991f3a0d9408783fd0af620144e94af39bf61a4415183a715d72f0c6c14adb838631a47a58c5f1b2e1ccc79f81a70412111c7dd862c8db3255436c42b58bbe1f9432f405780ae0ad2231ca730f8111163f5846285eb261c4de42b99af2305410c821d0be2445c51740c1944e288c4ab895315c6325c10d84870509012e5758b9901820dfc02582f48183030419942ab951e23644a2429f8a220cdc1b28e75088a00b44d4887680af0a7c15c803b055603a41df8056958738242ed49a399061d044cb8dab134525ce2d085a512e52aae10d824e94f704d40978d6c8cf71a1433d4a7592f61662067cf1b019e0e42519c7a3142a03bc774871d136928a6455881493eb35646cb8e1b04ae18b41748a2707d241c2144cd87051127ce6cb8e1b0c563cbc50e88b91621274616b8c78939f22e44f449cd92ce26d24e5c3ad004926b62ba863892e7326465e49638f4a237c31585e31d2235b464b885d1fd50b7619b82dc924f10444c748ef9b2e386c3168a1d12a615b2475c16f125640ea470cdb51831235e2ef85e31acd232e479890317a91b860198abf147628dc37087c4910f23ac4708032908300cc73a90c906c91bbe1688b79182510c621882308ccf0ee401944298dfa095412b821d10810d061cc8c42858f082c107803d03a904ee46b85e10c55049609d82c7054a04ec1638e9d024a1244355829706820ac415d843f0a161fbc0a58913079212bc29f8be317ce09d46da8e1f1c5211c4142879714b606fc0e182190cc216344c7907b19761cac7558006858f04ec1638ea30249108e35c8230858f0b1c151413b868204941ec8033085203c40cc813b0cce1e6c37785190846095c25083a51885108e6ac8c5f0845199e09d812507520a9a09dc3410852066401980f1024a04ec4d986670dde36ec14b818310622c9c6ac888709762682443c4d91f5910a6214866705661bbe1d481248ccf24ec0924429824a0ea414c44239e66208a1a0c2150dde049216fc9131cfd04960928db284df3a2c1eb412584de0b7c72c8ebf1aba36043498423112e0164092817307760a9a092ce591aba04941a0442387b2232a16fc3d90066221c6d98e5910fe3a7475f8d5d1b021abc45382df06ce25c421184eb1ba2072c5c8442380120e4444b830702de199c21488ef00750b7e0198d5d1b021abc75f81250846002408c88cb0722225c183816f0cce10a416f88ef89fa072a465c3bb0731108e6ae8ebf0066003c091816d00b236bc211833a914f3afc7ce8365005a25c2443c26f1b65211653d9048825709440cd825507c62c6a093c127001604aa421c4b712e5127653d849c900329ec6e447f194f628a2317c62f0cfd1bc653d86f08fd329ec635475994f61d6236cc6b70db10f5653d8d84869f1fa41a742dd87aa0b722b4ca950ad11f0653d8f908a0f144428347918f22411a332c66520590d060058340861f1b041874787909e30d23aec69921410fc61f880328c13241430445cd8f4217323a5c4bd13591c8e09e87268e1329f447743f3896a0fca383c90316a91c0e3f491208b732a8c2dc4125908a0492374c13f17bd046e25a811a89c329fc27046d589fa438214dc6c10535166655485988bff13144e644c389861eda291c7090065037e29180de890724e42ff44758d1e120a1f3c68720a9017602e899e85f32a4456d42f79f0200ca137c4910066085472c8e9d1b4e22ac6ae875d0e6201a422486e904de0f6422282f7169e318c14a847510450bde1e4873117162bb48a285c90b8e01c42ab858d0e3220fc3c38aeb10460bdc63483111e960f9c107426f892239646ae875d00d21ba410a84491d3a1cc401988ab1b4e09bc17c8799104631a46318f4b15da083c8a285c70daa16346be42f980663a7472c88ab05f21f74410863118c6163457691451aca258a374ca8d15320be2137c2151cb235743ae806908923a74398803309223afc6d3826f0dd2451417c889b0fba3184410406980d20aba137c2151d3a39646ae875d0e6200cc2488ebf1156369c22486e905f21f74410863118d2318c2c7858d0b163d2c7308aed1af21b3c107820d0b92028c646826f1f7623b429f879b0492302a374c7310f320fcc4118c5f18d2318c70d8f4b1cc22bb45138a21041a14fc2e38487081e16346ea435d896238f2034c06905450d06374834106b91ba61fa834186823962373cb9107eb0fd473a46c991e6241434fc339112d0fd61fa83668b27240c2c9460991e624046e88896838f1e6c0e345338b1a162c41f80ef11dd0b7676682dd112d133e1c8805913260c1a12cc0471585085610a82b5077a096225ccfef1b29096615b8dc1056a085402384910fbe09645468a9907460be672c89ed1d8a0a5c4a480331d7e16e46e888cb0972225c06887730c11096615b82151b82011c15a84cf1cb225241d18ebf05f209644d4833b112e14cc211853107a6123422245339d7e3744299818f06cd14ce1fa818f1f390be675f84eb05f1)) (q (ReplayFast.packedGroup 6 0x373a289c7eb0cbd0b7e5d983930146178c88d4291951a13ec16f4289873e03262178b1b0752032453c8a7f152214842a98ad7132e0a247208e0c8513032453f8a91052e1abc74e40c9962636ec3cc8b130cea208c6348f1516360ea458f818306ea0e94098813701922b145598db118be365c3cc8f2f18ba387c6318aed0cea17b42e48d6d0aae3f3c14440c9885e2c4c33a8b1b07522c7c3cc8823019231a478a8183026e04c409f8c6315da317c70d8d5907be0a6481f855309422b5c2eb90c104aa100c49f8ae9192e12241108a231e8645042c885c6819331a478a8183027e04b41d28c6315da146428984d118da0b541b280c9069636c448e88c90b8e16241488682963f03c414c4b1b96263adc01d4b138752015a485c3b71b6510f63f7890a87bf0f7c220843f087a2c461e083b7042910f61ef843d088236ca520c0db04ae30aa512c16f125627fa1efc3df07b6015c2238443144a0a9c6d980570cea1e6446f8a951d31289602b8443088e0f7c1ed83dd07960f645208b11158e2c4c1cc82b3057603c412b8b6516ce2cac6ad8cef1b66237c8938a25035e18b43158a7d13aa22e43b48de113d604f42f18cdf030600647484b1396222c4c15d4b1180ae290433a8b1100752c4e02b844708862bca588ca9511be208c6af912695e70eb46d94a418f321e94159476b9ab2365c12a86270ed608c24d2ca5910c6295a4c5c0490b8d17b603d89a484531adc4b38cad17de3c6470089df0bda08a461e497189f639fa493c9ed1d7e3b146e88a6f00b20e444c98997060d232e6bc898b122d01d60768074914310fc219887891233a2c6d7488594562f74287484184a607dc1404811877a37ea403cdd11cd5201625384b110f11cce16c8daa8e630b5c71f471791fa23dc5714083894e020a36ec2e11f351b466958930845b380411643d187a20c1c63746bf92623c3a33ac7330e6200246fd83bd1d39182634883bd0756029c6ca454f804e1b7401940098e660024236829f077e3ae2017cbf918b600bc2b6429f8e2e1ccc0048d0708ca11b475c87310546153c3ef829f152a31ec6318e490cea205c19f88df074e251422dc3370c12061473a433f9a0e205c08b8e75067e36b214fc6750e66002422d8b750a9e341c232846d1d721cc41d3829f18cd19d675c873300120ecc236454f8e6600242368eb90e620ecc0a640a9932a384a01aca95004900263998f0b00122abc01a867509ae0abc1d290fc806b3ae478583b31d721cc478586bf00123ae405487310e6622447858715077e1e7454a82a30fbe31ec62f8e1b074e36ac45240099d723c2c1d386750e2e3ae40548a950e621ccc6d688851e161c5475f86d112021f7463d83bf18c639244a288df12361a7408b8ad709a20d9c4b8854f0012026c37b80351c42432a38bc2af1d720efc78546dd875a24c2054cf0b1d720ecc05445f18cb2198405d85f081531ccc3988c6709b21cc439986d1157636b47858eb912021f7436e878501520e9c45346dd9512136455d881f18ba0e9c70f8553114e13ac7ef8ec48da31cc47858eb90cea1afe1df814c8cef14844068a408ceb3c2c1d98eb88b9723f447b8d788a9324043ee8a8911b223345718c0d19823d0c2a48c5d1c3e294c4938a588af724c481940c785b20b5c16a8399126202741c180c68213042426b833902ce02746f24577955e43f22a4c7d10f12207a06fc0df066e21022a1c7dd15f90ff62f089d7189a313c6768c2d07aa287432f84a70fc63d72184c06b00ee235a131c06b162506d638e87031e2504a60a6802b07661a4457540e781f2039c6b6402b855e029c0a68691004e015c07d802b20de064c15182bb02522bac3cd80cb0192238c6fd8895102a0e843998a9b1262426c455857b104619f40f88f0f112e317c6318c610b420c5c2a083991ab2365c7248a7310220f6437e862d128a1afc13181b5173d00be0cb83fa8057029c0a686911b6200ac0168308805736c415d8057014e37ec39980270f3600440a680fb0d22238c1d08a9b02c2365441182a3005e00ac62f8c6318c235646cb8e4914e618b431585dd212e225440a8657128a24c433f81f10e2e0ff41cc83d7068a225a1fec0fb0f36015c37e83d904c62544368884f080215b42508b7517e2038c79d8c110be5098e39989bf136a10ec4318879193a20fc48c856310221d6c73141f18a8a2eb20a6c691004e015c15182af05762bac3cd83fd15361ccc4118c5f18d2318c70d8d551c9205340f88263032604b483781550a860b5c40a8c6d0a92172c33b8675006e06dc3628a9b00ae1ccc4118c5d1c3e317c70d836706d63e7c250854f09b215045ea8f071196142c3f08eec8a9322ac1b3836b1186232425084d915ae19e446f84030f9e251447f80c08a871a441518aeb074e0532131c3a7014d07c60a682bb004e0abc3cd869105462bac1fe8a9b00ae1ccc4118c5f1b2e036c0c2818d020a043c7f785a504c607c42a488070d86150c2ed8e0f0dba15dc49983a7112915de2d2867d0bba18ac46f8aa92165150e2aa85770c4e24cc73742638d821afc13187531142176c44a8586829b0aec01382af0f361a441518aeb07fa2a6c02b8733104631a46aa8f4b18ba05840a68d95020a043c7f785a50a86152436086bf04c61d4c49888a1112915260f888110d7a1c045c745439272) (ReplayFast.packedGroup 6 0xd401882a4815335b42b7858f0b7d00c60198031152e00d401380a915a61cbc29983ab089a0edc4cf879d035611dc7c68c5f18d2318c63084eb12f6356470d8f4b1de239245768a731d56013c6d183730a7202c44a28a2311e624044ea8a6e81631e740198943119a15247d180271dc6202c05880b70fa217dc32e45498822325c5158ae317ba25f42874533806a3702027c9570882353a018c03307560b1401a82a500660edc54b8031133e1e7401386750b062eac6318aed1c923bc462f8d5912021f7405489450a6618c468985c90b1a163c02785491016175a299c033006a009c33a8bab18c639244808a97128a23643ce8aed1de231a47308c5f1c3635643ee80a900f601bc40585d704ae07fc0cc853f1a8e13dc700887917662fc4299911c9017009c5e78ee28f131e7433a89450c62172446c858d0b1e013c77245838a5e057433790ff112d00d64a68035054d15ee4268788851f162c2df40dd932a325a01ac033075a253402b8081001230d405482c50066009401a879d03560ee462f8c6918c631746308a611ab2386c7a58e4915da387c53990c101ba427c2e3857b1e62344c1478547055625144668d79145e2fe435b856e8a8f00cc4a188f7144e254c2a3428f80661c2448082ab0a8e0a3a2bdc03300ae002401281ab18c62bb42e38c6114e6317470f8e4918d23d2c62f8e1b0f3a00d40548583206615ec38488f31092251414789551412339c5f88bef20a225f43e98a52851f26d4510875910ce291442240dd858a253461a803300ae00941dc8a61006a147400480a9112615ec06e90a3155e10246d5828f10162b5a06ec9010356317c70d879d0e1235648608c6315da392404089450b8e344c46c858d0b1e15246bc85d701ba35b2626c93902de201a215c4df085528b66868ebf07e921d61918731072d0786450883e838b2ebc4ff40a981520a8c05482c5006607141d584b3094212dc49187a7022e1ac469587b109a63e744ff808d05f60f5c423887503c2018a0e2c99f01532534153894d0066272c01980a9129a015c0048c350102128416281ab097a1e746318c5d18c20eb45308e4915da387c53981c50b063cc4689808b11e628b2045ca9b055638544668a17011528b628e8c3707dd160e49c9032838b147425e8a9b00ae00242508acb189a154c0b78ecd1ac102a64a684a1058a00cc6278a79152a2a242c187410a4218d463581c5145a02a2635d07d2085313e4a684a10066313c633caaf1c15313e01983ad129a0b1402b8009186a02040198025035612f46318c5d14c2224c5768e1f0af631363ee8901095612ec2b485c711b22334508858d107e2964529841110f130d64a68298985f3b344784c1f87ca26fa478c45d08ce0f5a162c033077a0b123c4cc1f11e11b4e2c5858d131d184675f860c858b22cc15d88b3004e30bc02b8789089e1cd4162808500662a6c3ef8b6b0c22318c6308aed14e617244df80210da6213c1f48d44985f0b140198025074e00ca3c4c033074e1e224d1c58d15c51e26162803311660ecc28344018a22145c1cc8d0716ea25b420046019b362aec4d18b748a0f2aec26c81171f3a0dac26985068a9b086c28182848a0f141c87642c5858a22cc15d44c389863c72221c21d18750b1602b80330012014422183a70589110e0198a95010a113c459802720221f7c6318c61166a18445768a730b1616342e489bf004215343c388cd11ee1e2470a42c580ae01440198a950012021445980270fbe208459a8c5f18d2318c62e858b0b1a163c6ac8e1b1e96389457684370b92110c5578d9b055e0a5430083b30942045c16285528c031e740198a950c0223647ad42c580ae10bc683820d08f617fc86d82c50621110e54a882118ba387c6318e4918d23d2c4808945119a23642a48ae30da63304107898f0886294c4ed8c9680a3014401949bb95ae43fc1b247b987320e5a2f7c1831ece2512261c4c3054e00cc1e085ee8987130c2f747b39f7a15d44d48192891f123c1b545ef8d421edc3dc803305760ef41db866302160dac1b3871b07da0e0c0c944c38f721edc7b88d6f0dda1ecc3d48785006603a46268b6316ca2d9c714889b14e62cac677894d00ae0ee41df85ff186a042c1b5836714c2358420184c313760c9475f832315061c2473d8ed501421cd42e48b530b8e060c7f9813d025e2ecc6178c150abe065c2f7879118b531363dc87b71ade1bb43c2803307823dc40748f3b04ae2c6c02b819b0332316c5d98403077230d656b836a9763095412b8f3b176130b6342863c932b23d447d8ae29327264c4ca85b098230f0402b4bdf89ba0daa5d6c2fb21fe3c3a059c25704a602cc2428767072514f655d8c4288132abc62141db8f3a076c2048057153212dc4118c5f1ab205f412b41db8f3a2d2c7148d5918c206ac4118301006629e454c8a7f01e200ec2908257094212f4621855303b60e94683833711d510263ce8209081209e489e8b9e881305f4104820f081204b43ce8bad1ab2317c0d58823060200cc29e8a7f051224a46d9903b1cb20ec475f4bad8082094412b80b9095612ec42e8393168a1ae40ea4b9f81d209ac1284b8f80ae00244118c691e2a060c1d680e9004900d6550803497173eec3698e8897030a5421b887896ab168c4d34b1b8956247610d82548d0709fc14181490fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd454780e90102060c5938b251652356413a8e2914e63cec7f9875108360d6e281821b04fe07d412742b9858a022453088930572153c2a09081072232641ad91008b0300c417b808902f50e26162808914c2015c04080310066128417b80e9097612ac0bd8389027a060c5928b29165a09d46da8e1f14e632a431c8a8f0e6a160455a90fd085e35844df8aef142e13522c0c9010b0118e609e805708da15dc5638a7d12021fbc3938c430b1a13ac7b5843914b50e26162803101120bdc0bd84a114c20e242b7cab5127243f45778d608713022402b84a1006600c404082f702f60ae439a8a8f095612ec074856f0b02060c09786390b3629ec0cb838904e209dc1048b4b169e356472482511436251231cca8f0956403c5a78b511c92334442f894487130b14044803300620bdc0748057010212ec25584a102f60ae439a856f0b02060c096809d14c242c46b0832307de01547d38a8f0d0e10ec2cd8c9710f229ec5bd81970bee03bc30889310712212442b8553059a20cc31c85dd0f22316c7ae855f15b22f12308c6810cfa024c2ee86c50f221aea2fbc1c311ca2e241044581951e2ca45968a731952251415588cd142e26fc4da843b0f5d15be2508033058a00c4044805705ee05ec15c8687095612ec53088f315de358420d812d0aba0274191856180aa0fba20dc735151e03a4040818308362ca42848a4f14e6325c4da89531329157647a88f30e6a2a3c040812d025e1a0433e80930bba1b142ae900f16962d448538cd10ea1157639a8a8f01d210ec2cd8c9714f626540cb89530ac21e4484f8e731cc5106e47a8735151e03a40408183164a2ca413a889b14e61e5c84f87510876325c4ca89530aba398a15cc2c5011229844498ac70a9e3e5c57783d705aa26ea0bdc2bd00ad033e84086dc8153015c21d844714563f0a044c033076e00cc1d58031129a045c16280a90d6200cc0448a9d004e134c1eb8e8b08d205ec35087b71e3a18f40ee87b1057214fc27584fd019e36ac16c85810216003a067c391019e376430842b9811205ec4a68117058a1a8415b873501521edc31e85dd1e3a155435884d307ae3a2c019802700622f8c5f38db5113617240328343025a26a40a982d70b020c8c5dd841b1e2e240485e41dd811a05641a1417b80660b144a680890152045c234803105722a7401387df0e5e20846348e6103ba14fc27584fd057e05ea2a3c65f0cc222c42fb417b822e1ac426983d71d1636e447881c902f60d6c34544698d62134c1eb8e8b085e11346dc81c9210a0b5c44f886d135221c47878f1b0672109437241dd858a253408b80a90d62134c1eb8e8b057200c425087b11a563e740468159108e0afc0ee887100c50ae601983ab129a0b1405484e312461f0c08b86b1006602240138031056226a43ef8df317c2254451f8a3d15a2297440340a980660edc01983ab129a02a4162848e815325340448469115202242348435015200cc397894d004e00c43ef8a9d10423184539804f18c62bb47248c5f1ab22b4c3ce8547128a0aac46682b9028605242b786bf15c6325c02fc21b1636017c12946bf8e5e163479880191a5915be7719124857300cc4a6802700621f7c0448a9d0e5e20846318e490a8e251446682ab08d214dc62e8e1f18c229cc027811b1de231a46aa8661050a163415c45478f3a02242348435006600c44a6802701521f7c54e872f1042318c5768c691aaa317c70d894311ee23f406086551a5a18c400c854688d302a401980890e5e253401380310fbe2a744108c6114e6013c6318aed1c9231a4730853f06e6368c27a84ef192e2fdc38b8945119a2b8c2c68f311a5a00642b740a980660224397894d004e00c43ef8a9d10423184539804f18c62bb47248c691aaa129c29d85351a9e26f41b98da3142e251447b88fd0b962b8c5fc8c97082e0a1c0a18655015234b400c863082372a7427e890114b6296416482ab1241022601983b7011101360df806f0b1e0132044c94d058a00cc08b83ab011204342698d5107ae139c74591010efe0d6c787811b0d421edc6db411b929a00c4162811700660eac044877f09c60afc10a408980660eac162811b0d7e19bc2348d511ba20cdc04446bf858a253408b8033075619bc2738a2d100d139e08b89a90132239a08dc11b00662a5c1d58031129a085401382c50d7e1b4c247c11705621a8424781170562023438d818907de0ce46a183f5062a139c246838e8d7f253401380310fde00cc48084fd152e31a46318c5d1cc23bc470f853f14b210cc21f89db176628ac60a8cbb0d7d046e01983ab02351dfe7ce8d0c891f0d0c24789a88da71f7c33a88208d7f25340138031006613f448087ef14b629644eb89d90da617c208dc2c502350a76233829c8c7f0bec0b685ab11e20cdc87486be8b5705b404882fb210a0c8c5dd8931108e0b548408f0f0b560cdc891806282f70fbc1b582d902f518d67a18c9703362aaa08dd0ff023515ae6d58dd102f605cc19c80d1019e0bf474588470ad60f5a2c1c4dd140d123e16b848e806b0bf47874031806a00c4151453386721c6a058c03314c20e5a018c031006a009c162803307560edc086815d022e267c2698b911cd60f5c745838f06721c6c1cb8dab210a107c42b885501620a4c31a8a6314be1ef451a40b184721dfc3d6863e8063) (ReplayFast.packedGroup 6 0x318c7248ef118be35643ef8013120225141a988dd11a20d541a485d70f163ba438c8e7f1a2e17c42818c150b350d26044804b055d0d060458089058a11b41a086010aed0d0602580270112015c004803100662eac6318aed1c923bc462f8d5912022a2415787df002614e44a2835311ba23441aa85d70f161c6439386310be2050c03d8fb886171e5c296415b94ea26f2045c01300660e84044804b0576022402b808b0e6a00cc547804b004e004c44380310da6317c6318d591c36392457689450a72056c25e879d01ea038c13082b99ada172a0adc089055d025e5dd83488117022402582bb01120b14236804b004e004c4438057006200cc0048a950da6317c6318d591c3639240458d9b155e15dc15784a10f3a03d40718a27144625144ea879d152a1b4c6318aed18d2355462f8d5911e623dc5ea9023101e1d6c29c8d6d19c2172c4f5895f0436121c37e8f452215022e01980310096009c0448057152a1b4c6318e490026221c02ac9011289012e33380138112015c01882c500660154013811702b6052c1578905002613641858d2b05721ac43ef8c6918c631746aa8af91de2387c330865f0b1a00745548e791b26154c3de9060803b33542858a890f2e296414389cf117207040258ce280270154013803302b624140188089055e052c02b809700260b14044808b0942015c0188055004e056c1578033120a052c15d80090fbe31ec3ce8c5f18c635647788aed088a19842c78bb11016007403d8ea481170154013803302b624140188089058a0abc0a5811700ae025c1a0801385761cd454787df18f61e742b48c5f18c6318446c88cd1ab23bc47248aed14e61114330865f0a7216340458a2f107e2ec42f58ae900261e221a0c40918da39e204bc055004e00cc0ad803101120b141a082bb0112015c39a803300aa009c01887ef02b6142c1578905029631ec2b48c5f18d2318c62e88d9119a35547788aed1c3e3bb4142843d0a72066c04b855f04321fc21a0c7ef14fa142c02b82af120a052c15d8c7b18d2318c62e8d5515f23bc470f828719aa40a421e872714b2296c0e0858d13ae263c0258cc482b7015408b8089058a0ffc162808914c201540ad8ad70a2e115c1a0835b21460e3c299908486830b14044815b15ae115c28b8a6100aa009c01984e7072d056e162808914c2015408b815b068235841ad8d2b21450d6e4d4818910b50d0657787330bfd056e1ad8055022e009c0448031058a00cc1a0815a86b7015404482ba8683240453e80570da6318c7248acb128a3e5c48d8c6d0729056e162808914c2015408b8027006611b450384e70f71015601983ad0112015c0408031058a00cc0ad852309b2015409e81831656318c15c87b715820d0483090fc868300cc04480570062056c291808100aa04f40c18b29113613645958c6305722b041a0909f165a32a45928db5120209a4393858d15062514458857a8683022426c82c508560d0215cc05700121f7c369881b17562a6c3c28fac80ab0b14044815b09b20fbc530816d013a42c47d3836b1ac23afc08f832300aa0ae43db8ac107ce28ec50290fc8573022402b82bd0061056e0448057010200c4019838902b604f42c082f701d2060c5938b291ab238a444d8a731e760ae456b840306b60a6c2458a8f0e6a3cc484f8d130a723fcc3078bb10c6a093c0778bf7032e330c6738d2289170b1404484570a2e298402b80311126265c85187551d350d6e074813d0102060c5938d591e762cb46548b251c3e36d453e89010fde1c9c222835b0b1a163c5d887a320f6294c5078944857300c40748033027a022402b808103062c9c6ac8f3b165229cc44d8e29058a0ae46cd8ab5081243f45478735213e10bc6898eab0f0e26fa15cc13d00ae02040748183165238a45928e1f1b6a09d453e89010fde1c9c2c682b90e6a37c41ad42b98fde04f402b8ac7188613ac1cc8f6b050a296c1ec821b0871056e162808914c21604343848b15ae131428b82b9156a24e46f08ff9118e0d7c0ad8a0285730b14044848b15ae145c20184d10066160415c868700620bdc1c48a6100ae15741ad812d013a39ac1c7893106be215c261435b8e6a2a3c074808103062c9c5928b29165a356413a8e29113629cc6548f3b1fe6171c1558945119a1d441ad8f3b192e2ecc5718a330b2a16445d8455d91e63f442a7448b8b020b140448a610ade00cc2c082b9151e1a1c01882f701d20e24162808914c2015c040855d0c72060c5a9812d025e02748588d61064615842fb848b064a3e9a245c9db0436140c73d848b16ce33fc79d824f11ca373a2fbc12f0e6a2a3c07480810bee403c5a58b4f16a235647248cd11e76251446687508bef1cd40748081088e10ec2cd887914f6065c2fb827104ee17ec12745f794f6065c0968735151e03a404085f701de1844860893116be2d8c4248e1f1c52226c104909f04f2157c77646398aba00cc2c082b9151e00c417b80e907120b140448a6100ae2c9c5948b2d1ab229cc6548f3b0556251446683ef0ea200e40b6843b1f4e0c9473d859b14664304892455d8066160415c8a8f0d0e00c417b80e907120b140448a6100ae23cc47a8aef1ac2153c096809d1e363c3c19184eb07320c941ec85610aba1a0410d89db1cf6122c3e78b6716e6334c79d824f050607d43a8454f91ea)) (q (ReplayFast.packedGroup 6 0xfe78d8897060a3092014c03300622a6c08e803f00ae002c08b80290da6318c77887df00a237ac09e866101b631a478a818300e631845398e491aaa317c6ac80cd0012326401c811f128a22c418c81f903e626fc12883fb109625e2028c0330016045c08e803f075a23cc48081768053002c08b8033075a00a201fc00b129a045a014cc990026025417d816900520fb4687402993fe2e4461f838e801700cc00583a7002604740a8805700a21f7c005814b005223cc0198031153600244108c631de219843bc869d0cbe177431d85730ae218f46368c691aaa0abc66a8c6114e639247a58945013e22c401f405182a2002c3bc82a28017054402b8009005223cc08e803300622a6c00980a5089e01443ef8821077e317c6348c6318c21a741578d591e963bc47248a73071225144df84371fe63cfc106820f109606fc0cb800b1a96202c7a389a904aa064c250894b1f7901460a88050814b054401480d100ae08ac01480a51b560544530811d0162358485885ff02d21cc2058c51d14c2004c01980b102d2058c050887482a300cc1de81508017004c2ba800b0d3a084c460863a82a32534014803307560346009869d014e0d0c1c590eb13510296009889480b722546d54029823a00cc0188a9b0026016c34e81510fbe00a402b80090da6317c6348c6318c235647a58ef11c9229cc052844f074e26fc15781c70712251421b8f3f041a083c7f9884b037e066c0cb8d4b10163d1c12a84a1142e252c73a88510f661d6c068863a838f00a402d8033014a0e9c009869d023a00c44808d9b038e054c4d487b31356084e009869d11321bda0e3c0130d3a00cc0c986c91f7902960198031153604740a8802900ae1b4c6318ef10026016c34e80a7068604b43ef81c7120a197c2ee866118d235541578cd518c229cc7248f4b001225144588c6d0c7618f42b88573013e00fe68b89bf10ce1be44258d77000a00fc807409f806600c454d811d00ae1b4c6318ef10fbe241432f8e49128a22c43308c691aaa33546308a730b36305404f84d91b26142c185409f8062111c21d887900662a6c15587c7107e1d6c2cb88671ec100a60a8801300b61a740148033077a0eac0538343013e02940a989a9057e1ecc16b825c83bb10dc1ca41c780261a74053834314c22bbc6b0835a814b004c34e81dd07dd027e009869d014a0d0c0a989a90f66027c16b8213006d054602d803305460ef4009869d023a029c1a181510f4e15d416b81c70c75016e02d83f504570af417b417794c2004c6658ff8811f15ac403405b80660efc3bc822a8053047401980311536004c2c483490bba016c0bb869d00521f7c1ff8b6b18c63bc432c865b120a240409681931f7a023c06b86c91e1e14ac43e83068053016c0bb802900650ffe01983bd00ad05de01983bf00b5034619c88c90c19016e1a4811d002605dc34e80a70686016c068800f05ae071e00990e30ded05de01983ad02ee071c115c013129a298428e8ccb0721071e1a485dd0b12047401980311536004c3b0813d04561b4a0bbc3490bba162408e803300622a6c0098e8107ea1a741a18dc1025a016c06887df1be6196c0bb87b3038e36d476d43f5982200ca1cacf3f13210d260098bed0026173a08ec033004e0efc0098349023a32641738b23002616940138685006619f41d6816c823b0d240098b2302390d260098685004e00cc0188349193216940b582e70cfa39941ca8e0f0e020fd43a98c1087eb004c7f643958026169404a8685004e176c40a85711d3e26cc401416b82da26cc0b54349823a0b9c19fc0130d0a009c616863b0ae215d42b989311366200c0b28e650b461694317411d80260cfc64380130d0a009c08e863b0c7a15c42ba8c7f100625cc4bb8858867f009c01983ad05ce047c19f80130d0a18f436f87c2867f004c77a42e78026321a044c199161d00c60188013127a00ca018c349011200c415d42c59c3e09d46608c970436276c14181c31c0508de44b90011e1d026e2848c96806300cc044803114f22a545448d9b0c02320c3a0855321da36ac4e18598806302241a4809b0a0e00c4019409b8066026c018c3b30061026e1a480130d3a045c04d82371b5615cc7bf42378112026c5578d9b06920abc3ce82c500ae009c3698c5f1c36004c11b810b8aa6229456b84d10e7a265c085423780260cfa085c82514dd026e0098089069237ec01982c500ae009c3698c631c92240411b812d128a004c08b869d03263ef419c809b004e00cc48d810b07ea150417342378692009c0198901002602246fd811718c63bc46348d55055e0b143ef869d0cbe17741ca809b1f7a023c4d4833901b2085c14284eb05ba08dc3bb863c872b0d2408b80130d3a064c0a987b30c750e26009869d004e01941aac193025a054c32f87b312e90d2601983bf00610d066c68822858b00cc00980890546022e1df8dfa811300cc1de80319bf6004e0198013074200c2025cc010b5100c6044804b0576012c01382c50112022c0098057006200cc00487df06822a6c3698c5f18c631846ac8ef11c922bb4539853906920abc04b88f31b562514424835311a20d542eb878b0e3234b433086590c6200640a190ae812f025c0adc42f02b6358204bcd9b1552154c84784c9012d0d2601980310112015c025802706822a6c3698c5d1c3e) (ReplayFast.packedGroup 6 0x387c7a58c5f1b2e0a2479781db041a0db418b8ab31c822034832431788f23bb43e98dce86170a9c173c3a901d10b6e0408675041d09be33a820f041a09bc7dd85c503a909be107820d1f761bec2e04205910607c66958e7506d6211c46384a882ef002c2ac855706c5054600586190c3633ca074c0e902a20ee40b2c00b0a3a03cc6d98165157e0a9c0f8855316ea3a2c0bb8d2883e3002c14c8abf054e1e6c02b8db30e6a14746b081f11036402c3e78a85125227c45ea41f180ae02046348f15030604b46a6894903e105de3578d4c82cb002c4438057010203cc39a82a70f323ffc7918c5f18d2318c6cb8f1515da12640c1855b029e058e02285c6829f002c31580bb16ba2c840a78f311fc105461da80e8823b27b46b84117912e3c6c1a2826e81ff0e447878b9105b640da074c52901d2002c07f80570a52237c63681171d7e0cdc68683d705323a2c08e88f30ad20a9a08ec00b00ae0a643d280f10e6a020446f903318163ffc153411786ce0b5c18b90370dce0e3a07fc3c10a51016e7988e73137d00ce00585e113ae312a018c00b0e6a15646d18e731df100a6005890707f9009e0058b271652365c714870d1c3a3f22005c00b004e00c2005c7790015009e01983ab0015004e39687c08017002c01482bb0066016c1db802700162a9c3db802900261a6408b8f1d0c7a1ecc2fe875c80b700cc1de805a81df1c5c176405b8b0a00a4005848e805300cc1dc8033004e253400983bf00b600a206bc34d1475009e00580ef05761614077800b004e1edc0098699022e1bdc0a8863d1e3a26a43d9819301ae350c36d80a681df009c019894d077e0ee40058ac10f6e004c26c8029147622fc40a40e987820092013c00b004e03a42c282ba81d3199c013c00b004e00c43b8848e8063002c15d4027804e00cc0bb80ff027a03a43f7894d00ae04746508cab193e328c6ac8f151aaa36d470f8a73035e060c391826900e603bc0b281771e76009c3f78033120200c4541801319ea2ec43d18efd14a6282c4db40ef804e1fbc0bb84bb095608147a3885d050235b40e185eb01de04aa08ec033004e240401882ab129a015c3f7817701d204f45418945119a058c08e8183164e2c945948d591c3636d470f8a731e760b9c4be897f0a8e35e40778f6e85cf294c52d89db141e282428487590e423d8208ec027027a05dc07487ef129a015c0b18033119a24040188a8300e6019c0b282e712ae0664185811d136e368412b430b804e05dc0188013006625f44bf8d791aee03bc5d887271de22d92173c0270fde059401988cd120200c45418177040a3d1c173811d04aa2d7c5b1827514e60a040fd89bc823b2854507811c85cf009c3f78177006225f44bf81211af2140c077901a840b009c3f78033120200c454181770a1226043ab8d0114b505960bb8031088e10ec0ff81f91e8e3a3c127416380662334013890100622a0c0bb84bb0956285c508812114a6047467f8cf91e2a29cc0c18205136904864be8606823b422c4db40ff929a002c15340298026298440a8ebf0722145c1cc8ad718dd009e01388b3005102960fb8282812b3cfc6ff8cf480530474013817701fe002c00980950e6e1fcc3d4802902c6048405240ff812a002c00987370f5217d407f80950016004c39b87f30f5200a405085d31c1219ea08ec01300161a6404a87370f521fcc01485f5023a26b40b240958026002c34c82e7012a35bc3fb85a115be417c185833f16650c2e009800b0d3218dc5614307840e0824182c59b0e42316a04ac0270cce0252138c27104e63bb217bc20103fe1f0212ec28114a209fa0b8cf3b1b1e41e207fc00b00264224498854a812b025407f41638bea002c3d4802700261a6464c85a507ce19e40b58162814b05c40524213825e336204ac2e7004e004c0058699193202542d2854b0426399440a816b1259029600580130e6e1ea401485f50d320292115c015035900a6009800b005105de0bb800b0565084e009800b0d321fcc04985a50e6e15c42ed41c78f9a1cda0bbc00b00660f0415841518026002c34c85731e39047e6e88dab08aa2f544fc89fd108e26741eb411180b6201a07fc00b002632fa04fce8b10b500a607f8736801700cc00583b3001600cc1d0811f0026027c0e380290222420c4d482fb112a428a014c1c702a2047c01387df0052004c0538177013e00cc0188a9b0da631845398c631de219d434e8193025a054c4d487b30022084c11585dd0cbe23cc0ad908f102a23247fc422b80261a7431d42138fbe027c019803115361b4c6318ef118d2355462f8e1b1ab219d40058887097a1e741a080e3144e09844ab8757090e02a4109865f0cc21da445c8a7084271e7400584bd110e00cc0188a9b0da631a46aa8c5f1c361f7c47b88fd0182104468b41c782a2047c0138029002605dc019803115361b4c62e8e1f18c639247788c5f1ab2002c48081c701b6044484189a905f620541cb8945115613ac1a988dd1cfe175c3c58ee8838f009c019890102a21f7c00980a70d3a0d520bbc03300160edc15741699de6197a0b1d0891265054608f800b00660edc151411f8cce002a08ec0130d0a029633f80a51cc9034636082390e2102c64628a76814b19cc332409f80660edc005405189e221e2014c03300160edc02b400b8066002c08b83bf0051))) (q (q (ReplayFast.packedGroup 6 0x2a030c061001517864fa800a827704ec00543f987f2002a2efc9630015174e4f9800a824f049c00545cf90e6002a2e2cb05001516f63e4800a8b772bd400545a98e96002a2d1cbcd00150ca6194800a8b33403400545959ffe002a181c3030015161e797800a87ab0f54005458595fa002a2c0d141001515ee86c800a8aeb302c00541d783ae002a2b9cfe1001515c67e4800a8adf4054005456ba032002a2b3c60b0015048e091800a8acb3da400545639a62002a2b0c657001505e60bc800a8abf1acc005455d8d5a002a2adc6af001515663e5800a8aaf1c34005454b9e4a002a2a3cda9001514ce76b800a8a5b2ce4005452b9e0e002a294cf230015148e76c800a8a1b185400545078c42002a078c0f1001503ce079800a89cf187400544c98c46002a262c6190015130e30f800a891f1e84005448b8aae002a243c793001511e630b800a88b3184c005442b8c36002a211c5df00150ffe3c7800a87fb1e3400540e581ca002a1fac5e700150fbe2f1800a81c3038400543ed8ac6002a1f3c55900150e562f2800a871317a400543638bc2002a07cc0f9001503de07b800a86af159c00540ed81da002a1aac55b00150d3e2b2800a81f703ec00543458f32002a19fc79b00150cf6474800a865b236c005430b91a6002a150c8cf00150a4e471800a84731894005421f8c4e002a10bc629001507b6316800a83a31e9400541b59a4e002a0d1c62b001506866e6800a823b161c00540d391be002a014c7c50015009e013810d005200b606983a9157a24a408e823c8053002c074830b024e009c0868abd005213ac27d8d4d005a0d7c26683d71d1625241c84029875203a41858027021a00b4250802901020a82016c00b024e032c4ff9037047a00b44f340cb8016049c7418ec321d100a600580e90616049c013810d17222af476880db019614fc5f28be317d200a46cb8e1f1656060c0968139026639ac4798e8306b621246ac800b03ae095c12a819f0342373464686270bc223b20cfc7e30eda2962065c44d054100a600587a10f1e049c06d8be317d22cac0c1812d027204cc73588f31d060d6c16c86bb15d200440918339071e0d947458808804f0ea4005830b01d20fe406d8029004e2ac43ff89290a5e11544bd82a101021cd4226834503da032c2dd8b628197002c29784b70f4a268412a8199042e12141498885025a103c1ab81828053002c18584b701d2049c1fc816f1256289434486930d020f4c33f85890196372c360870f04720a4c15084eb01021cd422685c71e5614fa013c00b061612dc3d280e9024e036c1b1853709e213dc013808100d601dc0bf8029176621e45158b450146098c5c181d10bc60bbc88d8cc906e632c44d08b5f16d21c0c1aa9141067900a600584b70f4a255c1a7800b12ae13dc27884b70f4a268412a81a3033e00a42c6897d136e33246678e1b1de2288452586608053002c03584b70f4a406401485e3043e06d438e897f0b1626e4738865c836b002c19e8f031e8500a6005807700d6098c7488ae9172e35e45ac9141065a108c014419f801601ac04087a5203224344838a49188235e45108b3f04c633b467281d10bc6087c19f4027801613dc27884eb096e03a406d87a52032049c013812d027204cc0cf8bb310f228ac1e78d6d17062e4c00882ef065a048c19c889711e606d45b28b6906aa37120dac00b16b61e946b6855b0ed6309c12a90c1046206d42ef87e3067a19642c69140833f002c25b87a512ae067c1a7cb6316ce29cc6778a21148e26da0cfc00b025a13ac074812707b239ac4798957026604e427b84f1096e1e9406d89a104aa067c6b68e9115d22e1c5ac82ef04621ae477d833d19d60d3c8a04027801613dc27884b701d2036c3d2901903062c9c5928b291e2a356470d8db514e6268412a8027072a0e245d98a2b168a2e0c0e882ef0e060d541104389801613dc27884b70f4a40641f483891442178c5248a4b0cbd0e5600587a5096e356412a8e1b000200141c482df0d6e32c21c4c00b096e1e941ae81a307d2234c77d87831dd21c744dc402780162ca444d8e290f4a1cd47f98f311baa009a1b1c30b01d2036c1a282a0869f16344be8c4881ff42141918ec31d0603fa19fc33f1ab6189a184c00b00ee01ac1a284b70f4a406429f8be517c62f9c6ac8d971c3636d470f8a73134209541b1834f03ae234c42187e30612421c3948f3686c7002c3d2890d120e20fc57485e3043e189c2de87c086b7387c23c870286ab24342c68ae68443002c3d28cf311a645046bc887913b608848618a20869b2b941a4cec3112d0d1600584b70f4a020439a844d0a7e2f945f38be91ab2365c44d8b2b21823cc40c18139026614347e4430b87520c2a1a1c72912aa368c50e89b913ae0482184c00b06120d0a108c00b0f1a1e7c50986bb04222952185c3b5061506d6005858b168a35b40e8855b03690d0e38c865c867f2434483870302ed0cf60058cf31e6a075a185c0e905130464615903708b103a607483ad05110b9e26c8408851336cc00582e706160a2453c82f9150a40f4357867704790c661688b7916ad0a2607483ad1b660b9c074830b05320e7c6368519027e2afc26c855306d639d46b084a9067a3e7a09fc00b01e2015c004879b104631a478a8081030604dc0988375027e0de46308a7318ba) (ReplayFast.packedGroup 6 0x6640f9820103fe2e5464b85fb04fd189e30c8bf900fe00040698543081a11f40e88513075a18845938b2916562cb46cb8e1b1c52318c65481ed034640444a2842307de2ad437186270e2e14ac1f684a118b643f42178f3e8c4f07446cb81ed1ab22c6c66f8627032e0d3c5ce83068c33188403f83ad1b3600040698543081a11f40e88513027a18640d7818300e618a40d18c23183a365c6ad8b6914e6317c6508ced163640444a2859b156a23cc2e58953143a3f344db462999863384069842307de2ba45fd8627194233244a288fd0c8e192c2e589530c521ad43968d228c5333245b68ae90d763d143908bd1050226fc4c3800b1e8d189e0e88d591c362c6c4f5861b943a25542f24513907a23dc289461999c207440698b27165a35646cb8e1b19522c6c0d189450ac6108c30d85ca8a2704f41b181a31846306478a8b691b6a06bc0c182b50c32144c039859d17fa001c5de86258432171223ec62108fa12fe06682b288fb103409e8543000201fc06984bf120217c41b183ef128a32846558c9f1946365c78a8db514e607b40d781830e4601cc37186f115d220e45fd847c8be309a447081a2897f103409e86210a86000403f80d3056619d480882e518be31a4211836307de365c70d8f1503da06bc0c180730dc62ba46708bfb0db215b42f286330ac9103603f85f1120218842a1800101a625146548e2d0c3e0a9a09cc07f0002034c48089451942365c0d183ef06c6108c0f68ca314e632ac78a8e1b0a8604e40c1807300ce12fa09cc3ef06c6108c03f89010002034c4a28ca314e6327c70f8ca11c3635642a181390c92193425f835721820d3c6bc885d1dd23bb42068c46897f2ba47488bfb08fa0fb42b284bf1e8517c631085f1000201fc2a18621054e187c6318e4918d23c5462f8e1b1b2e19d41a280d305ca108c1b183ef03da251447e864f030601cc03386e30ae633844a986710ac9188e4ed8f610a12296a25fc85d087633d223ecd790ada25f436340339202034c4eb83630e1200cc50e81a308fa255c07980f1097d18861e0807e8c3f19d42ca461d8bba19fa30dc9eb1a39186647b83630cb9183e1a2888a833f108c3f189d9033e30ea2a1cc1100fd10c61df807e868f2fec7ea407f80fe36c2133c9d713b217ca03fc3b1068e01fc3478aeb167a0e9475f88ea80ff0d1c02b844f08620004446807f15921a946c083a51d0501fe59e805700fe00241a285430fba0e9462f8c6918c2357475f8f151e9629cc374860f04ce060c4ec8423047e30f230bc6c50bc5184664b8e011d222cc40df86108c2b0bec6154611840e43741064431868e10c43528ab3218d10c6308834700ae00040e880f1001200ec2ca8c5f18d235646cb8e1b1e2a185425e888701ea12642d4826104aa175c172856d09121db405f84308c2b015c55980f1207e32bc4948db1167a01fc75f86e90305184e494817306720314293836705b2023a287c50f110a2f744ab8c5114421db47754611868e146c159460793da2f52000c607068e0002307c67500fe083a306c92b02de243a305c6750419181e1e080008bf710444de439793fe08cc1cb42e5904636640d141cd92621804842416d9d222d0a01fc32d054235e2000c001074a00041d68db0800300fc000816d077e146a0b6c001056500fe00082b30a36009454d8057001203341dc882318d2318c62e8f151aaa3bc470f803f0fbe04f426d82e501da06040e6816c85cb04f40d7818300e605b609e89010e4609a415a836307de3a445748cdf18060b944f4850309120a1201fc109007e0284615816d05f602748588d888a3700ec14c44db9552146a01fc4db0da2136c2fd80ce800300041dd8001074a00041df803f15520ec426c8b3d1d7e27b46e143d183361cb410742378e2e325a01fc001074a00041dd800107a20efc542833f01e2015c235800900fe147441183b118d23c540c1812d167a22344408d5d1d7e00fc11b43d187a22c5455e8ca500010f461df8001800236c21c2cabf0aa60c8422b86e11aa6384a000c3ad0001000e02b8ff309820e145eb800304320fbc5fa85c50ada087a1c2c0570982403c5eb843b079d00060008a9d150629e41dc851a80030eb41e0800100ae0af4012400187820002119ce8b05f60bf41c286010bfe211c1b288bf07a20b5c1eb800f0466204a300ce8b070a43a42ffc4df101117f674583d709a6048e1eb8e6b066e03141b282d70245000615383b9075a2b0426c85fb0aa6358419b90e9000217dc49885ff018e0e42000c3ad09b22b042fd85531ac2000426945fb89b2343c1cc40018a36015c078813d0bee13ac1cc854507b20b54000818300ca0c8c1c084e880031fbc09e8901164e2c9413a8db51c3e1d5c3cb82850e4609a452d8001032e086c1b18efd0242123c1a7872d12b21b5a2fbc4d90aa6358419b831386ca0b5c18986cb0245146e26c8f971b3643f46b0833713e243a46d58fcb2209126e26c86b106d639d473c84a9093634ea1efce790a3615143514179815605e2005c3df001517d64d0800a8193032400545f1963e002a03ac0750015039e073800a85bf0b7c00545ed8ed6002a24cc499001517ae56d800a8a87150c00542b5856a002a2f4c5ed0015055e0ab800a8bcf451400545d98bb2002a154c2a9001517362e6800a8bcb23bc00545e391ae)) (q (ReplayFast.packedGroup 6 0x7ea063c3c1018e0f0402b81d10212034c547800107820efc1dc83ad1ac20cdc1538e1511e6417481d4109878208cc063c3ad04ba23cc48083bf07723584084833715de15141388897018e0464100425d80ae034c5478945195238b430f82b2846710bc0698a8f000208cc0da8735182108ce00083ad01a62a3c4a288f307820efc1dc80571ac20cdc23d8511112e04b40fdc41b0976153a0dac1d101e200046508cab194635646cb8f1514e62c6c0d181ed16a6124c1b989bf137a0d542a58957130209440308cb08303365c2f683ef043d05ce26784548273095c0f781ec8267134c1fc82dd018b03140b94035867200d2095c5ff146d036609983ef0cb5030e68485190a79028623c8658813f2e444ff82331d99024e19b831309a5022e5c88396805f0ce406c4001800200bc74e407f80ae3ae4411407389421022033c94120d100be0458001800200bc54982f9151e32bc235402f80fe10c41e083b9075a00bc06d82ca805f01fc1d683b907820604061854308620004069809f0126365c0178109102a22ac75f807300ce0acc1fe83f520d231a46318f151c9206bc4a28269002209c2039c1a3068a0aca033c07f07720eb4218800101860f0401788151d7e22ac0848093013e06042a180d305660d148348c6918c6318478a8d551c9229cc0d7894504e207ec0088268805f024c70d8d971ab2027c2a1800100fe034c0e881a303da01cc47d88f500ce1ae435b89d9143a254c0178d7880cf01fc04f807311ea23ec00080d30126365c0e881ed034606046ac8b1b0186150c05085f318263054367859b06ae0fb4134899900ce0252050c1d1163604bc10c80a1164a09d412e81c3038204aa050c1d10432094409782ab0306334c0f98d5504b901ce03f800101a6024c6cb81d103da068c0c08d591636386c04f854305ee20ec4eb8395143a255405081af027201cc0cb8183036a094217bc07f0002034c0498d9703a2068c6ac809f0302030c2a189451956328c78a8f4b14e606bc17b83f507f6065c13442f7830201fc2a181af0186024c6ac800101a6365c0e881a303da2c6c04f82ab0be609a46098073032e0d3c5df81c3060d0aae0e8812f0432060c17b82508127027c03f83ad07720f0406184310002034c650809309ae042440a89451d7e0b84138c00f05f6164a0fdc12f017e07ea049cca1013e000403f80d3012623d44a240938002074404f807f0302150c06980930346308c6ad8b6919da103447d82710fce2764221427183a22c6c664845704e2254c50e8a43136a26dc396830484e3074458d8b27035e2d2c6bc883f1ada1b8c0cb90c1030612ec5cf8bf310f1024e00081d1030201fc2a18b27035e33dc04f80d301261ae435b87e713b205c425584bb04e2026c4a98a1d19e22da403085091a65026e47d899501362002138ccf71942034c15583888127177400081d1018601fc2a1818118be187c3468b27035e2d2c138809f075a0ee4069840d11f6115c2f98c13182e1b3c5ae8b9906ae00440398197066207b40b581831846308433f8b691cf6024c5cf86c5060d115e6648b6d164e04bc10c81fb830609740fd81f90f81103665083e181a625121c4c7e713b205c452984ab09760482134cae917f6305c13485f284e301fc21880c3075a3bd20dacb9f04e22e2418340a1965a32a42b1409f80fe0eb41dc83c10186150c218800101a6366c49c9081071207440b380a1001e0b5c87a834715ae06d433a861f05ca027c62f41b5956a1fec0da8bd50aa627ec6b0434788ae431204fc00100fe10c42a180c303020f041dc83ad01a60d1c0d789391b3642040b3800f0022103404f85dd0712086405082d721ea07446ac825509420f843468ab50ff619e47cb900708a90f860c0807f0862030c1e083b9075a0e2415e854282cf059c34f409f8712074449c8d9b01a635b45748c9b17f6305c04f81a3184630746cb8d5b16d229cc62f8ca119da2c6c30f89450b361a3455a87fb12322f5422a886110c627544de8a230e2a128441b8f970eea156435e89a6813f0e240e889391b36420406985dd0be61da41f08c5f1942187c4a2868d156a1fec48c867908aa19fc43085a102ce269c050800f08ae027a206c431145106d63468ab50ff62f542a984551ac2269c4fe85a103690f8670d861a871324e46cd908109ae04246158ead001d0d1e49c8d9b164e2cac6cb8e1b18c6187c3468ab505661fec5ea81d108aa27540d18a230bba128433c8f970b422d52165c0f109ae3e7440a42698d6e0ff44ec85e482d7059c0b5800e84033a2c1c18daf1bc90606061843100fe0f041dc83ad02de3bd428e8f1b05fa40ec75f8895108d04e64eb8389143a2ba41a340c38a8610c403f80010c42103406180f1097e00ce0c080f1027a0ee40198075037e0acc33a90110fbe069a019c0f101da04f40698b7d17b604e448089451942327c6518d971c3636d470f8a7300661c8c13482b50a1a08046bc895310a614ac1f082ca84031fbc4be85970c46294a09cccc301a60acc33a90110fbe318c63081a71c9229cc0e1894511fa43442e540c3881a04f42a1800100fe034c23e81d1018624042f883ef027225143718f951955030e03f800101a6150c206847d03a2144c09e83ad0772186431381830dc608641f781a3184630745b48d55018629cc58d8251065e) (ReplayFast.packedGroup 6 0x4340dc8929207a3744100c55b21020ed47cc41b9824e04640da802300762a7c0008735010235ac1da8c6909c63c5436e818305f604b411d4119836a008c01d844d153e187c6348c611cc2084408c41b5804600ec2268a9f00021cd4040833f2016317c6348d591e2a3d2c0c1860b1d5609ac53d81c1122e0952093c02300021cd404081b5157a049c15987bb089a04340dc903d1ba21a4c09e8183165229cc11e89ed220e34d451a41b9889a008c55e80010e6a020454384fd076a3b4409e87ef03062c945948b2b04ea38a45f48285041e37c429f847f07c608b2093c023036a2af400087350102049c226810d037224a481e8dd10d2604f40c18b25165209d4714889b1fe60db47558f3f041a3cc40e081bf0bc63d1c10084ef0eae0c8469f42019b6a0f3c5d9900f192a316c57f82b5116e24520dcc44d00021cd4040802309fa3b4409e87ef03062c9459482751c523db43cb82131fc9049e01181b5157a049c0dc8d9b125208f44158606837300040408023036a2af4768813d03062c9413a87ef0a9a00040408023036a2af4768813d03062ca47148735164a09d43f78df11fe6226c6da8f1516562ecc0fd81b909d63dac3cb8213037e070c62d81a11ca217320dcc023036a2af47688001010204f40c18f15164a09d46da8b291c5207ec21787350fde37c47f98bb3024e06e444d8b271ab2154c2508d130b9210a424583ff18b507ee0008735027a02043f78df11fe62ecc1b68eab1e7e403c62d875704320fbc1ff82b5149230e20dccabd09b220c40678a3b0aa6132c1898e74836b00040408023036a0acc549844d03722ac40fd813d03062cac5f48201042313bc253853e8403008c0da82b3089a000404081b9156207ec09e818316522a4c08c41fb80463b420dcc001010206d41598a93089a00c439a84fd037204f43f78183164e2c945948b2b1b2e09d470f8e2917d20a141648f3f1be214fc23f8805096220fc0498907042106e601181b50566000454983b5089a1cd40408095037238a444d8a730232083c10685c90b8e26f41e581bf1f7625f45ff41b989fa2f9c594853f0306128409689248233000439a80811c5229cc10689bf0382255c7008b31023106d600087350102008c0e880ab0d26049c549844d096e3b4455884fd0a7e2f945f38d591c522c6c80f8254824f2f0c6a640ab83a2000439a8081027a060c5938b291ab2365c714889b1636161c7f98f311fba024e64b887915c61604019c3630345008e1e083ad077e00cc012800100ae1cd4040802301e203cc07680e10566136c54d8ffd0fc2318c7248aed0b920f9c283894502fa23ec47a90e5034d008e1e080331396000402b8735010200cc1df83b9075a136c26c8a8301560cb401182b30dba35ac01c8c6918c6318478a8aed14e6060c84f85e9025e122c6b68cb5007e25f44de89b5088e259a011c0ab05420cb401983bf075a0ee426d8a830002015c39a808101262b043f08d6b019a287c6348c6318c22e3c0228f4b15da29cc09e812f1fe6427c2f490590046122c656897d1399024e1dc84d9075a0efc067855301263582067c4d900ae00041cc854505aa1ac45f58179064502ae01983bf075a0ee426d8a830002015c39a80c701560aca063c0010102049c2af8d6b019a0b946348c6303f63852055c00100ae020401983bf075a0ee426d8a83024e2b0405580c707b20e62055c03315820efc1d683b909b62a0c26c800100ae1cd404080c70a220e642a282d517d60c8c5dd80ab02f21b446958de5113e0c941c3886110e224dc7c485dd0af6159c51c875b12a2033c0d78183036a008c47a89451942328c72488bd14e617344f08e62836b000404083e71df23c8410b4023825e0ee41df8001010235e441f8a7b0b462dfc1aa8197181e0b3401140cf9506000439a8b2716522cac5968d9714e617346548217136a25141f388f51dd1031e26c85f70aa61b446b084610bfa2bba019c3c10066000406380db077e03a2063c00100ae1cd40408033018e034c54783bf07720eb407482a70372157c30f82e50aea17742414033982200041e081b5040203cc26b80c701a62a3c1df83ad0566366c1a28e15006623cc067420180021cd404080d3151e0acc2af861f068a38541728c6918c615d40fdc8f30bba3c545768ffa836b00041e087350102031c0698a8f01e2074429483bf07720eb40848183164e2ca45968d97113632a40d185630b8e2514323886520d504260968781100e118426882bd156a43f2063c0c7159a042456582a68213031c5668acb00ae04241594127920204f42f7411980021cd40408e29113629cc10785e906e606b2063cc110782031c08c8298818f0efc000811901d2031c0698a8f03a20f0409383ad054e147470a855311e641742688e6a8233042400083c10e6a020406380d3151e0acc68183b9068a38543f08c6918c6135c48088f511f6287c6aa8aed0aa6427c2f484eb07ce26546208d79166e2ff453d85eb0e0a167a084c0010e6a02040698a8f01e207442b78355021204644a28ca1195635646cb8f151636068c5a981830b3602ec6b64119821210ec005800101a6020439a80f103a215bc1aa852911ea23ec4ca8d79192e29ec255854e8213000406980810e6a03c40e8856f06aa14a45478095036a251447a88fb1af205dc53d81710956))))) (q (q (q (ReplayFast.packedGroup 6 0x5b43978d6b0fc231a46318c5d076a3c546aa8e611de2387c2718f9916a614fc17082fb086a110411e833b025a05ac0d28183050e031406b848908a1031651580c50a01024602d8057011e02f40118091025a04f449583b51f320bec7618f0e8123000402d8057150e05b43978d6b18d23c545a98c6114e6317470f8d5518be365c3f084a109fa023c01180bd034a11fc1da80cd0a763e6417082fb1d8643a47418f0f02d60b242b8823d137a26fc455884b07ca0482047c0bd00b6015c011800102da1cbc2ca8c691e2a05fc49483b5011e04b440384dd012206e2047c929030601940dc8dd1011e06a20dcc5270c2a0a720d4c929210230ac702417f800205b4397859518d23c541a28c5f1b2e161c6308a7318ba387c7308d551c36318c02d8057152602f427e87e1037214fc1da800b086a07c40bf821313b606a2109cff5144106a65768001192e38045bd8a0116620b342cc835503522b620f8c05b00ae13f4549800102da1cbc2ca8c691cc20d1462f8d971e2a355462e8e1f18c229cc3f081b90a7e10d40058b530b0e06940c1828700ee127411180bf10f20b9418585810242269450489b48373015c27e80010b0e2a4c25384b1037214ec0da89810242325c1858a0106aa07b20dcc0570962129c27e800116a62a4c143853b036a25fc4c08d1e836b295c50689b882db016c05e82ac824705dc2e440d7879a000403b806b0fde04f402b84fd1eda0a140e9822302d90316000807700d61ae42c580d91c99024604886dc817b02f402d82c100ad02f602d80570776016c02b8023017a04340da80c5125237440918abd110608f44f69023220a1eac06b41239252015c086808f911e023a062c023017a06d409e805b00ae043455e800109fa1fbc1da8d4d0246100c06284a11d8606e422081f103062c9459482751c3e226c7b68797050a0b2410d8bb3047a1bd44558c5b02ee27020f8ce8b08ba100c000806500d601dc7a38949050a0e445b684251ab220d4132824e8373016c02b84fd150e04f41da80c5094206e471540c58046016c02b810d02463a2c441823d03e20cec1fc80c48373016c02b810d000213f454383b50246100c3f7806b00ee06e429f8be317ce09d45398f6d19b6001c59f849303a5048e2ff81228373000403b806b00b6015c27e813d076a1fbc011810d094212bc252812308063d1c48b8c97047a0a141318b9511562db41f7832f1601048e01183d7066e134c1b280cb0952125c09141b5957a3b4205ec05b00ae008c54980bd036a04f411981b9076a084a0dcc057086a002c0e884b7152600040c18b271652356470d889b1e762c6c0dc83cf1ca23374775421380b6015c21a800b027a074425b8023000201ac03b8213224a3d1c2758b5f16c62d9480d82751136356c3f287eb04fe075c7218eff0b02122c39483688467015c1da813d00ae12dc119818316562fa429f84eb042508ce0e88057096e00040358077042613ac6e8853f07b2149c5f28be307f23564733827514821ad43f58cdb1aad084e494823d1d7e225c02c8612836b2ac476840bd80b6015c0da83b5017906d602b84fd0002074454984b70ad604f43f7901b0436084c0058435036a060c5938b251b2e387c1648092842712dc5498001061238aa05ec05b00ae13f40e884b71526008c05e800b086a06d411e88ab042608cc6038d591b2e095479d8b1b043e086471142338016074400085c91ca21ca438e89b11d9e28846788ce51e2a2da470f818304aa09cc52b421380ae13f40e884b700020d540dc821b1636276c5af8b6517722cac0c1812f14f62e5c19841b98002122c1aa8057096e2ecc6588a7b0bea3f140c141b580ae10d400584fd03a212dc549800100d601dc8928f4716be2d9c13a8cef02fe406c3cb827f0fda074c77f8b3f12aa235451540bd80ae13f40e884b71526000429f8be517ce2fa46ac8d9714e62cac12a8f3b16a608642f0830b09260dcc2a58999043d016e011805b058600ea02dc05b017a0eec07882b280b702f407880f301da038406d80010e6a020401182b3089a07ec54981b515623b4402d8b4f169238a4576827517ce3cc410882130a7e12c40dc81c1027a000413f82870ece39343f5822f0b1e2d5c2e0848b177d084e2268023017a036c07980f103f62a4c02d8e2917ce084400080810e6a2d3c5768f3116a2334427a8e17037304f40008bb3192e01d45c282f10099016e09e81b5000202042268a93006203c407680e10e6a083c10681bf00ea084c6148be719d608440dc84b112ae067402d8f291af20ff445682b48427000439a8081113629cc7988ad483f7138c7c341b5836a13f4543844d01e203b407080010e6a02045f38b6f0a7e08440be84b103722d4466881fb079e2ecc5ab8075037e09fc1438767045d07ee0e0898104fe0a1c4dc87670fda255475041b9841a070430841b5950e113407880ed01c2000439a80811c52226c1078f3f041a08fc0df8e91166e172428384c30a1a06847dd87e713b20d7408cc76f19dd02f60118119017a04641dd82b302320eec08c844f000202040118bc3024e04f40558183164a2ca478a82751b6a38a40da89291b020ec46cd84d90aa620c441590b308aa21bc2da41b580021cd475580811fe604f43f781fb0a061d5a093c92b0d26360208cc0230002049c01d81b50232) (q (ReplayFast.packedGroup 6 0xc467b8b6d1696002c0e8800101021fb40e18209050606540cb8f111e8e29ec4a8840b144e2f4452b8ced0b22275c6ad85d91af101de0138c4280b7008c1538001158e11b41598057010203c40c1812f035e01fc016800b03a212842558c4309d60e6406281c1081602f402d8077041103167008bc708a502f60e187ed027a04b40e880f10002020405e820916962d246cb8e1f17a6068c52d85890bba23cc49b40bd8d721284097813d03a203c4000819504823c44141895116da2dbc2e98591186101fe01184d9019e310a016c023054e2b1c1598db3004611b401690fd15ae3434745892f1d7e3fe2016c057000200b438f872b01a60744078802300fe2c9c5968d591b2e386c65485d9034607b42b1894511f6265460681771966287460d83fa80ff015c000802d0e3e034c0e880f1010206bc0c1812f00fe05c4047cbb103422d946ad81ec80ff000402b808101e2060c016871f0e56034c0e8802308da128425584bb188613ac1cc807f038207dc13c88791d9e2e7c662857f16bd01fe000808101e2060c09781af03a2016c1038077969601866ac8d9704a2152c0f6405b894207440ca8dcf04823c443f389d912a20a0c5b08a1c805b034c078800100ae02040208183005a0422020c1d101e200040408b27165235646cb8e291636068c107836d041a06640e081bf03860182016c0d301e20004040812f005a05c40188b4b1d560db4639403181a607440788d591b2e386c86081a30e123fda016c12f01a6074407880010102008c25584bb201e2d2c6cb8e1b0bb2068c0f68355091628046598965143a275c4ec8ff6804f13445d78e6a804700b41cf802d0752008c1d2802c8047008c013805b000200c45488a850532136468a85211106156c40683848063016c00080e901b6008c0168027019a015c020872f104631a462e8c611e2a3d2c70f8a73030604c409b837906ea00c455f84d90a3634247f985190aa610bc6b08eab07a211ec047893f15d2325c7b189810fa6296a018c023005a009c066804100021cbc4118c691e2a060c1ba8379026e04c462e8e1f1e96032428d8001004e015c16d80410c1600c4016805b004604fc1e883170a410106016800101022c4a016c02d076a0102035cb91022e08f2020c02d00b6008c02080db1d91010601683bb0046009c0168a9f00021cbc02d8041021a28942ad903d1a9a1f744108c691e2a01ac0c1812d128e27fa035c05b004600b40868b91000203a4032808100d63e6403b84cd0bfe0d8447890c480ef032c2fe8ec30721010602d800101d2008c020828880d7008c02d8c648083009c000872f0b2a318c5768c691e2a317c6ac8345005a016c01184b704aa01040c1812d017201ac56789290a5e0d22035c02d0002009c397805b1b4a156c2e485c706aa011458b4041804e0d14000872f0b2a317c6ac802d096e095c12a8d970b0e318c7788e1b153e016c011808100d601dc03f800b086a02f42978041018a418c35b89551d2a0b7a062c0010d6a162c3eb80d91aad02f6011805b000200b425b807f086a002c03b806b0102009c397859518c229cc62e8e1f18be386c54f8acf1a9a156c02084eb017a0884831897d12aa26d205ec6b512fe1f640f58cb080ff0004013872f0b2a31845398c691cc2317c70d8345005a2a7c02d80230a7e13ac24280410ab6369456785fb0a1d0106495816f069100b6000805b004600b41d88164805b008c013802d01e2146a016c02300b614740138001005a146c55f84d90aa610bc02089291afe156c0b7880d11d634a40b38455066e107443d80d1134d01060008027067e015c040872f00462a1403f8c5f18d2318c6308f151e962bb453981831fe6182c75583d10bce171c4de8cf5137e010420b886710a202ae3e98228805b000402b8081004e1cbc02d83450b2a0be462f8c6918c631846cb8f151e962bb45398587030600b422785c70bd226f430580450df6105c433814f03aa2d1c2c0402d8002009c02b80810e5e16546348f15030604b402d8023015600b414c40ab9252201c3bd823c805b015c00080270e5e02042ca8c691e2a060c0ed8197032a3d2c7f9805b01d205e417c8023078a2ea45d18c5f1c360d14016842f087603fc5158e8b08f6276c2558ad707ae28844a88f10805b000401380810e5e16546348f1503060d1462f8d970b0e31845398c6315da3d2c02d82f90c1601040a790050b01009e01383bb0155009e02d80ab0002008c0138a871526043401640ab854e016e05583a500b502ae02d80231276016c1cf805b0752008c02d89b315623b4402b82b31a2a03c4055883120c213645704091954a0812047c9f10952131c1b2405b80b6015c1dd8023011e03cc078805b012202f46d784dd1d163b0c75940bd81e203cc29686dd05b206ea048c05b00ae008c04780f301b603c40fd8a9301c2000427e80910e5e0d146b587e118be31a462e8e1b1aaa398470f80bd0a7e05f40058435042606944ec89db1ca502f6047817d00b6015c25884a7152600043978d6b18ba387c6318aed18d235543f084fd011e03c407680e1034a0a1c3548b57045e276452b898117661274131898a8123016c04780f10559023e02d8057077602f402d805700460004047810d012224a481e8dd10402016c1564091811e02f402d80570046000454384fd0122) (ReplayFast.packedGroup 6 0x584495882d0d0217542d284b88027004c05cc0010561004e000802709fa004c15b81d1096e034c226853f17ca2f9c70d8a730e1241e43a8401380020adc00080d3004e12dc0e884fd089a14fc5f28e1b144e255c5f38a731ab233d4009807f0c11009e00082af0002009c15140698016385a013c0bd00ae0d1401d80d3018e009c4818e14804f000406380d700ae02f414f834500d200ec069834120d231a47a585691202292401380c3010a0a52013c0010172058456b8517004d031e00080bd0076034c1a2906918c6392406340d7800202f401d80d300d20d1402b906918be386c513829f0682276c4ec89d718c229cc62e8e1f18c6392471687e105d214ac4ab8f7b07c223ec04d8a4907aa070c21d88af176d03461c5836680ff00040e880db1fde00e45d8406980020abc00080bd00fe01a2067c00101b63fbc01c857080ff000405e8057053e01fc48180d3128206aa066c43b18e1032e0728d6c80ff000403f82ae81930004157408198c63924069805480ff00041518001095612ec0e8805700fe020406480bd00760a7c83480d318c6392406380c383a241a46318aed18d23d2c62e87e1010a030c21b82c48193000402b81d1089e02f401d829f20d21f846318d1700262bb44c0814d0186325a009c0d30fde24044a28c9f1946392470f8a73033e296c52c88e51302275c0098ece8103074425080bd007641a40698c631c92020402a80b9800211b40b0809d0619020600084a101020e642a282d503c61c6c19182fb07023fbc6f24081800202f401d8acb03a2015c8348c6114e6317470f87e1053e01fc25584bb0942154c21781b51302020203fc00100ae12ac25d81d10a12325c03f80d3017202f414f906918c6392457680c3018f015409440c381a602142f389950ad102f600082ba8173000428480819c022e841e1407f800200ec15d407787de35b2018c0311a1901d624589e4808304ec4f5400180020eec020405b9252249c72c404180b60102030c58d0871016e1e08000806327b4556892d0ff629b482d85ff0f5617e2016c4e30efd008e78784e9112d000600083b100820ee4000c0310532000426c802d00460e9403a4023800213640118abb0062030c03f402d800200c44e5400180620184000805b053100060118aaf006214840168001052e156c4068e4108aa265c4e4909880b7015c016867500b606aa030c06100620a62030c00100ae00b433a830318c62bb46348f1518be386c6ac8a7f068a020401180f10306076c0cb819b033201841df83a500ea128456b8255080602e403b81631ad901de65a8bcb176501d6018851d00462b142a980df1a0d01860118db300b7000402b8031005a19d40408c691e2a03c40c181db032e318c5768c5f1b2e0d1406983ad034602ec0b18575162d00c60168023007600c426b805b1576382c02d803109ae00b401d8023075a018406d83bf0a7a160c1cc4061805a00ec54480570cea00046b58c691e2a008c02d83ad0062135c0408183077e04b409e853d013a100412d836a80b700b403a805b02fa03b4070806100161f8401d800100ae02041df83450cea2a544118c5d1c3e008c0d38e7d1f1e140c0624075805a00ec01884d70046319a030c057000202041a2867500762a544118c691e9608340e181bf05b6317470f8c5f1c36034c01187e100b6038407680751d2201845ec8f8e80c306741f184e11e85016e02b867500762a5406980c6806305ec016c2a7005a0e940168023158e000402b8081056603c403b842f0062049c030813d0fde060c5928b2904ea226c02d84d90aa613ac7b58285037e070c0fe854b0b91016e0008057010203c409e8183164e365c6ac8b2b03a2016c245819b0b9a07b450b8256811f09440fa827e80ef008c15980f1158e00b40008057010200c4093813d03062c9459482751c520db403087ef00b6136403b855309d60e647b58797050a0f640e081c30ec501de01185450266341a030cac71b3635fc494882b17aa115472c88c7132e05ca02dc00101e2015c040813d03062c9c6cb81d10b0e2ca444d8523120e24345718d130a8e42b2018c3bf005b00b40118af2805b008c56382b3054e01fc016804114fa016c0184041804636ca018c02d00462b1c23682b300fe074415380f10002015c04080d314fa042487e8d9b00e6060c56b8b2700823a2c4cb829b1ab21c7c2168bb1007207a2016c023158e0acc03f82a7005a016c0188db280b701fc00581d101e2008c236800100ae020408490fd03062b5c59384031ab22c6c062403180462b1c159807f01a600b40e882a701e2000402b808100621cac38f81fd040601dc2058407080a023c09a806100b5023e078800103062c9c5948d9700c207b42db8afa80ef002c22980c5179212ac0b88bbc80c303c4030800080b704bc078800116da016c128828316ca1f9c6ad81a103d9016e67b8c07027a000410e82730a962ef452d8bfd11f62c32018c023158e11b4159807f01a600b400581d1054e03c40008057010200c45938b25165235646cb8e1b04ea38a458d81a303da03141aa84030382101456b8209188606541cc8f1112a2289c50e824113ae27647fb827e8063008c563846d056601fc069802d03a20a9c078800100ae02040d78183025a04f4097805b02e201dc27583990a82023c07880d302e2))) (q (q (ReplayFast.packedGroup 6 0xd7405f8319046103f607480b7002603ec1a28055110e1f840b8839d0b0a317c6ac8b9b1b2e386c12b80e30dfa12640d185a906ba00842b288bb04ce1bbc1ac40e9831a02e405b805501c236c46d9818f018713f4226853f17ca2f9c53980c281c30edc00940b7819200ac02b80550026221c07d81d1017a00241a0882305ca275c4ec89db18be31846ac8d971c3629cc2eb825504ae161c51380bf033217cc6098c53079e03344b2406986360e3a02ac013096a12f4064402785a60c42009c027002606c40708449016e015403486751d3a02141818c6918c63d2c7128e6115da179c0a784b7052a3aac6a3853f09ee325c5bd82d30746104c18840b780aa004c0d880690cea009c1a284fd0fc220746348c6318ba3d2c7308aed1c3e02dc27280e10892096429f8ca5010a10dc2f38805107e163431840e1802601546d940b7802601540da82591b65026e05b823880ab01a40698013036219d41818c631c920154070814f004e0ef40708113002606c40348675004e0c0c6318aed18d2398462f8d9701a60d1427e809b068214fc4ed8433087e020c5d98c97163a38542f4899507ce176411c80b701f9026e01383ab026e038400984a101361b72070c013036201a433a80270606318c72480d3077a015400981b1004e01a41a280d30cea12dc1a0830318be0eac6318e4918d239846cb80d7128a292447d853f0106038407480e50bb101a603480270746078c0098db283c7009c1d5806883c3064c0794069802601a40bd832680d301a40c64001800222a20edc00108d104a60008128829b00040a6402b800200aa0eac00108b506ee0008dc6837300047f741b5800212420d8c001042902d600080b4835f000451841a980023ef20d3c001036106960008706833f000485f419d800244ba0c9c00120dd064600090de82b300040ac418f80020ada0c2c0010309057e000815e831b0004152418b8002315a089c00102250236000808c814f00040534189800206220c3c0010319060e000869482ff0004353417d80021a420bdc0010d5505e60008e3482e7000434b416f8002063a0b6c001032105ae0008de682cb00046ca4163800236e20b0c0010e35057600082a282ab00044d4405d800201720a9c00102a905460008df2829f00044cf41458002362a09fc0011ae904f60008144826f00040b0413580020572099c0011b8103f600080fc810f000404341318002054a097c001030d04160008104823700040c5410f800236fa04cc0010131042600083c281ff000408740f38002064a078c0011a8501a60008069056103a64eb89db03c10366000871b06720fca034c0010026085401384fd096e01a406c80e9086610fc48087ef03a2034c4a28ca11956328c70d8d551136288c66d89db176603b468980751d9d03b603d806f1ad903a64808027096e13f4069853f01bf1cec5f440d9800201a406c8027077a1a546ca80650e360264057833901be038465083e10b26371c74583150a6212340f140e18002004c10a8027087e074425b80d31b2e386c83c87091446289c4ed88a1182e32dc2f9823907ce122c4b240df8002074401384b70026085427e80d30a7e2f945f38be91b2e386c7148e4920f21c24511836d13b6403c38f89991e8608e41f389951289036600080270026085406984fd096e0ef40e880d70fde24044a28ca1193e35646cb8e1f00fe033c4c48a5a81af00047f7815901372ebc5d6408380021822034c0131022009a009c0010026267c000802701060d1400984b700d213ec06b40698002020c0138345002612dc06b8001002637040418027159e026c27884f7096e0d1400980d92016317c70d852b18c229cc397844d1f1a01a467a8549061633ca06bc4771b81026e00080130106009c6e080d3096e0d14226867506020d0463089d713b2118a041c001054a004e000802709fa004c1a287e101ae020c0638df28107009c27e80130fc20d1406b80df2016317470f808301363184539872f0962129c29d8da3024206d204dc9090d35020e000808301ae37ca041c0010136004c1a2802701ae037c8058c6114e6317470f8c6315da31a47308f4b18be386c39787e109fa113423b82111b4612c40da812112fe26044eb830b0106325c52c834318b62e9c45a83c70bd230cc04282250c21026e0008013068a009c06b80df201631845398c5d1c3e318c7248c691cc21cbc3f080d3009e22a41b98493128a08446d188f50135037e56780d90002044c6f98001068a41a462e8e1f18c639243f084fd08ee12c408d860881af000400987e1004e2b3c1a284fd096e035c8058c5f18d2317470d8e611c3e14ac29f8213089610d422089d713b6325c0908ae314b60b244ca8697129d035e0138013159e035c1d580d9994a36c206bc001004e12dc00987e1159e0d1427e881f18be31a462e8e1b1cc2387c295853f0426329421a844113ae276c0908c9714b62e9c4ca83c6818f113433a8e2e8027000400982b080fb000403e401380020adc01384b709fa113429f8be517ce29cc00980c38e6a386c6ac81d119ea03344df89bd19e6255c4be830b0b0221e43a88b1b02a2429a009c0270026031c19580c2818f12dc0e884fd089a14fc5f28e1b0a562f9c5398be31c3e1fbc1648cf50fd20c2c6bc80c711461f02063c423214d030e00086ab207e) (ReplayFast.packedGroup 6 0x22c3f78169036225146508cab193e328c6ac8d971aaa36d470f889b14b62964102858d131219643308423029207ac334821b04a6131412742058fde081410d89e313c20a0c0e181fd03f2048a102c879176633140768d13131d07c667f8d5519ee356414181f504a6093c1ff848f01ee3d120b8c58b0e3e070c61841058fde240429f8be517c62f9c5f48d5904ea36d470f8e291136392452d87ef120205a44a2810502e2163432c8661084610ac23c81491b9e095a0b8c2a1065a24043f78169007e31040768cbb06da263c62d83c9079a0802082cd13131203b401f4035826e060c06b8165006a05842ff83391d162ebc78740e1802602f408680b901c20414009808b0fde240402180bd00aa05a40b8818e83d72ecc1e78c5b19ba122c24789cf047105c6480844d0e6a14fc0e78be717d225f4714889b1c923aac29c8945021f35b401f40e1820a004c04587ef1202010c05e805502fe029c05c8171031e14fc5f28be317d2356413a8db51c3e3924472874914b629644a28981065a0a8401f86cf15c6300466e80e10796086c4f1810f0c6a077e06d80f281c31fbc07089e9043a043a082c013017a0154021818f089a14fc5f48e4917ce29cc44d8e2917ca35645f1818d017204dc08680830e6a33d44de8d4f019a3aac4be80c3128a23cc47a8a43149a041407e847b04360f5c5dc8e8b1c65041647a873512b63fcc4ae89951af201bc0768f4319720ffc1fa8c3c81fb25f45d9812118020f9c69040c3854200fc6008d210a0e139c79c81768087030c48084a1002602f402a853b021a03f404587ef020a06c405c84a5095e07ac19682a103be1bb40b481f10e56010c4658c5b07fe0874211820116da2dc46cb8ef1056a19640a4858d0b6e087c07b8fb48403108c10e87ef02d203b43cb8283029210e46b6858d06aa323c32c40438fde296c67f8cf919f6226c77882010b1a302432c8661008611642f1807b0b8508066208ae30a662e0c64b814905e6070420c41f18fde05a425784a503e207dc4658a5a82d30fbc66d814302d107de076900f169e2bb429c85e91ad907c667f8cf91e96355444d8eab19b614e47488c9703821e520efcab90f5617e45328a3b147e211c3a688610d862b8c4fb81df192d07ae3f78901094a12bc4a28ca11956327c6518d971e9635546da8e1f1136336c52d81eb0de61cac0fb8839087207c414341f7895e12943f781f7107a163446586590846316a0fbc4390a6607c61418149048e090c0eb41eb8fde14e47558d6d122e07044c681eb16da2dbc6cb8e29041a082c037824d0492075a0f5c2870506052412382410486075c1058f4b184504160618013017a043404587ef01fa14ec4808055020a0cb415080b9095e078c52d81cf19f233ec38e872914e63bc44db885112ce108c65686590b1a2fba0f1c4a5095e04820e7c9c51379022e09a808a820b03f405e853b018601540c780b912022514082835b193d04164808945194629cc44d8cab1e9632846cb84af094a004c39a8eab1a9e26f4066853912fa245c43c8d6d196e03941f78557042e0f9c36640fd9bf6004c05e80b9095e1294061818d0fde063c29d890100aa03f44a2832d0542048452d8cff19f235545398cf5137a26dc396896710a232b410e82271c0103f600980bd017212bc252818d0fde063c0bf80551956327c6aa8db51c3e239452c8a5b0e92260448b88791802338c070812d02aa00443ab40e1814e03cc0dc8815007222ac2ce89e908461962061c0130942060c01a81b90072035c06d818f031a02f405c84af094a015429d80830e6a030c19682a1128604844de8cc919a6331c6ac8f4b1c3e3aac4728a5514b61d944f48cdd177e18945ae4035826e1b440b28d2b1f3a058401a88468187004c05e80830a76063c0c680b9095e129402a87350186251464f8ca31c3e226c53988e51a9e26f4066897d122e21e46008cb71a42122c1f389668187063c00980bd0306020c39a810d0a76063405c84af094a04dc250805511e623ec0618917192e30044ca884907ce03846cb80fd01b604140dc80ff042e09c42ee8ebf1dde19f207ec1651f3a058404c884706720bf42c940e1980e33242498d208187100c0e08981019a0f5c66983370cda1062041c137010606e417d88151d7e3a7c787408182f62af46a64055817a13f40c64013802602041d780e100aa03f46d9405580aa030c3ee834503c6004c04084b5110e1cbc40c8c5f18ba365c70d8e1f1446289c13084e5059225541ea8d79181a1c0c0e780e70ae10386070808109fa04ca070c013110e020425a805501860d1433a834113ae27643ee858518c229cc0f580e11b6507ae33a844d0f81014627b80508187020400983af031e03f46d980810172004c0f184b50186063205fc887068a289c07d80bf0aca12620f1c08100260ebc07e8db082e33b2c0c740fd80260edc040c0bd01d2015405e87dd068a015c0048081103102fe07d8c1b04ad02de0a1865e80ab015400983af016e02fc074c03b02b902fe05b801300aa0ebc009805515920e6c09340b780aa0ecc0094055817e053c05f80e9068a02dc02a801309fa0edc0a880f588ee36ca05fc0b700260e7407e80e9016e004c07d834500aa221c099867510460b941a08c5f13b2276c6ac8b9b1b2e386c45d825704aa03d424c856506b2)) (q (ReplayFast.packedGroup 6 0x1c9a011c0bd0fc2000448180570012208462e8e1f1bde26044be850b11ca29646308a7318c62bb462f8d59067e00ac0618e1509020a8404080fc8003008c0998023029e00d4009800101d201ac086802301060cfc25980f50fba19d44108c5f1b2e0cfc07d813b0966356412a802d18c63bc427b84f100a22ecc5ad8181013a3a741f3883f121a163432c83ef08460e4a04ec7dd0cea208462f8d59067e00b40288cb709ee13c45d98d9701f604ec25985d718c229cc009844d1ec61ae42e78329067a04844dc4083826a2b944ff4023810605440008db300d600d43698c6114e6317470f8c691cc23d2c62f8d970106008c00080e909fa1f74164844d0a7e12b4251835106a6173c04e86b5090e155c6d8409d8cea00947b181c11676182c115820a8107008c01a800101d213f403587dd067e03ec259881f18be31a462e8d591736365c7308e1f0dfa038c29f8db3096603ec12b83dd02760b2421a8879192e20fc5ca833d066a04e41ac402380260004011811303f5008e0098001006a03a415f8163047a357475f8023030a092c0aa406b8002004c09b892b01060574086806a810700d40098001125636c404181731d8e1f8401d84fd013a054433a844d16d631a46318c611cc22bb4539853f095a128c11e8d17019a124c45580fc813b00d4000803b067e004c0b9892b1d8e1f8427e8083096603ec40f8c5f18d231746ac8d971cc2387c37e878b01c6095c29f83dd086a21e45d98ce31b6208f42dd88ab12fe1902041c92b026e08f475f802280cf06fc105402590f23d8a000c001076e03240008013004a020c4808035067e00041498066810700040098083004b0edc0124083806a0cfc00080fb0526004c1db906900ae00240158c5f18c631841728d591736365c7248a730dfa07b42ec802d010611b455d809d0aa612845ba878b04ae100c45d81ef06b1027614983b700ae002419f906918c6392407d8c5f1ab2365c2ec802d03da0d546348d5505ca1f842758757017625142b088fb1af203b46b680450c61020e4a280cd01b900b607d81068003004c0008083022600b2045c20b047e0a0a041c0010026001c04e808b006a0004041409d8002004c09b809d016e137c0e240b781ae1dfa04ec035010706c400982bf000f1364236853d07320b5405b40018106053c01a80830026001c04e815109fa000436981d91cd9076e2ae881483b3020c00384fd006a004c04e87dd12021b4c62e8e1f14b239fc0e6c481130208b41f28be0813b138c0898f9d1a56211c17e8ad1026e1b447878337029e05443f08be112a21d3a041c007006a004c04e808301160cfc3ee881f18ba387c6318e4918d239846aa890109fa11dc73f82c911ca14fc4c08441128a0cb4150803f02422d1410d8d3d1da5020e04e8035067e001c0098137010607948058c691cc2076429f8477021a10bc0b181cd13fd076601a8007067e07948058c6114e6318c7248c691e96020c09b81eb000e13c427b80350e5e004c4a28537021a0cb41508d4f137a124c04f897b12fa15241eb803f07d207645a282c68107027401a833f000e004c27e906908ee31a4730853f010610bc2d581b903b502760038013013a078c045c10d0115078e04e8135000e004c0f188f3021a27fa0f5ca4f1f1a04ca0f1c035067e001c041872f2016318c6308e4914e6251429d832d0542078c4de41e58106001a04ec007095e12942508035067e004c3f084fd20d2317c6318c5d1b2e3bc470f809d1202010c73f82c911ca29644c0891710f2300467181050cb211bc2c78d6d06aa03dc10f41058846273a04ecc5d1c3e318c5768e49000e13f401a87e1026e020c397809d11e623d4050863f037234ac7ce884705fa3c3c19c8337001e23c416b813c81431cbc6308a7318c62bb422680cd1f1a33d407e409d91ca296c4c08945054203f2003c0c90142004c04e8035004a1f8402b8b6b18ba387c6318aed1de231a46aa8c5f1ab20cfc08288e514b629644be80c30086001c0ddc21b13c60a0c7f18252800f00d400980250fc2027402b8b6b18c63bc462f8d5915da028462e8e1f020a239452d897d0186010c4c0833f18d23d2c004800717460422003ca2b088e06641058257037e03dc00340c3867e015c004802b01863852082c035067e028400980250fc2015c5b58c691e96317c6ac80090a0614240708c97174e0422070c4470332082c13682528143004c050809d89b2240407081370732027423080b79ae62fac0b08322814300d405b8013004a1f8402b8b6b18c229cc62e8e1f0012296c52c89810902028408440e189b223cc48081bb02ce420409b8ebf02c206e404e8d2b21ea211a05bc035002600943f0805716d6318453980090212142428180a1974628ac040c447183d00d60098081006a01561db80bc80870fbc05b40358026020400980e1006a24040d88043017a0154086808b0fde37ec05c8169020a10cc21f81eb065a0a840508cf919f607c444d8ef10436325c5d98ae301da16342e184590cb1028615089010fde05a40098a5b14b207942c68201043602841418b6d16e235647788659085611e412a40a183fa07d40fc85c7180e30146ac8db50142094a100c7ef10f22ecc67189e908460804779865883cb0a84196803f15c603b46608c97131e086c0e18d1303ca0a0a0f5c9010026) (ReplayFast.packedGroup 6 0xf447f985e70b8e26fc42880490155014607e813300d600041d78013018a006c03580fd029e0cfc09a8001021a2e44306805108ee12844538b3c80a3006c3ee867500d605e407e814f067e208c6308a7318c63bc46348f4b0002112c27b84f10a6a3e3467a8a4f020a28ac0288b3f00c104166348f4b18be35640cc8ff304ae01940ef40fd800201ac1d18105003601ac27e8001018a072c023801301fa1e141d78d0509c6190c786410580360004035833f074603f600d806b09fa000406281cb008e1f84225801302aa03d4397900b18d2317463083af021a398470f8a730a7e26fc2508951114e28dc3a789d5066e125c52c88f3112d03d60bc8c80819b0ef4000405180d6014460186bb0846033441c846e819b32dc000806b0896004c35d8967084626dc4be846e803702e40c6800100d60e8c00d40958e52123c4b489be8037031403584fd000203340098abd02f6112c0c78d81024e021439a88f30fde025400d816901ba14fc5f18be71c3e38a444d8a59041e01c433440dd894a07dc48b40cd8026031455e806b194a0002062c001077a01aa019c2a1006502ee1e88ff312cd01ae05e80bb0a3602f405d803b00ae00240358001089e004c19f80dd010a402c0628c5f18d2318c6308f4b15da29cc755860b07a2171c2f38493137e03344de80491e02219c05540dd80d602ec0098abf000205e41cd8c80818b0a547ba802c817701ac050c3b3000101ae03580c90002004c0ba800100ae113c05e8009067e208c6308a73137a25f406689bf19ea318c5768c691e96317c00987e10142021475585e7052a182c1e88851037e08a2050c0bd0fc2000402b844f00120cfc4118c6114e626f44be80cd137e33d46318e491de2317c6ac8013029a24044a2832d007e3004237842b0a8e175c4ae85c504360072012c1f71765007672584c0803700040668dff086d000600e8db30036053c00d81330026006c0ae80c5067e000427d844d0cea00943ee80c7103a12942578c5f18d231746cb8f4b1c3e0a444c0897f122e21e45a28cb7058e066c1948be0804b031433a8013003a006c0ae844d067e000427d803501421f643e98db120160fc46348c61094a12bc7a58a731f1a260448b8025168a0182050c01d018a19d400d815d067e000427d80c7103a129425780bb121202846d840bb818a19d400e801b02ba0cfc40e8c6114e6317470f8c6315da31a47308f4b000213ec06384af094a113452c8a5b130225fc48b8879168a0b1c0cd8f6313be02ec6d840c580360632061c5db111216ca030c19b058d007600083ab02ba006e00e8001073a006a01ac173129d006e01a8151006a063c3f081b1003a000400d89130185006e01a818f0fc203140d8872f104231845398c5d1c3e318c5768c691cc2355400e80010a16006c48480bb088210d406e8a5712fe018407e821b06de2ee206ec9090a16004c1bc879719aa38da05dc9bd0a7e124c030401b8002142c05d8035031e1f8406281b10e5e20846348d55013a0cfc62e8e1f18c62bb47308c5f1ab200744728def130208f445580610a7e110407e821b04a6095400d8d2e80c3260425284af01f900d606280130176007400080350fc219d44108c6918c631746aa8ef11c3e037455b81b5024a06940a5911308e225c43fe86610912018206ec01d006a1f840628675104231a47308d551e9602ec000850b089a14fc250807d02260b8406e891302e6064c07980b50479037628587e10cea20846348f4b1aaa1134730853f00fa317470f80131bde073452c407d81063aac04e8795094a12bc83a4035818a004c05d801d000205ec55e8d811da206946d9823d118600d4271807c806b142c3f7844d0e6a073c4c0814b0efa004c0b4803501da338448b853f17c609d46da8e1f19aa10f40828a58818b02ec6d840c38296142c009833f103e31a46318c5d1aaa3bc470f847119aa1e5c21e866111ca37bc52c84170092074c39f89ce817700741d58000816f219c4da409d82823362044c5a50371007600e806b81d202f201ac14b0e6a3c9c2c78169006a2dc45b78ef115da38a415a85e907a23ca201ac28519aa152c80785c900472bb45a7401d819200041d080bd0fc2000448180570012208462e8e1f1bde318c7788c6915f235540098023029a052c21e872710ce0072011c01300462aec26c80010a16015c05e87e1001220846348d550106240c62e8e1f14b237bc6318e4918be356419f803500d6022410d90768113102c19f80c507ba094c12b821d043203dc6b68ce1128a0a844f44083828e1c12035c0010a161f84481882118ba387c52c8def18c639246348d551e96317c6ac8e2d067e004c755806b0106086c66a828304a605040a381c30cd1020e75589d5128a0cb41508a3b146e25443a680290eb627a466e8b79079e0b3c0444081800a26ba035c7e10a160f240e0898d0eae022c1058141028e1e2c6e740358026008c55d84d90002142c05e87e11206015c004882118ba387c52c8def090200d41ed840b018900d6000850b0fc2240c4108c5d1c3e296424089d51bde318c7248c691aaa3d2c630833f00261e540e08945065a0a8451d8a3712a21d34014875b13d233741e7866b07c6122c5e04023817a1f84000890300ae00244108c5d1c3e37bc6318ef118d22be46aa801312fa008c0a5843d003a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd405e844d0172006c0868dd1076e2a7440389391b5624d442482d90c0203c4766838f02c20f5c1918403083e215442b8159024e03cc69588351062128451a853f13de2f945f18be717d235646da8e291136392429c89450542060401b86eb001e1b0c03186ed0b1216fc28384e70a9609520c0ceab032a06dc10586c5034a050c1358f4507fe094a093c32501b606e4093806301ba16240c041598002006c05e810d076e201c6d5860105b203c40b0885710aa0c8c6e88ecd07ae107c201838f109224d449c80c3031e1cd422680b9153a13bc29a812701e620d44188a3513de06d40d9800f0dd600e403186c30b121bb40ac8ef11c922bb44a285e90b7e0a8424584590377069413e865882b313bc39a844d153a333c6a781bb128a05640cc819b113906ee5a78eab193e328c6da889b0b7e122c0ce85e3033219643f28850836b1cd40088037032a06dc362819d1de2392457689450a720a840d2814304fa09dc0fb820b170e00fc7a582ef0b1a21ac4c185e30cb1069615a84450e32178c32e419d969e0564105894504ee09ec0a34127864a036c0dc835f0072018c51f85890b5a1e140c086ed023e356c7788aed024e075a0c0c21902860fbc5808c270cb905d67788aed088a197c29c85e282b32d945a7820b04da093c2648252828f32ac64f8f4b1b6a020422285e30cbd04e60aa82d71d160e0c2ff8de4824f16fc22c81a10fca196208fcb65169e09540308eab1e8d030e05e83ab0185047600080a7037204742ff836105fe0c8c40a89ed1bd1047607f81b9014e05fc08f88370f6a1eac2d38895023a176a08fc001105e071a061c0bd003602e4000818f014e05fc08683b7001204440c2815502b2047c3fc90b7105215e4061411f800237440bf811f106e1ed40db82e31b56374c4cd8bd4823f00043a18737036e0b8c08f41118002044207ec3bd0179006e0c680bd003603f41d1800102f635fa090c735152612dc0e88f790a7e03a45f28be701ee039470d8e291446403c4ee8f2881fb02f41de801a80d701c4035401b803605ec000896a803702f41d5801b02f63532074c44d0e6a14fc5f28be71ab2365c7148a7300a20204035c0fd1379006e06980bd1526006c4a28ca314e6226c6558e611e96328470d8d9700d5033654980d3128a32ac7308211194629cc1b9889b193e36d46aa8f4b1942365c39a8539009e17a44de89bf1b4603a4066853f130e286408381d6819b325c74881430199041e0e08987130a022c10585470fca2e2c11c40fd8ae2260c0eb40e989ea0bb45d98e910146010c0d6827b0415011606980bd15262514651889b195639847a58ca11c36365c022818e819b1114062c2b51eb902260008713006627aa022ca9301a612dc0e88a2712ae113439a853f042202042f484f5008901ae00080d3152602e40c784b703a2113439a8a230a7e0844040804f0bd2275427584f51bc2011601280e50bbd006e05e8ca50035009e00090c68037006c05e83ab1b61006e05e8db100270edc05e818f089a034c0bf80b903a212dc0538a93001225146508cab193e32a46ac8d971c3639846da8a270a56288c29f821112ae13d400987eb0fca3d72009c00110f2338c00980f3025a0ad432f836313d5004e0e880db00fe024c4c187210386165c37f40098002029c0bf816b01120592000c00900022a3454480e8801300040048013017a2a2c54080cc8027002400080bd151636ca004c001150e02f2000c0130002006c022800900d6009c4798913120204d41d7810d0f7e2e32013c027008a03143ee80090036000400983af077a0e8c08681b1156e112433a887f104231a462e8e611c3e14fc52c84a113aa229c87d8a36804f002427884f709f6011406287dd00d6006c0008013075e0ef429b81b11d3a2adc33a8085024a20840508bb3192e31a46318b4501462dec7a58e2515da09bc2098eab004d01ae004801b000201ac0628045001213f400d80010026112436983af077a0e8c0868c691cc214fc25088a71cb10316009801b0012000406280cd82f60e8c48f40c5819a0026004815c81570ffc21181a28013000405e803b074e02f401d8001076602f400d8013008a00ec48087ef00ae00244108c5d1c3e02ac52c89d5015b136455d80c91d8a28ec51b83990e9a43b401483370eee127a055c0130036136402280bd0076000427590ed07a60cdc45384d3030a21da050c8211dbe179a035c3af0361011602280010036004c1de8ab70369018625780ac80a3129448e4045803600040ce83b300a2006c0ce8057017a002400080570026136400d8abb02ba1f8459a80851ad6032462f8c6918c60cfc6ac8f4b1aaa2bb421b82950bd217242458061085e154c2758757008a3d1c14181f504a6094400e80e50a1a120461e8f4480c3000402b8085002605746b58c6315da172424585e70bd203246348f4b052a10dc62e8e1f1c92355462f8d971ab20cfc3f0860b041e070c0df854b00c201ac12a80e50a1a403c7a281bb187901ae00d8013003a09242408563134a2ed4701406180ae182c0e1850317b2403c00e8c5b01ca1e2a028c01b033a02840a6401b800201ac1d1801a809306e4079401b81fa04cc028801b01fa053a00dc01b00d60004042872f0896004c19f900b1f1a317c6348c6318c226044be897f1e962bb45398eab041a) (ReplayFast.packedGroup 6 0x1bc03d8b4b16da029457480450115029610c814301ba07cc140408b9e8a174401240698a7e2f945f18be71b2e09d4714857119b63d14574808b008b1c7c35d400f896e2a5c47e88f7120a074406988f300d2003c10e842301a203dc07280a509de13d40228b4b015e403a022c4b703a235646cb8e1b04a608e41f38044815f00045a58c2702060f640cc8807024e04b45b2865b1ab616dc11c40a581a612dc47b88fd152e003c06880e501ee108c10e81d10a7e02945f3889b02ad003e00084b703a2003c6038c0f1ab2386c7a58e61144614fc10884f5024e27ac0cc8b1880d312dc54b88fd11ee0744069843f086614dc0578433087e12dc0e8800f02ea301c6078d591e9635540348cdb032e030c3ab81491e8d00be000800b1bf612dc54b88fd11ee07440698aad005e01ec037811901be048e10e842301a203940768e911af20f9c11c8c2316d2398412981470a7d037e00088f303a212dc091806f00f605b429f84eb17aa11544ea897b144633b46758d5b01be05dc11c86470bc61cac2df416d800201bc03d81d117ca2f9c6cb8e1b0ae2289c51180e513aa03b47488d631af225ec4af80df1e850466037807b087e10cc29b81ff03f23d1c06e825301da2d7c5b28d7904ea356c1f382830c9608e2017c001001637ec556802f000212dc54b88fd11ee074406988f30246003c3f2821d0846034407b80e502ae02942758bd513aa046451140a58a7e2f945f18d5904ea0294129415782ae14e41f382b881a302ac6bd8f3a801f0004689807503a2003c0bb85c30c8e194432a82391846356c5b48d5519da210412f8a22805f002c6fd84b7152e0744069843f086614dc01787e5015f087421180af07ce055c11c81fd188a308a057c4230d6e034c38b8cb3192e25944ee8119144d00be000800b120a007c217813d086610fc0b88dfb096e23f447b81d101a62ab4479802f02ea003c0578c07181e05b40b78831023635647a58323100e01a474582fb208206540f385af0e721b0c37585550ade039411f80d082eb1cac38f820302ee1aec06e88a1043603440ba402f800210bc00f8aad005e05bc880417584a6170c5b286471ab608e2068cc07181e35646aa80c304a500be000800b11e620dc3bb87750ee62f540688161030e062401741718002002c55688f30e8a1fd40008d0d138e27e46b141238002301c6078e1b1cc2288c62c853e815f0004219843f085e12dc54b81d101a6003c6038c0f1ab2365c70d8f4b1aaa01a451189d517aa03440b080af0186086c11f85d90089003e68981228017003c005817b02d3000414b400b81fa002a0acc5e30375051e0cc82ec8017003c6d98055001e02f400583ab000204ae29781351a1a0456000892f06f9002e007800b1b6500c60008030801702f41d5800a82072ecc64b80ed1ada2e140a481bf0b1e0bc4578400b801e002c00bc05500022ab400f801708be35442ff8525066e27c424f90431ae6378c6ed8777046a045200bc001003e03c40b083231a1a3a2c4f685b90255002e05e83b70172074405e84b7001e37ec0d880d3152e005c0c1800b128a32846ac810301ca42ea081c4b7152e034c4a28cab1cc214fc27a821103a2328470d8a271946226c7a58d591c92040c03d806f01da3a445d989610332094c0ce821d0e3e3d0a081c4f503a212dc093835d032e011417683e70205049e129826d040d037e3f5817081bb001407282571af615c2022c1d1096e289c1ae8b2f1835002e00b818303a202f425b800f1bf606c40698a970a6e002c2198945194232ac6518d591c36355444d8a231a1a22ac02281ff00f601bc88f40458002344c03a825f04a6080c0fa85c704fe194c141401f80020b5c16c82d502aa36ac4034017817a034c54b801701be011200bc00103a202f425b800f1bf6034c54b8aad085e14dc4a28ca11956328c70d8d551136289c511895113aa005c068808d003e1fec0b589391326358a068c0011ba20b5419182fb071a012200fc00103622ab40328161031202bc19c801f13a60c6c5348f0e803f344c38a87450a7217243ad81a0802f00044ea842f001e37ec0d88aad002e007c3e787f5216e274c3628d0d12f6299c4558ebf02e2097c44b812d0509030e0fa868280d3082412b8253037e03dc7a3404583a202f425b80d3152e084429f84eb09ea25146508c9f1ab2386c6da8a2313aa01140b08189067201a2022c001001e005c6fd81b1155a02f400f87cf216e010c362804501e604b40aa84450cc2197c008858f0bc501160e884b701b601fc030871f0049007e000866f17a9005e00081371272059c06b816101e5004e00b801f041d003e0c680b90002003c55880bd075600040078aa703a22ac40698a79002625146508ca31b2e226c02287fb030604dc0b589390cfe063c2c485dd0e6a171c0d1806501b60592009c001017a003c5538ab10026000400780fd1561018e20a8966801f003c0c6401b88961cd4758400f8002006c05e800f02f63aea007c0bd077a003a01bc30f0acd003e000801b001e05ec81e400f817a0eac00080c3017a2a7400d810d076e02e40c7844d0e6a003c0968185026e05540c4813900220b5c19180d108e6100c2108dd30f9e42dc362817517d2333c6a7803702d2037429f403782ea13bc29a8147033a25140cc832d1139003e00080c3031e)) (q (ReplayFast.packedGroup 6 0x44c7c94025800224a4086823d1ba2045c0978e04802300940648011075636c400883ab006e01140b9800500220eac01b8045068a13e423b84a1004a044c11e80b505c20782022c0051522113433a8345209e31845398da318c63bc46348d5509f211dc25884a702961f7c2de902908e2070443c883f137e24440624025800a004401b8675004a00ec0d58c6918c631847a58d5515da29cc0268045120a23fc47c817d0bd20dbc1bc83772052013c0378053180235b40048d2104322c2c1fa817680a7001400088ff1522330c8689094809f001481486750bd23fcc02985c8808b001401d86750356318c7248044809b001401b8011004a00ec33a81ab18c62bb47248c691aaa3d2c62f8d971ab2034c02688f3120a23fc47c81290bd20de41bb804f00aa03cc0c9815313a101560029029068a036c03f81ed0976014e0bb87d50ead013e00286750bd201940b08ff30b8e054c0298756809b001401d804581a62a444a24025800a0d1425b84f908ed004602280c9000201140088929009a08f2008c001000a0114089801f006e2a441a2867501a6208c6318e4909aa004409b8bdf100d00460028045006e2a4406983450cea208c6318e490022135402681da802300140228113006e0d1402a804d102a0094008816509d6036423b4025800a113454883450cea208c6348e61042231845398c6315da35547a58c5f1b2e034c02780cd0bd2009429c8da31f1a0dcc38b88fd0ae6041c64b4055800a00dc54883450cea208c6318e4901a61352022c005000200dc54886750016366c01d80d30356317c6318c611c363924539804509aa01542ae81372102201c0dc8c6c80ab00046cd801f014e20541a38ebf022a2b5c0978de4808b001400080d31b362a441a2894511e604240088ba3174a23dc47e8c5118aa1b3c4a9852b143a348c24086b913d500de01b804500d20322022c005000200dc33a805500d200ec54a80d3035605bc6318e49008a01cc16a8e7900ce1022039c00118da0dac73c806795ae265c0334069875636ca02ac005000200dc33a8169152a034c0d58c5f18d2318c6ac8d551c920eac4a2890506f20ddc814805505ae0b5418f81931cf203cc039807e80ab0004002803702d2034c33a81ab18c6392454a8c5f18d20eac0228945068a0ddc6aa8379205224146fd8aed0bd2365c02a80671cf20f64636875701b61f5415481ec80cf00040028aaf068a29bc03989d5068101560008005155e265c56b8c4306d629ac06d81850c3a0b92022c00501a62a5426a4037806e0114686804d8002044c00f8ebf06d6160c448857c808b00043374037800a000400f83450cea002c6cd803b155e01cc2368409152a034c56b8341132e0d1c78f8e9b13aa384c38581e880170afc002c001000a05ec558800b11e63602017ca9d11ee1c5c0174005831e063400280b88027004c1684031814603e407381ad00cd00be00084ef19be0bb44ab875f144d009654e8da3009e03ba002c0bd077a0012007c1370cfe059c63b81151e3606e42b3887d02ca1b042d881a8801303dc0654005817a0eac0078005076e00043fd8183001623cc09b867f0bba05ac2c4801f0012201c00884eb004a128425b8d73154e2eec4388036804b000439a844d153a14fc5f28be71b2e226c53985c70b7e26f403283e710c6059483580db0542068c0e8810c802342040b381b902c20592002c055017a002c482802f000a000455380a7002206e408e818505f6209c0888a630c8a28d2008c01f19960d9a002c02f001624144798005021a000400f84a1100e055407f836a800b002c4a18001001e1cd40178aa7089a2a740058905003e23cc0868dd1100e04b40aa8011013203fc09c857d06460c942398403084211543e790b70d8a00c4002853f17c62f9c13a8a730eae256c6a7400587ce1cd422684ef000a0ffc02280250332256c4df8cc919a635647a5824f0432022a012c879004a1aec10c83ef1606162c44d85be808b0ffc072824501163d145a6400589de1cd42268045004a0014072821907de2c2c08f404592b626fc6648cd31ab23d2c07040318e6a113454e88fd11ee24142e5871718822e0c178803107fe316c0e1851f09de0bb40fb819901ca08641f78c7480631cd4226803101d214fc0728be9009a35b2018c4ef05da07dc0cc80dc805f0004007844d153a002c47e80d303a212dc017817f0062254c2958d9f19e233ac390872d16d23984539853f136e13d436a8991033232ec129821d177900c601780a7096e0744069844d153a241447e88f70b961c5c5f78bf919be2ddc01882ed0a7e2f945f18d591b2e386c13a82e9144601140288088808b036c07b80f30ada04b411c864b0ead00c625b81d1089a0f644ab81990222289c0aa8cf100220b3c1f5402f896e0744069844d153a1cd46cf895312ae172c38b82ed024203a407280ec801f003c05c4023843a0ffc0558d7b04a9003e07e800e802f0db40118074801f003c00b80550061005e007800b120a005a007c0fd001e02f41d580bd076e00043fd8183001623cc09b867f02d62ab46fd80d702ca02340b089930c0618147db400f81fa02f41db8001001637ec01787cf216e1b14007806f00f612dc54b88fd11ee0744069811902460004037807b096e074403484ef09ea01146cb8e1b0ae2288c0728adc808b) (ReplayFast.packedGroup 6 0xc149800b15360cfc07d82e51046318c7248c5f1b2e00cc1f789450c9e23f43ef81ed1ab21bf40168c691aaa3d2c8078df1015221e43ab8357107d00460028001000603ec19f829300162a6c33a882318be365c0f68d590dfa00b46308a7318c639246348f4b1c36001c1aa8e150ac623cc04b84bd0b521e2c07189eb19ba0f3c5ae843b010100360cd86ba8017000c1d98dfb000a002c54a8003000e11b400683a1000204dc49c908f09290036002800100162a540018007019203ec19f846d052619d43ef881b18be31a46ac8d971aaa00b40f68355002214f42bb84eb00190046002833f00060a4c07d86750fbe206c62f8d9703460fbc0f683550916173c6ac86fd18c62bb46348f4b152a001c2508b75080614e4892808a801737ec001800b074200140008003000e032407d833f0cea208c62f8d590dfa386c6cb829305ca11b42bb81371272128424a878b211e16a405f88b9195a395c4f5400b800a000c00380c901f60cfc14986751046317c6cb81ed0916176417287df0066173c1f78719000a19d43188e1501da172a003c3b70007000400286750006002c008844f000e00ec0238a9f027e067c3ef86d3010a2f8468b863118d2318c050858d1e962bb4025820f00ea32ec1f4908c800f00040038017004e366a00bc001000a004454d86750006113c005800701920cfc4118c6114e626fc4a88017029a1f7c68b897b18d23d2c01a8c631c923bc4554804f00f200fc479845514de27bc40786bd005242ca01fc001000a1f7c06484d915522a6c02189451ada00fc8598a3710ce260c4f786590c2e00a2027c0050002000c008844f1536001c00580c9002e05343ef8d1712f619d419f882318d23d2c01a8c631c923bc462f8aa9052a10dc1078f3f07a2065c2f18f47009e23cc47e8a6f1322275465d8c3d1779013e4a28659065a0a844338d76802f0014001808500222a6c227800b0cea0cfc00b882318d2318c6308f4b15da29cc14a85c70bce26f44df886700c6012a008c0050002002c0018aa3002200ec1d1805a8023002c0018007074e0042013c3a700050046002800109b2366c87689f1015900360a58756801700140018675068a002c01d8a9501a6208c62f8c6918c631846cb8f4b1c9229cc013844f1b4626f44df8035128a218c4aa800d002204a42e5871717f2330402580790ae635b42b6809a80970014000844f0cea0772008c001000a19d41a2882318c229cc075844f137e318c5768c691e96317404280110bd2172479f8437041e2b545c58e970faa0fd44ee8c32801b001401d80d3068a2a5433a882318c639244a28c6114e6113c4de886318d23d2c01a8da318be365c6ac800d0252172c47b8009107e2c6c0f6857300322e02006c0050002218c6348f4b089e00d46318aed0cea021479f8437001a0a342e34027800a002c01d8003074e0014005800300760d1454a86751046009c0948c631c92317c70d80d3128a23cc02584651a0e205c0ea404b800a00046cd8aaf068a042a01ac0050cea01b45834027800a00040648aaf18c62bb462f8e1b01a62a541a28675010a15a42e385e7074e23cc4328d9b001a04dc8358897115a0cdc25090a4801b318c57685e700e215d400485ca801700140018a990892001c00680470c3e31a473082110016004400ec179004d0046002861f18c229cc6318aed18d23d2c33a8085086e083c1b985e901d63a12005c00508922a6430f8c691cc208447a58c5f1ab20d1433a84b708ee038465284f5003602045d981c3001500360008005000e000c2248a99068a19d412c829702f204940a2808518be31a46318d591e9639845768437041e08341088bb3038606fc0519025001700141a284b700122ec2003c3bd0007001400086750022002c01d8aa901920cfc00380351536208c62f8c6318c235645768a73000600ac2f4800d0936036c0dc816f030a00e401b804f1ada050410c804b04aa13fc282801c809f00141968035153619d465a803f10c2013c4de89bf009b260c4b386b70099013e0008aa9006a001c26c842f1d7a154c1bd889f12de39e2025c005065a0cfc33a8a9b1046318c57685e918c229cc6348d5518be356481487570faa012c026843b1e8e023a026c005153626f44df886710a2122c696404b800a0004150832d153600fc571804a806f00146308a73067e19d42238c1f0209003600280010022002c01a803b000600ac064833f0cea2a6c4118c6114e6318c5768e4918d235547a5800709b22aa44a288f311fe23e41bc837702b6013c2a980650a2a39e41ef82d5001a1d1c5dd889f069643a2001c0050002002c00880c9067e00ec33a80351536208c6308a7309b22aa400184eb0aa610bc6b089f11681000e002800b00760044064833f006a001c48287df0cea2a6c4118c631de2052c3308043006e0ad432f85bd18d2355466a8e491e96317c6cb8d592052020c1438dcf128a0cb42158d7704ae000c43381f91a2d00de00286751536208c6318aed0b1a163c70a85e9021d00d6000800709b22aa41738e7912da0b541bd40078002136c003400b8022002c01b80350226138c1d580458002024201ac0010016004402283ab154a00d2022c00500020cfc01b844d153e002c27c80110cea1f7c36983ab08ee31a481e81791e96355403e403780d2002e008801f0016))) (q (q (ReplayFast.packedGroup 6 0x240a584f9222611c41d18cd5004a3424552819f0e5e004c29f84a1008a06e401c80270806105c1eb89b913e2254451b4027800a001c00184af0e5e245c7a38b4506aa0a3c0e94013800a001c001872f088210d464b8bb3168a004c1f385c90b7e00f42c581d2802716f48258012804b000c00280070fbe06c454f800d18d2355400484f919b6318c778814b0b7a33547308af918be386c25b852b0a7e110421a8c97172a2b8c199891106fe21a43304009800600040038005002224a40d88a9f001a31845398c6315da3bc46348e6118be365c6ac8027154a3aec08680f5004a3744397844b00e226f44df897b12a2115453789f113de0f5c40784030d7a1bb40148a3f094214fc004806b0f16095c04a884b07d22142004c007000213bc07b800919862ecc4c8895b12ba20f42c6886302b1009e0018001000a001c008892903622a7c0068c691cc212dc00c801b008e32940038005096e2a7c0068c691cc2112c29f84f50422317c70d852b18c229cc6318aed1b2e3564397807101d60dcc4de8bb300121e2c049898318b5006e0018001000e24a400f801b11e2119c29283370cc601640dc401b803e0c8c11e82fb1d7e06e41b34019800a000c00381b1153e058c0c5844b02620ce4869853e8023000c0028011067e0542008c007076e001c00880170756006a00bc3bd000d00460018151002e001c00c83bd075600040084017800a001c0698aa1001a318c7248945000e001400b8aa1096e034c0068c5f1c36289c4ab852b18d239846ac8ad311fa23dc017883f0a7e10d402f88788033000c0a880030266001c1d58007076e00641de801b8002000c0b1801f039206140dc82fb053a0c8c6e88c2e8033001400180070fbe005c550872f067e208c6318e49076e31a47308d5518be386c6cb855d077a12dc06981630a56251447e88f7005e033c29f80f3086a04b40604017800e000c588400d91160012005c0030265001e02b800380060574001814f001a001c25b800b001f0004552813e800f00040028003001a057c19f800b101a05cc1458e41002e001c23b83af074613ac0074017801a002c0b98168801b001c1d78001000a0cfc33a800d153e208c6308a7318c62bb46348f4b0016001c2248017096e12942578aa5033e021400d8f8d137e179c20b8b2f0175005e002800100160cfc33a800d153e208c6308a7318c62bb46348e251e96001c224800308ee0e8c27581351252045478d82eb167a021400d8eab06223cc414a85e705a62dfc2078cc50201003600383a300160004001852f026a001c1d781151cb1002e1de80078006057400b8001001612840068007096612dc1d5903d02de0112005c003029e0014000833f0006002c0af800d000e2a7c33a8477104613ac27684f318be31746cb839d07560dd41bb837102e6041443c8bb3003211d4053804880330014000800302e639040c885dd02be20341458589207a0cfc00c81a30b02311c11e897b01610066000800302be203406d80e5001203cc0768af702c206f406a40178006053a005c003029e0014003800d07560cfc23b84ed09e60dd41bb8db1000a2a7c33a833f1046318c7788c691e96317c6ac8477089a000c755800b03323fcc030806f01ca3a445a18b59058e1ae4213400b800a0cfc00188791766005c3e887d70015005e330865f0b1e01da009c6610b7a268a006c003001a004c259814e8027000c0a78001000a00340018007153e19d419f80fb08ee208c62f8d59005a0954242888508223e32006c0050002000c09a852f022a004c00b800d094200642ae8939186e3c6c0dc82fd1a56211a00cc0050002007c00684a11ae6058400380130006005c09a852f153e113433a814f01e60cfc25b84a5095e036c0dc80ff00ba208c7c68561186e027c6318c611b560f5c5768a731092100c6a78c971c022b8c656804c801b000400280070026000c00b852f001a203449c8c4d029e0cfc7c6897b08aa2b4c0864017800214bc09a834c801b000c006814e8027000400180118a5e04d408a8814801b00140008a9f0cea0cfc4118c6114e6318c5768c5f1ab211dc0018135089a157429c8f8d006e1044442848504aa036c00480f31986019418e40079b660eac003400b801a02ca003c90b000204ac001c0050006001c01d83af000e36c4000800500261f6c3ea8003000e00ec0088173207a12d4443834500162a7c805847718be13bc27a8e1b1fb1004e00080050006001c01d801102e640f425a8887068a39040058a9f089a19d440e80c718be31a427584ef09ea13e40d78b9b1c363d2c44b852b144e0c944ab895505da2ecc5bd801700260d62008c005000e00ec0058a9f00061b4c6308a7300320e740084019800a0004003803b00162a7c3698c691cc23d2c62f8e1b1b2e11340018675068a221c25a8341144e084423b895712aa13d41e78bb319ba005c2e78040802f0014003803b00161134001867501f600c2008c0050002001c01d800b153e113433a810d1ba208f42a891068017002c002800700760ebc001400b9b66001e00183a1000e032400183b30002001400180fb067e0a4c0058a9b0cea208c62f8d9703da356437e802d18c229cc6318e4918d235541728007002200ac3ef89450c9e005c00c87570152345c4df8411109e08da00bc0050002001c008802b0cea) (ReplayFast.packedGroup 5 0x1662f8e1b1ab2002402a8011006a03ec37e801500ca095c02688870b52001c6d8888718c229cc62f8e1b1b2e00140d1806311720032004c01d00b60044004800f0026018402f8c691cc2006400d8047009d00760198011003a31a4730802518c62bb46aa8c5f1c36356462e802b1b620024009802f0a5600b401c803b047a22ac01b809d008a2ecc43c8b0919c620fc01e803f1eba01a201fc02f043a010479d403d808616444c185bf0b8e2f4c1aa803d007d0116017821b1636010612980f7009100de008802f18be386c295804318c229cc6318aed1ab200dc0208067008a122c4aa80b70b7d01160208037005e1aec43c821b1636094c07b8044803b004402f8033001f36c4023801c80130024007400380060a72002c499000900060008806800f0d74003406980023baa033c001145d01963c5800480c7000c3924047808e0012030c003034e001a02fd00b0009017600480011c81016e000800912710166001846680af00240be4055801205ca029c00902c901460018162809f0004004813e809b000481e404b801204da024c0031a5d01160018ee680871cbc00240418fb6001201fc003010d00ee2208006807310d400340378faa001201ac4b3000d00ce1d5800680630cfc002402f896e001a016c53f000d00ae27c80068053001c54f8004804f001454c800680470014550800680430edc0034011800e000c71d81b0801b001400080070d721cbc54f8a271446255c4f58cdd079e10d417a4009800605440038009075e00140018001000e00440068179004e2a7c00480fb09660cfc81e800b110e183c3ef802318be31a46ac8d971c36355412b80e300a204ec24c85a906ba178401089eb02921aa466e400d800e002400a839d001900561d78006801b0014003800901f612cc19f8027153e402c62f8d5904aa386c00684890b5200a2006c005000e0cfc00480fb004e2a7c8058c5f0966356412b8c6114e61cbc006844107d226fa006c005000e000419f80090966009c54f900b18be31845398c691cc21cbc015853f001a17ec442400d800a001c0018027153e0cfc8058c691cc20024259853f01f6317c6ac825718c229cc27a8a2b197602540068015196100ae00280070002002407d833f1b2e04ec70d8027153e10d443c8ce30052221c2d480ab13d500a60008007002224a4086903d1ba208f408d8116804f001c00480111ced00260028009067e004a004c003001204ca012c3a3000d004e00181508013000c0048150801b001c00280010e5e31845398c6315da2a7c18e400980060014003800103622a7c0068c6114e6318c5768ef118d239846aa87df0022)) (q (ReplayFast.packedGroup 1 0x740028021002e016c0258051003e000402c8003027a0bec0dc805300ae227c42b836b01e20fdc6ce4005803a004402a8013000a017c6d880471901) (ReplayFast.packedGroup 0 0x4c01880010052008c02e8055004e3b1a000c00b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  intro h24 h40 h80 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z580,(R Z3154 u121 121),Z580,Z580⟩,⟨Z1340,Z3649,Z1340,Z1340⟩,Z1911⟩,⟨⟨Z159,(R u116 Z2660 116),Z159,Z159⟩,⟨(R Z746 u16 16),Z3268,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u25 Z1454 25),Z3789,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2028⟩,⟨⟨Z270,Z2795,Z270,Z270⟩,⟨Z979,Z3343,Z979,Z979⟩,⟨Z1568,Z3893,Z1568,Z1568⟩,(R u105 Z2197 105)⟩,⟨⟨(R u24 Z365 24),Z3006,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1185,Z3498,Z1185,Z1185⟩,Z1757,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2460 u16 16) u40 40),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z628,Z3181,Z628,Z628⟩,⟨(R u89 Z1371 89),Z3677,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1943⟩,⟨⟨Z183,(R u116 Z2676 116),Z183,Z183⟩,⟨(R u80 Z810 80),Z3284,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1500,Z3827,Z1500,Z1500⟩,Z2071⟩,⟨⟨Z294,Z2818,Z294,Z294⟩,⟨(R u116 Z1035 116),Z3385,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1589,Z2233⟩,⟨⟨Z477,Z3045,Z477,Z477⟩,⟨(R u24 Z1205 24),Z3545,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1796,Z2347⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2506 113),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z677,Z3211,Z677,Z677⟩,⟨Z1407,Z3713,Z1407,Z1407⟩,(R Z1976 u118 118)⟩,⟨⟨(R u1 Z213 1),(R u113 Z2719 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z827 80),Z3306,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1522,Z3855,Z1522,Z1522⟩,(R u105 Z2106 105)⟩,⟨⟨Z314,Z2840,Z314,Z314⟩,⟨Z1078,Z3425,Z1078,Z1078⟩,(R u80 Z1635 80),Z2259⟩,⟨⟨Z518,(R u116 Z3080 116),Z518,Z518⟩,⟨(R u24 Z1221 24),Z3577,(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R Z1840 u40 40),Z2374⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z711 80),Z3247,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1431,Z3760,Z1431,Z1431⟩,(R Z2002 u40 40)⟩,⟨⟨Z251,Z2749,Z251,Z251⟩,⟨Z927,Z3323,Z927,Z927⟩,⟨Z1545,Z3871,Z1545,Z1545⟩,(R u105 Z2149 105)⟩,⟨⟨Z336,Z2965,Z336,Z336⟩,⟨Z1138,Z3452,Z1138,Z1138⟩,Z1728,(R u41 Z2283 41)⟩,⟨⟨Z555,Z3120,Z555,Z555⟩,⟨(R u25 Z1293 25),Z3613,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1874,Z2392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z587 u16 16),Z3163,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u25 Z1344 25),Z3654,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1919 u97 97)⟩,⟨⟨Z165,(R u116 Z2664 116),Z165,Z165⟩,⟨(R u80 Z755 80),Z3272,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u25 Z1466 25),Z3806,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2059⟩,⟨⟨Z281,Z2802,Z281,Z281⟩,⟨(R Z988 u81 81),Z3357,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1572,Z3901,Z1572,Z1572⟩,(R u105 Z2208 105)⟩,⟨⟨(R u80 Z384 80),Z3016,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1189,Z3506,Z1189,Z1189⟩,Z1765,Z2332⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u80 Z2468 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z638,Z3185,Z638,Z638⟩,⟨(R u89 Z1382 89),Z3683,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z1947 u40 40)⟩,⟨⟨Z187,(R u116 Z2680 116),Z187,Z187⟩,⟨(R u80 Z814 80),Z3294,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1508,Z3831,Z1508,Z1508⟩,Z2075⟩,⟨⟨Z298,Z2822,Z298,Z298⟩,⟨Z1056,Z3394,Z1056,Z1056⟩,Z1596,Z2237⟩,⟨⟨(R Z482 u9 9),(R Z3051 u121 121),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u24 Z1209 24),Z3551,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1809,Z2357⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2522,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z688,Z3226,Z688,Z688⟩,⟨Z1411,Z3719,Z1411,Z1411⟩,Z1990⟩,⟨⟨(R u65 Z226 65),(R u113 Z2726 113),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z902,Z3310,Z902,Z902⟩,⟨Z1530,Z3859,Z1530,Z1530⟩,(R u41 Z2121 41)⟩,⟨⟨Z318,(R u116 Z2872 116),Z318,Z318⟩,⟨(R Z1093 u81 81),Z3432,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u80 Z1642 80),Z2263⟩,⟨⟨Z529,(R u116 Z3087 116),Z529,Z529⟩,⟨(R u25 Z1256 25),Z3582,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R (R Z1844 u40 40) u52 52),Z2379⟩⟩,⟨⟨⟨Z147,(R u49 Z2591 49),Z147,Z147⟩,⟨Z724,Z3255,Z724,Z724⟩,⟨Z1435,Z3764,Z1435,Z1435⟩,Z2015⟩,⟨⟨Z258,Z2753,Z258,Z258⟩,⟨(R Z934 u81 81),Z3327,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1551,Z3875,Z1551,Z1551⟩,(R u105 Z2153 105)⟩,⟨⟨Z343,Z2983,Z343,Z343⟩,⟨(R (R Z1145 u88 88) u118 118),Z3458,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,(R Z1734 u33 33),(R u41 Z2293 41)⟩,⟨⟨(R Z560 u73 73),(R Z3130 u57 57),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u25 Z1298 25),Z3617,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1881,Z2399⟩⟩⟩,⟨⟨⟨⟨Z35,Z2431,Z35,Z35⟩,⟨(R u80 Z598 80),Z3167,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u25 Z1354 25),Z3661,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1929⟩,⟨⟨Z175,(R u116 Z2668 116),Z175,Z175⟩,⟨(R u80 Z760 80),Z3276,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u89 Z1479 89),Z3818,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2063⟩,⟨⟨Z286,Z2806,Z286,Z286⟩,⟨(R Z1013 u52 52),Z3366,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1581,Z3907,Z1581,Z1581⟩,(R u105 Z2212 105)⟩,⟨⟨(R u80 Z397 80),(R Z3025 u57 57),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1196 u88 88),Z3517,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1773,Z2339⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u80 Z2476 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z644 u9 9),Z3194,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1399,Z3699,Z1399,Z1399⟩,Z1957⟩,⟨⟨(R u1 Z195 1),(R u49 Z2687 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z818 80),Z3298,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1513,Z3845,Z1513,Z1513⟩,Z2081⟩,⟨⟨Z303,Z2829,Z303,Z303⟩,⟨(R Z1065 u17 17),Z3412,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1602,Z2241⟩,⟨⟨Z502,Z3062,Z502,Z502⟩,⟨(R u24 Z1213 24),Z3559,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R Z1815 u97 97),Z2365⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2532 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z693 u16 16),Z3231,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1415,Z3738,Z1415,Z1415⟩,Z1994⟩,⟨⟨(R u65 Z233 65),Z2738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z907 u17 17),Z3315,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1537,Z3863,Z1537,Z1537⟩,(R u41 Z2125 41)⟩,⟨⟨Z328,Z2946,Z328,Z328⟩,⟨(R u24 Z1109 24),Z3437,(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R u80 Z1651 80),Z2271⟩,⟨⟨(R Z533 u9 9),(R u116 Z3096 116),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u89 Z1272 89),Z3595,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u116 Z1852 116),Z2384⟩⟩,⟨⟨⟨Z151,(R u116 (R u113 Z2604 113) 116),Z151,Z151⟩,⟨Z738,Z3260,Z738,Z738⟩,⟨Z1440,Z3771,Z1440,Z1440⟩,Z2019⟩,⟨⟨Z262,Z2759,Z262,Z262⟩,⟨(R Z958 u17 17),Z3334,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1557,Z3879,Z1557,Z1557⟩,(R u41 Z2172 41)⟩,⟨⟨Z347,Z2991,Z347,Z347⟩,⟨(R u24 Z1153 24),Z3464,(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z1749,(R u105 Z2303 105)⟩,⟨⟨Z565,Z3135,Z565,Z565⟩,⟨(R u89 Z1317 89),Z3632,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1896 u33 33),Z2405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2456 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z620,Z3177,Z620,Z620⟩,⟨Z1366,Z3671,Z1366,Z1366⟩,Z1933⟩,⟨⟨Z179,(R u116 Z2672 116),Z179,Z179⟩,⟨(R u80 Z806 80),Z3280,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u89 Z1490 89),Z3823,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2067⟩,⟨⟨Z290,Z2813,Z290,Z290⟩,⟨(R u116 Z1024 116),Z3375,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1585,Z3911,Z1585,Z1585⟩,Z2229⟩,⟨⟨Z471,Z3035,Z471,Z471⟩,⟨Z1200,Z3525,Z1200,Z1200⟩,Z1783,Z2343⟩⟩,⟨⟨⟨Z88,(R u49 Z2490 49),Z88,Z88⟩,⟨(R Z669 u73 73),Z3207,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1403,Z3706,Z1403,Z1403⟩,(R Z1971 u118 118)⟩,⟨⟨(R u1 Z205 1),(R u49 Z2698 49),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u80 Z822 80),Z3302,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1517,Z3850,Z1517,Z1517⟩,(R u41 Z2090 41)⟩,⟨⟨Z307,Z2833,Z307,Z307⟩,⟨Z1071,Z3418,Z1071,Z1071⟩,Z1613,Z2255⟩,⟨⟨(R Z509 u73 73),Z3075,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u24 Z1217 24),Z3566,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z1822,Z2370⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u116 (R u113 Z2552 113) 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z699 80),Z3235,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1426,Z3752,Z1426,Z1426⟩,(R Z1998 u40 40)⟩,⟨⟨Z244,Z2745,Z244,Z244⟩,⟨Z922,Z3319,Z922,Z922⟩,⟨Z1541,Z3867,Z1541,Z1541⟩,(R u105 Z2144 105)⟩,⟨⟨Z332,Z2960,Z332,Z332⟩,⟨Z1120,Z3446,Z1120,Z1120⟩,Z1724,Z2275⟩,⟨⟨Z544,Z3108,Z544,Z544⟩,⟨Z1288,Z3602,Z1288,Z1288⟩,(R u116 Z1860 116),Z2388⟩⟩,⟨⟨⟨Z155,(R u113 Z2615 113),Z155,Z155⟩,⟨Z742,Z3264,Z742,Z742⟩,⟨Z1446,Z3778,Z1446,Z1446⟩,Z2024⟩,⟨⟨Z266,Z2791,Z266,Z266⟩,⟨Z967,Z3339,Z967,Z967⟩,⟨Z1561,Z3883,Z1561,Z1561⟩,(R u41 Z2184 41)⟩,⟨⟨Z353,(R Z2997 u121 121),Z353,Z353⟩,⟨(R u24 Z1158 24),Z3491,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1753,(R u105 Z2313 105)⟩,⟨⟨Z573,Z3145,Z573,Z573⟩,⟨(R u89 Z1321 89),Z3639,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1901,Z2414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2423,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z581,(R Z3156 u121 121),Z581,Z581⟩,⟨Z1341,Z3651,Z1341,Z1341⟩,Z1912⟩,⟨⟨Z160,(R u116 Z2661 116),Z160,Z160⟩,⟨(R Z747 u16 16),Z3269,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u25 Z1458 25),Z3792,(R u25 Z1458 25),(R u25 Z1458 25)⟩,Z2029⟩,⟨⟨Z272,Z2796,Z272,Z272⟩,⟨Z980,Z3345,Z980,Z980⟩,⟨Z1569,Z3896,Z1569,Z1569⟩,(R u105 Z2199 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3007,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1186,Z3500,Z1186,Z1186⟩,(R Z1759 u97 97),Z2326⟩⟩,⟨⟨⟨Z61,(R (R Z2461 u16 16) u40 40),Z61,Z61⟩,⟨Z632,Z3182,Z632,Z632⟩,⟨(R u89 Z1378 89),Z3679,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1944⟩,⟨⟨Z184,(R u116 Z2677 116),Z184,Z184⟩,⟨(R u80 Z811 80),Z3291,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1502,Z3828,Z1502,Z1502⟩,Z2072⟩,⟨⟨Z295,Z2819,Z295,Z295⟩,⟨(R Z1036 u88 88),Z3390,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1593,Z2234⟩,⟨⟨Z478,(R Z3046 u121 121),Z478,Z478⟩,⟨(R u24 Z1206 24),Z3546,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z1797,Z2348⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2507 113),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z679,Z3222,Z679,Z679⟩,⟨Z1408,Z3715,Z1408,Z1408⟩,Z1977⟩,⟨⟨Z218,(R u113 Z2720 113),Z218,Z218⟩,⟨(R u80 Z828 80),Z3307,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1525,Z3856,Z1525,Z1525⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z315,(R u24 Z2844 24),Z315,Z315⟩,⟨Z1082,Z3427,Z1082,Z1082⟩,Z1636,Z2260⟩,⟨⟨Z519,Z3082,Z519,Z519⟩,⟨(R u24 Z1222 24),Z3578,(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R (R Z1841 u40 40) u52 52),Z2375⟩⟩,⟨⟨⟨Z139,(R u49 Z2586 49),Z139,Z139⟩,⟨(R u80 Z712 80),Z3251,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1432,Z3761,Z1432,Z1432⟩,Z2007⟩,⟨⟨Z255,Z2750,Z255,Z255⟩,⟨Z928,Z3324,Z928,Z928⟩,⟨Z1546,Z3872,Z1546,Z1546⟩,(R u105 Z2150 105)⟩,⟨⟨Z340,(R Z2968 u57 57),Z340,Z340⟩,⟨(R Z1142 u88 88),Z3454,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z1729,(R u41 Z2287 41)⟩,⟨⟨Z556,Z3121,Z556,Z556⟩,⟨(R u25 Z1294 25),Z3614,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1875,Z2396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z588 u16 16),Z3164,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u25 Z1345 25),Z3656,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1922 u97 97)⟩,⟨⟨Z172,(R u116 Z2665 116),Z172,Z172⟩,⟨(R u80 Z757 80),Z3273,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1471,Z3808,Z1471,Z1471⟩,Z2060⟩,⟨⟨Z283,Z2803,Z283,Z283⟩,⟨Z989,Z3361,Z989,Z989⟩,⟨Z1573,Z3902,Z1573,Z1573⟩,(R u105 Z2209 105)⟩,⟨⟨(R u80 Z388 80),Z3017,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1190,Z3512,Z1190,Z1190⟩,Z1770,Z2333⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u80 Z2470 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z639 u9 9),Z3188,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1383 89),Z3684,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z1948 u40 40)⟩,⟨⟨Z189,Z2681,Z189,Z189⟩,⟨(R u80 Z815 80),Z3295,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1510,Z3832,Z1510,Z1510⟩,Z2076⟩,⟨⟨Z299,Z2823,Z299,Z299⟩,⟨Z1057,Z3395,Z1057,Z1057⟩,Z1597,Z2238⟩,⟨⟨(R Z483 u9 9),Z3052,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u24 Z1210 24),Z3553,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1810,Z2358⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2527 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z689,Z3227,Z689,Z689⟩,⟨Z1412,Z3722,Z1412,Z1412⟩,Z1991⟩,⟨⟨(R u65 Z227 65),(R Z2731 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z904 u17 17),Z3311,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1534,Z3860,Z1534,Z1534⟩,(R u41 Z2122 41)⟩,⟨⟨Z320,Z2874,Z320,Z320⟩,⟨(R Z1094 u81 81),Z3433,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u80 Z1644 80),Z2264⟩,⟨⟨Z530,(R u116 Z3092 116),Z530,Z530⟩,⟨(R u25 Z1257 25),Z3585,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u116 Z1847 116),Z2380⟩⟩,⟨⟨⟨Z148,(R Z2600 u52 52),Z148,Z148⟩,⟨Z735,Z3256,Z735,Z735⟩,⟨Z1437,Z3765,Z1437,Z1437⟩,Z2016⟩,⟨⟨Z259,Z2754,Z259,Z259⟩,⟨Z936,Z3328,Z936,Z936⟩,⟨Z1553,Z3876,Z1553,Z1553⟩,Z2169⟩,⟨⟨Z344,Z2984,Z344,Z344⟩,⟨(R (R Z1147 u88 88) u118 118),Z3460,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,(R Z1735 u33 33),(R u41 Z2294 41)⟩,⟨⟨(R Z561 u73 73),(R Z3131 u57 57),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1314,Z3618,Z1314,Z1314⟩,Z1886,Z2400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z604 80),Z3168,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u25 Z1355 25),Z3665,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1930⟩,⟨⟨Z176,(R u116 Z2669 116),Z176,Z176⟩,⟨Z776,Z3277,Z776,Z776⟩,⟨(R u89 Z1480 89),Z3820,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2064⟩,⟨⟨Z287,Z2807,Z287,Z287⟩,⟨Z1017,Z3370,Z1017,Z1017⟩,⟨Z1582,Z3908,Z1582,Z1582⟩,Z2221⟩,⟨⟨(R Z402 u88 88),Z3030,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1197 u88 88),Z3521,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1774,Z2340⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u80 Z2477 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z658,Z3200,Z658,Z658⟩,⟨Z1400,Z3701,Z1400,Z1400⟩,Z1959⟩,⟨⟨(R u1 Z199 1),(R u49 Z2692 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z819 80),Z3299,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1514,Z3847,Z1514,Z1514⟩,Z2082⟩,⟨⟨Z304,Z2830,Z304,Z304⟩,⟨(R Z1067 u17 17),Z3413,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1606,Z2242⟩,⟨⟨(R Z506 u73 73),Z3068,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u24 Z1214 24),Z3560,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R Z1817 u97 97),Z2366⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2548 u52 52),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z694 u16 16),Z3232,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1416,Z3739,Z1416,Z1416⟩,Z1995⟩,⟨⟨(R u65 Z237 65),Z2742,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z908 u17 17),Z3316,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1538,Z3864,Z1538,Z1538⟩,(R u41 Z2126 41)⟩,⟨⟨Z329,Z2957,Z329,Z329⟩,⟨(R u24 Z1110 24),Z3439,(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R Z1654 u88 88),Z2272⟩,⟨⟨(R Z536 u9 9),Z3101,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1273 89),Z3596,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1853,Z2385⟩⟩,⟨⟨⟨Z152,(R u116 (R u113 Z2605 113) 116),Z152,Z152⟩,⟨Z739,Z3261,Z739,Z739⟩,⟨Z1443,Z3773,Z1443,Z1443⟩,Z2020⟩,⟨⟨Z263,Z2787,Z263,Z263⟩,⟨(R Z959 u17 17),Z3335,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1558,Z3880,Z1558,Z1558⟩,(R u41 Z2173 41)⟩,⟨⟨Z348,Z2992,Z348,Z348⟩,⟨(R u24 Z1155 24),Z3465,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z1750,(R u105 Z2307 105)⟩,⟨⟨Z567,Z3139,Z567,Z567⟩,⟨(R u89 Z1318 89),Z3633,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1897 u33 33),Z2410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z2457 u16 16) u40 40),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z621,Z3178,Z621,Z621⟩,⟨(R u89 Z1368 89),Z3672,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1934⟩,⟨⟨Z180,(R u116 Z2673 116),Z180,Z180⟩,⟨(R u80 Z807 80),Z3281,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u89 Z1491 89),Z3824,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2068⟩,⟨⟨Z291,Z2815,Z291,Z291⟩,⟨(R u116 Z1025 116),Z3376,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1586,Z3914,Z1586,Z1586⟩,Z2230⟩,⟨⟨Z472,Z3042,Z472,Z472⟩,⟨(R u24 Z1202 24),Z3528,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1784,Z2344⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2491 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z670 u73 73),(R Z3208 u118 118),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1404,Z3708,Z1404,Z1404⟩,(R Z1973 u118 118)⟩,⟨⟨(R u1 Z207 1),(R u49 Z2700 49),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z823 80),Z3303,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1519,Z3852,Z1519,Z1519⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z308,Z2834,Z308,Z308⟩,⟨Z1072,Z3420,Z1072,Z1072⟩,(R u24 Z1617 24),Z2256⟩,⟨⟨(R Z510 u73 73),(R Z3076 u52 52),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u24 Z1218 24),Z3569,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z1827,Z2371⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u113 Z2556 113),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z708 80),Z3236,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1427,Z3756,Z1427,Z1427⟩,(R Z1999 u40 40)⟩,⟨⟨Z247,Z2746,Z247,Z247⟩,⟨Z923,Z3320,Z923,Z923⟩,⟨Z1542,Z3868,Z1542,Z1542⟩,(R u105 Z2145 105)⟩,⟨⟨Z333,Z2961,Z333,Z333⟩,⟨Z1126,Z3447,Z1126,Z1126⟩,Z1725,Z2276⟩,⟨⟨Z545,Z3109,Z545,Z545⟩,⟨(R u25 Z1289 25),Z3603,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1866,Z2389⟩⟩,⟨⟨⟨Z156,(R u113 Z2616 113),Z156,Z156⟩,⟨Z743,Z3265,Z743,Z743⟩,⟨Z1447,Z3782,Z1447,Z1447⟩,Z2025⟩,⟨⟨Z267,Z2792,Z267,Z267⟩,⟨Z968,Z3340,Z968,Z968⟩,⟨Z1562,Z3884,Z1562,Z1562⟩,(R u41 Z2185 41)⟩,⟨⟨Z354,Z2999,Z354,Z354⟩,⟨Z1163,Z3493,Z1163,Z1163⟩,Z1754,(R u105 Z2314 105)⟩,⟨⟨Z574,Z3146,Z574,Z574⟩,⟨(R u89 Z1322 89),Z3641,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1905,Z2416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2424,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z585,(R Z3157 u121 121),Z585,Z585⟩,⟨(R u25 Z1342 25),Z3652,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1913⟩,⟨⟨Z161,(R u116 Z2662 116),Z161,Z161⟩,⟨(R Z748 u16 16),Z3270,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u25 Z1459 25),Z3801,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2057⟩,⟨⟨Z276,Z2797,Z276,Z276⟩,⟨Z981,Z3351,Z981,Z981⟩,⟨Z1570,Z3897,Z1570,Z1570⟩,(R u105 Z2200 105)⟩,⟨⟨(R u80 Z381 80),Z3008,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1187,Z3503,Z1187,Z1187⟩,(R Z1762 u97 97),Z2329⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z633,Z3183,Z633,Z633⟩,⟨(R u89 Z1379 89),Z3680,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z1945 u40 40)⟩,⟨⟨Z185,(R u116 Z2678 116),Z185,Z185⟩,⟨(R u80 Z812 80),Z3292,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1503,Z3829,Z1503,Z1503⟩,Z2073⟩,⟨⟨Z296,Z2820,Z296,Z296⟩,⟨Z1042,Z3392,Z1042,Z1042⟩,Z1594,Z2235⟩,⟨⟨(R Z480 u9 9),(R Z3047 u121 121),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u24 Z1207 24),Z3547,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1798,Z2349⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2511 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z680,Z3223,Z680,Z680⟩,⟨Z1409,Z3716,Z1409,Z1409⟩,Z1988⟩,⟨⟨(R u65 Z221 65),(R u113 Z2724 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z883,Z3308,Z883,Z883⟩,⟨Z1528,Z3857,Z1528,Z1528⟩,Z2117⟩,⟨⟨Z316,(R (R Z2861 u40 40) u52 52),Z316,Z316⟩,⟨Z1083,Z3428,Z1083,Z1083⟩,(R u80 Z1638 80),Z2261⟩,⟨⟨Z520,(R u116 Z3083 116),Z520,Z520⟩,⟨(R u24 Z1223 24),Z3579,(R u24 Z1223 24),(R u24 Z1223 24)⟩,(R Z1842 u52 52),Z2377⟩⟩,⟨⟨⟨Z141,(R u49 Z2587 49),Z141,Z141⟩,⟨(R u80 Z713 80),Z3253,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1433,Z3762,Z1433,Z1433⟩,Z2009⟩,⟨⟨Z256,Z2751,Z256,Z256⟩,⟨(R Z931 u81 81),Z3325,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1547,Z3873,Z1547,Z1547⟩,(R u105 Z2151 105)⟩,⟨⟨Z341,(R Z2970 u57 57),Z341,Z341⟩,⟨(R (R Z1143 u88 88) u118 118),Z3455,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,Z1730,(R u41 Z2288 41)⟩,⟨⟨Z558,Z3125,Z558,Z558⟩,⟨(R u25 Z1295 25),Z3615,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1879,Z2397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z590 u16 16),Z3165,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u25 Z1352 25),Z3658,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1923 u97 97)⟩,⟨⟨Z173,(R u116 Z2666 116),Z173,Z173⟩,⟨(R u80 Z758 80),Z3274,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u89 Z1474 89),Z3813,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2061⟩,⟨⟨Z284,Z2804,Z284,Z284⟩,⟨(R u24 Z995 24),Z3363,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1575,Z3903,Z1575,Z1575⟩,(R u105 Z2210 105)⟩,⟨⟨(R u80 Z390 80),Z3018,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1191,Z3514,Z1191,Z1191⟩,Z1771,Z2337⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u80 Z2471 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z640 u9 9),Z3190,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1392,Z3686,Z1392,Z1392⟩,(R Z1950 u40 40)⟩,⟨⟨Z191,(R u49 Z2682 49),Z191,Z191⟩,⟨(R u80 Z816 80),Z3296,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1511,Z3842,Z1511,Z1511⟩,Z2077⟩,⟨⟨Z300,Z2827,Z300,Z300⟩,⟨(R Z1063 u17 17),Z3397,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1598,Z2239⟩,⟨⟨(R Z484 u9 9),Z3055,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u24 Z1211 24),Z3555,(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R Z1812 u97 97),Z2363⟩⟩,⟨⟨⟨Z113,(R u49 Z2528 49),Z113,Z113⟩,⟨Z690,Z3228,Z690,Z690⟩,⟨Z1413,Z3733,Z1413,Z1413⟩,Z1992⟩,⟨⟨(R u65 Z231 65),Z2736,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z905 u17 17),Z3312,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1535,Z3861,Z1535,Z1535⟩,(R u41 Z2123 41)⟩,⟨⟨Z323,(R u116 Z2883 116),Z323,Z323⟩,⟨Z1095,Z3434,Z1095,Z1095⟩,Z1645,Z2265⟩,⟨⟨Z531,(R u116 Z3093 116),Z531,Z531⟩,⟨(R u25 Z1261 25),Z3589,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1848,Z2381⟩⟩,⟨⟨⟨Z149,(R u116 (R u113 Z2602 113) 116),Z149,Z149⟩,⟨Z736,Z3258,Z736,Z736⟩,⟨Z1438,Z3767,Z1438,Z1438⟩,Z2017⟩,⟨⟨Z260,Z2756,Z260,Z260⟩,⟨Z956,Z3331,Z956,Z956⟩,⟨Z1555,Z3877,Z1555,Z1555⟩,Z2170⟩,⟨⟨Z345,Z2985,Z345,Z345⟩,⟨Z1148,Z3462,Z1148,Z1148⟩,(R Z1736 u33 33),(R u41 Z2295 41)⟩,⟨⟨(R Z562 u73 73),Z3133,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1315 89),Z3619,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1891,Z2401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2433,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z615,Z3175,Z615,Z615⟩,⟨(R u25 Z1356 25),Z3668,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z1931⟩,⟨⟨Z177,(R u116 Z2670 116),Z177,Z177⟩,⟨(R u80 Z804 80),Z3278,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u89 Z1484 89),Z3821,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2065⟩,⟨⟨Z288,Z2809,Z288,Z288⟩,⟨Z1018,Z3372,Z1018,Z1018⟩,⟨Z1583,Z3909,Z1583,Z1583⟩,Z2223⟩,⟨⟨Z459,Z3031,Z459,Z459⟩,⟨(R Z1198 u88 88),Z3522,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1775,Z2341⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u80 Z2479 80),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z666 u73 73),(R Z3205 u118 118),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1401,Z3703,Z1401,Z1401⟩,Z1965⟩,⟨⟨(R u1 Z200 1),(R u49 Z2693 49),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z820 80),Z3300,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1515,Z3848,Z1515,Z1515⟩,(R u41 Z2085 41)⟩,⟨⟨Z305,Z2831,Z305,Z305⟩,⟨(R Z1068 u17 17),Z3415,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R u24 Z1608 24),Z2243⟩,⟨⟨(R Z507 u73 73),(R Z3073 u52 52),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u24 Z1215 24),Z3561,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z1818,Z2367⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u116 (R u113 Z2550 113) 116),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z695 u16 16),Z3233,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1418,Z3741,Z1418,Z1418⟩,Z1996⟩,⟨⟨(R u65 Z238 65),Z2743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z920,Z3317,Z920,Z920⟩,⟨Z1539,Z3865,Z1539,Z1539⟩,(R u41 Z2127 41)⟩,⟨⟨Z330,Z2958,Z330,Z330⟩,⟨(R u24 Z1111 24),Z3441,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1712,Z2273⟩,⟨⟨(R Z538 u9 9),Z3105,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u89 Z1277 89),Z3598,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R u116 Z1854 116),Z2386⟩⟩,⟨⟨⟨Z153,(R u113 Z2613 113),Z153,Z153⟩,⟨Z740,Z3262,Z740,Z740⟩,⟨Z1444,Z3774,Z1444,Z1444⟩,Z2021⟩,⟨⟨Z264,Z2789,Z264,Z264⟩,⟨(R Z960 u17 17),Z3337,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1559,Z3881,Z1559,Z1559⟩,(R u41 Z2174 41)⟩,⟨⟨Z350,(R Z2993 u121 121),Z350,Z350⟩,⟨(R u24 Z1156 24),Z3467,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1751,(R u105 Z2308 105)⟩,⟨⟨Z568,Z3140,Z568,Z568⟩,⟨(R u89 Z1319 89),Z3635,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1899,Z2411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z2458 u16 16),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z622,Z3179,Z622,Z622⟩,⟨(R u89 Z1369 89),Z3674,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1941⟩,⟨⟨Z181,(R u116 Z2674 116),Z181,Z181⟩,⟨(R u80 Z808 80),Z3282,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u89 Z1492 89),Z3825,(R u89 Z1492 89),(R u89 Z1492 89)⟩,Z2069⟩,⟨⟨Z292,Z2816,Z292,Z292⟩,⟨(R u116 Z1030 116),Z3378,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1587,Z3915,Z1587,Z1587⟩,Z2231⟩,⟨⟨Z475,Z3043,Z475,Z475⟩,⟨(R u24 Z1203 24),Z3536,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z1789 u33 33),Z2345⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2495 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z671,(R Z3209 u118 118),Z671,Z671⟩,⟨Z1405,Z3710,Z1405,Z1405⟩,(R Z1974 u118 118)⟩,⟨⟨(R u1 Z211 1),Z2705,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z825 80),Z3304,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1520,Z3853,Z1520,Z1520⟩,(R u105 Z2101 105)⟩,⟨⟨Z309,Z2835,Z309,Z309⟩,⟨Z1076,Z3422,Z1076,Z1076⟩,(R u24 Z1624 24),Z2257⟩,⟨⟨Z512,(R Z3077 u52 52),Z512,Z512⟩,⟨(R u24 Z1219 24),Z3570,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z1833,Z2372⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2557 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z709 80),Z3239,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1428,Z3758,Z1428,Z1428⟩,(R Z2000 u40 40)⟩,⟨⟨Z249,Z2747,Z249,Z249⟩,⟨Z924,Z3321,Z924,Z924⟩,⟨Z1543,Z3869,Z1543,Z1543⟩,(R u105 Z2146 105)⟩,⟨⟨Z334,Z2962,Z334,Z334⟩,⟨Z1127,Z3449,Z1127,Z1127⟩,Z1726,(R u41 Z2281 41)⟩,⟨⟨Z546,Z3115,Z546,Z546⟩,⟨(R u25 Z1291 25),Z3608,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1871,Z2390⟩⟩,⟨⟨⟨Z157,(R u113 Z2617 113),Z157,Z157⟩,⟨Z744,Z3266,Z744,Z744⟩,⟨(R u25 Z1452 25),Z3784,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2026⟩,⟨⟨Z268,Z2793,Z268,Z268⟩,⟨Z969,Z3341,Z969,Z969⟩,⟨Z1563,Z3885,Z1563,Z1563⟩,(R u41 Z2186 41)⟩,⟨⟨(R u24 Z356 24),Z3004,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1164,Z3495,Z1164,Z1164⟩,Z1755,(R u105 Z2319 105)⟩,⟨⟨Z575,Z3147,Z575,Z575⟩,⟨(R u89 Z1323 89),Z3644,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1906,Z2417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2425,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z586 u16 16),Z3158,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u25 Z1343 25),Z3653,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1917⟩,⟨⟨Z162,(R u116 Z2663 116),Z162,Z162⟩,⟨(R Z749 u16 16),Z3271,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u25 Z1460 25),Z3803,(R u25 Z1460 25),(R u25 Z1460 25)⟩,Z2058⟩,⟨⟨Z277,Z2801,Z277,Z277⟩,⟨(R Z986 u81 81),Z3352,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1571,Z3898,Z1571,Z1571⟩,(R u105 Z2207 105)⟩,⟨⟨Z383,Z3009,Z383,Z383⟩,⟨Z1188,Z3505,Z1188,Z1188⟩,(R Z1763 u97 97),Z2331⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u80 Z2465 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z634,Z3184,Z634,Z634⟩,⟨(R u89 Z1380 89),Z3682,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1946 u40 40)⟩,⟨⟨Z186,(R u116 Z2679 116),Z186,Z186⟩,⟨(R u80 Z813 80),Z3293,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1504,Z3830,Z1504,Z1504⟩,Z2074⟩,⟨⟨Z297,Z2821,Z297,Z297⟩,⟨Z1051,Z3393,Z1051,Z1051⟩,Z1595,Z2236⟩,⟨⟨(R Z481 u9 9),(R Z3049 u121 121),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u24 Z1208 24),Z3548,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1800,Z2351⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z681,Z3224,Z681,Z681⟩,⟨Z1410,Z3718,Z1410,Z1410⟩,Z1989⟩,⟨⟨(R u65 Z225 65),(R u113 Z2725 113),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z895,Z3309,Z895,Z895⟩,⟨Z1529,Z3858,Z1529,Z1529⟩,(R u41 Z2119 41)⟩,⟨⟨Z317,(R u116 Z2871 116),Z317,Z317⟩,⟨Z1084,Z3430,Z1084,Z1084⟩,Z1639,Z2262⟩,⟨⟨Z521,(R u116 Z3086 116),Z521,Z521⟩,⟨(R u24 Z1224 24),Z3581,(R u24 Z1224 24),(R u24 Z1224 24)⟩,(R (R Z1843 u40 40) u52 52),Z2378⟩⟩,⟨⟨⟨Z146,(R u49 Z2589 49),Z146,Z146⟩,⟨Z722,Z3254,Z722,Z722⟩,⟨Z1434,Z3763,Z1434,Z1434⟩,Z2012⟩,⟨⟨Z257,Z2752,Z257,Z257⟩,⟨(R Z933 u81 81),Z3326,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1549,Z3874,Z1549,Z1549⟩,(R u105 Z2152 105)⟩,⟨⟨Z342,(R Z2971 u57 57),Z342,Z342⟩,⟨(R (R Z1144 u88 88) u118 118),Z3456,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1731,(R u41 Z2289 41)⟩,⟨⟨(R Z559 u73 73),(R Z3126 u57 57),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u25 Z1296 25),Z3616,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1880,Z2398⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2430,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z591 u16 16),Z3166,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u25 Z1353 25),Z3660,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1924⟩,⟨⟨Z174,(R u116 Z2667 116),Z174,Z174⟩,⟨(R u80 Z759 80),Z3275,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u89 Z1478 89),Z3817,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2062⟩,⟨⟨Z285,Z2805,Z285,Z285⟩,⟨(R u24 Z1006 24),Z3365,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1579,Z3904,Z1579,Z1579⟩,(R u105 Z2211 105)⟩,⟨⟨(R u80 Z394 80),(R Z3023 u57 57),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1195 u88 88),Z3515,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1772,Z2338⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u80 Z2474 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z643 u9 9),Z3191,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1394,Z3697,Z1394,Z1394⟩,Z1955⟩,⟨⟨Z194,(R u49 Z2686 49),Z194,Z194⟩,⟨(R u80 Z817 80),Z3297,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1512,Z3843,Z1512,Z1512⟩,Z2078⟩,⟨⟨Z302,Z2828,Z302,Z302⟩,⟨(R Z1064 u17 17),Z3399,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1599,Z2240⟩,⟨⟨Z499,Z3056,Z499,Z499⟩,⟨(R u24 Z1212 24),Z3557,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R Z1814 u97 97),Z2364⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2530 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z692 u16 16),Z3229,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1414,Z3735,Z1414,Z1414⟩,Z1993⟩,⟨⟨(R u65 Z232 65),Z2737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z906 u17 17),Z3313,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1536,Z3862,Z1536,Z1536⟩,(R u41 Z2124 41)⟩,⟨⟨Z326,(R (R Z2890 u88 88) u118 118),Z326,Z326⟩,⟨(R u24 Z1108 24),Z3436,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u80 Z1648 80),Z2270⟩,⟨⟨Z532,(R u116 Z3095 116),Z532,Z532⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3591,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R u116 Z1850 116),Z2382⟩⟩,⟨⟨⟨Z150,(R u116 (R u113 Z2603 113) 116),Z150,Z150⟩,⟨Z737,Z3259,Z737,Z737⟩,⟨Z1439,Z3769,Z1439,Z1439⟩,Z2018⟩,⟨⟨Z261,Z2757,Z261,Z261⟩,⟨(R Z957 u17 17),Z3333,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1556,Z3878,Z1556,Z1556⟩,(R u41 Z2171 41)⟩,⟨⟨Z346,Z2990,Z346,Z346⟩,⟨(R u24 Z1152 24),Z3463,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z1737 u33 33),Z2300⟩,⟨⟨(R Z564 u73 73),Z3134,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1316 89),Z3620,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1894 u33 33),Z2402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2435,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z618,Z3176,Z618,Z618⟩,⟨(R u25 Z1357 25),Z3670,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1932⟩,⟨⟨Z178,(R u116 Z2671 116),Z178,Z178⟩,⟨(R u80 Z805 80),Z3279,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u89 Z1486 89),Z3822,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2066⟩,⟨⟨Z289,Z2810,Z289,Z289⟩,⟨(R u116 Z1019 116),Z3373,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1584,Z3910,Z1584,Z1584⟩,Z2228⟩,⟨⟨Z470,Z3032,Z470,Z470⟩,⟨(R Z1199 u88 88),Z3524,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1782,Z2342⟩⟩,⟨⟨⟨Z87,Z2482,Z87,Z87⟩,⟨(R Z667 u73 73),(R Z3206 u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1402,Z3704,Z1402,Z1402⟩,Z1968⟩,⟨⟨(R u1 Z201 1),(R u49 Z2694 49),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z821 80),Z3301,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1516,Z3849,Z1516,Z1516⟩,(R u41 Z2086 41)⟩,⟨⟨Z306,Z2832,Z306,Z306⟩,⟨Z1070,Z3417,Z1070,Z1070⟩,(R u24 Z1611 24),Z2254⟩,⟨⟨(R Z508 u73 73),(R Z3074 u52 52),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u24 Z1216 24),Z3564,(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z1820,Z2369⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u116 (R u113 Z2551 113) 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z697 u16 16),Z3234,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1425,Z3742,Z1425,Z1425⟩,Z1997⟩,⟨⟨(R u65 Z239 65),Z2744,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z921,Z3318,Z921,Z921⟩,⟨Z1540,Z3866,Z1540,Z1540⟩,Z2143⟩,⟨⟨Z331,Z2959,Z331,Z331⟩,⟨Z1114,Z3445,Z1114,Z1114⟩,Z1723,Z2274⟩,⟨⟨Z543,Z3107,Z543,Z543⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3601,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R u116 Z1858 116),Z2387⟩⟩,⟨⟨⟨Z154,(R u113 Z2614 113),Z154,Z154⟩,⟨Z741,Z3263,Z741,Z741⟩,⟨Z1445,Z3776,Z1445,Z1445⟩,Z2022⟩,⟨⟨Z265,Z2790,Z265,Z265⟩,⟨(R Z962 u17 17),Z3338,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1560,Z3882,Z1560,Z1560⟩,(R u41 Z2183 41)⟩,⟨⟨Z352,(R Z2996 u121 121),Z352,Z352⟩,⟨(R u24 Z1157 24),Z3488,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1752,(R u105 Z2309 105)⟩,⟨⟨Z569,Z3141,Z569,Z569⟩,⟨(R u89 Z1320 89),Z3637,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1900,Z2413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z2459 u16 16) u40 40),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z627,Z3180,Z627,Z627⟩,⟨(R u89 Z1370 89),Z3675,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1942⟩,⟨⟨Z182,(R u116 Z2675 116),Z182,Z182⟩,⟨(R u80 Z809 80),Z3283,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1497,Z3826,Z1497,Z1497⟩,Z2070⟩,⟨⟨Z293,Z2817,Z293,Z293⟩,⟨(R u116 Z1031 116),Z3384,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1588,Z3916,Z1588,Z1588⟩,Z2232⟩,⟨⟨Z476,Z3044,Z476,Z476⟩,⟨(R u24 Z1204 24),Z3543,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R Z1791 u33 33),Z2346⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z676,(R Z3210 u118 118),Z676,Z676⟩,⟨Z1406,Z3712,Z1406,Z1406⟩,(R Z1975 u118 118)⟩,⟨⟨(R u1 Z212 1),(R u113 Z2718 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z826 80),Z3305,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1521,Z3854,Z1521,Z1521⟩,(R u105 Z2102 105)⟩,⟨⟨Z310,Z2839,Z310,Z310⟩,⟨Z1077,Z3424,Z1077,Z1077⟩,(R Z1629 u16 16),Z2258⟩,⟨⟨Z517,(R Z3078 u52 52),Z517,Z517⟩,⟨(R u24 Z1220 24),Z3575,(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R (R Z1839 u40 40) u52 52),Z2373⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2558 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z710 80),Z3245,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1429,Z3759,Z1429,Z1429⟩,(R Z2001 u40 40)⟩,⟨⟨Z250,Z2748,Z250,Z250⟩,⟨Z926,Z3322,Z926,Z926⟩,⟨Z1544,Z3870,Z1544,Z1544⟩,(R u105 Z2148 105)⟩,⟨⟨Z335,Z2963,Z335,Z335⟩,⟨Z1129,Z3451,Z1129,Z1129⟩,Z1727,(R u41 Z2282 41)⟩,⟨⟨Z548,Z3119,Z548,Z548⟩,⟨(R u25 Z1292 25),Z3612,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1873,Z2391⟩⟩,⟨⟨⟨Z158,(R u116 Z2659 116),Z158,Z158⟩,⟨(R Z745 u16 16),Z3267,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u25 Z1453 25),Z3787,(R u25 Z1453 25),(R u25 Z1453 25)⟩,Z2027⟩,⟨⟨Z269,Z2794,Z269,Z269⟩,⟨Z970,Z3342,Z970,Z970⟩,⟨Z1567,Z3886,Z1567,Z1567⟩,Z2195⟩,⟨⟨(R u24 Z359 24),Z3005,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1174,Z3496,Z1174,Z1174⟩,Z1756,(R u105 Z2320 105)⟩,⟨⟨Z579,(R Z3152 u121 121),Z579,Z579⟩,⟨(R u89 Z1324 89),Z3647,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1907,Z2418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
