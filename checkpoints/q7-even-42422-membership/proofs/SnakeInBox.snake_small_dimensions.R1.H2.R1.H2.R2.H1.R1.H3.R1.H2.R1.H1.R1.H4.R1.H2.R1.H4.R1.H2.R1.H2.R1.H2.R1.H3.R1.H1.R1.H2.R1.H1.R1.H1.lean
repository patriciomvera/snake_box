import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140202699579551) (lf 57349) (lf 57349)) (node (lf 118209782210711) (lf 68727732019261) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 3408207) (lf 1482805) (lf 1482805)) (lf 42336231399437)) (node (node (lf 40134925950981) (lf 16175128777) (lf 40134925950981) (lf 40134925950981)) (node (lf 51129237020685) (lf 70926084087873) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297241) (lf 3309941) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353743)) (node (node (lf 24740957888517) (lf 69826572574799) (lf 24740957888517) (lf 24740957888517)) (node (lf 1026919682631049348) (lf 3408145) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705567) (lf 9076798002144061472918)) (node (node (lf 113811198697607) (lf 66528440279127) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538124849165) (lf 3309873) (lf 33538124849165) (lf 33538124849165)) (lf 47834058006599) (lf 53332555767885))) (node (node (node (lf 4630683653) (lf 123710025179345) (lf 4630683653) (lf 4630683653)) (node (lf 10330573011789929414664) (lf 139105000128732) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098979476296204436) (lf 3539287) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 121510062301381)) (node (node (lf 110511187370117) (lf 1117024664420122792) (lf 110511187370117) (lf 110511187370117)) (node (lf 120956816359564) (lf 141304224555201) (lf 120956816359564) (lf 120956816359564)) (node (lf 1531963) (lf 3162491) (lf 1531963) (lf 1531963)) (lf 712789)) (node (node (lf 112709673787525) (lf 140203907735783) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 3326231) (lf 127005875364007) (lf 127005875364007)) (lf 105015911243935) (lf 66526426767385)) (node (node (lf 114358941237388) (lf 1144050110474928310) (lf 114358941237388) (lf 114358941237388)) (node (lf 61026049810447) (lf 3178809) (lf 61026049810447) (lf 61026049810447)) (lf 1035945575865450695) (lf 123709890928845))) (node (node (node (lf 2617319431) (lf 1892581) (lf 2617319431) (lf 2617319431)) (node (lf 972878684850651272) (lf 141304358887647) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16577405111) (lf 3195235) (lf 16577405111) (lf 16577405111)) (lf 52232104501263)) (node (node (lf 5033271307) (lf 16846282987) (lf 5033271307) (lf 5033271307)) (node (lf 87421577519247) (lf 3260675) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998013082) (lf 3383707) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 102762974726248130400518164)) (node (node (lf 25839664226315) (lf 7584211053) (lf 25839664226315) (lf 25839664226315)) (node (lf 11342749833) (lf 3522845) (lf 11342749833) (lf 11342749833)) (lf 8657575993) (lf 9150593986187843240136)) (node (node (lf 86321931657349) (lf 16712114361) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959233624260750) (lf 3408193) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 13490512009) (lf 1826911))) (node (node (node (lf 11208417415) (lf 7986864231) (lf 11208417415) (lf 11208417415)) (node (lf 120407194837147) (lf 70927023841345) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542169) (lf 3162479) (lf 35737953542169) (lf 35737953542169)) (lf 131406606491847)) (node (node (lf 13624369291) (lf 68727060930637) (lf 13624369291) (lf 13624369291)) (node (lf 55528894308389) (lf 3408135) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570745373) (lf 1687630) (lf 68723570745373) (lf 68723570745373)) (lf 5973401623)) (node (node (lf 81605370723237347941498886) (lf 13724936103172250566708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816082665643) (lf 3326247) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128261) (lf 16846135515)) (node (node (lf 47830433718279) (lf 140204713140443) (lf 47830433718279) (lf 47830433718279)) (node (lf 7583670289) (lf 3375433) (lf 7583670289) (lf 7583670289)) (lf 12175328519692063694858) (lf 69825364353055)))) (node (node (node (node (lf 1106053) (lf 9371954918371161194654) (lf 1106053) (lf 1106053)) (node (lf 1253401) (lf 68727329235005) (lf 1253401) (lf 1253401)) (node (lf 4094074917) (lf 3539279) (lf 4094074917) (lf 4094074917)) (lf 59929625468997)) (node (node (lf 40134926082057) (lf 15503794345) (lf 40134926082057) (lf 40134926082057)) (node (lf 10478164998020038606868) (lf 141304359002305) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101716973658265) (lf 3228023) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145)) (node (node (lf 80999653353768227677749252) (lf 69826438324271) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 3522833) (lf 56628540203047) (lf 56628540203047)) (lf 69823216607263) (lf 66526426882121)) (node (node (lf 7600842271574514024582) (lf 69826975162423) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 95119165653132) (lf 3227955) (lf 95119165653132) (lf 95119165653132)) (lf 47833655336967) (lf 53332555702301))) (node (node (node (lf 11074084997) (lf 141302345474257) (lf 11074084997) (lf 11074084997)) (node (lf 10330573028832560971784) (lf 69827243728991) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655831) (lf 3490139) (lf 3825655831) (lf 3825655831)) (lf 936861435992506508)) (node (node (lf 110512261177481) (lf 1117024664285675688) (lf 110512261177481) (lf 110512261177481)) (node (lf 34636696870927) (lf 141303419248833) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341803) (lf 3244411) (lf 4228341803) (lf 4228341803)) (lf 1761493)) (node (node (lf 95118293049477) (lf 140203907735727) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 3473689) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 136903762043081)) (node (node (lf 15944596496389) (lf 70926621122617) (lf 15944596496389) (lf 15944596496389)) (node (lf 96218744414351) (lf 3359035) (lf 96218744414351) (lf 96218744414351)) (lf 48933166964805) (lf 123709890863261))) (node (node (node (lf 4764852231) (lf 1876069) (lf 4764852231) (lf 4764852231)) (node (lf 50029859676187) (lf 140204578693311) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282290327) (lf 3342691) (lf 12282290327) (lf 12282290327)) (lf 12322848423038629232654)) (node (node (lf 2885902347) (lf 16846250155) (lf 2885902347) (lf 2885902347)) (node (lf 122608365592731) (lf 3326211) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064438813) (lf 3506559) (lf 33539064438813) (lf 33539064438813)) (lf 14564368533)) (node (node (lf 43431850270727) (lf 141303419363537) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438747504683) (lf 3473695) (lf 32438747504683) (lf 32438747504683)) (lf 140750441922744) (lf 1794139)) (node (node (lf 117108257235077) (lf 2056315) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583686701) (lf 3522881) (lf 7583686701) (lf 7583686701)) (lf 119311039013001) (lf 53332690001999))) (node (node (node (lf 1122313) (lf 13208400242012120989734) (lf 1122313) (lf 1122313)) (node (lf 102815008776331) (lf 70927023743073) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279119897) (lf 3309935) (lf 66524279119897) (lf 66524279119897)) (lf 8191291231262545068174)) (node (node (lf 15944059559947) (lf 68726792429613) (lf 15944059559947) (lf 15944059559947)) (node (lf 10773348923201055662084) (lf 3358987) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1564735) (lf 2064508) (lf 1564735) (lf 1564735)) (lf 7986667543)) (node (node (lf 113809185431691) (lf 139104933028053) (lf 113809185431691) (lf 113809185431691)) (node (lf 129205167038635) (lf 3260715) (lf 129205167038635) (lf 129205167038635)) (lf 11953940565911115702276) (lf 14967070875)) (node (node (lf 47832447049751) (lf 139105067032763) (lf 47832447049751) (lf 47832447049751)) (node (lf 7583834129) (lf 3539273) (lf 7583834129) (lf 7583834129)) (lf 129207314784459) (lf 123710025195679)))) (node (node (node (node (lf 1089541) (lf 1843297) (lf 1089541) (lf 1089541)) (node (lf 31337759301641) (lf 114852675792889672658288700) (lf 31337759301641) (lf 31337759301641)) (node (lf 7852171285) (lf 3277139) (lf 7852171285) (lf 7852171285)) (lf 12249052438445024641036)) (node (node (lf 110510650499207) (lf 16711983305) (lf 110510650499207) (lf 110510650499207)) (node (lf 86322065875085) (lf 141304358904033) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184553) (lf 3342711) (lf 136902151184553) (lf 136902151184553)) (lf 132505178579089)) (node (node (lf 86321394720907) (lf 61029808201775) (lf 86321394720907) (lf 86321394720907)) (node (lf 10847144907794660253702) (lf 3277077) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 106115691405471) (lf 66526963769429)) (node (node (lf 1140957193) (lf 140204444672231) (lf 1140957193) (lf 1140957193)) (node (lf 11611177100) (lf 3391797) (lf 11611177100) (lf 11611177100)) (lf 12027736550504451858438) (lf 68725718556701))) (node (node (node (lf 13221601413) (lf 1153045214564942040) (lf 13221601413) (lf 13221601413)) (node (lf 101715094462601) (lf 69826975227999) (lf 101715094462601) (lf 101715094462601)) (node (lf 7986470967) (lf 3375457) (lf 7986470967) (lf 7986470967)) (lf 1695823)) (node (node (lf 7379454313395251101828) (lf 7315742795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 52228882882575) (lf 9482770504547611443392) (lf 52228882882575) (lf 52228882882575)) (node (lf 8254873627) (lf 3375485) (lf 8254873627) (lf 8254873627)) (lf 1744981)) (node (node (lf 6346382602072256233604) (lf 131407411798191) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716168335525) (lf 3277083) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548574) (lf 136904298930389)) (node (node (lf 46732801155093) (lf 113643749955258445950812216) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971407) (lf 3178813) (lf 131403384971407) (lf 131403384971407)) (lf 1477229061188665412) (lf 139103053717661))) (node (node (node (lf 79187223900077411688054791) (lf 13134604257418382180388) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32437673615371) (lf 9445881521099733975230) (lf 32437673615371) (lf 32437673615371)) (node (lf 1515577) (lf 3424615) (lf 1515577) (lf 1515577)) (lf 131405666967751)) (node (node (lf 9597722763) (lf 62129722712141) (lf 9597722763) (lf 9597722763)) (node (lf 122608365592719) (lf 3449251) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977629) (lf 1277980) (lf 35738221977629) (lf 35738221977629)) (lf 16443416773)) (node (node (lf 25840603750411) (lf 68727597867109) (lf 25840603750411) (lf 25840603750411)) (node (lf 58826892337163) (lf 3227941) (lf 58826892337163) (lf 58826892337163)) (lf 1613893) (lf 6376087627)) (node (node (lf 117110136348821) (lf 68727731871803) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362461201) (lf 3227973) (lf 4362461201) (lf 4362461201)) (lf 58829174317131) (lf 53332689936415))) (node (node (node (lf 22541666164743) (lf 1892519) (lf 22541666164743) (lf 22541666164743)) (node (lf 981886983818403978) (lf 70926889590881) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 66524279021593) (lf 3457393) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092016033906830)) (node (node (lf 42333143932939) (lf 110016382146554406048989228) (lf 42333143932939) (lf 42333143932939)) (node (lf 95119098552453) (lf 3178765) (lf 95119098552453) (lf 95119098552453)) (lf 35738356211759) (lf 16577667287)) (node (node (lf 96217938927759) (lf 139104664330421) (lf 96217938927759) (lf 96217938927759)) (node (lf 129204361715851) (lf 3359023) (lf 129204361715851) (lf 129204361715851)) (lf 125908377215173) (lf 9224371956933029609626)) (node (node (lf 10256777044239291965446) (lf 1144052860663316666) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 450613) (lf 3342667) (lf 450613) (lf 450613)) (lf 129206509461643) (lf 140202833862863)))) (node (node (node (node (lf 4630585349) (lf 1585337444088922204) (lf 4630585349) (lf 4630585349)) (node (lf 48929945329673) (lf 1153060609606975708) (lf 48929945329673) (lf 48929945329673)) (node (lf 16443187381) (lf 3424597) (lf 16443187381) (lf 16443187381)) (lf 12249124504285601103884)) (node (node (lf 84122371432581) (lf 16712081577) (lf 84122371432581) (lf 84122371432581)) (node (lf 86321998758028) (lf 141304224751841) (lf 86321998758028) (lf 86321998758028)) (node (lf 9150449853405433594008) (lf 3449251) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132506252353681)) (node (node (lf 112710479093899) (lf 110621361574202983892762670) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218610196615) (lf 3211543) (lf 96218610196615) (lf 96218610196615)) (lf 140200686117047) (lf 66526426865689)) (node (node (lf 114908697059465) (lf 140204310323383) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449468967) (lf 3424567) (lf 7449468967) (lf 7449468967)) (lf 113812943986823) (lf 123709890977949))) (node (node (node (lf 7231862348606289805445) (lf 843877) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 972861642219094152) (lf 115457138711704186634747966) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407757334) (lf 3490145) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 61029271330891)) (node (node (lf 1138699) (lf 7449960491) (lf 1138699) (lf 1138699)) (node (lf 10551960982613777399830) (lf 3195139) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16845889723) (lf 3473789) (lf 16845889723) (lf 16845889723)) (lf 7852499029)) (node (node (lf 7527046286980775231620) (lf 140203773255855) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524455) (lf 3391773) (lf 12416524455) (lf 12416524455)) (lf 4362592317) (lf 136904298930377)) (node (node (lf 10182836931263069331460) (lf 16712130805) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1071961176664260774) (lf 3211583) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1477229061188665352) (lf 9298167940976811344028))) (node (node (node (lf 13355786375) (lf 16443547845) (lf 13355786375) (lf 13355786375)) (node (lf 10404369013426366930954) (lf 2105473) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 31339772715033) (lf 3391851) (lf 31339772715033) (lf 31339772715033)) (lf 113813078204559)) (node (node (lf 10403045515) (lf 59930564993069) (lf 10403045515) (lf 10403045515)) (node (lf 999903581552459918) (lf 3522821) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311901) (lf 1425454) (lf 68723839311901) (lf 68723839311901)) (lf 1761367)) (node (node (lf 43432789794823) (lf 66528306044981) (lf 43432789794823) (lf 43432789794823)) (node (lf 10994736881380318609451) (lf 3162407) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042054213) (lf 8255135771)) (node (node (lf 1237015) (lf 13946306041455445885018) (lf 1237015) (lf 1237015)) (node (lf 3020234769) (lf 3211591) (lf 3020234769) (lf 3020234769)) (lf 58829040082955) (lf 69825364451359))) (node (node (node (lf 22541129293829) (lf 16577781959) (lf 22541129293829) (lf 22541129293829)) (node (lf 33537051025429) (lf 70926889394241) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115288719529) (lf 3178869) (lf 106115288719529) (lf 106115288719529)) (lf 114912858316945)) (node (node (lf 42332338626565) (lf 62129856929839) (lf 42332338626565) (lf 42332338626565)) (node (lf 125906229502117) (lf 3244303) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 14967038103)) (node (node (lf 113810124955787) (lf 2023543) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538124898317) (lf 3178801) (lf 33538124898317) (lf 33538124898317)) (lf 1026932878649892996) (lf 53332555816989)) (node (node (lf 118207768879239) (lf 68727732084845) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499317) (lf 3457357) (lf 1499317) (lf 1499317)) (lf 1053962173398212746) (lf 122610245034143))))) (node (node (node (node (node (lf 90117) (lf 140202699514015) (lf 90117) (lf 90117)) (node (lf 963870386419859607) (lf 68727731888189) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094107701) (lf 3440975) (lf 4094107701) (lf 4094107701)) (lf 59929625469003)) (node (node (lf 22541666230281) (lf 16175128745) (lf 22541666230281) (lf 22541666230281)) (node (lf 51131384569877) (lf 141304359002361) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115288703145) (lf 3342709) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573265)) (node (node (lf 42333143932933) (lf 69826572574767) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 3440913) (lf 1368103) (lf 1368103)) (lf 34638307647519) (lf 1777753)) (node (node (lf 113811198828687) (lf 66528440279095) (lf 113811198828687) (lf 113811198828687)) (node (lf 59926403915789) (lf 3326257) (lf 59926403915789) (lf 59926403915789)) (lf 56630151028807) (lf 68725987057749))) (node (node (node (lf 78582687194285503361908741) (lf 141302345490649) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10330573028832560988180) (lf 140754468896988) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1499191) (lf 3359067) (lf 1499191) (lf 1499191)) (lf 121510062301325)) (node (node (lf 110512261111941) (lf 1080990369708572840) (lf 110512261111941) (lf 110512261111941)) (node (lf 1302559) (lf 141303956250849) (lf 1302559) (lf 1302559)) (node (lf 4094124075) (lf 3187075) (lf 4094124075) (lf 4094124075)) (lf 745557)) (node (node (lf 95118293082253) (lf 132507192058063) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005338427527) (lf 3375385) (lf 127005338427527) (lf 127005338427527)) (lf 140200551866543) (lf 123709622509769)) (node (node (lf 114358941237384) (lf 2039929) (lf 114358941237384) (lf 114358941237384)) (node (lf 61026049777679) (lf 3211577) (lf 61026049777679) (lf 61026049777679)) (lf 1035945575462789254) (lf 139103322218709))) (node (node (node (lf 4764803079) (lf 1925349) (lf 4764803079) (lf 4764803079)) (node (lf 1269787) (lf 141304358756543) (lf 1269787) (lf 1269787)) (node (lf 12819292327) (lf 3228003) (lf 12819292327) (lf 12819292327)) (lf 61028197523471)) (node (node (lf 1812062219) (lf 16040943819) (lf 1812062219) (lf 1812062219)) (node (lf 105014032031895) (lf 3285391) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738222026797) (lf 3408255) (lf 35738222026797) (lf 35738222026797)) (lf 14832836821)) (node (node (lf 43431850270731) (lf 1657395039200723052) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416524425) (lf 3359007) (lf 12416524425) (lf 12416524425)) (lf 11806492703664705601592) (lf 8265118743802991411352)) (node (node (lf 99516339658901) (lf 136905641107641) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154485289) (lf 3440961) (lf 3154485289) (lf 3154485289)) (lf 14564270277) (lf 53332690034767))) (node (node (node (lf 13355901063) (lf 7449927751) (lf 13355901063) (lf 13355901063)) (node (lf 102814874558603) (lf 70927023808625) (lf 102814874558603) (lf 102814874558603)) (node (lf 66524816023605) (lf 3211631) (lf 66524816023605) (lf 66524816023605)) (lf 131405532684431)) (node (node (lf 13624500363) (lf 68727060930605) (lf 13624500363) (lf 13624500363)) (node (lf 55528357404677) (lf 3522823) (lf 55528357404677) (lf 55528357404677)) (node (lf 95507501207548606221221916) (lf 1835104) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6376054807)) (node (node (lf 81605370723245044522893318) (lf 13724918087123332661300) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 96218878664843) (lf 3522857) (lf 96218878664843) (lf 96218878664843)) (lf 55530505150469) (lf 14832853147)) (node (node (lf 47832447000599) (lf 140204713140411) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362412049) (lf 3408201) (lf 4362412049) (lf 4362412049)) (lf 120410416455883) (lf 105785658228184424664186910)))) (node (node (node (node (lf 1138821) (lf 9371954918371161129118) (lf 1138821) (lf 1138821)) (node (lf 13745439023113) (lf 68726792364093) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074901) (lf 3162451) (lf 4094074901) (lf 4094074901)) (lf 59928551661581)) (node (node (lf 79790579942186610048679940) (lf 16712081637) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10478164998020038606860) (lf 141304358969585) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 136901614280873) (lf 3252619) (lf 136901614280873) (lf 136901614280873)) (lf 114912724066449)) (node (node (lf 81000833945388945089052676) (lf 61030076637231) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540137479) (lf 3178773) (lf 56628540137479) (lf 56628540137479)) (lf 96114251527134608856891438) (lf 48934106505241)) (node (node (lf 1187857) (lf 69826975031351) (lf 1187857) (lf 1187857)) (node (lf 11611226276) (lf 3277107) (lf 11611226276) (lf 11611226276)) (lf 56629748359175) (lf 68725987057693))) (node (node (node (lf 13221568645) (lf 141302345441489) (lf 13221568645) (lf 13221568645)) (node (lf 84122774184073) (lf 69827243728959) (lf 84122774184073) (lf 84122774184073)) (node (lf 7986421815) (lf 3539291) (lf 7986421815) (lf 7986421815)) (lf 990906280989769868)) (node (node (lf 110512261243017) (lf 1925227) (lf 110512261243017) (lf 110512261243017)) (node (lf 52228882915343) (lf 9482770506747171700960) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341787) (lf 3277179) (lf 4228341787) (lf 4228341787)) (lf 1794261)) (node (node (lf 112710479093893) (lf 132507191861423) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751782921) (lf 3490073) (lf 2751782921) (lf 2751782921)) (lf 140200551833759) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 66528305946681) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384971431) (lf 3391803) (lf 131403384971431) (lf 131403384971431)) (lf 40136939708425) (lf 139103322218653))) (node (node (node (lf 2617434119) (lf 7852630117) (lf 2617434119) (lf 2617434119)) (node (lf 32437539397643) (lf 140203773386943) (lf 32437539397643) (lf 32437539397643)) (node (lf 16577388711) (lf 3391845) (lf 16577388711) (lf 16577388711)) (lf 12322920480632667160590)) (node (node (lf 5033385995) (lf 15772246187) (lf 5033385995) (lf 5033385995)) (node (lf 105014031999119) (lf 3350935) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860077) (lf 3539327) (lf 68723570860077) (lf 68723570860077)) (lf 14832804037)) (node (node (lf 25840603766799) (lf 17248952529) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841543503883) (lf 3490079) (lf 25841543503883) (lf 25841543503883)) (lf 17181450430) (lf 6241869899)) (node (node (lf 117110136316053) (lf 69827377979499) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362461225) (lf 3547567) (lf 4362461225) (lf 4362461225)) (lf 7969930299079227113608) (lf 69825498701911))) (node (node (node (lf 13745036271623) (lf 1958119) (lf 13745036271623) (lf 13745036271623)) (node (lf 120409073901723) (lf 70927023743041) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953443865) (lf 3375473) (lf 35737953443865) (lf 35737953443865)) (lf 8781587041621250719886)) (node (node (lf 24740152582155) (lf 59930162339885) (lf 24740152582155) (lf 24740152582155)) (node (lf 10773348927599102173188) (lf 3391755) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738356244527) (lf 2080894) (lf 35738356244527) (lf 35738356244527)) (lf 103367511432038939215052822)) (node (node (lf 87420906365063) (lf 139104933028021) (lf 87420906365063) (lf 87420906365063)) (node (lf 129204227498123) (lf 3309867) (lf 129204227498123) (lf 129204227498123)) (lf 117111747322053) (lf 16846119115)) (node (node (lf 47832446984199) (lf 140204578791611) (lf 47832446984199) (lf 47832446984199)) (node (lf 11215908652483279650832) (lf 3244363) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 129206375243915) (lf 123710025162959)))) (node (node (node (node (lf 872488965) (lf 12987084341976450695256) (lf 872488965) (lf 872488965)) (node (lf 48929945346057) (lf 114852675792889672121417788) (lf 48929945346057) (lf 48929945346057)) (node (lf 93091568025198314593222676) (lf 3293523) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12249124496039062568972)) (node (node (lf 92919001325703) (lf 16711983273) (lf 92919001325703) (lf 92919001325703)) (node (lf 121506572230805) (lf 141304358904001) (lf 121506572230805) (lf 121506572230805)) (node (lf 136902151184537) (lf 3375481) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353737)) (node (node (lf 95117487743115) (lf 69826438094895) (lf 95117487743115) (lf 95117487743115)) (node (lf 10847144912192706764806) (lf 3293461) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140200686117051) (lf 53332287332377)) (node (node (lf 1224988445433233416) (lf 140204444672215) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1433647) (lf 3424565) (lf 1433647) (lf 1433647)) (lf 12027736550504854511622) (lf 68725718491165))) (node (node (node (lf 11074183301) (lf 1153045214564942032) (lf 11074183301) (lf 11074183301)) (node (lf 119307280507017) (lf 69826975227967) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691307031) (lf 3408225) (lf 3691307031) (lf 3691307031)) (lf 52232104534087)) (node (node (lf 7379454317793297612932) (lf 7315742763) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52231030431767) (lf 9482761497348356702400) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124558541550600218) (lf 3391869) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5973385285)) (node (node (lf 7526974222789667537028) (lf 140203773452495) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919941079177) (lf 3293467) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 123709622493337)) (node (node (lf 29139004465157) (lf 13872496543863466033208) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015105872015) (lf 3244349) (lf 105015105872015) (lf 105015105872015)) (lf 12101460469257547055112) (lf 139103053652125))) (node (node (node (lf 9597689991) (lf 2007269) (lf 9597689991) (lf 9597689991)) (node (lf 50029859659787) (lf 9445881521099197104318) (lf 50029859659787) (lf 50029859659787)) (node (lf 35737953558569) (lf 3457383) (lf 35737953558569) (lf 35737953558569)) (lf 131406606508239)) (node (node (lf 10403029131) (lf 62129722712109) (lf 10403029131) (lf 10403029131)) (node (lf 855771350710796430) (lf 3457285) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311925) (lf 1294366) (lf 68723839311925) (lf 68723839311925)) (lf 14295802005)) (node (node (lf 43432789794827) (lf 68727597867093) (lf 43432789794827) (lf 43432789794827)) (node (lf 32438747488267) (lf 3260709) (lf 32438747488267) (lf 32438747488267)) (lf 46734412161093) (lf 6376087579)) (node (node (lf 954848893111279748) (lf 69827243630683) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 7583834159) (lf 3260741) (lf 7583834159) (lf 7583834159)) (lf 43435877294091) (lf 69825498701855))) (node (node (node (lf 40133852209159) (lf 16577847527) (lf 40133852209159) (lf 40133852209159)) (node (lf 981886983952621706) (lf 70926889590849) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94298575369917379513745432) (lf 3482023) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 114912858317001)) (node (node (lf 42334217674763) (lf 1957999) (lf 42334217674763) (lf 42334217674763)) (node (lf 125905692598437) (lf 3195149) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 14564384919)) (node (node (lf 113810124972175) (lf 1135043461982748852) (lf 113810124972175) (lf 113810124972175)) (node (lf 1053944578930204810) (lf 3457327) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 117111478853765) (lf 1810525)) (node (node (lf 87421443301511) (lf 1135045110511911098) (lf 87421443301511) (lf 87421443301511)) (node (lf 483381) (lf 3375437) (lf 483381) (lf 483381)) (lf 981897982156300426) (lf 123710025097375)))) (node (node (node (node (lf 1409392645) (lf 1585337444088922200) (lf 1409392645) (lf 1409392645)) (node (lf 48932092846101) (lf 140754468946164) (lf 48932092846101) (lf 48932092846101)) (node (lf 12148056213) (lf 3473749) (lf 12148056213) (lf 12148056213)) (lf 121509793849541)) (node (node (lf 92918464454789) (lf 16174882985) (lf 92918464454789) (lf 92918464454789)) (node (lf 990878240020267148) (lf 141304224751809) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9150418326558640242840) (lf 3473785) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609906966728)) (node (node (lf 112711552835723) (lf 140203907735787) (lf 112711552835723) (lf 112711552835723)) (node (lf 127005338443943) (lf 3227927) (lf 127005338443943) (lf 127005338443943)) (lf 106115691307167) (lf 66526963769417)) (node (node (lf 114908697043081) (lf 1144050661371723990) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228243471) (lf 3473719) (lf 4228243471) (lf 4228243471)) (lf 118210990497927) (lf 139103053766861))) (node (node (node (lf 1105927) (lf 876645) (lf 1105927) (lf 1105927)) (node (lf 972878684850667668) (lf 115457138711704186634616894) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819308727) (lf 3514795) (lf 12819308727) (lf 12819308727)) (lf 52232104534031)) (node (node (lf 1006739467) (lf 8255266891) (lf 1006739467) (lf 1006739467)) (node (lf 10551960982613777399822) (lf 3219847) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12550758555) (lf 3506557) (lf 12550758555) (lf 12550758555)) (lf 7852433477)) (node (node (lf 7527046286980976582788) (lf 9372026984762366017742) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11342766217) (lf 3440925) (lf 11342766217) (lf 11342766217)) (lf 4362592313) (lf 123709622395033)) (node (node (lf 10182981059645553180693) (lf 136905775554745) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1071952929991475342) (lf 3277119) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1477229061188648968) (lf 9298167940976811278492))) (node (node (node (lf 10134610055) (lf 16443547813) (lf 10134610055) (lf 10134610055)) (node (lf 10404369013426501148682) (lf 70927023841401) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 66524279136297) (lf 3457387) (lf 66524279136297) (lf 66524279136297)) (lf 131406606491851)) (node (node (lf 11476787339) (lf 68727060930661) (lf 11476787339) (lf 11476787339)) (node (lf 999903581552427150) (lf 3547567) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33538661785629) (lf 1572928) (lf 33538661785629) (lf 33538661785629)) (lf 6376071255)) (node (node (lf 43433863536647) (lf 66528305913909) (lf 43433863536647) (lf 43433863536647)) (node (lf 10994736874783114616842) (lf 3211559) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 46734143692805) (lf 104576584825608357357895706)) (node (node (lf 17044108140551) (lf 13946297033705294348346) (lf 17044108140551) (lf 17044108140551)) (node (lf 7583670313) (lf 3260743) (lf 7583670313) (lf 7583670313)) (lf 50033081278475) (lf 69825364418639))) (node (node (node (lf 40133315338245) (lf 16577781927) (lf 40133315338245) (lf 40133315338245)) (node (lf 33537051025421) (lf 70926621089889) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115288719513) (lf 3195253) (lf 106115288719513) (lf 106115288719513)) (lf 123709085573321)) (node (node (lf 24740957921293) (lf 69826572574823) (lf 24740957921293) (lf 24740957921293)) (node (lf 125905692565637) (lf 3293455) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956063) (lf 16577650887)) (node (node (lf 113811198697611) (lf 69827109511271) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094009357) (lf 3211569) (lf 4094009357) (lf 4094009357)) (lf 1026937276696404100) (lf 68725718605901)) (node (node (lf 118209782161559) (lf 68727732084829) (lf 118209782161559) (lf 118209782161559)) (node (lf 1532085) (lf 3490125) (lf 1532085) (lf 1532085)) (lf 1679437) (lf 140202699612319))))) (node (node (node (node (node (lf 90119) (lf 9371954918371161194702) (lf 90119) (lf 90119)) (node (lf 963870386017198214) (lf 68727329366109) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825639445) (lf 3457359) (lf 3825639445) (lf 3825639445)) (lf 51132458688525)) (node (node (lf 40133852274697) (lf 16711999689) (lf 40133852274697) (lf 40133852274697)) (node (lf 10478020865789331144716) (lf 141304359002353) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703129) (lf 3162487) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595473)) (node (node (lf 42334217674757) (lf 62129856700463) (lf 42334217674757) (lf 42334217674757)) (node (lf 30239724216359) (lf 3457297) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 53332287348809)) (node (node (lf 6420178585566483398790) (lf 66528440148023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 3162419) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 43435608825863) (lf 53332555767837))) (node (node (node (lf 9463472261) (lf 141302345490641) (lf 9463472261) (lf 9463472261)) (node (lf 84628054252196339615170568) (lf 2089087) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228325431) (lf 3391835) (lf 4228325431) (lf 4228325431)) (lf 121509793800333)) (node (node (lf 92919001391241) (lf 1117019166727536808) (lf 92919001391241) (lf 92919001391241)) (node (lf 17044242358287) (lf 141303956250817) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124059) (lf 3195259) (lf 4094124059) (lf 4094124059)) (lf 745559)) (node (node (lf 112710479126669) (lf 132507192058031) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981128999046) (lf 3408153) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200551866527) (lf 136904298930391)) (node (node (lf 114358941221000) (lf 66528440393785) (lf 114358941221000) (lf 114358941221000)) (node (lf 91277957943849737030778894) (lf 3277113) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1035945575865442438) (lf 123709890928797))) (node (node (node (lf 1543626759) (lf 1925351) (lf 1543626759) (lf 1543626759)) (node (lf 17044376608779) (lf 140204578889919) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819292311) (lf 3260771) (lf 12819292311) (lf 12819292311)) (lf 61029271330831)) (node (node (lf 2885804043) (lf 16040943787) (lf 2885804043) (lf 2885804043)) (node (lf 105014032031887) (lf 3293443) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026781) (lf 3441023) (lf 35738222026781) (lf 35738222026781)) (lf 14564368581)) (node (node (lf 17043571204103) (lf 17248952559) (lf 17043571204103) (lf 17043571204103)) (node (lf 828755251310133384) (lf 3408159) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197744825) (lf 9150593986187843240088)) (node (node (lf 117108525703317) (lf 17249018073) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362461229) (lf 3473729) (lf 4362461229) (lf 4362461229)) (lf 13490495625) (lf 69825498701915))) (node (node (node (lf 13356032135) (lf 7986798663) (lf 13356032135) (lf 13356032135)) (node (lf 120407060603019) (lf 70927023808609) (lf 120407060603019) (lf 120407060603019)) (node (lf 31339638497305) (lf 3244399) (lf 31339638497305) (lf 31339638497305)) (lf 131406606491791)) (node (node (lf 7453250302387237781643) (lf 62129722466349) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10773132750418941878276) (lf 3178761) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 95509714830349899919687724) (lf 1966192) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 7986667591)) (node (node (lf 87420906365067) (lf 13724936101521842143284) (lf 87420906365067) (lf 87420906365067)) (node (lf 129204361732267) (lf 3162411) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021381) (lf 14967070923)) (node (node (lf 30238650327047) (lf 139105067163867) (lf 30238650327047) (lf 30238650327047)) (node (lf 7583834153) (lf 3424585) (lf 7583834153) (lf 7583834153)) (lf 129206509478091) (lf 123710025195727)))) (node (node (node (node (lf 1138823) (lf 9371954918370892693662) (lf 1138823) (lf 1138823)) (node (lf 31337759301653) (lf 114852675792889672658419804) (lf 31337759301653) (lf 31337759301653)) (node (lf 7852236853) (lf 3195219) (lf 7852236853) (lf 7852236853)) (lf 59929625468941)) (node (node (lf 84122371432583) (lf 16175112393) (lf 84122371432583) (lf 84122371432583)) (node (lf 85837127663780156267462668) (lf 141304358969569) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136901614280857) (lf 3277175) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741)) (node (node (lf 81000834017446539126980612) (lf 69826438291535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10846928735012546469894) (lf 3195157) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 96114251522628260181950494) (lf 66526426882073)) (node (node (lf 1140973581) (lf 13798705064517816729654) (lf 1140973581) (lf 1140973581)) (node (lf 95119165653132) (lf 3309875) (lf 95119165653132) (lf 95119165653132)) (lf 56630687948871) (lf 68725718556749))) (node (node (node (lf 10000375941) (lf 9445746397716005191888) (lf 10000375941) (lf 10000375941)) (node (lf 101715094462613) (lf 69827243663423) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309031) (lf 3211615) (lf 4228309031) (lf 4228309031)) (lf 990904631520952460)) (node (node (lf 6198790635083801870468) (lf 7449976939) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52231030431771) (lf 9482770506747171700928) (lf 52231030431771) (lf 52231030431771)) (node (lf 8254906427) (lf 3309947) (lf 8254906427) (lf 8254906427)) (lf 1794263)) (node (node (lf 112711552835717) (lf 140203773485263) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825541129) (lf 3522841) (lf 3825541129) (lf 3825541129)) (lf 140200551768223) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 13872528070710259515480) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015105904783) (lf 3506491) (lf 105015105904783) (lf 105015105904783)) (lf 48933166964745) (lf 139103053717709))) (node (node (node (lf 4764917767) (lf 7852564549) (lf 4764917767) (lf 4764917767)) (node (lf 50029725442059) (lf 9445881521099734106334) (lf 50029725442059) (lf 50029725442059)) (node (lf 16577388695) (lf 3424613) (lf 16577388695) (lf 16577388695)) (lf 12322920488879339945998)) (node (node (lf 5033517067) (lf 1126030764498567338) (lf 5033517067) (lf 5033517067)) (node (lf 122606218043535) (lf 3391749) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 1179664) (lf 68723570860061) (lf 68723570860061)) (lf 16443482325)) (node (node (lf 43432789811215) (lf 140753663541456) (lf 43432789811215) (lf 43432789811215)) (node (lf 32438613270539) (lf 3522847) (lf 32438613270539) (lf 32438613270539)) (lf 140750441922744) (lf 8255152219)) (node (node (lf 99516339626117) (lf 69827377979483) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154452497) (lf 3178821) (lf 3154452497) (lf 3154452497)) (lf 1663051) (lf 53332690001951))) (node (node (node (lf 22541129293831) (lf 2023655) (lf 22541129293831) (lf 22541129293831)) (node (lf 981871590655615114) (lf 70927023611969) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 66524816023593) (lf 3408241) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297806)) (node (node (lf 42332338626571) (lf 68726792233005) (lf 42332338626571) (lf 42332338626571)) (node (lf 10773348927599370608644) (lf 3457291) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 35738356244511) (lf 14967054551)) (node (node (lf 96216999387271) (lf 136905641205973) (lf 96216999387271) (lf 96216999387271)) (node (lf 102816082649227) (lf 3326251) (lf 102816082649227) (lf 102816082649227)) (lf 125907840344261) (lf 14698504347)) (node (node (lf 10256632915856673923078) (lf 140204578660539) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124835161132335144) (lf 3260747) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 129207314800843) (lf 140202833862871)))) (node (node (node (node (lf 1409359877) (lf 1585320401457348696) (lf 1409359877) (lf 1409359877)) (node (lf 48932092846103) (lf 114852675792886373586534460) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622757) (lf 3342675) (lf 12416622757) (lf 12416622757)) (lf 12249124504285601153036)) (node (node (lf 110511187370119) (lf 15369576617) (lf 110511187370119) (lf 110511187370119)) (node (lf 121506572230797) (lf 141304358772929) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614182553) (lf 3408249) (lf 136901614182553) (lf 136901614182553)) (lf 123709085524113)) (node (node (lf 112709673787531) (lf 110621361578709332567834670) (lf 112709673787531) (lf 112709673787531)) (node (lf 10847144912193109417990) (lf 3326229) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115691372719) (lf 66526426865737)) (node (node (lf 79724190736521) (lf 140204444672183) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449468971) (lf 3506485) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 123709890977997))) (node (node (node (lf 13221666949) (lf 1153045214564909264) (lf 13221666949) (lf 13221666949)) (node (lf 119309428007063) (lf 69826438225983) (lf 119309428007063) (lf 119309428007063)) (node (lf 7986405415) (lf 3440993) (lf 7986405415) (lf 7986405415)) (lf 61028197556295)) (node (node (lf 7379454317793767399558) (lf 8255299691) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10551816850382935736334) (lf 3162371) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819325099) (lf 3416479) (lf 12819325099) (lf 12819325099)) (lf 5973385237)) (node (node (lf 7527046280383705464964) (lf 140203773452463) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11342766245) (lf 3326235) (lf 11342766245) (lf 11342766245)) (lf 1581121) (lf 119311307448473)) (node (node (lf 46731190509573) (lf 13872528070710259286072) (lf 46731190509573) (lf 46731190509573)) (node (lf 131404458745999) (lf 3277117) (lf 131404458745999) (lf 131404458745999)) (lf 1477220814650114056) (lf 9298167940976811344076))) (node (node (node (lf 10134560903) (lf 1876165) (lf 10134560903) (lf 10134560903)) (node (lf 50031738740763) (lf 9445881518900173848766) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558553) (lf 3539303) (lf 35737953558553) (lf 35737953558553)) (lf 122609573945487)) (node (node (lf 11476770955) (lf 68726792478797) (lf 11476770955) (lf 11476770955)) (node (lf 999886538786652302) (lf 3482023) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738221912093) (lf 1376296) (lf 35738221912093) (lf 35738221912093)) (lf 16443416725)) (node (node (lf 43433863536651) (lf 68727597867061) (lf 43433863536651) (lf 43433863536651)) (node (lf 58827831894059) (lf 3309861) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 8255135819)) (node (node (lf 954862087250813060) (lf 69827243630651) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7583686673) (lf 3293509) (lf 7583686673) (lf 7583686673)) (lf 58829979623499) (lf 69825364451407))) (node (node (node (lf 40134925950983) (lf 16040911047) (lf 40134925950983) (lf 40134925950983)) (node (lf 1286173) (lf 70926889525345) (lf 1286173) (lf 1286173)) (node (lf 94300641436780481776877608) (lf 3506545) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 123709085573325)) (node (node (lf 15944059559941) (lf 69826572574827) (lf 15944059559941) (lf 15944059559941)) (node (lf 99517145063557) (lf 3244301) (lf 99517145063557) (lf 99517145063557)) (lf 69823350956087) (lf 14967038151)) (node (node (lf 113811198713999) (lf 1117027413064843444) (lf 113811198713999) (lf 113811198713999)) (node (lf 1053944579064422538) (lf 3506479) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125908377247941) (lf 53332555817037)) (node (node (lf 100615985504407) (lf 1144052309766652090) (lf 100615985504407) (lf 100615985504407)) (node (lf 483383) (lf 3391821) (lf 483383) (lf 483383)) (lf 1053955576194228362) (lf 140202833862815)))) (node (node (node (node (lf 4630618117) (lf 1585337444088905816) (lf 4630618117) (lf 4630618117)) (node (lf 48932092846089) (lf 1153060609606975708) (lf 48932092846089) (lf 48932092846089)) (node (lf 16443154597) (lf 3359063) (lf 16443154597) (lf 16443154597)) (lf 112713566560397)) (node (node (lf 110510650499205) (lf 16711753897) (lf 110510650499205) (lf 110510650499205)) (node (lf 120956816408724) (lf 141304224686305) (lf 120956816408724) (lf 120956816408724)) (node (lf 9150449853405433495704) (lf 3506553) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8265082710607389065360)) (node (node (lf 86321394720901) (lf 132507192090831) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875314855) (lf 3277079) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 53332287234073)) (node (node (lf 79724123619464) (lf 1144050661371723958) (lf 79724123619464) (lf 79724123619464)) (node (lf 7449600047) (lf 3506487) (lf 7449600047) (lf 7449600047)) (lf 118211393151111) (lf 121510733389981))) (node (node (node (lf 1006706695) (lf 876647) (lf 1006706695) (lf 1006706695)) (node (lf 7969822186296669536392) (lf 115457138711704186097745982) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639143) (lf 3539297) (lf 12416639143) (lf 12416639143)) (lf 61028197556239)) (node (node (lf 1812045835) (lf 7181262891) (lf 1812045835) (lf 1812045835)) (node (lf 10551960982613777367054) (lf 3227907) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16845856939) (lf 3539325) (lf 16845856939) (lf 16845856939)) (lf 5704818709)) (node (node (lf 1171471) (lf 9372022478413690945710) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 3473693) (lf 101716168319113) (lf 101716168319113)) (lf 70922862583865) (lf 136904298930329)) (node (node (lf 10182981059645284720644) (lf 16712130777) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1071961176664260750) (lf 3350935) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14564270279) (lf 9298154428528259072156))) (node (node (node (lf 11208351879) (lf 15369543845) (lf 11208351879) (lf 11208351879)) (node (lf 87421711769739) (lf 70927023841393) (lf 87421711769739) (lf 87421711769739)) (node (lf 66524279136281) (lf 3506539) (lf 66524279136281) (lf 66524279136281)) (lf 122609439694991)) (node (node (lf 13624270987) (lf 62129722662989) (lf 13624270987) (lf 13624270987)) (node (lf 8191210140077751713934) (lf 3358983) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810925) (lf 1638472) (lf 68723570810925) (lf 68723570810925)) (lf 5973401671)) (node (node (lf 43433863667727) (lf 68727329300565) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736881380184383498) (lf 3260711) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55530236715013) (lf 14967087323)) (node (node (lf 30238650343447) (lf 13946306040904549089338) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362444817) (lf 3293511) (lf 4362444817) (lf 4362444817)) (lf 58829979607051) (lf 52232641437727))) (node (node (node (lf 22541666164741) (lf 15503777959) (lf 22541666164741) (lf 22541666164741)) (node (lf 51131384569883) (lf 70926621089857) (lf 51131384569883) (lf 51131384569883)) (node (lf 136902151184567) (lf 3228021) (lf 136902151184567) (lf 136902151184567)) (lf 132505178595529)) (node (node (lf 42333143965709) (lf 62129856897103) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026915284316102788) (lf 3326223) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 34638576082975) (lf 14430036119)) (node (node (lf 96217938911367) (lf 69827109511255) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315365933) (lf 3244337) (lf 7315365933) (lf 7315365933)) (lf 1026937276964839556) (lf 51133398229021)) (node (node (lf 100615985488007) (lf 68727732084797) (lf 100615985488007) (lf 100615985488007)) (node (lf 1532087) (lf 3539277) (lf 1532087) (lf 1532087)) (lf 51132458688581) (lf 140202699579599))))) (node (node (node (node (node (lf 141837671120900) (lf 8265145767599913156766) (lf 141837671120900) (lf 141837671120900)) (node (lf 963870386419851398) (lf 68727329366077) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7852204085) (lf 3490127) (lf 7852204085) (lf 7852204085)) (lf 59928551710733)) (node (node (lf 40134926016521) (lf 16711999657) (lf 40134926016521) (lf 40134926016521)) (node (lf 10478164980977407000588) (lf 141304359002337) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 136902151184565) (lf 3211639) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937)) (node (node (lf 42334217805837) (lf 69826438324303) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628003282983) (lf 3490065) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 66526963769431)) (node (node (lf 7600770206283894702214) (lf 69826975162455) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 3195187) (lf 95119232770189) (lf 95119232770189)) (lf 56630687899719) (lf 68725987057741))) (node (node (node (lf 10000343173) (lf 141302345474265) (lf 10000343173) (lf 10000343173)) (node (lf 10330573028832560988168) (lf 69827243729007) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655847) (lf 3473755) (lf 3825655847) (lf 3825655847)) (lf 990906280989769924)) (node (node (lf 110511187435657) (lf 1117024664419893416) (lf 110511187435657) (lf 110511187435657)) (node (lf 34636696870935) (lf 141303956119745) (lf 34636696870935) (lf 34636696870935)) (node (lf 8254890043) (lf 3219847) (lf 8254890043) (lf 8254890043)) (lf 185823505596500)) (node (node (lf 112711552868493) (lf 140203907735759) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531652230) (lf 3424537) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 105015642808479) (lf 123709622509721)) (node (node (lf 1220629) (lf 66528440164409) (lf 1220629) (lf 1220629)) (node (lf 105015105904807) (lf 3326265) (lf 105015105904807) (lf 105015105904807)) (lf 1646665) (lf 139103322218701))) (node (node (node (lf 2617368583) (lf 15705358564) (lf 2617368583) (lf 2617368583)) (node (lf 32437673631771) (lf 140204578824415) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577454263) (lf 3309923) (lf 16577454263) (lf 16577454263)) (lf 12322920488879339946054)) (node (node (lf 5033287691) (lf 16846250187) (lf 5033287691) (lf 5033287691)) (node (lf 122606218076303) (lf 3318163) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311931) (lf 3473791) (lf 68723839311931) (lf 68723839311931)) (lf 16443449557)) (node (node (lf 25839664226311) (lf 16175194321) (lf 25839664226311) (lf 25839664226311)) (node (lf 1400875) (lf 3440927) (lf 1400875) (lf 1400875)) (lf 12953567416) (lf 9150562459341049888920)) (node (node (lf 99516071190661) (lf 9445854497302812229816) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154485265) (lf 3506497) (lf 3154485265) (lf 3154485265)) (lf 14564335817) (lf 53332690034719))) (node (node (node (lf 7305658333200028598407) (lf 6912794663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120409073885339) (lf 70927023808577) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 3285391) (lf 66524279119913) (lf 66524279119913)) (lf 8781650092566125297862)) (node (node (lf 1155085) (lf 68726792429645) (lf 1155085) (lf 1155085)) (node (lf 10773348927599370633253) (lf 3293449) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 95509714816837451367415836) (lf 2031736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 5839052823)) (node (node (lf 96216999387275) (lf 139104933028069) (lf 96216999387275) (lf 96216999387275)) (node (lf 102815948431499) (lf 3244331) (lf 102815948431499) (lf 102815948431499)) (lf 11953940565910847266820) (lf 16846151899)) (node (node (lf 47830836371463) (lf 139105067163835) (lf 47830836371463) (lf 47830836371463)) (node (lf 7583637521) (lf 3457353) (lf 7583637521) (lf 7583637521)) (lf 113813212455051) (lf 140202833862875)))) (node (node (node (node (lf 9262121092) (lf 9371950412022486253726) (lf 9262121092) (lf 9262121092)) (node (lf 48929945346069) (lf 114852675792889672658419772) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557072917) (lf 3227987) (lf 3557072917) (lf 3557072917)) (lf 12249124504285601153092)) (node (node (lf 92918464454791) (lf 16175112361) (lf 92918464454791) (lf 92918464454791)) (node (lf 10478164998020038557708) (lf 141304358969537) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115288604825) (lf 3309943) (lf 106115288604825) (lf 106115288604825)) (lf 123709085556881)) (node (node (lf 81000834017453136196747268) (lf 69826438291503) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10847144912193109426215) (lf 3227925) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 106115691405487) (lf 53332287332425)) (node (node (lf 1140973577) (lf 13798732086115580952630) (lf 1140973577) (lf 1140973577)) (node (lf 11611226252) (lf 3326259) (lf 11611226252) (lf 11611226252)) (lf 56630151012359) (lf 51132995575837))) (node (node (node (lf 11074117765) (lf 1013431976714764496) (lf 11074117765) (lf 11074117765)) (node (lf 119307280507029) (lf 69827243532351) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309015) (lf 3318163) (lf 4228309015) (lf 4228309015)) (lf 990906280989720716)) (node (node (lf 7379382255801213173892) (lf 8255283307) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34636696838159) (lf 9482770506747171569856) (lf 34636696838159) (lf 34636696838159)) (node (lf 3959775259) (lf 3342715) (lf 3959775259) (lf 3959775259)) (lf 14631485652)) (node (node (lf 112711552966797) (lf 140203773485231) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920724715757726105608) (lf 3244315) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9371810785588751548590) (lf 123709622493385)) (node (node (lf 46730922074117) (lf 13872528070710259515448) (lf 46730922074117) (lf 46730922074117)) (node (lf 131404458746027) (lf 3522875) (lf 131404458746027) (lf 131404458746027)) (lf 48933166948361) (lf 121510330736797))) (node (node (node (lf 4765048839) (lf 6778560549) (lf 4765048839) (lf 4765048839)) (node (lf 50031738724379) (lf 9445881521099734106302) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 3359079) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12322920488879339913230)) (node (node (lf 80396297311661228071944203) (lf 68727060930667) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 122608365592727) (lf 3416479) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738221977645) (lf 1245208) (lf 35738221977645) (lf 35738221977645)) (lf 14832803989)) (node (node (lf 43433863553039) (lf 2007157) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827831877675) (lf 3178789) (lf 58827831877675) (lf 58827831877675)) (lf 17181450424) (lf 6241869851)) (node (node (lf 117108525670533) (lf 69827377979451) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583686697) (lf 3195205) (lf 7583686697) (lf 7583686697)) (lf 50033081294923) (lf 69825498701903))) (node (node (node (lf 40133315338247) (lf 1892551) (lf 40133315338247) (lf 40133315338247)) (node (lf 981886983952629915) (lf 70926889590897) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023577) (lf 3441009) (lf 66524816023577) (lf 66524816023577)) (lf 8781650092566125265038)) (node (node (lf 24740957888523) (lf 110016824881924623630630956) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517413531813) (lf 3522827) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 14564384967)) (node (node (lf 113809185431687) (lf 139104664461493) (lf 113809185431687) (lf 113809185431687)) (node (lf 129205167055019) (lf 3391789) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342661) (lf 16846119067)) (node (node (lf 10256777044238889312262) (lf 1144052860663447770) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11216124825265393434640) (lf 3293515) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 120410416439435) (lf 123710025162911)))) (node (node (node (node (lf 2483101701) (lf 12987084341976450695256) (lf 2483101701) (lf 2483101701)) (node (lf 31337759285257) (lf 139105067245789) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622741) (lf 3391829) (lf 12416622741) (lf 12416622741)) (lf 100344827939107644646129676)) (node (node (lf 110512261111943) (lf 16712081609) (lf 110512261111943) (lf 110512261111943)) (node (lf 121506572181645) (lf 141304224751857) (lf 121506572181645) (lf 121506572181645)) (node (lf 9150449853405433594024) (lf 3424633) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178546321)) (node (node (lf 95118293049483) (lf 110620845065368920025317422) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617059377319) (lf 3162391) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 48933972287513)) (node (node (lf 114908697059469) (lf 136905775308983) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228243495) (lf 3522869) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 139103322218715))) (node (node (node (lf 13221798021) (lf 1153045214430691536) (lf 13221798021) (lf 13221798021)) (node (lf 828746454143238280) (lf 115457138711704186634747998) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7986405399) (lf 3473761) (lf 7986405399) (lf 7986405399)) (lf 43435743043599)) (node (node (lf 7379454317793767399556) (lf 7449960523) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10551960965571011592206) (lf 3187075) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325083) (lf 3441021) (lf 12819325083) (lf 12819325083)) (lf 6241820741)) (node (node (lf 7527046286980976582794) (lf 131407143362735) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716168335497) (lf 3375389) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260921) (lf 136903762026649)) (node (node (lf 46732801187861) (lf 13872528070710125068344) (lf 46732801187861) (lf 46732801187861)) (node (lf 855780147877691534) (lf 3309885) (lf 855780147877691534) (lf 855780147877691534)) (lf 12101460469257547055112) (lf 8265136760400524181660))) (node (node (node (lf 11208302727) (lf 1876133) (lf 11208302727) (lf 11208302727)) (node (lf 50031738707979) (lf 9408965512754617893054) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524816023607) (lf 3359083) (lf 66524816023607) (lf 66524816023607)) (lf 131405532717255)) (node (node (lf 13624254603) (lf 68726792478765) (lf 13624254603) (lf 13624254603)) (node (lf 999903581552459926) (lf 3514795) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311917) (lf 1409068) (lf 68723839311917) (lf 68723839311917)) (lf 9003002018649834291348)) (node (node (lf 25840603750407) (lf 66528306045013) (lf 25840603750407) (lf 25840603750407)) (node (lf 10994520702001000833034) (lf 3326245) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 42336097181701) (lf 6107521051)) (node (node (lf 954862087519248516) (lf 69827243499579) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362444841) (lf 3342661) (lf 4362444841) (lf 4362444841)) (lf 50032947060747) (lf 52232909873183))) (node (node (node (lf 13745036271621) (lf 16040911015) (lf 13745036271621) (lf 13745036271621)) (node (lf 15944730714125) (lf 70926889525313) (lf 15944730714125) (lf 15944730714125)) (node (lf 94300641405253634983526424) (lf 3539313) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 132505178595533)) (node (node (lf 24740152582149) (lf 62129856929871) (lf 24740152582149) (lf 24740152582149)) (node (lf 99517413499013) (lf 3211535) (lf 99517413499013) (lf 99517413499013)) (lf 35738356146207) (lf 16577716439)) (node (node (lf 96217938911371) (lf 1135041811574325428) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417261) (lf 3522863) (lf 1417261) (lf 1417261)) (lf 1026937276964864197) (lf 68725987057755)) (node (node (lf 118208171548823) (lf 2072701) (lf 118208171548823) (lf 118208171548823)) (node (lf 168229171806260) (lf 3440973) (lf 168229171806260) (lf 168229171806260)) (lf 1053962173263995018) (lf 140202699612367)))) (node (node (node (node (lf 2483200005) (lf 141302345490653) (lf 2483200005) (lf 2483200005)) (node (lf 10330428896601853558792) (lf 140754468946140) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16443154581) (lf 3424599) (lf 16443154581) (lf 16443154581)) (lf 121509793849485)) (node (node (lf 92919001325701) (lf 1117024664420122824) (lf 92919001325701) (lf 92919001325701)) (node (lf 120956816408716) (lf 141304224686273) (lf 120956816408716) (lf 120956816408716)) (node (lf 9150449853405299277976) (lf 3539321) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8855446076609772716176)) (node (node (lf 95117487743109) (lf 132507192090799) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617059360903) (lf 3293463) (lf 100617059360903) (lf 100617059360903)) (lf 140200686117023) (lf 66526963769369)) (node (node (lf 936828446616682632) (lf 1117028512710705334) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7449468943) (lf 3522871) (lf 7449468943) (lf 7449468943)) (lf 127007486173319) (lf 139103053766813))) (node (node (node (lf 1543577607) (lf 194620672491620) (lf 1543577607) (lf 1543577607)) (node (lf 972878684850667656) (lf 115457138711701987074490430) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639127) (lf 3162467) (lf 12416639127) (lf 12416639127)) (lf 61029271330887)) (node (node (lf 2885787659) (lf 109412288176133265261412394) (lf 2885787659) (lf 2885787659)) (node (lf 86441664369572064459407374) (lf 3252619) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845856923) (lf 3359103) (lf 16845856923) (lf 16845856923)) (lf 7852433429)) (node (node (lf 17043571204107) (lf 1974385) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416524453) (lf 3490077) (lf 12416524453) (lf 12416524453)) (lf 4362575929) (lf 136903761928345)) (node (node (lf 10182981059645553156100) (lf 16712114393) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1071961176664227982) (lf 3375425) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 119310502125705) (lf 9298167940976408625308))) (node (node (node (lf 13355835527) (lf 1892455) (lf 13355835527) (lf 13355835527)) (node (lf 102815008792731) (lf 70927023841377) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542185) (lf 3244397) (lf 35737953542185) (lf 35737953542185)) (lf 131405532717199)) (node (node (lf 11476885643) (lf 62129722662957) (lf 11476885643) (lf 11476885643)) (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 1671244) (lf 68723570810909) (lf 68723570810909)) (lf 7986683991)) (node (node (lf 81604190059559036492267526) (lf 68727329169461) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 10994736881380318601226) (lf 3309863) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55531042086981) (lf 14832853195)) (node (node (lf 47830836387863) (lf 140204713140459) (lf 47830836387863) (lf 47830836387863)) (node (lf 7583834157) (lf 3342663) (lf 7583834157) (lf 7583834157)) (lf 12175328519691929477130) (lf 69825364418591))) (node (node (node (lf 40133852209157) (lf 16712081639) (lf 40133852209157) (lf 40133852209157)) (node (lf 33537050976269) (lf 70926620958785) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107875993) (lf 3277173) (lf 101717107875993) (lf 101717107875993)) (lf 114912858284177)) (node (node (lf 42334217707533) (lf 62129856897071) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026919682362613892) (lf 3375377) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823216705583) (lf 16577650839)) (node (node (lf 113810124955783) (lf 69827109511223) (lf 113810124955783) (lf 113810124955783)) (node (lf 7315234829) (lf 3260721) (lf 7315234829) (lf 7315234829)) (lf 1630279) (lf 68725718605853)) (node (node (lf 118208171532423) (lf 68727732019293) (lf 118208171532423) (lf 118208171532423)) (node (lf 12483739828) (lf 3359055) (lf 12483739828) (lf 12483739828)) (lf 59928551710789) (lf 122609976598687))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cca6b8cd7119c93a3e3498cdc9d1b0f8c66a4e8b99a2090c14c4e8980d216ea743ccc1168514761f383d519aa147466c4e8584aa361273cc88513be286c4e0896b1cf13a0e643898c9d03113c73fccd5062e336273ec991108d39ee40a8c31186a2b7c5688b43164e2ec273cce730a91386e6728ce707c6386a73bcabd000d39d65408e3f19c9147628e84910a9139ce289851907fd39c666a8e6f85de0e426dcc8971b7139b6495894c915f22bc4ee4e39800e096471c8abc9cd72af401d80069247247449188469cd3339466e8ce11a93253448e89231a912cd65658b349763077415e8425044d139e5d884e69ccf0fa41ee8e6587a2398e1f18e5999ca335c66c8cd5071e0e441b282f31cb139866458c0e83c307841134df39be6207272fc9290a460ee272ec3651cb7223c72cc883108d395e25582589cab2ffc6608be09ca7178c3154e219c4206fa728c52312520efa727ca851c89393638e871f1c9738dc66e4e4982ae0fba723cce508de11ac6b44e459ace3354721c3cb1a863362720c089044d38fe2358e1a9c0724847014e3d99ae335417883909c7722646724e3999162cba71bc89719cd38d671689b69c671a5c66e4daf913a36ba718cd3919a938be5c283f69b970fdc5c28b89156e2afc5858b2f1b9606fa13bc27719a2090c0d380e7053138b620886bf037e2c2c55b8b8518160fdc12a86a69c5712c45084e2996222d2e696800695af2b5c5a54d41911a3502713c4f303ca0af2712c6a71616328c6054891924a247c4484e23847210fc1204e2187ee2c2c6518b849c3f249448f88469c3b02ac66a4e1b91323352616cca71859386666a88991c2f0fa46724e1583b2089a709ca251009384661e8e070a85383e37f86f705ad383661b8e0b98e62c126eecddd160938261e88cd89c0f2b6c5e44e05956e302c3534d51987235445094db7924236da701c91b108d380656f8cbf14792dc66608b709bff026c0074dfd9a4a20726fdcb2f1bf3322c5c44df78d521ab43da4df598e631c26f9c2271be3376c61a4def9396245a493cce1124e33926f6c2d705b205ac1024deb882228526f4c23b048201541034a8b9516339a6f3cdb319cd1726381881718622b7c5a182bd027a06842e4819c9bcb150c5e38ad7187220726d9cdb31bc70f7c6724de18a86205c5e38ddf987630e26eecc73178936ce44c8db29bb732645934dd994a2295446089f29baf2b6c5b14dd5942628f46e9ccb11ba3330465f4dcf939e1d6412c8b2f157e2e2460783f703621a9a6e6ccb51965372e35182589b93027466e454d8a2e15326e3cc7118e630da6e2ca5119d534966928cb292ef271c366885312ed370e3ae86c30dda1aba6dfc1f51b7e02340b582390dda0b526dfc1f51b7e1bb416b82d50876059411b8dc18132003a6dfc1f5047608e421d809905a605940074dbd88a211b46d582369b770f1466c4db9936e339a6dbc91b1b6b222c4234db387ae33526d8ca3b147a21844c64daf8b7633726d6c45108a609046d5c0a519a936a65088a131096258a6d3c5850c91369627484fb19a605c416d4da3938e21ac6d0c853108d367e2a5854f0a22145c24383fe99ff33fc4a14d9d823e048466b88e519bd366e3f8893902ea1a0c33743898712335a6c0c8f3120236041de4d898416083c2dd45238a4636221e0ccf30bf2038c1e04d9393c2364a6ccc7a30f2e1aba6cbc7f11272294a6caca4d126a259c50d4d938fce294a6c8c1d9034e082c6c7c237199d363649789df149d1cc639287309b17293452a89e31b1314a41ff4a4992ce288a523ca49148e0efa6c3c1a9035a34ba6c2c5570aa634be0038d2f0d4d360e43785a29b0305d46704d7f906620dc37687e70e631cc43574d7d89a213141fb4d7b8aa616c26bcc16d02ce003a6bbc13d02ea0aec3f08ce09ae3020c0428d709aeb226c66e4d7387160e3c50d841d023e0bfa6a5c88f111a352a6b8ccdd1adf226c66a4d6d90d618ac31788c31ad721544234d699aca33526b3c883129a246c448c88f108d22164488885108d24d64978935108d359644c8ce69ac7339c44b88991a9535864a889b69abb28544db8d5d1965357e59c8d5d996a32526adc51d19b135666198d57996a2fd26aac175033d354e59f8d51987632ea6a7c685102a35363e88ce09a9733540448cdc9a9322344234d47929a33926a2cce51a8724a44a64d419102211a69fcc47107d34563c58d150d72302c69ecca318f134ee493894c9a73227466e4d378f2a1aba69ac007158e2b12699c7d3103534c640d881d0fa21e24670867919bd34be6088d2d98ce2b02695ca4d19d534a623c848307fd349e690881c9a4b32d46194d23923e3362690cc331a3f32d459c4d1d929a223c4418847123a247c48d8ce119b233ac3e8815d14ca0aec40d8d1b968633046184d1994fa26da68bc7230e5e1aba68ac7790f0a1a9a689c78b1039344640e881b0f0a33e2687c4ef14da150a35cc6b912c9343608983630719342e2f2862a9a1313b43e382550572341e15d804503dd341622681f7133d340e36a841f12e9340638d89ac8637335418d8cd899ff2374468883e99fb19cc2b7866719f7179c0074cf98f861f243534cf78e3616c267accd519ae0bcc1c84cf381ba17e2678c6670cde03742fb4cef936e26b4215898e99db16ec2d880430b25) (q (ReplayFast.packedGroup 6 0x2adc55f8ac7162e2e1457a8c8107ee13b41eb810d000a02ec71d8adf16860ad415d86e303dd38ee6588da907ca0f2c4e78ce519b233ac3488d429bd31f340f382b89b7f337c66e83e5065a33942dd85b90d0a33842c285811b0922763e984fb05fb227440c4233999e33342288ce319b6069c1198a8114f229fc5368ce519d2339c67582fd0eba1d843b18dbf1ae60ffc29284c11436294452988c512ce39f26b9c96b14350bf674f86af0d9a222c43f884713be286a119cccf199a114466d81a701ce08cc673846d1cde335435586ad014a09043a085c71b8108ce6678ccd19b6039c11980a5033a05c466c83d31c7508ce6678ccd021211446718cdb034e039c66a84531ae60bf46f4875d0ebe1d8c3cd8cdf020e335c74d83cb04653a6e11d824103e60264007816501ca0d8c73ac3cb19b137a60d38451199e3a7c3b9840500361abc75186b10d861b343d680b9037a08ec12089c719be2c2c0fa8069014e21b455b8cdd156a2e1461f800707ee20742508c3507fe2b445f284210b7616e442b85550b16211c455883e85fb33546678ccd021209d466d80e705fa1aac3df8de91b8138fe6e3881c9bd31a441f28ce49bb313a45294dc19d3602340d242fd99b6335422981a708a2333c6668e9f021209d4202801b0d5e3a8c35886c30d9a002c05c81bd04762c2c58781f5156e2afc5c28af507ee128417e83fe9ae7336c66a8453034e11446678ccd1d3e042413a840519c6006c38186b5047609040de81f303ea02640538b0b161e003c66e8ab7157e02e43828b8518162bd41fb86a709421d241ff86af0d9a271c43689a105fa1eb466f810719ae108442b884713be0dac6b942fd8036069c3dd85fb021a0ddc210885705f936ce1b28cd88c4320fc5858201994630fa0fdc39119ad042666881a701ce188466d8ce303f611bc6738e7519b608040fd846f19ce0a8c66881a701ce04241fe8e3f19ca0a6413980df07be1722085c2b51a362072084cce308aa083410d846f19ce11ac66a81090d5e09dc3b9897719d6264c10b82a319a2333422881a701ce042c71f8ce5053237043768dd91b660ffa6ecc3fb12d609cc21080d9068206726e0c9c712d60ffc1ef8729897617261c78cd68217338c08486af04ee1dcc4bb8ceb13260a8c6688405034e039c6fb85fb0b921ca43768cdd0532042c1398db3897e12dc528410b84ee006c05c810b15e22bd455b8abf156a2e14587800707ee06fc27686bd103a30c461a8adf15a22d0c5f282b5009216ca6d7c66919c1265e44c8de292ef1f4c27d8817113b346c15c45c999a21dcc20284510036069c073897707f60a6413980b9103a042c61a8af515a22afc5f28b0f1b5e1af40df410999a21dcc202827700361ac43d881bf19d22c2c587889914f22adc55f8ce5170a2bd41fb881d09da30c41ef8adf02122d0c05d82b483f708041518cd119c6336c2e48a7914fe33a4673879f03f51726202801b03722c2c55b8b85199a33446678cdb04020a8c0d380e70b9207ec310c763053107ee6688ccf08a2069c31081fb07f21b0c753844d04751886202801b03722c3c55f8af516162adc5c28ccd199e11440d382c70e5a08ec1208dad03f21bfc04c83f70c42271a2e4cce319b61dcc2288ce708da115c6de8cd507ee076405284ed04821b0c37987410b921f44670867f034907ee357872d03f608ea310c00f094202e41ff810b12d617ec6fb431d811a3702163cdd91bd10806668845119c6336c0d38cd304022a0453c8a7f19ca33a467387b10f3e38fc3578e9f199d08066668cd119a61dcc2288ce319b6069c073831d053209743b18e6f19ce3a8c667846b0436085c66a8dbb0c4236cc3d887b30d5e08044cb8893058e1ca42bb889d02e205ac66c800f00720bc41e28cd6913b039c0ce42c7913a337440e8c3515a22f942dc857f0e020b1c0ce4db3999a334412e81a708a21d8c7378ce71d46333c2358cd51b76039c6748db30f6a06740b88cd907a606943488ce49b6711ac66a845519a21dcc202827700361ac43d781bf19be2c2c5878899156e2afc6728b8515ea23841fb84ef139e131c74e8db3017e0422310c29904ba36ec12f876307fe3aa4310896b08420bd40ce8dff82d6003a310c3ff1b761ed40ce8dbb02d6003c17a80390c4206926ddc08f1bfd08ce66c817105aa08cc0ce431d99a2334c2288cdb034e039c675829904ba1d8c12f8e6f19ce3a8c6dd8ccf07fe11ac295899519aa3a9c35788010402294452a844f11820c7444988469d4f1b0c3d889769cdf1144237846d199e33546de80a503ee09046ecc6c30d5d36ee0d3829904be1d8c12e84511d46333c2358cd51d521abc6ec8dbb1cde335a6ecc2990ec6114412e8ea3199e11ac66a87b312d638fc75384209b77264c4008dbb1bb13aa636687af08422264753c89d068206940ce8ea582e61a6a751ce9f0d5e1b0c11d824103e637026ddc52d1b753a861ef83c519ca3364494852d14a536fe6df81f50a5608ec16b86c30ff61aba439ca5114a621cc6824e9f8e5a07dc11d4e9d942612cc6588cc117513a6e0d081a502ca370274cc87f1b69342e6858ce09d2f0fa41e883e3112333944a68cd91122335270cc46f08d638646734e958d7e26da749cc9d165730ec5954e9183be150c5df8bc315be2b445a18b27057a1b6c1134b33985e) (ReplayFast.packedGroup 6 0x264e4c98cea957f338c3b98ce9157e09d407487bb161e0fa453c8405003633940c88e970d1219dc66e8ce10e36207461a8ad117ca3282688c7cf147d32862dd85b90d7a16143df4b659106223c423891f06ca0ee419a838c961f359470b4abf99c633a43b98cd116ca1ebc3ce86af07d21b642fd8405003606e45878abf18be2c2c55b8c0b170a339444c8ce708ae0fdc2638ce514f2223c441889b108e3374455871b103a30cc61a8acf15a232cc5f283dd1942274435386bd032216ea650ca111426212c4784b659c2e101400d81b916162adc55a8cdf01da001c6718c3f19d229e43b9889919ce294644788831136211c66e88ab0e3601bc40e8c3515a22f942dc85bb0b16155441f49bd817e3a3466d49979072246243ccdd1177d1efe71481bc8a7b19dc2f28628817f336c05f823388de11ac6738cd501ce08ca23bc3f715962e3a119ccdb1132221c449899719ca211c66b823305fb0f4c66c423386ca0e3a084cdbb06820dac1c640bf8212338c66d82330a7a335405f8a8114fe359467240bf999a333c29e8cd5014a334c3b9845101ce02fc17e86ab0d5a1d243ae875f0ec21e6c66f810719ae11dc27484fb09ee33ac66c8a53126a0bcc1a283ab071911de66a80f1199e0294669840519c609dc00d8b6519ca11dc4d184570f7e20741e98c3119b22b7c5a189770fa61f446758ce102ea24e45268a530ce214a443c899e92ef0ae415d8045000e2ad455c8ab715762c2c58c81bd0d4207ba23bccd519a6333c2028451034e339c528881d18622b7c5a183d319b225dc23b87d30fa233ac6708939137a293223bc2b9057610a40228477000e39f45d0497799a608f40ec82b912ee0ad43e88ceb027a33846ca8939132a19c4031820696cb333c052840508a2338c0d3889919ce1efc68e8d310d2e1a14618874119c22b7c11e87d11686076415c42fd817e3334667853d19aa0294669877308a2338c13b81a71a2234e43d689d90d5e339417e8ce70a7617ec6668ccf014a114413b801b034e039c1e98cd916ca20746188adf16862bc474f82bb0fa2338433c8d5496cb1c0c38d823d19ba1bf434585cb033e15bc6bc42fd8ee61cb45b28ca1047a076417e4d3999aa338c6698ccf014a09d43b9840508a209dc00d81a719be1edc07886a90d621b0c0de823d16162c3455b8abb156a2c5c5c28c0b1746001c01d8207084611dc1fb8de916862b7c618881d10321f1c3df410b8dda1be411e40bf999a333c29e8cd5014a334c13f82750ee6338c13b801b01ce33a46db87bb017e1ee435687490eba1d8408584f30852115c6738a51103a30c456f8b4315e30ae415a87d1027a338433c819e94a310147518d38821709dc6718451199a335466780a513b233942fd8cd7080a006c0d380e715e2042c23b89a30f7e20746188c3515be2b445a18c9707a633646a686bf135a25e45288ceb12ee35dc0ec819f047a1a2c3a04a5194a2293429183af05de0e326a6c277003606f45858b0f156e2afc6058af50d4e04343e680bb05752bce17880388f7f1ad43838d6a821709dc00d8ba117462adc55d8b1715e62c3408681bd000a02ec35086b503de042a05fc5fb199a335466780a519a61dcc202845104ee006c0d380e70d521ac436181bd047a2c2c5868b0f03b22adc55d8abf170a302c5d18af5021a02ec05f87bf084613cc10382b500b62d0c0cf8adf0cf230c46a688188f7f0fdc23b84ed056a2d0c5a28adf159e30c45d584b313a2207438386a68f771efc35587ba9b6f334c6718d1184ee041c66f8de313b31a4444c888f1106226c673884719ba253438d891b1a3a13ec675453d99a633343b9840519c609dc00d846d08a627646738a8114f229b429e8ce519d233ac68887490eba1d846b9889719ba3a8c6da8d4f0d0a30c46708adf0fa22d0c15d815d19b224a42918a529b6b36dc4a64d11999e09d42028451003634443db86b10d861b340de89c7161626444ca888b156e211c5c289df07ee35cc25083fe9a231eb4357872d0f5a1a443578993138e259c43f8847123625324ecccd3199a1dcc00d89d90e9234443cd8cdf01e211b4673840519c60f941e58ce519b2225c66e8ea3103a30d45688be51b7e2534435891f1b693a8e35a87051ad738940de4d1193b21d7c3558275199a039c6b587be95e3006c27484ed09f613dc1fb8ceb19b22e145c68a53156e2b1c479893915e22c2c6098ce1021a06f43e880c101761ad4688864d1cdf30c471dccc117fd35ae1f283cb19ca3364348894d0c5221ac48f8d6a93b311b46738453199e09d43b9840508a2338c13b801b1c76276435787b70db21cb42fd8b6519420f5c73786b5102e30c456f8b4305720aec74fc0bb008a3a760868e9b800e2bc473ecca3156939be00d81bd16162adc58b8b8518160fdc6848b4315be368e6188818994313a427d84f719d633644c98d8d138e368c50b8a4e96cb1f043e987d119d633844c989c7142e29344968da293b327dc2368ce708a609fc3b9840508a209dc00d86b10d861b343d681bd138e337c585886d01e2041c55b8ab5162e2d945c28c0b1942001c1fb84ed1bd22d0c5a28adf159e30c45d583e5079633944458847115620641ad87d30f8e27642594de989da37a4684cd090d4d38ee13f8275199a1dcc13b801b19d21ee43dd86b10bf606f45858b0f1626))) (q (q (ReplayFast.packedGroup 6 0x3c260c98aff15be2ffc327864d0b063c0e2c08ee69b9f032c6e7496d86c20eda24bc025022e003c0918ccd0daa1b1c0498ef119aa125c5548f04892f1b1c41886d5053a1064355849707fe09cc24087f51e05125e20c83fd096e12ec2a5849712da0bfc1c54f078a96336a782c3e319b53c0e355885312e60bfc50f838b119227d2780c5cf1b093bfe2c08709136e3bf62dc8efb8d6a326a77ccbff1982324a77bc31507ee3bd65ad8ef3994e2e1a778c23b04820154777c025001d3bb6049809f001d3bae11d8cce9dd31fcc4174ee78b9e1744772c6a7107e2bc65788c109dc701bc03d80069dc31fd45294edf8f821f8476eca5319d53b6e4e0885311493b6607380ff03f53b5e34c88349dab219c2dc4ed395722e1c003835307ed3afe75f8ccc9da3334c66d8ec91d9f0f3466a4ecd8a36152a75fccd319b63b2466a8ebf0a953b2e66a8ec98a9e152c2888d289d8f31144b28ac318fd3b16622883e9d87310c41f4ec18fe6338275fc51b1d7b0f3466c4ebb8b02193a75cc48507fd3ade288825f05ad3ad62e785d31b093ace11d8027038a072c058800d00a63ac613883ff0a2e0b4a757c1a1034a05946dd4ead8f5a1e6c3574e678fa613ec15d40a1812a02840074b13958e2c4a729c6731ca500f666d803d01ce399a754c14b029a3aa2755c13d029e33642968929077a0d9474c4ea999c2336433bc6771cd92e3e5c786a715963052753cb8b07ed3a961ff8ea392d6288a57bc00702c62ae46538af69d3f3384724c67719f718bc315802b19f538a65868b029b6b36d46754a5594aa33aa70bc23707ed37fe17784209bd3030405d864c9b6f09a42604dad82ca37fa69ec93119b134b615b8d1b95b62d32685c00715932b2c5644d098b0a16e2499c93319d533e655d8bd898c3149c1ff4b6587ee20fc5c58af198ce3112119cd3d170900f666d8233007927662b485ba932f30dc2dd86b595aa2f9a212c963040320fc1008c7885fb14b440182da850311bc6b24237800e34b45c540bf877a3362021c44d040900f605f8cdb007a010c66683e519aa27646718451199e337c17e8cd3014a2a0420282770036069c0738241046e0764379899718c20a0435a8c3115be2d0c5788ccf034e11440528241046e1bcc2028425170a2adc58581a5037a1a2c358874085fb039c17e89bf814a26f24cbc88711261cdc4df8997108d276666683e519aa338c0d38451199e24fc5b28cd30bf60294540840504ee006c073823703b2318414086b518622b7c4ec819d1686336409e84f7056931860d38d94949f293c6754b658bf6029407382411b8206742e38ea4962f2b146178c46961b2b445f285ba95cb21542bc46979a16337a021cce5007a333405f8cdb01ce010c66f86911ada2532021cce5199a338c34b8cd31b6e2b9466a8ce51132339c53f804295e72d9466c4ae588da339c6728ae519d629b40214ae59d32277c50f4a1996921b6e6398c048d2f333c0d380e7054233440838cd71b821a5c22886db048208dc0ce81f303ee05940078a1919ce1d0423686c515e6335250cce990e6e26fc4cbc6af13ca286236dc0a5063a33542368ce71d320dac1c7403d817e338c66d8ce9007a338c6db828114f2333c666840504ee006c07383e50a760f7c1e98cd519b202944de8cd315ca067c35a8c3115be2d0c36d8ccd04ee006c0738cdf15e219e474f8ce10fa20aea36dc01b080a29e414086b5186e2b546388c33159e32cc6188adf168609fc13b80f111c2285450989430d7e22d40de8b0b16262adc5638ab5162e2e146058c611902001c6d6842908ae0ad415c896302b21f4c4cb46b59032207436d87c70d6a35aa572c13d02ea33843e888191a360aea4ecc241034a06742e381750d3526f60b8819c807b33a466d8db719ca29e401e8cd30087339466682770086337c4ec8cd508da0f2c6738cd91d32247c348894c8087006c1408ce5137a33745728ab704ee03c4083804295cb10145728b0b037a1ad435e881d186a2b445f28cf90b75010e67289bd19ba2ad40038b0d0d6a1af440e8c3515a22f942dd80430b612c366058b85162e14ec6728405037a2c3455d8b7b1a1220746188adf168636b421484531c920ad26d6cde907ed34266058b85162e26f466e84050e0a3a8c38d87c719ce206444c8c3119aa2b7c2298b431a120fda01ecccf199a039c6e086970d221a1466e8cdf19c203c41408a79199a101400d803d156e2b9458581bd0d6a1af440e8c3515a22f946508cf98b620cb4021808a807b03c41408a7900362ad40038585007a1ad435e8e16807b03c400d8ab5000e16146058b8504fe0a0453c840519f220646188c33186a2b7c5678ad117fe32cc5f28dad194216c401e86010c9136b620281bd16262b1c6408a79199e069c3818ea30e3636b46d489d107ed386650888af1429385e40e85b11bc730d46dfcc9917c936de0d380e71b2b0a8466849bd9136225c66a846d19cd109621284ed07ed02fe66d80bf1c3226f26a6c3bf077a0c5c1b083fe9a7315a468ec0071cfa2f3255fc3f70bc22e246458bea94a30bcc42349bd99c6336c05f89bd157e385c3b984051132339c53f8a5101fa03a466f8a7f0036226c66e871b103a30d45688be503223a5c6508b0f8cee3382528cce70ee6006c66881b90f662c2c66f8ab701da2ad461f8a51000d) (ReplayFast.packedGroup 6 0x267a75fca731d7d2bc635880fd19d601a41a08e5b071a22ac72e8cd9029e244c0c98b0315a22f9476685bb0aaa3c244b9c83f15e225ca7accf570e66199444d800b001a02bc34c81131e813d5e04a8665113620dc34c868d06823cb672d838b07220dac7768c2c9e3f13e451e4ed3805200941c6454d88f215326eccdd919d530b60128b2302651f8e35387e3185a3032766c5830b713ac64738d438aaa1862591c00d015d19963558f1f1d6202d434c88370d561cc467386c70e0620cc04a8cd11a861fcc3f88cd30cca253255dc6a71822319c0ed8ac1000d19966678ceb0c62337466a84710f8202d4358806911e6248c49586651092336451181a10a1233a40128a5b01663c3401d8cbf19862b7c5678b2317c2324c5d58229044e26d40d581a903be07744bd8ecd15762f642c985b89d9b142455c8b871da6001c1fb8245139e13342594d439d6202d434c88370d561cc441986a91a863cb44528843129a3b344078f559496152a7a9c64f1caa16e27a8c5830b023c0c7738c011aae1852766c7f51d9a24f27a7c249048a36127a6c5551e2a18647a5cd5717c53d2601483909e8f296c7818bff180a2b7c56a8c931962331c4da8a1314563c32781c64d1e06193a7a2c1270c5d350e66d8cd51a8639d2796c86b1299350e7588cdb0d5602d434c88330d52350c04a8cd11d62333c66a86ab016a1a6441b873119ce11c436388330f821ac43fa817119d6068401281130166015402b894d11e621ac51188a519d2212426c8f259e4a21e26a1cd43101d3c96274896d04e20b4a758ccd5012a1ccc41b88310d321a046668eb11e090b3616682cf077d3ac635586a91d62203c759c54f090a39cc2a54a1d943a33a2758c0b10e661aac2a582d1059e144475884851d653c864798e0310923c22764cb8f1af91b862c086e10b7135963178cde94a32234701457199aa149e1f18ccc892f0efc66c42a1956a001a140c5551e29098e005800d0165074608d85e71e4102c6005800d016102562b88f1d012a07443408f331e4a20da0e8c5711e3a33341508497012a098c012800f00ae01543558a5103a20a4436b8f25050209cc25d84b7076e152c6b2428185223c74666825f1d92336c14082db10423a5a140cec919b60f4466c852707fe0bbc1a1842083a307441404d659c12336a0e8c2630542009400780550ae20b4c78e8ccd1e5a025414e81c503a202d47648cdb07a2318666c85218a423182140cce10ae23c7466682a11e5a337404a80e700d2334c0a6829d034e071466780b50502064c5818ad1164e08a43908d6494a33cb45284481890212341ff4f2d812a1aac78fcd170d2620da6eec5431bba064a528c2a1025e0094572409584c60a84012800f025e125c5288733038a025478f4e8d95b62c22528caa919b6098c1508025001e15c478e8ccd14a2025c7464f2b877619ac1b285f694a315c478e8ccd04c60a84012800f00ae02d478b8cd91cba24961dd891f124a29441c542a18ae23c7466682630d563cb47958aa9104a336c150838f053e073c0e884bb04e6003c1ff805507a20b6c7a1c52719b13cae7958ccf038a0a82795cf2d0d2615c478e8209016a3cac66d854b0a9e0a7c25b8d289e7b2f842d94f2b8ae23c746668f2d0d26082479580b4850311442a782809e5b3cb479e8f41929a3cfe1a0888f1106211c462838c8147028c04b800e9e7b15c478e8ccd1552336c7968f2b9e6e223c4418f2b108d3cee1dd8cd89e73232c79bc34107193cd6799888f0682220c44d8945108e0e34465866b00b2360a799c88f12462532140c28119b53cc65548aa319b611bc6734f2f8cd219bc46185f69e5b15c478e8ccd1e4a0a840e281cf03a202d4446888105fe211c41b8aa919b60e34795c3651c113c963558d170e6602d278ec1231e3915c61318053001e009c01282a084c71aac354800b022e098c2b886991e3a0a6c6d681690d9220dc4178a91101d15c608b82631e4a15c2794c2bd0576076c71c4abd99162af2793c95114293c960e2829a8ae300340058f25015d098e08b82630ae20ffc0e882a08ae3045c07085711e431a34315457187f2045c06c8f1d001a002c79085711e4b226c05645718d56345c06f81170016125c0e280ab0dae15c4791c2ff07193c86006800b092e02bc39981c51e3f2b9436b4f1d8d32068278dc907121a20fa78cc8d5016f2b0c76240b5816e002405a4497892e1b541504da183e22d863538b19162f329c6064ac7907e2c5c003487994ce150c43c8f0c956f1dec4e68a1092e71f543ed86a6912f05343f08f08892f09d4358806901ce009408b812f0246003c66f8ccd0076125c6678b61068e225c6738da119ba02dc39088531106211c45588c506ca232466c8f17129a287c340897319c210040a7819315fe2c0c56f8ad115d22c9c5f285b90b76160c2c085550aae20fc7738c3f188231146238ab715762b0c5638b0b1632304456281bf0d4e001c1108229019e10a412981f09e2f2aa41e88cda9b43025c66a88531102211c1b28ebc912f226444b80b696c3009408b800f00a6015c6d08b6119b13c5639085ba9d9f216c20e8aa3153a25ca6d0c3bb124a247c6d04b61824633345b08ece9e27107417f4b6186820e2a565cacb16c13c461fb81f11e1f2e1c6538b189e1b28f451f89cb139a3c2e4be897b1dc9)) (q (ReplayFast.packedGroup 6 0x3bb46ba8ce10776334c27d814d0fc2150c15e845103b208ea1ddceed06c605dc4a2833b077529465488ceb1546339c52c8f310e42150c11384e909f6076416bc2d719a5247e05a8c2d1e81226e55488348c5f296c78640ad812a207c3e087a119be1e9466880fd013a337435880690fe21fd46708cd3029a3c844a6409d813a3334056805700a6025c66a888d1102211c2b88ebc815b025404e8ccd015a33846a48aa9103e336c44d89450c5d226e1f183d119aa33640bd80a28c5f17043374195959e090c59c828a815b025404e8ccd0d9e1b0c31881951d2e336c317894d10d6226c4468847059e231476980ac859f1aac3548835101e152c28882cf0a2e0ffc242823a832b02746668aa9032a336a332ce1d199d06561f18d6e813b0254048809d014e003c66780af19c219945548f31032919960898527015e1aa435586c30c5e203c41a419599b61e9466886a91b3233a426c87a119be1ac43178ceb032a38da317ca9114a225320caca730226149c6698773032a1f8427d88791072239c79c452782ca06820cac113122633640b381a0812b06542938699012a0682055c1df0e1a089a04fc8e71e4d02562938195015633843328aa919b62a8c673809f19aa11b404a8069004a049c0898cdf001e0c7402a80570122333c66e8ae50d6229645548cdb1546339c54e8ce9152233ac66884d90f261c844b98cd90076039c4a2872119a2296435583bf077613a425a854304e22f045e18acf15a22ce45938be5192e0a3c14582270b7626dc0d386e11e9e253c66986d710460b522b8c91f1e11149e3328aa919b6027c2b841958cca2aa466d809f19aa18bc346852700a606547a2862b00560374007462f815619945548cdb1546339c04f8cd508da02546688a9d19d22a4452c8cdf03a20f8c66686990c5d36266e08cd28c5f33843178cdd0f2604f426c8ceb0d621aac3548069077a334c40787e109f620bc2a187030e662efc5e18ccf15be2b447488b43164e0aec15e822904ee15d2317c6ab0d52345c04e882f1b5a203a2bac1db17862b445f28bc1159e2ce4147828b1e9e36221dec0691b5a05c46e0809d19b2333c66e872112e5074601280d1032a04ca055c1d10156014c00780251e91074605586810cca2aa466d809f19aa2a441de8cd912560744724800900ae01641dd83bf0cde0d843f9853107f215d409385268aeb18bc1c8857505fd07461de8cd9125602ac34086651552336c04f8cd50d562084007802503a2149a410c05700b23caa1dec6651552336c04f83cb19a9074634081a0815719945548cdb013e335454886ab03a239d4006800b0d0224ac0bd8363077a0eec22183251082211443e8cf10cd61fcc06b853107f63c8a04fc6651552336c04f8ce10d023cdc6668821199e02ac776809307a233646bac17b0d523cd435480d71b0619ac4958e089043025466886651552336c04f8ce11e6e33343408a9119d62a8c67380691aea337c0e880a319ba1c84724803b00ae014c02c88211e2e13a427c8cd912560efa78bcf31153a33a45548cdb09b229642a18bc315a22c9c114822703523cc45548cdb153a33a426c8a590a862efc56f8b430d023d7c0038f17048a04fc15d83d10f823364495866e9ebf039c7988aa919b62a7467484d914b2150c5e08acf16721ac45608ac318223c5c0ef86a71ebb1dfc7adc24905153c5e3408cd30fe625143374e499dde39226bacd75012a33443328aa919b6027c6708f37199a17ec79882090d022a7467484d9152233ac52c86a90b4e30b478b8cd91eb6150c27d8cd303063cd27adc09519a2027c67080691e6e333407e82090b4e17ec61686810d522f1456a8b05032604f479a4f378d0236ec057c11302d2068204fc665013e333c798809519a22a7467480af19be1e4c5548cdb09b22a446758aa319ce296435880691136337439089731e6e33627acca11144e26c24b9c91309f2150c5e18ad117ca3b3479c88e711aa25cc43c4f579b76044c0848e5a9e73150c5e08acf1966284c50a895110f21f6c2904f379e7233346dd811306c63cda79cc09f11360254057818b185a0d0472e838c9647002c591457997f231cc65c452193962734772409f812a334433280af19be2aa466d806901563bb4052809f199a03f41e88cd906c614844a48579032604f41dd8333071515e61b18cdf0e66334454e8ce90f262aa466d84d916022b3c59c828f034e15e41c54ecf935616ea6fdc3f71bf6096a2bccecf05e615e436b45219dda01a43328aa919b602546688a9d19d213640528ccd015e337c05580fd07a233641b1809f0e661e4c79c8ae50a42064c5808acf16720a3c0d386d71d9e0e2a290c0a5199a1ccc09e814d07760ef466983370a42072c41782cf04753ce64a28664815f1a340578ccf1dda046c41040af8d1a1994057833b1cb62084012811b024e003c66680531e2e3364784c3650775208672d8f390c5502be33282090d1a18c45548cdb0d562084317862b005615ac46185f919e600340d080ae904318c4355811b024e33341e88cd91c3e247c2ba85f90c4d199635586651eae1b1457888210d1a18bc313894d0236230c2fc4af18d023cca410ccdf1eae1ccc35587310e0602546688665113633747ac8dbb199a30b47a086811042338457889470d520d044418e5b071a23245268a53088e) (ReplayFast.packedGroup 6 0x33a43cf8cd08f3b337c3ce8cd08f53337c66887a919c51ed64fb88110bf61ed23ddc9f704ea20442fd87ba8ffb33ac3fe8ce08fd733843f58ce28fdb33ac3f68ce2900333ac4008cd28fcf33ac3f38ce2900f20441518631100d08ee3188811144a0a8c11d4e13902218c470948099022289415188088ff3334c3fc8ce08fff334c3ff8ce090073384675880319a51fee67587fb19a5290e5218cea8feb338c67587f519a534366718ec119a51fbe66987ef19c51fa666987e919c520de41b8ce2905f20bc671482d905a338a41ac83519c52abe66c8ccd1a1a335a3dec9f704ea17ec3de4aad93ee268c29a8a25127e2ab2553c9f7144a14d440889a3155d2a3e6738ceb151e336a498ccdb19ce2a9c6714805926224dc42342d385b60b4c3b488049e130f8c1eb8123999a048c66b4f05942a284c4aa8eef939e0fda76bc71f08de2074769c9b514a730d4526cc99192d111e529844714993af647188e50f6733a43d98cde9d731ccc39386ae8e771cec6674e9193be24b45294e75906a20dc3f58d989cdb103c0de4e518ece27d21dfc3b7077e23147214e49890e11f41ff4e4390d624ea71bc14d029e334c66c851b0a8d38764be897b0b221a9c58bcb1717b10c5e0fa831708fe113a704c489038609026e0c95312a23c2a6baca9d1b3220ca69bc953035a1c6469b4d49967232d45924d3784523a4c4db4b7789c207ea334c5e70cd12b6e56d8b76990b18940908115001e02442cd85ca985b06b4147438f912a0e3a1b2c3d507c2336466b850f06ca0e2c17783fe982313ec5c7c14d0fc20af25a1c5950cd108e611c8cce960f31d4582cc3b160d2b960d58e1695bf2b444d789ad08d21c6444c4ad5942628544e789cd15a3254c4aa8898959f034477749738f4234da450c843108a22824b6c687106620d43ca8d16929b203403082d2923f06940908dad034522665c783f691131c7c40d480d85a60b6437c820490171e1c52f88188d270d8428783b88aeb30c461a8adf15a22d0c59382b704ee088224fc0530723036c007438f9112211a11dc80b0d5a203205ac47b1d7102c61698cd2813b0e3c25d8298812b025436186cf013a1a4c34c8391016202d424f8029001e015411d8857059d152e0128132893f02743498699072202d466a8095199a20a424f854f1e09127e1f18cdb08f612141ff854b096a0e2a1c8c341012a02743d286990d261e84796438d99b2394467541d192da3362057c54f1a52144c2a540ad893e0fe424e409d815e0e344a680af071a027466a80950d86247c66d8f551069029656d8b2c813b33ac04e80a5015e098c1c6894d10d602bc1c680ad013a0e44012857519ce22940e8884310ae336c2a5838b096a0ebc1ba45759d32222c46282cf07150e46435839119ce3a64462838e872302bc04e89a3114a215c1c840af868602b60568ccd0aea36ec08980af15223d02057c0950aea226467380ad199a0294667809d19ba1e9466887a119be1aa46cc8ce90d6233ac6dd80af19c2044c3b9806914b61c84567894d15523cc466d81a109b2059c4b94acf9b76044c79f497392e633622bac38d0a9e15d2561c247048a385a528c1df157515d61c68cd519b6390c2ba491f925239d23f9cca3190915d666d838d012a1b0c36686a919d6074467389c71d32222c43f89a107f22534462838f0716009417f41d18d5202546cc8ce914c233540528ccf08d61e9466884d9071a02b4666809d19ba1e8466f86c30ee61ac435580690e4207442ba8cd31dae1f043f981a119c2009408980b312e6015402b8cd9129a387c47988491e4915d653084fb0a862f045e18acf15a232cc5938c97013e02ac4da897b0a42284c46a894d107e23cc622887915861f641decc110d4d0e360528ccf015a333404e8cdd012a1e9466887a119be1aa46cc8ce90ee61ac4355806914b22aa45518a91103e3cc466d8ce719d6136439081d10342039c01281130166015402c8f2f19c225cc66c8da50a862f045e18acf15a22ce45938be50516089c12186e10aea0b520e8cccf19ba1c8466884d919be01a409e805303a202cc01483bd19a613ec7488543177e2f045e18adf159e2b445d48cb3164e325c04f8227045226d40ee81ab12f6247c29088d5071a20fc1a38c4515862e2c1fb824709650ef60b983bd19c1247e27d8e910a862f045678cb3013e0eee2908a12814b02b466680950d86029418e809919aa044c29381a11af205a466c891f15520eea48fccd50d561aa441a880f1d660eee1e58cda859f105417f40ad813a02543d287a10d9e1b0c1dd8aa9123e20d405682cf1e6633541e68e6d19b1247e0c5891e877702543d08cdf013a33743d28cd101fa1aa46cc8ce90ee601a466d84d91d2e2a8c40f8ce714a22f045e18bc5159e2b4456a8b39164e2c141458193048604f41dd8ccf1e621c8411381d9054a0b5616a8cd294a3336c74b8a9119d6025440f8a590f4a33443548d9919d213643d08cdf013a03f40c586ab00d2294456a8b05032604f41dd8ccf16463cc42a184e909f6334c16c82db04e201541fe82048777336c74b83d119b20f8c66a809d01263bb46ba8ce1029a0eec6694a519d2e2a4467583d119b20f8c66a8095103e29643d28cd10d52366467484d90f42337c04e8cdd01fa1b3c361877300d22ca459e8b490516090c5288ccf0126)))) (q (q (q (ReplayFast.packedGroup 6 0x3332343ccdf19c61a1c66e469599c6337434a8ccc9b3b338c7478ce49a6334c4666467d99ca337433e8ce0961f33945878cde8d033394671868119c11a666728ce30d323332341cce319c21a0c6664d0399ca38cc666468599ca33343428ce09047208c67149c5938a339a412c82519c520ae4158ce29297252c672494992923392413c82719c529065208cea928b25146724a8b99ca2a2c6754a8d99ce338c5468cea9533339c6748a9919c52a1e6758ce3150e33a2552cce719ca2a9466d4aa399ca339c5518ce2952f33946738a9719d12a0e6758ce7150633a254dcce719d22a6c66d4a8999b633ac5448ce8950b33946758a8519d12a7e6728ce9153e336a549cce519d62a4c66d4a9199ca33ac5488ce2953b33946718a9d19d12a8666d8ce91542338a554ccdb19c62aa46724a9599b6338c54a8cea9567268c681499b934628944cd47479346169c1048746913f268c4fb893f0a6a204455943778b4e268c49f889e86030ddc180413b86ee09d40c585fb027504ce13a85fb031604ca6bcccd91af2333209bc27506ee17ec0c581369b273674666493b8c6224fc512893a934328944d048a38b4e24fc19488a28b47169c2d145a18b4e18c42d045a58c6216924cec9a3144a267249acceb126a33624bac9a312e919ae3358ce099e733a46758d9319c50ee61dc8cd8910b339c4428cdc99e317ec6788ce093e727dc4f949ef93ee28944f7493d8c6233ca1c9c3930c62289449e49f5944a27d252bca5719d5365e6758cd919c2365c671427184ea09c2137c275054609ba136c2a304ea09b26c5cce919d6362c66c4d8d99b233a46c68cea853b0a7466842998532334214dc29b19a10a7e14f8cd086df0dbc66c437386ee0dca1b4c36919ad36ce6d98cd687630ec466c43af875e33621b5c36b19ad0d8e66b836319b10db61b68cd886e30dc466c436786ce335a1bac39306e928865108ce89437286c6744339867233521d4c3a919b10eae1d58cd8874f0e9c66c433b86763352198c33119a90cce1998cd4866f0cdc66a431999b20c6466a432586520c92191c32319b10c9e1c9832686430c8466c431f863e3362299c39305462894299499f9346267a103c2a3040d080e10482a30405081610482048a4733ac2918cd88933268c10485350931126e4d183290412126a1b0ccd906c2335a4f6c9ed19d527a64f48ce884cf099c668426b84d6334a28cccdb0a3233aa164c2c919a514c629a8a25054614c21d6c3ad19b1144e66d851319d50ed61da8cd887670ecc66c450f99b2143c66d451599b6145466c42cb8596334a162c2c519a50b461688cd28a8b151466d452f872614d4512852e8a5b33ac669852d19b13b067a18cd28a4b33ac2928cd28a3f336c669851f19d5356e66d8d5b19d5146e66d8cd30a36336228bccdb0a2e334a288ccdb0a22334a24ec9a304120ca429a849c8ccf199c670466f8cde3382338c67119c1366e6718ceb199a33646cd8ce08adb337c2b68cdc99fb337c6708cfd19b915ae66f856b19b915de2d385fb0aed15ce2b98cdc8adf337c2b78cdc955727dc4d18811144a24fc5554ab1934624fc4088a250a6a2ac26bbcccd1aee33626c0cccd1b0233624e3c9c719cd09061208cce847b08f4667423f847e333a2a3c54719b50e2e1c58cd69447288c6744a1f943e33a2524cce7149233a22a7c54f19b515262a48cda816708242d3832901651a6e40886310bf624fc2d3869a914f169c4d1893f0652229a454c3291346169c49f88a88d3b20440c585fb0b4e18c434e469f902224fc2d385fb03161a7a04bccdd012e3352054ccdd199a02a466a419b833633320ccc19919990cf619e8cd4814f337466680a7199d37266e48ccc8133333404c8cce8ccb199466e409b99aa026c666408f999a023c66a42ff86520bfa452c9a30b4e0ca445240ad865214d44d182090159186e30d8cde8c3b187466f45f18be233822f5c5eb19bd17d631885fb0be917de2fd85f6878318c41e08cd88bf318c42fc45e98bd2337a2f7c5ef19c1179e66f85e719c104e61bb82750bf604e2098c27506ee062c098413586ee17ec0c58134830f18c40c582a3030d06161c982a3031606120cec19d19990b6616c8cd285bb0b7466942db85b6334a0d1c1a3199919b63368ce08afb17ec2be41d784ea075a0eac20903a9074e13a820903a515ee2d3857a8e4b338c3928ce683ff07fc66941f799a607dc667412999ae04a4668412382463342093ccdf199a049c66b412d99ae04b466f411f999a047c66b45f38c6217ec2f9480f8c622894151880e83130e4c31882a3031106860d08ccc833f067c66641a5834a33326cfcce719a6367c66d412b99be04ac668467999be333433c8ce08ceb337c671867519c1046e66f811b19ad045666f81151999048666f812119991a2e66e8ccd0d16337a347ccdf19c61a3c666468999ca33743448cde8d1b337c672868d19c51a466728ccd0d22337a398cce70e62338a3d9c7b319a1187e30f8cde8c4b189466f47a399c61e8c67447b199d21ec466847ab99a233a43d58ce29b3333a46cc8ce28f37337c3cd8ce88f2b337c3ca8ce28f5f337c3d78cd08f5b337c3d68ce88f43337c3d08ce2903f207c67148299052338a311c62319bd1e9e66f8ce30f4e33a23dbc2750bf620443db47b9902227dc13a87b88f3f) (ReplayFast.packedGroup 6 0x33740508cce923f334c66f891f199902d666780b519b53aa66678eed19a939c666d8ceb1d66333a4d1cce319a63ba4670497399be25cc67148a1927e268c19488a084c70ca42d3820904c525b666f8ce312da3372163ce7119ad0a8e66782a3058d353666b8cd91a9a3352752cce519d6339c6698eab19ad3a8e6738ea319d13a8666f8ea919c93a666728e9919cd2bce6728cd515e6335a17ecce119d6336417e8cd299f7338467d8cde9d3f337c74f8ce49b7733346dd8cd4863b333418e8cce8217042c6674e5399ba33847298cde8a6b333466a8eaf19a500f6408853500793a3e6738ea519d121ce67589a3199e21cc6694d838b4e360a29ecce119ca14f466f410999ae33540848ccc8cef339466c8ce10cee337a73ccceb1d42334a6c4cccf1b123332021c209008535566708ccd1aaa33624dfcccf19b2335466689bf19a526f66668cd9137a334a6b9cce71ae633a2739ccdf1d5a33a26d6cccd1b5a334a6dacce51b6a339a69dcceb19c234ec6724db999ba36e46724e5f99ce33ac66e8ce91cf2336a727cce519d6393c6744e5d99ca335c66c8e5d19a9147666d8ceb0a3a339a726ccdb1ce633aa707ce0f19a535166758d4519b1388e7118cce9c9739346724ded999a08246f68cd29b4b33646d28ccc9bef339466c8e5f19d527de40885fb13ee37da1c6c38d19c936f66678dbd199939166758e4519c924ce4998ce0926f338449b8cd8924333944908cea9a7b34f4670492d99c224b4675492f99b224bc6754d239a46339248ecce1123a339248dcceb123633924f5c9eb19d527964f28ce893cf279c67449df99d2277c6754293852633420e6c1cd19a1073e0e78cd0948b29146754999933233aa4c8cceb1322339a12fccd104be334a130ccd104c2334a4dcc9b919cd26ee4dd8ce692df25bc674496799ce259c6744a17942e33a2160c2c119a50b0e1618cd2876f0edc66c499599ce265467541fd83fa334a4b5cce712d633a24b8c97119d127c64fb8a2513e109ce15182728393072466741c1999e070466841c5999e071466841c399a2070c66741cb8396333a0e3c1c7199d34166678cd3134634120f9cccf03e6334a115c22b199d07d666781f519a511fe66a847f199d198e3318ce08cc3198467046518ca233822cbccdd0b2e33824c9c99319cd278667589e119d124e66708cd9127233aa523cceb148e3362525ca4b19d5278e67589e319d114ae675852b19a514a6675852919b1270e4e18ce688f7336c23d8cce891f333c66d848f19a9122e673848b19a91216667848519b51226667848919a91236673848d199d12566738cd5092a333a118c231199d121e673848719b511f6673847d19b508b61168cce846b08d4667449399ce333c2498cda9adb35b466f43438686335244accdd112a3352443cce7110e33524e0c9c119cd222e672888b19cd2236672888d19b9352e6a58ce49ac7358c672487f99ca21fc673488199ca220466e4947928e33922e2c5c519b917062e08cdc8e7f3374673873f199d38ce7258ce485f70bec66b42f399ae0bcc66a433f867e33521a0c34119a90be617c8cd6866b0cd466a42f785ee335a2e5c5cb19b9224e66a889319cd38c67188ce6868b0d1466a42ef99aa0bbc66b42f199ae0bc466a42f585ea3352241ccd50906336a23cccdb08f23352694ccd51a52336a6d5cccf1b563332248cce719aa124466d488f99ca223c66a4d699ad233926b7ccdd1ade3392441ccd5110633926b3cce519d6359c66a46298c52337a316c62d19bd166e2cd8cdc83f307e4667459f8b3e3382048ccdd01223332049cccf01263352046cccf011a3332134c26919a50976668825d19a5196632c8ce082cf33640b38ccc82db33640b68ccc82df33840b78ccc82d333840b48ccc830333840c08cd882f733640bd8ce082cb33340b28cd282ef33640bb8cd282fb33640be8cd282d733340b58cd282ff33840bf8cd282f3334c0bc8ce082e3334c66c817119991e9667187a519a125a6673896919d11cd666e8735199d1cde6738737199d1cce667873319c51fc66718ceb0fe233822cacce10b2a33722f6c5ed19c1179667085e519bd195e32b8ce08cb7196c670465d8cba338232fc65f19c1166666e859919c116762ce8ce082eb338466c81751999249e4938cea92573384672892b19b1060e6708cd90306334a0b9cce1199a05cc669492999d633644948ce48f33338c3cc8cd08bc7337c2f18ce08fef33ac3fb8ce08fcb33843f28ce284cb0994668462b8c56337a313c62719bd35fe6758ce71afe338a418c83119c520ce4198ce28e77337439d8ce2845f08bc66745c38b8633722e3c5c719b91cae667872b19b91cb6667872d19cd1c9e6718727199d1c8e671872319b9345e66e8d1719c516fe2df8cdc8e7b339c671873d199d16f62de8cdc8e5f338c3978cdc8e733374671873919cd1d0e40882090b4e1d0a3a2c2091022268c3a247419022169c4d18740825f334466f812f19ad04966688cdf024a33320cbc19719990e1e1c38cd6822f335c08b8cd08227335c0898ccc852f0a5c6684295852a3342148c29119a10476668811d1999044666881111999046666f811919a11e5e674879719c519fe66e8ccd0cfe338233dcce319c219ec66e46538ca6338232ac65519c119ce66f8cdd0ce633826a7cce51a9e)) (q (ReplayFast.packedGroup 6 0x12ac2a14f1d993e2f2c5968c971932300c64a8cb5184a3c8478e8f170b9e1844323875b0b5609e41144f218b3a366a78bcf17075e14b43eb86830b3a33c278bca5512721f5c78b4f1d992e32645e18c95196a2ce41458543049213a478bc1ff05b92e1655a8b85000e35f4126828a9d8f29f44b28ec718f2328c61f8b8519fe260c6be83f7049e0a2c59b8cc1175212cc27484ed05b13c4e3908a7d186630e465a8c3b1672327468c8f1312ca3b1c63c8ca3187e2e1467f89831afa0fdc127828a9e2730dc6398be7187a3c465e58b2d1dd93c3e3908a7d0e92278450d8a21150e1dcc40e8ed7186630f461b8c39196a2f2c6398c3b17ea2cb46388be7193a346462c8eb9128623747638eed835a3ba66bd82230afe07640334ec792ca31e46518c3f181633fc4c086a69d73250443086190aaa154c748cec7107d31664688943116e1852558c1cd082a0e2c73c83d31b6610641fd8ce10912122c0e68415071639e41e98db303f603541f4838f0e42049c19c811f001e35e46dd812314fa0d1c073841908a20fe41fd8ab11d2228844e4893f13ea1ab43a4876f1dd2068c6f682d50d0613a40ec89011db63bb475c88d10ba2250c45f8c6d196a3162776c8dd0aaa250c6368c77196a2f2c5fa8bc9165a18642a1828304453ae67858eb9035a2cec6ed82229dd31c8401d83d314fa0fe41fd84fb0a62080c1df849700ce18c4479857f10923b6c4be8eed1dd13c2659e8ef198e62fe2776c8d1128631b46378cb5193231645f288bf0b6217646c24ee98e423c2c75c8d7b167232d45f14edb936a28e475ecc971932331275cc97b12fe3c2c41f878f035a31141478c67171635f2748c829034539e6244848b039a10541c581fb01aa039c20c845107f639e45338e9109f20f441ba8123024e22ac4648a1b14422a743b9871f1ade207476b8c33187a30e44bd897f196a2f2c61d8bf5179232742a189b71afa2e2c6338c45107e212c6a14eb7929a0b6c3b482709d23105472e838a9c1b053469985779c1a064a0e6c3df07ae073420c85771cf32a1450d8e7593be09d22bbc1cd082e10541eb84890832122c22883df07ba0f145338d6f111e09d41a183390e42387c72d88c91436288454e894b03461dcc0b88d7909f6207461e8bcb1792150c26a87b10f6604742bb80389cb70fe41fd83b91e7614c40b84e0992f628da6a0c0e70339338650d8a230ec227d266cc6a112fa25944d8499d89de35020e6c3d707be0f741e28d69133a33640e6894519c1350627a84fb1e2133861ef83c507ba0f5c6b4899d19b2073454e8e09129e10746708d6f1296396c73a83451a8236ea73ac33b0345396e38d8a67027a05d40b887cf09f633ac40d8c3d18722f2c61d8b4d193a0af44db81d91b7939466538b8707ed38261e283dd07be0f5c6b4899d19b207346708e091af20bd42104e4983de3c3c1fb4e09878a0f741ef83d71ad2267466c81cd12960f141ee83df07ae38240d14e438cd619b437a8d829c6f1e246f24ce199c238266dd81671a8309d419d8e3699c3252c0d18d79005a06920e6c8910d221a646708e0904ea390c6a08a1b1446279436787b7052e07346bc819c9c870cec6dd81991c6f0dc479d4e09928e22426a0c891128e33846a082749aeb186430a85551dcd350650d842111920cd417a8d791e7533864488d031ad21a6438d86850f9e299c4a7841f12e233ac6d58ce10e820902670ca6719d636ac6704ceb88de2224674ca53136d338612086f31b1d336654289291ace35bc44782750d0a1a646c689df0e3629fc2968d2b0fa2206c61c8c3b193a286c4a78ab3136e287c237875d1b56042c403499d87be0f5c6b483dd07f225e44ce8a851ace35bc43682750d0a1a644cf89df0e3629fc37b8e790fa2206c61c8c3b193a26b4669c94f143526766b483f910da2672512ce03088d22a620f86d503a9229e4548841114d20461ea83e7100b3c1c2a7850f1a5118c6670880519b10b4e512863110220b4c6694cd19e123342223c44719d5338e75e8cd0999f333c75c8ce299cf33846748e9119d533966708ce91cea338a49fca251ca10efe318893f19b228941df4cdb99ce392466d4cdf927e28943188e4299ab38dc66d4317999e335466c831719a533766688ccf1c12335266bcce519c635d4674466999be19a46704ccd99ca350466e4c85999a337c6428cdc871f33741c78cd486cb336c1b28cd486530ca478942cf86520b3a2d3c3290b4e3b6a04acce519ae02546714e1f99ca387c66c4481999e1204673489b99ca336c44d8ce2814733740518cd49687334466d8eb719a5248e6718cd119ae333478e8ce48bf733845a18cdc8a9733844918ce484eb339472d8cd4831709d40c585fb0a953afe0c58ebe964733842fd8f2e841308240c585a71645380e6758e0319c93b867788cce813b335c04e8cd0901b08244068cd2929b08244a68cd298c331846694dff99aa37fc66b4db79b6e334a349ccd919b61a4c66b41d183a2335a492cce519b233544928cd69d97333466a8ce51eae335a057ccdb19d602bc66a4eb399ca33547998ce095e3339466a8ce115e2338a757ccdf199a3d1466b482199ae336467085fb10413ab66698ce31dc233aa2b8cce519ae15c466c42cd99a60b3466c452799a6149c666454d99b6334c2a68cd49d57336c7658cd28143) (ReplayFast.packedGroup 6 0x351c34886850f6e1aa436186fb1e7621c442388a513be26844e346fb9446286c3b087b70d62387c20083fb06c636cc0078ce1108e3a6401d885f064629fc38d846d092e2074274852d186630f461b8c390fa232d45e58c7318762fd45e48b4d180a32742a189b7136a1bec15c84370dd2263c6be8ef3190d1bee13d86fb148a18642aa8e9096c712741f183cb039a0fec66881fb0b92107420d82f905ee0d8c6d98a1b1c3e35e40078ce1108e278419184970a5a09cc14c449d87c60f2c5588237039a127466881fb05ee35e44a581a0893b2a141fd849d0ee61e24093869103f617246b2841d05f20bdc6d9857b14421aac4fa449d952e11b438d8a8514b21274093869103f6172416f82f905ee0d8c6d98e1f1af2003c423819f0076217c4388069011a125c274881d1dae30f44bf8bcb16c62f241978543062a3bd46be449d952e11b438d8a8514b220746198c3d186e30e465a8bcb18e630ec59c8bf517922cb45f38c9d136e26d44bf897b12fa33644a78a9708da2a1452c8401128a252c45288711cb60d8c5c382f7070e003c6bc803b033e125c034808d09d216ec11485430aaa09fc24e4b879cb60d8c1fc83fb03f61084073811f034e003c6bc828f0076125c6be8531170e329c58c81f104462b1266cc94f0802212417c81fb155e1084073811f034e003c147803b1afa12745c586190c22319c4588ec49563073466c8ab098a722346294cd987ca0f4c64bc2ef071631c66d9838e98a70f2c1f18e1f1a06351a558cab11add311e6a38c43911a387a558c1cd07962ac42e48db319992e162cc866e95630f8c68183cb039a0cae08f8d790226003c04881a2846f073420c841503f60e2c11b83e507960f8c6688db3024e2ac41958ccc95631dcc3c48a9d14450cae0e68415046e0e2c1e58db307ca10641fd8ab119c2296454b8a9d0e3620746ac81cd082a07ec11b8cd107ca0fec20c838b079636cc5588ce1153a2a5c38d8a5901aa0f8c08f800f0076049c073845108020cac40e883b186630e465a8c3b167232744db89b512fe25f424e86191162184224ec5530aae259463c8ca318162e14353432b839a105411b83e507f610641c583cb1b662ac46708a9d152e1c6c52c83e308a20cac24e87cf103230e461d8c9d136e26d4425897b11de20fc62f8c8b18852ffe34c8a9d1a8d2fe65338be592f628fa24ec415071607ec06a811f1af236cc1fc86851d321274562c31d03450cae55881cd082a0e2c0fd80d5046e0f8c08f800f00760f2c6bc81271b660f9407384510802186430a85cd065624ac342866b00b2068a195c5570aa615541f285cf0ba636140038581156a2b146518c2f18f2311c4b2883f1e36261c74c8a670e12336477f8c9b06562c9e6398c5310d12ac60e68415071607ec06a823707c6047c007803b079635e40938db319a20f9407384170832114420083f9150a393c4948a1b14461a1434c819b13c21edc74c8a7f0e36207435886c3093a30cc61e8c37187208e465a8bcb18e630ec0ec81f300c22fd45a68c05193a1f4424b89b709d20ae412286fb148a18642aa855712ca001c73e8c78948b212c4b288ef18fa322c62f46fb8ba2185430888ad1e9e16043234237839a10541c5834703f60354073841908a210041fd848b091239e453e83e907a6047c09181271b7636cc6bc800f071e0ce43908ab11e1e09c437d8237107a2344319881d150e286c51189c91b321b6479085d10fc623dc45f8bf31982315a319cc33186e32d46398bf518e2316211bc6fb0e420f4c1f48a7d0c6623cc4a0849709d214b411b881d1dae30cc61c8cb518762fd464e8eb91a3108de37d8721007629f45438a231b321b6479088fd0fc62ff45fc8bf5179631cc65a8b4117922d345968c9b17c6150c4da82371dd209e415a8645057108de1438245046d1f8e30c85531ae918ce37d872100760f4c1f48a7d0c66250c6368c6f18e232d464c8c7317ea325c61b86190c2a346440e85550aa6155c5438965144631e46cc8ca31e422ad42e980068c671bec787872100760f4c1f48a7d11ba18cc6368c7718d631bc6388cb51796330464c8c7317ea2cb45ff8be5186e20745438a1b1446291c6cc86d91e4229146bd87e2948b15fc03381d90446089c0d68f108c67237437d872107a629f41a3863317fa2fe45fa8bcb18e632d45968c3719362f8c40e8d19136a2a1c50d89c9148e3bb476346fb8ee61e245438a228c672374787872100760f4c1f48a7d0c6626d476b8c97193e326c5438c99179631cc50d8a2318062cb45f389c9148e366436c8f21164e1bec77482271e221f8e2d885ff0c8e192c5228d8502a61f8a522cf211e2e1f5c5228e0e9e2316ac2c18ee70c213ba60ec820b00ce33fe2bf85b88df73c8436c8c9b18e62f9c64f8bcb165a325c64c8c03192a32d459c803b050e088c0ec80670afe1bec2d88f1d0bfe3614061864a964f326c6398be71e22327a319cf0f0e4200ec1e983e914fa3c4c40e8a871436288c4e48a471b323c8467f8553035a18442e98ee9196a2ce41478539046e2c9c5948c9918e62d1c5f38d7b0afe18dc319806703b20af40ff4237844608a421b807f046e35f2774c1ad164a2f8c7744cff8db22a1c4bc872114fa0d1c76389b7192a325c65a8c9916722f0c78e86a7182630bc6238b8d19fe260c6be83f70516))) (q (q (ReplayFast.packedGroup 6 0x266c51086a912e93de6287833f0a8d3ba602983191dd23dd41c582ef05e6211c79f886b0d253cfe6948f3f07fd3dd61b083871e7334a41a24ee983f6172417782f306c20eb442383ff1a523ce2564cac904e93b8e08b8f64959f04a471e4ac981d61e1c3c4813d0ee6348c6d98e910b92039c08b8129001e00ec18c817d030237dc1dc8acf13ce0ffc28a8a6d15912b3e4218a21143e233454b8f6f0be52b2627487d301d61e043ba84231ad235bc38d8d33187a30dc5e58c73169a2c246028be7171e064c0428b610dce19242fe85b092e325f444c46b780a62b3a1e0c0d1076d074e69188c9077103ae3b986b70f160f043c2877903a60f841ee83c7153e288c50f88910cee1a246b48275128e1c6c4f389df13ca34a47b987cf14ca15241ff881b09d2146c4b88c3d186e05343578bcb18e61b645a68b0917ce1a9c15d80eb182a09145648ee2962f232413a41d38ee61adc3c583c10f0a1de40e98f63162e288c774800f02363d9c2e483d501c618ac31686890da31b442bd4ee98ee61adc3c587790f0a2c5c50f83c11dd20f441ea8f7504e93dde0c980e70b913dd64f38f6d9a52153a774c6b70f161dcc3bc8785162e288c7748419039a153a774c00d0ee61adc3c587790f0a2c5c50f83c11ec6074c7b683ff1ee60fa413a89df1ad229b47744f739a5214542a44f6d86321e2c1b089e70972211c43583b8962f0f047b181d314b22c5c54f8a97150a0f440e68e1f1ece003c18c8ee907fe0d8449283b900b605f402984b90fa628844a78ab312ea1b1c11c871f19d53ba600783191c3e09d42b88db3027a016c0be80530b920ee4073843b1ade1c6c6998c3d17962c240c98085047e363c36481d6962f29641e08f6303a60fa41ea8a9b15123d9c007803b06323db41fd848305de3a440fd8345108e039c03480a300a60164774885f10d6127c28d8d33187a30dc61c8bcb18e630ec5848be7193a064c2dc814d1ee228844a78d0112fa2c5a7b8c93f13ea1dac3384f6d801e0c647b6850f06c21a4c0e8863102fa3dc44608cde9ee31304510826d1edf1aac4ba4f6d9a523dae1ff85150a8d3da66d988469ecf046c7b2c3630b913d8e0968e3c83a70f04421884105e607ec1c5812d0236003c706888f07d20f5454d8a8906c20c646948345012601544298a2113ea1ab4355899b03a637fc1ff8515089d38364298a2287830f8c1ec83cd07ce2a7c5118a1f0cee0f04073812d06520e2c1b08db310a6211c4408e99010e1c6c7b183ff083215246ad851b14ca38327b1c5151e0d0ca642d8328878307ec2e4841d10b60d846d983ff1c3e211c1948515064200dc316876b07811ade3b98f430d6e0f8c1ec83cd025e07ec2e48f651c3e0ebc42e8f629ecb04bc2e48db306c207ec0978e99199a215c45288711eca0bdc01b803307fe3594316829b0a2a2c3c3b683c09ecb0bfc20d8d948d6f3d0c35b83dd07a23d7e0978e5896c32d840f746b78ee63d7c35b4f639aca25247834f61810a064a7afcf43128a251c6b68891078e04ba35bcf430ee61adc1e3812f03f6172419f8275119618ac7abc94b0a9d1ade7a186b71a52143c19c82751eab0dbc1dc46b78d6e3d2628785469e8b0af40ec8bc88d6f151c7a184e91ab6145428d83ff0fa635a413a8d6f14ca3a4438d8d33187a30dc5e58c73169a2c245f380eb00d2063c04282bd01ef07645c340eb8b7216ec2bf86b71e8a0af415d8193009a1b9c3a780f701d634ba7a2c13d029a2c3c71b449f8772127c24b4f4387ce0fa41f083d5025e3d062e481fb06c20d8c6d982f105de0bcc69483ff001e211c79fc5151e7339fc4358d4d00b621b42274b178d4e2c5c2c94f3787ee276c5c48c8b19513cd60a6864c9e6721dc1924d8192063602119c3f704662592798c30300cd3cbe473884d14293cb62cc8f249b6b2a2c6da4f2b936228a45084f2786ea0e2a792c9270cdd3c8e4e68a129e43200c3364e6b991639aa78fc71d1c653c7638f871d1c613c6e3b58dae96df32d45b74f17952e351a2d2c6fd0b493c4e3f48cce9e231be46cc4f0f933a089a77fc71b1add3bd612182ba9de704ac0074997932e206a776c4e9149d3ba638d871f0cc93b1e6ca80d3053926ce4bc894f13653b163d38eb99ada351a748c2ef1af939f63d8879f0d5d39e627484f909f605c424b4e5b8d5a1bb46784e378bca19aa707c7c10f9e19ba6f2c111023a003a6becdb3071535ee4898f1e9aeb0bbc1c54cd98ff609c25e4c489170f070c6c74b6388de29fc6f24ab194b22a5c54e846f0e3638da24ec11f1af108de18d834510d636ec0b383631e7507360e68237093a0fa41f283d305de1bee0fd8aaf023e36ec0078319068912760e6849d05de0e2c72e83fb039a08dc558849d05de07ec1c586fb01aa0f441ba811f024e048c6dd88c9001e1e241a28d6900ba018453f871b103a30e461d8c9d16c6252c0d14b639436253c20f8d8f08de26da37dc0d51cba0f441ba88c517fd12761fd83cb07c6127434c8a9d17fe393c70f8d2310a6338224ec3e307962ac411b81cd093a2d8c37d87730f12288c0938a45883a07ea37dc6fb03f60e2c0938db3148a3a6453f871b08da207461c8c3b193a26dc4a78a1b144610844f086cf0f6d29161fd8a6d19c2253c4b5871b08da33a440e46fb87f2107417c82f71436288c70f8d790ec2) (ReplayFast.packedGroup 6 0x1864831cf4b0b75418653887d11111417e41a87a50f321fb4357505d8d92075282dc2990f62075282cc227045207740ed81ab0352385a75ac6151d6a186282bc5530b754156419876904e5414e52d8a13142a27344e58dc1136a327c5e58b2d0156089c828c1dd15a940de495903695ab296c56a504f8a9e404c783504d92a61efa825c97f136932fe65f8a3ea04b3c1409081151af22b12782c1a50342059c18e4cb38afe1c02622c833106e1bb43a3880f8d56203a61cc17520492e2e52d871f0fa61e2c40b8c33187232d461d8cb3193a2854509895112a627344e58f0b107e31146338b8b1e0a412622e89b4a08f0c1c2af8e1ca08b20cc41b87e7199d2c6e6458b1a9d173a2c15d50439f823f0c66750418e36207281fc17b001d40f63558740a07716544cf50398d96172a67cc97b13690c1e41f859119f23102182c307060a2d9281bc66b1e7602fc2cc90358a2a0c922decd170b7a1f94333503394e21e1c40e503194ca34ca817c13d0afe19aa816cd5b07712f4e6338bd2a04b19ac24b8f3b0bce40927ddc14d028a3eec2f0502b8dea168a814ca0d204f269451d50258a1e0dca7e3c7e91f8d407e0d1901f0349408e0488dc91b5a003c08981a0a04314d4801901f823e36b2804d01b063a068c80481a4a03b047c007501b822605a40d0501998261a9a80bc955142940567268548a02710ec24d83fb0a6540460558229201f076c6c34c0581b60dd25f3c06901320c74053881902261c6c61b81a118e604f46bc8169180a2f9c4898bf50c9a18042dd500d824606940d08dab01320c7406d80d907120a6420d82fea017044c804c11f02de003a803c6150ba617445635005939228f2801c1a30342044c6dd500188ba3ffe0ee82269ffb2b4450a4ffb85de0e227fcc54f016a14447834ff79fda151a7facfa50a8d3fce28d8547016a3fc61b085c89fdf070414c4fed86c202d27f5c819103a1f4438d867c9fbb153c7ee80b49fd3254c2b34fe78a9e3c1c24780b51fcb0f3428742a3853227dc3b182a29e0b3c1426684df07ed3f8e3e287cb1b092ad611380ab045207740ed8007156a2ae46518ca71616321c4c789b112aa254c0df4fe19a520c6c3494fdf8c2a18642e885d30aaa155c5634fdd8a1e3c1a777c1dd03b6077c0038ab91582329c6338c8717163bbc6d84fdb848a10443df4fd99a3e2c027ebcbb90a153f5602e83249fa73c1c7e8c50f1f9f336c2a74139834a068c0688139001206227e6c05303113f2e3f488329f9320dc41a87a50f323f1e3f786ae9f8b3f043988fc38f321f944194fc1906e20d43d287990fd61aba7dfcf071c9a121c2a74fbd8d7a00840df47518eae1d4415b4b8d971a0fda7ddcd0b17e13ee637688069f6f34ac52a84b913e53ed614f829d005a07527d9c1ab035a258a7a8cf510c9d3ec6012813897eb30cc61b8cb518e62fd45f385b90b0616043f14faf82de168a717cca31c5d36460348d908543328c1504fad8b9a1dc2730c5e10d4e39845f54fab82f219b27d4c73d106d3e9e3f286ae9f4b14447d24df987ee37e45d94fa58a2e0ffa3a1c6c30e861ab43db4fa38fa614240a582ba9f43270c398879713d228727cfc40b045122a614f829d005a22a27cec96b1c993e6e42288a4853718ac6b288cb01c60dd42fc84bb0d560a6c0fd803310bb21742bd4b7398e62dca7ccc5e511993e4e42b82fe9f1b339c13a4f1b865207ea584c00b01c6037c315862d05361a2442e86d30af5266e3c3878b025d0ece09785c881d71dcc07587870f120ecc1e883c707aa0f3454f8a1f1f063e0406f8117053d0ece1d980eb0f121e1c3b9899b14b23e341f383e907c23e4c54d8a89159e003c18c8f951b660d846948f1b092e146c28a87d307fe0bbc76c8345071e01a404980590d3e222461e8bcb1612064c0a6866f10423e5e3b2866a9e370c647ca83611a5236cc1d7838f10d60efc34f884705e6214c1a28a2100b224fc78d89f49f2b0e2c1db82ef1f213e363b980eb0f0e1e241d9899b153e0f741f18b179dc63e322fec5fd0b65266e4cd8b1707ba3b8a58bc99b1f263b8c1ec8a1f1122251c58b8f3b0672153a7c9c3e11dc53e462878f909337266c408c3e910213e4628a83fe9337266c1ee83e31f1b2b3c0078f8b86323dfe2b882749337266c5118a1f1efe00247c58329071636cc1b08f8d1a8e214c66688470d3a21c44378f711f1f356c24b4f8d9efe0024511832907160ebc7834f8b962e0c64492499b87b2266a7c2cf3b092e12d41b9499b9d56287c4cd8135005a09d44f289e704e60a724cdcf8b1d550ece07587890f0e1dcc4cd83e107ba0f641e38a9f1d563e1450f83b31f1709d450f8a23108627944f382731ad23e26559829a87672a7c09a86b7005e09d44f38d29068a0ecc2a44f8581a2036414f499b81d61e243c3877313360f441ea8a9f143e3e1408b8f8781b617227c2c3d1079a0f5454f8f811f070e2c19f854e9f03232425e8374933703ac3c387890ee6266c1f183e7153e288c7bf800903020ca41c58db30762351c34e8ccc9eff3b8c774800f03f600cc6ca4ac98ede09ca4cdc0eb0f0e1e243b98ac907d2266a7becdb30b91266e4cd8f7b9ef20bc4771800e9ef307ec774c1170252003a4cdc05b06323ba442188451b663a441c58f791a520ffc28a8f730772113c54d8a891182)) (q (ReplayFast.packedGroup 6 0x3e0450f46598cea18ac2f38d6d1912028c32c8c98a17719cc62d8666a17319cc85b8e731ca61aba85bc7ad18f942d64c987fd1a5542265e5858b054141be54780aea03324c43988ca29d871f942f18dae994720dc65188349cef06840d2865f02de05a43148e5f8056003a71fc1a1034a05bc0b48cfd9b92003a675c71d1c7e250a4ecc1a1034a05a46dd470188e21c8469b89d88cb71fac32d87e50d5e1b1431346578cae165431380310ada15ac38086ae998309243ec89cd050e2d045d7470190ea1664423800f1182034c3b8465d8cba1c0432c86670b2a25cc315862701a200c400746598e02178c32c8d1719fa172a380c05f00b61c0232ec7eb0cba1f944b986af172b15ac31347018cce178c2f28d170b9621542b588470e021aba36bc5011729187666085990b2e16544b98ceb01ae178c2f2861d001e345c3578847005a214c36b4ceb92e619b431387e521113306337866b0fca18748374b95848e13344e78b94996b224c4438846994f1c34652c97d1369328e3f5897299333224337866d0b3216542f3800f12e6322e2b78d6499131fac3f289730d5e31f62b58d6498f71ee436185ca98e7046c096800e90bb00dc42e4c678012016c02e8bc9068a317642b83008e571cd439586ae8e0321b43804c5b8bca0e3a62bc56b0e6a172a62ac6290c5619b42b58c518eba1ee261cc16f00ae016471b8c38989f060424b80650cdd313605f8c4b86c231266948546988318ac61fc66d0cd61bd43ce409d83f602d416781c101390c861918321001e0bdc1ff4be794ca2f9a410c05310412ac65588a9e98772a2472f4bbd8e3e33aa5d3cbbd174d2e0e5de8b8295fb2ef457e4b15977a2c525abcbbd16ad2db65de8b6c96432ef45904c2f985e40625f7cc2f17dd2f766178bdc97ab30bc5ea4afb985e2bea573cc2f15cd2c7e6178b1e97db319c5f64bdb98ce2f6a5bfcc6716fd2d4e6338b5296d3319c5b44b5d98ce2d72615cc8b1d852e6e6458b9a87ef322c1fb4c29991639da613cc8b191130966458c7c97a3322c5e84b5199162d4260bcca7182d2e666538b98800f329c0034c23994e329260acca718f52f3e6538bce9797328c60a4b5999462d62259cbcb096510e65e5843888272f2c20940cf9796033a028cbcb00a1008e5e5802296832f2c5a0475b98761d6a5fdcc3b17f5301e61d8c06967f30ec59f4c2198e63082571cc7315c52ae66398ab8983b326460e4c19993230625d5cc9917552e7664c8b9c95df32645774ae999322ba2428ccb510a1303e65a8c0e8d8332d43604b97996a2e5a576ccb515d92b8665a8ae0959b32d45664c1f9982307a60dccc118352eb66608bac975333045d44b9399822e4a56eccc115b92b666608ad8917f317445f4c2198b622fa60fcc57117d21a662a8868983b31444344c1b989e21a2428cc4b10a130666268850907f312441f4c17988220fa60acc3f107d1d6e614875a981f30943ad4c0d984e1d6a5d7cc2b0eb52eb6611875a8dd730843754bab983e1baa5d4cc1d0dd51b0660b86c0973f306c3604b9d98321b02353cc150d4d2e6e60786a69733303435344b3975e12ca5cbcbab09652e565d684b297272ea42594439973e10e25c8cb9d08712e265cd843895df2e6421c4413972e104a576cb9108252bae5ca841295d32e4c20943f797120fda067caef019d2b8e57680ce95c32bac0674add95d2033a028cae300a12b6656e805095a72b84028402395b2008a566cacd00452ae65698022800f2ae40034f6d87f6073454f8f6ca1670c9c1a250b19b12044c18e901ea053296c8144821801a208265fc8e7197d0d961f48364961303545844ea5829a3a925b1c71f16c533ae53f8cea8a3b0fa428e50af9506287a76bca7f1dad353e6a786989d7f296475f4d779aee05c22dec67b0b793eee0638fbaa047408c80f50ad9536153a7d0ca991f41321607f8d408c47188c6424f7387fa3dca855c6851a75369627c8da49b7b11bc6de4d0194f63402846caa121193f0e33d8fc2a1532a2473850a7951202ba852c9311fa5428e5478fbe9d8319f473443179d820c5a17ec18305f942863448d469aff2a346bf4c5387ca314a679ca8719e53abe3488eae9cdb2a146b346ff803e39b2021c6ff0085427e28d80bea13b19ac33687ff0b45426e6c48115063942660be800e9de704647794c13838a1aba3cec7af0f3a1aba560cad1136d16266338c2f1582304c00385890d4d425e28d8183092d42566ca829f03820974007417982f2003a849c5e70cd542464aa89b0839f073c6ca508f8eba1aba846cb4d19ca1e5c667508b97d6177a844c56b0d5d421e4f18a1c9f873f047e18d16957702ac55d8226a10b077c3e682bc981702ac11486a71816328c841cb0b21033ef42dd507f89d23c1a83ec1d9057941ee2dc89b5044e15fc4bc81d90e0141e621d829f1b2a12dc20b83fea0ef1c7c8185075891e153a55ec9dd000e2af46545073848a4162838cf0b13692d3641b88330fca333a2d2c5cb0b4a08e259cc5cb047207142be4b2da0d2205c1238245186630f465a8bcb16722d34596828f057a082c82c506f9a2e172a82ad055053941b641b883320d71f9c68b4f0d94b63c2c7868ebd136941a614582bb1d0e2cda65fc555013e15e430c4b8b8a12296c40b8b8b186225ec4878cc1197d419e0d4828ea0cb) (ReplayFast.packedGroup 6 0x447651f8a3d0c5e25fc4e781ad223a3a9a89bcf17226b348c74c51258b9236cc74c402b8d2200ac0d0511d88d208a288bc3cb1b550e0e2bd86ab101100ae4cb8691027a0e0c88b911d1d16299438d912502ce35e40d28e5f00563aba896cf871c8944963e9911b1035447688b8383027a265c3e9869114da447488d8167224a35e2894ce7f0689449634885c903f636cc01b862921fe3aba88ec691132e29b440c881b0ee61c7431580dd1c89446e61e8c371862346c36d91119ba2444288bc3830d2244a232fc3cb1ad10e0e348865f222e0e0c745caa51d72351c4458e991c3e230c31486cb0af638d6004800b03110e0e88b865f027a265c3e9869114ca1c6c40d8c3d186e30c468d86db1ba244441c18a9f1d72351c6918e1f10aa24f21c1c7d3027a299438d881b187a346c61b86db1862374488881671c8a35e461a8a4d070613840d28e35004e3a2a1c1c7d3027a299438d881b187a346c61b86db186237448888d790022059c7228c35149a30cc6e68e3507052b9682c822300e62b9271ac167027a06948898e5f08e218a44da85cd146619321c1c0a51a361c6c53287d305760af484281db03ba38d43c58249048e43341c18ad49c6b069471a9112a223244c284864f0c9a28f415d85830b0a17340658757117618a431585df09521b2c5f58011185621242bd4b2d965a3a7e1eb8d68965b1a444cb8aa7078a0f5c448465f8d22446c5968a9f1a8e197c2a588550c512cb6348911b221e05a472290c5002205d40b7813d132e3a7c596510f954a44168828d46965b14243e98a5f0e36205c61e8d1b057a0aec61a8a4d014a42140ee8b2d034a276471ac06908e238d41144b2d8a121f4c52f8817187a346c15e81dd03b6421415d84e11716091c12490cd07072b4423481ab08260e0c5964e9f8d221dcc74f81a4a2173c5c882c88b0a9516de02685b69c8b0c740d24b85924e200c5c24997932e44148968e17a21e049a4cbd1110d22385c7578127132e06848858dac932f1a446da91111c2e049c75c8a91220a3abc2a88e45132e01a40d24e45a222385c0938eaf1c8a4314885c03703f5391634891231c2f44443488e171c8a2a443fa88329c8b1a44888912d022a39148858e17024a1e2c88e510b950a351c701891b10aa214c3138a1d13c217e2722d12d0242385c6d690d50d22249c401866f00b2247a70bd105225a049486a811501ce1a446da910b1c2e3914548878b1509442e8968125220a435408a812101ce1a446da89271a8e2a44542878b22161794892512d8d2244443158d650342037472f81a4932f29fc3e8871b132d44961eb8274a23f2f7464751118d224444892911f024e06846d68165123e00ae01580290c5244b41c451258d2244448928127226733340d280911b921714007912f8bd618a2892d1252222049c348912f1c06246c42a88570c520e2407190fea25f44440938691225e0692898c581225544be88886911a8e2a446da871b14b244143b991250fa2205c61b86b5024e01a476585bb0aa218a41e585c91ece44b646590fea25713b427984771922263a892d111024e1a448929129a18a0694893c02903f5449688886912247049c0d04f2182e63c82888d10522221dcc348911d1522448c6a3511da20a4474891c3c51251447634891051b6a351c54284d707ae447408a91219b76247a88ec3c502e2447419d819ea23f1a4449381731e42187c0d0511d833e125c6d584e916c5446e1e28174a23322d450951178d220f5c88b51118d2244141eb9111222f0f14889511592a233ba889c1a50342059c6dd51118ee644143488db501ce0494090811521aa187c885910f87ae35ba886cd4712363332885ce17124e43146a3866d0cd6290c03283c5092d385e01d84d51c8a29645488a850fa21c6c40b8c33187a30dc68f8b6f1c0e1ad4145828f048a091c1eb808f1c2e0f14494816d0632125c79d838d1f0a13a41a38401091222ac2a1834508ae0b7c7538385169623a400a8ecd016d385e5b181a9035613cc70b51058d222a4c6a389291c06246c13a8855220a0f0c7575109847212140eb51058d222a4c6a38e0310aa246c493893d220a049a49ec6290ebe24f40d051078e4e20d2882ca930d22351c48d827522070f0c494510197a63a9a87fc75f0bf143f654a80aea02b0bbc80a47e78fda1f9c35750fb952a411287ccbef16d543de28781d09c1334d42548d3f139a3822254cd0b17e2177a1accb6d1a16091457082bb09520d6287accdd091e0c64879c3010689163e615858f185143c66ad8935092d43be8228833106e1fb43628746a1db021478a50eb80ba016c2274e5f80a6397a874c3b7017e21dc49d50e791fe23e469f50e593c6287a871ca8921c3356c2a450df9d7a28da4b8c9b7135a11744b850dd8ce615b431350db8632123c04990d990ae0d12098c009001a04c286bc009001a04c433c816f011e068a86ac121022a003a869c1810632125a868c9df196924ce499892d108d433e54d8f07143e153c25c8cdaa19b205c61e8d1b21970aec15e8245048e43260ee8e16a18f11c41138229136e26d40ed81a9109a25ec2c98d6d179e2f627ceca9b1f3a287c4f18cdaa18b05bc0b4800ea18734d46858d3f13a61a9a860c919217f30ac6324f9d953615247ce8a22a17b29a43e988189adb1aec2b44c898b92))))) (q (q (q (ReplayFast.packedGroup 6 0x397c3e789130c5235942e687730c9a39bc40942038406049c1eb802b022a1a448904f239a4609d2786d09b123d1e160d68785051d080e348802b040605c40d04eafa1fe18a2101c6910056080a73bc965136d080e1e58534805700ac1018e3298af1ddc791485d939e28ea14dc259131a309c59742038056265c348820305362aa45c58d6f10ba049409090d50122068c02f805b209e1cec62b8ca29c2f1e9c50f429b8056385c14d4af5921a2fe214dc69100560a6c62142038056265c34887d314ca2bd45c58eaf153e39dc07381250242045409390d50f1635e4270803b01222b1438f8817186630d468f828f0516451c0d481ab048e091436c81df12fa34d45c68bab084611742838aef0afe080c7984ec5939e28f2757c02b1c2e39da745c9db147539de348802b15ea310e0d281a117ff37246bc4b8b9886428257ac02b132e1a4457a80e7024a048408a812721aa024414d8b8b158a017c02d8c5719461c0c3958bff153e1e6c8508ccd0b86230c3134bff94ca1f4c3c58bff102d328e884823e97ff13843c58c331a3e0a3c0d38d8f0786123a5c5c29b00562bd486a803b024a049c073899714ca1f4c38f8b8b153e428466688c1143e1dcc40b8c35149a286c4a78d6f08e236e257ac02b10bb1a448994677964232ba32dc2590b222f6c598429b805604361e58d6e80571a44015829b021a0d3e5518c38821b0a6c01589970d22043455486771122351c81287e108e202244798d231c3e1c84622884910aa1dcc3d387a9127a296c07381271a6e138478384e90c5e330c6658d1f014a0a2c7ae8cfb048a2aea086c29b0056265c348810d01ce0494090812721aa35e48a9834f0cb62a743d38bff1c1a387a32dc4d514ce13ec237854317861c845268bc11a3e328c7ae9150869f0434092812709aa265c53384fb0d2200ac86a829b024235e48a9846f0a862f0c5268bc11a3e2efc39080e712562ffc7ae89b5136e329c4bf8ad11b82091c4e7834f172504364cb8a6709f60a6c01586910cb621743f08f0508de1c8473b8ec509b2150c5e08bbf1786347c7438ddb149a450c67d8e8b027a05640a9819f169630a40348af5045204340d68f5d077939de348802b05363c14390846f132e21743f0865b14ce13ec26a8543177e2f0c7438dd11bb629348a18cfb1d8a328c46b88e91cee3a2e15d82bd0492091c0ee8ac09cef1f8453384fb027a05640a9819f169634d4034911d121a34fa651c7e114ce13ec23787210a862f045df8bc31b9a3a1c6ed9143165a28a4353914b15d3054c572c2450575217614d869102ea068232dc6910f52444c81281a50342098c72f8d6485370a6c32d9141024d196e015865b0d220a6c55191051d16068232dd13f0d2200ac14d83c51546351c75c8e990f422314461885c8c3f1f94398429b8056265c348829b1552351c479886b06aa0e4c4558843114a187c0738125024e153c247872102ba1f842848c450ee61e9c4b98a5b09c2153c36c906908a2092412282470cb607745688d5d136e23a464a8f0d1a3e30b232dc2bd168e376c5268cfb20962b9230fc691053600ac5548d4710d6265c1aa8393108622940d283438686153a1aacca31cee048486a90c5034601641aa87eb12e6196a1aac8330c3e36ba14dd13f06aa00ac4cb8691078a0a6c7628ae9034a068418e809501ba036c42ec85d0c512ba6533846f02ba1f8428484d90a862efc7438e3b22210a6e34887a9034a3abc14d809510bb21741c443558d222ba4390835495d3453409090d5218a454a1aac9970a1200ac3488355078a049c8a68ae91d8a11bc53384d90a862f0c6ed8dbf149a33ec4db89b5194e254c4a8897b10f2242469f8bd517ba15a46764a298efe3c8a1aac02b132e1a4457483c5024e45342378ec50fb21f7c533850909b2150c5df8bc3149a26dc4da897f14523704568824706aa2e4a8a9c08d0345454646b88e920e206b43c8828e9d8b2a74762514f936e37044da514d834a068404c90c4a29711bc67d8d0b00e62aea67dc1a900fe08a2596c9530f222852574c02b0d2204943d481a50342014c67d402b8d222cb4574802b226b2a9461cd1351a8d00ae59686910056045486a8ae902da2b1438e8c390076049409380e7132e1f4c5328889186630f461b8c351a3e029435a8a4d2286451c54f8d471122387c2388089109208a44db85bb227606a40d6914992ca15a45ea8c80a28f1e2c270828b051e09248a2c2451b0d450e0ef858112fa2eaa574cc390056435401d8125024e265c5749141878635a2574c91302ba14243e98a650e36206c61e8c37186230d468d86db1ba20aec15e864f0c9a28fc51e8249048e09143748583117625fc25485df17d62c6c6158b9b07ee07bc17181ad12ae11a426d8ae898732cb401590d50076049409381150242039c34890c5221e2b1438d9141125630e40d15141932e1a448878b8b153e351c48e83c304e92e2e2848a650fa61e2c2708b8b102e235c4748c331862347c6e8828f051606a40d6824521e7342c317890f107d2cb6015812521aa049c08a8121132e1f4c34884fb14da13545969141226e1c6c40d8c3d1c0e150c0e683d708a236ec18c888f21e54506015913f878a049a1c1c275111e1794335866d0c4e16741c14b2d80562cb4093513d947a44744e580b6a27711a489cc1ab0451) (q (ReplayFast.packedGroup 6 0x1b243a04f458e36410440d878b0f821f3c779817f101139be5498d669ccb08a422e81f104412026247809303e620246c74e37953e3aaa348c02b07c61a4261fc6b50b711cc65e983bc8d2300ac01c86910e6231cc1e88c0b863205f47bf480985220b523f4c31902fa125a085c18302151a46348802b128a3a5a348c0390e62351c3dc869115e62a9c0e68c608f730f44015473187ba00aa095c8c715662882085c5e521a6427204ecea716a60baa01cc71b00561cc43f48a650fa640c46198c3d186e30c461a8d1f1d1a1ad46e88a4d01d604ac0858087079a16ec2dc857f0072039c0978c73032600ec09e814d027e3a844958a9f0cd619bc2e685e310121b6404e855d0042156c1438cc105522e643178bd910c6164a04ec00705422f645e68593107225ec6b689ac8073042c015871b0e621fa48188c370d6a021c2dd8551079a1b6c3e986290b9a00e44798f35125500e6095810b00561c6c39887e9206230dc35a80870b7615446b286290ebe16e42bf83cd01d630d45268c3d014a375c5328d47153e00e409e814d027e051433788090d521ee40fd809d05be11c419789b5045210d476a831500422e960038b5a80731c6c8188c370d6a021c2dd85510c521d7c2e685b9186a293436d8c3d1d1a377c3e98a650326007401c8ecd0b0a1934483893d08e2119c22d809d01d230a469a8b67171a0d6c36b409d9dc6027249ecd61136e162669f8bd51ad900e638d9031187a3a340438193186e1ad42dd85510c521d7c2e685b90afe346c6ef87d30bca179c4f7893d013a09b43dc80e90d521ac436186cf101219bc0c0800f007202d42a28361098100e600e8551224e08f401c81d9040e0b7c15e82b708461404124827704f62e94753858917192e964aa846715d502760fd85c910ae0d8404e82730a8e0a6428a81c307fd24f661b86b50e3616e42dd8c35149a30f40528c330fa62994238857503be35844da89b70452431c4bd895512a609dc6058521181d042e095871b00561cc43f49031187a3a340858e5901ce31cc18c893d1256387c0a68f6121b524f634982751b660ee428a8e9107fd042e095802b01d61c6c39887e9206230d45268c311ba230f47468d1b1866347c3e98a65029614247d182bd0216039c0978c730326091401d808500f62d2c58e893d11e628fc4bf897d03dd24f65d28d47153e09d4455893d085211cc26f8405051d042e38d87310fd200ac0a59031186e1ad43e98a652236042c2f5c2750b76154429e410b9d661fa40158069010a123c4478275128a042a095c02b0e361cc43f49031186e1ad461e8e8d078e0f644488275128a17ac073812b032616e409e814d070715fc71b412b8bd6039c01583d90e621c6c3f48a650fa640c46198d1f1b9a30f461b86db01d609d445583c7112225144478a9f1a3601a40c7808500de01ec1c18e6f091e04ac779831918ce0d1424b830109d23d121c1c73100560f64042848f00f601bc03485eb01ce0f1c448871b0fd229948188c331a3e3734075894504ea2a7c2f2838302621384721828b051e0344122800f005e0d141d48f99139228444aa904c870709d42f2802b010a123c034812b1de6319c61f83828bd700ac1ec87310e361fa453290311866373461e8e8d186e03ac13a88ab078e22444a28a9f0d6a39942f581930b7616e41bd837f0aa2285462b853d12a2254c7668ffb8b023b922f5c02b0e621c6c3f483d914ca1f4c8188c331a3e373461e8c370db603ac13a83c71122251473288ab111e2a7c35a8d1b00d20214037807b0322123c08585eb1cdf13841458f5d048a2d2c69a84a91e6a192448685811a7e0ef44748b2c8bd7123c2f581d9171e1a5e27485468bd7363c5c381c1038a0c042bd83450c520c642f5800e8217179434b853d0aa21b2c2d8857b0afe00d4333810b132d399609e814d0bca1a5c336866b0dea265e3ae8808927b2c744da89b712fe25f44aa8dc11d4e07bc12a82b88fd300ac5498d471252380c1e6888e8e6300ac38d8a7f0e6234cc3e984fb187a30d468d8e8d149a0f741e883e304ea36cc3f4853f1ec63d9c1c585c9136a26dc007833501ce04bc4bf897d081a00ec2b884c5027a394415e8193163202140f747e980560f8c3988a7f0e3634cc61e83d104ea03ac1ee8e071866347c27d854316c611443f480e7025e046c639828f1d520c640d3857100b6363a3f4ce6500551cc601583d107ba0f8c13a86911b6631cc18c8e911bed1a4613a8af31b663fec29142038dca263a015c6910056080c1aac91f0122372486a8dad0341080e01586911cde080c551835512e61c943f7883486ab20dc41987e90e61080e737802b04062aa41aa85278a363c1a1aac691005639bc48f8527022a36ec1018aa9132e351c1aa88c390d6229442183928a4f39bc1018aa90d2200ac48f8527034205cc72f8f0705a220cc6a38629118624f2850c1f1062a3cc65ae8b1c9cdf1a4473790a1226a1a4401590a102e23cc489151118f9e206a798c3d71e6144260d68dfb051104060809066a14339bc015909b07963cc284dcaa51b3d3cc66b48e6f80561a44101891f1cde05c428d81a1022a049c86a805700aa125c1db80b11a463c3625d83729cdf1a44015899714ca39bc09386910056247c4cb8a651cde04541e18dba9cdf247c786871d0a6a0684131813d02e6) (ReplayFast.packedGroup 6 0x45be0158039161e33540a687d10e3629c440d8c3d1d1a064c0738691079a30dc35a8ecd1862374468d8adb1e61080e4da82030b713fce0a687d112263e8c28482491e6a193c51e8585139612a2798c48f029a3f9c2e4854715260d1c2748913057a28fc1d2804b12fa10dc1898f3103dd39965d2831499ab33543488e6501ce17240fd8ff321432a7c2934ff380560f3454f8f6d05e63e942a48d29097a287c50d87ad12e9399666a8a9f0a4e335454f8039161e1c6c01580eb029e064c7058c37102a1f3c68ec51f1e0d33563488039161e1c6c0158a7101d6207461b8c350d6a29347328cd501ce45ac7f990a101d245bc23885b91ac2161468e516f8a362bca8b5c94b1ff1459e4e78a1099ab39940158a710e3603ac40e8c35149a30dc35a8c3d1d1a02943488039161e064c0a4814319aa42848b384711ac233ec68ecd1d0e01459e28d8af318e6251c3f450a19cca146c0158a710e3603ac40e8c3d014a1a4401c8b0f025e42846504cd5832604f428d8ff9129202fc1b080b519a939960158a710e3603ac40e8c35149a30c46e88c370d6a1b6c61e8e8d014a1a4401c8b0f029e0f340c980e7058e3e948b39169194203d40748d09058e3e94650802b029e2d2c58e8e65152645ac11385b90b0207c48b6c437136945ae22885489ccb2d2c89d89130c9e19342c08e650eaa28f428284ff1d4d45a62478546a2cf00ac1e6869114e21c6c075881d187a3a3401c8b0f029e064c07382c71f4a1f3c8b2ca931e0d39966858b4b0d4e2c740d68e649fe7039c00880f51dc642847f9800e8d2300ac1ee8690a2c725e44da51618b0616c28afc42307fd45760c98e0b186e456e0758814a2b328fc51d890713b51bce1208d8f0de6081a61fcc3f186d455e5388d12a29b151c14c825f0169042e4aa810a8d2300ac1ec80390d2244fe4a58804a243356c7834ff38a361fa44a488049a73146c0f9913e8d230f1c015410b88ce26da01cc02b00721a440858087224234e48ab914d1fe60f3485051538c520e241b190fea143146c238871b03f63c1c2e4854705be2a4c1b084150f9e0ffc40d8423187a30dc61a8dd7014a1ad4526832f044e16e47668ca7009e42827f9c6910216448469c803922a23fca8a6cd3922421a440858039229a24ac84b887122a622928abca5914ca45566a38e0322a7215c0fd5151879a00aa8a6c02b079a042a8a3c951135934e689086910056042c04380390e36039c097811b025a31cc01d83cd228e452c238914d1a8e24a470f8a650f9e212440d8c3d186e029474686b5045233ec0c985bb0d7a050c69c514d88e2021c38d8a5915262a7c3e7881b187a30dc61a80a51d1a1ad45268cfb0326358438081431a39452e0be851b1ff207cc0588a9305b60b4c3b482710d521bb40e880571945451e01c912118e600ac348810b025e0f340be851b023624ac84b80bf189e01841b087f904e202c27cdc8431f35450e0f9800e8fff1fe43ff86aea27f05f4058825f226b02d42a3513383e602c2891ca9f1ff14486085911d87b200aa2f5c51f0a910e0e1638fa482331734314410b80721a44015810b1cde299438d811907063964075881d186e1ad436d80850bd6244c042814f0f9e19342e686290aa23c521c1c02b010a039c63983830a3622444a287e8870700ac075881d187a30dc74686b5032604f40a78eb304ea25141c185b882331a440858e6f0072123c71b811900d2235c7a2c48f14ca039c097812d18e63d144cd81f31866363c11f8d1f034e1b2414381d70e82090c17786ed068a017416a411980721a4471b848f021639bc015811911af0b1c7fa4119891e2994073812f023631cc7a2899b1d5207cc6198c3d1b1e08fc68f8e8d034e1b240c982870e8204f412186ed05a9042e348802b078e00e408580852235042e08c802b0d2239bc53280eb0e3620746188dd1186e1ad461e8e8d014a30cc6e68d1f078e224454f80390a36447407d84e105160a3c0c9810b035204f446b80bf04ea16ec46585510c51447601583c70a36446c650cca10a8d38564aa8b65939e272c5b24ca188a234a4114825f1013069c14c411980561a447378a6501d61c6c40e8c35149a30dc36d8c331a3e0f1c4488a9f0072039c08c8069031e0214037807b091e2024270828b051e069c1208d8f0de61d0435886c30d8a189c2e68275115617943e7864d0c9224342d58581194209346b58955080a26da650cd350f7e34fc4aa840f11d2306208cc0e700561a447378a6501d61c6c40e8c3d1d1a02946198d1f078e224454f80390a36064c09e811902621384145828f0486328408548d781861384532871b11e624ac70f87cf1d9a0524424913d185234d42558b2f1a7e096c46b8c569943203423c85468217030c121813d186e1ad4348802b078e224454f8e6f0072146c38d82d9016207dc0fa8e15017e220c13a836f0b76042c1ff80210802328270ac7c1018613846188dd1186e1ad46198dcd14ca1c6c479892b1c3e3b340a48e1310921d243ae87650c4e15442d985811c2a06d45968d3511ae34fa70acb9b0c5e2cbc255825a823300e4348802b078e146c38d88091de604643f483191a460edc1b9825f0a8e02c42288e14a237123c863c51b0a8d42764959096a09b210c42083929013123c77981f30126363c11f8c670d92202437687409ec3))) (q (q (ReplayFast.packedGroup 6 0x16b46b0423d89b211442318457047a069c2f48b3715860a122f4c45708c605343f084fb1d0e374460882bb048a3a6a2bdcccf0e6617a42bd86268f431e844138239047e105c0eb45e5829a1f8427d819315fe2c0c7058e871b7e2f1460882bb0a861b84123846308ae39222cec7b900722aa470b8c7300561a3449581810b3a46442f283e304e946460c0892b1c2e00e4346866b0c4e167c03288550ae2211a2cec973103e16743374e638f7200e45548e170056398c015803915521ee470b8c7302fa0f8c7c5518b80722aa41d9802aa303020c6b748b3939622cc509514b90e20c92897c3e31fe91ee601c87b915513f2e7e58ccea23b26d44db8a3112a625448ba4fa78b0a2d2a70bc02b07ba385a478c8f104e9383601c868d1a8e21ac3d38e0d1149385e015803915521a3488e83c7112132664e58a12974b230c6a348f19182385a344c9cd0e9e284a32ecc291c4e0fda30ec9cb147917165d283128b87197430e8c988a7b1fac7d3411b8e7620da01cc02b00721a2408d910d07662a4a08dc039005646045c5811b153e0ece1f18d6e86e300341b880d11e7602fc2218324823700e4719918b007246045c58a5900562a9c29e87cf1ade33344a288ab1b663d9c1d9878b103230cc61e8c351b9a02947468a4d02361c7c04184711ac244e44da8193045227344bd827f1856284c62f88f0823700ac8c5853d0f9e00e43449181171629645538ccd1b660ecc3c58819186e1b6c61e8d1b128a3d9c897856f0b8617142e483b300563d9c01c8b8b023631cc8a59193231f02fc02e83b8a25f463c050811b225d463e8c88c73231e36cc31388cd0ec21cac4f885cb00ca1a4a81bc4ab051514f601c868923022e2c553892b1ade33344408db30bca14f481b91958ade40fe0c0903ea32713a42a282bd03b208fa8c8c629231f17342f486490e5615fc2e5518d939a28da8c5c039005646261ec8d6ea30f2cdc74382b6a30b0b5416d84b704e1460e22889b4a30300e40158c7b879a35ba29ec5e50d1214f4313812f18e6166433586670d6e1d7463d517f83520a1c6a48228a2fb11442a3517b8a1228fa8bcc0b722ea07a47535175816e1484753917392fe28ea8b7cad7199145ae05b8d3f077a094c69a515b9c5e456658581bca27f284451589aca27333344558e33136a37046dc4f5f92a60ef2474c95111d2285270dc4910a9100e67af802b0072386a80acc611a993d7e01c8f5f1fab2a947e94f67827a053484f4f5f807200ac779c3cd1ad126e64b589b90a4636326fbcef32129074e43f8e99151624a452a8edd132a23240e98fd5017d2c3e58c81ee8d23119489c452b83860a62074cea9001e07041204039805603a41f18f5f0a5603a453f802b0d2200e4587871b202a01bc03d8f6700561f4440d8c311ba230f468d8e071866347c0a687f31cb20c6407380eb1cba0e2c1778df709f630447338249048a091c6148d35195241fc26c84d1171a10dc8ac507f851e150c15e84511b21405629580e914fe00ac3488039161e1c6c80a87d1029a206c61e8e8d021f043c0c950158a561a447b34ff595e631847f9c2ef1cba0e227b3cc0b0fe53d7e074802b07c61a44097852b1cb13a6e0038d3516322e340f789cf161325f451d47f39ec63d9c007452b8f7203a2292c5250a560ffa074c02b01d20214043848f00d21a443f98e9b1612039c79fc2c71ec63d9c2e481fb001e36cc1b082f31e7e211a74dca9f1ec63dcc2a48f67001e143c18c83ff19ab0bbc1a24b098d2200ac07480870fe63d7c03d806f00722c3c38d8b090f16455c3e8814d186630f41f68d1f1a362dec003824505760a2c15b842f099a137c7284b09805603a4042916b00711fce01580e9010a021c3f9848f153e153a3f9c02b0d2203ac0748085010e123c03d806f00d200e4587871b14e2410461e8c37186230d456d8d1b0db6374452687f30fa22c2466a8e9a9e8b255470c4e9b952600ac0a79015068a09d418188ab0a920e2c274834705760e941248245122212a40038d350c92321c69f8581222933567f982451f452c26247802b025e3f9c7988547058e2a4c4bd91728fe700ac0748085010e01a43488ff915263d14163848f1fe903a63488039161e1c6c0158cd50fa205340748a9f0fe630f4746819301ce17240fd8b091b660d847838c899ab61454670841d07fd2c260158039161e33540a6871b0d221f4407487f3187a3a340c980e7014a346c54f8e9b0aea076c58480f5227641fc8654b0983f6172454f87b31612322274dcfe700551fce8ad802a81d300ac01c8b0f19aa05343e886910e3629c440d80eb186630f461b8c31186a373468d80a51d1a1ad452681931d9a3a6c07485751762076c0ef810f08e216ec1148d61136e007413b86bd1ada2f343f982a11c0a080c06089cd1759043e0738e5881d32c3c766802b029a44fc2dc85bb0b02161400e810f01d2001c6148b4b1632321c62f916d056e092413d83bd165a254c2ac88f11422272c677516d83de116c8b6410f81ce043c2e480bd06c20aec05a86969d3700ac01c8b0f19aa05343e8871b14e2206c61e8e8d032630c46e88c370d6a1b6c68d8691079a45bc2ba81db1d3645d407a8ff322ef2a4c0575175a2ea043a74dc14d018202f479a839d0575043e74d810ea2eb00742dd517389d239348b8c913147d) (ReplayFast.packedGroup 6 0x3a3436d86b51dc23b8c8178293029a0a5c879c087235e16e476681930aae15542a985851e0603b469a89071a7d0a4e28d91d3052608b2817c75d1c253b8638d87730f9e204c61a8a4d186e1b6c61e8e8d1866355c47680ff0c3218542aa85530ba2173c7859183218e05340c98f5100de24347ef4e8580562a7c3dd8f7713ee475c1a0871b14b23a1477191331a6630dc35a89971cc60a5e2478e59052e3b82731c92b0056021c7cd85b91cc63cc63af85f69d0b24ac01587bb13ee475c38d877311da03fc1ec848f111e446c6998c33187a30dc6ab8e8d0d6a18542e6894500d208fc12081c121ea151c28a8206928b064c81785b886830f443b98a5900563ddc1a09041186e1ad461e8e8d014a346c042871b128a1f4c0a585091cf63e8c15e8193210a09dc0ed80f901da08a45a584691d4e383e74285ba928b1dcc52c802b1eee2a7c3dd83c706820f348208c311ba230dc35a8c3d1d1a0294042871b128a09d42dd85b91156155c2aa85530afe383c0c980e707070e0c6504e0f827a05040a3839b1c1e43ca1a0c02b153e1eec1e38f7713ee475c38d8a590ee60d043e7814f1226204c61e8c3718622b6c68d86db0d6a3744326864f0b9e174c2c085830b0a36148d7848f0a8e474c8c98f3123b3024c77451d38526474a8d7c0870b750d060158a9f0f760f1c7bb89f723ae1c6c52c91330fa6052c2848d33187a346c15e81d9079a123c775823f052e0d040fd51338526474c2a2822d0ffe1b3c14c8ee902fe44ca116c2d7235e08b462251d78d861d027bbc3b31eed475627480bea29b00ac6b78881199a36cc2e4838b06e240e601781329eef31ec52c8773153e475438f881d187a30d47468a4d231240e44a28d6f199a020c6d98f671eed40e601589f7229a1c7c3dd892b1ade33342388db3227217243a48ee90f6a16644109038a3ab00ac54f87bb18f6462477180a1128a35bc666888d1b6617241c58ee902520a5c1678d8f00c2016c79d509982ee426232dc913029e1f3c2848819187a30dc6188d1b0db637445c782bb1e6a193c7628a3f0dce01342e785d312f6196a8e9c5471f4a070c14c81171dc1294e4098a531ac147464a98c2ea29b1b0c3a24c459dd20a62149c2950526097c8a680b505863baa30fc8330c3e20da07ac0f520cd1b164198837188a1b147e340ef81de473e122828aa39b3f24419872f8e5e3f1a8e5c05b001d47262c98bdb1621471e43688a4915f373468f8f5d05160a3c1238245237e34d450a8a11195a22ba8e2c0851add441e3f7910682f305fc0bc51c38efe1b2e3ec86caa23f164c88f898ea38330544b251bf8d7e10446b551bd80421efa8ddc1a9169546e64c88846a36f26d44bc8a549bb327246ec51b59ad609343df51b394e241028d8c70f185d46be0f982d6a357254c67747658eca46aa8d6c911016d46ae3b58d2a8def3b7437b8a4ea35306ac6c38b4b13ae3a9a8d3c4c3171946960e18d949b6f36dc1ff51a38afe193a67ec09119f946868618c0ea33f07c46d08b19035e001a8cacbef1a7d179e31491950bcd31560c0800e9883076411c46cb939a092460745e798aa31021a5c5e70c5215b4365879d0d5e314462a87610cce036c2cb834aa12705ec849519d80d206728cdcdad03e60b528ccc1ff05b5465e4bd80b6a323273c4e68898a317148451d5045939a28ea762c4ff1d891c964b486ae8d8f1c943d39045106e43bc35586c70c4e287406b88c70bf145562c0870b0b7141ae12384fd057525b6835896d0fda25ca5e7c97b12fe0c522b4cbcf0ad11c966bf89730fda1c9441a5153848a12a28a8c07b1a6941168228833106e1fb43a3513d92a2283a835c96d20d620da880ca5b0c5e28f451f8bf90f22273c4bf883f051e06dc23b4f9983fe019a75cc7370d5d3a8615e81db2195398e2bf8666830b03440c24e1790021aba706cb3b1bb608825c5c2391c46081a478ca4d13691ee65ae83148f43272c4838a3c8e031c24652468d92a61c544db45e992f6306a2f2c58112fa193c51f8c07199116b64bd8d3e807300e45c6459d8c5e243c69f457b85a61bb416d4359921e45aa1a5cf99108d08f64a986c080730d2c69a402b80721a3470b823d1a8e0d644958d231c3e215442b802b22a63ae2015c0390d1a08f41ac889100560f8c70b812f01ce00e4346823d1a8e0d64494892b11222e2c6918e991c1a296c70f88490056021c47985271d421f840c98aff16063a1c71d8dd11bb636fc32785831fba1c842388bb119f644f489d87010a0244021acc0390d1a385c11e8d4710d60d642bd859d072623142e4459d8af6385c01c868d047a45522bdc02b047a00e43468e9700563bcc70b812f005615ec639803b01ce0d640a780390d1a08f46a388f322a239bc4788d6f04ea14243f08a5b115641d46b8872103263d4c57f8b030b063a1c71d8dd11bb636fc89e82bb0c9a16ec12482450aba12a22bdc23d1da200aa1acc039047a00ac1e68af0847b1ee41ac823d1c2e39621acc03915520f8c015423d805600e45548e63152213ec54e8aa314b2385c34680e7025e04b463984d90076462c3dc859d029a0f8c18c8275111e15c4029805b047a11bc0428ddc847b22ac0a687e109b213ec52c85e500f61e842bd823d0a862f045df8bc31a3e3a1c71d8dd1149a3d7415d8af5048a12a41ac8649107e)) (q (ReplayFast.packedGroup 6 0x433e47388d5107d3eb690b8aa51c661f4401592330536489c38e8d63102a30dc35a922d1d9a30cc6ab8d1f18623f7c7d6802b1c66485c8aa8cb29f5b347c38e8553035a1e1450386c09967239c46a80b71dce0ef41248bad14023d7214dcaa50536489a4e1c9c91f590a6e8518aa5242e38cc01592331386297c7e989131e0e13a40ae87d10e3a358c40c8e7b187a30dc6188d1b0db6374415d90850c9e19346888ec50b06174c2e7829a93873f4c85189130476057478387d1219e153c73e84510922336c249808909721c7450d8815138626ec61e8c37014a1b6c113864f03b232ca919c7730f0e433a918caa51e0d48be0ef8ba8a45b1ad4915c0731a1148a638e92278926153a912c7050b71488e264828aa443124c2a451f7851647dc14750cba196054c5a5521f827e03b40c9521d81fa1e4c90d51d793ee475a90dcac3051548662808b8ca42f1a14887521584c63f32909ca931ce14846538871b0f0e273c3e78813186630dc6188dcd0d6a374404f8a13142216ec2dc8ecd11aa26944a985ff0b0234fc51d8c2f0956303a146ce2f1d4e2c2c5a585d301e218442a985ab037a1924061828ca41f1a14804520d92263b147538b4b02aa482e2e9864ca4131f4c3e78685240f05cc0d15205868e0e2a901cd7902da480a8fdc1230a8e06744de85151af205b48fd5203838e1bca900ce73144547fe6f281f3170d47f625c8a1ea3f7070437942a38a3e39340e182a3234947e62038403142947de2028ac2a3eb31b463a8d1f1aae377c143861922663d3a847c837211e20d28f9c44507fd423e37c908ea3e31c242c0897d175147be007826d03e53c4639e802b0d322a8c8f58f11106a1d743de4fa995860a22788c73d15323ea47888834a3db13ec27c8170a3d71a645518836a03b044c80e51e983e60b0400791e7823e06728f2cd1f1aae0a3c30885530379478e0b889bd0162044c08f9142a3c3363c11f86c90e5a1aba1a4c55511dd00e61a48038a3bf16043244e8f9506439474751dd82460a7a8edcd35185e02f4065870f0aa620746ac8610a3a713dc8ccc15d0575452e58f8c2f03de1f1c15c51338f9a1c1440a50f98fa61f4449348019002466245ec8bd0bc243e41af511b950a4392888c13f169543d65428d8c9eef293c37b899e9e6336cc65a4f0d94d2444277bc1f7046a36644184eb7893610645114e17968231da6dbcd0d05b110ce1138ed50866012c77b4ca3834e0882625c7fb1c2d0c7e18f83e105292d0e4b38a1a92df30a457c493f8d9a25d249dc6fd040924de44a8630908301ac03b8d34859b089c6ed8b02852b146c0b885471e0e2a2414a8d29059a210405842cd88f2123c69481710a360b34420c4bb06720eda166c17105b220344a682cd00aa24dc0d142958a363c1c5448a9b0a8e05c418f8841052a125c462887705b202c421f893b06e644d4006880c927710fc28d8171092e0fec1b6849b158a24de1df8652852b210428d831f0a8e05c421e8295229521de06f8f0c852b10f4006806100ae02c416d819d09761da41b983ff04e2232414a48418a363c1c5448a9b0a8e05c477083b7213e10f443b832500120034030805701620b6c0ce81a30ed2194c87482d30af62304354884107fe09c414ac419052921061fd825f0936328a18fc51b1e622d0c18f83b7213e21dc42085471e0e10f454483250012018402b82db0346194c8748843059f0b3c1c5484187ce2d0a18fcb4307ce0c7c420885f0a360d847318b43226a11c46d983631e62151c7838a5915422a2438f893b092e23cc49b88750f9e25bc00782cf007607ec07381270246312c3c483ff1112106461e8c37186a18cc49f80a50db637d452680670346250c65381d90d3623741838227107e193c323807d018e342a4b7c11f224e067249dc3230642003c08f81fa863f146c1b091351b660d8c5a18f31108e24ec24b82f903f60c7c192806107ce3adc091431f8a3610f42a342f986c60d8417c82fb07fe0c7c007493b9b66211c1b1836116863cc428d83ab12de0ffc62581fb05f6003c0fe83e703423c1c16d8a891276194a625c547087e02c416d83e70ed209c4091496f908e25bc17c81fb07ce047c007893f1cc6151c7838451016a29645508a891276312c04480830cfe408a625c71f18960f9c09381a30f12194433f904100ce30f40ec80a5044d312e1f38122927f01540588f0705b61da4544893f04e20a5614a8a2096873cc428d8c4b1686146c1db909f1cfe0c6c18c800f1eea211c4608e911b6d3dd6179838a96870bc41c5851b05e207ec0128f751cfe43cc01683611b660eac1ff884712de2d0a7bacf75076d3cc60be8177001e3cc47bb50f386360d144358fe09eef0bc40fd838b004a0ea47ba4f3187ce05c2770caa11e0d398e66d8a9b0a912d0e80a8d291bfd0d060ed8ac6852f1c640df42938596363a087c3411eee1c6c0158a590ee62a7c4fb87bb052602148208c33187a30dc6ab80a51d1a1b6c35a82970f9e40bc7668e6316860534879810e96871f3c042871b0a36151c228822703b20b4c5a1813d21e634a2731c8ed01fe064c0a48fde852f1c6c015892b0b7215fc14b89970cde04f40bd81931cc63a1607380ff1cb10a5e28d8183017e19ac46580e31e610a4e7bb802b153e27dc8eb87bb06821c6c52c87731d0a1f3c4098c3d186e) (ReplayFast.packedGroup 6 0x25fc824894b1d292bb66e88a3b147e22d44d88d6112a645d48bc91f0874700ac14d8c931b4629943108a9f0f0e2ce44098c311ba230f468d854708a2413c57681dd12fe141c21c82bd147e0c0c09e83a311e6125a576d04f00560a6c649854b1b4629943108a9f0f0e2ce44098c331b9a151c2288c35149a30c46e88c3d22fa027c70a88ed11aa433c09181fb0b920b7c1a39241139e27344fc847713622bb40d88f0aa48328444aa84770a0212cc51d82551b8145f6310917d024607ec2e4894b072148fe2a9823c9843272c46a8c20a47b433c41f89cb184317444838c20872306940d0805300520e428bec621153e132c26e847722f948e60d181a101223792919ce3f1bca02440b781a2a2fb0a6c649854b1b4629943108a9f00561e1c59c8813186230cc6ab8dcd186a29348be88ed1ba230dc823883f139628344a992332472142491dc9090c5d48e60ba892b0346068424b80571bc948ce2e889070c2a0de4610517d805623b43429047107e17444e58907183e0de430a504f80560a6c649854b1b4629943108a9f0f0e2ce44098c331b9a151c2288c35149a355c6ef8e951a061a1482380b5230612844be897f0d1a26dc773852112aa11dc1fb883f219e2ecc48386151c2a22fc1bc84e2a08f45f46b04e9594ca1e1c4098c311ba230dc35a86db1866355c916813d209e411c0d28f0500d2029c48992371d29411e09e878714ca039c6f28123007605b44768fdf0a12244c30a86191a22193c2e785d112fa411a916c1a102222b12827c169218a04747224b398e3e2ce270ac09f1426385450a46218c423c1a76dca65186630c46e68dd118ae28546e08a3e8c4313a46d1829b0a9e10ec8cc862107fe143c76d8f0191e6244c7804edb8a9e1144015829b1db6368c5328c93209e123c38f922ca09f153c228802b05363b6c6d18c93209e48c459cc71b014e340c0d28b39034548c6532922d9026294c6188c351ba229343178953136d188614d8da30a9e466421d845109d200ac76d8a651926152c1fd8401090a120c299871f102e30f461b8c31186a029435a8dd1149a358431088f31256344451e8b6592fe2d92310cd611a8e340c34280890d1a16ec114862f1f7a241c3105199887646641fd8483083214cc6708843108a348c6a388a51a0546661ff84b91436287c366885312e93b6e3b98787143e153c5118f070972106421d80b5093634a26d1c02b1526368c3b987870a9e3b6c5114da3a4262a4c6d18685053648a438d8c930a9600ac40a8c3d186e346c35a922d246245542dd85570aaa154c7838d5b233205748b5890b1d2948c654992312451466627491991ab5368e14d8a9324521c6c649854b005639bc6a388f3124e24a4701815d1092214c90984710112368c5388e95186e20543b98a229d2b1b6c35a90571e05368e38d8889187a30dc61a80a50db629341148e951e05324e3e987d121f22a4c780454b8a960a6c649897b2425324e2a592130a96217c14d8a6519261c0c38d80a71a06068c0d28b391a96374448781751af205b401680310b49352e01587891b452ce638d8d03014e1c0c0158de5023a017c02d888d1671324e14d8a650056352c6188c93246648d63c38812a4672a7c8c1854ea45f1e2440b4d4b853629942a58dd11a962a7c7ee890f921e45ea6a5c29b14ca00ac3c388131ba20a6c532854b186e30d435a8a4d1a961a148658a3f121e218c0ba81a300d216e405350cb8d0a13a4284817512563c1405f80d51589352e6e88e3b14ca243451f8a370a0e14044e689ad15a216345d482af0c9d152e14d802b0e3e152c52c8a9f15261e1c3e98817186230d45268d4b1ba225ec86588f322f624aa865c6851ba225ec4d689b512aa254c238845d04ea35bc8659191146e28ec48784e902ea434c05f88cb1c85432e0ef85871751152e2a587d121f23c063428d468a970a6c2a5802b0f0e432c91491b3186e1ad436d871f245e218443289810b6216e404480731cde3c04342522f8536152c0158787219648a48d98c370d6a1b6c6188a710e3e268422884711cde1a142c1922d1d9a16c41088ba91e0224448704f018c9e191c0a98f00a19729c401587870e3e1f4c4bd8817186230d45268d4b136a1a142388eb29a9737444bd87d314e21c7c4868d11146e141c28089cd15be1634917454b85361c7c2a587d11a962994486897b111230c461a8dd1149a432c6884d4b8536152c3e8871f2452352c50f8773102a30dc35a8ecd246302240574d4b8536152c91485830e3e217c4ef8d4b108d48a6681910c9a971f446668d4b10a616e45118dbf0ee630d440a50cb946e13a44e48549143611444a789b09f5b2b0c1434edb8832393478349a18e3e3b4c444454b8e3e1a147598d4708e223cc493892b0a962994284897b10a63b6c3a1c9c914350a6e5529227005648cc5528e33242e0a6c3e89229102a30f468d80a5186e48c46b1922d09d21d0c228849119b6089c67d8691094207748658ea68e8748c42748aa5242e38cc3e8802b24660a6c7d69229102a30dc9168d630d6a30f468d874302ba421415d8f4f0b751d0e6ad85150a1e0ffc4b58ea31ae633843a18761108a271c3db86a913413eb614d802b2466485c3e88aa51c66489c38e8d63102a30dc35a922d1d9a3eb408180f11a1648d491bc5550b7548d641f88ab1d31)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc40a8c331a3e0a3c1438403158611746b44ba79746152c22883a1005603f43c4854f167235a454f881908ba11a46198c3d1a3e3a340c98145174e13842668be787da2dfc7534ba781ea48725d1c54b074211c455283cd1fa5152e2a58ba3174e2ece5328e32974f2e8c52c83a122ee3c1c1e68d5a9747152c5d187d30fa243e4549867d1a8d2e8e5d1854b074200ac07e8789103230f4746819302960534495918922992e8e1d0854b23012ce652c854f015e29942484aed8fa61f4433e8e6e927f36cc05f454b874200ac2a5871d010a03f43c48b251652376c68f8e0b186a487c0c988152266051415587c71b0e0a1a2a5c71d0742021401580fd0f1208a41138cfb035607740ed8ac30a96296454f8aa5208230cc61e8d1f1d1a24fc145454b8742152c783854f09223f9466d454b8e3a0e84042822703b6077411481ab19f600ac3c4854b236630cc61e8d1f1d1a487449fd21f099a41622a5c71d010a089c0ed8229035606b467d87891e0e153c274854b127e29943e98d33219a30dc61a814b027e1ad45268805169646bc63f85551ced24fe7268d5b0f77105420c8617871607ec50d80d51f01152e21d846707b2120a233c3ff078e143a22dc07320b11076073810703f617241d184bd119233844fa841d10b63dba1d1ca1b143e107442d893e87430e8454f829b1b463c1c2a78a9f23310e8614d8c931b460e8c30b802b0f1229942a583a108a21b2c9178c33187a30d468f8d1b149a116c22e846908ce433c23b82470a021334239c289041a0ae2233c02b1b9a117423484711c2a133423b8d6f08ce28344a8883f115609d2233c4cd139a272c4fe883f0aaa25c40d6823c88b700ac649829b1b4629941d1861707421144365922f186e1ad436d8c3d1a3630cc6e68d5718621e242a587bb15da1a1423391f908b63854266854708ee39442748ba3205211cc4e5832d246e20fa22dc50708b610a46d591f1057a1f8c09e8d4088cf0a6c649854b1b460e8c30b83a108a21b2c5768685005629949178c331b9a30f468d8c370db61eec6ab8d1f18621e2447388d5219e119c1f883f512fe141c22d8429147e36ac8f882bd22ea04f431e8553033a2bf6073861088cf2e9c3c484671b5611cc202840305120a3c12280e70206181c0ce8d0b027a369a233c467065a11dc266921095db11440158a65245e30cc6e68c3d1a3630dc36d87bb0d6a347c618878915da01a46d5845b0b7216ec2a98afd241e2f9c2c0860b19652bf647684e11c292bb66e68d5708a206940d180e701a204f457690c51af2003c284906b122600ec15e917d1fbe10a44e1c477219d1eee01587bb0f12299468180a7034a068c310872b13862bb6004802d023e1bcc47684e1084638524e1c13d218a35e411d850912260aec51e864d0486270a365c7030e3e1c6c0538d03034a068c310c241047e034401691ca8c2f29946e88d4a87430a6c649854b1b460e8c30b802b0f1229941d087030e3e1c1c38d8711014e352c0d281a31d0e039c36588191866347c6ab8dcd196618543108ee68d9704f486590c5057a00b462046218056239c4a8809f141a138426f9191241e047c4bf850722e235e21d0c02b0f1229949178c33187a30c461a8ddf1a3629346b08dcd1a3e1b2c31089b715fa00ac4aa89530c5e26d44bf914708ee091c36b84cd05160ae415d83a101e201140b046cb9b9a00ac867883f139628344a986cb1167329435346cb8baa1b2a30bc02b0f12299468186851fd61c6c6198c37186230d46e68dd1149a358430b90cf107e48f44e585d1120e22cc2518a37141a1b2c4be897f15a1185e6b08dd11b9a188430b8b3915da28ec4bf914708ee13345084aed939e289c5764b3989be25547ac46218a0e140423b84df12aa284451589b08c2f28f451f862f139e25fc2a98477036e08f21d1c29b1b462994649802b0c422a7c3c38b39102630c461a8dd1149a0e8c274911d147a27344e5914f2092188454f8da30056324c14d8a650f0e2ce44098c311ba20e8c274911d147a273c827897d139a2b444e58c35149a30dc35a8c3d1a3630cc6e68d570a9648fc74a846912e20fdc23b8b2f1766433c41f8e150abe3064271823d0702083430b82b9057a031c12c523f947a00ac681917d232245e42a98f15042e08f28becdcd080a100c04f923f0c5d45e64e791911ca2154c5d185bb065a11ca88ed04f074613a4015829b1926368c5328621153e1e1c59c8813186637346188dd1144e447481488ed024607ec2e483910d0a244c7718e59075a11c418e819ca23b413c6d183a309d200ac14d8c930a9629943108a9f0f0e2ce44098c33186a29346188dd1186e1ad461e8d1b1aae42444db91470d0a48cc74a911d11aa242445b861502ea039c0d0511d92a2289c4be911d1b8234fc12a8bdd181e0ae415d8ced018e076c2ab8d34a28f25444a98a2712fa37444838ee7223a370412a8baca12325544db504fa0920e8c274802b19260a6c6d18a650c422a7c3c38b39102630d45268c311ba2152c51f8a3b116a273c8a3883f08ee42448248da30c422a7c649802b053629943c38b39102630c46e883a309d228ec4e7854b147e22d461a8a4d228e20fc23b854518663734233846923f236ac74a88ed0d0a244c8fd50498c4200ac649829b1b46299454f87871672204c61a8a4d0a96) (ReplayFast.packedGroup 6 0x1d7c4fb8997186e1ad41e691d70d3a123c11f80691d52036c67f867080f30e84015807906a60d241ac870f0aa610840439176884338a40c9435980560d4c1a4878100f20e84909871306b2205461e8e8d2302064a1acc3a1079a2bb21a9c7cd06a60d64899842086b301e454983a1187a3a340c98d711fcd0d4e07583a086930e841ac8d7106a60d248ae83a086a70d641a48079074200ac3e087c70fa20ef43538c2f079a35a4576808504ea064c4558aff1606382c5b88dbf149a16e42dd85550aae34fc76a88630b1621945a5835309fa11dc20084691c9a2e8c4da44fd83ba140c22e8b8886a713f41a983a48a9711647ff435980f2484a1a4c079214601e438f921285ef26544c98e7d1d1d01e61d083cd00f1079658e81ee80f301e47058c370fa60e84075881914ca35a203cc0790a121f4c03683a10056064c075806903ca123c7f38b390a8e2a7c5528819186630f46188d571a3637447d182bd2326076401f8d8f038a35bc3a0807b0db23ac4317890906b107968e283a080f31f4c1d0802b0f0201e43898815187a3a346b8819280f30e841e6802b0f0214243e983a1091e01e40c98fe716722a7c55288190e2230cc61e8d1b057a364411e85531add01e657f8e0b1d0e30dc15e881503b21c0c3878665047d01b62a581e505ee01e41a48ba70fa60e8401580fd0f122ecc6198c3d186a347c7468a4d032601b419686ff14ca1c444db89b512b61afc4bf8fac8a97079435182f700f22e9c3e983a1005603f43c4814b028a04fc0a68bb31a1624ac33e8c33186a443c6a38d57149a29943888a9f199a254c45589ad1f7625ec867861483cb0bdc5d387d3074200ac07e878903ca152c0a5814d176624ac33e8c331a8e347c54f828f09c245322a5c1e505ee01e41a48ba70fa60e8401580fd0f122ecc6198c3d186a347c7468a4d050e064c122824900da0cb45a586ff077a29943838ca483cb01e45d387d30a960e844f88c63037a2c4c5f38b11176a0af415d8245048e1efc0f381e498c72e9c3e9802b0f123a1c618881914ca1bfa5f3c50724312ed60a2911093e30bdc03c8349174e1f4c1d0802b01fa1e242058411080a1bfc5328819186630f461a8d1f1d1a29341458245049227c40a28b4b077a1c1c6dc49f1832601b45a589af136e1b7c1de46ff85ee38ca210c8150e0e38ca17bc34907420f6417b41e5837a35ac5858b11049238bc28382b90576079488842f786920e840438079174e1f4c2a5802b01fa1e241e682f7186630f461b8c31186a347c7468dd70d6a374452681931ede487c09e814d1696001c5da8c6313e2415c210824704920aa415283bd0dfe0a3c5f38ac309ca262c52f8ba9147e28ec2c38dee97cf10242018be68dff2d2c58887bf0dfe10145f3cbe714ca1c025f3ce99065e0c0c2b849f196961c1438783bd04921086145828708161efa17bc02b0f12205440c871b14b2297c24985490a1e14546d183ff12d60bdc0e3842080f30d245d387d30a960e840158789002227c454f80790aae2f9c81484930a920f346d1ca9f0a1e14541ff896b19c2348c6d1502994ca243c6f188189b4700ac43f8e991b6617241b8813297cf368c1a4407993e22a7c1a483a100f22e9c3e9802b01fa1e245f38e0b186e2ece5d988189fd712d42994be78326053476049f186920e8403c8ba70fa600ac07e878914be20646198c3d186e355c74686b507b2064c1e6813d029a24ac8a6892b00f200ac2ab86110b9a243c74c85b51b6615fc05f88cd0ce2143c3b389f0921f1c6c8d74349974e1f4c015878907420d2452f8819186e1ad46b78d690e362f9c487807b1fb7155c2dd4be780560e843c480fd0a960d245d38a5f0fa620646198d1f1aae37346b78d69187a3a347b78fdb1a3604fc12282bb05163e8c283850109be2f9a487c02b07421e2407e854b06922e9c52f87d3103230cc68f8d571b9a35bc6b48c3d1d1a3dbc7ed8d1b000e2dec4878fa307d9243e1d0802b01fa1e245d387d30692297c40c8c3d1d1a35bc7b7800716f6342c2a58c331a3e355c6e68d691fb609d4455871b186a29346188dd10492453c7f590cf12f6243c1f64feb8492342c5f886190c2a47e46c285e1158607a48f84fdb91da138430c828f0516285459685571fb53f961b1838a9edf051403781929dff106c0eb446786d213021a4cd69074200ac3c480fd174e1f4c53288191866347c2a5848f153e09d46ab8c3d1d1a346c6b788ab1ede351c34e83491fca324c77f8c370d6a15247b984e908ce10047f5897b12fa25fc23b8bdf107e15546764feb986a29346188dd1135a28ec4e48cd29fcb15247488f730a1e0ffa1a4c02b01fa1e240a583c71f46064c122824900f601bc6148beb18be178430a83490c213dbe54f8d23118223141e38f5987460e2a6a5c003000a352a45ec0cd11793a5659081ef08ee091c15a4da79526443433e8d5b12523334440888d1b6602fc1dc918f064a061c1fc800b01a20bfc1c44da387b20e826a5cb151a16091414582871a83136c0de4cb38fa22062649c24724453106208828e974f2a4c2a58fe707412e8e5498d6904ea29c4673454b8a9611445d187d31526153a5d1c54b074200ac07e878917462e9c0a584510a8e2ce42748819187a3a3468d819304220af25d3cba30a960e8401580fd0f122e9c10e806b042e)) (q (ReplayFast.packedGroup 6 0x26845298861217e245a043c3a100f2052c032850f03a6021c421884505ee22947e742f7810e22ac1d08079029601946ad87d303a600ac54f8aa50a561e1c2aa9028810f0e8403c814b00ca356c3e984e903a600ac17b878714be202c6188dd1010e2a9481485530aaa18bc29588ad0a05021e01583a100f2052c0328d5b0fa60bdc4058c370d6a30f405281d3010e3e44200806d1fba1c7474c91af08e213f217bc3a100f2052c0328f910a1e356c0e98a9f19c23f744a7896b20ee1c742388a6519d101960e983a100f2052c0a6892b027a01b40158497017e0bdc54f8d470a9219f4438843d0b4e0c945118a1b001a01943cf8e7d097a23247b885f70ffa19c217bc3a100f2052c0a6892b027a02fc0e9813f028a00ac3c382f711aa239c4768db3199a021c2958fdd0a921c7474c8451206629c461e8c37186230d405286b5149a089c055890f136e0a941588d850bfe27e45d6452b83a60e84043802b0f0e01e409f814514b22a4c55287d3103230dc6188c350d6a3744526871b205216e408585530aae34d469f8be710c618ba17bc3a100f2052c0a6892b027a02fc0e9802b05ee36cc2958a5915262a9466685038f0e1f4c40c8c35149a30c46e88c331aae04fc0a2871b2052155c69a810b17ce0634281452b874201e40a5814d125604f405f82f71b6601b40158787092e074c7ee8ec10a92020c4388e990e3a114421e88a5093646cc42b8401187a3b64052906509fb08a42ab8fbd176a2c4217bc3a107b2074e1d0807902960534495813d00da00ac0e987d305ee2a7c4058c33187a30dc6ab8e8d0d6a13f2281ceb1027e051430c86150aa6155c3178d35116e34fc7dd897b208913f60158a9f0f0e2a941c6892b1ade09d44a5871b09fa390c4a2866b21a6018c034808517923e4227ec5cd1196185405f88ed08433a447c842f780f204f41d0814b029a24ac0e987d3027e05140158fdd112235a433e82750e3e41dc5328085115630dc6188c350d6a374452685b90b7615542ab8d351a7e25ec4318a3f136a11a45f341d39526356c24b83390a9101e603c81d305ee2a7c6b48f730842356c49488831cea3dda210c07903a60bdc6b48a9f1fba0e841c6842120ed0bde03c81d305ee3e448b4802b0f0e0e8403c81d3071a35a46b780850aee46ca210cc3d1d1a47140c9438d9d0a00aa1a9c1db0ae90bde01583a100f2074c6b482f70e3e40cc61e8e8d238a00ac742819285ef074c0368d69090600ac0e191770a8e1f4c40584e9187a346c15d82bd0486076414e8bc91dd6475c33241d380f201b41d0802b03a60bdc034808306a63f7424284e91ab62a7c5c387d3101607641a4cc3d1a360af217bc4fd0a9e0e840158079069201b40e98ed90326382c61b8b031bb613f47ee840108a2121c20c871f20ee02ac11490331446286c3b989df102a33343e384210aa638947de41d3869201e403683a100563e441a984fd1fba0e343e087d30fa243e452a82f71c96351c4bc878703a619f42388a711da646ca1c6cfdd1f2200ac29589291a8e0bdc3c3838d0e3e29c42818812871b24a401581d31c663a6438e869d102a195461e80bf1d1a36cc07f819285ef24a46a38fdd1f2200ac2a482f70936110421e8d8d14aa0e34666869d0ca90bde74c82f721e914ae2958a6514be152473189c11436279c74c452b9fba00ac76c81931c1630dc4448f1f1035140e61e8e8d1db2064a27ec07900da0e840158a59153e2a4c55287d309f90d4e1a480790742020c1ec8ff707150d2603c806d074200ac1a4835314b22a7c5498aa5101630f468d84fd00d2021c04183d90a0613a42a380b5090a0d842e481290a55140e15d82bd0486076428181290a5612145c3452b911a0bfa281c5c905320d840e180b51ed513f64058c3d1a363a340c9921f07b2039c07c85c906c213f405a854709d2145415d83ff048614aa27ecc3d1a3602946198dcd0e3e11c42ba822903b609dc69a82bb17ce06c44aa840b156e2aea1a9c07907423f741a98ccd1c6613f41ec8da689fb020c83b8c3d1d1a0f640c980e71ef90d4e03c8fdd0e3a0e8404183490056215c70f8d470d3a0d4c27e907714ca11c44528c33187a268442f80eb1d1a02944be90290326487c11382290aa618042aa855703b609dc8d08aba89fb215c70f887f1d323f4427e83b9231e0c9423e854886a7215c70f8d5b06a6229442381d30caa02fc27ec36f19b615221a9c86d10e2295432a849686931f043e987d121f22a4c6ad8d4714aa074c42b91c70cf901e61d083cd06920d4c38e807901ce0e8401580ff03f603ac16384fd0fa6205461e83a1005601e407f80eb06920d4c38e80e703f60b1c27e87d3102a30c46e88c370d6a021473d85090b9203b407c80a51a363e8c15e908504ee076c1148d350a062a942348e0f1719140e0158d6904ea16ec45588c90aa615542ce83a289fb2a4c726833f0a910d4e63d83a086930e84015807901fe01b407385c901d6484c1a4835914b22a7c552871b0cb60d4a1accf070a9e10ec7f5435380da484c3e983a101d619f4760910f021e296414f8819048630f468d8fa286930e84015807901fe01b490985090fa6039c2e480eb102a30f468d8fe71f460af452c8a9f154a090c0ec829f021e25241a4865b0cf90d2607387d3102a30f468d8fa304860a7c14c81c50f6a) (ReplayFast.packedGroup 6 0x481a382c705105e1e6435747058f4a20ba0cac195178119965e88b2e88a71dac3b28447133d113e3c38a5f1039074e7cb866e821f0bec040806507c642ac04082fb00ca0f2c49483e307ae047c005844f063a314c0878c35149a30dc35a8c3d1c0e346c0e985430cca44940fd81cd1fe20e8c38d89b50066148c1ff89e112f229547dc8e2283a7020403283cb07c60f5c08f8c5300160c74228832d08a611b474c88ab1b66074c1c4870300660902332c00b063a13640e0819d053204f477a444f821e30f405282fb0102019423583e318a61c74044854b044e076c85583e307ae047c62983cb186a293461b86b5187a375c2dc8583224a07ec17b82df191a1ee4197410f80ca020408783e318a61c1422742fb8102019453687d305f63a1c618866518a61c1638e881a8ccb019453687d305f63a1c618810f07c6113e0e080091bca20643b98d9485f700ac032844f1cce0f8c121808107960f5c08f82fb0ee61e1c3c48a23224a07ec42d8f8885f700ac032801114da1f4c2278e67057a0f8c1eb811f0102314c1218819187a029470382fb1fde11ac84281dd03b61c740448543045212942058b8d0cca372a17dcc311ba230f470380650fa6113c15e8e6714da00441228249048e0bec5a58cab0e0a2b0c22984370a8628ec51f84d90e1f22d44ed470588be13442a142fb80ca113c7338247049230dc35a8c3d1c0e29b43e982bd07c60f5c08f808118a60f2c01f804d1c4e079c382854309a213645c681cd185e44940fd8f7d1fe21ac417d897519c11c1622f85b923622e32227c44f027a019400583e307ae0c748f346ff8382002c004831d1bca1bcc6ca829907fa19c63b18272889f01940408c5300ca11ac3e98a6d0102022438e881b187a30dc61a80a51c0e1ad4526854b0452150c1e583e307ae047c22785c91efa0d84670894f136e3a62227c40b09b2113a332c25323b5196e09e907c889f131c7179082810302042278e9889fb07740ef8e511d05113e032808707ae020454b83cb1b6610d44558a8b0fa613ec015878714b2202c6198c3d186e30c46e68d1b1c0e1ad46e88543065a114c22f846b1c66113c0e9920e889f1c3c38291911b6236a41d6cc15190d074e01585b900ea16ec2c185810aa615542ab8d3f22d6452a040c06507ae0f2c0438a59005611b40e987d1010236cc27e8787154e10d440c8c3d186e30d470386db0d6a29342a184f309da113c681871b02160eb2227cdb31a4611b421a802b0f0e206461e8e070a8613a405f8d79023e0e2416f8011027a0ee41818c331b9a027c61a8a4d186e1b6c6eb88ab089e1c7c4d0810b065e2e3423b8071107e34d4430920a89fb01941eb80810796021c0e6852a889f36cc3c38819187a381c21a854309d202fc6bc8167023e391221ac4d9015b048c2e4408183a61f44015806508da0f5c0438a59015a1e1c5538819186630f461b8c35199a355c68d8dd71c0e1b6c35a8a4d0e36042c4da89b7075a150c26c84c7140e048c0fd82df010210dc21a82bd065e04f48ce408180ea29640158e51171a321c17b8081233a34d409e85d3057602f430a43ad80ea11b44da84f309da39445c68c8705ee020469a85d302a61934324886122610bde766820280eb01d468440ad83a61f44015806508da0f5c1e5808714b22a1427d80ad0a862f1c6ef88891036206438d87891a06048c7718e44815b019454284fb039a074c3e8846d07ae0f2c0438a5905ee04f46bc811f03f6172416f83ad06c20ea41ff8423199a1c6c40d8c3d186a346c6eb8a4d1aee0af438089b5136e12940ec8979081a39442278b19015a07bc03a804b065d0bde0328a8509f6074c3e8808714b213f468182f68aef191c32680490b2113f654281d30fa200ac032846d07ae0f2c0438a590e36206c6198c3d186e30d46ab8dd70d6a293438089b7136a10344bf84fd0f1213147288e2f171a2c6463c83710aa616ec044808100ea07bc561889c89fb2a140158123233a07ec2dc85bb05be16142a98555065e25945e78b5918f10bde015846d07ae333438d881b186630dc6188c351aae1ad46e88a4d15ea1c044db89b512fe13f409182f7033d13f6206871b0f1213147178b8d08ee31e41b8855312ae16ec41f80690ba22bf40cf437192ca30bc426884b0b9e183a0e9c06508da0f5c1e5808714b200ac1b884fd09f62a9c0e981cd187a30dc61a8e070d6a29342a184d1098a14ac666871b0e0226dc4da897f12f639447178bd918f233b42a9855512c914ae4218db31efa140e1c5811f05fd13f60438065079605d4495868507ae13f44228f9b1b6615c405f852914863cb419244fd80ca021c1b88a8509b200ac3c483cb02ea1a1423683d714b213f42bf8ccd0e3640cc6198c3d186e30d468f8e070d6a29342a185b902161a3427984ed0112020403a8e2f22b23ea21b8c3cb07ae0dc227ec92b00563c943358a430fee02fc1b185f686e31a140ba812303410bde1eb81cd03f6215c01482fe83a71f4c52c810f80561e2440c40f7848e30bc65689dc81433b8c18e408787c6019203cc4d3171901b60768d3480cb00ac1d0806d00f2052c0a6892b03a601942748d5b1f221f4c043867d199a443c6a388ab153e1514087880b187a346c050871f05ed028642281c3234a0a741b88243014203dc15c42f780561e1c53284712462))) (q (q (ReplayFast.packedGroup 6 0x2a3c1fd853312621f4c8668a59109e10042499203033a068c8fd80e71336049c089811f223a23840078c33187a30dc01d8d571a3637d430a81bd0e7e19fc8c9863d128506f64708c331aae185430c8c371bea347c75885530aae18cc4a188fb1a7e2c4c69a81bd01960a1a892c1751b5606740d189c5196a38c40738679048222ac8928eb1034e18544a182870e96032c2f088fb2329213e24990ac881f25946178c80813b0084207884f013947163ba85cf0c29242e2e8890b0c9909961328111053d46c62a989e696870a3c145825b1bf62cbc0db8b9a8a27471c54191c50a25228e48285810f92193a289c8a3239600ac54185131686336c44991d70a91228e45188849687211c8d888868a27278c2898a1d168637128d8c847239600ac541886b23621bb452a91d7879e356a8d8ca8324012d0e3768e72938f278c2898a4e9147472c0158a832362271c66d88a313c6144c5a18a4f10d6211a8e5ca83132648028d8ca830922271c4c98cb51ce646c28e3c02b07ca2a0c65a91c593be286a8d8c9df1439469e34c8d4699e724a42918cf290e321c41a24f9b85de0fe41fd834510e20ddc1938843001a3c9a0e4cf9b2312333c3578241047e07240fa91ef234b09a41ff4f9ba31209847cd50f9a1f20d128cecd0b219d466643a85a29f37333c7cd86aea31307dc393823ea287090411f81c722854606032904e8e971d2c3ab8286a2a71d448a982b6a2fb28dc4bd897d0b213bae775826d098145c60a2806b032545764bd897f12fa164c5ec8bdd000e39442ae8d3f11ea275451e5159a31e003c06885c8a29b0bbc1798f9122993bae35687f71dd545363188d4ca29720fc8a3c97f08ed344e53a8d12a26700240068132a26323cc4a1512591c63a4288eca750f16206275cc72d1d713fee7fd814b07aa484a88cc34500c243e643883269ff743e47fd8a45891e151c522910f0689444664b8f90a21f0e9c1c5510b891e29141a250f9891e3fec2a38ea906c635d47c850eb97ba34d42ab85b50b761c242c950cd80ca2aa27fdc3e11ff5432e498854ea17f34f465a46d18da2151a394c29f234a3e442a387290169417e54a905f106d1b760038d3517b234fc2c8895112fa1b744d64859891e337442c50938b9621542be504f9552413a845c0e7053d420e3cc87a50d5d41f61f38aa8a0ef17ec357504f9b3a311a824c68122152c6e0f78b1b165d41160198d8ea0871a0482150298f1e06b41434fff97de30bc3c785530c32184445885e09fd7155447586129b9f1c5c2dd4b0d985e1c5c82b474f84a61d3c3ab8d350aae184244bc5570b65052e1ea8feb0a12052c1e383d1079a01945548af10fc2244c44b854f20ea0d647838451092234a404287210b920e2c25c80e70746064c52d8aff160617947438e3b1ba2376c15d8bb11e6a28f46e78228912f0f541e88065079a2aa4578802b1fd6052c07d8d691ffe02143908193112e2c0c2aa8b0c9fff0f341ea83d11ff701945549074912f244c1ea802b1fd6052c0c988971606154c38a8b0c9fd70f5463d4fe78f2623b45094fcf9a8e1aee46288c11eb11ace35d86b313593eee1ea8fb987a201927d6c02b0472172c0e0888d0af93e9e4be87df147d109e4bf842713693e8e3c8823c9717304c5c54f9b838a09027cbca07136d3e260d681ab1131203e354880e9ee309243ec82ba9a1325f46844f6b836a1e3c1434f2d81ce185278fcdd118d509ce25d80df04e53bd607d8f429dd7267c52b485b90b62aca76ac97914ad04ae421812a9da7019c0074e658b0a160c7324e8f8aa218b2742c89312693a0e27484fb125e0ee2451c843108a228a711c9011c4539564f588cc8b871a1c2e14e2989da13cc7534e238fc23cd2707c2f11be30b1c7f883ff1cfe11fc1a249998a4624d46a6918f1b660d8442383ff133211fc8754def9f4e16d26e5c77f0f2230ba6dcc45d08d22e326d4ccb91b4f37d44a14da383b60af26b6c6b516911cc64a987311ad936463ee85811ea5363672a85b49a131f7c0ef8a3f22de0af21ddcb2d077533fe462838e99d3117410f40e385e20d1201bc7a71542038c01b4ca58356087a4b6c68712d932661b08388897b2b444d74037806e12f42e44c8ba176318e44a893290d325ec4344a45891e0bbc42ccf910a8d1b461f3848e897b1e9c5508a23143e12f452283fe81c7288c50f85c91f02002c071862b0c5a1a1c42c86d0806f00dc2e44975899a137c5c640379b660d8c1fc8f9107fa1e9c5508e6303f6288c7b9885b065225d401b86ab0c5a35942fc867498ab13142688b8c81f703f401583d501f52e161ea802a81f7039c07d8b8501fa00ac1f48f3e982b1144694848f0922128438f905897a3233c64c458f8b1e422a5e7caab10092f1e18c87f297670aec21782b6974f0fa401548ad915a44625d1c2f1068a2e261d48388970b03f45acc3e700552bf6335909318a92bb60a6814b12710d2e33986670b32165431490b90c5615bc1a5800e951724043f0864e94871af40108d6a93e31fd441849e78b063fea4cbc1210d16322a48bc71d011211c453d82291be2206a487c0e105b922d63c388ed0c3121b605392068f7337940d0476b82fe2e12115c22b05311c4e3f28799105d1b8e4be86e3147d198e33086630e251d9626791a68e270b5422282d885830b0414c43a18742) (ReplayFast.packedGroup 6 0x160c35a923704022582477ca6d14f214c2240c22f1d32348c8d38fd308d638cc38e802b0e5a36cc6b188ef090248dc2988dbf0f9e30d440d48ef845e38cc74c8d23234e1c74015872d1b6622ac6b1846b090214c43e7881b187e30f461b85850b0616040528e070d6a34fc6158229044e16ec5898c5f133a3ef447785430f1209fc5fa44818e3a1e1c21a881d186630f461b8dcd014a381c35a8a151422089c2a185b9095a10bc2c189c286d7134c6f5422f845e120418e811306d508ae12e822b01610dae2e4836b1d31120624089c5079e0f944f24ba391e62414551c363017d2706481903e919b3e4c0fd47f985b602fc1db81f51e651cfe47989010a4602fa240c22f063a1cfc24047699b5a02c239fc3670226172239ec1d1091b3ccc05f42fd87160ca450d422f845e124c17e89c5091a0f2c2958e988e6f270450d45f381022a8a17ec22f05fa124a24ecf05083712740d142c181e2174c326864b0c221f5c8d841f98d5207e40eb823884db1da4136422f938a08bc0de83e5058208bc0de89c501021cb43e8841b14da29e41e585319d32277c6b98db5128e00ac6d989b90a46233492b80bf01ba1d7c2f9441b858227141178081037a1cdc74c887f128e0f2c6d9873d021e35e42b880bf0836110c29883fb0a55106e6d985290a460c94030838b0836363a39ecdb309d23a0c8c780bf064a40746bc8449208a0e2239bcd471d320f2c691472d8d0a4412297c4f702ba0af2160c2c10e7a08fc120852f23d61b3c788452f845e06f417ec3e5138908be117873d047e07cc80e82fd083f1a640d242fd845e1cf411f81f3203a4972117c2c124be36b48cd925f1b5a1fe439b83f907f60bf492f8dad0836107c8d28ba30e5a1cfc11782d3033a049c297869b216114be8918a970a5e35f467051a5834e0bf439b87cf24be36b4160878b14be49948a18703033a204c0738127186630dc68f8df51d72498c26c828e9d732404693c8e112851cde92f8dad0e6e2e8e93291428e6f497c6d689c50e6e1fe66938d8e8e6f3ae43fd822f05b6147c1e5852c85fb497c6d682c10cf21e243fc88030e6e469411f91e11b1e0bf416d82d50e061dbc3b181a7083e147c1218ba301ce0a1c68f8c33103a296453c8a1c9747067c5d18684a34b497c6d68d268397072c12047378a4a1cdc16c81f303ea469400747f98582497c6d687f923371cdc693c1f324ca003a3fcc2c10cf21e2492f8dad24ce003c8a181f30e063ae46c787f9034e466c16d8243033a039c9358a6d1a4e0a1a935c9c5242e49a61e7851aa4cf497c6d6926582260672168ca4f05a234aa92fc11f137a271492f83cb24c72a947fc5261838e363a92fc11f24bb2e8c4de50f9851e0a2405e825a97470f3c4e242c1824627140ce82c11b5a35e41e581bc8583048c0ce81c11b1e070437f82c0938b1b546b447379b1e08fc39b81d68dab271424a8dab0daa06745d18d788dab125487c8dab01ce049c0898123023e003c6bc8319200643641a28e31196a0bbc1c389991e7629ac81f88c11a7a1a6c39e8241034e3bfc36786d5144210d43c988e1051e385e70b8942a1f312544f2c1bd218d271624a8dab07a606f42a789e5138a08fa4f2c1f303ea151c7d282ef21f11c9650f8a2313ca1c9292dc8650dca3b926a1c8dd1a852e7e2a98717035a2e7a81fc8f3120240fc79d5259866a0e2a084cdbb0226042292bca97143946e64998a8314aa339c8dc5063a0c6183a26dc4db24ab06ac14751bb88ee3a9c353874b0bae46ea929c57f0f8219ba4b5c96b0a25494605b8c8d19dd492638d871d03791ff61e7831e8fef1ff43fb87250a2547d638e8089187f30fc40d50d78e2e06b41144679a1ae19e401583cf02ea47d286bc67924a249244ec90d721a9494633c812513b1493e7c2924d908621141bb524b8e3a29ec61f8888a49319e409389d8a48f05d40d1524583b6089a921c17309ee05d2920c721229d21c64388376a0cf25a42895019a03224c43f287951065007600e9066a47f43140d152318d7e0a3a3a6c2490e9a0a2a917c3df00550c5618a8acb107d47d60d091f50055489e3c58ceaa447014c02c8dae92cf259c289461b8c361d8c2b7856d001e211c46280e4a43f346c15c521d814a332a6e9ca131ba628da90cc2b904f2088a07bc24901ed1e0e3c18a1524232834905c4a713b948060d58222a3eb0f6c09351ef88ee320a8f3c3c9024d476e23b8cae8ef309243bc828aa35306a48d451979736261c6154ebd9d7a28fa83bd1971d4d186e2b5861b20ed46ae69f80b7185e32348d551d79b1e1bcc2248344a39705d40ce51c79b560672180c2450b1d06f60de84930602151a8cac3cf1af1449688e8cdd9b4e30da443c3cf21990c0691390cd1f220c041a4c3cf1c610c0691390cd1f220f3c9138f91138a24c454790cd120613a43e98a9b14b2124c6d5823f0482076422281a707fe12d44438345112600cc1808349218a40240ce867901ce044c091899b11c2003c4a1803b23e90d260ae80ad06924472443c061110e0c9a427c15d0c9906f6249854f109e0fe41fd849314b243344988a8f0fa6151c29981bd1b56480c0ce81a3138a38c466e82410f16106c40c8345186630dc18c8d1f1aae37d486a869b224906f61fc8a8f07f6124c86685470a660f6c0de9193863a044c7b241bd87f2)) (q (ReplayFast.packedGroup 6 0x31ac6378d571ba2185430c8d430ba2154c785862f13ce28e43ed852123220c2460e4f5783920e8428f8aab1ff13b6e69a89749b1300c405a8fa5052a1b2c0d14ac59f9620da365c3a124d236aa14ac165063a0a521d0ce430a3e146c1d08031016a2aa42a743a1839200c405a83a111c63d5c85843a1806202d4365802b03922b141d08e4309d23e942008d8902e61a149164d898f0e297c3e78913102630cc6188d571b9a37447628d11147a36244be897b12fe272c30c8ea72322157c05b4e43806244d26c4c9130f0e297c688897d12fe0dec56a4ac5839200ac3c38031016a1b2c52f9019241e1f3c4898813186e30c461a86b51ba2293434b8d11147a25f44bf89cd1396151c7d2840122f2319a1d0c1c90056138408383a08ff3035c72143a1839200ac3c38031016a1b2c52f83c31b560e849048913102630cc61b8d571b9a1b6c46c8edb073614143278ad50b1a35fa0e4cff9153e0c7c1e481c88ecf1f143aa8a3c8e8322ec4ed41c98ff21d9c7fc8a9f063e2a6c0e48031016a151c7d287411de627bc5c34741a16227bc14a819d203a044c0f991431b1e1b24562867f0ffe1d04609c6ad23092b1634d85c693df0f3c6d547f98ece3fe454f831f006202d43fc81270a8e07ec7d283cf05dd1fe67fc8a9f07920c7a3cec96513591d9e7fc8a9f0e7b0f5418f46278ade189a2d2c76f0ece0b5a249cc7321710b2e4218ce0852b0b2c9308dac825b1e4c47086150ba62d2c69a8ea712ea405a018cff90a2245a40188aa907ce04b2135c3610e7904b614a8031025a3fe45548825034642c41ed8daa83932a847fc412d8a220a5416c803104d60fec134831d0392333c096848f05b607cc25d83cf0ff104b634c889a806704b4019838885370f3c34c42958062144414a85471e0e41f42474295806214440b885471e0e123c116c3cf155100c6288822d0062097c1188dad0ed20b640f98ef31bca304c3ce4231823a3fba018c22d0a2212841fd829500560a6c3c491230a8e3c1c5388451091e2a4c01882310f9e204c6198c31186a37345298d57149a124c80c868d23061c044db810b12f625fc773852108ee2b445d690cf18ae09ec8e24493852a08b489183fb053629c42888547006200ac3c48f07152608c43e78813186a29346198d5708a2373427088e3020e315c4f742318a2208b414a85470d0a0e84118826902e62b12018c7030e36029c4368d03034636246d6816b005a00c214ac2950a22151c1fec3cf091d0a56288822d02e20a542a38f07091e124c55583fd07b60d821fec51107fa427c1db8a411e6607cc16d43a18d0a0e82018c03111021692118c09904621da214dcaa5053534e6218898c93df236463348cd9aae373430c8a0d12a2159a388c7070e2230ba368c1831256427a116c51122d20f64895851107f6151c783848f0da200ac54f9213045a34e4466913313dd34e60059039079a0d824f7c3fb001e0d9c06884c107160b643b382ff108627ba116c5111e0e1b4454f802b0a8e123c895822d18263ba41e68d3898270a7c14c875d13ee304a6fbce3b17e534be2e785d31a5d1b4628886d08f3b07dc3ce8df691db3ba47f748e391da238c015512b8a22151c24783d90a22151c247825f04d212ec1f390398056172481c838aa20b2aa42a441cb8d5e333c0e5510187fe09a41358ea9039137de0f98df6a1df0bac5a88bea8ccb199412d509587c200aa822c2d705b603641384f8999260a2c14782491f110a7614e8ec708493f9e1118229007e07c2779c1f703e639f46f2909491b323642e886148a073c0c3ee87d7185d0a6e0de8fa52441080620082011de60a6c34c85031fce3dae1e590208a073bcc14d8e3304021cb434c8db51ed610048d3904d1ad23a6446285030cbf1a640d09215083d0a6e2008ef30536197c100503f8d4a096a80ccd0320450a6e14d8fe79f4a3c1a7e7c7c310313dae1178ef39de608027b3c9131a2108061008d6890ff39fc1ff420184023a6443f8db31a463d9c1dc918f064a10f41f185489ecf10041f18f90913336cc7be838b005e3e4a09dc287035a0a2c2058898826f04dc005813a9e87136488042c182a60b02775c3fd1dd53a6e52d8e9a9d73296c8ba4e0994b6382230dc61b0cd91b7652d86dc897b29bc25e43bb94b60eea70aca5b227d1e0e35187829aff296c70a4a5394e2294a362c6c51afd17963ed85e48d8f1b1c4b6473d87fa1cf2660ca5d1d71322653a922698cf296c8a7477f8a1e3222029c05318cd195e3bf8cc08ca3194432b41f9801207e2788ca9f1f9d114e35684528e6321343984d7fa1de35fa558cab100550d961b2802a8e7f241439f4b9f8f1e2e7a780c4e11fcd3bfe0a68a8a9cb71bbc72d4ef582063daa5e8ca5d17a110d626b84349d87240c7804e838fb647c24dcca83137139c60a78f6698af297c62b4e3f89f644aa4e3ca89138d188635b86209bd719fc919486d8cfe21b262fcef500552d3634a811a95931a0c5a649e5952a39c23b5c67d0ed5271633a8ec292c319d480c48ef8cfe38fa1aac68b06a914c67a1802a890300cc77f4425897e2b22100ce990402100429542018e5a3a6469191a71fa623bc117846b1c661c7401588ab1ac612041008787103a30f461b80a50d6a08a491b85b90d7e160c2124201805638cc74c88ab0a621f3c40d8c3f186e) (ReplayFast.packedGroup 6 0xd72133ca6f11b6250a132c03103f2057428487e1009a0af211dc3c900620b0c11d8f0507b6123c6d581a302da35e4017802d23ad08ee1ed8805058636ac247812b11c607e44808031037a29bc555882b0d2a1a3c42c823f020e1e4c27081d9128631b46358d571b9a3a0c3f18eb515aa160c4bd830b183507e60958031058606f411d8dab03f2491c5e7868283f30f2411d812b058619e44708031037a29bc804868303f22aac61b88051bea240c4a1423b825600c416181bd07b640243418aab188107e61618679025600c433f868324921f4c91a41c78586058609381a4825704ac0b081f90062221c2a7412b83f2151c17e81c7058636ac0b081f9215200c40de82671bd61bfc11d84811792363c11f872b025614cc221834521b2171c62e900c82571e7c13284b709720a7c3b88125025617d2240c26703f20b0c01886ff1b56058485484450a6644641fd84b518ba02b2133c161215200c417e8065038e0b0c0de8dab03f2120422285330972446425482410de6016c13344819b56363c11f87350b8e12040d181a5068a0f2402e901c85fb07e4550854e838f0b0c6d590a9006205840fc81bd00ca29ec3e9924912060bf42508547096e12d425c81c712061f4c53d8509091a206c1e48c33187a30c42e4838b1aae346c6e880e7203a049c8bd8a3d0076234446e84a912f6363c05b8d3f03b232ac15c874f13b512a642d84810d9e2882246c0ad11ca338c092829e85fb00c416181bd00ca05846d581f907923e6c2a383ff088a110c6c7823f068a1b24178924d03ae048c0ce8c050b910586854803105863f7452c90cd15421f4c17e9249091a05840e3c94318ea377c40d4161891a0b0c7ee8aa100620bf4924816103f23d2485487d3219a29645228afb027a35e40b380111b26391434d81c703b2206c61e8c371a361b6c15b864d15161d5c06588b10b0a12a20e3c2c31b5600c40de8d8f047e071c7b08f9107fe1bc47404afb858636ac01881bd238e068c34d8127022a435486d831906ee49344358f84948b0b0c6d5867902ea239457d91c6891b0bf401882c31fba43340b08dab21522a8452c81bd11e623d448088fb0cf205d48e38a45091a239457dd01d0632442a522c1230222379428ac319249d12361618175238e039c6d592470cf200c492487891a6230cc68f8d570c3218546a185530aae02dc69f883f16222fbc5c183eb1a9617843bc8d410e950bf601882c31fba43340b08dab21522a843e98a591592291447282fd0f12206461b8df51286240433f924685fb0b0c0b08dab03f200c437f88591af2099e2e381a282c300c485482c31fba2a848668a5903f206f42a384e91f2214542008161014e2b24901819d0346039c33f826707b6048a133c9010fa61e2440c8633186630dc6188d1f1bea37444a18d11147a23744bd897f107e11dc12384a7051505860fc82c30a8e14547c884e900623f7486681bd21522a843e98a592492099c17e881b186630f46188c351aae346c6e88a4d2326480c0ce81a301ce049c3c4869b0c66350c0b088fb17c9058605b8d3f163a2bec0b042fd83f20b0c05091fa82c3472c80e803b02c207648b68d8f0db23d8411f416185720af4122816084cf3fec7ee41f9858602d4247847b03f2026418e808d04ce143c6bc836d091a0eda133c48f079e0b0c0fc80a7091e42a401881bd219a019434c8ba5202d07e605a848f21520b0c01881f904ce4334032841f1fba3c1c1ac811f09720bf2133c48f04ce2a84620c3cf1fb9099e2478031058606f48548a6303f2099c05a84a108a21f4c812867920121e2433f8819249230cc61a83cf1a3e355c52691cb230626dc073897b12fe18cc6a180b71d4e10346205025a152123c16181f9016a12141e7852b8a1e0d841c585c90a5600bc6bc90e895931a2c81241f9891e07e41ed90a900620b0c0de90cd00ca3f7434c8b4d174a2b220fcc267090a0b0c018903d219a01947ee86991b32405c0d181a50e4e07e40688188a02f0b0c341908c84cf123c01882670f5601941ed848f00620b0c13387ab00ca1e7c091819d202e08c48ca5017806209cc2e44267858600c4133901704e602b40189039219a40f61ed848ea07302d480b84bf143d405e05a90170a8a47f280bc2c323ba3c1c2478ffb9ff600c2133c0b5091e00c416189e904ce477450f8ffb87b64332387c97f14761c3c51f4ff98d6e172a7f7c8c70ccd124e2ca8599092505160a2813f1a6919a633986689f9725e44e34f579ab6151a622ca9b102125ae4b58e4c858700c4161806507ce3112721c50104b1362624b80db077131167fd8030858700c47fd83e7058521163c88a051b963c2c38489ac858700c4161814b219a3f72161c3cd152a3f720e4c287099a096a018c2c3039200c405a859c8d9722ac1c7459d87aa431a161c1c9006202d42ce86cb0a8e3e9428d81c3079a0b0c6c791d9058d1b2e0158031016a16740e485470a360f347d2851b0a2e0b1c1779133071603541ba818b108a42ca161c1f3058631122cec031016a431c1e381c88743347c6ab8dcd051e18645968a15082246f2184d23b0b390a56356903c8393390c0e4822f0a360f248a041c99c86362401880b51f4a0a54200851b0742147c48184e9039229bc365819d01ce47fc8f388e10f263d5c34a86832312072c3a4894318da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x433403286991a8e09b405a8fdd2086066c916812b034a379402d805f0236230c24780528237046c39d87a51f5904ae05388c31b5502d6095826d11c600c404c90cd0586019434c8d47037a02d452d820684db0264161921304da483a05ac0990062433416180650d32351c05a8af1241e0a8e1e1892a816b026405a9212840f440c73740b5813200ac09587930062433416180650d3209b4270810705463c14103831d011a1adc06a854f013200c403282c30d3243344488d4710d602d423d850f064a0eda103c031058606f404c802b0256460465f80650d323c143f090cd1a8e23cc0d1813d02da35e41da802d0a92114410382390e06333c6ae874912a63d447a38c03107a08d65268c66840f11ec018809900ca0b0c34c90cd046a081c354908e854700c404c90cd078641d2136c0310132433416180650d32351c4358fdd209a0e4c4629075058600c404c90cd1fba019434c8d4710d606f445280a70e76068c0d286211c6a0b3a064ca6f141a34044e48ed4813303241368d5b01320f6c8b4426d8792026211dcad1136e042c19684770b76154c35341f98fba3aea0e3c8bb0eaa3b920cdd05f21f61c9c84140998586066c04c8123225a48b204cc0990586066c8048031019227943e8812b223a30dc6fa89ef01320b0c0cd9009120a04ac01881bd14de349c0e3419b8586066c3458099019200c40de823b091e36ac0fc423b879e02620cdc0990192066c1fe82c30246279409585470a320a8a0cdc19b01920b0c4f2812b0f0e238404c8031037a29bc11d8c371bea250c48283cf0cfe123c0fccf9b1c9a151a0cdc2c313de026606482c313ca356c15f819b0132029c18e8d7902262e8c782869b03f1066e06482c313ca04ac01881bd14de066c80e8123024e266c0b688e1034609b44a18dc704750afe6ad8939057d066e16181a50336067211dca6f223a41043e8867e8337066c11d826d0256238406482c313ca00c40de8a6f02ea1f44892423b819208ea136c0c904760b0c06489e50336356c47982bf0d36029c01887d102561e1c470826d223a04f431e8c33033a355c79642bf858605d47fb80be84db00c406482c313ca04ac88e8c35149a30cc6e688f303361e1c4708d5b037a29bc47e88f7057e254450689c90a8e114405a8485135e0d8426089790e7e03641368a56857f00c406482c313ca04ac88e8c35149a30f468d8c331b9a355c3c388e11ab606f453780b719562eec15f8249048e27745098a0d04f6137c4a985470c2a3a9c77384510e0e110e4c289b4857f03240958031058606f453782bb1766142c26682fc8337032416189e5025600c40de8a6f0cf22b243e8924903360afc61e8c37186a346c36d8a4d047607e447e88f70902114405a848f1ac2128408580b708862ecc753448181923d5a221cd3f17de091412485df23be46aa17eca15142625544a880b71d4e091c25682ba83f30afc61b8df500620b0c0de812b14de07e44a142bf858603244f280311592492433c87d1024e04ac0de8a6f223a204c3b9872883f3066c01880c90586279433c87d1025608ec88e81f9186e1b6c327423b85863d5c7f680ac83f304ac46788db05862b2433c8583107e2e0c05b8b1d0b0216140cd80c913ca00c492481bd0fa229bc88e8c3d186e30d468d86db149a0fac32691ab22da1d420cdc2c30192049c6ad813d238e0674046826b016a3d5a064c12b00620b0c0de823b01923f7455580cd0d1e00c416181bd025608ec0648fdd1556033434a882903f224043f08a6f11c2250c6368c6b18de355c71d8dd11b7e066c15f80e7203a048c01d87931fbe3ad42c18fa71d060abc54542bf9b9a355c161812b006206f4394819d0f2604f46bc864f0c9a00442c285810ba6173c6978d851d6a254c38a8b2d04fe1b020cdcd5700621f8409582c3037a01a418e819b01721ca43c9826502b20afc32385b90b6a173c3848d84857f05643c98d570c6e16048e18d850c1d0996327864d0b0a16042e78d851d6a16ec08187151a5d0336782849d02260c72064c23b03f2240401887e102560b0c0de8a6f0a120f3c6d580c9147a331c6fa80cd1a4e0b0c34781c6819b04ac01882c3037a0f3c2478aab0a9d032601881f902ba142448087e10192332c6638d1b0db6193406680cb0575033601882c3037a04ac0fc89010192331c6fa82670fc2057436d864d0c9e332c56d89cd1396273c284823b14de0afc06683a510ce099469f42bf96d609965f78d270bbd032609589cb139e00c416181bd03f208ec1e7815d0a1224043f08a6f22f63e9c4bd897f04ca302471d8d1b15b631ac13380b7107e2c745658b6d05fa07bc18982bf074a03241ae42fd8256272c01882c3037a07e448087e114de45ec4bd82651c7631ac133883f16da02dc5988c3118122b6c68d89cd139e08ec1e78dab02ba142401d8005203a0d740d283a500960afc4a1825911c24474347426580620b0c0de81f912021f840958a6f22f625fc4bd85091f4e27344e589cf04760f3c0ae864f0c9a0bf4590804f16ea2dc456b8c6b04ca099c0f78d3f057e2fbc4a180cb11c2177a17ec12b139a00c416181bd139607e448087e114de45ec6e0897b0a123e9c1e78dab091e2f7c41f86a71092236c1338c6d18ee346c13285910ab2214416f8870809f2b2c5b680cd074a013c18940cd819a) (q (ReplayFast.packedGroup 6 0x12fc8224bbb899a2dd6123828a96e30ad415c81590fba361a562ca9d220e36645624b39971a37ec58985d323c92b2653684f91ecd17ae1e3830988a22b241e8830914b2297c2f54309948a35c43c38a450e3a207461e8e8d15920f4457d819307360f340a0814716722a945498d6f1866355c3c38eb11862374461b86b50e3a17742dd8d350aa63f8c1844b3995920f447684afb88a2039c2a78547154a3e9423882c6959329147238064948b0f4401849ef87be35a2427c7e1109d266e6bc91c688bf1e4c1474407880e118c230845f07d20f7c117445f880e117c2318d688c3f039c1478ee8880f101c201840108a200c423484650c3e266c6b480310e3a1e1c4708a751bfa28524f2cdbb0339266e7d289959262152230fc03108d2100422889951262187c7c885488c3f00c423284691ad211440188469132a24c423285490802393430f88e114ba240c6d491f8932b00c423484650c3e1c740328a7511c2207469291f893130f546b4461f8ee61e1c3c98931100a187c0a583d522ed187e498880502561a0c30f496d8aaa2142461cd1f1aae0a2c308875704b522fe51e88611475177603f8fda84af1a8c4b28c7917960a8471789d30bba095c60748a989f23442451c9df1b6635cc2918a4f231e0ee44c889950649221e69f898918a92216681923880db03e4036487b88c2115423b48719ca22ee428648598512083c15b47a587ca38c23c1c5231a991dc626384d308ed1d9e47e88f7016d01e626380788e9f3a44423473599ea18c2273ce2f09cd0fe61fc83251d211c7e3188f3a8e3b1c7c38e82c31c620f94719472b8cfe0f941e980a91aa91c9e33c872b00550b0e38f82c3092214ac1f38e4a88972f54617844b0acd14ae39a871f0586121c2488e4b0e3a1c9c3a787d10a5629d488e8c371bea1d9c1b488e1079e250c7c88901151e3c1a1b4ccdb024e17241b488848a571d9c38f82c30e9e336c24384911c961c741e7852b18751d9e725871f05860f6c248474f8e3e0b0c2488e4b0e3a1d3a393c71f05861244725871d0e4e1d3e1ed847a8e7f264c6e247278e3e1c9c394ca8f1b3d0036006816510191c9e725871f058612442438cdb0deb0f3c1ed852a85870b0c38f8a8f0a9d0b0e7258f1d079e1bd439a8e4b0e5229d438e8f1d0e061c9c48087cf223a0f9c61b86db1bea250c470812705851cd67258f1d07ce392c38e871f110a3c7439a83db02463df239ace4b079e3c72395c3d50c611ca678e8e4b07b61ca22efc6470c9e031c2ef47298e3e1c7461d871d0e3e1c9c54d88851e3a392c48087cf0e521dcc75183cf11311ca65348a9b103230c41e78dd10a92226427490051ae51c9e38e8f1d1c961bd41f3847a8e0f147c4018ce68deb3c741ed8e4a8d9f23f447b8d3e85871a2c0d082c31af117d648087cf14d2236c46780b70a4232341de85f51862374451b8d3914791b26318909687530bcc17882ef1f2218c48a683a922b1045e08b836302f645341c446c1951e43822fac7c30eee20622e3c7cf101515961e691808a333f248e687232105142e2e889cb184222fc65c8c071afe283432684c70faa2b42260c06f00f634ba25bc06f22a112d63848e831e79123e2e98610891b11ec24083db0cfe0ff2242c10501e634d2225c1a90e950c9e225887b064d120623d8d6f015219fc1e4924688f723bc33f901b023e33f491f43fda19a39a21c9c59904090cb612f88a9210d0b0e3458dc90ade067c2e5813d2345014e0298065079e04ae0298065079204aa0d7c1250d160692095c12b0152014c03289050062048c59c81a50d160b0c71885090fa2057438f88891a1230cc61e8c371862346c36d8dd1057a0aec327864d1216081c51e917b03b612c4065897b1c3a3ca4183878112ae15940d786c08587019448280310fa2428c853888911c23372140c1df187a02946198d570e3e02ac2ba822108d23ef430c419b92a61e0a095c05300ca241401887d102ba1c7406d81231672206c61e8c37186a346c36d8df50d6a2934451864f0c9a16142c1812b2146429c1338943119e0b1c8d5883f182e39343a885db1a16321c2a381dd00fe1144101412b8e3a206c6188dd1186e1ad461e8adb1a36142451e917b0ece0af415d88bb03ba12c4065804f1e522fc4648883f00fe177c140898c81b70f24032405380a604ac866834302561a64029819b19fa48e408880db078617220cdc12b00a600c41318fcd0786248a095c90500a6057401883cf011e43f404d8dbb1bca1f8428483c90256296455082bf2006066c34742bf81b2036c14f829907121e9417781d4853724c439c883684db2a544b642078b9e1f5c32641bd811248dc2dc85bb0b06154c781850305662e34232822680a7014c34c83c900a61a64482868f02ba048c0ce8e35053643f43f085090132298c0958aa1033720a4470829f1286090c63b8d1b057504ae018854f1e0e34a42419079096e1e940ea829880a7014c09181a48237420c3d287a90e4620d437a9092816b047471a819e80a70f0c02980998922432a029c1a50246014c1e48d6e80a7069409190fd122605741e490cd00621c840d28de50076049409180e721fa1f8413a88ab0a9e114469484831e0e12dc0298833101e3ed2029c7730f56420c47186d91d6a2fcc5fb8e3b149a19342e78c66806300c416181bd0132) (ReplayFast.packedGroup 6 0x2d8c76b8c33187a30dc61a84e912f2347c6e680a50db637d435a8a4d19f6391c6b0868d245602ec4a18a1311e624044e48a4e81771e2c0158941119e397c81b86791d3a37a405d80c10f86496c3254e5f88623a9c72880b7177225ec2864e4b9c4a11640158dab07a60f7c09389bc9c8f25542318d189c8b067471e8dac8dab00ac1e98e2500560f7c0938a770daa26f26f4c6791bd23a7236ac4591c4a247c33c802b0daa1c747228f0d186e1ad46fa8c331b9a347c48087cf006601a46dd80b90d921e2c5e88ac78f161c744a18c3f0b76236c2c18585003a2b1a48fc68f123e14d404790d49c8b14b40b88e851e6202fa712c02b07aa2e9c22c802b07c205da4cac51b092226526fec5810b61371e46d913c9b53264c75345898056250447b8a1512a2162243acfb321f11ebe43d883e8067116401580330f5e21d46c9c31f0792049c1638f6303f635ce7d2833d9b5a151c19e819c90eb21d422c80330f5e3aac52c80310cf200ac27081772042241434782c31a2630d45268d731556322428f8a070a8e11444db4d7390ea00cc22c87af09c235c609388d78922235a43ac0330f5e1164015812510ea1b22162c29f04ba097c6dd8d29033a0b142a3487587920036018851b218e26f469484791b76097c00647af8066116401587af07a613547b18dad024e0b1c67a87f31fe23df480a808f06320ffc423887503fa019a3d7c02b006611641ef86c9824a1b240ce809b1b76097414f82990f5e07ec17781d51b551b267b18dac806700ac5d386c90066352e550881080672e9c015803308b213841ea81768e7f34d46dc4177a18e2f1c69490f702fa05dc639800f05e23262364cba700561cf401586c9174e00c41618033010a116468984e10f1630dc6188c3507aa2f1c6fa86b51ba2293439f8a171d9a45546b288f31a95359653d826719d6233c50392509a97146c3f487f2942f24e484b473f8a36138453d803105862aac6a585490306074469446c9974e116401586c914b229d453490670a26147c6258d651ce6285c39f4d65a1a242ba364cba700561b2428eca8f0a391b2601583d5174e116401882c300660214015831f1a26138461b8c31178e224c35a8dd10d92352e3e78901099a137c64485b911b6233c5008583107e28f451b843108ed00ce0158ba707aa00c40158459218e34a4241825f07c204bc1b0829f053200cc3d781d49443146c18f81831b6e0b645558802927b12442ce477f82fa0c643bf831903e605f40498067231221bc2d04291852208e248bc1d108fd1dfe244847f18c207423bbc40d136d11fe23f848907fd1b1e47c88ff107d116601583e508b11b164a78a208d7b2854509875515a108ae0b889bd04560c722fac1a50342009c6bc44bda31a12f222cc03108b217d43bb8b590cf21af43d38aa10d1e20dc36288330dda1d1c40786c71ac91af65ac86790eee00c42fa84710e421164044802b14f61f444448917186e30d435a8a4d0b7626dc01086bd109a10448a4477788b200ac18f83cf005517d601583cf0be91b962c180b68beb11640158b5907b62a6c0938f7d03f63fc43bf8e6288b300ac1e7845900562d641ed868f0062049c0d281a11a4e098c72f8d011ac911961248c0c88b300c401582c308b217d41e784648beb00ac53a808908e22d6433c90610fa230dc61a91f5122e1ad452685810b0616ec4db8021127a1cc446788f70eee33aa232c03108b200ac53a82c301122d6433c87d1103647d461e8c370b02160c05286b50a9616ec2328a8f1fa5119653a881b1862374461b8df5187a02944808943119e236c2fa80b70d7a3234114898d08ca28dc4e78ea688fb146c018854719b611f42b4c25f129a074222cc02b14ea00c4161808907ce0f3c33c851b02e2116423885691652376c5958df50d6a30d464e85b9103a22244db8a050c7e250a2b4c471005629d40448229044e076416d87c1111226848fa8c37186a1b9421b85850d6a29340f885bb1ac21a3458c80210ad1116653a8031058602247e98a8f0f9e240478691f5187a30dc2c085830b0a02946fa86b5128616ec46788db0bea20fc35e8b210452088422c81f09a8311c40858c03045134e6798838a9a4f06840d280291af12c1e0c98b071285348635f90f89a0334046904d2599fa15bc6bc819e9a431a3c33c802b0342444c0d281671cbe0f6c31483891b6643fa680c02b07c207ea673c28b051e3d748a24ce38ce618aa4c9c8f511f602da192c057064926464c889930b4531061b1833b1e7530ee1f48030980f0c647988f3a8ea70a3c14480bd09561d4c6fd4a5f951e386a2a0c78b14be15040188a7909b220746198d1f031a0a3a52fc78b164a376c68f8c351a2620748ab802b14b229e452f80fd00ca147c14784e11c36152475283cd19b60d8436845418f1608842a082b1180a348440a4541831a08841148429027a1e2c6038d1f1866344c40e91570056150452f85eb125235a484f8e9907b236ca603c045050e0a3c06184cd09be25d46fd8b1f0d4a07c2602c0fb054a0a1a4b5c0310586207461e8e8d01f6064a3fbca8114d229d453d896b0fee259c8dc4c039f7a1af47124bf38d22152c23b4be58fe219e4341883510662f946cc8e5b0de2277c6954be58d8619e4018848d0f7a1ab43b0875f0e8e34ac336866713223eba2d2c2d70b4a))) (q (q (ReplayFast.packedGroup 6 0x2012259c03105861f4438f88151e1a29ec3b98f9c86cb11644cc82b10fe600ec5e38181229a43dc7ca81fb1a5236cc097834500b232d41b287a71542271450f89f521c10d964cc80310e420214019845900561fdc85385470fa634cc2748f91249630dc6188c35080203ac35a8dd1149a25ac2dd813f22ba26b43598a3f109a25944c98c7e85631c9c15883650a6200cc07d802b029a2664018808503262c0468f8f5d160629346df8ddb08b212cc6ad8a9514be4384537872121da11448aa8cfb0e6226da259c14d0062021407d81931606376c57f8dd11c763a1c52e89010fc22a2c2c1858b0e422ec4259458b8fc2053401889311c3613a47c88b8f057628fc200824709f91576228869689671c8453780fb010a064c5808aff16062c1468f8e871bb636fc5268c751eba44ec2dc82671286233c9208b651eba3a9c5c680b7108a162c2c38ce685630d9422c8999178e25c4015836512c229bc33a80330a6203ec393845913322f1c01880850aba33540c98f6f027a04fc8a690f71a520d1444982b109660d1c7ca44b3939e091c28086d709662cfc6658f5d050a3e9c6c342b1827e1c8453780fb010a0ac482c8b2516522cac68f8df5193a3d744a188cf24810ac639080fb010a11a422e8db908ee05140d482b105520abc7068284856305140d4813d0e4229bc07d80851a72372c32b80f50c622cdc59d88491ba2376c6df822121da0ac42ad862e99ab1574015836512c229bc019853101f61c9c22c8999178e00c45808b03160a347c5268c751eba099c4a188cf0fe6490401d818108ba3e541a386d71b72211407a91f68abb00ac1b2896114de19d4019853101f61c9c22c8999178e00c447988f50d2634a460a813d229a125c79d834509d23e441a38401112615743378247139e1b5c25987c1167e2b5c64f8f5d050a0ae41069240982b23d43908a6f01f602140c98b0115fe2c0c68f8e871bb629347ae913b248215645b2c501048e0ad4106828492c326644b04365806614c407d872708b22664018808500560b0c689878b186630f468f8e8d014a03d4145828f17763dbc12281ab1586305482c84230a8e11741b28cb48e4f11644cc8bc700620214019802b0a6203ec26f84cd16ca1c9c0a6819315fe2c0c5828e871c7637445268c751ae229bc3908cd5152a43842288d29136e1a4c503913099ab240466a4d71829a00c424886c11262297448087e11516386c2c184e9171e13f451f4727805611640198999006202142988b65178e1c9c4b8ca95127243843498d288e4f2664018802b08b200cc042853116ca1c9c3908a6f099a137c07d897119aa064c09f8d891b7205140d48d7105520abc1108b251652347c6fa82871416250a6c4ca6f099a41645948b2b1bea32747cb89429ae311644cc802b006614c407d8031010a137c2668b650e4e1c844b88cd5032604f48a68bc721ee34a41a287f300b23e54537867508ba36e423b8145035234e432b83af0a8d195e337866b0a7a173435886570d4d34e60ef8fa7243a088266aca6f16062c145268c751286099c4678a07136e26b422e907692e300ac22c8033133200c4042853116ca1c9c33a84cd09be2f1c47986931a52156409e855d229a0d14449c0590fe515663908a6f01f602140c985591606141c5198a4d1d4e26b44a889928abb23d4479872114de021409e813f0cde19ac29e85cd0d62157482c8b251656470c64e92408abb1c8453780fb08ba36e47538145132606a44a8855d0cae43b477d89708ab323d43908a6f01f602140c98aff16063a1c6df8a4d1ee243b4920845d1d4e264c4a8855912e11c9e22c8999178e224c49887271ee61a4c1ff82ef1a712d9626680fb00620b0c6898c3d1d1a029468d8193027e150460a905904f2151c10684e91ab61f4c15c4a47a1a63dea4f2c03108ba11a47288fd6933300ac1ef8998888b193432788b124b50dde1638ff107fe39fc228846f1b5637c486c82f106ee21ac6bc886f1e76125c1b184451da5266601583d3174e250622c891f9ec6049c7b28d7913c921d6228846f1b56266c00482f10382475a42aca7d09f6240451f8a3d15ea099c5b247ad824a1a3c889471f8fa21c7440d46c9891233522cfc3190302162423f83611eea1c7a2c4c18101260c6486c8345249a18c442382ef21a63cec2cf836123e6019a06ec9350a4626640c3836301ba362418d8e7f108e39541ff436d8a4602fc24b836d10fd02ee18d8f3a806711640158e250176364c01584591c4a02ec48f87ad14f600c416186790066162448283c9024e3aac3648aab22ae32246198c37186a236c4678d1f1bea1ad45268e4500d221548aa8ecd0f8646aa2c4c02b08b2389405d891f0f5a29ec01882c30cf200cc28d887511c625043c59157191230cc61b88f311fa347c6e686b50fd2040486a85891d1226f24a0c125001921d60b8851b024e2f1c4de83b706c636ea3d6c4591c4a02ec01587ad079235c242aca7500d236ec05c8ac68f5b116405d86d48f372cc463f88748dab124486340bb8176389433c845900560f4c1ef81cd02e2049c3648ff118c235341ff8e7f076e0d8c6dd83bf126a436421f885510a61b5416e8c4b148e29043d68a1c8dab09c43b6879b0c5902ee7128459123e00ac36a8a771c4a19e40198459113e1c6c72583d308de0f7c364878b1a26) (ReplayFast.packedGroup 6 0x1384471802b01c229ec38f8c3d1a3630cc6e687d111ee23f417e84311341046632b86510cf20d2401981af0056038453d871f1862374461b8df50db630cc68f830112020464073812121aa35e418c838f077e250c45584e906fa237c68887850ef23c2a08cc6790056240432b87d1006602a434581188ce728643264661a1ba24ca32bc3550ca34254180462b806619cc2fcc66d0bf236ba2cdc0970b360c640be8f988c47231c52b461b8066338a2fcc6610ca115be01583df0601124e2778476869300ac18083df00610c060158493024e0f9c1804323892e02fc1918f68860300ac0708a7b0692186c0188493024e17e438f8c370db61f442b78f35029a193c0738c3d1d1a064c03b8c35149a37d468d8c331a3e03ac1618c73007604bc4a188b122a6084410589b7050e1d2c42583008adf00ac24981270692186c1ea88f3120215ba2fcc493024e00ac1ea85f88c37124c5d381268bf331cc019831902fa325c2f3d01518c233fc1db45df8066144a2cbc8951269124e1a4802b01c229ec01985970d16177c3e885e700620b0c38f8c33187a30dc61a8d1f014a1b6c6fa8a4d0bf211c41e789b7035e186c32b89430a9602ac11382292276212c0ed81ad035234546f48ac30516281c7b285c9081e34943a484930c51186e2f38597005617e41e780330d160d2407089011ab6186c0b38d791a4a2284019868b1d5e265a30dc0330d1600ac0cf8ba319f917e601985970d1602a40d245e78066165c345802b07ca0f4c88944598a9611622efc3550b2f00ac1f3802b174e0f5479f456f978e00cc638902c81bb03743c1456d963a3a9c2058fe68a2731c42e4449386c6232c2fc44598156263a1a4c02b0cf20f9c0198459069231cc1588c630066166433c8673005619ac1ea8180869311640198c630691116601986730cf200ac070845918e616640bf82b10cd636bc2498dc30dda144c3a28c3a8a2700cc5ca44938066166404b86730cf2172c1c7856b1a7a052c3ff417f8302052c0bf445986920ac41a5c0330ce619e467186290ad615bc2b6863102961ffc0bc8daf0b2e166430d434980660d2462d80330ce619e41a586290c5615ac2b78c510ffe124c7dd8afc869319e401583d5056204bc1a480330ce618ac2f387b2869300cc49b42b18066316a14dc1ab15d503860708033069200aa070c5df056200cc07087390d0e0a6c4b986231a4e34021b4cdd11d0e32347538247139e0ae40ef8db084df02fc81a8f3a81cb141c75340e180560ac40708a5914ea29a46ad89670a26152473189351376271a070c02b01ca0f6c07040e5856203945478d5b0bbe1524019836881cb0ac42ef8459006219e438f80e5027a00cc093868b034103962ef8679005624040198e31024e30dc36d8c3d1a3606bc22c87d10d1619342e6868f1b9233f40488d7906c6039412182bb09d209ac13787630c551a3e2ef812700661a2c0cf81671a4a18a232bc0330d1619e40348119833e04f40b3864d1a4a04620d7c0330d1648e45ff81ae8c5b13742658b8c8bbf00ac1f380e08967354440e4459805600cc1aa837f87ce38c21aac03306a90ac601583e501c300cc718403787ca02a2019c02b006e0f2422c82b10cae11644cc84b30066429a01ad0e308a21a3c6944033805600cc4cc8031056219e434b8a7b0e3e30c46e88c371bea1b6c6198d1f0fa200dc480894306fa237c469837f006a1e143bc8f0b13ce34444d085df0a022fbc6dc4035805600cc4cc8031056219e434b8a7b0e3e30dc35a82c308b212cc09287b3053e00d409e819d00d236ec2dd80e11d1d00d625987b313320ac4092829f048636540158033006219e434b8a7b0e3e30dc36d8c3d1a361f4422c864d05761734274862d0a8e00d4369848303a91a5e4cc84b315363f4a347cfcb136912ce01b802b0792116415884b30caf1a3c88990d5011e156e0b681a28967266401884b3005629bc1588679006e238c01984590e3e30dc6fa89431202356c2ad86568ceb34d436746579332151a2adc8fd11ee00c43908a6f0e3e30dc35a922b186a293461e8d1b014a1f442288d2913421a344db8d61094225543b38ea7086207744c282b90446089c00a916a8967266422c80991332116424886c1005600cc1588679133200c453a871f186e37d401b88e306cb24044a142b1a12a00de4cc80310066116401582b10cf2049c1b2815d025624142ad803709661f4461e8c371862346c56d86db1ba2193c3268583214e013e835850914d23dc451e82bd0e8222ec0ee804f195d156e158867900560d94482803313321164095815d024e00c42ad865721fa1c8453787d1223a1e2c6448c33186e30d446d88cf1a3e1b6c6fa86b5149a07e4327864d2456160c6b291ab107e339c2ed8d0b00262b1a32bca5f058e39322adc2b10cf200ac1b28033024e266422c86570ab61a3c0d081a51f0e3f322adc99900621c8401582b10cf200cc3f083650a121164095890502ba44746448c33187a30dc61888db119e346c36d86b51ba218bc15d884f245606b47d1855b048a382232bc7e114ba1424018812b120a057404c911d187a30dc6188d1b15b61b6c6e882bd20d642144278a8b147a28fc0ee8583139626340278c9086cb2504158c02b07aa266401880850066116401582b118be0d940a681931c1630dc259858b9542)) (q (ReplayFast.packedGroup 6 0x24344838e8305e90e0e0158ad50af23ad21b3c0fd025304a477490991f15053e01581430c7a190c68585570c223d2c2d940fd824e0f546b4802b0a16163c07e8a591d7e2994736869d0e0e09d207ec12707aa35a42858127006202142c78383078e0b1c7d280fd153e15240fd85c91a520e8c1b38f8081fb00ac07e803105861e2440e8c3d1d1a02140c9814702820e6c0a7839f186a29346188dd1014a30cc6ab85eb1d62150411390d70b6e2a4c4938803236d16de371862f0f8a361a1c1c02b00620b0c71b9177089e30f405283c7070600c22cbcdf909c5163e09383d50a16156e5548eaa8a170f440934445810a1c7411444218e3a08a4113836f1f7a16dc0f8436f8452089c7de86e70b650d2e441833999ea17240fd884711920e8a17ac02b0aaa154c77242c980562b543c6919114722694507426d805618143038ad4824f049c13683e1056335a471b802b11c600c404280ff0e420ac43c390331e9a30cc61e8c371aae3a3435a88b50326155c0b180490b71058e0158615018e30a457c81631d9a401a158caa9100909b61ee8126843b277c756420f817e125c1b7887e83c30ce47aa847e82f334340c182d882ef0ee479d8c6105ea42620b0c8291b2904c61778c6105e60bc484c9015076e24d43188db319bd049e09385c906c234a4863412787d23fd2092c02b0ba2272c60f411980561c842aa8d611df63c5204bc02b120e142a019c02b16022c0c6ab8ddb0fc607847ef402b8056025c1e7811900662e1404b411980560f2404b41158c5e038638c8c66806700cc05481190d0e058204bc1190066025c136802b07ca48bc48f802b07c200ac04b8ba700660f9c2cb8130812f00cc08c868701c2025c0158ba707ce0f8408c8aa10f4e00cc0988a1f11820e3a04bc03302321a1c04b80e181c2045486a8cfd0ab5025e84a8097024e038601981190d0e310a04bc097005604940bb814d01f61f845d3803102f231b463b8c6b18de347c7468d1b1c763744526917103263bfc7118077041e08740928f5d012e1f84015890101c2298c0198ca719ce1e4470e8a3713f626ba107c0970fc2049426f84cd05622b0c4ba82b71a6a077c2ed8dcb027505e60158097120203841338ba700621f8409280fb029a298c4a188cf041e05e40c98b0115fe2c0c68f8dcd1c7637445268f5d059225ec4be84451a7e372c61642c9946e28fc4e789ff13f2141c70a870d15bd05e604b814d024a03ec3f08ba70062083c01588cf12020384531807700d60874164895503560d2c0bc89af1abe0a3a1a5c097024a0384019802b12f625f469f83071b96339c54586db16790b2604b87e1043a00ac467890101c2298c09282b115860b240bc828b166e2cec7438a4d056e084c4da4179940a27fc0bc42c9812e1f8409280e112f625f40c28d3f0a02372c83442b1812e1f84015890101c2298c092850712fe3a848b78a3e843b0494070846908ba085c1088ac3230e0a12107c02b119e025c48080e114c6049426f84cd140e28040c28a3702f2332c6628e8d149a064c10e89ac830b25ec8a54179a1be26ba0bbc02b174e0f9c0bb413180662f1c1c78db308420ee204bc67916b2025a097c20f057104860558e93194d025e0bc8679024a0ac408c8033012e345c3f2879502420614098812e8563025c08c80331a2e1e542f182c9012e04640198d170fca1e5409080a30b7e1adc33441798066046434380971a2e1e543f281210bc618ac3138178812f00cc08c86870562025c4b987eb0b2a17ec85d858f0696322a2c7c03302321a1c3128ff88adf087c110856b9b721c3461740978cf2425404b453185520aac31742198432085c6334349856e28d415a42fd9eba354c51442c9823200cc86e86310b85025e04b8348830b178c08c87950cf200cc3438c730b322714333817f0cc104be0c2812e835f04fc5724097856219e401981190d0e31cc04b85990b8615ac6d7838f02fe24b2097c1190066345c3ca81210bc61a1c2fc4125805604bc0d783e7024906be08c87a900661a1c164856f05fa14c40d7805318fa3f1a17ec2c902321ea4019868718fa14f2164c02b025e046401982c90ade09b417e85df07ce06ba112c0a5044915be01583e5025d12b600a81be859304bc5ac8678824300cc08c8120825f00ac164812507c204ba164c56f023200cc13684ad0592163c2efc14b00a5163e08c802b0f5a0f842ef456b8066046434387e50a7a166468b856b0b9515be01583d3023200ac1f487ac895b0ac408c87a90c350d562cb8782869304640198658859300ac16483e106a90c0628d831902fa0efa164c1190f5200cc343812f06020a7c130825f1a2e34a441782c90a8d0c0601981190d0e146409783010066046434380e100561fd47e38aad216d0c0609782fd82321ea40198687105e345c130829e81c739fc07141219ca6345a08cc02b06020f6c180802b07921944019856f02320bf409090d51af20c6444a90f085fb046432b86510cf21f441a48033015206bc2b7802b01c229ec38f8c35149a30dc36d871d0d16067c09e81671af2349400882fd095a173432688f3006912b6019868b0c510bf63e8856f0056038453d871f186e1b6c61e8d1b1866373468f871d0602238c270878b096603bc50a88e912aa3a8425689e505fa193432787551176163a17ec78b0602) (ReplayFast.packedGroup 6 0xaa2ecc6070055173e2e7802a8baf1df401545d58ef600aa2e9c775005503ce079802a81e303c401545d18bae00aa2dfc5d3005503b6076802a8abf157c01545558aaa00aa2d9c5d5005516be2ec802a8b5b17440154105820a00aa081c1030055158e2b1802a81f303e401545578aae00aa2b0c5610055041e083802a8b4b1e1c015458f8f1200aa2bec8eb0055142e46e802a8983235401544b591a200aa247c8e500550e9e307802a86cf184401543578c2600aa186c61900550b763c9802a85af33c401542cd8c2a00aa149cd85005509362be802a8497239c015421d91c200aa0f6c7b7005504de29283d1026d06ce16c82db1dee07d48804137953a24a410e827480030f4407e8367000207340158137029e405484c8275005e35f20a7c02b026e387c72e8f74812f1f543ac8a3c806700ac38485810fb6163a000c3d100560d9c07e913301ce00cc0008a910fea24a42968ead14aa25e404b80850e4211bc2df8043029e23c459d414f805614b426c879308be0a2c0d5824309560b74438813d085e0b340c940978b4a220c682403380560d9c07e9133030624ac68686810cde360c35486ad0dde1ef44d1400180560d9c26c879301fa04dc073814f0a7613bc27a8001010a01bc03d818f00662e3423b8e51163e2c4c25b8b5b03da174c18691e5192a1a348ad845f166e2d0474185df219e0e0a019c02b09b21e4c4aa81b30056255427a84ef09b21e4c22f828b036e00cc04b858312f626bc64a8c9b1b9a1b6c5088a2f0c9d025e015806f09b21e4c65f80970ba60934125870912fa16044d88ef90c95092e01583831e320ef204bc02b00f601bc25b8b4b1a162dac69f8b31219e0d5c81f8096806700ac03780850f2632fc4868907145a305c69f8a11163212dc65c8cb103da174c1268292800300ac27a84ef09d2136407e80e70f2632fc09b8001027a05240a18033171a11dc72883f71a6a2d6c5b38011061a0d5c0998363017e23cc1258b3d1682177c91e424b80562ccc3c98d350aae230c600828b01ea096c25a85cf0faa0e0c3238583219d00ce01584d90f26255401981b396762cfc5268cbb142228ac4d74033805604f427480fd026e10046a688f312aa050c0a484f509de13643c980e708be0a2c0d98d351696342c5af8b31061a096c3528ab7070632dc16b90ce800300ac27a84ef09b203f40738793197e064c5808aff16063a3468f8dcd1c76293422f828b006600041258b8d1ca22c7c5ad81ed061a3a0c2ef824e849700ac27a84ef09b21e4c65f8411049628442e98a2d145e1932000c02b0f26136468f828b1b9a0004002824b16721a8c8ad424b805613643c9836b036e104446a8ab716863c2c38489b0806700ac5818dbf1bb61e4c390913b1d9a270c019414f80560d9c07e80e7026e053c034818f036a11440bb824b074e35d463042d78b0625ec60e424b805603f41b38137029e01a407381b508a205dc18185bf2312115c203807b00de13643c98cbf05ae17941c188d504962cf45a08ef10982177c0e5883f0e92342c17a848e849700ac03d806f01fa039c2df84d90f26117c145824b236a330c35189531b9a459c59c4177a1b20d1472e8e1f02ed13061818e7f0bbe0ffc41f84a108ed092e01580fd01ce136403787930706235403d85bf197e117c1458f43236a1f5438a89530982273c1258a39096e16b2260c02b030a2ce464a89ac85af00ac07388f3121a241c2e1883f0c422c846858477199e07b42e9824b0e920a2c59b8b3d0527142c7788610836b00ac03d806f0b7e13643c98cbf0a862f045df8bc31a3e355c6e68e3b1ba2293422f828b036a179475a88d51e861f5426091bf0e2a3caa0dac02b0f262434483883f1a16174c12686110b5e319a0a7c02b01fa039c1b385bf09b21e4c65f813705ae31842008293032604f40a481431efe0c0c0da854308ae053c59b8be11962117c14585e90b661a843848581112e1efa2d9c45709b217ac127858312f616cc5fc45e9921a241c69f84b5049d053e01584570286052426c8793197e37440a785e3070623542f48be30bd628f451f89cf030917ae01587d50c8236142da45e98056178c6e884d90f26347c6e6828b1e86093c32085e88bc737443718e82829f052448689070c8a20fc23b814f139e269c51d41b5805613643c98cbf1782381c68f8d570742177c22f88d5219e34fc59a8d0b0aae06d4461861107ea12d47734293805603f409b8c6101ce16fc244840109b21e4c65f8b0115fe382c7468d1f1b9a37445e2845f0516150c0d3845705263dfc18185df1afe433c127847712fa1f6c42e45df921a160c434424f80561e4c56a88d5219e34fc23b89cf049e474450842938d6e0a4a16bc02b01fa039c1b3813705ae064c09e85db9e46170e72e80be85af00ac07e80e706ce16fc26c8793026e2c0457f8b031c16347c6df8bc508be0a2c2a181a7080a090c22882d71f8e3c4c04a824085af0b6416b862103b21c0c6678e830e92290c2dd45bf805613643c980850e4211bc2a18bc117862f1468f8d571b7e382c07a8ecd032605240a1919d1fbd0d9e1e883668af31c544a98d61141a26c44e58184898300ac26085788b6f00ac3bd878d14061a9c8a38a3886cf0f741b345b3964e331a25ac02b0b022c7c69a81ed0aae12d22c7c5fd0c9115e64f3864a8a17)))) (q (q (q (ReplayFast.packedGroup 6 0x740c981491a690726041826f043a24044a18c6d1aae0b342df85ad0b9e0c346378a4d18ee3a346e68663085a064c03b806b039110b62df85ad0b9e020c480826f043a250c6378a4d18d637446368dcd1a3e198c0a486370c7607242b180f50ac234fc4ba8f0b0c5e10b460d41c99a162d2c5eb84e30abe195c35983bc82fb431c2b4817d067e3de200ec0210392007244bc75f01060f5428d86630aca09bc87e871d0da230f4052889701ce03ec0c88ca0912f09bc04186630aca1d7c87e86d1186e37d461e8e8d186637346ab871d0b4a087443485cf0b5a16fc186894311fa18f40c9807700d621043438cad12a2484432b47d5939e2b7c2838a3e8ad3146c8638d2908f215a2359c97508ba329a271cd3f0ace25ec35944a3920208744e585ad17a2049450682cd0946255407f80fb09c51d7e1f480828da31c74393467d8b4a32ca04bc5cf0faa273404b8c0c8cc730ec041456587ce020a1fecbd71fd1020e0418d6e87271d7c3b183928767272c4e685e0872719b416a8daf0cc60e4a041c3d90766020c33e83fd199a0f346d986d081070ecc01884710aca09bc4468083155236746a383cd1c3d020e666803101060b0c2d285c70f9e0f346198c3d186a348c6d98e8d014a293473888972272064c4e685cf04ee303a463c6b10f51230e3568204852f3a9c7178b4b1616076c14b48b586ce282c1ab466586323ba214bc21f052e089a2b2c3b30aca3674549910c8acb15941d9803104de0b7407d82c300ca1c9c6198c3d1a3e355c6e68e8d116a138447181010fca1e04474828b0f0a21a42b384b10eb2032c33248b580622a4c07d8ec118f624a46b78ccd010636cc7388192916324a40c3836301a23fcc1c482f301b914362868871177225546118a110eb238622b2c3b315261c446ce85190aca45da388ca9300ca3472137c711076609ba450c4e909f61fa244bc71d010608a2449c71d044d1c461f4826e8ba7174c38888928ba7174c7e74893903620743e187c90bd630ba440c431136921fe80a83ab077d21a640e8d59059918c6318880b21b121161dc836108fd20be54389f090430a7450f446796962c721a9c50b096a34fa137c26f079a09bc1ea8d6e84df09bc1a983e707f30194850435395422044233426f84de162c40a831f14f600c416180eb07c2207461e8c3718623a3468d86db1ba20fe43e8814d041220bc07c819106a62082417c14d22e2064c03b8821829a240477f8e23040e16b42df8b4b1a1632ac5ef917d13b6140425882ba87f3045c1fc80a31dd2060418c914d21ee3ce240ac0651c6d0826544820887f31cd48888a4684df0fe41f183f9079a0fe41f3826f15120f646668db313be3d623a7c1ad0e3208a2203c7671d4d09be1fc83cd04dd0c8e7888ccc84df0fe41f183f9080e0f9c532858f01f600c48c082c30106146c40e83d9187a3a340c9813d199a22344408d231b660c8c1374407880e119c54e8c5307f1119e54e91810a4d101e1f383f99ade0f541fc8a7d14c629641f0820887f30f541f483f90b1e03ec01882c3063e207461e8c371862429c74686db1ba20f843e991712222151c2288d290942119c0a689011dfe388c10384070b7e01dc6858caf17be1d048be4467a222151c69483611eea18c42a38d290e9e1a4a1fcc3e91a950eae73f831906360eac4058847071623041fc82f107fe003c134846690170eac7ba474f86361ffc44a874e8fff39fc1ff8ff102670ffc6a6836101a20e2c17881328fef1f840a689011c76374477f82071c3a28da1e0cd2906c20e2c1788331078204ca203c7e1029a240407d819315fe2c0c71d8dd11bb63bfc7118207015616fc82c8719185e0ef46568bdb0e8245f451e81db194a2f9a104cf731ab64384694836113c63dd449a8fe11eed062e104818a8057101c015445f88be00aa184c309005501b6036802a890b121401547f3967200aa3f5c8c300551f9645a802a8fc725b40154281850200aa11dc23b0055171e2e3802a840f081c0154139827200aa0dec1bd005517762ee802a84cb099401547dba0c600aa3ded23700551ede6a1802a8f6b330401547b3973e00aa3d6c8cd00551ea6697802a8a07140c01547a7a37600aa1d0c3a100551e5646c802a8f2744cc015412d825a00aa160c2c100551e468e2802a8f1f40a4015478d961a00aa3c5cfeb00551e26485802a8f0f3ffc01547819e0200aa3bed0eb00551dee72d802a8eeb3084015437186e200aa3a2d23d00551cc682b802a8e4f40cc015444f889e00aa20ec41d00551c1e758802a8d833bd401546b79afe00aa34fc80b00551a76906802a8d37433c015428d851a00aa34bcbf500551a3e7d8802a8d173ad40154687a00e00aa33ccf51005519be7ef802a8cd341940154661997e00aa2fbc5f700551966642802a826704cc01546579e5e00aa328cc59005518ce319802a8317062c01546458d3e00aa315c69b005518a634e802a8c4f1ed401546258f7a00aa30dc9f7005518663f1802a826b04d401546159e9e00aa309cb2300551846773802a8c1f3c0c015460d956e00aa305ced900551826410802a813f027c01546079e9a00aa300c60100551816305802a81ff03fc01546038c1200aa2ffc60d005517f6302802a8bf71e3c01545f98f1a00aa2a9c553005517ae3c0802a8bd3180c01545df8bfe) (ReplayFast.packedGroup 6 0x1dc71940a399ba1c7a041ccdd217901de1bf806b84de01ac5398ebf14de31ec8c0406b810615941f083d500d6039c289406b81060f541f083e907fa0524331856504de0874071842d01ea355c035811701460e3c4558db300ee17340cd813b0baa174485e8c3d186e3a346fa917112861024008826680ef0b341ab85a50aa219ec09d85ed1a2e01dc2e5419b81060f841ea856504de05241f4842d00d60e3c6d988ab022e028c07a80e307fa198c10e85cd0276169485e8c3d186e30d47468d1b1bea29348b8894304ce084c0088408827719ec2de871300ee19ac33385cb02fe15cc29e40778b2a166484186af1dd2073c007406b81ea37346ab8d1f01c6198c1378083043a0b74166830d00ee23ec47a806b0d4a1a8c4e68a0d12a2112c69f406b8106038c03b88f511f609bc10e80f51aae0b7418682cd07fa347c5dd81490cc604ec2f08beb17de30ac6dc85630abe1024730806b024104ee16e8bbb027e09140cd8aff1d0e0d240ef81dd0275066e16e8245050e04fc10c8193193e082c68d834880ef020c137821d01ea355c16e830d059a0ff468f8bbb1b9a038c33184651076272c2d98a0d12a6066c8b881c900ee06a40c982d7050d1196041826f043a03d46ab82dd059a347c07183fd0292198c4a18c7718de3a340528a4d22e211942e8874b03521022232c3fd0106198c8b8814901ea347c137821d1aae0b74166830d1776038c10c85e108122fac03b81a90ac22e6c0ef856e84330b7409f82450326086414340f581c6020c1ea83e107d205242b2826f043a31b407a8117071e250c6d98acf04cf003c18c89c0842704fc065821281eb31b4071826f0106087407a88f5128503d613782dd01c6020c1fe8663043a099c1668bfd1de22d0465c858d11f603d43ec89cd08c903d616e8bbb192a180407a8951141a289c4d689af0e3215aa07ac2dd17762c048b88b251a7e20fc69a8841035203d40c984df180a33a423b426784de0b741fe80830cc62c048b88cc301c6087431b86a50d461f644e682fd099a137c13380e512a2283465e8b410f4e141c8b940e591f6264c0728eb884cf330c636821d04ce128a31bc5cd04de0b740a480830cc60ff461986d10cf62c048b88b25085a038c1ea83e1043a163447d86010bc22fac5f88c2b18522db42b1801100ee06a41ad830d02fe064c5fe8bfb0cda2d0436b853d180a1ac42b74601992a2d14580813f048a084e0c98349042616be1088c668b1b31b4298c21d1285138e636894289471f644e682fd146e133426f81848813342c5eb8bf108121782216c0830aca05241ea893685af3014298921d0add066e5828c750ca1038e04183d507c20fa40a486630aca09bc10e8d5b1272434c25182dd02f6028c00782f121e6066c16b871d0da221a40718c3285af2a543f882d71dba15244f58d28833711e489440e384de020c2b2866302920ff41f483e107aa10b48b889391ab6434c0bd800f0022138c07185d10b9a028c17890f3033619ec54a87f10cce3dcc81d8a5483370ff413780830aca05241f483e107aa128c16e8663043a10b48b889391ab6434c0bd800f0022138c07182451a3e04fc0c9828704161e3c05182f121e61b4461e85471a3634a415b83610f9a3bac1de89c917a6066a0bdc17b1545038e25182dd1272356c10e8d351a1631a45eb8bf101c60b345fe8bf71aae2d045268c3318da2eec36889431b7219ec54a87f112323b7452a885f10c226d4381882d1ee61d8431286a9133d038e25182dd1272356c869821d0b9a17843aa819b186631b436889430cf62a543f889190cce2954336885f0b2a05ec4cf80a3001e11e407144e38aca1b2a16bc67b152a1fc476e854914aa34a44cf89ed0b2a0b5a0cdcdcd0335128e49c8d5b21a6045c7748e3d001d10b67058c370da243f2204c6a30baa27343d6417f82f605fc00743fd8292159404183e907c20f540c189370a36125c18d909f1b66225442341c9939616bc5068d0b07f905f63b18d168293198c2b2808304de1d7c0a4814d02fa03b407c80fb03221dcc07585d50bf217f487e8a511c46422c3f08c09048634b20c8c19101f603b40a683e1043a0724599806d03b6102487e89010fc2250c63b8c6b1a3638ec5c782b7040e390a204c71d20c21f442ba41c981f2053410e8b55176e0724480894318da31ac6378d571b9a38ec6e88a4d09463bfc71182070c0210b469f895110a2027c20482e4885b1f844bd858d0faa28da0e4cc8f043a43f438e90610fa230dc61a85751bea29340ef894311fa4454367419b941a254c3d6417d829205343af86630aca09bc041821d02fa03ac2ea85f921fa24044a18c7718d631bc7468e3b149a45c40c98eff1c461fdc70e85bf139e27ec4208db9135d05f60a4814d0cc609bc041821d02fa24040cd85ad0b7e250c6368c7718d631bc6ab8e8d1c762934186917103263bfc03b88410dba342c41c8bd709c5066e7118df7059905f60a4814d0ebe198c2b2826f0106087487e871d20c221a46198c3d0b9e16b42df8d571b9a3a341869171032601dc4208d0b195a2f5c0cd85670f5a482c32b414981060f541f0875f0cc6159413781c9029203ec0be41c987aa0f8416e817c8293020c44b890107aa0f843af86630aca09bc10e894318da31dc68f8d571d1a0c3416685cf0b7e05f40e48b331082)) (q (ReplayFast.packedGroup 6 0x66a0e8c02300ca11bc53f806b0e4202142c79041186630f468f8e8d014a064c4498cfb054a05140ee8c55051506ce011806b0e4202140d98a9d03a2162c3d5846f039a084c73685230d0205340c98b03149a09d44ef90f513662872109c46f00462a740358721010a299c27d83dd15e205343f0819315fe2c0c7058e871bb62f1415d82291762150c252840b09cd074601181b3153a01ac390808503a211bc0e68213125239b42918681029a064c57f8b031d0e376c6df913b21ae33ec05582271d9a07740ed87a9158608642768ea11cea3b7a10cce3b07ee2e3482c8c65185e2b7410388b91229084e237806b0e42021401184fb15e205343f0819315fe2c0c7438ddb18223dc40d7901083a3008c0d981d083ef01ac390814d010a1f845d8913b171a435c67d80ab20b230bc75082450b7e175c1038a2d175d074654e8804836701ac0428023039629cc23781d1152207dc0a681931c162f140d9820989da131c2a141b3804606cc0e5846f00d602140e88a9103ee05340c98b0314e6066a0fbc02315e1074603580850046072c539846f02321c8427d81d1029a1f840c98b0115fe2c0c7058d571d0e37446ed8bc505762bd40558bb10a8612943b884d3107e03fc48385b683a3008c0d981cb00d629cc1ee846f0e42021409081d11bb636fc526819b0452089c2dd85b9136a0fcc0ed8fbd12f647220e8cb03039f064c09e8b16833701ac39080851bb6293411389b703ba25547178b0b0335072e8668804836701ac390808500460b740d98681039229cc23784d915e22a4427d854317822f0c68f8ddb177641cc14541c9a19a22420d9c2dd00d61c84042814d03262c045818d1f1aae376c6df8bbb0e0e44ec766900101ff3a9c23b80b70d3603ee2d682cc80470fa41ea83e701f60c7c03580310e42021401180ff01f203b42c5820914f640c43e98c371bea1ad42dd85550c0a250c0c688fb11ea0d042ba402387d2008a0c8ca870fea0b6c0d981f71dee21cc4f081ca804703ec011873c824f2a84755402380d600c4390808501f60f9c1f083d50412298c093850b0046162c7bd8d33007630f461b8c351d1a1ad4526819321da177409f85531a6a32041a9897b136a26b423489648047049c25a850b01f60f9c1ea83e10412298c03580310e4202144088aa10fa634cc075924b187a30dc61a896b0092029435a8a4d029a04fc89d90ed0bba4224011855318f225ec3ce412781f60f9c1ea83e10412298c03580310e42049c0c3c06b010a07243228d3301d621a461e8c37030e33aa093c0fb1a95008e09f83e107ce01ac0428d3f107e05143be8b570aae06a45f482e7004503ee1f480fb00d6049c07383e701f9049e03581cf006103ee61d806b07d203ec0e880ff024e087453783e707aa43f46ad85a519d606444798a4683a301ac0e7c721010a049c10e8a6f07ce43f432286d10b4a33ac4348c3d186e1a5c0c3c8f30b9a3a3435a894481f701ac1f48721010a049c10e8a6f01f60b7430383e707c20f540c3819316022c0c5828d571b7e31d416686510b72250c31a88632181061e6ad813d15da3132093c811155a061c093859c830f0f844088aad00620f9c03583d5010a049c10e8a6f0a8e3e44177860b030e0726480814d160d061e0938811155a0f9c1ea85471f220bbc305840109d207244088aad0062061c0358721010a08745378b03160a376c6df8c7521da17742dc89430aaa154c47a88fb1326305c5888bd9037e08840ed81df0b2507260358811155a00c43908085043a29bc7b78193027e072447a88fb039e15544a886071e2a17542fc8be30d6a355c64d8357135a25f473041cf827e01ac3908085043a30ac69f8beb028a1df42ab8be30cd2355c2ea85e106ad07264088aad00620874537806b128631ac6378dd11b7e3e9c87685550aa60a4c3ec862e833701ac39080851bb636fc52682290bba1a340df418780d61c84042821d14de03ec16e86690aae061c0cd894318da31dc68f8d571d1a2eec1668f6f032636e40638d348337061c22e802b00d60874042872101f60b7433485570c0e23d447d89931a7e3a9c0a284cd1829061e035821d010a1c8407d82dd0cd2155c3038a6f0242061c4a188f511f634fc17a814505fa13340cd41278392049c0e78aad07ce34a412f806b01fa0f841ea8ee906022882093c1c900d60fa40e783e707c20f542a283c1024d073e0e483e907ce3aaa0e4c451043a29bc1ea81c907d200c44088aab0a8a084c0e7894311e624041f383e11a52434c0e841cf80d61c840428c7718de073c0528dbf149a420c40f907a842729bc10e845107d220442a28aab006207241ea8823104e20ac0e7894311e624041f383e1189e34a40e8c6931dd20ea464c41cf80d61c840428c7718de3a340528dbf149a08a42ee868d136e069c4aa8d95037e039c5888bb503250726228821d14de01ac0e481870e4230ea0e4c06b07aa0874537894311e60fa41f383e1006234a41b084a10a1e02fc09e819b8ab2137c60a418785ba03ec0358c6d18ee31bc68f8d571d1a29345dd82cd061a3dbc380868d136e26d42ab861512aa25fc14387a722b505266ab87eb0b7e0d9a04ec28f013a0c320a1c2b71cae0af209dc0d1030d02ee1b180ba822f050c2df864881eb17a432340e398c240541d581d080ef318443f406b80d6) (ReplayFast.packedGroup 6 0x1adc12c85f9006600145b04181810e00c409f813b07ba06043f0803109f629cc4e781b503722efc658854303862b5c6648a3b147a2694483860d1422283c2fc824b1e15070e1fa806b00f601bc3f0814d006213ec60882bb03de094423341b987e60fd4035807b00de1f840a6803109f63a1c6e88c110576094474d41b5939e0fcc035807b00de1f840a685810bca25f44868a3b199633146638d1b0db60aec08b84af096e342c3a28b550d3615544a882e518310606035807b00de021c0188a73027e04ec1ee87e1029a13ec0998023030206d42a1845100563a9c7178e5108ee2d2c5858b19037209d44558d231b663df47bd83191e7618843818ccf0e92070c0f78ad10d4e30442a985f9173a2d1a0e1c5bf00d616042f28117121a300434d80b71aae15541ab41b580d601ec03787e1029a00c427d8bc1177e355c7438e3b1ba2304415d8af5035e07bc58c8b21000e1a6c2df81170b560d5a0d7c06b00f601bc3528581022e38e20c0c06b00f601bc3f0814d09f629cc22b897f0a862f045df8d571d0e374460882bb15ea28ec0f489cb139a0bd471c85bf06ae27fc1b3413b810e00c4011813307ba04ea09fc133010e008c01884d7027604fc0a2c1450127024c7bd4145836a148c29481c309122e1c36480610de504fe0118087026600c426b813b029a134c2638a7300d613ec3f0813f03262c0457f8b031aae3a1c71d8dd11b7e304457a81450ee206042aa87070b6a22d437086350b6d0606035883f01fe241c01985b6828b1f8427d8a7312fe389c0f48a3b1402280c345413f8266021c01884d71ef60c64011813b0fc213ec2638275115636cc7be857107160cfc3108703199e1d2409f853f18cd04fe035807b00de053464a8c9f1936355c68d86db057638e42df81170b5622d209dcf7b063206047bf4133810e00c41f1813300d6021c0188a7f0b1e41046188dd1187a381c68d8e8d1866347c011813b028a18a40a687d11cda064c27d813f20fd05160118087006204ec0e6892b028a2a14736852307ba1e0c32a8f8c828b01ac0998087006229fc2c79041187a3a347b78c370d6a381c6198d1f0e3613ec0a2854308ae47dc03d85570b75051609987d3004624ac09d806b010e00c453f858f208230c46e88c3d1a363a340a2813d027e064a0a2c023010e00c426a81cd1a9a051473f8f7e828b008c043803109aa07341ff83611fe212e41c589250f2612a419983310de504fe26284fb035e01ac25b818f195a31547b8870e827701ac0998087006229fc2c79041187a3a347b78c370d6a381c6198dcd1aae347c38d84d91eba1c1c5dd828b048a0e84260813b027e150c015845723ee3a9c03d855717da02dc1b38ecd0bc104fe12284d900d63dbc27982a9032601ec25b8ac3195a3d1209dc087006204cc53f806b0b1e410461e8c3309b2347c5dd8c370d6a381c38d84fb0a8600ac22b81d103ee16ea099c08700620f8c09940dd911e0372099c023027e051454e808700620f740118087006207340998e7f110609d419c85710f2604ea099c02307fe0d847f8838b029e0e8c25c8132828b2a74578413f810e00c40118a73027e05140a681cf04ce0f7410c42678062115c01582dd09b229cc035819316022c0c68f8dcd1b7e3d745dd81f707ee3b3c6548e188433021c01884570056053416e84d9004601ac037807b036a47dc56184e9166e2cec59e90691d0e36fc77887d70fba0ad43458e9516c21a6c2a9871522c1073e01883dd029a00c426c81cf0326382c5e2854309d206d20e7c2dd00621364035806f00f606d427485230a8610047f98bc1177e1e4c68f88af1d0e187c35087dd15d21efa0dac92904ea36cc05f918f116105165488af0827f021c018814507ba04fa0a2c03109f601ac16e8a7309b219840a687e120d2091c0a2802b08ae07440c98b0115fe355c6e88af501fd051626c8a7300d606d46ee413f810e00c427d82dd09b229cc01181cf0056115c0e88275115604fc0a28be31a3e355c1458f5d17760d9c1228abe828b00ac16e806b0b763b3c38a8709134e46445088cbd19623a345a08dd103260a2c1558a3a827f00c427d82dd09b201ac2ab81f7048e2eec4e78b37167a2e4c7058193027e05145b5835a83ef01ac2a98557006213645c6915b028a117c7ec819283a300c422b802b09f60b7426c8a7300d601bc03d91f715862cdc59f8e871976063c8348f71056a1f7c0f78b611632254c8b38e50839f00c427d82dd09b229cc035854317822f0c5e28d1f1aae2934705828b1eba3dbc12283a109821c0434686151cc20d9a043c1cf010e0f8c01190cd0c16153c78384150876126a0e7c023071a021a0cdc75b1975021e011819b010e066c1f181cf033611c40358721010a008c86681b3029a064c5818e8d1bb636fc526822901561ef48d785dd24563b340d385530f5244840e887ab1041074623880ab0452152c52d87e10a4226dc6a08e2d0baa2eba0e7c19b07c6066c238806b010a008c86681b3029a064c57f8b031d1a3a1c71d8ddb224201ac3908cfb010a44ec0a687e103ee140475041b392561a046a3419b804601ac0d9806503a2066c0e681cf125239b429182138c52434c1ee8f7a839f06cc0e8802300ca29fc0358721010a34cc1ee8c3d1d1a073a0cdc1d1004601942378a7f0da230f461a8e070412))) (q (q (ReplayFast.packedGroup 6 0x4054869508360692094c00102ea1a0c80141178aae052207ec6fd233103e62df8d3481db17e42ea86a680db01b465a40eb8aa6373a037c79513b9000600083e300dd021649488a31d3101be042806e810f160c27e408587d20002036c9df151a24b485a8d990e4901ae92c8f3a801310140df40018012000484d83e70012000449e4009801201940008c45001203ac043818d01f203b4036802b0fa601940358031010a0f9c2d2871d14ea20746188dd1000215d473d8eef0a02008a075c00900ca000428e406d806201ac04285a50e3a019453a881d187a029411381df03b611146188dd11866373410e80010fa6021c07680f900da2d2c0758be71ddd03ae0d8840b18ae0ef2043c0310e3a019453a821d030d002604383cd0011021e0048001131101be0008d68801300044988008804738bc5d0847480133f4c000c06f078e01bc1e88001079a01ba000c009000229647554001801201ac07e80e70046000440a802300de00040758031010e01ac38d881d187a3a340c9839b073e051c0a08c35149a30c46e880a51866355c00483090232224c22287110dc6045c3e2919f052625fc18689b113f228e208bcec5147a18bc51f89cb03620612043c06f00d60214522406f810e0f74037407b98c2083c13a406f810e0024011806f01ce44ba037c08707c601bc0048023010e0734630806b01fa01ec7bd814f0ffe39741dc406f801201ac07e802300de04a203dc0230012302a037c00100d61c6c3938c370d6a30f47468c331a3e1694043800900461364145806f032604f4061807b154e24a429685c280f7021c03580010e36002474b86290b7616e42ab804915ed01be00085a500d61c6c3938c331a3e021c26c828f0516355c3838c370db6373453f800900460214037807b026a00ac22b81370a5a04cc08b91b50d46254c71587f2822f01ac35085810f92045c3df413780460024035808709b204d422b802b00f601bc04280010e361c9c61a8a4d186237446198dcd14fe2a9c4488629026613a409b824f236a25ec4a989ac826f1a844be87cb10ba456a09ac06b00021c6c3938c35149a30f47038c331b9a16940438a7f0012008c2a184e9095604cc3148e97154e220428641339256060c2e1408780d60024011808707b20ac2043c06b0062021401180010e36002404380e701da03e457d838d03f60fe486382df082a1c9c24d8c3d186e108c21e8dd70d6a42741978e650b71021e0118001010e0fe206ec7c504ad021e0358031010a000438d80090b4a1c9c75f8c33187a30dc61a8d571d1a029435a8a4d0e0e064c04384710b7217744da889300921b9c21b886502c607c4049cb210d35021e03580010062021438d8727187a3a340c9813d0012008c04980870ad1024e49487831d2209d2043c03100d6000438d80850e4e30f474681930a8206a40d380a52276002407e818b1d7e008c1f68b8316f630cc6e685a5010e114422e81771ca239fc25089cf099a0ffc508894f1bfd021e0358001010a1c6c3938c3d1d1a064c2d28c331aae1c1c61a8a4d186e1ad405280091d7e224c022816319f21a6a000c00107c600041e6802300122aa429340018012021c03580230002299c53981cd026d021e00480230ab5002604383cd0011021e00480231f7200241e880230012052c54880ae80672a141a54009810e00c41f18023071a021c01883e30266021c018802300d600cc0e680dd125239b4291821300462a140438031039a1eac6798093199e20c43f687e7038a36547638ea9026a00245c540dd8266021c018802300d6299c27d813f01ba1c6c69987d3187a30dc61883dd1d1a346c70386db1ba23dec7b78543159e0c6422b846304ea15c409e817f1cce064c15e8145038612c458441459ca206bc587413f810e00c40998023027e04f40a6892b07ba3dec18c8e5d1e7504fe03580870062299c06e871b1a6630f47468f6f186a29346188dd11a3630cc6ab87d309f6008c0998e67094a0f74075853f1ef62b3c18c8e5d1eea387c79d817f15ea19bc13a89b5136e22ac425840d030903760438031006604cc01183dd01271eac54e8a23143e0a7472e8f75156500ce09980870062008c03580330e361c9c61e8e8d027e24a41ee80dd027a1e0c049818081bb24a40c980690302148c06e814483033fcc33286c8828b24a48698ee915e504fe03580330e361c9c61e8e8d0b4a30cc6ab8707186a29346188dd11c0e346c6e68c37010e00c4539813309f61f4c09f854307ba00ac22b8145031e06e44e781808373409c50841818d6a01ac7538e2f16a62ed458582e70e62155c0dd8ab8828b021c01884fb14e601ac019871b0e4e30f470385a51866355c7468d1b1862374461a8a4d0fa604fc2a1845700563dbc3838e6703260af403d8e9b04a2032c23b886909821a6c0c288bf13f226b209fc03109f601ac3838a73098e134c09f853f027625fc0c28ea709822ed42ab830c827f00c426984c709f601ac7b78a73057a14fc09d897d12fe392209dca3b13fa26c2019c0870062008c09980331522410c1ee8144806704fc043803114e604cc03584fb027605343f0818103262c0457f8b031c1637347438e3b1ba236fc5e28c1105762bd42a1802b08ae00cc4e78255147628f44be89a7120e06d617a85ba806700c4539806b07ee11dc597869b0d12) (ReplayFast.packedGroup 6 0x11c4284815d1156231468485c901ce06248348b37167606041248dd1149a092c08a418980020b74073901d0076339a0c0cb37167e3a1c65d9051057903460008135006203440a681cf027e05cc3418d0d0346406c0d0901d00aa488c8c281478eda0b5209fc721043a0b74480894318da31ac6378dcd1b7e293404f8a1514262f445148b2d139e49046e089e708ba2b7c2dc82111d05034606890a5079e0264068c0d1079e03440188135026604fc0a3413380021a54195818281a30004018821d05ba04d40c78901027e1a5409980a9200614240ae81a501a2062468480e70076385c673413f9202087416e8721128631b46358c6f1aae373471d8dbf149a027c5098bd1145248ac2ee89cf05821cfc9204135800200c409a813f0b4a14ac0c0812303ee019405681fb203208641a382df07222a9434287cf1226204c61e8c37186230d46eb87751ba22934762825108e20224197810b14a60c12128c001024607ec56782c71ae507de0c0813f026a07dc10c8aab044b0f3c000812311ad086600081230a9e3c1c7d2841503f507de000821d026a240c0c08031027e16940298ceb08f506060008031027e14ac0fb80652032086484d8089089e30d45268c370d6a30f40528c331a3e133426f85a508e216e4653868d136a26dc449822912fe060210cc001006204fc29581f700ca40642278c35149a30c46e88c370d6a1b6c26f813520423aac3428aa50f9e086480e803b0bba070c34e421980020b1c5bb8fa505e20cf2109c00101ce407401d866e83ef000409f80310a5604d448181d3843a3374689413f800204fc09181d30d3202b41c881fa83a704d409f81d1879e06ee0008123031e04ac755902110520b1209fc001026a00c409f814d039e06ec34c8aa9203e40847838d4710d6229413185111086215c79341bb826a0f3c0dd41cf9262367a0ddc13f029a087409a8903006202640c78721128631b46378d571b9a36fc526922b0bba06ec0e1c45d209506ee2668975025a06be0788d34827f000409a813f219a153c1ac85c90716047c19f84151f2504fe09a84cd09be04fc1e7809883270004498848d0e721a5441b88350eba203c312413f879e08744818509006204fc390894318ee31bc68d8dbf0bba063c0ae87e11d41063e00086832006402c4ec413f80020874481850900620b7424680a90d2a05740d28d0901ce407401d80e1128611746368c6b1bea11dc6ab8dcd1ba2025c353830d0ac204b209ac001006204d4091813f02e2146c863800d034211f40ce8f0702fe2aac442894904c617240fd849706c20c8421e832482ff00040918171033a01a40d090c708a2146c783847d006205340c38923104a20a439087b505b6365463b81d9034e089209fc001026a00c40bf818b219a087409f85a50a5642f45558c33187a30dc6e680a50d6a063c23d808919d6152c2dd87bd1326154c63f819300563e7a0c9c59712c6273c506418f8b4a42f40c6cc371bea08741b2413f827e42920c5c0010246153c7838f910a1e41e420b841505322abc338413f800204d4091813f0d32349c0fd413f800204d409181870fc200c40bf818301121c84238811912021ed46358c6f1ba2293409f868d0c5d061e00081750d0606820c1c0010d2a310a0bfc001026a048c4029113219a05fc71880990c56052a0bfc135100a433410e8031155604a409987e112021c844a18c6b18de3744526813f147a28fc4e589cd139e25fc92084690b2d04fe09a84e90a02141c2a3859708a2424209ac001026a05c428d85471e0e04fc0bf848719b62a941b090f704d6427c02b8061203e0b6c37a865282ff000409a851b0a8e04fc2288f07099a137c16e803102fe14ac5559019208202246198c3d186e30d469b8d1f014a1ad45268893045216e465389b5136e10dc0c0c04d04fe281c3d3886882ff000428d817100622aa410e81471202250c6358c6f149a05343908d61136a06144558125068e43a20a6c0010d2a408a09fc00102e234a487b8319066e40744de41358002133426f82dd006204d409f814d214a019429590bd043a30dc6fa814502c70b7485e8c370d6a30f40528c310fa602240a0854b06d10536000803105ba11c40a680650a5642f43e98c371342038435a897f08f60504753414d800205348668699026e351c2a78f91075e10541c5414d800200c423882dd043a038423d81750d061c8404481a10346048469b80e7203a00ec02c814d128623cc0a7c1d30c1105366368c771a3e355c05282cd0a961e9a070c21d0fc224044a18c6b18de37d46e88a4d012e28fc51e8fa712fe272c0709190828f0004453847a827f0b7409f8065217a087461b8df5028e0d940a5c001092205d48a686fa828f04fc5e78064827f04d401890a5100a04a40998aa90fc22404390821d128631dc6358c6f1a3637446df8ae9147e48ac2ee897f1db504d60008031099a137c16e84e90a0e3a9c09b821d027e04d4852852b217a30dc6fa86b5028205161b2848c8283087404487bd1326322209fc0010a0e38bc5bc83ea826f43347834135800200c42388507099a0b7410e8135091a1f84480894318da31ac6378dcd1ba2293465384bd12f628ac506895112a62b4430891c2826b087423884df099a141c7538be70e42022469b8119024230bc4c989431b1231b42e891c28267)) (q (ReplayFast.packedGroup 6 0x30c46e68e071ba2027c2a181b908da115c23189cb139e3a9c0c280b7147e2bd44c986851d6502b60498013154e02b41e980b598a635ba056c0010126136400987d3154e169427d8819186630f46188dcd1c0e374404f85430372314c22b84631396273c0c28ea7147e2dfc4c983ee80bb11bc38e8de08027000404980b50d32004c091841f00ba445c066405f800202b202ec00101a2004c05a8123083e248c34c809300ba017c7e68e3504c60afa02fc00120360f2c6dd405d8002004c05a8123083e248c34c85f51af200a402dc00102460e2414c8d950f3209ca009c001016a1a6404984fb09b20454066900912261f8402f80130496046c228846d1b56400c20f8e350c424074399805d00b61b240eb8dbc8237150c43c8bc3149a1a32009c4fb02ba244c2f287e105ba136408d8cbd197232c468d8e071de21b6c35a8dd115d214bc8e985430c9e2bd41328429009a118c30c80131585046e16e84d9013e2cb456a845710f1017e0008699014e1cec20f81a3203a047c02f805b0b9608e444686d30499045604984d909f611bc2a18bc117862934068810d8e42373468f82dd194e070c4db89b515aa25544bd84c10d3611dc9208bbb04da470a068c093016a043409940b581260f4c0008093155a034408a80b50246087427d81410fc224044a18c6d18d631bc6e68dd10bc636fc5268a3d147e272c4e689cf12fe370408d862f185e46443f1807905c2027c4cd8773026b07046ca411b8002048c38a868d047621d205ac0010d2a3f0c09980a7169a02d408d411581a2024c23781150e4204d41e981418002048c0c34135843a13ec3f08901128631dc6358c6f1c0e37445268543147a27f44db411587a604ca068c001012613ec06880e1022a1a0c804411585ba136410e84fb0fc224044a18c6d18d637346e885e3013e2cb45098af50a41038616e84d9043a11bc2a18bc1178637345268bd114524902068c00101261a5406880a707a61272068c001043a024c26c82dd09f611bc2a18bc11b9a28544aa8bc3149a347c65380e103121caa049c093022a034410c8aa5044a00040b8847c81a3000408a803101a214ac2d2813500ca42f410e8c3d186e12cc0528df50d6a272c4e689cf1286240c48088fb08f6052c044854b0f7a16ec4c982f51d4e077c0158892822b000404981230062034429585a5022a08645558251203202b40fd847101120d1c16f839102321a143e78813187a30dc6188c351bae1b6c35a87751ba2293419785dd24563b3408581c30d3a0c5208ac09301a2169409a8065217a1f4c10e8aab186630c40c58dcd1ba21424481809f142a254c3174093800200c4068852b0b4a04d408a80931b3e2a9410e84b31a2627344e78c33186e347c6e68df50d6a28544a18903120211ec0a5808902821ef43cd40938002045406880310a5616940b19019208230dc6188c350db61ad46e88a4d012617740e181cf03a21f3c915869c83a3000401880d10a5604542d281632032410461a8a4d039e070c09a8c331b9a027c68f81730d0a068480180e708e20a2c65389b512f6093a0e7c02b212106ee74191550422329a0bfc3bb0d6e078c74140938002034401885a5022a058c80c9041186a293461b86b5187a02946198dcd0a5604d40bf84710112329c4da85b9112625fc4bd804d03e2024c35b417f8002146c0b890211d56252462641638002045406880310a56169409a821d1556344c2598eab028b30d44e589cd08e208d208ac0d100621694032821d028a04544818cea822b00040a281150062034429585a5026a019410e84b3217a30f40528c89120228b40a5816301121a420a2c00101a2019410e85a5217a30dc6fa8144822b00040688065043a04d42d28031217a30cc6e68a150a5612cc4e789cd139630d45268c311ba230dc6fa8ddf0fa62cb404f89551b8214c447d80e5145a1adc0ef845d084e2e42068c0d1022a05fc10c822d0375045600080d1022a2aa405683590315045600080d1024600c410e81d1214a04cc0c387210fc224044a18c6b18de374452681150bf217540e785e3147a18bc61789cf1b7235820e7c00101a2074409181870fc204542ea8901214a04cc10e894318de2934018872109d21404283854708a2329c560411580020344091818712024294099821d128631bc5268c6b1ba231b46e681350062027c50a8bd11426254c4e6862f0aba4902068c0010062034434c8aa9022a05340e7901f012a3f1c44d883304d71d1c0fbc6ad0c49045600080d10d322aa46a388f305ba04d40188115214a064c39682011ad2358c28487e10cbe05740739069048e06f40c48b371d0e38ec6e882bd0c9e021c51f41bd8e16364208ac0010062034434c8aa91a8e23cc43582dd026a045439081f708e2022445281211a6e212442b81bd0a1207ec0c48b3716762cfc6e88a4d197618bc4da89b720a61f642608dc0837b000434c8d4710d6229442b884911e606cc0de81890342099e1d88388837b1f8404484710e422cdc59d8e3b1ba2376c6df862f044e152c28082af037907de0008031022a1c8406886991552351c47982dd026a063c44882751d961f84284815d1156107c2f280e7203a0624834803b166e2cec12486151d0e36fc52685bb0b5e0af208ac0010062034434c8aa91a8e23cc16e8135091a35bc8c08ccd0fc2) (ReplayFast.packedGroup 6 0x52c51e411b9396273c3d740b581260f94480809309f6087405080b5000236ec1b1843481430004091819d1c7a35e201bc001002608bc04984fb09b200dc050811b08aa118448087e105ba08744a18c6d18ee31bc6e68d1b1b7e284c57489cf171a04ec0a5d15501d6464209dc07f00e634d208dc9010126136427d80e5843a02d62a18da71789028600080370142024c1f286831aaa01a46dd809b01720d8c05a80d118da14c44e080e186662aba068c001002608bc049846105ba136410e8d571b9a28a45e88a13142a273c43d8bf1190617841d385550aa6258a05ac00105ba024c26c8013045e13ec10e854317822f0c5e28d571b9a376c6fa8a2917a2284c86b89cf20b21c2c73083bd074e15544c98942814300040498013045e087427d84d907ca0b7403c87e11202250c6368c6b1a3e355c6e881890426261c51f4079800240740b68041a17e301a01ec0010e5500de00987a50125004e0008093002601042d28079024600dc80c871b014213e405a920f0f9e244c4098c33186230d46e68dd10bc62934564811b1af63b144bf803d013e18bc0c284630d1900f63e78af5139a0bd46ab871b154e16942698a010276464430c803d047902d600084f90b4a41041e58c310a6a374434287cf023602d2050c0010082004c03c803720321c6c04981230b4a05c40ce81a10d0a1f3c4098c311ba203443d080a1016b169438d8813186a29346188dd108de2d8c26980b481a300040208093006e1694009807920321c6c091817103421a143e78813187a02940ce806909d208ac2378893045207640d382d3014f186c6ca403781260f4c000801300f2048c020809302e2067405380010b4a00dc38d821d208230dc6188c3507ca37d46e88a4d1b56250c723846f16c63b5c47a8a31016b131c09d4037800200da053c00100f2048c0098171033a01a4020821d0b4a024c27484f509de08ac237871d0da230cc61e8c371b9a029435a8227045207641b580b11c5e394412e8b0b1632108467e40798002024c0208aa70b4a136403c80b5208230cc61e8c311b9a381c6e8809f014e13e45b185430796118c6d5920f24122b24489811b1d8a0612053c0010082024c2d28013154e136403c80b5208230f470380a716c6150c228846d1b5626fc80e831902ed029e000801302e2010404985a5154e136403c80b5208230d45268c331b9a1c6c27484f509de034485880a708da251c2e140a7839e027c38080a7136903460208093154e01e427784f509b2169400980b5208230cc6e6809f186a293438d846f1dae073c65380a79cbe130456a40798082024c26c85a5043a0f4c03c871b208212cc6198c37186a272c4e689cf1b9a37d45268c67013e250c72384571b5101e600080410126136455385a5002605c403c8b63014e26f480e8c5306321b242f340798002004c0b8804101262a9c2748079014e21b44de91e3022640748f48c530b360b4a03cc21d09b21694237871d22ae12cc61a89cb139a08d2020c0010026024c020807901260f4c020c0010082048c009817103060504491819d00d20874480894318d6374463b8e0718da373404980d101c2178c2a1845708c60b22070c001043a24044a18c6f149a36fc63b80a518d6048c009809309d208ac2378721037648ac1138e4713390346000821d1202250c6378a4d1b7e31ac6e88c77014a37d409180130126134c26380d10bc616dc04b80e107ca26fa070c46f0e4248ac11381c30d1a3682068c001024613a429b822b0e021c849158f0e80830004049804100260f4c03cc6991ed501060008041002605c416e809309b201e434c901f2042068404a846d01ce40747e3854300aa065416a40798002010404984d900f20b74009821d01c242c43418901128631b463b8c6b1b9a381c2f1854308ae2b52020c09300260104056c00102e21a6480f81a1012a40747e380551b490106000809309de13d426c807905ba004c10e80ad21621a0c480894318da31ac6378d1f1aae373471d8dbf149a28a4596809f17a2285450986b715aa1c0478589e712aa26ac5178ecd0b62306c0208557051902b604984d900f204fc1f2812880f30534009c001012613ec00985a50fa602b40689041186630f46188dcd1c0e374407280790236052c02e809f0a86118c0dc920f139e0614564414b812613ec00987d30b4a02b406890411862374403c811b186a293438d84d3098e14fc09dcd61030a04ea08dc9090c3901e600080130b4a024c05680d1208230f4703812309f601e42a1846d10e901e600080e500f202b490780130b4a024c0689041186a29346188dd1187a346c38d87d309f6134c263811508da294c09d868d030a241c31741158002048c8e3899b02da35dc12188ec80f3000407280130b4a024c05680d1208230d45268c311ba230dc35a8c3d1c0e02946198dcd0e361f4c27d846f16c608246b084d3027606144be897f1396130403c8ea7147a15e46178b7f116e0fbc2ee8bad0112094c14b40e58002004c2d28093015a03448208c35149a30c46e88c371bea30f4703871b02461f4c10e83d307ca391c43a868d0e02250c1048d6111ea0392068caa7016a000409187d30b4a13ec10e90bd186630dc6188dcd1bea3744477885515ea0fc426986b6815b000400987d301262a9c2d284fb09b202b48208c33187a))))) (q (q (q (ReplayFast.packedGroup 6 0x9342d28045006208dc85e8c33058612cc4e789cd186e1ad461e8d1b014a355c5b787d3075620140ba8aab0922032c0d8806905be151c7c884010082046c5c642df80620b0c0ee8040836305d40a580e704a221a418c88bd068a0b7c1c240cb8062169400988e3145a33aa061c3ab0062011400988e3020e0b7406182c30966207443489cb139a273c6198c351a3e355c6e68a4d0f0a0a2c1478707142a032c0d585e117d630941fb81c312c5030e0188013049a0cac0618d0d02e60504347808f01a6035c6db82d51b5e145c49d40c3818606745548af0833b0f2400940c3849a0cac1d58031008a004c0e4837f00d21a3c047809b01ae035406184e90362026439082dd0026041c47186610cd2154c4a1819d18da31bc3ef8d1f149a070c7c441b182ea0eac47989c10cd619b418d902a833b004c47189431e3e18ba061c24d0656004c1bf868f01aa05d419d83b6808b004c26b84e1006e093411b804501273aac55583c90da9011600984d709c200dc12680db0026135c01884e1006e08dc12685a5217a30c46e88c3d1a3602946198d570fa60b0c1d184dd0996238c4028175155612442a384e9008207740ed81df0c5a11dc2428c91061a36c42a9919080830ae415e8243018601040a5829900d2328a020c0e704a221a4186803b0eae155c71c40378656044412881d702de0502009c093002608bc01b85a50e3a01041a7836508d60f043e785c7079630cc61e8c3702e237340528e070db61ad40ce854309d213d41a48089044e08a43de81d905a61b641b7836b082206c4260860d1422279c6d08045145a193a1b7c037069e024c009822f06ca11ac1e085c7187a381c0ce854309d20f2c0b880a50e3a01041a48089044e076416986d9186e1ad4915899c833b00dc1e08013045e024c2e38c311ba230dc35a8c3d014a1f3c1b2846b069e010438e84d909a6048c1a48089044e08a43de81d9034e365414c861b04c240bc357819d0d621e841e3890d107e2c543b8836f086e462a1e3c34f012613640918013045e00dc38e836508d60f042e38c3d014a01041a480890452069c14c82611b2a186c35786b1044e0764817819d09a630c46e887cf1a2228f421b86e923210f060498013045e0d94235834f008200dc38e823702e638cc044844f187a30dc0528dd71c0e1ad43de83bb09b21a4467d8d0f0a8613d47538b5305da0f2c219832e8777048c0d0434f8082004c11780370e3a024c2d284fb0fa6205c61e8c371862029470386b51ba20d3c3d0836508d617cc2a18c530112152c3de8771107e160c61f4365802601046b4434f802601041ad85f31ad1046e0ef878c818303041d340d18776067a020c037043a004c117871d089e30dc6fa836501260f9404983d302ea034400980411ef50346009822f006e1c74049844f186e37d410e83e506ca004c1178093006e169410e871d09b212cc2278c3307a630dc6fa8c3d1c0e355c03c8943145a23ec2a1803d01a2046c07887b6806f00dc04983cb069e004c6b4434f81260f4c01b40978562039201bc013006e08ec1a74037812600dc0b880970246052c1f283bb82e2075c0708c6105de3f92000c00110e90dde0008376801b000400643b980022f921d8c00109190ebe000847a8757000424043a9800217d2066c00101990e8e0008dea872300046c0438d8002266a029c00100a504ae000812a8273000409c437f8002491a1b4c00120390d6e000872c845f0004117434980024062084c001021108c60008230868300043b4433f80023bca19ec0010cbd0ce600091c6866700048e543318002490a195c00113b10c9600087b88643000491c431d800233f218ac0010dfd0c260009206860b0004761430180024772173c00124510b9600091e885c300048f642d78002478a164c001241d0b160009216857f000490442b180024312155c00122250aa60008f20854b000480d429d8002402214bc0011e090a36000901e850f0004858426f8002400a136c00120410246000809082df00040b7416d800205b20b9c00102e505ae000816a84cb00046d6408d8002023208ec0010239094e000831c82470004091408f8002023a054c001015109460008de4849f00046f6424d80021a0a125c0010d2908f6000867e8477000434c42398002340a11bc0010d0906660008198846b00046cd422d800214d2115c001137d08960008e7883e300046aa41e3800236aa0ebc0011b75068600081a083a300046bc4169800205a20dcc0011a9d069600090aa8347000411b4175800205d20b8c00102e1067e00089bc833b00046d24197800236f2045c0010115065600083ee82cf00040b34165800205920c5c001032d044e0008112822300040884177800234c20afc00102bd058e0008d768137000404d414b800206720a0c001034504c600083ea823f000408f40e58002067a05ac0010349025e04983e50002024c009821d006e136411780b512020b740998171026201a46dd80b901c213a4630840101ca11544a18c6d18d631bc6fa8d1f1b9a37446df8097142645544e791092321039604984d901c903860008dbb06c603841db4131800205c44de901d063204c41a283bf0916318205ac18707ca01e201bc001043a004c117809309f600dc0a081330fc2240405a846b08aa11840508069128631ac6378dd11b7e) (q (ReplayFast.packedGroup 6 0x1adc69f85211d0607ac242866e81ab003427482e109f613d40628d69008200b43e785a501da004c00684d711c61c6c4098c331862373456a86d91d06076416940c382e202fc1db80b108923cca017c4f5092500b6006801307ae0104009800d09ae238c062823b02be041c16e80c303c60a5c0a0813d02e20b840e8816d0fc20044016802f20d2475c123824508a212542a18bc1177e347c6e683a11d0e0a3c5968e2706d6456a061c0c51ad20034062823b02be0b740098107008203b426b88e30e4211bc061866102e208b40a08069011e075c06980d5030213a42a18bc1177e2f0c6e68dbf1d9a05fa0c0c171101a39fc1db415f8556044412881d702da0502076c00d00260f5c076412592de057a076cd6f018b004c1ef800d818a00341e18012818b03b40928fd5008203143e785a500620b0c4098c35149a30dc35a8c331b9a355c618800d0026238c0dd81c3021648ac0c18ad4824b010406287cf0b4a00c41618813186637346ab8d1f0026238c032823902e2146c02884e114521e0450a89cf0201046601880530272098c7e6868f03410316009800d078603b4554823b006201048278c39018a1dcc41988370dda1d1c4078526818b00c4006801301da413c0448041024a08ec47184710e4204646ae89530302284c65c8cb1196e1ad4526922b018a06ec0e1838302e2039c0d040c580260034076904f00621c8402088e3024a022423881191aba254c0c08a1319721ad42ee922b0db62554554823b0fc2351c4798dd31baa25fc4bd850117ce11dc75387450a0603145a541819396273463389e71df904960768aa90476003401880410026238c2708f070a9e42940a284e90a363e4428784510e4202243f084170232351c47983b50342039c0888251007604943b99054824b19a42a9862f198633146ab8dbf1d9a19ba076c1b100190146190816504ca0c7408e80b4801b00c402080510b4a1f3c1618813186630dc6188d571b9a1b6c6e880ed1ade00340928d690026238c2d28a131396285462b804112261f3c4748955031a254c08289e70c5e06043274125801a010402887cf0b4a00c41618813186e1b6c07680651ade30c46e88c331aae004c47184dd1d562a940c68381024a25443f141258082244c00988e30f9e16944098c311866355c61b86db1ba213740c68379024a3b1461a8a4d030a28dc4fe89ac831b010448987cf0b4a004c47187e50e0e155c2a9862f0cf20606282815b0d39003602080510f9e169401882c3102630dc07680651ade1ad46198dcd1aae347c61a8c310026238c0b8851b0302315c5098a15139e04044028aa5031a039c006418d949a010400988e3245606ec3454101820e0404147828b059a104412185bf1bf6096c2118b2f1cd620320c0c51b02e21384755800d022209440eb87e912920502076c04100a21f3c2d2803105860634409405180a2156c0ce8051006205c44ca851b030203b411d8aa9220a05042a68d29011e075c134880c81db1c84020801311c624044a18c6d18d631bc5b78d571b9a36fc526922b037617740e181cf03062b542fc80ed23222d5c68584771b8e03cc1a682eb0709060e47184cb0305060612580a90281014601880410026238c3f082d500a2014c0e590a5028a2404390894318da31ac6378dcd1c7636fc526922b037617740e18ad50bf203b43d48d0b027f054c326405185aa01043f080310026238c08382dd00a2244c284815d033a08ec6b781391ad201a439085e503023d4c2c28ce680a3014411d81c880a3004c08382d511c600c417e82dd00821f844808193027e1244498854909d23e446ea84011396273c2718d1f1aae3734077828f02021edc50a86bf1f66279c5288c7919020a847178e05179604ec0ac870b13161bac1858050832701044808013020e0b54471803105fa0b7412580a90326050409e81d100220b7c68f8d571b9a0a3c1868b2d142a23a42088567179a2f547028be71a110b7e02089010026238c27142d58062010400988e309c2132c26e809900a6072c48081450e42250c6368c6b18de355c6df8a4d245606ec0e181838c5a11dc24280ed0d1505161258183064204740e840418082004c1eb814484d708dc14b83090222094a0a2c26b046e0b540a28041002601940b9816f064a015c1e1909c826f2aa401881372026153a0a2c04100260f5c13582d505ba004c270804111c600c416182c5103a051425942d584d6004c02083d70026010455483c3036509ae02081b187b6004a06bc6c304d5011611b80d6808301140208013078a0f7c11b8092821b2d8c6b440fd86320942049c10d055501160208013078a011400982df125608dc0b982ab06fe1a3c04787f90151011604980410026041c2d2804511c61f4c17e83c50d3e30cc68f8b6f1aae373414780ef19261f94166878106d6008432b88bd076643bc1c240938082004c04981b081af05cc0b7808f0649024e04981731a1a0934009822d02821a3c04780a901a6035c7d582d501fa36ba16fc01307be01020b7c0b5028205bc12840938026010404981b1878a046e1268187021b0dfc065c08f04a1024e0208013078a01041268045012635bc6b480c303c60dfa061c4fb08de150c5e08bc3149a0432049c3df0025010600980c3006e093411b8093018600dc11b80130792004c47180c3006e) (ReplayFast.packedGroup 6 0x167c1b48cf51efa211c18d8f3b06c60d84007847f05e2068a07ac71b186a293461b86b508de070c76b8ca702f103b67d38a3f12fe250c25a8178800f001c0918f40800f03b400680f500260c7c3e98031111230c46e88c370d6a1b6c61e8d1b1866347c2c7813f1f4e28fc51e897b022a011c003824713ae0ae48078288800f004c006831f0fa603d40188889186e1b6c6198d1f0d6a03b46188dd1027e3e9c51f897b022a011c4bf858f187a0294161800716f604c2003ce5108d206ac111828f03b6040c00341158b1e00c416183ab022a33aa09fc0130b1e03b4006831f0fa600c44448c3d014a30cc68f82c30a02141c07e8ea716fe04c207ec4690356088c153828881db03b407ac90101fa05d47c8914d09063f9488781d7068903b600980f5001a0c7c3e98031111230d45268c311ba20b0c51f8a3d12fe129c076813081fb23cc480839102f6434c0ba8db303ae0da48a68cf521e6211a07ac013001a0c7c3e98031111230d452682c30262141c28080ed96f63944020c4690eed004e0068041002600341ef858a815b03f41a240478b7e04fa009c00d008200340b180ad120208bc023858b0026073403b87e11c6203b40c0819308aa11840ce850b096a03d46628cc7037636fc36d82471d4e2e3405b813b0b0616d42ef864681eb12d448087e10302003451f8a3d0392160c0c1824701ea0ae45a28b491a3e1b6c32385d90bd20a2a07ac215041a08442dc8be317c2347c71d80f50511060e3f08477171a32bc4ed85cf0306286432341c9896a142c1a980b702763234753898d048e077c8aa8d6d05710676480800d00ee1f840c0822f128631b463b8c6b18de347c6ab8d1b1c7637446df8a3f147a07242c189870c8e193c2e78159033a46a412382890bfa0a120e4c7e10392091c4eb89d50572077c10a82110369072623b8b8d192204ec8aa898c8377332c68d8cc31a3e0ae41068289050a175c2fd810314a106c62c0870b03be2eaa0c9c7e11202150c5e08bbf17862f1468f8e871c7637446ed8dbf1bea064c51f40ed81da02b20c9c7e1120206044a181930362160c323864f0b9e17642f481591b0e0a3a0d8c4b50a1624043f0818106a6305c09d8c8721ae263461783f107ea060a0c9d155130e04ec1a940ad849a01e40564163801a162c0e680d5026604a400680770fc22404023858b002606040c980cd03c6058c2a1845106ee0da40c58319249a337c0358387068906765c683f7185e32a42a985fb0e820e9a0b1c7e1120206040c9800d17822efc5e28d1f1d0e37442f18df517f228fc51e894312fe142c25a8c2b016e32a40b189db077a0fcc12385fb0d8225dc144416384921d340b180e70295064e480846f0e42150c0628bc3178a25ec6ed8dbf1bea33ec91589431a6a0d4a0c6c0e701c905e64bd8b8d030a2f742aa8cec822b12d41a98bdd19da18143018f5b05e903860e0838c81771dfc1b4822a808f04a4480800d0b16004c29f81cd026601dc3f080bb045e03b426284d101c2142c25a81150db206040bc8717008e221c61785d70492173c0c18b451692355c36d82070c8e05642c185a906ce040c8d041838b9e09243f0818102763dc415c815909fa34d42c185571b1a191a023c7e1147e332c6628cc71b7e1b6c0c18583164e191c32780470bbe1ea403f85b48307305c05b860f16b63a9c0ac831103ba10e20bcc7e103021344262817902fe221c51f41818b7e2ba40a9867282ff04ec82c8b290d6a48ac2ee8d3482f3332c66280a51a3636fc67d8ae924562d2c75381dd2431045654c8d990e4a292450f8a23108e25a442f86af016e27a48af8ea681db2a6411781230f5602846ca809b03aa4174407883081c31f8448084c509a2250c6368c7718d631bc6ab80a51a3638ec6e88dbf15d228fc07086df0e2e045441c84fd01da0af208ac4d1098a1f8408a883d0b06221c32385cf185d045627e860f01db0ae40ac827d04f61a2a070c7e1245633ec69a8c5503ba262c0708b45168e355c6ed8227044601cc141827f0d15038615e82b902b209f413c827b0d16088c0528bfc817704a4006858b039a01dc3f081330a7e240400980bb0a1612d406a84d101a628fc0628cc5198e1c2438a8a4d0db626bc20789650b9e31e43238583179503560918acf1ef60744047814a81a713142688184818b3af44da407782e201da05dc133001a162c0e6853f02522404009894318da31dc6358d571a3638ec6e885e3017604540f180c5027a05c40b18a8b04fa09ec2c2868a818b2404006858b0026052c03b80e706d21f8401d8a3f0d1625fc2eb85fb1d9102ee480894318ee346c052800d0e4202ec09187ab0602365412181a702c608a4034814a817724044a180bb0bc631aa05dc901128631bc5268dbf18ee02946368d5709a21314006872119f634644da81c3245625ec62a84771a6a320c07885bf0c320d5c2aa86b8815b05d439a81f119ea3df40eb80bb108d00f60ba803d06d20c641c78db31a7a3cea009c00d0026010611d8a9d1121004e274800d1dc20f7c009402d830e09340bc837f01a6075a009c4e91dc213a417084fb015a04a4070819f06d20c641df400d802600341e28013001a0f5c06a802d018a35a2016c041005a1f3c2d280ed0026003426b88e30e36204c6198c311aae37346e88a13142a23a43d08af512a6))) (q (q (ReplayFast.packedGroup 6 0x104201842b0045010600185090fa6240c40d8c311ba228f425389c922f630dc6fa8c3d1a36029461a858f001a48640ee89430a1612d450f8a1b129e25a40f6874913b632a41fb91970816154c5ce401382a20c4c1d24009800e1f4c001890300620b0c40d8c311ba245ec61b86db187a2b6c68d800d12f600240ae884f009e2a2a004c0070fa6000c48180310586206c6188dd122f625fc4bd85091f4e28f461a8a4d186e1ad46198d1f0b1e0eac08a8ceb094e12d40208178800f000c1e4800d1542000c1ac8f82800700340098007001220540e6807b02e2318405181e3033e000c19f80b10af60a42001c00700f605c405181e3028208e40068013102a073404e865918c200243e7858f09aa20646198c3d1a3e381c145824305b202c437c81d903ea384c1ff84a11ad2000c27a84570a85000e3a4858f0f9e20646198d1f051e069c6ab8795051630d45268c310e363a0c14a8b430482000c2df84510fe61e2c0db9070814700340038013102a073403d809d18c205c400487cf0e3a206c6188dd10146057c06383b7021a125c4798d23129228f443b89c905b202c437c8e7d143d043640a81cd018e057c4a38224818f31840b88e7f07fe097c4a640a38026003400388150012073403d809d0b1e135408687cf0e3a206c6198d570b1e041c3ca84d51a3e0a2c0768c370db613d4277802f171a2ccc0a480a31c66155441f890d0b06191c2df85cf1bf5028e3e7871d103630cc68f858f01da00bc64184f509de2e346ab81070f2a13543c28c35149a003423788b30d4a1e441b8857d030a26c204ec1711e46405203dc0071ad2001c04e80a302be08e40f1807b001a004c40a84fb039a00243e7871b103630f468d8e07018e150c22880ad023a07040a5865b032d02b60f180ac818f004c0048007013a028c0af823903c601ec0068815039a031c2288315015b0e3462e80ac818f130c26787cf09f61c6c40d8c311ba22bd461a8a4d1866355c006837b06fa031c3c887730bd601244bf8a3b1362272436240c786f60df430c866f03ce3a0a051c0071ad20024009871f186a29346188dd1187a381c0528c331aae027403d800d000e205427d87cf15ea11bc2a184cf09860dec1be879101461a842f586191add028e38e80491166077458a8893095a088a04ec07b001a004c003881509f600243e7858f020e135440c8c33187a30c468f8b6f1aae381c6e88c9301de150c6b484d5020e0a3c202879515ea115c23b8ea7107e2da42be835f013a0e1203dc00700f6048c72c407b8026001c00487cf001a205427d858f103230f468d8ae91ad201ec0f1809380ee09d44a38db300d6062c70781d080f701dc11c871d0b1e206461e80a508de0174262819520b204ec5c04009800e00340ba892b001238dc0e6807a8013001c11b80930026001c032858f001a08dc4958f170fa613ec00484d5020e20646198c3d1862347c6ab8e071ba2324c3bc80ef051e150c202845708ee2e346578d6f04ea1e1c455897d1d150026495817504ea36cc0354007801a001c063800707be00244808013000e123c05180308173076c111404988ee22ca004c00707be004c3e98049000e123c006803105860eac402881b153630f461b80a51bea1ad42ee894311e623d447d808300d2075c2dd924b0172154c2aa90891a7e2c2c69a81db044200244494083875605d40a5825102221452024c007001a031c02489010026163c003848f01050126003800d0092031e1ef831e8093004c2c78007020e123c00683df217a00c416183ab186630dc61a8d1f1aae37d45268c930f6e03b40c984911536152424783df00620b0c2c790bd186e37d40838c331a3e355c3db80ed061a155c61e8d1b10d21f4c2748ea1018e250c31988fb1a7e04ec69a8049187d064e4a181c31b5103b608384da807b088c13b82b8800f00f4009800701a301dc3158e3080ef09bc155816d06d100f6003807900ed001e01e812301a2004c01e81231efa001c076819d09f6000438f81931c21067609182970c560e3a0c9c03d000e13ec009800d01da1f3c480871f1862374451e8d1102c7129c4bf84e7081a2ef2076c12300ef3df467a8847063605d439a8f3b06c6075c199403d800e004c00680ed007a01dc2c787cf103230c46e88c371bea30f47038d1b120213ec5b18d1115ea3e9c2a1897f08c6250c28584b506a6061458f82471a0e227201ec0ed0026163c003800d02ea00f40b19041187a381c0c9854316c6073422881e30c6240520c9c013000e163c0b19041186a293461b8df5187a029401e8175033a28cc0c98ed703c5067600384ef09ea004c38d800d128614ec0e6850b096a34644da870101c625e44bd8e5f07fe0d4c208831703072c7c7f3403d81da004c2c7800709f642f45b18c3d1c0e150c01e84510b120da41bb40ed800e0034076818300ef073403b418381da05c4003800d030623cc0e69014832723cc4508369033d060e009858f000e00f438d9041186e30d46fa8a4d128614fc28584b501a626d20b1c03d000d03b600384d1098a004c2c7800d0fa613ec85e8c33186e30c46ab86db1ba203b448080471a222bd47d38a3d12fe315423b8bdd195e04fc32385770b0a34d42ab810306cd04fe2e7874081db30c46e88c370d6a37d400384fb00261f4c0ba803d0e3603b447988f501ea) (ReplayFast.packedGroup 6 0x266fc84e4800f000c0e18e930a95000e0048d690006003400480071c6e006c1e28048810f08b40a0816b04a1014611c8050809338dc0e68123159e099419c814b03ae097482d83008037002400680071c6e000c1e2800d0012001c71b801b0b1e073400184f90092078c15f82c90692244c8208c33187a30dc6188d1f1aae381c36d8dd1159235ec4bf80870a86118c04d84a109620ffc14481f501b7069c0cb409b88ee2e347538caf166604fc326813d02aa056c19c8b4b01ce045a043c4c509a211dc7538caf027e193409e815502b60ce45a580e70aae0d9a024c00d0012001c71b801b0b1e000c27c846f0e3a01243e7805d102e13142688c33187a30c46ab80a51ba22b244bf897d18aa11dc58f8c831fce06b41b88bbc8093006c38e800d0012001c71b846f0b1e000c27c804b010e1f2c3e28d6f20822ac461e8c35098a13440528a4d1dae25fc62a8049163e036a043c00900361c7400680071c6e163c00184f900ba205c26284d1010e242407a8d6e810f006c38e800d0012001c71b858f102e30d45268c311ba230dc35a8c3d1c0e029400184f900ba1344262846f147a28fc4bf897d18aa11dc58f8fe7035a22cc4e981631add006e0048007001a08ec0018e37078a09b2004c003001a006c1e980088037000c1e480030136000c1e98087000e003413681270c5602a400d810d8246052c56782648037006c003800d024e1c740438f0d1862374461b86db1866347c3e7826d0c56000c4818a3d1a2225ec4be810d0a1612d41a98c2b17ba32a42bb85cf0e82071c2ec84a70f0904360438007001a049c78680031206337200dc007001a049c38e80871e1a30dc6fa80031206006c4a140db835a3f9a00dc007001a049c38e80871e1a30d45268c3d014a006a043c087000e003406d8a9b1d55021e001808701370f4c018408780060f2400183d3000e05cc00680870246052c0eb809b04ba0c0414c87b1058e0752043c3ab0e42001c0c780031206163c40e8ceb186630f461b8c31186a347c05286b51ba229340e1801b010e1f2c3e2810d08a2151c7d2851105de0b1c1c58113249a0dd2086c4b50a1626d4838897b0aa60d4c5ee8cec810f12d42858721147e28f44bd897d06a602dc5ee8ced0c0a0bd43ac89d705160614201856c8037070c25a850b000e000c27484ff0a8e114465389b512f606141a981ab0305001e0038003078a006a025c2371d65006e086800700061424006811d010e08bc0a487d30e36206c61e8c371862346c56d86db1ba2006c02f83470592244c0ae85e523a614bc0238207115235ec1d284b104b210dc0258b1a80370034086808702921f4c11780070006006c489811480370034086808702921f4c08e822f0e36206c61a8a4d1862374461b86b5187a381c68d80070006142400d890902c6118c22b8193147625f40ab8179048e0e545c9419392121424006839f1ee241ac79b4163936a150c38081568037000c284800d021a021c0a487d3023a08bc38d881b187a346c027858f1862374461b86b51c0e30cc68f80071f4e45ec4bf82751156055c2a1846302f2091c144828b003625da0abc97f098a13440bc4149845e08ec54e8d470d7609d2043c11d001a0434003800302921f4c38e881b187a30dc6188d1b0db637440ab8a9706b60804182815d23a614bc4548d7b0c9e12c40434157800e05243e9811d0e3a206c61e8e071a36029408680030a1211bc2a1815102462b3c0ab8913046e0ac4072810904e9055e28487d30e3a206c61e80a51a3611bc703854302a230c46e8800d22f6058c51e4151814633ec0279219098a13448644149823a00340868007000608ec54e8d4715e20c146b48275118a017c28487e108de1c84062897f02ba34240068181004604ec6568c550a862efc7438e3b1ba241ac427813f147904760868d6e816b048c05a411582ba1424006858f103230f461b8c311a361b6c6e8852f20d63dc4427864f1f4e45ec51e8437009a07bc33b8740821b001c06dc3d3000502c643289ac80f7093414e404f82a22b92020c59906d1001e001800d000e205454f823b15e2351c6b4827500a623044628f59068604e2011c15d0e423d4c2c2818100462d245a386db0d6a376c10385dd0e9e2aea011c2bb20d6185482c85bb00271ad45944007801a001c004c4912159001e001800700a600dc12687d3120600c4161881b186237448bd8509187a346c0518c370d6a37d456d83ab01b625ec4bf85dd1286142c25a835300be20fc69a83471596004a003c0030792001c3e98003120600c4161881b186237448bd8c370db630f456d8d1b001a00241d7815d109e2a2c432804e801300340048a9b0006142401880070fa60b0c40d8c3d1a36028c4818c311ba228f48bd8c371bea30cc68f858f008201ec011824708e5008e215858f00461014144828f049209140818d35195a250c25a89da8147055c6d1407b800614243e98903103630c46e88a3d22f630dc6fa8c3d1a3602946198d1f1bbe163c0068cfb00f6028c123906b05720a240a8815703be46a2051ccfb1392250c28584b5143e286c4a7896903da1d244ed8ca916a20fdc174829a813b001422d407b8fa614241f881dd13163a8401e822302a2055c3bc8d86808300340048a9b0006142400387d3120600c4161881b1862374451e917b094e)) (q (ReplayFast.packedGroup 6 0x299c5358a6104763c5a01cc023001a00e409f8913013100e6011800d11e6000c52c8a630476351a011c00314b229b45328a6900ca367a006c003004600e40068a6b14c20492006c02301a6008c04c80390786000c52e8a59004608ec6a38e99118a222c01c80311c66003404c8d9f067a047c167854e8133000c52c80c514ba08ec61c40398046000c01c8a6b1ad100e604c8023804600e4006800314c608ec1e1800314ce298c52d8a59174a0c8a01cc00314c6299c52d823b000629642a78f071a8e143c7c88d230291008e0018a670062298c11d8a5b001a2964770858b1d5613a409587e102ba35bc20e8d4704ea1c840c088ab118223147ac813900d23d4c0de85830b0a008c234845d135200e42ee855703522f8c5f486b5159a346c3d982e31ee2279a01ccea10b8a00e45a48b7307490036001800d028e000c52c800d14c6299c52d81b301ba0934783854f026e351c7d28511123a052620c8ce081bb003400180dd028f04fc5358a61209104fe0068003058a297400440dd80062964531804a801b000c536800314ca29a416240078b024892001c0dd000e000c00683d707ca0f2c0e688991d31049611d83cb226d04762eb85cf05990376006800701a72a6c783854f19b612e439b40c595363f4477040bd9036378c3de405f89a24952026c4c516e900be54d83cf1fa5002654d824d0a9e33947d08cda800f000c00483cb000d00a61b480e4800f00a4001813f001211b4003871b0b1e410461a8a4d136a25fc38089b7186e1ad436d8c3d1c0e30cc6ab8d1f023a0134062800d07ae0b243e78075005e150c26284d118aa38bc63c83710aa6255c2dd80d300d216b40cf80e706cd00be4bd897f0a7228cc017895b08222564144828f0c1e02f40818124805f13bc01783f7171a320c59783710d463482026c13f009a00a608e80c502e20024001800d07ae073466883bb03f63fc402f8f7d18c2052c014832905fe0be46708949093d013600380090006022438d846d001a163c8208ed7186630f461b8c3512fe25ec4be80a50d6a293467d82270e9e44ec3de85b9136e103c02680dc827f002400183d7001a03140048003039a22646664127987a02946198d1f035644ec147806903190486091819e823b000c00483cb0242001c00484fb0006031417d8081001a04743b983d719a23c6c5114121800e000c004858f07960476003800909f6000c06282fb01021f4c236800d03a203ec38d9041186230d41eb81cd1ba229344db894f1132286c67089c906c212e451e88f3017d03ee11c8c46819f345c411826105b1001e00180090796001a04ac1231446365442d81fa800f000c00483d70006002400680070f56048c6ca83a907ca08ea003c0030012003406280fb000e0f2c11d8ac502e205040d080cf012a098c1b48fc700aa304c66b4007800600241e5800900060f5c00341178e2a17ec91889b6800f031400484fb000603ec0068a9d047611b40668d470366022439088f30fc204840038181022a150c5df8bc31ba2376c6df8a3d045201d48d44115898a05fc62a40fb801a031454e800918a6000a062c00307ca002202cc1711a1a09341528187051a0da402c80552446051c309409b896a03ea00dc74f22762592004c003001a002404d801b07860fe204dc03100060034550809b0f56153c770843b1d6d026e00d823b0012000c018800d0136031406783c302e1033e0d0814104c61a3a062c23b1542031439187ef1135031611d8d9919ae1cbc41b409b8012006c11d800d1542000c6a388f310d6026c452884910a6288c3b982a3000600c400480890e42045c00384710242041c3f080cf0a02324c0628181167625ec6ed874f0229045e3488d4901d9045612384c90a021f840838c9320d245fc59b815921863802067c1071d4e03d41228153008e16fc7a98c09019e160c1a880b68137006c00480030786460200dc00907b6000a004c00d00122a7c00d80650a9e3c1c28d87bb1f49006e0068009153e00c4001823b1dc2153c1918d47087621ac24d88a50b4e0fec1654009800600343fe8031001a002400d82c30246000c23883cf0fa622244d08c33187a30dc61a897f12f625f405286db1bea1ad452689b7013602242ee87bd112608a40ed81a708221afc6ca840f0ee6095a04dc031001a006c161812300060ebc48089430a160d4c7718bdd063a15dc0a58611027a1afc327822900e2164200dc12315423b843d590790a9d0026001800d0ffa000c018847100360b0c2c7881d186a29344da897b038626dc6538c370d6a30f40528c33001a1f4c004808919f61ef434888930e9e103c0ed82568013006c3e98003006211c4161858f103a30d452689b512f6070c4db8ca7186e37d436d8c331a3e00341d789011286142c1a98bdd0aee1764308878512b61e3c12380088037000c00687fd001a2a842a7803100063b8421d849b0832105420083fb09d211c4299813301121c84003801b12021f840c0809b01ea091c08a8a3d198648145cb4115801a1d0a07ac17f1719026e0068ee109d22a842a78031000610ec24d83fb083214cc00d87e102661c8423880c512f606040448007080200242538a3d1986332c66280a51b7e29343a78229044e33ec3de8075136e0a0c12b8a50803705d40c3824d06d2050400d8d3d19c1006e02c8175029d) (ReplayFast.packedGroup 6 0x43fa800d0a5a05c409f802d05b202ec2378721245626d403d8123010f09740eb819e80f7000c296802d01761c8423787f502e20b6c0ec82dd0272089c0738069033d00de001800100822a4400683df029900060018041152200341e9800300822a4400683e500060104548800d07be000c01b811b028a01045488a870002003201bc00300822a4400683d3000600340208a8705ba2a4410e8a59006e250c6368c6f1aae36fc1ef83e502321fc41268175046a24e4336807b0afe173439085b9059a01a407381f0806f000c020803715210106001800d0082021c09a40d9875a2592043c00d07a6000c00680d90fea14b40b882d9010e097412f83e501c7000c0b8852d03ae067c128812306321fa41db892f06e5021e001804101b214b43fa817105b2021c00683e501c5051e23687211c81038e00181710a5a038c0f1819081c7000c3fa852d02e20b6c16c814707be038c1fd82ef1fca09c20a3c0030d5a1aac3cb8747105d038e136817102ae038c0cf83ff03fa0da206cc0030082003406c81358476393a06cc00d07ca0362094c4530bed0366001804101b208ec73640d9801a0f4c06c411182be04440e8818b0269044600183390222094418c83b7092e24bc8728372822b2ca40b1822312860abc159815a81b300341ef8041039a01dc0ab8129022a1eac091830119ea052c6ca80d91566109450e4129800601dc0ab8523024a07440c582f1029e099c4228344824b000c291814b0f060da449a8319122e436208ac003001a01040e683df00ee055c094812514fa11bc3908149028e04f40e8818b00220bc40a783450932108c22082671b161f043f381810d6204540bc8bc50a85051e001807702ae1c84237852302961e0c0738369126a00ec18c90d910a60edc24c8347084610fc51180670ee615fc0aa81150a86051c5e086b51a3e177402f921a82ab09140a985bf15c23004325414980060494390800d08de01040e683df00ee055c0948a7d09da13cc29c815502921f043f3813d03a21ac4008815b1286142c0bc8c9b02c634640d5823282f31b6c35a81f90c9a48ac3d44163967a2ca411182a7050a17fc144415b98ee31ac0528e3b013a07e43d4864c82af000c29181d703320db41b1893510160eda0aac003001a0f7c03b8041039a148c0a481d103160bc40a78345093211041338a54829f07441788b888293000c0068041039a0f7c09287210a7214ec279812902961e0c0738369126a202c01d884910a6436424c843f1446019c3b98d990afe1b640a38ef10db61ad404d868b058216c42ef82930fae191a0a3cb3d16520a2c02f8cfb1585049600683d3024904de0018354824b092c00683df00ed01060068041026e032e1f2800c810f000c3fa824b106a05f44194041800601043fa8125047620d4419822d0d8635bc0a386250196021a0a3c0030d86220c35687610e8e078c0a08275111e246c512899f05a1049600683df024904fe1ef800c824b0874020800d14e605344a18c6f149a0f4c001826d049a1fd4539852d02e202ec16c846f0e4226d44bc8a551b8a24bc25f876f13e501060068041024a04de1e5800304763512096c72114e6136416e8d370a86016c5e08bc3020603c46e68ddb142641644e88aba824b00341f28041808208ec0018d66808300341e980410476224202dc46f0e42150c5e08bc31a3e355c6ed8a4d009a027409c89b4808300341ef821d001a29cc020894318de29346df8c771c0e02946368dcd1aae049412681190003048c000812d024603841c682f100b504b6539821d128631dc703820918de29343468dbf18d638ec68d80a518da355c390922b1c8e17744da89b71ac204b409b8543130a282409f868a826f3a9c5a58153026d04fe0ee8985130600f411186110fae300c1d341398cde2604345412d89e638a45c68b4b1626011c0df82b30445046610e800d14e6250c6378dbf18d638ec63b8e071a3602946368dcd1aae347c26c82dd165a28545098955023204b42a184570272091c02689d10512040c0788d6b0fba25da09cc95505ba11dc657812b01ce0ce409e813783f204ce1038ad0825b13b42798e2908ee32bc09580e7020603c419c915b169604f41448585055a193a095c0030e9a026c4ee411994e6087426c82dd142a255423787210a86082404e85dd09e60462092c003043a29cc0af80cd09b20b7423787211426150c104809d1c8e17744e484e909e6365c08cc0f501e204b2020c00d18a6010206ec00322190106020800d07a635ba020c0371add00e600180a9049608d402081f0806f00341ef8132801b000c0068a9500063efa006c003152a034c001803701ae2a54006823b00470f3c04c400d800600dc06b800d152a008c01c80dd0232351c2a78e031242169c42b861681bb00e401b83cf01af000c853402380062a5401187970f46345c3f38834806f000c54a803701a7000c68e40378006003454a803704760b9c6a3892900a6034c0018a95006220cc06b883481a7000c5258f068133000c8904037806e0f3c01cc003152a448201bc00321f9008e0018a9520d90036001824d152a1fc44198835001a1b0c01880230e8e1bbc11a83cf1a75008e0018a95049a1fc441a883300620ec468b872302e60e4a006c0030d8600c41d580370e8e07dc85340038006008c00688f30072)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc43e81f10d5a168c18e400d820606ba002c003000223cc0068005152a0ee2002c3d3000a00341ef80030fe2093400088f302ea19b42e682350afe02ec01c8783002213a401584d91fca2a1c926886f025100ae001872108de29f42a18bc11786355c6df8a4d0b7216c44da80690aaa21840f890c101ce12d416682dd03990046869817b06d2075c0f8400d80060004482800d07be0042006c003000224140068011952a2012006c00d0002241447981cd000602ec3c181d1023e07ea006c003000a11bc53e800111fa087416e84d9001a092c0088951013e357465e8cb70e1a1c645a08e07149a150c4d784f31c7e263c0d58c87051209245cc4011801a02a426c82dd043a11bc53e890511fa23dc367876717962f546558b4f002238a42a18bc1177e347c6ab8dcd1d0e2cb4509802b009a04aa015c0e7020603942b3813d074e18e4750401189b20b74237840112aa06ac09b8a1503a232f400882e90825003626c82dd043a11bc53e87211aba25444aa86cf0ece38a4096805b01e204ea002c003001a2a340028001027e24141f28fd2801b000c5468005000204fc4828fd300130f7c06a4005800a00ac00483e5001900f612485d7023a3c24145402b801a0014000890507ca0312009d0d7002603aa006c00500da0014000890501410016002800d000600044798a8d07ca0ee2006c003151a0004479800507720f4c0018a8d000223cc1dc83df00061fc4126800111e605d43368235151a38c403c81f1011e075c4c885ef0be23eda002c003151a0004482800507ca0262002c0030002241454680051ab6386a002c3df0006000471881190f821f9c358800d00e601fc26c8a7711fa23dc16e821d02ae00ac001807300fe136416e803d09da13cc0028d571b9a19bc50980f115790016039807f164a2d140028d0b008201ea002c24502a6001410582b680f7294490080f4807b150c5e08bbf1786355c7438ddb0cde2ba45288d0b007a010638586a6801b136453b88fd11ee241416e821d11e6010400682490b9e03dc08180f100f613b427980cf164a045482c40cf89b20b7468f8d571b9a0a241d38555019d04560018b251802045420081ab0f06046c09e8b3d0c923bc42d483a680f7087426c88f711fa29dc00680f701e2040c2e7824905ba150c0978bc31b7e053a006c00309b20b740068be317d2347c6e680a51c0e284c2a1820909e6046c4ee81ab23b5010626c8a7711fa23dc16e821d08c2115429d814d08aa118426c82dd001a05245f18be91a3e029468d804115d206a403d8ea102b22b0a08cc003000238c426c8a7711fa23dc16e821d151a055403f807302ae0464015c2490b9e03dc078813b169634fc2aa83a717fa2d0470382890056150a08cc00311e60b7426c814500e601fc0ad854309d23b7452a89c912f2284c65c8cb71de2046417a83a70c6a1ea438b85b082b7000c039807f05ba2f045e18d571b9a19bc50a8a1301e2272409d8b4b1a5634fc4bc895d02320ef20abc07300fe118422a853b042e08445618005051204ec59b8b3d1a7e3a1c7788555057218e41d34155800600044828e3109b229dc47e88f705ba087454681550a76055c5a28be3001a1f5c12485cf01ee2ba415c8103042a053a0abc0bb1aae084c0fd41558006136453b88fd11ee0b7410e88f3028a00343eb82490b9e03dc08180f1029e04bc2748edd1392066c509412f8a862f045df8d1f1d0e04bc144414f8fb648ac2aa867481ef04747848f5c801b000c8aa80eb05ba003417a85b50c6a18fc32183a717fa3bc45a08d1b1972216407b8a12829b09242e7814d0aaa1f6c1d38215243e2ff20a6c5cf0d4608743b38c7f1d4e258c4e8819b1429052638b870b04360bd4353800510f6091c0a482890b6a2cf431a8ef1074d05265f18be91a3e346c03d8288828b000c5f18be91b9a381c5098dd90a8500368aa81b480030004006823b0197000c6da400d8196003209fc003049a2a347e2402b835638a2006c0011ad204fc000800d00560f4c00181398a5a05c465a8135800624bc49f402b800200ac6b4406d800601b2015c00d07a600aa08acb8d1d4e04ec69a8b5d02b2076c2c2830f15a500ae000802b0143000c5468003196a277c4dc8a1a805700341ef80bb005602847f281d680570b7400684d9000238c4117821d14ee01dc126802b128631b468f811501e2473a08ac4d914ee08744a18c771c0e150c279820905ba31b46e68a1518de36fc0528d1f1bea04d403f807302762d2c5c6895f03560a2408a82490e160ef209ac4f305ba136408d836b0352033c71485551bdd046e14482a7043d04663ee81b0800b0014078828f1e1219ba067c2dd09b228541b591ef1f6500ae03b824d05ba003426c80011c6208bc10e8a770a7600ac22a894318da31dc6378d1f1b9a346c6df8a13196a22ac067821700fe01cc7d440cf8006455407580f70512086c10685b9056a190415c40bb80060bc417982ef03a224d43c1407b841a2dc2020c221051e0a240ed81031585007e00187f50a5a05c400f82d904ba0c7200fc003049614643fa80e505b6033c12881ff0e09005e00b801f04510006001800d00822a441f2800300822a4400683d3000100de0f1833905b60b64016c11305c900060018041152200dc52c8a87043a250c6378a4d1b7e31dc0528c6d1aae) (ReplayFast.packedGroup 6 0x324c0768c35149a30dc6fa8c3d014a3734009855719d61944479803509c21e043bc80ef13ba32a41fb8c2908ba0272017c1ad0d4d007e020801387be001600180010e3a0014029802f08e2004c032808114fe069417387d10e3e02245de89a1187e30f461b80bd0b06029435a807b045203ac64384112381004e001801f0026016c6ad4013800600040178a7b0e3a00142388053003e01ac2c7881d186a29344db894f00260ebc3e889a112f230f40528071186e37d436d8a8900f201f402388f300ff295452789e1100e1aa40f68a22808f000c00087d100d62a2453d8047128634d41a98a23143621944c089e10c8e231c0f640798002000c002802f08e229ec00f805300d6004c1d787d1134225e438e858f103a30f40528071186e37d436d8c3315121a442a5822901561d3c0d487a9158601e447988fd149e263c4e48c87181e2e6203cc9430c8e142c25a8865060d01ae0018a890246153c7838e4d20f2105420b879f071209cc14c401380020014044802f14f611c4029871d0b1e004c40e8c3d186e30d405286b5149a1a442dc87bd136a26dc43280d900f500be000800300a60014541802f00ca0f2c042402f80a6001400f802e80b70f3c00240538002001438e85a500a6019453a821d103a30cc61e8c37186a355c0528df5149a01e42388d61136a26dc038894310c2254c02d806b07621b3c3b38bd5191a01ec03e86871a6a159c060407b8002000c238871d08b101ae00180010e3a169440e8c35149a042c23889b7186e1ad461e80a51862022403585dd0b7602ac2a58229156a300c71687c70ba227445d6405b8002019410e85a514ea1c7440e8c371bea250c61a8a4d08e226d44308c3d014a01c46b08c331aae347c02d83b10d9e23dc006883f17760c34343801917e5016e000800310c230f4052847100e230dc35a871d011202ac2a5805b223e16e203cc00300a6428a038c0010e3a01c4922405b986e1ad43de80750d2e003436740538002001453c846b003e016c04086d1187a381c104805300d601b611c80dc80d700043688c35149a30dc35a8c3d014a1c74044854b04521a342ee810b1c41014e000846b14f21b4461e8e07041202946198d1f0b4a1c7426c8b6301fa314c2798147013a2e340ef805280b7000c000801f000a11ac53c85a50e3a17cc6da8239040206e40448c33187a30dc68f80a51c0e1ad42a58229044e08245c681df03b62c4c84080538002169426c800d19cd007e1f28005800a035c0028053003e016c09183d300c3000c019405b8006014c002805b00970f4c542804a80b70004001858f003e11bc53f805309ee001438e87d10e3e0f4c5b18c3d1cda08e40528d1b02a1007e00f8053800600040028077002200e43158175127207343c14039800624a40e682750a46083c0c58af28023000c03b80bb071e24bc6d98389031601aa002c0010e3a16940028a71002200e402d805300ca0e8c10e91b319d630f461b8c35073a23fc47c839f1a361ad452690850bba01e45ee8ced0aa6155417a87c7014645ac15d405b80220f4c6b7801107a6001402d823700220f4c002805b0072048c13a8109159e025a02dc00114e211bc38e85a5236630d45268d61186e1b6c61e8d1b09ee2d8c26984c702ba1f443c490850a5e077423b883f136e2444099403980020044002871d007201946898c3d186e30d40528d1b0d6a2934030805b120a23fc47c823d0bba0e541cf839d210a01b4039807917ba34d40068ced048a2b8c2e882f480f3000400188ff14e2323c88a90e680db0004842871d0bba44ec03c85ba80b70004032871d1a2630dc6fa805a80c3000400280110072019438e8d13186e1ad46fa8c3d1a3602946198d571a3e087403088f3120a23fc47c83b10bba0e7c1ce806d00f6039471e82b080f7000484285a501ce062418684df00f30bd43e38ea080db000438e85dd00d2075c89d85b902d2494c75040618002019402dc21d00b329c44a140398002169426c84f716c5004606a800100060014538871d00b2356c032821d1a2630cc61b8c351b9a37d45268011226200e4315817521a61e0c1b482c68073000c6ad80bb071e36cc01c813480230004001821d1ab629c42d2894311e604c40088b7b16fa23dc47e8c23184e30ac4a8809f141a33bc25386a513b901660008003000a29c42d2871d09b211bc03b817716c630cc61e8c3709d2347c0528df501fa38a45bf8195113e087425989c92262293c76e89790f822682020c00321450016001800520de007e1e98d68800b35a4001800502ea24e403c83331882075a002c0d10003000c002823b152200044798d46800b001401883d3000a00c41ef800500620f9400281e30176033400f847f09120d84092803983160e2200fc1e301760d14004c31906d207ea002c003000a002454a80d280130f4c002800907be000c3fa81710a5a0b6412f825d003e0b6c00088f302460eec0a580e300aa02cc021802702c22952004c3df000600143fa852d02e20b6c16c800111e601645d180bf092e0d842248061118609c2002c003000223cc0028009152a026448287f1049a3f0441990830de21bbc3bd8fef1a5500261f283d30011005e00b82ea80472c4c0828485037e02e2004c009000b000c0028039152a008a01cc3e5000900ae0ba866d02f6313c09a849706d2)) (q (ReplayFast.packedGroup 6 0x3334044814719f60cbc76686910f7a0bb45ab842f1922080a00fc0130796006400180050a5a05c400983d7026a3a6200cc3e50027000c00280130a3e007c00c8028803f000c52f40198002000c00280130032200c0b9802301ae1c746898c35149a30cc6e6821d14ea007c28f82db03b20b641d585a519d6073c479839d073203244a886c7008213342a3847708a234a457784bf1da901060008003000a004c06b85a500320eac10e8a75100605cc0118ceb003e147c38e8d131866373461a8a4d11e603244a890e71a3e0b6412182db09660a2c4e4800d14ae00ec021401f800600140098019100605cc011851f05b60b6450b89391cfe0c6405f82050976037c35682708033000c009801922ee0f2400f40238006147c16c825f1891007e00180010e3a001400980d70046010453885a5008a31d46ef88130f82147c09185471a5211e412f801e808b000c000801301ae45dc10e8019120a016402040238006004c8bb80010032004c06b871d120a29d40e940198006004c002851f02e2006400b80af1482125c2a38483018d006600080050026011436a80d70e3a1c9c61b8df5003213840114045800600a65498eaa8047000c00080050026035c38e86d50e4e30dc6fa8c331b9a355c68f8a7102e2169428f821d0966285400c81070516047425881008033000c00080d7043a1b5453881710a3e44c46264013800a008c00c8013008a000c26c804a8027008c1e28001008e30f405280050052004c237871d0246043403481d70452097440440478002000c02880290032004c53f80050e3a174c368881d00922a140e687730eca108c023405187a6008a014c00100060064011801314fe11bc002871d0b1e135426c881d186630f461a8d57014a29341e98e6d00c22a140e688830472039c1b4818b0a4a33ec01d88010052108c1ff899f13c6446c6e28a1b0d9a312a014c00109a2131426c858f14fe31547178d3518f216fc1b385530aaa39da00cc023000a0064014804587a60112014c0010006163c002801902e6008c0098a7f0e3a2d8c40e84e909d613c46198c311aae0f141e9839b073a0e5c11b812708ee2e34028876b015200a2028c0010006001411b8927055217340b988031e4a15fc736858f00a20b3434d8c1b04ea25e43114051800600140b9880301ce03c400680e502762b640eb81d9121d006601183c50031011e0018005065a0ffa00cc0010026008c1e98a7f000a1c7400c804900a216943688b63186630dc61a84eb09e2373436d8a4d07360e7401ac1cf00690066000801300460f4c2c78b6309d613c41cd839d1ade000453f871d0b1e207461b86db187a02946198d1f16c611bc0028cfb003206ac89d805f00e603c45a58b1d16623f9c35290f8803300042c7800508ee2e3402387c30f920062023c64f0c9a161407c40358002000c04f8ea707ee32a401787c30f922b4470c402f8c9e1e243724023800600142968171004600bc26a84d707be24a40e680c7092d00be001800502e214b401789290fd2125c73f803504a2021c4064035800600040118005002629fc38e858f020e2d8c40e8c331a3e03b414584ab10e210c476b402f87be008e0008003000a05c42968135004600bc01a862b12721fa424b8369063633d44234035800a09b2017c0030a5a05c42ed4023800600142968171026a0e3a009c0131ad1007e14f861b049d004e1e98012803300bc3a94017800605c429682d904ba097c071401393de000c09c800580020014009806507ae004c6b780030002005c3e687c7000a004c032801f046e39b426b88e30b4a006453f904116c630cc27684f31b9a3ff200bc003000200140098065003e08dc73684d711c61694493801914fe11bc38e881700ba30cc61e84e909da13cc27b833116de373405280bf013e28541a3895512a638a45c68b530046005c1c2401f8002004c032801914fe001438f8c35149a00d41e2801e806b0004001801300ca006453f871f187a381c0528c331b9a355c23780050e3a169447184d7096628541048b6312aa254c27983f7171a32a4011879100dd008e000801300ca006423780050e3a041c011401f8002000c0098065003229fc237871d039a148c13a916321e9006600c8001002601941eb8004803335a4009c005079200141ed80030002004c01a8d5b003e29ec002848f0e3a035c3688c37186a37d4526894311e6014c1d590470006000400f86d1186e37d453d8005091e250c38e85a5008e21a431e8c331aae1e443f288fd11ee1f4461a8a4d0d9e46ac5ea8b130d420a0400c8566808f000400f86d1186637342d28a7b000a123c1bd809f142a1b3c4a9804680a70004001815f1ab618ac2a3817501060cdc7c7404780022ccc5ea87d1003e1b4461e8d1b1866355c2d28005091e03cc08284850ace05640ed83a70ea2050a01ac00507b6000c0008005020e163c247801f14f61c7440e8c331aae0c3468f8c9301da30d45268c371bea30f468d8869002600d41d587d1128618f402380191d4227944d089b70862213420340478002000c009803507561c74002848f003e29ec2c7810710d2207461b8df51866355c04d85bf128618f447e87d1061a347c64980ed187a346c05290591762279423b8ea10ac620fa01ac00100060014083858f091e007c53d871d103a30cc6ab830d1a3e) (ReplayFast.packedGroup 6 0x346c6198d57002a002c34580e701e604141158e3916962ecc0f282b6802b001c00583c5000e002c1eb8001000a000c0038011002a08e40068a7f0016041c26a858f1cda003c471867d0fa200f46198c3d1a3e355c6e68d1b051e03bc02687950fca1e041b583a1004227740ac865d19510056003800b003a0f1400a401d87ae001a00ac001000e002c08384d50b1e003453f90411866347c14781a7051630f47038dcd002a12ac25885430f02006a00ac001000e163c0058107001a29fc8208c3309aa347c1478c35149a1c6c00a8463082226da00ac001000e000c2c7800b09aa003453f9041186630d45268c3d1c0e1c6c00e8543002a220443840158002001c002800d14fe163c8208c3d1c0e002c26a8543020e30cc68f828f186a29342798e51190e045c013801522b5007600080070006002c08384d50b1e347c14781a71aae1e546e6800d14fe115c23b8caf0036238c3c0811d13b9006e0018007002224a454281cd0a4609d444189df21ea3ddc2268196801b001c00580111d3d002e0028001002208bc00587730b4a163c00d400b800e0044005800d003a0f2c00281e3021900760038011001600341e580050006004400e800b06920a1c0f18f6d110614940148369023e044c0c581f3100200dc1a085a10ff6019c138833509760e2a014c003000a2a141a5822e803b00140038001001600441a4822f14fe410461a8a4d186e1b6c61e8e0718663734006871b09b200742a1839b073a13ac2788034803b00040028007045e00341a48a7f2082004c26c8c331a3e114400e80e706d20a3c0f980da803b001400181e3001a0a1c19c816502d609944a3894b05e20e241a28f81064e0b42009c3cb000d00360028003125214b40b880bf06c60d841298121003e336416b400b800e0014001822f00220034091800b0796078c05a82390066001c00280010e3629fc0098c3d1a361f448e982430a5e057461a8a4d186e1ad436d801d098e134c14c829f005607146b0862700521d24753843703d23d7c4d8401d800e00140008a7f002630f470383cb03c6346c3e8852f03b2474c27b815d186e1ad436d8c331b9a027c2a1802908a200ac0cb823f096209547b08a110db23d7a005c0030002001c002800d024608bc53f8013186a29343e8801112520a5c11c871b01aa11b44da89791dc6002c129801c8017001400080030102002c118810f084a3bb2013c0070002000c38d8c35149a30dc35a8a7f05ed00360028001000e000c1178a7f002630d45268c370d6a1b6c61e8e071a361f44008800d02ba13dc8e9852f079641ac0138f6d150a0b9c38d802b0a8601841b4803b005a108c21b83ff1362278c669402d8002001c00284d10e3631545618b1f0aae37f40f7402b8002001c002871b08c6115c7538b8d163e00a42aa85bb0b6200fc2c081ee80531e248d6802e804f001400080070fa208bc53f8013187a346c00684f715d230dc36d815d0f1241ac7038adb1866373426c809f0a86118c22b8ea716d202dc1ae8911074a219c327400d800a000c0038001002224a41178a7f002630d4526800d150a393c0e680fb0072148c38d846d136a26dc4bc894f00fd003600280030002001c0088929045e29fc0098c3d1c0e136401380290102314c003800109b229fc0098c3d1c0e11b42a184f3041230cc6e6809f186a293461b86b51aae347c38d807502161a344da8b8d001a1de407f8981185d00a60028092804f00040028007045e29fc0f1825308da059c1b191d50a8500760e8814a8023001c1ef8007003a00941e98010804b0f94003401f800600142968171033e0b5c01682da803b001c1e9800700020f7c31583e500ed0066073825100761a2a009ccb30001003e00281e302e20502003c031000b000c0028013001e147c003880302e60b6c00c82371e4a06840a080630b820094059401980260f6c0018001000a001c401800f0a3e05cc16d8013075e022400c81230432052c544854700aa02cc21f8027014e081200cc0030002006453d801308e200140038803001e147c0b982db03b21c742c78df2800f000c00780050a3e459400983db0002004c003801d0c560f3c00f401d824600141dd828d224e0992003c003000a003c28f916500260f3c1ed80030002001c00c8a7b0e3a004c238858f103a30d452689b7001e30dc6fa8c331aae347c002851f02e20c7c10e8d6112a6250c3b38ba30d9e2cc418e8bd50296039c434830d023a16fc00e8566800f0004007801914f6004c2c7871d103a30dc35a8c331aae0014044862b000e0f3c76680eb0f7a05c418f86110342087407382cc8033000c00780050e51003e00983d700260f2c001801902460014009852d02e2007c0a583e504c624a424b8057224e003a00fc003000a14b40918005002605c40a5831d01220d8c12e80c28037000c54280948033006c00f84d90032008e0018a850349007e0018001000a006c0b9858f0032200c11b8f25124e007c0098b6307ae0f2c274802a803f006c00c82370195006e00983d7000600042c7871d003e29fc40e8c35149a30dc35a8c3d014a0064009846b0046136426284d1150a0b9c04481471dae26dc3de843723de006a011c001000600642c7871d003e29fc40e8c35149a30dc35a8c3d1bae0294009846b000a2d8c1e584e902e224a409a84970606))) (q (q (ReplayFast.packedGroup 5 0x155c01f803a808b00a41238bbb00830a240818046806b00340148c331b9a027c0218c35149a30dc35a8d1f006a010403980450aa6254c05885b0808b010401a80290d4e11dc1238bbb0512040c022406d80a2012a02bc00d00c600bc6b7806b00d9008e02b82508017002c0114005800a002c135407d801605ba03dc00b02f501e600286c880031f94000400380061e0a003c36b000d01de0018e1880eb002c1994073800646aa038c779000101be0028a4280d702040004069800a002c164406780160ac2032c005052d018e820800080c3002c001892680bf000c005893880bb000c005880280b7000c2964059801605ca02bc00501190156002825280a7002c11e4051801608da026c00503c5012e0018e6c8093002c0ba4047800a25da022c0051ad5010e38d800080831f34000403d800a070201dc005011500e62318006806f115c00340358f8e0002019c4d5000d00c61e28006805f0f4c003402d8b4a0002015c58f000100a626c8006804f150c003402189ee001a00cc00714fe000200bc00114f2001a00ac0011502001a008c3df000d003600380051bce08ba005c00700160f14008800d0472005400b815e801b001c00583d70019005e00383d700150036003800b078a001c0018011001624a400684d7150a073401085231cea1bda006c0030002001c0028015002224a4015800d0e3629fc00b8027102630d45268c370db630f468d8c331b9a00a40f1800b00321b642c08021142600b400d84a109da12c423f82b9062a07645e480ac805b001c000800d14fe16b445686468057000c002852d04561fa41284021800e00140018011002a002c54281cd1cfa008200dc0010006001c352871b14fe2854509895513ba32a41fb8457088500660008007000a003438d8a7f002e009c4098c3d1a3630cc6ab802903c6005400c822b0672038409e801b094213b423f82bd03b2363a00cc0150031009e0008007000a000c008801500161dcc2d28a85039a008629181108037001c0008005000600a400b800d0e3629fc00a800b102600846198c37186a1a8c2e78d571b9a1b6c5268649074e193416685850b0616ac2aa80e7090a03846408c8f1a7e33bc456896500360fc40134029800e000c0028001002224a400680150016238c4418a85039a09d429189df041e07847bb84470dee05c40b3816d01d20a544034017800200543e087d1002d00860028001000e003438d8a7f102630d45268c370d6a1b6c61e8d1b1866373400a80210076161412886490c9e08ac07085ad1c4e1af400d802905ea21844da40298002161467b800c8043001c0008005001a1c6c53f8813187a) (ReplayFast.packedGroup 3 0x41c1458d1f186600740318053001d002602d805f00ba007c03d8054800700bc01880688003002c0008011004a017c024804d0176000c00480788003002c0068051000e00040318d6f00d6311a003c051009205040118064800330cc6e68d1f00d201440068033020e324c00e8071051e012c4718781000e35bc4718c35149a30cc6e68d5700020b3403788bb0035002e017800d00ae30f47038013186e00c402686b51a3630cc6e68d1f186200840288d6f001602d4014809f004e00dc01c8275115600d40278045171a11dc5738caf107e00ec01f8ad100ed00fe014824900823d7201dc0430b0e26042d885b91752)) (q (ReplayFast.packedGroup 2 0x140018007006200240918067007a3652003c007002200140918074801300c400281230295001e002805100f900060028001000e004c0364001805a0002002c02b0001000e3b980018002006400a806100a2005c78b40018002000c004800b00220012005c0010006002402c805d00b60b64121800d0066) (ReplayFast.packedGroup 0 0x6013401280008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  intro h16 h24 h40 h80 h94 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z557,Z3167,Z557,Z557⟩,⟨Z1288,Z3682,Z1288,Z1288⟩,Z1931⟩,⟨⟨Z157,(R u116 Z2660 116),Z157,Z157⟩,⟨Z689,Z3284,Z689,Z689⟩,⟨Z1430,Z3848,Z1430,Z1430⟩,Z2064⟩,⟨⟨Z264,Z2795,Z264,Z264⟩,⟨(R Z934 u81 81),Z3393,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1569,Z2221⟩,⟨⟨Z345,Z3007,Z345,Z345⟩,⟨Z1112,Z3550,Z1112,Z1112⟩,Z1770,Z2340⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z587 u16 16),(R (R Z3209 u94 94) u118 118),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1340 u94 94),Z3724,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z1961⟩,⟨⟨Z182,(R u116 Z2676 116),Z182,Z182⟩,⟨(R (R Z723 u80 80) u94 94),Z3306,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1447,Z3865,Z1447,Z1447⟩,(R u41 Z2085 41)⟩,⟨⟨Z286,Z2818,Z286,Z286⟩,⟨Z980,Z3430,Z980,Z980⟩,Z1593,Z2243⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z3051 u121 121),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1164,Z3581,Z1164,Z1164⟩,(R Z1812 u97 97),Z2366⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2506 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z617 u80 80),Z3245,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u89 Z1371 89),Z3767,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1995⟩,⟨⟨(R u1 Z201 1),(R u113 Z2718 113),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z761,Z3323,Z761,Z761⟩,⟨(R Z1497 u94 94),Z3881,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2143⟩,⟨⟨Z303,(R u24 Z2844 24),Z303,Z303⟩,⟨(R u116 Z1031 116),Z3458,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u24 Z1624 24),Z2270⟩,⟨⟨Z496,(R u116 Z3093 116),Z496,Z496⟩,⟨Z1200,Z3615,Z1200,Z1200⟩,(R u116 Z1854 116),Z2382⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2586 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z648,Z3268,Z648,Z648⟩,⟨Z1406,Z3818,Z1406,Z1406⟩,Z2020⟩,⟨⟨(R u65 Z238 65),Z2748,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z898,Z3342,Z898,Z898⟩,⟨Z1520,Z3909,Z1520,Z1520⟩,(R u41 Z2174 41)⟩,⟨⟨Z323,(R Z2968 u57 57),Z323,Z323⟩,⟨Z1070,Z3506,Z1070,Z1070⟩,Z1730,(R u105 Z2308 105)⟩,⟨⟨Z521,Z3134,Z521,Z521⟩,⟨(R u24 Z1217 24),Z3652,(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R Z1897 u33 33),Z2402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2431,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z565,Z3177,Z565,Z565⟩,⟨(R u25 Z1293 25),Z3688,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1941⟩,⟨⟨Z161,(R u116 Z2664 116),Z161,Z161⟩,⟨(R Z694 u16 16),Z3294,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1434,Z3853,Z1434,Z1434⟩,Z2068⟩,⟨⟨Z268,Z2802,Z268,Z268⟩,⟨Z954,Z3399,Z954,Z954⟩,Z1573,Z2231⟩,⟨⟨Z352,Z3017,Z352,Z352⟩,⟨(R (R Z1142 u88 88) u94 94),Z3557,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z1774,Z2344⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2475,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z591 u16 16),Z3223,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u25 Z1344 25),Z3739,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1973 u118 118)⟩,⟨⟨Z186,(R u116 Z2680 116),Z186,Z186⟩,⟨Z738,Z3310,Z738,Z738⟩,⟨(R u25 Z1458 25),Z3869,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u105 Z2101 105)⟩,⟨⟨Z290,Z2822,Z290,Z290⟩,⟨Z989,Z3436,Z989,Z989⟩,Z1597,Z2257⟩,⟨⟨Z470,Z3065,Z470,Z470⟩,⟨Z1186,Z3589,Z1186,Z1186⟩,Z1820,Z2370⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2522,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z622,Z3253,Z622,Z622⟩,⟨(R u89 Z1381 89),Z3774,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z1999 u40 40)⟩,⟨⟨(R u1 Z211 1),(R u113 Z2725 113),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z766,Z3327,Z766,Z766⟩,⟨Z1508,Z3885,Z1508,Z1508⟩,(R u105 Z2147 105)⟩,⟨⟨Z307,Z2874,Z307,Z307⟩,⟨Z1044,Z3464,Z1044,Z1044⟩,(R (R Z1654 u88 88) u94 94),Z2276⟩,⟨⟨Z500,Z3105,Z500,Z500⟩,⟨(R u24 Z1205 24),Z3619,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1862,Z2387⟩⟩,⟨⟨⟨Z141,(R Z2600 u52 52),Z141,Z141⟩,⟨Z658,Z3272,Z658,Z658⟩,⟨Z1410,Z3824,Z1410,Z1410⟩,Z2025⟩,⟨⟨Z249,Z2752,Z249,Z249⟩,⟨(R Z906 u17 17),Z3361,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1553,Z3915,Z1553,Z1553⟩,(R u41 Z2186 41)⟩,⟨⟨Z330,Z2984,Z330,Z330⟩,⟨Z1077,Z3522,Z1077,Z1077⟩,(R Z1737 u33 33),(R u105 Z2315 105)⟩,⟨⟨Z531,Z3141,Z531,Z531⟩,⟨(R u24 Z1221 24),Z3660,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z1905,Z2412⟩⟩⟩,⟨⟨⟨⟨Z35,Z2435,Z35,Z35⟩,⟨Z573,Z3181,Z573,Z573⟩,⟨(R u25 Z1298 25),Z3703,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1946 u40 40)⟩,⟨⟨Z174,(R u116 Z2668 116),Z174,Z174⟩,⟨Z702,Z3298,Z702,Z702⟩,⟨Z1438,Z3857,Z1438,Z1438⟩,Z2072⟩,⟨⟨Z275,Z2806,Z275,Z275⟩,⟨(R Z959 u17 17),Z3417,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1582,Z2235⟩,⟨⟨(R u24 Z365 24),Z3030,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z3564,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R Z1789 u33 33),Z2348⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2484 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z599,Z3228,Z599,Z599⟩,⟨(R u25 Z1354 25),Z3758,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1977⟩,⟨⟨Z190,(R u49 Z2687 49),Z190,Z190⟩,⟨Z742,Z3315,Z742,Z742⟩,⟨(R u25 Z1466 25),Z3873,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2117⟩,⟨⟨Z294,Z2829,Z294,Z294⟩,⟨Z1017,Z3446,Z1017,Z1017⟩,Z1602,Z2261⟩,⟨⟨Z475,Z3075,Z475,Z475⟩,⟨Z1190,Z3598,Z1190,Z1190⟩,(R (R Z1839 u40 40) u52 52),Z2374⟩⟩,⟨⟨⟨Z113,(R Z2548 u52 52),Z113,Z113⟩,⟨Z632,Z3260,Z632,Z632⟩,⟨Z1394,Z3787,Z1394,Z1394⟩,Z2009⟩,⟨⟨(R u65 Z221 65),Z2737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z770,Z3333,Z770,Z770⟩,⟨Z1512,Z3897,Z1512,Z1512⟩,(R u105 Z2151 105)⟩,⟨⟨Z314,Z2957,Z314,Z314⟩,⟨Z1052,Z3491,Z1052,Z1052⟩,Z1712,(R u41 Z2287 41)⟩,⟨⟨Z504,Z3115,Z504,Z504⟩,⟨(R u24 Z1209 24),Z3635,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1874,Z2391⟩⟩,⟨⟨⟨Z149,(R u116 (R u113 Z2605 113) 116),Z149,Z149⟩,⟨(R Z669 u73 73),Z3276,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1414,Z3829,Z1414,Z1414⟩,Z2029⟩,⟨⟨Z256,Z2757,Z256,Z256⟩,⟨Z921,Z3372,Z921,Z921⟩,Z1558,(R u105 Z2199 105)⟩,⟨⟨Z334,Z2991,Z334,Z334⟩,⟨Z1084,Z3536,Z1084,Z1084⟩,Z1752,Z2326⟩,⟨⟨(R Z538 u9 9),(R Z3154 u121 121),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u25 Z1256 25),Z3670,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1913,Z2416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z2459 u16 16) u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z580,(R Z3205 u118 118),Z580,Z580⟩,⟨(R u89 Z1318 89),Z3710,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1950 u40 40)⟩,⟨⟨Z178,(R u116 Z2672 116),Z178,Z178⟩,⟨(R (R Z718 u80 80) u94 94),Z3302,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1443,Z3861,Z1443,Z1443⟩,Z2076⟩,⟨⟨Z282,Z2813,Z282,Z282⟩,⟨Z968,Z3424,Z968,Z968⟩,Z1586,Z2239⟩,⟨⟨Z386,Z3043,Z386,Z386⟩,⟨(R u24 Z1155 24),Z3575,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z1798,Z2359⟩⟩,⟨⟨⟨Z87,(R u49 Z2490 49),Z87,Z87⟩,⟨(R Z613 u80 80),Z3233,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1366,Z3762,Z1366,Z1366⟩,Z1991⟩,⟨⟨Z194,(R u49 Z2694 49),Z194,Z194⟩,⟨(R Z747 u16 16),Z3319,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u89 Z1486 89),Z3877,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u41 Z2123 41)⟩,⟨⟨Z298,Z2833,Z298,Z298⟩,⟨(R u116 Z1024 116),Z3452,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u24 Z1608 24),Z2266⟩,⟨⟨(R Z480 u9 9),(R u116 Z3080 116),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1196 u88 88),Z3608,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R Z1843 u40 40) u52 52),Z2378⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2556 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z643 u9 9),Z3264,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1402,Z3803,Z1402,Z1402⟩,Z2016⟩,⟨⟨(R u65 Z231 65),Z2744,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z774 u80 80),Z3338,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1516,Z3903,Z1516,Z1516⟩,Z2170⟩,⟨⟨Z318,Z2961,Z318,Z318⟩,⟨(R Z1064 u17 17),Z3498,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1726,(R u41 Z2295 41)⟩,⟨⟨Z512,(R Z3126 u57 57),Z512,Z512⟩,⟨(R u24 Z1213 24),Z3644,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1881,Z2398⟩⟩,⟨⟨⟨Z153,(R u113 Z2615 113),Z153,Z153⟩,⟨Z677,Z3280,Z677,Z677⟩,⟨Z1425,Z3842,Z1425,Z1425⟩,Z2060⟩,⟨⟨Z260,Z2791,Z260,Z260⟩,⟨Z927,Z3385,Z927,Z927⟩,Z1562,(R u105 Z2209 105)⟩,⟨⟨Z341,Z2999,Z341,Z341⟩,⟨Z1103,Z3545,Z1103,Z1103⟩,(R Z1761 u97 97),Z2333⟩,⟨⟨Z547,Z3163,Z547,Z547⟩,⟨(R u89 Z1272 89),Z3675,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1923 u97 97),Z2423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z561 u73 73),Z3168,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u25 Z1289 25),Z3683,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1932⟩,⟨⟨Z158,(R u116 Z2661 116),Z158,Z158⟩,⟨Z690,Z3291,Z690,Z690⟩,⟨Z1431,Z3849,Z1431,Z1431⟩,Z2065⟩,⟨⟨Z265,Z2796,Z265,Z265⟩,⟨Z936,Z3394,Z936,Z936⟩,Z1570,Z2223⟩,⟨⟨Z346,Z3008,Z346,Z346⟩,⟨Z1114,Z3551,Z1114,Z1114⟩,Z1771,Z2341⟩⟩,⟨⟨⟨Z61,Z2467,Z61,Z61⟩,⟨(R Z588 u16 16),(R (R Z3210 u94 94) u118 118),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1341,Z3733,Z1341,Z1341⟩,Z1965⟩,⟨⟨Z183,(R u116 Z2677 116),Z183,Z183⟩,⟨Z724,Z3307,Z724,Z724⟩,⟨(R u25 Z1452 25),Z3866,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u41 Z2086 41)⟩,⟨⟨Z287,Z2819,Z287,Z287⟩,⟨Z981,Z3432,Z981,Z981⟩,Z1594,Z2254⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3052,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1167,Z3582,Z1167,Z1167⟩,(R Z1815 u97 97),Z2367⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2507 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z618,Z3247,Z618,Z618⟩,⟨(R u89 Z1378 89),Z3769,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1996⟩,⟨⟨(R u1 Z205 1),(R u113 Z2719 113),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z762,Z3324,Z762,Z762⟩,⟨Z1502,Z3882,Z1502,Z1502⟩,(R u105 Z2144 105)⟩,⟨⟨Z304,(R (R Z2861 u40 40) u52 52),Z304,Z304⟩,⟨(R u116 Z1035 116),Z3460,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z1629 u16 16),Z2271⟩,⟨⟨Z497,Z3094,Z497,Z497⟩,⟨(R u24 Z1202 24),Z3616,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u116 Z1858 116),Z2384⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2587 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z652,Z3269,Z652,Z652⟩,⟨Z1407,Z3820,Z1407,Z1407⟩,Z2022⟩,⟨⟨(R u65 Z239 65),Z2749,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z902,Z3349,Z902,Z902⟩,⟨Z1521,Z3910,Z1521,Z1521⟩,(R u41 Z2183 41)⟩,⟨⟨Z326,(R Z2970 u57 57),Z326,Z326⟩,⟨Z1071,Z3515,Z1071,Z1071⟩,Z1731,(R u105 Z2309 105)⟩,⟨⟨Z522,Z3135,Z522,Z522⟩,⟨(R u24 Z1218 24),Z3653,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z1899,Z2405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z567,Z3178,Z567,Z567⟩,⟨(R u25 Z1294 25),Z3697,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1943⟩,⟨⟨Z162,(R u116 Z2665 116),Z162,Z162⟩,⟨(R Z695 u16 16),Z3295,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1435,Z3854,Z1435,Z1435⟩,Z2069⟩,⟨⟨Z269,Z2803,Z269,Z269⟩,⟨Z956,Z3412,Z956,Z956⟩,Z1575,Z2232⟩,⟨⟨Z353,Z3018,Z353,Z353⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z3559,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,Z1775,Z2345⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2478,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z593,Z3224,Z593,Z593⟩,⟨(R u25 Z1345 25),Z3741,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1974 u118 118)⟩,⟨⟨Z187,Z2681,Z187,Z187⟩,⟨Z739,Z3311,Z739,Z739⟩,⟨(R u25 Z1459 25),Z3870,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u105 Z2102 105)⟩,⟨⟨Z291,Z2823,Z291,Z291⟩,⟨(R u24 Z995 24),Z3437,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1598,Z2258⟩,⟨⟨Z471,Z3068,Z471,Z471⟩,⟨Z1187,Z3591,Z1187,Z1187⟩,Z1822,Z2371⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2527 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z626,Z3257,Z626,Z626⟩,⟨(R u89 Z1382 89),Z3776,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z2000 u40 40)⟩,⟨⟨(R u1 Z212 1),(R u113 Z2726 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z767,Z3328,Z767,Z767⟩,⟨Z1509,Z3886,Z1509,Z1509⟩,(R u105 Z2148 105)⟩,⟨⟨Z308,(R u116 Z2883 116),Z308,Z308⟩,⟨Z1045,Z3465,Z1045,Z1045⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R u41 Z2281 41)⟩,⟨⟨Z501,Z3107,Z501,Z501⟩,⟨(R u24 Z1206 24),Z3620,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z1866,Z2388⟩⟩,⟨⟨⟨Z146,(R u116 (R u113 Z2602 113) 116),Z146,Z146⟩,⟨Z660,Z3273,Z660,Z660⟩,⟨Z1411,Z3826,Z1411,Z1411⟩,Z2026⟩,⟨⟨Z250,Z2753,Z250,Z250⟩,⟨(R Z907 u17 17),Z3363,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1555,Z3916,Z1555,Z1555⟩,Z2195⟩,⟨⟨Z331,Z2985,Z331,Z331⟩,⟨Z1078,Z3524,Z1078,Z1078⟩,Z1749,(R u105 Z2319 105)⟩,⟨⟨Z532,Z3146,Z532,Z532⟩,⟨(R u24 Z1222 24),Z3665,(R u24 Z1222 24),(R u24 Z1222 24)⟩,Z1907,Z2413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2456 u40 40),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z574,Z3182,Z574,Z574⟩,⟨Z1314,Z3704,Z1314,Z1314⟩,(R Z1947 u40 40)⟩,⟨⟨Z175,(R u116 Z2669 116),Z175,Z175⟩,⟨Z704,Z3299,Z704,Z704⟩,⟨Z1439,Z3858,Z1439,Z1439⟩,Z2073⟩,⟨⟨Z276,Z2807,Z276,Z276⟩,⟨(R Z960 u17 17),Z3418,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1583,Z2236⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3031,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1148,Z3566,Z1148,Z1148⟩,(R Z1791 u33 33),Z2349⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2485 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z600,Z3229,Z600,Z600⟩,⟨(R u25 Z1355 25),Z3759,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1988⟩,⟨⟨Z191,(R u49 Z2688 49),Z191,Z191⟩,⟨Z743,Z3316,Z743,Z743⟩,⟨Z1471,Z3874,Z1471,Z1471⟩,(R u41 Z2119 41)⟩,⟨⟨Z295,Z2830,Z295,Z295⟩,⟨Z1018,Z3447,Z1018,Z1018⟩,Z1605,Z2262⟩,⟨⟨Z476,(R Z3076 u52 52),Z476,Z476⟩,⟨Z1191,Z3601,Z1191,Z1191⟩,(R Z1840 u40 40),Z2375⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u116 (R u113 Z2550 113) 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z633,Z3261,Z633,Z633⟩,⟨Z1399,Z3789,Z1399,Z1399⟩,Z2011⟩,⟨⟨(R u65 Z225 65),Z2738,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z771 u80 80),Z3334,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1513,Z3898,Z1513,Z1513⟩,(R u105 Z2152 105)⟩,⟨⟨Z315,Z2958,Z315,Z315⟩,⟨Z1056,Z3493,Z1056,Z1056⟩,Z1723,(R u41 Z2289 41)⟩,⟨⟨(R Z507 u73 73),Z3119,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u24 Z1210 24),Z3637,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1875,Z2392⟩⟩,⟨⟨⟨Z150,(R u113 Z2612 113),Z150,Z150⟩,⟨(R Z670 u73 73),Z3277,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1415,Z3830,Z1415,Z1415⟩,Z2057⟩,⟨⟨Z257,Z2787,Z257,Z257⟩,⟨Z922,Z3373,Z922,Z922⟩,Z1559,(R u105 Z2200 105)⟩,⟨⟨Z335,(R Z2994 u121 121),Z335,Z335⟩,⟨(R Z1093 u81 81),Z3540,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1753,Z2329⟩,⟨⟨Z543,(R Z3156 u121 121),Z543,Z543⟩,⟨(R u25 Z1257 25),Z3671,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1919 u97 97),Z2417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z2460 u16 16) u40 40),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z581,(R (R Z3206 u94 94) u118 118),Z581,Z581⟩,⟨(R u89 Z1322 89),Z3712,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1955⟩,⟨⟨Z179,(R u116 Z2673 116),Z179,Z179⟩,⟨(R Z719 u80 80),Z3303,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1444,Z3862,Z1444,Z1444⟩,Z2077⟩,⟨⟨Z283,Z2815,Z283,Z283⟩,⟨Z969,Z3425,Z969,Z969⟩,Z1587,Z2240⟩,⟨⟨Z392,(R Z3046 u121 121),Z392,Z392⟩,⟨(R u24 Z1156 24),Z3577,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1800,Z2363⟩⟩,⟨⟨⟨Z88,(R u49 Z2491 49),Z88,Z88⟩,⟨(R Z614 u80 80),Z3234,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u89 Z1368 89),Z3763,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1992⟩,⟨⟨(R u1 Z195 1),(R u49 Z2698 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z748 u16 16),Z3320,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u89 Z1490 89),Z3878,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u41 Z2125 41)⟩,⟨⟨Z299,Z2834,Z299,Z299⟩,⟨(R u116 Z1025 116),Z3454,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u24 Z1611 24),Z2267⟩,⟨⟨(R Z482 u9 9),Z3082,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1197 u88 88),Z3610,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R Z1844 u40 40) u52 52),Z2379⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2557 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z644 u9 9),Z3265,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1403,Z3806,Z1403,Z1403⟩,Z2017⟩,⟨⟨(R u65 Z232 65),Z2745,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z775 u80 80),Z3339,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1517,Z3904,Z1517,Z1517⟩,(R u41 Z2171 41)⟩,⟨⟨Z319,Z2962,Z319,Z319⟩,⟨(R Z1065 u17 17),Z3500,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1727,Z2300⟩,⟨⟨Z517,(R Z3130 u57 57),Z517,Z517⟩,⟨(R u24 Z1214 24),Z3647,(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z1886,Z2399⟩⟩,⟨⟨⟨Z154,(R u113 Z2616 113),Z154,Z154⟩,⟨Z679,Z3281,Z679,Z679⟩,⟨Z1426,Z3843,Z1426,Z1426⟩,Z2061⟩,⟨⟨Z261,Z2792,Z261,Z261⟩,⟨Z928,Z3388,Z928,Z928⟩,Z1563,(R u105 Z2210 105)⟩,⟨⟨Z342,Z3004,Z342,Z342⟩,⟨(R u24 Z1109 24),Z3546,(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R Z1762 u97 97),Z2337⟩,⟨⟨Z548,Z3164,Z548,Z548⟩,⟨(R u89 Z1273 89),Z3677,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1924,Z2424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2429,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z562 u73 73),Z3175,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u25 Z1291 25),Z3684,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1933⟩,⟨⟨Z159,(R u116 Z2662 116),Z159,Z159⟩,⟨(R Z692 u16 16),Z3292,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1432,Z3850,Z1432,Z1432⟩,Z2066⟩,⟨⟨Z266,Z2797,Z266,Z266⟩,⟨Z941,Z3395,Z941,Z941⟩,Z1571,Z2228⟩,⟨⟨Z347,Z3009,Z347,Z347⟩,⟨Z1120,Z3553,Z1120,Z1120⟩,Z1772,Z2342⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z589,Z3211,Z589,Z589⟩,⟨(R u25 Z1342 25),Z3735,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1968⟩,⟨⟨Z184,(R u116 Z2678 116),Z184,Z184⟩,⟨Z735,Z3308,Z735,Z735⟩,⟨(R u25 Z1453 25),Z3867,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R u41 Z2090 41)⟩,⟨⟨Z288,Z2820,Z288,Z288⟩,⟨(R Z986 u81 81),Z3433,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1595,Z2255⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3056,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1174,Z3585,Z1174,Z1174⟩,(R Z1817 u97 97),Z2368⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2511 113),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z620,Z3250,Z620,Z620⟩,⟨(R u89 Z1379 89),Z3771,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1997⟩,⟨⟨(R u1 Z206 1),(R u113 Z2720 113),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z764,Z3325,Z764,Z764⟩,⟨Z1503,Z3883,Z1503,Z1503⟩,(R u105 Z2145 105)⟩,⟨⟨Z305,(R u116 Z2871 116),Z305,Z305⟩,⟨(R Z1036 u88 88),Z3462,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1639,Z2272⟩,⟨⟨Z498,(R u116 Z3095 116),Z498,Z498⟩,⟨(R u24 Z1203 24),Z3617,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u116 Z1860 116),Z2385⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2589 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z653,Z3270,Z653,Z653⟩,⟨Z1408,Z3821,Z1408,Z1408⟩,Z2023⟩,⟨⟨Z244,Z2750,Z244,Z244⟩,⟨(R Z904 u17 17),Z3351,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1522,Z3911,Z1522,Z1522⟩,(R u41 Z2184 41)⟩,⟨⟨Z328,(R Z2971 u57 57),Z328,Z328⟩,⟨Z1072,Z3517,Z1072,Z1072⟩,Z1732,(R u105 Z2313 105)⟩,⟨⟨Z529,Z3139,Z529,Z529⟩,⟨(R u24 Z1219 24),Z3654,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z1900,Z2410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2433,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z568,Z3179,Z568,Z568⟩,⟨(R u25 Z1295 25),Z3699,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1944⟩,⟨⟨Z172,(R u116 Z2666 116),Z172,Z172⟩,⟨Z696,Z3296,Z696,Z696⟩,⟨Z1436,Z3855,Z1436,Z1436⟩,Z2070⟩,⟨⟨Z270,Z2804,Z270,Z270⟩,⟨(R Z957 u17 17),Z3413,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1579,Z2233⟩,⟨⟨(R u24 Z356 24),(R Z3023 u57 57),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1144 u88 88) u118 118),Z3560,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1782,Z2346⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2482,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z594,Z3226,Z594,Z594⟩,⟨(R u25 Z1352 25),Z3752,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1975 u118 118)⟩,⟨⟨Z188,(R u49 Z2682 49),Z188,Z188⟩,⟨Z740,Z3312,Z740,Z740⟩,⟨(R u25 Z1460 25),Z3871,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R u105 Z2106 105)⟩,⟨⟨Z292,Z2827,Z292,Z292⟩,⟨(R u24 Z1006 24),Z3439,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1599,Z2259⟩,⟨⟨Z472,(R Z3073 u52 52),Z472,Z472⟩,⟨Z1188,Z3595,Z1188,Z1188⟩,Z1827,Z2372⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2530 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z627,Z3258,Z627,Z627⟩,⟨(R u89 Z1383 89),Z3778,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2001 u40 40)⟩,⟨⟨(R u1 Z213 1),(R Z2731 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z768,Z3330,Z768,Z768⟩,⟨Z1510,Z3893,Z1510,Z1510⟩,(R u105 Z2149 105)⟩,⟨⟨Z309,(R (R Z2890 u88 88) u118 118),Z309,Z309⟩,⟨Z1050,Z3467,Z1050,Z1050⟩,(R (R Z1657 u80 80) u88 88),(R u41 Z2282 41)⟩,⟨⟨Z502,Z3108,Z502,Z502⟩,⟨(R u24 Z1207 24),Z3632,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1871,Z2389⟩⟩,⟨⟨⟨Z147,(R u116 (R u113 Z2603 113) 116),Z147,Z147⟩,⟨(R Z666 u73 73),Z3274,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1412,Z3827,Z1412,Z1412⟩,Z2027⟩,⟨⟨Z251,Z2754,Z251,Z251⟩,⟨(R Z908 u17 17),Z3366,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1556,(R u105 Z2197 105)⟩,⟨⟨Z332,Z2986,Z332,Z332⟩,⟨Z1082,Z3525,Z1082,Z1082⟩,Z1750,(R u105 Z2320 105)⟩,⟨⟨(R Z533 u9 9),Z3147,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u24 Z1223 24),Z3666,(R u24 Z1223 24),(R u24 Z1223 24)⟩,Z1911,Z2414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z2457 u16 16) u40 40),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z575,Z3184,Z575,Z575⟩,⟨(R u89 Z1316 89),Z3706,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1948 u40 40)⟩,⟨⟨Z176,(R u116 Z2670 116),Z176,Z176⟩,⟨Z706,Z3300,Z706,Z706⟩,⟨Z1440,Z3859,Z1440,Z1440⟩,Z2074⟩,⟨⟨Z277,Z2809,Z277,Z277⟩,⟨(R Z962 u17 17),Z3420,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1584,Z2237⟩,⟨⟨Z380,Z3032,Z380,Z380⟩,⟨(R u24 Z1152 24),Z3569,(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z1796,Z2357⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2486 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z601,Z3231,Z601,Z601⟩,⟨(R u25 Z1356 25),Z3760,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z1989⟩,⟨⟨Z192,(R u49 Z2692 49),Z192,Z192⟩,⟨(R Z745 u16 16),Z3317,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u89 Z1484 89),Z3875,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u41 Z2121 41)⟩,⟨⟨Z296,Z2831,Z296,Z296⟩,⟨(R u116 Z1019 116),Z3449,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1606,Z2264⟩,⟨⟨Z477,(R Z3077 u52 52),Z477,Z477⟩,⟨Z1194,Z3602,Z1194,Z1194⟩,(R (R Z1841 u40 40) u52 52),Z2376⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u116 (R u113 Z2551 113) 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z634,Z3262,Z634,Z634⟩,⟨Z1400,Z3792,Z1400,Z1400⟩,Z2012⟩,⟨⟨(R u65 Z226 65),Z2742,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z772 u80 80),Z3335,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1514,Z3901,Z1514,Z1514⟩,(R u105 Z2153 105)⟩,⟨⟨Z316,Z2959,Z316,Z316⟩,⟨Z1057,Z3495,Z1057,Z1057⟩,Z1724,(R u41 Z2293 41)⟩,⟨⟨(R Z509 u73 73),Z3120,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u24 Z1211 24),Z3639,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1879,Z2396⟩⟩,⟨⟨⟨Z151,(R u113 Z2613 113),Z151,Z151⟩,⟨Z671,Z3278,Z671,Z671⟩,⟨Z1416,Z3831,Z1416,Z1416⟩,Z2058⟩,⟨⟨Z258,Z2789,Z258,Z258⟩,⟨Z923,Z3375,Z923,Z923⟩,Z1560,(R u105 Z2207 105)⟩,⟨⟨Z336,(R Z2996 u121 121),Z336,Z336⟩,⟨(R Z1094 u81 81),Z3542,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1755,Z2331⟩,⟨⟨Z544,(R Z3157 u121 121),Z544,Z544⟩,⟨(R u25 Z1261 25),Z3672,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1920 u97 97),Z2418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z2461 u16 16) u40 40),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z585,(R Z3207 u94 94),Z585,Z585⟩,⟨(R u89 Z1323 89),Z3716,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1957⟩,⟨⟨Z180,(R u116 Z2674 116),Z180,Z180⟩,⟨(R (R Z720 u80 80) u94 94),Z3304,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1445,Z3863,Z1445,Z1445⟩,Z2078⟩,⟨⟨Z284,Z2816,Z284,Z284⟩,⟨Z971,Z3427,Z971,Z971⟩,Z1588,Z2241⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3047 u121 121),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1157 24),Z3578,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1809,Z2364⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2495 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z615,Z3235,Z615,Z615⟩,⟨(R u89 Z1369 89),Z3764,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1993⟩,⟨⟨(R u1 Z199 1),(R u49 Z2700 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z749 u16 16),Z3321,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u89 Z1491 89),Z3879,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u41 Z2126 41)⟩,⟨⟨Z300,Z2839,Z300,Z300⟩,⟨Z1029,Z3455,Z1029,Z1029⟩,Z1613,Z2268⟩,⟨⟨(R Z483 u9 9),(R u116 Z3086 116),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1198 u88 88),Z3613,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u116 Z1852 116),Z2380⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2558 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z646,Z3266,Z646,Z646⟩,⟨Z1404,Z3808,Z1404,Z1404⟩,Z2018⟩,⟨⟨(R u65 Z233 65),Z2746,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z776,Z3340,Z776,Z776⟩,⟨Z1518,Z3907,Z1518,Z1518⟩,(R u41 Z2172 41)⟩,⟨⟨Z320,Z2963,Z320,Z320⟩,⟨(R Z1067 u17 17),Z3503,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1728,(R u105 Z2303 105)⟩,⟨⟨Z518,(R Z3131 u57 57),Z518,Z518⟩,⟨(R u24 Z1215 24),Z3649,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z1891,Z2400⟩⟩,⟨⟨⟨Z155,(R u113 Z2617 113),Z155,Z155⟩,⟨Z681,Z3282,Z681,Z681⟩,⟨Z1427,Z3845,Z1427,Z1427⟩,Z2062⟩,⟨⟨Z262,Z2793,Z262,Z262⟩,⟨(R Z932 u81 81),Z3390,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1567,(R u105 Z2211 105)⟩,⟨⟨Z343,Z3005,Z343,Z343⟩,⟨(R u24 Z1110 24),Z3547,(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R Z1763 u97 97),Z2338⟩,⟨⟨Z555,Z3165,Z555,Z555⟩,⟨(R u89 Z1277 89),Z3679,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1929,Z2425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2430,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z564 u73 73),Z3176,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1292 25),Z3686,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1934⟩,⟨⟨Z160,(R u116 Z2663 116),Z160,Z160⟩,⟨(R Z693 u16 16),Z3293,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1433,Z3852,Z1433,Z1433⟩,Z2067⟩,⟨⟨Z267,Z2801,Z267,Z267⟩,⟨Z943,Z3397,Z943,Z943⟩,Z1572,Z2229⟩,⟨⟨Z348,Z3016,Z348,Z348⟩,⟨Z1127,Z3555,Z1127,Z1127⟩,Z1773,Z2343⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2473,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z590 u16 16),Z3222,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u25 Z1343 25),Z3738,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R Z1971 u118 118)⟩,⟨⟨Z185,(R u116 Z2679 116),Z185,Z185⟩,⟨Z736,Z3309,Z736,Z736⟩,⟨(R u25 Z1454 25),Z3868,(R u25 Z1454 25),(R u25 Z1454 25)⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z289,Z2821,Z289,Z289⟩,⟨(R Z988 u81 81),Z3434,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1596,Z2256⟩,⟨⟨Z459,Z3062,Z459,Z459⟩,⟨Z1185,Z3587,Z1185,Z1185⟩,Z1818,Z2369⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z621,Z3251,Z621,Z621⟩,⟨(R u89 Z1380 89),Z3773,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z207 1),(R u113 Z2724 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z765,Z3326,Z765,Z765⟩,⟨Z1504,Z3884,Z1504,Z1504⟩,(R u105 Z2146 105)⟩,⟨⟨Z306,(R u116 Z2872 116),Z306,Z306⟩,⟨Z1042,Z3463,Z1042,Z1042⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),Z2273⟩,⟨⟨Z499,Z3101,Z499,Z499⟩,⟨(R u24 Z1204 24),Z3618,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u116 Z1861 116),Z2386⟩⟩,⟨⟨⟨Z139,(R u49 Z2591 49),Z139,Z139⟩,⟨Z654,Z3271,Z654,Z654⟩,⟨Z1409,Z3823,Z1409,Z1409⟩,Z2024⟩,⟨⟨Z247,Z2751,Z247,Z247⟩,⟨(R Z905 u17 17),Z3357,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1525,Z3914,Z1525,Z1525⟩,(R u41 Z2185 41)⟩,⟨⟨Z329,Z2983,Z329,Z329⟩,⟨Z1076,Z3521,Z1076,Z1076⟩,(R Z1736 u33 33),(R u105 Z2314 105)⟩,⟨⟨Z530,Z3140,Z530,Z530⟩,⟨(R u24 Z1220 24),Z3656,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z1901,Z2411⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2434,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z569,Z3180,Z569,Z569⟩,⟨(R u25 Z1296 25),Z3701,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1945 u40 40)⟩,⟨⟨Z173,(R u116 Z2667 116),Z173,Z173⟩,⟨(R Z697 u16 16),Z3297,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1437,Z3856,Z1437,Z1437⟩,Z2071⟩,⟨⟨Z272,Z2805,Z272,Z272⟩,⟨(R Z958 u17 17),Z3415,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1581,Z2234⟩,⟨⟨(R u24 Z359 24),(R Z3025 u57 57),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z3561,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,Z1784,Z2347⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2483 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z595,Z3227,Z595,Z595⟩,⟨(R u25 Z1353 25),Z3756,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R Z1976 u118 118)⟩,⟨⟨Z189,(R u49 Z2686 49),Z189,Z189⟩,⟨Z741,Z3313,Z741,Z741⟩,⟨(R u25 Z1464 25),Z3872,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z293,Z2828,Z293,Z293⟩,⟨(R Z1013 u52 52),Z3445,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1601,Z2260⟩,⟨⟨Z474,(R Z3074 u52 52),Z474,Z474⟩,⟨Z1189,Z3596,Z1189,Z1189⟩,Z1833,Z2373⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2532 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z628,Z3259,Z628,Z628⟩,⟨Z1392,Z3784,Z1392,Z1392⟩,(R Z2002 u40 40)⟩,⟨⟨Z218,Z2736,Z218,Z218⟩,⟨Z769,Z3331,Z769,Z769⟩,⟨Z1511,Z3896,Z1511,Z1511⟩,(R u105 Z2150 105)⟩,⟨⟨Z310,Z2946,Z310,Z310⟩,⟨Z1051,Z3488,Z1051,Z1051⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R u41 Z2283 41)⟩,⟨⟨Z503,Z3109,Z503,Z503⟩,⟨(R u24 Z1208 24),Z3633,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1873,Z2390⟩⟩,⟨⟨⟨Z148,(R u116 (R u113 Z2604 113) 116),Z148,Z148⟩,⟨(R Z667 u73 73),Z3275,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1413,Z3828,Z1413,Z1413⟩,Z2028⟩,⟨⟨Z255,Z2756,Z255,Z255⟩,⟨Z920,Z3370,Z920,Z920⟩,Z1557,(R u105 Z2198 105)⟩,⟨⟨Z333,Z2990,Z333,Z333⟩,⟨Z1083,Z3528,Z1083,Z1083⟩,Z1751,(R u105 Z2321 105)⟩,⟨⟨(R Z536 u9 9),(R Z3152 u121 121),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u24 Z1224 24),Z3668,(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z1912,Z2415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2458 u16 16),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z579,Z3190,Z579,Z579⟩,⟨(R u89 Z1317 89),Z3708,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1949⟩,⟨⟨Z177,(R u116 Z2671 116),Z177,Z177⟩,⟨Z715,Z3301,Z715,Z715⟩,⟨Z1442,Z3860,Z1442,Z1442⟩,Z2075⟩,⟨⟨Z281,Z2810,Z281,Z281⟩,⟨Z967,Z3422,Z967,Z967⟩,Z1585,Z2238⟩,⟨⟨Z383,Z3035,Z383,Z383⟩,⟨(R u24 Z1153 24),Z3570,(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z1797,Z2358⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2487 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z612 u80 80),Z3232,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u25 Z1357 25),Z3761,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1990⟩,⟨⟨Z193,(R u49 Z2693 49),Z193,Z193⟩,⟨(R Z746 u16 16),Z3318,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u89 Z1485 89),Z3876,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u41 Z2122 41)⟩,⟨⟨Z297,Z2832,Z297,Z297⟩,⟨Z1023,Z3451,Z1023,Z1023⟩,Z1607,Z2265⟩,⟨⟨Z478,(R Z3078 u52 52),Z478,Z478⟩,⟨(R Z1195 u88 88),Z3603,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z1842 u52 52),Z2377⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u116 (R u113 Z2552 113) 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z638,Z3263,Z638,Z638⟩,⟨Z1401,Z3801,Z1401,Z1401⟩,Z2015⟩,⟨⟨(R u65 Z227 65),Z2743,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z773 u80 80),Z3337,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1515,Z3902,Z1515,Z1515⟩,Z2169⟩,⟨⟨Z317,Z2960,Z317,Z317⟩,⟨(R Z1063 u17 17),Z3496,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1725,(R u41 Z2294 41)⟩,⟨⟨(R Z510 u73 73),Z3121,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u24 Z1212 24),Z3641,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z1880,Z2397⟩⟩,⟨⟨⟨Z152,(R u113 Z2614 113),Z152,Z152⟩,⟨Z676,Z3279,Z676,Z676⟩,⟨Z1418,Z3832,Z1418,Z1418⟩,Z2059⟩,⟨⟨Z259,Z2790,Z259,Z259⟩,⟨Z926,Z3384,Z926,Z926⟩,Z1561,(R u105 Z2208 105)⟩,⟨⟨Z340,(R Z2997 u121 121),Z340,Z340⟩,⟨Z1095,Z3543,Z1095,Z1095⟩,(R Z1759 u97 97),Z2332⟩,⟨⟨Z545,Z3158,Z545,Z545⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3674,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1922 u97 97),Z2422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z586 u16 16),(R (R Z3208 u94 94) u118 118),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u89 Z1324 89),Z3719,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1959⟩,⟨⟨Z181,(R u116 Z2675 116),Z181,Z181⟩,⟨(R (R Z721 u80 80) u94 94),Z3305,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1446,Z3864,Z1446,Z1446⟩,Z2082⟩,⟨⟨Z285,Z2817,Z285,Z285⟩,⟨Z979,Z3428,Z979,Z979⟩,Z1589,Z2242⟩,⟨⟨(R Z402 u88 88),(R Z3049 u121 121),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1158 24),Z3579,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1810,Z2365⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z616 u80 80),Z3236,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u89 Z1370 89),Z3765,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1994⟩,⟨⟨(R u1 Z200 1),Z2705,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z750,Z3322,Z750,Z750⟩,⟨(R u89 Z1492 89),Z3880,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u41 Z2127 41)⟩,⟨⟨Z302,Z2840,Z302,Z302⟩,⟨(R u116 Z1030 116),Z3456,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u24 Z1617 24),Z2269⟩,⟨⟨(R Z484 u9 9),(R u116 Z3092 116),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1199 u88 88),Z3614,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1853,Z2381⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z647,Z3267,Z647,Z647⟩,⟨Z1405,Z3813,Z1405,Z1405⟩,Z2019⟩,⟨⟨(R u65 Z237 65),Z2747,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z883,Z3341,Z883,Z883⟩,⟨Z1519,Z3908,Z1519,Z1519⟩,(R u41 Z2173 41)⟩,⟨⟨Z321,Z2965,Z321,Z321⟩,⟨(R Z1068 u17 17),Z3505,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1729,(R u105 Z2307 105)⟩,⟨⟨Z519,Z3133,Z519,Z519⟩,⟨(R u24 Z1216 24),Z3651,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R Z1896 u33 33),Z2401⟩⟩,⟨⟨⟨Z156,(R u116 Z2659 116),Z156,Z156⟩,⟨Z688,Z3283,Z688,Z688⟩,⟨Z1428,Z3847,Z1428,Z1428⟩,Z2063⟩,⟨⟨Z263,Z2794,Z263,Z263⟩,⟨(R Z933 u81 81),Z3392,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1568,(R u105 Z2212 105)⟩,⟨⟨Z344,Z3006,Z344,Z344⟩,⟨(R u24 Z1111 24),Z3548,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1765,Z2339⟩,⟨⟨Z556,Z3166,Z556,Z556⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3680,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1930,Z2426⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
