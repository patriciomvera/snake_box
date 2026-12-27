import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s700049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775440087) (lf 57349) (lf 57349)) (node (lf 32437539397643) (lf 3490145) (lf 32437539397643) (lf 32437539397643)) (lf 7986405415) (lf 7986733143)) (node (node (lf 40134926082057) (lf 69826438225983) (lf 40134926082057) (lf 40134926082057)) (node (lf 123705863954589) (lf 1294366) (lf 123705863954589) (lf 123705863954589)) (lf 12550758555) (lf 139103053717661)) (node (node (lf 112709673787531) (lf 3490059) (lf 112709673787531) (lf 112709673787531)) (lf 57727112241161) (lf 175926223028280) (lf 7986815079)) (node (node (lf 10182981046451145187332) (lf 3522863) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 105015240155303) (lf 59928551710789) (lf 68726792233005))) (node (node (node (lf 2483200005) (lf 13872496543863466033208) (lf 2483200005) (lf 2483200005)) (node (lf 102265051635850) (lf 3211631) (lf 102265051635850) (lf 102265051635850)) (lf 66524816023607) (lf 53332287348761)) (node (node (lf 7379382255801213173892) (lf 9445881518900173848766) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8264866511433774596240) (lf 16980025501) (lf 140202833862871)) (node (node (lf 1171471) (lf 3293461) (lf 1171471) (lf 1171471)) (lf 792726454291169416) (lf 1613893) (lf 62129454243913)) (node (node (lf 30238650327047) (lf 3375425) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849709) (lf 1630351) (lf 140203907735783))) (node (node (node (lf 2617319431) (lf 68727732002907) (lf 2617319431) (lf 2617319431)) (node (lf 8117288054694580748428) (lf 3342709) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94300641405253634983526424) (lf 136904298930391)) (node (node (lf 11476770955) (lf 141304224686273) (lf 11476770955) (lf 11476770955)) (lf 125905692598437) (lf 69823350956063) (lf 15101321437)) (node (node (lf 96217938927759) (lf 3326235) (lf 96217938927759) (lf 96217938927759)) (lf 102816082649227) (lf 15503794375) (lf 7449976939)) (node (node (lf 1253401) (lf 3424585) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 13758963857) (lf 1657386792662171752))) (node (node (node (lf 13356032135) (lf 208915598884980) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613777367054) (lf 3277179) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 136901614182553) (lf 8265118743802991411352)) (node (node (lf 24740152582149) (lf 3252619) (lf 24740152582149) (lf 24740152582149)) (lf 10847144912193109417990) (lf 140200686117039) (lf 1876069)) (node (node (lf 149534722342920) (lf 3260711) (lf 149534722342920) (lf 149534722342920)) (lf 11611234469) (lf 13490512069) (lf 1126030764498567338)) (node (node (lf 101715094462613) (lf 3293523) (lf 101715094462613) (lf 101715094462613)) (lf 7852171285) (lf 5973385237) (lf 139104933028021)))) (node (node (node (node (lf 1106053) (lf 1144050661371723990) (lf 1106053) (lf 1106053)) (node (lf 50031738740763) (lf 3195235) (lf 50031738740763) (lf 50031738740763)) (lf 12416639127) (lf 14967054551)) (node (node (lf 92919001325703) (lf 14093884496544365527102) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677910161) (lf 1572928) (lf 106113677910161) (lf 106113677910161)) (lf 16980123835) (lf 1135030266232471708)) (node (node (lf 86321394720901) (lf 3244303) (lf 86321394720901) (lf 86321394720901)) (lf 57728185999369) (lf 12953575601) (lf 7449927751)) (node (node (lf 99516339658901) (lf 3277107) (lf 99516339658901) (lf 99516339658901)) (lf 131403384971431) (lf 1495237412451287052) (lf 62129856929839))) (node (node (node (lf 10000343173) (lf 141303956299993) (lf 10000343173) (lf 10000343173)) (node (lf 1279038238836817932) (lf 3309935) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 35737953542185) (lf 53332287332425)) (node (node (lf 1812045835) (lf 141304359002337) (lf 1812045835) (lf 1812045835)) (lf 8265006124671490523280) (lf 1135012671697289372) (lf 140202833862815)) (node (node (lf 25839664226311) (lf 3277079) (lf 25839664226311) (lf 25839664226311)) (lf 1400875) (lf 55531042054213) (lf 66528037642341)) (node (node (lf 87421443301511) (lf 3506497) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783057) (lf 1071978770662473870) (lf 140203907735727))) (node (node (node (lf 4764852231) (lf 69827243499579) (lf 4764852231) (lf 4764852231)) (node (lf 52228882915351) (lf 3277175) (lf 52228882915351) (lf 52228882915351)) (lf 101717107875993) (lf 136903762043033)) (node (node (lf 11476885643) (lf 141303956119745) (lf 11476885643) (lf 11476885643)) (lf 1026919682362613892) (lf 34638307647519) (lf 17248821469)) (node (node (lf 10671480971) (lf 3490077) (lf 10671480971) (lf 10671480971)) (lf 1417261) (lf 1646665) (lf 8255299691)) (node (node (lf 31337759301641) (lf 3244363) (lf 31337759301641) (lf 31337759301641)) (lf 483383) (lf 15101141137) (lf 17248952559))) (node (node (node (lf 40133315338247) (lf 141304224768245) (lf 40133315338247) (lf 40133315338247)) (node (lf 87421577519247) (lf 3391869) (lf 87421577519247) (lf 87421577519247)) (lf 4228341803) (lf 8255135819)) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (lf 100616656707719) (lf 140200551866527) (lf 7047258149)) (node (node (lf 10805715081) (lf 3457321) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 101715631349897) (lf 3293529) (lf 101715631349897) (lf 101715631349897)) (lf 1482917) (lf 14832836821) (lf 1135041811574325428)))) (node (node (node (node (lf 1089541) (lf 66528440393817) (lf 1089541) (lf 1089541)) (node (lf 10404369013426366930954) (lf 3342691) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 16577454263) (lf 16577716439)) (node (node (lf 92918464454789) (lf 140204578889967) (lf 92918464454789) (lf 92918464454789)) (node (lf 123705863938201) (lf 1966192) (lf 123705863938201) (lf 123705863938201)) (lf 12953493677) (lf 53332690034719)) (node (node (lf 95118293049477) (lf 3440913) (lf 95118293049477) (lf 95118293049477)) (lf 10920940896786378440712) (lf 141300197744801) (lf 108203214782563847118569510)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 14832738507) (lf 69826438324271))) (node (node (node (lf 11074117765) (lf 9445854497302812229816) (lf 11074117765) (lf 11074117765)) (node (lf 156132597465100) (lf 3457393) (lf 156132597465100) (lf 156132597465100)) (lf 66524279119913) (lf 48933972287513)) (node (node (lf 2885804043) (lf 141304358969537) (lf 2885804043) (lf 2885804043)) (lf 55528357437477) (lf 35738356244527) (lf 17114587295)) (node (node (lf 9961376916589078724614) (lf 3473689) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 32438747488267) (lf 125907840344261) (lf 57731139051561)) (node (node (lf 118207768879239) (lf 3260741) (lf 118207768879239) (lf 118207768879239)) (lf 97318390276241) (lf 1679505) (lf 16040943791))) (node (node (node (lf 79187223900077411688054791) (lf 140204713140411) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 34636696838159) (lf 3449251) (lf 34636696838159) (lf 34636696838159)) (lf 106115288703129) (lf 136903762026697)) (node (node (lf 1155085) (lf 9482770506747171569856) (lf 1155085) (lf 1155085)) (lf 25841275035655) (lf 96114251522628260181950494) (lf 843877)) (node (node (lf 11745222791) (lf 3490079) (lf 11745222791) (lf 11745222791)) (lf 1351104630041640972) (lf 48933166948361) (lf 8255266859)) (node (node (lf 48932092846089) (lf 3391821) (lf 48932092846089) (lf 48932092846089)) (lf 1532087) (lf 745557) (lf 68727597867093))) (node (node (node (lf 13745036271621) (lf 17249050845) (lf 13745036271621) (lf 13745036271621)) (node (lf 8191075032088930599054) (lf 3539325) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8254873643) (lf 123709890928845)) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (lf 127005338427527) (lf 140200551768223) (lf 7852564549)) (node (node (lf 15944596496389) (lf 3309867) (lf 15944596496389) (lf 15944596496389)) (lf 61026049777679) (lf 1486246156249423882) (lf 62129722662989)) (node (node (lf 7969822190145161576596) (lf 3244383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443154597) (lf 16443482325) (lf 69827109511223)))) (node (node (node (node (lf 4630585349) (lf 66528305946681) (lf 4630585349) (lf 4630585349)) (node (lf 102814874558603) (lf 3359083) (lf 102814874558603) (lf 102814874558603)) (lf 9076653869361651826838) (lf 9076798002144061472918)) (node (node (lf 92919001391241) (lf 9445881521099734106334) (lf 92919001391241) (lf 92919001391241)) (lf 106113677861009) (lf 16980123821) (lf 69825364451359)) (node (node (lf 7526974222789667537028) (lf 3178773) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 101716705222823) (lf 12953460897) (lf 16577781927)) (node (node (lf 30238650343447) (lf 3277113) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959233624260750) (lf 1958091) (lf 13503584176538450182190))) (node (node (node (lf 7231862348606289805445) (lf 2056315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 14832345243) (lf 3178869) (lf 14832345243) (lf 14832345243)) (lf 66524816023577) (lf 66526963769369)) (node (node (lf 5033517067) (lf 141304224751857) (lf 5033517067) (lf 5033517067)) (lf 10773348927599102173188) (lf 35738356211743) (lf 193520556818520)) (node (node (lf 9731956875) (lf 3195163) (lf 9731956875) (lf 9731956875)) (lf 96218878664843) (lf 47833655336967) (lf 66527500509225)) (node (node (lf 118209782210711) (lf 3260743) (lf 118209782210711) (lf 118209782210711)) (lf 106114751733905) (lf 1974497) (lf 17114718383))) (node (node (node (lf 10134610055) (lf 139654822969530) (lf 10134610055) (lf 10134610055)) (node (lf 10551816850382935736334) (lf 3162491) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136901614280857) (lf 123709622395033)) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (lf 56627600613383) (lf 106115691372719) (lf 1892581)) (node (node (lf 1224988445433233416) (lf 3260709) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11068532857727317475340) (lf 12101460469257547055112) (lf 16040943819)) (node (node (lf 84628054252196339615170568) (lf 3162451) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825639445) (lf 1753300) (lf 13724918087123332661300))) (node (node (node (lf 40134925950981) (lf 69827243663455) (lf 40134925950981) (lf 40134925950981)) (node (lf 8191210140077751713934) (lf 3539327) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1532059) (lf 123709890863261)) (node (node (lf 81000834017453136196747268) (lf 3358983) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1384489) (lf 9371806279240076607646) (lf 15369543845)) (node (node (lf 29139004465157) (lf 3506477) (lf 29139004465157) (lf 29139004465157)) (lf 11142328842320922066958) (lf 129206375243915) (lf 62129722466349)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (lf 3825655831) (lf 1761367) (lf 13798732086115580952630))))) (node (node (node (node (node (lf 90117) (lf 136905775440055) (lf 90117) (lf 90117)) (node (lf 50029725442059) (lf 3514795) (lf 50029725442059) (lf 50029725442059)) (lf 93696104730989123407757334) (lf 6376054807)) (node (node (lf 79791760605869319544422404) (lf 14093884496544902529118) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88521357598865) (lf 1376296) (lf 88521357598865) (lf 88521357598865)) (lf 16845856923) (lf 139103053652125)) (node (node (lf 95118293049483) (lf 3178765) (lf 95118293049483) (lf 95118293049483)) (lf 31338833158153) (lf 21475369022) (lf 7047274567)) (node (node (lf 10182981059645284720644) (lf 3162419) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 97318524477583) (lf 42336231399437) (lf 110016824868412175078228012))) (node (node (node (lf 4630683653) (lf 13872496543862660726840) (lf 4630683653) (lf 4630683653)) (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 66526426882121)) (node (node (lf 7379454313395251101828) (lf 9408965512754617893054) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8265006124671624773784) (lf 16979959965) (lf 123710025162911)) (node (node (lf 17043571204107) (lf 3326229) (lf 17043571204107) (lf 17043571204107)) (lf 828755251310133384) (lf 46734412161093) (lf 62129454243881)) (node (node (lf 47830836371463) (lf 3408193) (lf 47830836371463) (lf 47830836371463)) (lf 106114751783081) (lf 1958111) (lf 16175194343))) (node (node (node (lf 4764803079) (lf 68727732002875) (lf 4764803079) (lf 4764803079)) (node (lf 1302559) (lf 3162487) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 123709622509721)) (node (node (lf 13624254603) (lf 141304224555201) (lf 13624254603) (lf 13624254603)) (lf 99517145063557) (lf 34638576082975) (lf 141302345490653)) (node (node (lf 10671497359) (lf 3375389) (lf 10671497359) (lf 10671497359)) (lf 129205167055019) (lf 13490512007) (lf 8255283307)) (node (node (lf 13745439023113) (lf 3457353) (lf 13745439023113) (lf 13745439023113)) (lf 8855301943827497320592) (lf 15101173905) (lf 202317723713644))) (node (node (node (lf 1122313) (lf 208915598884972) (lf 1122313) (lf 1122313)) (node (lf 88521357582479) (lf 3309947) (lf 88521357582479) (lf 88521357582479)) (lf 7084382990303170461848) (lf 6376087627)) (node (node (lf 42332338626565) (lf 3260675) (lf 42332338626565) (lf 42332338626565)) (lf 100617059377319) (lf 140200686117023) (lf 7315726437)) (node (node (lf 149534722326536) (lf 3326247) (lf 149534722326536) (lf 149534722326536)) (lf 95119232770189) (lf 13490512009) (lf 68727060930667)) (node (node (lf 101715094462601) (lf 3342675) (lf 101715094462601) (lf 101715094462601)) (lf 1515701) (lf 7852433477) (lf 136905641205973)))) (node (node (node (node (lf 1138821) (lf 1117028512710705334) (lf 1138821) (lf 1138821)) (node (lf 50031738707979) (lf 3228003) (lf 50031738707979) (lf 50031738707979)) (lf 16577405111) (lf 14564384967)) (node (node (lf 110511187370119) (lf 14093884494345342271550) (lf 110511187370119) (lf 110511187370119)) (node (lf 123708011454623) (lf 1638472) (lf 123708011454623) (lf 123708011454623)) (lf 12550774941) (lf 1135030266232406172)) (node (node (lf 95117487743109) (lf 3326223) (lf 95117487743109) (lf 95117487743109)) (lf 10920724715757726105608) (lf 12953575585) (lf 7449927719)) (node (node (lf 117108525703317) (lf 3309875) (lf 117108525703317) (lf 117108525703317)) (lf 131404458746027) (lf 12249124496039062568972) (lf 69826572574823))) (node (node (node (lf 11074084997) (lf 141303956299961) (lf 11074084997) (lf 11074084997)) (node (lf 156132597514260) (lf 3375473) (lf 156132597514260) (lf 156132597514260)) (lf 35737953542169) (lf 66526963769429)) (node (node (lf 2885787659) (lf 141304359002305) (lf 2885787659) (lf 2885787659)) (lf 1351717) (lf 1135009372759752860) (lf 17114587351)) (node (node (lf 25840603766799) (lf 3326231) (lf 25840603766799) (lf 25840603766799)) (lf 32438747504683) (lf 55530505150469) (lf 62129454227529)) (node (node (lf 100615985504407) (lf 3522881) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 1679561) (lf 16175194287))) (node (node (node (lf 2617434119) (lf 13946297033705294348346) (lf 2617434119) (lf 2617434119)) (node (lf 34636696870927) (lf 3309943) (lf 34636696870927) (lf 34636696870927)) (lf 136901614297257) (lf 123709622493385)) (node (node (lf 13624369291) (lf 141303419248833) (lf 13624369291) (lf 13624369291)) (lf 1026919682631049348) (lf 69823216672815) (lf 15101272225)) (node (node (lf 11745222795) (lf 3522845) (lf 11745222795) (lf 11745222795)) (lf 24741897609229) (lf 48933166964805) (lf 7449960523)) (node (node (lf 31337759285257) (lf 3260747) (lf 31337759285257) (lf 31337759285257)) (lf 168229171806260) (lf 16175079569) (lf 140753663541424))) (node (node (node (lf 22541666164743) (lf 16980599029) (lf 22541666164743) (lf 22541666164743)) (node (lf 105014031999119) (lf 3416479) (lf 105014031999119) (lf 105014031999119)) (lf 4228341787) (lf 6107521051)) (node (node (lf 24740957888517) (lf 3326211) (lf 24740957888517) (lf 24740957888517)) (lf 127005875314855) (lf 105015642808479) (lf 7852630117)) (node (node (lf 11879456905) (lf 3522857) (lf 11879456905) (lf 11879456905)) (lf 34637770743823) (lf 50032947060747) (lf 68726792478765)) (node (node (lf 119307817394313) (lf 3342681) (lf 119307817394313) (lf 119307817394313)) (lf 1482901) (lf 14564368581) (lf 2023543)))) (node (node (node (node (lf 872488965) (lf 66528440295481) (lf 872488965) (lf 872488965)) (node (lf 10404369013426501148682) (lf 3424615) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12282290327) (lf 14967038103)) (node (node (lf 92919001325701) (lf 140204578889919) (lf 92919001325701) (lf 92919001325701)) (node (lf 106113677893777) (lf 2031736) (lf 106113677893777) (lf 106113677893777)) (lf 12953493661) (lf 69825498701911)) (node (node (lf 112710479093893) (lf 3457297) (lf 112710479093893) (lf 112710479093893)) (lf 10920940896786378424328) (lf 12953526449) (lf 16577847527)) (node (node (lf 954862087519248516) (lf 3506487) (lf 954862087519248516) (lf 954862087519248516)) (lf 8781442908838841073806) (lf 990904631520952460) (lf 69826438291503))) (node (node (node (lf 13221601413) (lf 1121531563521802424) (lf 13221601413) (lf 13221601413)) (node (lf 86322065875085) (lf 3482023) (lf 86322065875085) (lf 86322065875085)) (lf 66524279119897) (lf 66526426865689)) (node (node (lf 5033287691) (lf 141304358904033) (lf 5033287691) (lf 5033287691)) (lf 29139809902597) (lf 35738356244511) (lf 1843297)) (node (node (lf 9961448981879698046982) (lf 3490073) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 10994736881380184383498) (lf 117111747289221) (lf 66528037642313)) (node (node (lf 118209782161559) (lf 3293509) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833321) (lf 1843401) (lf 17114718439))) (node (node (node (lf 9597689991) (lf 139105067163835) (lf 9597689991) (lf 9597689991)) (node (lf 52228882882575) (lf 3473785) (lf 52228882882575) (lf 52228882882575)) (lf 136902151184565) (lf 119311307448473)) (node (node (lf 15944059559947) (lf 9482770506746634698944) (lf 15944059559947) (lf 15944059559947)) (lf 56628003282983) (lf 106115691405487) (lf 876645)) (node (node (lf 11745353871) (lf 3522847) (lf 11745353871) (lf 11745353871)) (lf 1351139264859291684) (lf 57729259970569) (lf 7181262891)) (node (node (lf 10330428896601853558792) (lf 3457357) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12483739828) (lf 745559) (lf 68727597867061))) (node (node (node (lf 22541129293829) (lf 16980549853) (lf 22541129293829) (lf 22541129293829)) (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8254873627) (lf 139103322218709)) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1035923583082487942) (lf 7084410014100092207262) (lf 7852564517)) (node (node (lf 29139004497941) (lf 3326251) (lf 29139004497941) (lf 29139004497941)) (lf 61027123585039) (lf 1486246157188947978) (lf 62129722662957)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 14832803989) (lf 66528440148023)))) (node (node (node (node (lf 1409392645) (lf 66527500640313) (lf 1409392645) (lf 1409392645)) (node (lf 102815008776331) (lf 3391851) (lf 102815008776331) (lf 102815008776331)) (lf 1515577) (lf 1777753)) (node (node (lf 110511187435657) (lf 9445881521099734106302) (lf 110511187435657) (lf 110511187435657)) (lf 123705863905425) (lf 16980123805) (lf 69825364418591)) (node (node (lf 7527046286980976582794) (lf 3195157) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 97318121824393) (lf 17248559281) (lf 15503777959)) (node (node (lf 47830836387863) (lf 3309881) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 1663119) (lf 140203907735787))) (node (node (node (lf 1105927) (lf 69827377979499) (lf 1105927) (lf 1105927)) (node (lf 14832378013) (lf 3228021) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 66526426767385)) (node (node (lf 80396297311661228071944203) (lf 141304224751841) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 10773348927599370608644) (lf 69823350956087) (lf 23623114846)) (node (node (lf 87420906365063) (lf 3244315) (lf 87420906365063) (lf 87420906365063)) (lf 129204361732267) (lf 56629748359175) (lf 108807751488355205487820840)) (node (node (lf 963857191877664902) (lf 3293511) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607913) (lf 1843345) (lf 1974385))) (node (node (node (lf 11208351879) (lf 2072701) (lf 11208351879) (lf 11208351879)) (node (lf 10551960965571011592206) (lf 3187075) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115288604825) (lf 136904298930329)) (node (node (lf 42333143932939) (lf 3195139) (lf 42333143932939) (lf 42333143932939)) (lf 56628003266567) (lf 106115691372703) (lf 1925349)) (node (node (lf 1224988445433233416) (lf 3309861) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1351139264859242508) (lf 12101532526851584983048) (lf 16040943787)) (node (node (lf 10330573028832560988168) (lf 3195219) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7852204085) (lf 1744981) (lf 13724936101521842143284))) (node (node (node (lf 22541666230281) (lf 69827243663423) (lf 22541666230281) (lf 22541666230281)) (node (lf 88521357631641) (lf 1179664) (lf 88521357631641) (lf 88521357631641)) (lf 2056379) (lf 139103322218653)) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 57727112241189) (lf 1581121) (lf 134155788124324)) (node (node (lf 46731190509573) (lf 3522861) (lf 46731190509573) (lf 46731190509573)) (lf 11142328850567594852366) (lf 15772246155) (lf 68726792429645)) (node (node (lf 17044376608779) (lf 3408225) (lf 17044376608779) (lf 17044376608779)) (lf 7986421815) (lf 6376071255) (lf 140204444672231))))) (node (node (node (node (node (lf 90119) (lf 136905775308983) (lf 90119) (lf 90119)) (node (lf 50031738724379) (lf 3539297) (lf 50031738724379) (lf 50031738724379)) (lf 12819308727) (lf 7986667591)) (node (node (lf 84122371432583) (lf 14093884496544902529086) (lf 84122371432583) (lf 84122371432583)) (node (lf 106113677910169) (lf 1409068) (lf 106113677910169) (lf 106113677910169)) (lf 12953542829) (lf 1135030266232471756)) (node (node (lf 112710479093899) (lf 3244301) (lf 112710479093899) (lf 112710479093899)) (lf 57728185999397) (lf 175926223028280) (lf 7047274535)) (node (node (lf 10182981059645553156100) (lf 3195187) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 131403519221927) (lf 59928551661581) (lf 1957999))) (node (node (node (lf 4630814725) (lf 13872496542763149099064) (lf 4630814725) (lf 4630814725)) (node (lf 15944730714125) (lf 3260783) (lf 15944730714125) (lf 15944730714125)) (lf 66524279136297) (lf 48934106505241)) (node (node (lf 1138699) (lf 141304359002361) (lf 1138699) (lf 1138699)) (lf 8265006124671624773776) (lf 1135012671697354924) (lf 17114603743)) (node (node (lf 25839664226315) (lf 3162391) (lf 25839664226315) (lf 25839664226315)) (lf 828759099802173576) (lf 55530505183301) (lf 66527500755017)) (node (node (lf 10256777044238889312262) (lf 3440961) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 97318524493969) (lf 1826959) (lf 132507192058031))) (node (node (node (lf 1543626759) (lf 68727731871803) (lf 1543626759) (lf 1543626759)) (node (lf 17044242358287) (lf 3211639) (lf 17044242358287) (lf 17044242358287)) (lf 106115288719513) (lf 136903762043081)) (node (node (lf 10403045515) (lf 141303956250849) (lf 10403045515) (lf 10403045515)) (lf 125906229469349) (lf 69823216705583) (lf 17248821471)) (node (node (lf 11745239183) (lf 3391773) (lf 11745239183) (lf 11745239183)) (lf 129204361715851) (lf 15503909063) (lf 7315742795)) (node (node (lf 31337759301653) (lf 3539273) (lf 31337759301653) (lf 31337759301653)) (lf 450613) (lf 16174915729) (lf 202317723713640))) (node (node (node (lf 13745036271623) (lf 1711436586065756268) (lf 13745036271623) (lf 13745036271623)) (node (lf 105014166282391) (lf 3342715) (lf 105014166282391) (lf 105014166282391)) (lf 9150449853405433594008) (lf 8255168603)) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196615) (lf 105015911243935) (lf 7852597349)) (node (node (lf 9731956873) (lf 3408169) (lf 9731956873) (lf 9731956873)) (lf 11611185293) (lf 972888033719779464) (lf 62129722712141)) (node (node (lf 119307280507017) (lf 3490135) (lf 119307280507017) (lf 119307280507017)) (lf 12416622757) (lf 5704818709) (lf 136905641205941)))) (node (node (node (node (lf 1138823) (lf 1144050110474928310) (lf 1138823) (lf 1138823)) (node (lf 10404224882845128286218) (lf 3260771) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12819292327) (lf 16577667287)) (node (node (lf 110512261111943) (lf 141304358953183) (lf 110512261111943) (lf 110512261111943)) (node (lf 88521223381137) (lf 1671244) (lf 88521223381137) (lf 88521223381137)) (lf 16980074669) (lf 1826911)) (node (node (lf 112709673787525) (lf 3375377) (lf 112709673787525) (lf 112709673787525)) (lf 10920940896786378440740) (lf 17248559295) (lf 7986798663)) (node (node (lf 99516071190661) (lf 3326259) (lf 99516071190661) (lf 99516071190661)) (lf 131403384971407) (lf 1495254455082893324) (lf 62129856897071))) (node (node (node (lf 13221568645) (lf 1153058410315284696) (lf 13221568645) (lf 13221568645)) (node (lf 156132597514252) (lf 3408241) (lf 156132597514252) (lf 156132597514252)) (lf 66524816023605) (lf 53332287332377)) (node (node (lf 5033271307) (lf 141304358969585) (lf 5033271307) (lf 5033271307)) (lf 29140078370853) (lf 1135012671294636188) (lf 14967038111)) (node (node (lf 25840603750411) (lf 3408153) (lf 25840603750411) (lf 25840603750411)) (lf 25841543503883) (lf 11953940565910847266820) (lf 62129454227497)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849681) (lf 1843405) (lf 17114718443))) (node (node (node (lf 4764917767) (lf 13946306040904549089338) (lf 4764917767) (lf 4764917767)) (node (lf 52228882915343) (lf 3408249) (lf 52228882915343) (lf 52228882915343)) (lf 136901614297241) (lf 136904298930389)) (node (node (lf 13624500363) (lf 9482770506747171700960) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 69823216672799) (lf 17248821409)) (node (node (lf 96217938911367) (lf 3359007) (lf 96217938911367) (lf 96217938911367)) (lf 59926403964965) (lf 57729259986953) (lf 7449960491)) (node (node (lf 48929945329673) (lf 3293515) (lf 48929945329673) (lf 48929945329673)) (lf 1499317) (lf 1080987069563076752) (lf 2007157))) (node (node (node (lf 40133852209159) (lf 16980599005) (lf 40133852209159) (lf 40133852209159)) (node (lf 122606218043535) (lf 3473789) (lf 122606218043535) (lf 122606218043535)) (lf 8254906427) (lf 8255135771)) (node (node (lf 42333143932933) (lf 3350935) (lf 42333143932933) (lf 42333143932933)) (lf 127004935774343) (lf 140200551833775) (lf 7315693637)) (node (node (lf 6493974569610265067656) (lf 3244331) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 61027123585067) (lf 58829040082955) (lf 59930564993069)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2007221) (lf 16443449557) (lf 69827109511271)))) (node (node (node (node (lf 1409359877) (lf 66528306077785) (lf 1409359877) (lf 1409359877)) (node (lf 87421711769739) (lf 3211625) (lf 87421711769739) (lf 87421711769739)) (lf 16577388711) (lf 16577650887)) (node (node (lf 110511187370117) (lf 140204578824383) (lf 110511187370117) (lf 110511187370117)) (node (lf 123705863938193) (lf 2064508) (lf 123705863938193) (lf 123705863938193)) (lf 16980123829) (lf 53332690001951)) (node (node (lf 112711552835717) (lf 3490065) (lf 112711552835717) (lf 112711552835717)) (lf 97318121824421) (lf 12953526433) (lf 16040911015)) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (lf 8781505959783715651726) (lf 1663175) (lf 13503584177088541573222))) (node (node (node (lf 11074183301) (lf 1153058410315055288) (lf 11074183301) (lf 11074183301)) (node (lf 10537361557) (lf 3506545) (lf 10537361557) (lf 10537361557)) (lf 35737953443865) (lf 66526963769417)) (node (node (lf 2885902347) (lf 141304358904001) (lf 2885902347) (lf 2885902347)) (lf 55528894308389) (lf 69823350956091) (lf 193520556818520)) (node (node (lf 87420906365067) (lf 3522841) (lf 87420906365067) (lf 87420906365067)) (lf 10994736881380318601226) (lf 125907840311429) (lf 66528037642281)) (node (node (lf 100615985488007) (lf 3342661) (lf 100615985488007) (lf 100615985488007)) (lf 106114751766673) (lf 1974473) (lf 140203773452463))) (node (node (node (lf 10134560903) (lf 140204578791611) (lf 10134560903) (lf 10134560903)) (node (lf 52231030431767) (lf 3506553) (lf 52231030431767) (lf 52231030431767)) (lf 101716973658265) (lf 136903762026649)) (node (node (lf 24740152582155) (lf 9482761497348356702400) (lf 24740152582155) (lf 24740152582155)) (lf 30239321546759) (lf 106115691405471) (lf 876647)) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (lf 11068532857727317475340) (lf 57730333745161) (lf 109412288176133265261412394)) (node (node (lf 10330573011789929414664) (lf 3490125) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1482805) (lf 185823505596500) (lf 68727329300533))) (node (node (node (lf 40133315338245) (lf 1153060609606975708) (lf 40133315338245) (lf 40133315338245)) (node (lf 8191210140627843104910) (lf 3383707) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1564859) (lf 123709890928797)) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1035927981128999046) (lf 9371810785588751548590) (lf 6778560549)) (node (node (lf 46731190542357) (lf 3391789) (lf 46731190542357) (lf 46731190542357)) (lf 11142112669538808283150) (lf 15772262603) (lf 68727060930637)) (node (node (lf 7969822190145161576584) (lf 3293535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228325431) (lf 16443416725) (lf 69826975162455)))) (node (node (node (node (lf 2483134469) (lf 13872496543863466164312) (lf 2483134469) (lf 2483134469)) (node (lf 86871888846986) (lf 3178861) (lf 86871888846986) (lf 86871888846986)) (lf 35737953558569) (lf 53332287348809)) (node (node (lf 110512261177481) (lf 9445881521099733975230) (lf 110512261177481) (lf 110512261177481)) (lf 123708011454617) (lf 12148121757) (lf 12913288357382577635358)) (node (node (lf 7527046286980775231620) (lf 3227925) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 6789194545579406164104) (lf 17248559265) (lf 1108016365720617126)) (node (node (lf 30238247673863) (lf 3211583) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783085) (lf 1827015) (lf 16175194347))) (node (node (node (lf 1006706695) (lf 69827377979483) (lf 1006706695) (lf 1006706695)) (node (lf 10537312397) (lf 3277173) (lf 10537312397) (lf 10537312397)) (lf 94300641436780481776877608) (lf 103972048106303450790821912)) (node (node (lf 9597722763) (lf 141304224751809) (lf 9597722763) (lf 9597722763)) (lf 99517413531813) (lf 35738356146207) (lf 193520556818520)) (node (node (lf 96216999387271) (lf 3277083) (lf 96216999387271) (lf 96216999387271)) (lf 102815948431499) (lf 1468229559387742214) (lf 108807751456828358694338600)) (node (node (lf 963870386017198214) (lf 3342663) (lf 963870386017198214) (lf 963870386017198214)) (lf 132503030800529) (lf 1974417) (lf 1657386792662171752))) (node (node (node (lf 11208417415) (lf 1711436586065756268) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777399830) (lf 3219847) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 136902151184553) (lf 136903761928345)) (node (node (lf 42334217674763) (lf 3219847) (lf 42334217674763) (lf 42334217674763)) (lf 56628540137479) (lf 140200686117047) (lf 1925351)) (node (node (lf 1224988445433233416) (lf 3326245) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11879686315) (lf 12101532535098123534344) (lf 16846250187)) (node (node (lf 10330573028832560971784) (lf 3227987) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 3557072917) (lf 5973385285) (lf 139104933028069))) (node (node (node (lf 40133852274697) (lf 69827243532351) (lf 40133852274697) (lf 40133852274697)) (node (lf 88521357631633) (lf 1245208) (lf 88521357631633) (lf 88521357631633)) (lf 12819325083) (lf 139103053717709)) (node (node (lf 86321394720907) (lf 3178761) (lf 86321394720907) (lf 86321394720907)) (lf 31338833174537) (lf 175926223028280) (lf 1892455)) (node (node (lf 46732801187861) (lf 3359023) (lf 46732801187861) (lf 46732801187861)) (lf 11142328850567594819598) (lf 128656552321162) (lf 68726792429613)) (node (node (lf 32437673631771) (lf 3440993) (lf 32437673631771) (lf 32437673631771)) (lf 4228309031) (lf 52232775720983) (lf 140204444672215))))) (node (node (node (node (node (lf 141837671120900) (lf 140204310192311) (lf 141837671120900) (lf 141837671120900)) (node (lf 50029859659787) (lf 3162467) (lf 50029859659787) (lf 50029859659787)) (lf 12416639143) (lf 103367511432038939215052822)) (node (node (lf 92918464454791) (lf 14093884496544902398014) (lf 92918464454791) (lf 92918464454791)) (node (lf 123705863954585) (lf 1425454) (lf 123705863954585) (lf 123705863954585)) (lf 12953542813) (lf 1008927826794610844)) (node (node (lf 112711552835723) (lf 3211535) (lf 112711552835723) (lf 112711552835723)) (lf 57727112224777) (lf 21475369016) (lf 7986864231)) (node (node (lf 86321931657349) (lf 3227955) (lf 86321931657349) (lf 86321931657349)) (lf 96218744414351) (lf 1495254455082893380) (lf 69826572574827))) (node (node (node (lf 9463472261) (lf 136905775554777) (lf 9463472261) (lf 9463472261)) (node (lf 1279038238836817932) (lf 3285391) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 66524279136281) (lf 66526426882073)) (node (node (lf 1006739467) (lf 141304359002353) (lf 1006739467) (lf 1006739467)) (lf 8265006124671624741008) (lf 1135012671697354908) (lf 15101321375)) (node (node (lf 17043571204103) (lf 3211543) (lf 17043571204103) (lf 17043571204103)) (lf 828759099802157192) (lf 42336097181701) (lf 57731273269289)) (node (node (lf 10256777044239291965446) (lf 3473729) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030849705) (lf 1958031) (lf 17114734831))) (node (node (node (lf 2617368583) (lf 69827243630683) (lf 2617368583) (lf 2617368583)) (node (lf 34636696870935) (lf 3252619) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184567) (lf 119311441666201)) (node (node (lf 11476787339) (lf 141303956250817) (lf 11476787339) (lf 11476787339)) (lf 125905424130181) (lf 69823216705567) (lf 141302345474265)) (node (node (lf 96217938911371) (lf 3473693) (lf 96217938911371) (lf 96217938911371)) (lf 1053944578930204810) (lf 1035945575462789254) (lf 7315742763)) (node (node (lf 48929945346069) (lf 3162443) (lf 48929945346069) (lf 48929945346069)) (lf 483381) (lf 16175079625) (lf 202317723697256))) (node (node (node (lf 22541129293831) (lf 208915598835820) (lf 22541129293831) (lf 22541129293831)) (node (lf 122606352326799) (lf 3375485) (lf 122606352326799) (lf 122606352326799)) (lf 1531963) (lf 6376087579)) (node (node (lf 42333143965709) (lf 3293443) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 140200551866543) (lf 7047258181)) (node (node (lf 10805715087) (lf 3424553) (lf 10805715087) (lf 10805715087)) (lf 792728653582860428) (lf 1663051) (lf 62129722712109)) (node (node (lf 119309428007063) (lf 3211609) (lf 119309428007063) (lf 119309428007063)) (lf 16443187381) (lf 7852433429) (lf 136905641074869)))) (node (node (node (node (lf 9262121092) (lf 2039929) (lf 9262121092) (lf 9262121092)) (node (lf 10404368998033204142090) (lf 3309923) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12819292311) (lf 14564384919)) (node (node (lf 84122371432581) (lf 141304358887647) (lf 84122371432581) (lf 84122371432581)) (node (lf 106113677893785) (lf 1835104) (lf 106113677893785) (lf 106113677893785)) (lf 16980074653) (lf 69825498701915)) (node (node (lf 95118293082253) (lf 3408145) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 141300197744817) (lf 6912794663)) (node (node (lf 117108257235077) (lf 3359031) (lf 117108257235077) (lf 117108257235077)) (lf 7010555477762724118670) (lf 1495254455082844172) (lf 69826572574767))) (node (node (node (lf 10000375941) (lf 1153058410315284664) (lf 10000375941) (lf 10000375941)) (node (lf 1279038238836817932) (lf 3441009) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 31339638497305) (lf 66526426865737)) (node (node (lf 1812062219) (lf 141304358969569) (lf 1812062219) (lf 1812062219)) (lf 24741763391493) (lf 1564735) (lf 140202699579551)) (node (node (lf 25840603750407) (lf 3424537) (lf 25840603750407) (lf 25840603750407)) (lf 58827026571307) (lf 11953940565911115702276) (lf 66527500738633)) (node (node (lf 100615582834823) (lf 3178821) (lf 100615582834823) (lf 100615582834823)) (lf 106114751766697) (lf 1974477) (lf 140203773485231))) (node (node (node (lf 4765048839) (lf 140204713140459) (lf 4765048839) (lf 4765048839)) (node (lf 52231030431771) (lf 3424633) (lf 52231030431771) (lf 52231030431771)) (lf 106115288703145) (lf 123709622493337)) (node (node (lf 7453250302387237781643) (lf 9482770506747171700928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724216359) (lf 69823216607263) (lf 9445746397716005191840)) (node (node (lf 10671480967) (lf 3473695) (lf 10671480967) (lf 10671480967)) (lf 59926403964941) (lf 57730333745221) (lf 8255266891)) (node (node (lf 48932092846101) (lf 3342667) (lf 48932092846101) (lf 48932092846101)) (lf 1532085) (lf 712789) (lf 68727597867109))) (node (node (node (lf 40134925950983) (lf 17249050869) (lf 40134925950983) (lf 40134925950983)) (node (lf 7010483411371519295630) (lf 3506557) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 3959775259) (lf 12765696389844702937114)) (node (node (lf 42334217674757) (lf 3416479) (lf 42334217674757) (lf 42334217674757)) (lf 127005875364007) (lf 140200551833759) (lf 7315693605)) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (lf 61026049810447) (lf 58829979607051) (lf 68727060930661)) (node (node (lf 7969714099905612644488) (lf 3490139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148056213) (lf 14564368533) (lf 69827109511255)))) (node (node (node (node (lf 2483101701) (lf 66528306077753) (lf 2483101701) (lf 2483101701)) (node (lf 102815008792731) (lf 3309929) (lf 102815008792731) (lf 102815008792731)) (lf 16577388695) (lf 16577650839)) (node (node (lf 110512261111941) (lf 140204310388959) (lf 110512261111941) (lf 110512261111941)) (node (lf 123708011454621) (lf 2080894) (lf 123708011454621) (lf 123708011454621)) (lf 12953428125) (lf 69825498701855)) (node (node (lf 112711552966797) (lf 3522833) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 17248559289) (lf 16577781959)) (node (node (lf 17044108140551) (lf 3211577) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959783715618958) (lf 1827019) (lf 13503521126143666995246))) (node (node (node (lf 13221798021) (lf 1153058410180837560) (lf 13221798021) (lf 13221798021)) (node (lf 10537361549) (lf 3539313) (lf 10537361549) (lf 10537361549)) (lf 66524816023593) (lf 53332287234073)) (node (node (lf 5033385995) (lf 141304358772929) (lf 5033385995) (lf 5033385995)) (lf 55528894341157) (lf 35738356211759) (lf 193520556818520)) (node (node (lf 96216999387275) (lf 3162395) (lf 96216999387275) (lf 96216999387275)) (lf 102816082665643) (lf 56630687899719) (lf 62129453998121)) (node (node (lf 118208171532423) (lf 3211591) (lf 118208171532423) (lf 118208171532423)) (lf 132504104607917) (lf 1646737) (lf 16040911023))) (node (node (node (lf 11208302727) (lf 138555311341754) (lf 11208302727) (lf 11208302727)) (node (lf 52231030431759) (lf 3539321) (lf 52231030431759) (lf 52231030431759)) (lf 136901614280873) (lf 136904298930377)) (node (node (lf 42332338626571) (lf 3162371) (lf 42332338626571) (lf 42332338626571)) (lf 56628540153895) (lf 140200686117051) (lf 194620672491620)) (node (node (lf 9346855575561) (lf 3227941) (lf 9346855575561) (lf 9346855575561)) (lf 1351139264859291660) (lf 12101532535098123534404) (lf 16846282987)) (node (node (lf 10330573028832560988180) (lf 3539277) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 3825639461) (lf 1761493) (lf 68727329169461))) (node (node (node (lf 40133852209157) (lf 2089087) (lf 40133852209157) (lf 40133852209157)) (node (lf 8191210140627843072142) (lf 3473791) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1532075) (lf 139103322218701)) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1035927981531652230) (lf 9371810785588751548574) (lf 16443547813)) (node (node (lf 46732801155093) (lf 3457325) (lf 46732801155093) (lf 46732801155093)) (lf 11142328850567594852390) (lf 13758980235) (lf 68727060930605)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655847) (lf 9003002018649834291348) (lf 13798705064517816729654)))) (node (node (node (node (lf 4630618117) (lf 13872496543863466164280) (lf 4630618117) (lf 4630618117)) (node (lf 102265185861787) (lf 3162479) (lf 102265185861787) (lf 102265185861787)) (lf 35737953558553) (lf 66526963769431)) (node (node (lf 110512261243017) (lf 9445881521099197104318) (lf 110512261243017) (lf 110512261243017)) (lf 123708011454609) (lf 16980025517) (lf 15101321431)) (node (node (lf 7527046286980976582788) (lf 3277077) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 828759099802173604) (lf 9445602264933327044768) (lf 66528037642343)) (node (node (lf 47830433718279) (lf 3350935) (lf 47830433718279) (lf 47830433718279)) (lf 97318524526737) (lf 1958087) (lf 132507192090799))) (node (node (node (lf 1543577607) (lf 69827377979451) (lf 1543577607) (lf 1543577607)) (node (lf 14832345237) (lf 3309941) (lf 14832345237) (lf 14832345237)) (lf 94300641436780481776877592) (lf 123709622509769)) (node (node (lf 10403029131) (lf 141304224686305) (lf 10403029131) (lf 10403029131)) (lf 95119098552453) (lf 69823350956079) (lf 23623114840)) (node (node (lf 9731956871) (lf 3293467) (lf 9731956871) (lf 9731956871)) (lf 129204227498123) (lf 14430052551) (lf 1925227)) (node (node (lf 963870386419851398) (lf 3408201) (lf 963870386419851398) (lf 963870386419851398)) (lf 132504104607889) (lf 15101173961) (lf 1657386792662171752))) (node (node (node (lf 13355901063) (lf 1711436586065756268) (lf 13355901063) (lf 13355901063)) (node (lf 10551960982613777399822) (lf 3244411) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 136902151184537) (lf 9150593986187843240136)) (node (node (lf 15944059559941) (lf 3227907) (lf 15944059559941) (lf 15944059559941)) (lf 10847144912192706764806) (lf 106115691307167) (lf 15705358564)) (node (node (lf 149534722342924) (lf 3211559) (lf 149534722342924) (lf 149534722342924)) (lf 97318390292621) (lf 12101532535098123517960) (lf 16846250155)) (node (node (lf 84122774184073) (lf 3277139) (lf 84122774184073) (lf 84122774184073)) (lf 7852171301) (lf 7852466261) (lf 139104933028053))) (node (node (node (lf 40134926016521) (lf 69826975227967) (lf 40134926016521) (lf 40134926016521)) (node (lf 106113677910173) (lf 1277980) (lf 106113677910173) (lf 106113677910173)) (lf 16845889723) (lf 121510330736797)) (node (node (lf 95117487743115) (lf 3293449) (lf 95117487743115) (lf 95117487743115)) (lf 57728185999399) (lf 175926223028280) (lf 7449944167)) (node (node (lf 10182836931263069331460) (lf 3506479) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 97318524510375) (lf 1679437) (lf 59930162339885)) (node (node (lf 50029859676187) (lf 3473761) (lf 50029859676187) (lf 50029859676187)) (lf 3691307031) (lf 6376054855) (lf 140204444672183))))))
set_option maxRecDepth 524288 in
private def p700049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240c46c8b5716162414470891d126e29fc5cb8a8515e22a5453d8b8d15262ca450f87771522140c45689a9152e2eb647a86971757280435d4a1f96162d5c5cc8a1f171e2a5c4568a909653089453f8b97150a2bc454a80a900362ca43bb85c515212ca653f8af1152a2e6450f8185152e17443fe8211105e119c1f683d296172414470891d1206236449b820d041e0f1c2e881848f2f089453f816f01a207e45cb8a85151e2bc454a8a7b048202a400d8b29164e1e5c235824f0bb229fc2ed867f151a1e0435d89fb11de29a443188670cda0f845854ba98c721ae44fd88ef14d2218c4338ba78cda1f4c5854ba58d762e465a487c6970b28cc5184b7383b62dd44fe479782de29fc0fc8241164e2a3c3cb85d8943f2c3c34b8b728f4f1a5c54b87a7113d1e5e0b78a7f03f209045788a95172e2a142ed85e90be219fc5468781174a2e645c88b85171e06145488919115a236454b883311ae287c58786970fd620340038a670dfa23ec4a68a7304c2221c445812f10761e5a5d2c83717212e8e3d38a90964f29fc5cb8a8515e22a542ec85db0cfe2a34593878108d6083449b88d9123206141ec83e11743219c5cfca6911de268c2834b97893a122c1e94b2794fe19fc5938a8d07b20f843c08b96965305bc068822514fe07e45788a95048202a400d8a7d16ae2ca41218b9d96862e525cdc3e110cd2e661ec83e1172f14045908866972b07c40fb8055037d2e4e4568a9297232e345494b8f8eee140c4d188ef14d2218c4338473161b19b45864b8d887218e45c5c501171326a45c3c8f514021afa5c2c249038a071c5c1c50117031ae44d48b7f940628025bec50316f728c45bcca33134d2dde4d28b7594a224ba593ca8f14fe05bc2ed867f030a2a3448c878111b224dc593820d041e11cc333886316e729a447789a313f614045b8c1cf0d712dbe350889d16db22843ab885692d723dc4b54b6b91ee29c25b4c80510692d9e53a8a7296bf20fc3368211127623844c389dd079605dc2ea4b598c8607c259fc16f14fe07e4120849b0926121c1e9857f088a2cfc5b081f0967f05bc53f81f90482126c54a8497150a124c24383d3151e2d643c0857f088a105c5af8a9316ca2d9c28f8b3f16c207da59fc781013602645458a83167e2a5c35a88b513fe2a444798a3116092d9e1df83b915222a0c39a8b4c96cb186c31a81f716c7026c5454b5f8afe2d7c5b0c5e90d092d7e54a878102de07dc41a809b0132231c4588a8b15062a4454b8b05161e2d765168b5b94d629a25acc44502de103c26e81f1152e186c59f4b579206241446c88e1126e24745aac17f03020f1c5a9c5d104212cfe3c08b3e96a319d42ec81b90d4609ca5a7c9fb11de29a4431886708e61f4c584cb0904192cde26d851f077e0ee45488a830eee1cd459b868d169b1f1c5a5c6b5169328c45a3ca3313fd2cde0fc8b36968b227454b4b438bd2176255ccab914d12d0620b814304dd2cfe5878a69167b23bc59dc9fb0d692ce63468b37828609d259ac4db0356111413981f10bd22cce30485d8965f06ac5978085027607bc3048270965f06ac597860904e609c4202813503da2cc6047800e965f06ac0f881ef080a023c1378135001d2cb620d8437162e07b2595c805089a19244184b2994f6216c0b780d1044a29fc0fc82410152006c07a80f30afe2c9c46c89190302176c3424b278f020d242bf8a7d151e216c27d89371486083410783c908ce11cc23585d30cce1294431868507c60fb45338a690bd207dc47d88ef0136026453989fb145a2a2c54186b5160a18d45488a93106e22b454b8b25910e222438387f6964712fc5434b2194d229ac4d14b1f886e13fa58ec43909fd2c6e20283d29633106c20e81f7162f02645414b1590c2218c37587d896271ff441a4b119112221c3c587f6961f218c433883f107a0f84586c5e716170844584c185160f24dc52d8918960b1cdc3e34b03827a20d2580c40b080a227257fc3cf07a2118a57ec785028a0e5257ac29b03e92b9e3ff8af507a513b63ef87e10fba17641e98ae10d421ff427688a089cf139c5734afb8ce61762579c7dd15e62b843fe889a95f31a9457bc7b9113d2bd61f1883695e71f7c2ec4af18942123c1e94aef83da29f2576c7dd105d19063d7884f113504f6320813c95d72a2c03f8a8295d32264450885115cf13b41e94ae582e205d45614ae38a4e148c561c00715861752326c7fd0c3104f632685d8826f04f409b800e86630cc4096837a95c31ebc3da86de95bf1f3c4124add86ae2b6e4a38977946625da526ca6914d62932270c4e1150d2b6635b8ad78b1e2b564fd8ad394d62742568c7b907292b3e4a48acd940629ba565c32906ad2b2650786d6958f0cac1bd4ac5800e23a44734ac393be2b0651388e2957f226454b444f8886113c1e94abd84562aee55a86be957329ac4fd4ab78966140255ac9fb156729ac4a24ab18d7a2abe4a68a7513f1200e41b88350fc2200c1e94aad88ae112c1e94aab8e662092325c735104918fe31f864b0bb12aa607f833906cd2a9e38f87290dad2a9625986910412097412f80450349202e20b81ad10152a8e399863510390bae17582bd07a52a8654182e7150d2a7e3b887650dad0c8e1918a82953b1ccc31a855695371de43e34a99904a20741fd87f88087157c2ab80430a79) (ReplayFast.packedGroup 6 0x2cf400d80a9101e2fe45c4820d8a0e140c20f842b08d62ecc1064bfb9712140a5fcc62d039e141c4d188ef14d22fe41e383e1041a218449d866d11c227745fb4bf9830a246449088d911d224dc51f820d08e62c525fbc6210c5a17525f5c4af081e2fac1384bf596f2140a5f9c50717e32dec3e34bef89461a0c54280e915192fb621c863917cb1afc5b6ca0111ea26a42834b3d803602a41128b0b15022a240bb816f01a229fc0fc8241151e29f45f28bed08360f8c59e80f9069217642528507035a2db25f6ca8f02ee2f9453e8a8102de07e42ec81ad03e207b4304806304e609c42578beb82422fa62818be796f205825f2ca7d150205bc068822514fe07e412080a90036176c2f4867f03022a3448c80e911b22a1449b8b97041a083c0d5846b0cce07c435d841b17c728143be850097c317540c28bdf8cda0f844304bdd8c2e18441394bdb905e183441b4bd987962f5e0c2847317ab179c4304bd38d7e2f460b08bcf93fe2f365198912979705845d4c50716f32de44894b6d935211d447a827314022d0634686ba85e70bcc59ec57f0d092cde50287978a061df647b89aa85e717a433f8a8d01d22a145cb844d035607c20bbc22514fe05bc06881f902ee121c24983d307e6125c542849b152a29ec1208a8f0152006c3cb8b3d175217e4342857f01ea240c5ab88d911ae260c503800705e62d0454986390d7e27e44fd88fb11de29cc5348b370eee1dac3be8a910dae22d454b869716be1fb443088870fa611ac1e54b4194fe125c542849b152a2ac646388b115222a5c3bb8b4085e7065c1e982f3152618e45588bcb0a3e106c221840b150601ac0ed892f11e227f435c868d0d2e2a5c5b68b0097970ea41df83b9150e2a44541843b0e6a2f2603582d103b62f1e1888969926228cc4b442f38076201422388350c36183c558851f08320ea41dc82f30db21fa44174ab1895e136426e8a87152e04bc34b8ab104c12ea659e85d8974f0844583817e967f20d45494b3d94fe05bc0fc8497150a126c54a8493090e090454785db0bd217c433f8a8d0f022cf459f8ba9178e2a4c31c86bf13f623bc534886310ce11cc5d34bc791622a5c5a0c69716812ea61e98a95178e111c54986390d7e27ec4778a6910c62c3c41c8473152e2ea43468b00978f147c1df83b915222a0c41b8a930c722f1639a8baf97221afa59fca7f02de07e4120867f151a176c5478a7d03022cfc48c86910d2a2d3e46c89d90ba92cf653f849b152a125c542867f151a1e042f4848709260f4c0b7840f080a1374286841103e22a5c41a8a7d0d2e2c3c5498a690c722cf23cbc0d1044a05dc53d80a900362c2c07a816f14fe07e424d857f04821e5c3424b3790c6219c23987d307951e5e0b78a7f03f2126c54a8497150a1e04120848709260f4c5408b3514fa136c54785db0bd22cdc3cb8baf152618e45a786be975f07e44588a9716722d065948b0e966f136c0fc8409088e09cc549868d0c722ea435c8473159b280456688628f2f05bc0fc8b3514fa136c54a8a8f0c962a4c31c8b368c972d0441a417794f605bc068822514fe07e41208a8f0152006c5448797079a0f441f98baf152a1a04251868310e221b44398a85151a17640bb864b095e130412784bd152e2a1c403889b0f0a1ea45488bc18ef22d8e3e18b2396921aea3cdc79b0dbd192e54481770c962c8c20d840b0a0226a447a8a010d7e186c31c882d905a2a4a591cb23135223d450086bf0c3618e4595c83715252c8e280843915261e9e402882e8c9717e40b78a7d03662cac5498b2d0a0226944d488f111ea293c5008b2308921014541864b0302246446c89d90baa1a4435c861b0c6a2d8c0f7464b8bc2179c35c864b0d1a1e9c5484b2396ca1afa0bbc1f9150206e40bb84af04e609bc357814116462a5a0bbc16f03f22a045978a7d0bf20fcc5e38939127623744708a45130e27745e083cb07b205dc28085d51352199c5d5c8f517552f060b781f9165e29f40dc85f908e62f145e0868d028609c25e3c16f03f22a045978a7d037217e4106820f078e11cc2e88667030a246446c8a4317822f163568272978729d44be4bc187e613bc2758a97150e140c4d089a911f623d45398a01110e222435c87930c721fda5d7ca89044a02a400d885b094a0d240798903120a2d5c58588d911c224dc4c1891d175d2ee65dc8500977f02440074baf977e11ac5d74bbf97760f2c0c284730c5a179c4308bbd95721afa5ddc3c707b208442808bb58d222c9e4d586bb11ee28123cbca8902de03441128a7f03f2090454780a900362bc454a8b970f2e106c1f184a508ce2c9c5da85d70d0a15fc07a8903120a23644708937123a08442e8866d030a141c1f08bb993562dac4304bb582de03441128a7f03f22bc45cb83e3094a119c20d8a85152a2a2412080a900362ed43c08bb7951a19fc2ec4bb5961a12e41278a1f11de29a443188670cda0f841088bb387962ec649d8a47130d2c362808b99134623bc5348863161a219a593c16f01a2089453f81f915e229ec12080a900362c2c07a857f164e22b62eb86848f2f2a3c544816f01a2089453f81f915e22a5412080a900361e5c2eb86850afe03d448188d9126e260c58588ad08d612e45d7c24f04220f2c33683e110c22ca653488ef143f27ec35d48ad8152006c112857f01ea)) (q (ReplayFast.packedGroup 6 0x29ec14a82410cf22a3433d8a950152006c58580f30f022c2453488ef13460832584c86710c60f842f38473161106060b780d1044a29fc0fc817714f60a5412086c30cea176433c8a8d0cf62a54054801b14fa2d5c079878118522a040c08a97161e29a447789a3174d06063c0801b015208940bb887711662a445d389a311de29a40c08b99171d30a659781ad16b209cc1f18a4d88ea0f4a350c22514fe05dc0b780d103f229ec14a82410cf22a3433d8a95151202a400d8c2918662a443ba86a1152e2c3c53488ef1346293461ac4c10a05293611280a904191a861128a7f02ee05bc06881f914f60a541208679151a19ec54a8c3315221dd433a85d90bf202a400d86a1186a2a4c21c8c37161a12bc25c8b6f0b221fac4338a4d10412c362808b0d13562dac5e84c378c7617245454c35827a1ff441a8b6f16370f8c23a8b1a8d43089453f817702de03440fc8a7b052a090433a85d90d4219e4546867b152a30cc54887750152006c5408b0b01e608344d188ef14d2219c43183e110722e3c2578bdd113930ce0bb85cb8b9629ea5b7c6a1113a11ec5b74c31934611cc617c8ef14d2218a616c9a1185729d44a64c29844a29fc0bb816f01a207e453d8295048219e4546867b152a19d42ec8a890152006c53e8b570c8603cc1a487811852172c5488c2b15022e9c4d188ef14d2219c1f08b8f161e0602615c1ad03de05941384c29952a2a240b786a30d42184c5408a9716b2130420d83e3161a119c2524c0f8422303c2ea4c278832309654182e3150d308e2c2855e98232bc42508c1098430b441ba4c1f906221ac44d4b5591ae237c46c88e1123224ec5aa4c1d91be001a60dc161041f2de427e4177844a29fc1078a89093605da60ac4d709ba0f4a606c55f0ab21c0c29e4bf78e8621325e8c3c918352ac60038211181a237a3cec79d0f461b7a1c2cbd10d7905de54a822514fe05dc1078a8904fe2a041478a7d070a2a3c054801b15612f5e243849307a5250647689409563305446c891915621aec35f86910c5a2fdc0c289dd078e2f5a558cc1511b224644fd89fd13fe23bc47888f314d224bc48982a715620f140c285d1042224ec47088df000e01940938160982b235c4ec800700ca049c0b0891311e627fc35d86bf0d222fda558c2a7182a0f84430866d042224ec47088df13ba001c5fb8065156130561e58185130e17445ebc8e112760842153c3c717ad083e1c2815502ee2a3c11280a909f630540e082a7048608344d488f514021aec35f8667041e303c5fb4bdf948e27725b9cb730d7d060623584b9126e236448c817f03020f842e8886710c208443b48941109a23b45324937926e260c1088bdf0795306e239859110c130663d484e70721305e1b0831e982b089453f817714fa09ec540801b01522a3c5d38c13935223d45008c07980e1a5435d4c118ffe2ba21c2c225151e05dc53d80a9003629fc13e8a8105262a24146838514f92ee62608b5f17711e6e3d0879a981f2774606ca471275296652d8a5897c72f8c35d4c0b952e30263d487ca97c3260c1e54385870a1afc50088f51352141c281841f08562eee2358b538796260c4c388d911c2246449d8b52870b18b40e783850a0e27644ee89a911b2238447a8919127628040c286bb049e2eea5a9cb5303092f6631685e7176b1afc3d2cab910cd0e160e78bf7176a141a0bbca8f02ee0e143d2459187c2179c0c2891911b2260c4ec83cb041217521c2c01b015208940b780d114fe07e41208bef092e2a14243849307a603a45468c0915022a5453f867f0bb2302c2fc83f3070a2a4c31c86bf13f627f44ff88ef11e223cc534892f12262ac4032800711ae237c47188d911c2239448c893b13be2f842e885e70b220842558c161024e091400381db11ae238c1ec88d911ca24644c48bd88b2311cc4304385952a29fc33f85d91816111c4028ab116d2186c30786090c16191435f8a8b13fe01f4479891302c204840958a8709b2147c20c83850b2216a2605c5f902de29f422281b303da07c403186490c8e18345498a8b180e27f44ff88f111e6259c4898a7d088a0584093812b000e2a1c46b84d911b2106448c82cd05c605fc54183dd0e720c3a604c22514fe05bc06881f90482125c54280e9151a19fc2ec85f9090e124c1e983f317de2a54054801b09b62cd40dc8a7d04e609bc34686af02422a5c5af86bb13f627fc47788f314d2244c43083e10bce05845fcc18500ca2eae48f8b3d9582001a4a8c8f512a11e96547817715122cf43d28bab0d7e280447a89a90a0e140c0e5824b17f12eae0e781cd0a0e2fe44d4824d17551e9659e8a8f1512089453f816f01a207e412080a900361e94546867f0bb22e9c2fc89a911ea2804603c6bf0d7617843488181180b175448c8a5b13b11e9659e8a8f1512089453f816f01a207e4120817717de02a400d857f01d22a145cb868514fa05bc2ed85e90302246446c88d7000e049c3d28c0383de10240fb4ba7974e141c28185d104120f641fa818107962464600ca5b13051e960318bf88f3f1e943cf86de974f141c28183d908d62e9a5ffca5b126d2ff604f8a8297f3058448988f3134e27fc2818bb3849e1aea59eca8f1512089453f816f01a207e4120817717de2cf45d98bed15252ece5478a89044a29fc0b780d103f209040bb8bef152a) (q (ReplayFast.packedGroup 6 0x90c0b78b2d14f629fc53e828d083605bc07a8b510bd22c3420b81f081eb0f6400d817f123a2384482891911b2260c53d8a7f14fa0a3420d816f173a19240f881f7163206c430b808f079603d44184b2d851a2a2420d8a93086e2cb4541809903ee17a430785d896a3176432481b303e103d60078467014a0f4c07a87e10afe22b2598c08516611b3646f8a7c812329ec54080910d992d0e3c787c2965f04ec00747a7810e2efa048ca7f04fa2a240b78b0b14fe21dc20d8a8915262cbc21a809115051a160b68327026a04ec325c2bf001d024611c827d0d0a024434088730f4e1762048c3d1079a12941d8864b0bd217640dc860904e609c420681350276003c15f80910639192e41a84110c951a1611c827d15e21a145a888350c1e18245a1827296a32f7430b8611168711d427a814104e12cbe5498a7f04fa106c0b78a7d161f237c11285d8961b17a441a4b0b883610e421b8a7d15062cb404c81ad16151b3654b8a7f150209f420d8a8904721b3421c81cf15262c343ff88350bd2176427786af037209ca586c23904fa2a3c5788b0d0d0b1a145db4b0d8d5e1ff441a860f04e612bc5fd46858afe089434246cd94fe2a0413e841b151205bc53e8b0d02de106c13e8a7d1526237c2ec816f083609f411c8a7d161e2bc433f86cc961f2cbc0d58b4303e12c365968437035a2a0c04c8b0b968607da405c89d113e1c4c40549338bb2237e32488b3835a07c2366c6a10d091b1e1be87c30d8725f453a8a2a8d432a4c2ddc41b044b17a42f8883681e705bc06881f9044a29fc0bb80f3052e090433c8497151a2a1407485918b7629ea0c0c13d088e2da2079c17703021b3407941c387e62e5a079c6c702de07e41128a7f02ee2a24079818103862a4c35080a900360344120867b0cf219d454a8a8d0bb203a42fc8a85172e0fcc361859117722a5c4598a910eea2e82361c22514fe05bc06881f901e605dc1208679151a03a45428b9707e619d42ec85f90cf62a540c086c30d8e2a240e18a930d4202a400d8a8103722d4413884af09de04842808a9713462d7c4778a6910c20f842f38bf918351b1e0b781f9044a29fc0bb8a8901e606040e18a930d4202a400d80d114fa2d541488007048219e433a86c7151a17640748a85172e06cc6018b5900c610145a88a810a0e049c5f346a181a2106c21c8a7d0522090433c86750d8e2a342ec81f101d206cc2e3cb971509070e0c080f3151205dc1128a7f101e22ec4578a95152e171c148828114fa2a042608503134226940e188fb11e229cc49786a111be2fa2350c1811512089453f81770b8e22bc54b828115021304281829114fa22ec54a880f0152006c58545c781e62a240bb8181118a2a444578a9711762a541128a7f015207e400d816f01a2090433c8a8d01d21dd45428b0f172e29a41f988ef1346141c28183d9177508361d38a868303171c540820d01e62a240bb822514fe1a8454b84c103022a4c21c8501134a23c44978b5316d62a542518a8501d22a3449984c116192dae079820d0b8e2a040c08a93151210e43508a97098214044d288f1125e2dac5a9c177048a055c0ed863b0b6716cc54541819512171c54086a1152e13041128a7f041a03cc0bb880f16a614044d089a511f623c4539892f11be2dbc54a84a3150a03a4546893303012dbe079820d0b8e2a043508a97151213044078b530a02268447d8a73134a23c449788df16d7306c0e1c9a311de29a44d088fb129a070a46fc2250152006c093824502ae093400381db11ae236c46f85e111b223744708919148a24ec0c283c5078e08442e9866d16492d4e4078a890b8e2a043508a970982089410680f30152006c20f842b0396140c4d089a711f623cc539891302c22d4c2398127049a001c443888911ae236c38388d911ba246452281850b9e1fda585c9ab16d62c2a586c43918351a86112817701e629fc3508a9509462a140748b0c926701f42dfc5bf15150a9e52a8a031265070e11280a9003601940ab81c3000e098446b88df0cce2364470891912760a9c10846a190ee171c5408a89044a02a400d86a108d612e45a983d907c22e7c43088670cda1d0c426821114c62d5e4fb893e8d4305dc3508b0d8b5a2a32585c41f08562d4c2398bd1054e173c4918b15161323b452046a181e62a241128a7f0152006c0748a85172e0fcc3508a910eea2e642818c3116a51a862dc81768b8f08340798a8902ee089453f80a903f2006c0b780d10502090433d86790cea176454a8a8d0d4603a45428b9716a212bc2778a970a06268c4778a69161e1dd45f58a9100fa0a562e38a8a841b03cc5448177044a29fc05481f9003605bc0688a7d16aa0a4400382410cf619e433a85d9151a190c0748a85172e06cc6018b5900c6106c205840516a22dbc5408a97024e06062608c1a81e72a240bb822514fe02a40fc801b02de034453d8295048219ec33a85d9152a17e43508181041a2c2454b84c101e6107c2c88b5f10c229a447789379346140a079c22514fe05dc0b780d103f229ec14a82410cea17642fc8679151a19ec54a80a900362c34280878113462a1407988ef172e240c53483f311b22f4449b4b0982de29fc0fc8295048219d42ec85f90cf22a3433d8a95115e22cc5498a9108721dd458684b90b222e82106c22514fe05dc0b780d103f2) (ReplayFast.packedGroup 6 0x5fc340868312322a342ec88d901ae03a444e88d713062a144fc89fd13fe001c1e588fb11e223cc4a689c1122628c45f38b5f1516027c32381f317ba0654540812704b12d7e31a873300d2308c3e345c5883617145acc0e7174e2a322e2ca7d07b2106c079801b02de29fc0bf86810d06246454685d911b2035c32482f3113a235c54089f9000e2d645af812711f61712603cbef01ce30062d78a8c97df2fbc53f46898ffa2a5a0e1ca8f07b2006c54a81c3044603943458a850d1210846008c2d0d7e27ec4ff8a0111de23cc47a8a69146226a42818c070796260c4c3898911b22384472891914be28340c185d10bce219c4308743109a2a9c43d87c4980f2a542368861102e301c3e24c2d8d162a3c614c635181716ac5454c07895e1e1423384b3096212d45408a87152e0e6c3588153113e0e543af8856980316bc548468984461a225fcc5e10d7d2fae1fa88b388820f2c600899483872a3c17c8a7d07b2106c00d816f14fe05fc48c88d91306070c33f85d9113a27fc50088f311ea244c4d488b308420f2c2818be7895e12cc25a8a81152e09ec0d686af04ee07b4090806302c122ce1ec801b02fe246c46e899708820fd4281489d94fe29f40b786bf180e186c540827b1165083650088f51352140c258820d11392d86034855d009205820e1c3d9003605fc48c88d9130629fc5478a7d083605bc54680e9150a070c5498b6108422a041e584b3166e301a0e1c3d902fe246c46e899714fe0be440781c308812d865b08bdd84f607c45eac1ab172d227625884b518162a1a07dc413037d03de0488a89150603dc11180e7113a2a0c21b8a93151a19f42ec841b01f52c4e368879896232a0c21b8a9314fa19242fc841d07b2106c2f08183123223644c189d914860f2c2ea85af15222c4c424c4b50d1e21242818b1116ce26825e8c161177f2f3c35d4bbb9232248446c88e9130628fc5524bab8abe15740b085e500922e065d58182954b237c1e5489d950610dc344ca9308361a2207bc4371526107453e8a8f07b2106c079801b02de29fc0bf891911b2235c4c183cb01ee1a043418a8d0bb2035c324800700ce0bcc54084b3024e2d640b0889d14cf30ac48640f787b2107400d817f123223644c183cb124223a451f8437151e2a5407b86bf11bf27ec50088ef11ea29a44d4850308da2f5458a40f787b2107400d817f123223644c183cb152a2a3c49088e9147e27644928a7f086e2a4c53e841b02de178407b867f0bb217e42ea8845162a299c47d894d154a2a04179c27b11bd03de2f083d9083a006c5478a7f086e2a4c53e80f302de2a3406b8b55150209ec179409188362a2404880f708722e045494bb98a0630b412c4b8192a22e045d3c67d01f617625cfc3d309d60e3a5c7c6d70a5e281c52d89ae9703088c5c0495184461a26112868884770f2c476898c81ef0244544823b01ed227612e825f008a001c46b88db11b2237448c89270306173c0d245c5929a097a07bcb8f14f629f407b8a8301322a0420d8a8f01e605bc5d3867d0b8a17645488b9f12a22a4c5dd84af09822a5c5dc88ad11392eee21083d90d712ee631a8bb78b822a2a5d3ca83151e2a045d38a85076229f404c822307b2106c00d816f151a1a1c06d85d70bb617a40c181f31232236446b8007007606fc2098324974f29f404c83d9083603cc00d816f01e20364546867d0b8a17645488b9f12a22a4c2108b550bc21afc4ff8a0111e623d451889a90a0612bc260889d152d25463248b5916be07cc28181951352254412e4b9f8c12184c0f9489d913a07cc323860d151622843998b9d8f0a1f1244ec61710da22725c7c223171e1a2a5ccc5e10c3e2c625c7c5b114f52bde54b8af7150d2e06112868696df119c1e940f781ee2a025b4c5e10c3a2c6660281828d73140c5c486a18a06268447d894d01e6006c2f0818316aa246400280a711b224942fe40f7886e2a4c20e8a7d04460f6420d8a8f01e6006c35085d90d0e17e4324857f16b22d7c5b48b190bc21ae44fc88fb129a097412f80a7008a03dc5b5c0071206296c46b4b198036060c48c88d9124a260c4ec83cb1632253447d89f90d752da6079801b01b22d5428185e117012d7e2608b1296b31a5c589cb13152d2d560c1891911b2235c492898313b2001c1e584b303462d4e616850296a329d44d046a1886e1a820d1c4b303462c6655285d4961f180c0d245fd84b2097c2fe81a483471a540d1825c96171a5c2608b190d7508ee53e8a7b05062a240b7823b16162a4a325c1350c960c9a586c6bf155f2d243e148ad96921afa256c8f314621f1a254c4ad079e12a211dc16f083629f453d8283161d024653f823b012116ee19d8a8681eb296c5034091951203d421c8a930b76176420d809101f721cc5ed40919512024407a8b0d07a20f34547841f038a073c21c8a93086a2a0c2dd85d903960f6420d88ad16d215fc3228a8b094a29ec079801b01a20d241d880fb1206241446c88e111ae260c48e83cb030a12cc2f28b510f4e05b40908259155e1afa5a8c0a516a6001a586c1c5039e10e45498a8f0b7617640798b2d152e1ff420d8b0d0c122d425a9c6bf13f227f447d88f1129a270412c80490ab12d463fe8bdb07da0f4c23d847511392cb634b84c10d722c66557825c961b106c41a40f594f629fc53e8a890122)))) (q (q (ReplayFast.packedGroup 6 0x28041d888f311ea28c44d481690d722a1c19c8c3f18251ae661e85030f0a1e3c2578a970d621ae445047fd8ffa24ca5cfc317057a2e7a620c4eb07a530fe3d887b70dbe0b045544c3d8a061f143e184b10e561c843b28c3b87961b5c4c48c39944e2832609c39509ca13ac5edc49f07a52c2658483ca96a32d444be48e191c22f62584c98d16121f625ecc5b114f5270e47989c291c3304c5488a8f15122a5404c84351506073c20f843914f61dd435f89fb11de27445348c3917b22a4c1ec841b02ea03c44338863150a1f341d8882f17b60c9419384150e320af4160880d07a61b7c43b84670e7e0f2c4c1898711b2238451c8a5f0fb2213437886690b0d28964728a2498732a3c5448a950132073c6098a910d7e27fc4798a310eea10d45418439083e29ec04887a718722a045ec80f1150a0ec409c8bfb0f8612bc25e8785150e0ce41ca4bd98036073c35f841f08720f645ec8bbb030930e63d380a5010e2a3c0e78a910d7e27ec4778a6913a21dd454981c107b2106c0b780d1026a2edc53f817501e2219c4318a850f9a20bc5ed8933076205a461c40f58fb21b5c07a8a3898732a443ba8a9318722a5c3588bf704ee13a45074c39907e20f441d83cb1306261c46c88e1147227243ec85730de2161a5fbc4f10d6209da5dbc27d01f52b060038ac113112a7e1ca8a86941f1fec3ff82f707a60af418f4933882e06f235cc7ff0ffa06f413b46858fb2219a07dc215048102660488a890d0a2f7453d8a8f0d722a0c1ec801b01f62a3404c8a8117de24cc4fe89ff07ea03dc26088f111e6260c4c28a4f1462236446e8919132a29140c184410b9e17842f389510e662eda4a8ca0f0f89192e46c89950881026653e8a8301322a3c1ec841b003605bc0688283123a07dc0f68a870c3606b435f8a0111ea26a428183f509620f2c4c188d9123226540c184410bb6203c2e0865e81f729f404c83d90836006c0b7864b150203ec1468a7f01e22a141d88327057a0afc1608c2d095e130425e8a97150e2b8409b86a081f705bc20d8a7d0c962a0404c80d103ee07b4307895101e22a141d8816d064a016407d495187b2006c0bf891911b2260c07b8c2c8c970264068828312a207b453f81a901e22a141d8864b02d9283e40e8707153124ce00d8c2c923b02641d28b649137226c54b46b9886e2a4c53e8a7b07b2106c00d816f1846247435c8a8d141e0a0c5408bef185a27fc25784c1097a23cc54b8a87146224cc3c287c50b821cdc5454933984624cc41a883703e62a7c20b87fb0fc21f7402c805d0dbe0f4c1a18398941f10dc5498a7d083605bc0fb89338c92176235cc4371526107453e83d9083603cc00d816f141e0a0c1468a8114fe1ae406d80f709822d544c48a970bc22394471800700762a7c32e8a8b0e6e24ca54fc83503e6105c3fe81be941f10dc5498a7d083605bc0fb864917ed24ce00d80db0d7e27f44ff88f111e6270451887c5160a16142af855700de1c240038a9f11cf239c4fb8a0e923b10dc549841d14fa29ec1ec841b02de018c04d8b311516029439b8c39123a24cc5404c3994fa0a0c61b8a80923b29f453d806301362cc454580a5186d241648e8a47120930de079801b17de2d544fe85e10bca30ce47889c10abd30c632a87df0bed30b659b8bee984719543ef8836982716f453d4c078bca15625fbca7d086e2a4c32a85d892a30a0c44e82408d0b02445448a9517ba2a3c4a8868514f52fbe35d86bf0bf61a442f08b1896cb0a0c552c14102d91a1654786850b6316c4546468594fa006c552850316ca2a0414183d9083605bc06880f10eea2a145f78bf7150602641d8868497ef106c21b873715262a2c04d865d03ed2fbe3e38a2d146223bc4798a6913fe219c43186bb0d7e179c2fd866516312f765ee8a7a97cf068c1e54bdd8b7a2a425d3c5db0bb12d961ec80f7098212cc4c1898711b2238448c8a5f030617442f085e70d7e27ec4778a6910c22fdc4334b5994a22702552ca7d07b2106c0b789a3135223bc47a8a6914021aec35f85fb0bc2060c48c892111b223a44ec8a3f0baa1a443328a81162a0a0c5b2495194fa29ec1ec841b003605bc0688a7f02fe0a3448c824111b2260c44e8a8101ee140c00d8c12913b11e41468215166207dc0f685c5835206b40d5800f0bb20f4c2f583e9007103de1fa84b30795024620d8a89012203dc21c8a930b8a2d645f746a187360e5c1ca82e3066e0f4a2e2ca8f1512024407b81cb0b8a073c35f89ff11e6244c0b084391526107c1ec841b152a2eec44e8951014e006c0c286830d4203e244ec903120a2364470898314762a92350c77717b11a0e3ba8bd88b8b2a4421a8a830396073c20f83d9151e070e00d86bf13fe083447983cb122626240b088e5014e238c0038129150e1eac1d387ca81ef2a3c544809102aa0f6420d801b02de29f407b81c310b6301c54885c515261084341822301ca039c0698a8d0cfa17642fc86a116be2a2c399889c96bf027c32381f703e606b4152489d8c6a1afc4fe89ff11e223cc4e08a4f122628c43e287c70e822d8400388d711b6238c46c88dd11ca246450e8a451312060c3c183cb0bce1b4425a87f915451a862108a7d07b2106c0b78503135223d450086bf0c3618d43508a8b1502027c0d681f28d07108453e83d9083603cc00d816f14fe) (q (ReplayFast.packedGroup 6 0x6c0e1822301ca034c0ba82a9150a1afc4fe89ff140223c447988f51382244c4d481610a0604841798a870b320f2c4c1898911b223944d788e30bfb001c0248ad1181516661cd84af0d7e2a4c1ec841b08ce12d454b859911b228e446f8a95093e192c1e9459991ae001c01d86b117ee1ee43fe88a083872a3c0e18a91039e0f642fe80630b32029c5e948499886244a2ccc063003603e448188d911ae001c35f89fd13fe23c447989c1122616640b046b993120f2a2fec0d5151e073c35f8a0111ea26a4281806303862a440e786bf13fe23cc489816113fa23c44e08243083e0f6400d82f30bf9192e3ff82e315da2b841cb45fd8b3216be003813311b62974483459980c62a3402485ab1516157439585590bca14bc0c2859913610bce09484b111c1070e21a8a83039e107c03183d90385068e1d38c08813f018c5468a8907b2006c53e82f31502300454881a31506022404f80931516003c0528c2d07ea03dc61b89830e66192a2bac3d90b5e15d20d1c06307b203cc00d841d034617f400280d3014e05fc0b083851232243434a88d911f624944c1894d034a03dc12c45fd80c6068c6008a91151a0f6400d86b88b5f0f6400d80e502fe246446c88d71306001c07b812717d115d600d80f9120a05fa0d1c41d07b203cc00d85e10306246446c88d7124a260c4ec80f7079616bc00381270aea068a2d7c005014e17f42baca6702c10bce53e8a89003605bc06882f30112024c00780fb14fe039454285af152229f40448093001e029404f8a8b05f2018c1ec85750d7e27f44ff8a0111e223cc47a89c1122626a40b0850307ea16c422087330abe14842bb85928b6326544cb88d911ba235c48d800703060124603457594fa0224049800f014a027c54582f900c60f642f086350306246448d88d911ba235c4cb800708820fd45f48577029204a4543839b06720d9c0678479173d0bce53e8a890836006c0b780d1150610dc54982f3150a16c453f80d30b5e2a44541806307b215d435cc6bf13fa27fc47888f31382244c60586838e6e2eaa2ccc8e5123d15d61ec85e10306246446c88d7000e00ec541841d13060f2c49088e9147e246c46e89e70b5e2a4421b8a9314fa018c0aa816f0aea05845f4890f122611b447788f314d227fc58a86bb152a17ec588863d0a921764051802d186115d62f08183123223644c183cb08ce00ec521861b152605540948a870b562a2c051861d16d200b44248593152e16642cb857509e2228444f8ae710d6215a251cb5912210bce53e83d90836006c0b780d101ca035453f817f04f603ec17989190482236410b88d70bb2001c32a803b03e2003c0d5802d07a60fb42fb420d951e2a2404383d9083603cc00d80e701ae03a453f8a85041a1ae421c841f086a073c5498a8309461a0c548483591422a5a251c3b3064a0c9c15e82c1172e105441a882f0bda128c3f446b9950a29fc1ec841b02de29f40bf891911b2235c4c180070d722a0407b8127154a2b0601f8bb88d7309ec5ea81ec841b021c0748a8501ce29fc06b809107b22a3c54480f3003603441068a910d7210e420f81cf0d07283c35f8bbb0d060612552c3d9024e058448988f313fe2fba106c08701d22a1407380d701220f645478a8901e6006c06886b9083e10d40e78a8300c62a3c35f820d150e0ecc3d587ca841b27fc479891302c2083409488e195820f2a35cc06314fe0f640b78a7d02fe246446c88d713062764003803b0d722a0c04f80931516003c07d8a8101ee049c4708bee941f128c54a48e193f227f447d88f1129a270412f82590d2a1a4402685d516d2301a07dc27b01f51ae61ec817f123223644ec8983124a29f453f841b02de10dc20e8a930b622a040938161121a244c47d88f3129a27fc5fc8be68b6309ec1798b970bb206ac32a81f0810f29ec04385b08b7b0e945524099869e1f0a043ca89151e29ec04c88e1010e16f45488435150610e454981cf038a107c0e080d1141e2a0435c8a8507622cbc11182a302da304c0a28a86965f2a142518a7e8d732a0435c83a518262a1a35cca81083603cc5978a8701e229fc35c8324965f106c25e87790a0626844d189a7064e23ec47788f3055625344ba8a3106a609641b787c2941f2a3c5078a90965b04d45974a0f87b2106c0688143165a03c435f8a8513fe28041d888f311ea28c44d485b715160c9419382bd0582283c3c28715187a1b7c623c7b1150d283e6228a87187a283c281878f05d20bb42578a9707a61b7c3588853113d311617186a109ca0f4a507c369187a140c3c784af152e1ac4450889f10a2283a596c14314fe09f40b683b1074a2bc45428a870ef22cb43c28b0c988723cc61fc9ff0d7d2cb661f8503095e12fc54b86b1165930fe4d389a911e623d45188a010f861af43c7868d152e13bc596c7ff1141254e47b895291d7001c47688ea810f29ec04385b095a315642ae86e70a5d021e5448a8f012229ec04c88e10b7a2a4421a8a830f4e073c0e280f3010e2a0409c8ad101e22cb45428a970762304c54387b906720e5424f84e6982712f45fd4ad194f61e9c09c816f01a229fc0b58169048203245fd84af098212f454b8ad1150d1ece3d98a968d730b8c5784087886a2a0c04e8a8b0f4e021c21c8a93039e107c0e083d902de03445db813514fe03c435f8a8513fe) (ReplayFast.packedGroup 6 0x310e5df8162841b11141064c41895e12f4137c26f15010466245848d0d15009e0138118844b08945494c3d828e086c272827491df23bc5434ac1958212142274bbb9776147a49ac8f7126930e6223833a986f07f40fd88e09623066c58849df93be1752618cbdb10c509c61388a80985b09cc5404a5394a62a4a614c4bd02562fa25fecbfd14f9306e0cd862703b523963bd88e49813039c46e4c078f9a17da5fcc9c102c52fbe0ff822c965f002c5974be793a628cc5364bdb907620f43fe4bb187962ec41094bd5867607b622181ec9777136c19d4bab95262a5c3fd871c8fc71f8c5494b978cce08b2529c45d14a52da63bd8b5f8a4a163a5aacbf502b52d4e21c820e965f00340504b118baa277c513819711c6001a587c1ff03f62b8a575c5251206163c4dfcad3137d2a965528ac18a3e124460a4aa78836141a552c445067529a625e850294cf10dc2834a538fc620da1cbc397150d290e46b8006941b039c505cbf502c5028e005800d0145280654384e518812766226845907a5270647b891689d713ac543498d812e0234007439387262a1a4c1c9a50a010e661cc8a8692fb098412f81971561258e0cc819711c123963e7886685cf23941734925897a04ac60d491b834e24162ea892714ba276a473c6d711ce001a341c83d10c116062c08682920718ec397855e85930fc416448ed91da258a47ac889111620ec41e88f38fde1fb43fe48ef866e0e3a107c20f02c523a625e825e91bf270c52943a187422a4246ecba902c52366013800e91430224049800e83e307c453e47fd8baa1b5c61c89de8d0714842fb867d8f9a219a2fec28b0a3d16c6354889e8b57227c54b45998e1e1c142ae45798f020d6a2bac2cf09960df2228c32b098a0dea1cac32d06f50cee242849107a50bce24a848907a6113c0f642e7941a1b5a152c4db088e147a132ca0b0dad083622883d283db136c28f41c38f861f1c43388630dfe1d2437280f4813f19f42ec40918d2e130412f408b811602540074087951e2a240438091039e072c04f859881ef23a4490409f9512024421a8a830396073c20f809f041a2a34547808707b2106c00d80d111be2a4407b80e501a62a1435f89ff140223cc47a891313520584281812105e62a1c1cd8327064a0afc15e82c105ce0b8c62282e50712003c36f83d30af2086c06740f78396073c5e980a700360f640e786bf13fa23c44e081cb151a03dc2e785e50b562a2c2af85590e4201240bfc53d000e26dc52e88da81ef2a340c28919123e236447288d7136217f2048c09f041a2a3c544808702aa0f6420d80f3003605bc53e8091150203dc11180d3054a30b40fb81ed07ea183c5d38b5481ef2a041ec80f3003605fc48c88d9124a260c07b81c304ca00145a987fc84cb070c1ec801b02fe246446c898301ee235c07985751582001a0e1c0a702ae15d2048c08711be29f404f820d0122106c00d816f01a2070c53f80e501a60994542816f083629f40e18a8915222a3c546815507b216c421b8421150622844fc89fb13fa27fc50088fb11de23c447988f512fa29a45278913146226a40b0850311ba2a1c19d85db0bce0e541e5898911ca238c00380690d050e5621b8a83150a054c1ca433b951210dc541842102de2a341ec8183123223640a9833a91bb12fc25883cb130626144c488d911ba239448c8a4511c628340c180070b9e17842f3804112a22a9c3c487c30e8e0de2450cc290d7d16c653e83d9083605bc54985b1095e0fd445089fb13fe23bc4798a691226058448283cb08ce12d423684b1152e2a1c48181830bce218454a849f07a606ac3ff81f3083219741718aea9207246448d88d911ba235c4cb8902920b260c4c488d911ca265447189038882019c00348a187ea240a2d8cbe90a0626a447a8a010d7e1aec2f085fb0306246448d88d911ba235c4f3800700d218f2132c08701a205bc20d8091013e29f40e18a7f01ca2a140698a8911be2a44547820d151a006c0ab82650a060fd448189fd11e227044fd88ef14d22a241ec8a8f04ca140c1fa82f302aa16c45498a89086e2a0c54383f5024205bc20d8a7d0386090c1ec8a8f18520cec46c89190306176c2f385e5072a0f2c4c288dd120e04cc02485590d072a2c5af85d8872b12bc25a846d152e21843dc8a95093e1a8219dc39b095e235c4c18007079600ec25a8a970d621ee445086a1072a0e5c15e833906761c6400786df0a6a00e22d8c9ff11e6244c4fe88f11382203c4828c0b07b21a0c2d88440920b203c53e83d9083605bc30d85e103e6060c0d589191776236454a89830796119c5ed490394fa0f6420d816f0d7e186c2f081f3030606b40d5891911b217644c183cb08ce24141e987e7106d099653e83d9083605bc4d189a911de23d45348a010d7e1aec30d85e10d1a17ec0fb81f303062c640d6826512322484347866511b223a42ec8a9711ae28fc0038129150e1ee4450889f120624166148a929207203c58a8a950fbe214457348df841a30023fec25904be0fe458745c580fe05820e1c27b01f609040fb81ed042e171204fc20d151e2a24043809100c6027c0e781c30b332a042cc8bd28c9726342ea88ed13c516661ec801b014e049c00388e311ca262407b8bfa83872a245478091010e083404f84351506073c20f84390382018c546815507b2))) (q (ReplayFast.packedGroup 6 0x2a4c4528a94917b2a4c54a88bd151122ae5448a9711562a52453ca91152e229c54a482b90562a4a460ca91152a230454448b595222a5c45a8a88917f2a4454788bf152922de5448a9511862a3a28ec51d151121de5448a8f11962a4242dca89151e22dc54b4809901e21dc40447bb901e216c3dd84fb0d662352165c3490595047e1a4822302aa15fc08f4137950e04dc53d411b84460d242bf815502350a8611186b30382090c0aa82a08553088c3598155038213ec154480d90ee20322a3c5490a8d2b8654b8ae1150d1fa642d87e887230e445434ae795262b9c54b485790b6215a42cc87710b1228e4518a9695d32a5c5438af9151d08861118220894f216c11184fb094d087e1118243043d0876121822304390a8e3598223038213ec12182a290eb2a5454b8ae9150d19065438a950c822a5a120c24114fd0d0e1a18a86868f0d241a345bb8b762a121c6c38d150d0e2e1c58a86867f0cfc5424339950a0ce4543434186822a1a1a2c345150d0cf619e8a84871321d454a4387870e2a1a1c1c389150d0c5e18b8a8286ff0dfc54342e5950e0b9454142f585f20bd218ac31515050e061c18a8685e30bc454342eb95060bac54242ed85da2a0a1b4c381150d0bde1b482f685df0bbc54342e985d22a0a18dc31b15050c6618c8a8289f30da4121887709f106fe12181be837b07040de44ab8446216c1a484aa89cf2a5c2738a868953216c27d8223069212a2231c1c109f60be42314465901e070427d8464891b2a542468a84890b2a142428a88866f2a1c19b8a8489132a542448a8889bb2a2426e8a968a13142454444f789f621dc12184f689af2a2426b8a9689a72a1c2698a8889b32a2426c8a8684d709ac54045118a222a22287c50f1511142e2858a8889eb0da427d887709e913ce1b484fb048613ca278ca97150213c454344eb89d62a02274ca9709d22a02272ca8109ca2a1a271ca891502138c54b44e19512138454b44df95122a0426f8a8689b72a2426d8a8089ab2a2426a8a808b23164454745358a6a2a32298ca8d0a622a2a2b0c561151514ce2998a8c919b216c40786b310ee1eec4664afd94f62bf45434327864e2a0a418c831152507de0fb8a7c83e707cc53e41f583ea29f257aca7d151e2bd453d451f8a3e2a22419c833152520be4178a928acb159454548039526200c54a45cd8d661eec2a4857f02aa17321b3c36715090236545808d150502765458a7b013a2a0a0b2c16514f50256545809514f907960f28a7c83d707ac53e409b951629ec04d8a7c811f29ec0478a7c812f2a2c04b8a8281272a0c0498a7c97fb2ff4545416b82d629ea050c1550382152405043c186d21eec0aa82f906920f022bec57f0af915de2bb8a8c8377070412181ba823b0d24111857f023905b60b68a7a84eb09d4540427984f22a0213bc2771501064e11181928c8b2a2c3228a92836f06dc54041b983722a020d6ca81035a29f21afc35f1509125e5448a85092e29fa24eca7f093a2a12507ca7f141e2a1224cca9515121264542435d86ba2a12088ca85022229fa087c10f14fd0ec65428a83076229ea1cdca87150a0e6c54143b7950a2a241db8a90876b2a2453d83b515090e765428a89073a2a1a08aca85022a2a32085ca7b02162a121cfca8514f60e7c54343c386d21eec27d815506920f0a089ca8d022629fa2d6ca8d0b5a2a3a083ca8d020e2a12080ca8d020229ea086ca8d021a29ea2e0ca8b14f6170454645c3951a2a3c2e18a7a827b2a4c09e8a8e8ce72a3c3398a948d032a543408a7e8cf729fc54a867b151d2bee54a8afb151d19fe546867f14fd19c65468671151d1b263648a8e8cef2a34547867715291a1e111857f0d661a1a33cca8d14fe19e4547468b90b6088c359857f0d1521c64388a948d571aac54b469f8d3e2a3a357ca970d5e2a02360c6c1151d1ab63568a808d632a5c3588a8084cf099c540426d84da2a02354ca8f152e1aa454046a7951e1a9c54046a395021a8c5474aa9950e29ec5548a848f971f2c54844a589f6216c1a484a491a7216c35984fb0f7621dc46948cf90b6203c27d88770f76233a468c85b10ee13ec359880f11a10eae5438a8907562a421d1c3a315110ea65448a7b07522a1a145ca8915020a2c54748b195262a5c4588a8891932a2454988c9151d0eee5448a9107762a0a1dfca9114f60efc544429f94f62a3c14f8a888f631ec43db86de821f29ec0878a84906f22943f0883698e320fc1e54c6f8c7210e435f8a4f904627f444fca51149d226644f8411113131b634b86bc98d7058c0af807b02560e8a139c27303ea09dc062808a87472a0c1d18a8698d3193c32185d898cf01fc03d8a8b0cb3196453e4c65913e214455684ed106d318e03e816298c3213c3d6889e98bf0f740c14c5d8cae196c545807d14f9307e244849507a61ffc60f4c5b88a6111c1e942e383560b8c224841898b311540c481f698af1f443e788f298ab2514535892c93030b4c16888e691ef23dc4c04c5382ea08c20f7c1ef14f931460af8c4f946a24565018914989b08b411580df01a605cc470494d90c6219c41f883d0fa21f4c32548d9817a2362497c6710bb1192e32583ca91f718e435e48f1866e134c1c8417793f227f447d88f1129a24bc12d817703a9312e02980c7001d31260318324988b0c9418f802b0595) (q (ReplayFast.packedGroup 6 0x2a125dbca8515122a045ea8a828b632a0454785b1152d2a965438c3d15012a365428a8917762a020f6ca89150207b4541408b9516022c53e43498692311454145fd95122a3c2fe8a80841b29f41068a88914329f44508a8294f72a145448a97154a29f2497ca8d125e2a3a08cc6b30afe046454240a385f215240aa80a2913b29f45408a7b113a29fa0c0ca93151e060454446a1950a2a1c3508a8296632a5c5438bf715011e9e53d87a71505203e53d8b3114f903ee53f8a7d01f62a0227dca8114fe2edc53d40878d6613ec043480b952e203c53e880b15012e7e5498a95184629f2499c1c11265247653e8a87150629ec48e8a8083472a445438a9703462a0a2deca83150e29ec2de8a8096cb29f453d8a8716ca2a02366ca930d9a2a025caca83150e2a145cf8a80813f2a3404f8a94965b29ec5968a80848729f41218b94966b2a0453e8b351511302e5428c171505300e5448c15152d2f5e53f8bd71511300653f8a95152e2a1c6088a929747300c53e4b0395262c0c54745c78b8e29fa580cb01152d2bfe17c81c109f62bfa59cca7b16722a025c9ca91150e306454b47b78f6e2a1a3daca970f6a2a1a3d0ca910f422a5a3d6c7ad152d1ebe54387af152d215642a8a9690a7214c54a4895912a2a5a427ca95109e2a5a11ac23514fd08fe11f8a7e9123224454b480190022a4a44bc897152d224e4498a968ff72a5c3fd8a92842f29fc10b8a80904f209c54947e58fca2a4a3eeca930fba2a52435c86b152921a64348a9484d309a4540438f871e2a1a403c807152d20164028a928fff2a4c3ff8a96836b06d454044a194fe128454a47e195261f8454a47e78fce2a4a249ca89092629fa0c7c18f14f9061e53e818714fd062e53e818b14fd062653f818914f906460c88a7c831b063453e41b3836629f20d4ca7d03522a020efc1df14f906ae53e81ab15011126541844914f915062a08a8a8d131a245494af3952e2a545498af3150d1ee654387b9152d13b65498a97150e2a3c2768a9490a32a5c4288a9489df2a5c2778a80888b2a242228a7c88b729f4544845b1505112e549844b15051136549844d14f9115e54984571505115653e845515051166549845914f911865498a8308c229f20f1c1e314f9114e54984531511111e5498447151107860f08a7c83cf079c53e445f952629f422f8a88893f2a5424f8a8489232a142488a88892b2a5424a8a8895e329fc5788a9489372a5453f849b151121b64368a9490e721cc54a4239847229fa289c5131511122e53f848b1509123e54a848f14fd121e53f84871511145628a8a888cbb2a2c549865d14f90b0654282c115050b1e1638a82858b0b14541436186c22a12576ca9515da2a4a18fc31f15050c861908a82863b0c7454142bd95060af454242bf950a0afc5414325864a2a0a161c2c31505110e54484431505113e541844f15112ab65498aad15052c5e53e8b1714f511765498a8308ba2a222c9c593151906be0d78a7c836306c453e408994fa0224541408594fa021453d4219843229fa10dc21b1501085653f8215150104fe09f8a7a827304e453d415182a22a1a0a5c14b150d04d653d81351501051e543814715010536543814d150104ee53d813b1501053e0a78a8082930524540426384c62a020a0ca81150e050453d4675951e19d453f47df95261f7c54a46539516194c53e46559526195453e464f94fa193c54746a5951e1a9454b453f8a7e2a2a2a1c54315150516543814514f51e8e3d18a9095f32e8c54b47ab95221eac5434153950e054c540414394f6050c54047a9952e2a1c3d48a90874b2a1c54183a514f50ebe5428a89075e2a0a1d0ca8507422a1a1d3ca8715220e9c54143bd95222a0c1de8a7a875b2a1c54883ad14f50ee65448a7b07722a0a1d9ca8515220ecc541451b8a362a2228cc51915111936549864d152d1b3e3678a8e8cb32a2c32c8a8e8c8f29f43238a8a8c9329f43248a928c872a3c3218a7c8c7f2a2c31f8a8e8cb72a4c547865b14f9194654986511515195e5458a8f0cae2a4a330c6b303821524330465f8d661524407865e905320a4549411794fe2a3408b8a8486c70d8c542423d847a29fa1b2c365150908de11b8a7e82072a140818a7e81ff2a1407f8a7a846708cc53f410994fe042453d40fd94fe03f453d4105951a041453f45b7951616dc53d45b38b662a3a2b1c563151523566058a8c8b7f2a342df8a8e8b932a3c54585c914f50a565478295152116d654885b51515232e6008a908b732a442dc8a8e8b972a442e58a8e84ff2a24540827f14fd0a265408a7b05122a22142ca8915020a1453e4287950229f41438a8e85072a0453d828314f90a065408a7f05022a3a13eca7f150209f453d427b94fe2a0413d8a7c852f29fc5448297151d0a3e53f8a7d051e2a22149ca7f14f60a4c544429994f629f414c8a88853b29f4544829d151d1b2e3658a8e83d307a453e429194fe29f41488a8e851b29fc53e828d14f50a6e5478a7d053629ea0b3c16714f505a60b48a7a911b223454b450d8a1a2a22437c86f15291b163628a8e8f931f2454845178a2e2a22447c88f152d231e5488b93152d22be5498a8f115e2a5a45dca93152a22ec54748a9952e2a3c4548a94918b2a4c54888c71511230e5488a93118a2a3a45cca91152622e454a48a5952e) (ReplayFast.packedGroup 6 0x24ce30b89329aef137c54f444584fe111263dc6af18f511165eb844509b6147a089c14d001d041608281129aeb19fc2ec4d73835609da6b8c4df02a60e5a6b7c149001d31fe63f83569adb001429e4d6b97ae0fcc4a64d6990320c4a6b3c2cf06213596195898a9ac70e5c06383469ac30ab41894d5f9ab2357624a8c029ab712542448c03089e147a6acc51f1aaf12241064d558c7231b26a9c32500c6056a6a8c5f90bb132866508d209a9f159c2c64943845a097c61589429a9b14944728be70b1d29ce53a8a729a9705c41184d498b1e26fe4df855e9a8f2f5c22184dd0a3d35160ed81dd0332065c0b9817111c1350e3f8882294e729cc4454d418c6a34fe42481629a7b2a8418f832506920b0c6254d3b9a42121c1064cc589b2134c6624d3988b62ff45508324938f296c4e34d3788ee0d1a69ac6350d7d34ce03f80e90c6a34c60b18d2f979e31b2696c635070934ae0a5800e9a530224693c2e50649349635d8bcf02bd348e16982cf1875348664d851e9363289c4d84917935a245c6674ceb824e33ac2b94d1f80f6058a68ec83910c5346e085800e93c327842ea4d198fa6219a68bc19903b534461428d111519191e32385d89a2b31d435f4d1393123446242820c9a1f116c1924c8f80fa0a52490cc8f1241235e0ed8c1b03ba06640cb800711ae236c52d8a5d123229143fc88210fa61f440c24d0d8d662a32660c6f51981342e20d87eb167d31c635989898a3e136419d48e38332065c0cd800711b6238c52e8a27148a26246388b2498b72a8462d4d0989be0a1428f4d0787a20f342554d059566243a49fc93f13ee25c267ac29319e9340e30b88309a03275c4bdc9ad12f533fe1ab8cfd92ea243a67dc29719eb326c67a4cf985a60c4263ecc7d06f51a8e35185d899ef33d426e8bd699eb147c679c44717ad33c62f28023030933be335866304b533b619583568af30ab42bc498b93160f2a675c8eb139d33a64e08a7099cf0a945eb4ce5977e337a4b1c06312c5338e3ff8bd6968f2d1c0ae4ce1831207c266fc0e902c5337655f883508fe215a66dc12b070933660b981750fb1335e211831097c3296c5f04a4394b6290a66ac7fb1059334e34a8bdf8ae617545ef89c899a32fe45024ccf8256057a63ec37d065e31f2666c1f1032600a60fa802903e1330e26a8cc299970a24664c2a5198f1224662c49507a519864178b3f0fbe1982661c4db07a533063738312997f17a43434cbd8d2e133c095825e99770ab41ad496794a2259a65cc637070914c61608530996f08d46164bf7918e2fda65ac325082607ca659c8b90f953266031807d08920c921c5c2e5066e0e2c227831f057a0b041e98c990dbd32c61f886f7059532be26984d907a532b61798320995713841cb4103820604440074ca98fde192a653c22104dd32961c8838f0f3a0b041b3832111b3014c46c4ca386921bdc18f42c98dee0b22482c905034932862218bd6993f30945eb4c9d864a0c7c0158c4a993713645eb4c4b8722312c1cb4c998e260c9464bc055083128ce3f4883292c701fc03d865d03e925162d687750f85244e0ac890f122629ac5198945129e08c4116826102e605c40fd8962992b13c41cc4c93802a17845c047158e2a0bd2648c163189e1f12229c4530fc222f45954c8f93ee256a57ec78f15f90b5e39182d6991b10d45f242d785ae0c42645c77b0de2219a644c639190f2ab41934c85907a218a641c61b0d7d3206040873706261f144b38a51145d31fe4fd897594d625d263ec32d130131ee0d68c2c98f3196c5954c778556148437d45318a621bea089c113001d30fe61f88ca968f244c5a386bc987f2f7461f806307d20c9c22a8c4580fa16d261fcc4517ba22fc45c849f187e31d631a85b498e709ec0fb4c6b897e140a62dc2bd063d30fe61f80e918b531a631a863917f9319e25784bd0d6220d2632caa1150131865e6815e98bb03a40318c5b9466244c0b14c598c6a2fea624c0e9141531161e687cb0f4605543d582c507c62a0461ec3271873015c17b46818d021762540c3e315010f9e1f383f1063d308e5b686bc983f0f8c193410981fa04240074c1987d20c9a60bc63517c926ae4d689ab0a0d305622a8c1183122bba5fbc79b0f952f5610a827487cb0c841f28324965f1a3441a4a318fda222a4e8c9fb13fe29ac51989d114622ad63b287bd0e96163254bc94713a728cc4e94a95979e056a549c10b0f4e003c172832095230344078827d02d92a3e3358bb095170294007498594ba26141e54a8985ca003a543cab504612a061f4831e8c8b191432885d88f631ec4543483795262a5441b8a969133226454b4a7d98d62a22139ca8b14fa09cc5404a8594fa31a45474a8398ce2a3a53fca97150e2a0c54a8a8f18ca2a4a529ca9518c22a5a4ecca9318ba2a3a4c6ca95152e2a4c60f8a888f3f2a4c62d8a8885c729f45418a8705c62a0217cca7f14fa316454142c985f20b22359ca89150a30e454941778d6605da3ceca910f3e2a1a2bfca7d13b22a4a2a4ca8314a62a22152ca9315020a9454442f395162634541422395122a0c54a82f3150105563ce8a90804f088c0aa857f004d07060e081550a922cba3cdca970f362a42500ca01150123c65438a8911e22a12477c8ef15090cee544833b15092eee6248a8295832a2454b8a831582))))) (q (q (q (ReplayFast.packedGroup 6 0x39fa741c8a1001e061c0fb4e81955a20ba73fc42b131539f661e8a749cf71ffc5784e7983562bc261ec6d9167e30f45954e778d1e1aea61ec6f70ffe30f273ac3e7105d39ce31b86be9ce31ffc6634e6f86c60c82736c339114139ae21c85069cd3007c07c4e6788722372732c4211cc712dc2824e6189d213bc1e94e5f857a0c7272ec1fb04590d961b2832696d705bc57740f996d603e26f9c8231be61572494c2df1252069272dc3131cb3259c4884e57801e22846e74e55916a1f2a729c3f306753946376855e9c9f1084726c4b90a09392e2838503085a1084724c4b30d71391e4d48e4596fe34d2721c00f1c83061c57744a395a2128c0b04e3f83ee2bbc30781be9c7b22d471dc7a90f9538e661283969c5f1f4c7174e37993e0c9271ac325028e2282719c12102b538c603f843711b938be21888249c5b06ac5eb4e2b835a1ab413b4e298352003a713c6ad0bb138960ed819504f1388e14288c11ab3356426d8cc69c4306541374e1f85820c7a70ec7d3107e20ec61d4e1b92ea0d6a70cc2151141385e3d58d709c2b23041114e138de23612708c9c30ab9383e03f8d409c1b1df44e08dfb02be04945624e0b81a2282a704c2e5029a0e5a703c6930d1e192a702c21707a5380e13b847d04e1380606a8ac49bff1ae44ac82b89bfb049406a832d19fe057a6fdc5030a0e0fd4258842d131537e60038a43136e26bc29e86d10fda361440e4df7800e257a6fac12102bd2cde63684c1166d37ce30287f89be325dc4d3492992c224a26f7c0eb1a9537b6240834693cf279c31e4deb907e22226f4c1fb04bd379e4128c57104537960b8807703b9378e19680d906ad37863e888669bbf1f6c29789b3147d3776116823103fe07ec5724ddb8982376634b8dd29baf10cc6eac17303b9374e59b86ba9ba3309418e4dcf857e0c9a6e6c4350a09372e26086970c6a372659b86bc9b8f0cb405483569b8b0abc1ad4dc3857e0d9a6e0c74910c536fe3be8a689b7b1ddc3e14dbb80fe32426dcc9cd12e136de4c48db588860cea6d9c61b0c6e117c5954db189c22b8454f4daf91621224663879f1b5b1ffc59f4dab80fa18ec6d2438b872e0e2c1c74da980b6016420c4da7998e1ffc4558b3e992f015c64b4da58e66157a6d1c78d0f122b226d0cc25198d32a6412881d084e32a26cfc07b19a23552086cb4911f504060868101001d36760a882e5072d366e4bd8a369b33125424483d30ffe1e7c45e8d97967e36563248d889b272bb46c8889b10d620ba6c8c7b30f5a1b7a09fc8ab092a1224436889907a504e609f8139001d363e35d8b4996921f126c6c38908f621626c5c79904ca288a6c4c6550bb1361e34b86ba9b0b178c2974d8389c22632495c9df0baa2cf4495812303f6057c4868c2b04be096c26681a49b031a243558abe9aff1cac39082e69afb1d9c6bdc7890f8535e622e88bd167e114c5958a750fba105438c82f71872002416583269abf264429d8a42983b058c0b080d501c2049c59e4a9391622b0253ac3e7165529ae016800e94bb18dc45687bc94b71f14627816094a305646828230948f1ccc39b8a3b88ba0c9a513c8c914371ccc3e346278c4e28663f78822822b041c08a800e9427016c19246478ca6191a508c23110ce05cc504c5e7038527d6359851e93db27d44f64a0783221762501c8b1106a27de3ff833a93eb1ddc0728163121e2f3448a8b5b13fe27be51a88670d7e20543e349ed8eee03940b1890f179a24545598b5b13fe28d411888670d7e17841f081c293d31244350438b873a0e2a4cfc0ff1525227611b889c9217267c4854923933e248a4aec99f12b925ce4cf89729257267c49549e193ee27824f2c9f713e9278e4fb89e8939b27dc4e649bb93ee26ea4d9c9f7136523fe4fb88fe9397289c4e549b9944e26e24acca2712b125be513896e92c3289c4b04265948e09924c3ca47130d0f2e52383ca93bb291c60e49ad948e28ea4abca4712ad264e52e899292032974480400794ba001a49cca5d1271264652d8990929726b44a5466f940619ba303ca030c0d02ee50180ba93ab280c4ea494994062522388ca510e2123e652888f88eab29ac3aa498f94d6263a4edca7513b5236e53a88da80a329d4028475594361d524edca190ea91c4650987108daf284436b499394121b5a4c8ca070dad19be4f7866e931f27b4337460793ca181a2eac9e30ba9261e4ee85d49203276c2ea44039326100a47cc9910805236e4c784028797261c1e540bb920202ea028c8f900a1001e46d80069a9b1dec6a64a7f914a29fa69ec6d91a790e2e3ad838a931b22944c64d5b914a0e22652c3a719492e561cd8b9489db22942764c01914a30024a2c9450b7134e61ae8c0a95e722945794a93874a2a4a44ec235113933166628d5899d70e8c69c4ce7816633aa62dc39b18b5334e13f8ce69997198c6694ca3917a332a64cc07f1931319e25f8c66952303a45484b398d2e2ce21f3c3e7194523a609588e8973318e45cc4b35850a2cd2198c4c3066134ee4558d5e9a2722ac6ad4ca18746328267dc28f1a7533de1ce8d1298e30e746384989873a262267ac3a919e9324e4648cfa98cb22c467b41cd839a324a560c3af15810b8e27582e2976f0ebc5db4b3182a62cc2478c39d11e113ee1d38c6481fb03f427d4aa9873e2aa262fc02118bd) (q (ReplayFast.packedGroup 6 0x3e646d342a5984a29d2136cf9b184a0c940318eb284cf098c26f8fb50a3e0a942048f8684c7137c0a082890832101c20480cd872e0e3c137875b1bd903067dc849b092a331c244849909be099c20481b90356104c20b85d90bd217ac20c80e5019a0e8c7da8263071e0e5c3ad80c112f224545dd8162819b03947cc8d1f0c82243c4ba87b910ea0304136839881830d1c19480c1019a0d5c3bc85928833137c1d482890a3d099e24d8cc70912137c133814107520a241378fbb0a3d099e7dc849b198e126426f8f0d0a3214541428f8304ce18242ec85e90bda3e5c6128419071e0e5c3ad8d8d112d3e5e34680e50c363efa7c1cf0d050a145428c8fb9093612640728cc70912137c0a98279044203241c78c25082a3e647c18f969e1b126c24484df1f6e331c7da8fb909361264072861b0d1a3c347dfc07b19a13c3630485d90d1a191c78686549f7b018c5774fb98d4e3ee27ddc221080e03241c74fb98932331c45b828b1f6a126c26f8fb9032a10240dc81ab0bfa2bec1d486cf01ca01ec30d8d1f12222dd40ed843b02793ee6145849b0912137c7dbc277185a051c1104fb5874607b27d9c1ad03ce3ec657d86ce9f5f044c1374fad828e003a7d5c15304dd3ea60fb8b7f19053e9e05f802f001d3e960fc815304ee1a347138f0d0ca607d40f8806302de058c4878ab3044d3e8e71982769f3701ec7594f8789be3e1c346815304ed3e66072807b1a3e2f3448a89ff146a3e6c7ce8fa11f462b247bd8f989f471e2c3918c909f431dcc7cfc72d0f8d3e763c387670f853e6e31686be9f3303945df8d1e8c23105438c861110193e5e41788350fba2b827cac6a70d9d3e4e0a983989f23184430b82768ca319443ef8b2a9f1f20b438e87dd0dbd3e360af8163007a04cc038890993ba24227c1c28509be3e0c39a87851f0a0b341c84f8b80ca01c45624f89871e1c546bb4f8780f618e46684ded819237b27c2c43b00f60c4472c81629f070a14144807b0e6a32441444f8180c60c827bfc1210f720e5a7bec73900fe157a7bdc68f0d2627827bccc39063d3dde03988e09eeb01cc03389a3134e26a45598bcd16fe08b40af86bb0d7e02bc34786930c562b0a089c14702253ce60a48f389ee72d6c42e423f97ae08fc59a4e5b80e60abc72d815c9ee3019c5624f6f9ace3c7a47cc425059e1fc447c4f6d886a0c4a6a5c0df1a953dae06c8e5c9ed301640074e9d958a12ec74e4d6f829e35ba7b3cab304553d96188831305a60ac45644f638bce0f8458c4f6180462e027afc17116793d7604983229eb71fec36f4f59973e3d5e78385d89eab12bc2814f539cc220d27a8cb2714d13d3e2bf81f09e9b03544754f4b855a0f641894f499632080c5c04f4780f618e45e94f4590ae228a7a1c8050bb13d060b180e115893b3e3be8ece89eb11d427a4f3f9aea08fc3664f3d8fd22caa79dc0690252058279cc21504e13cde246857e9e6b124c6614f33939a2b22798c0e111cd3cb613d8f2c9c2338444ff4f2f830e2cb2796c18703dd3cae13d81a9048207c423c857e9e5309ec0144f278d2e04ac5e84f25889a171a0dbc1b704ed3c8e44f8de69e4320fc41e864a910f20f44434deb898a37aa78fc31306220b443794f1d8fbe176278dc1fd0986097a78cc68910693c5e3b58bef0ff93c5603a8ac49e270ab421883129e2304a40928b3c9e1f186c31b81a904e209dc0fa847d0afd342e2828d0b110d3c3603f863519a13a1e77d816311ba12ec25a890f179a2acc4ff8e869e171a243ff85d90fce0f4a784c7dd0df53c1e3248f058d122cfa6b3c4251acd3c0e24182209e0306ac6634539969e14e45214e73979a27fc7394eff8c9217624a1c6af0bb1244e4a181fd122528663118a189dfb1f4431788249df701fc5054ef9950a07d2777ceef13153bde03a8b3c9deb1df46354ef3909a21823b5c32f0ed60d5a668ccd10d793bc6158835a9ddf0cb45624eed853a33da775c29d14f53ba62608ee782563b72772c07d11b93b8e4d2896706213b8641d874710c53b7e23b80c904412b7e0f68bd6833b23ac0ce823a8e5f1cbc56f4edd97ea057a76dc00f11420b1c1934ed99076218a082c10501f537de6fb82de9daf18ac35f49f18d3a261c4f84ed596da1aea769c8fb140a1df47354d2b82a234aa768c43513553b3e5628e9e9d9b10d403d88dc9d9727ec5028ab30efa270411885070396058a479c8f3103d374e25f8dd29d932ff46874ec7899e222a762c981061d3b0e1738bdb0d721fc44434ec186260c441588980840f0b9c56489df040e2b1275fc7d318753af65f0891903053aee31589de8de70abc15688e081eb03941ab835b0462219c19783df0de6179c07a4eb987da0fa437d4eb781ca349275ac9fd0d7d1446138851104f13ace31c8d3e9d6312c42814eaf90ae2d12756cb9f0bb13aae612831e9d5328043504ea789761412752c63719193a8e06f8ac49d4312fc5fd4e9f8a0e140c214841d1d3b12d44c54e9b81ca237274cc41b105d3a5e4638e3a9d2b2d6c3be8c850baa3a4e2818507097612d4214823a9d230ac41874d6590a20e22482c90513c235946104dd5885e3752747c941139d3a36559877d0462141c1ec85030a0e0fd425a88b29d1728040a38a9e9d13186c5954e878d761afc11885fb0d1e18a41ec864a9d0b231c0d14e7f896a) (ReplayFast.packedGroup 6 0xde426286b9167a029c7f28bd88d871e3c2ba88bd0eee0d4c7f18eee82033ec4690808100fe036414c830905fa018c080816d0242366c3618ff71162133c0a14ff79f620bf46cd8063010201fc06c8299020205b40908abd06121f1451b88f706f21b0c1fa806f00f218d42188eef1fed366e03f830901b22af46908fb1060601bc03c878f115622c45ec84250c6a10c43ba8ff70f8e366c7f84ff789323fd635f89ff170a3fce7ee87c68203020403f80d906120c0c031841b02013f963bc83548203034414c823d1f9e3fb4516897506b61de43bb8101035e331a7e7c2991f9e0cea7d8c41b00c6020403f80d906060c247d883a905320cec7e78fe1828a05b27e7c10b01fe08f40d7800e9f630ea414c806317b21de40a287c702da28b40688e1a8aeb0fd41fd857506ee3fcc4454f87821206a46084d21810201fc06c829908363e1c7d883a91a413ec67c3841b00fe036404082991fc23ec47e78fe517b13fce05886970263001c48381309fe33bbc1a94fe58ef20364181806f00f22f5c1f98b05145a25d45ad8fe49f0f01fc7c38bd89fbf0a647ef4f87883601fc06c808105323f847d88fcf06061de40788f8716093fa61ec8c369fc301fc20d806301020bf418480d9157a3f3c7f083b5053207d430d8fe9198e3fbe3bb8bae9fd3018c20d808100fe036417e83091f9e3f841da83a9061201fc7f48975145a3fb63e38feb8ef22f627f4c3f300fe0364181806f00f22f643bc8fe516ba2c127f3c8ad0f893f963bc835b06a603c4777849b1fc70f6c4334fe185322bbc28f823d07d612bc23a816d18060f4c09084d90f1e1b0e1be86c30f8908f657781f50bde0fac017819304793f7e1d48cc49f630ed42488a4d8a3e103c5264fab882e2cfa7c3cd9b06b5036606c8abc9be306ac0d48f86843b003c10e81a89b1306b42ec4b6f9be20d6a55ec07f0b212a2e0d985d8836322ec7d8413b93aa28d206ccfab085210dc20e806f00f20204031841b03622af47d58429083a01bc03c808100c6106c06c813b156627ec35d86bf0cce186c30e862916de07d40fb89df031a06a45458b3c827701e4037841d0852036455e8fab086e0bf4181807f0102018c20d813b1b113f061cf8b649b133f04118816f0d9a36227e0cfc101a202a456280071316241c2358fd70a060e7c4d08bc302620dd209dcfc102763f660788bd89f532dfc5a08274827708c41a8816f1f5225e206ccfcf085210dc184806f00f204ec7ec822d045603640438ac5039a1afc50289ff0efa2e1474f87c70eee22927ecc94715662e144d189fb0f8a1f1c28186bb0d7e1e144408777095e1a3430d88a50b5620d4428886b15cd04ee7e78abd1f5610a421b841d061201fc040806302760e7c20d8fd9045a08ac043816f03ee186c35f8a0513fe1df45c285030f8e12fc4528fdd8eea2f627ecc94715662e144d187c50f8e140c3a0878d09622f6435c877105cd04ee20d8fd9027606a40b681f501a2186c7edcabb04593f667eb8d1b81fe346a7ebc14302d93f560d48269001e042c0b64fd382822d9413780ff021638a27e8c14304e93f3e03f8bdc9f9b22e45cf4eff95de07d42f78efe9f9712341e94b6f8c36187431481f513c206ac5b7898a9f9306ac2e34abd8836018c040807900de107421b84291f560c2455e81b183623f1e7e185d89ddf0cac7774fc59be20d427e1c18b0caa07da7e0c46f016a23827dbc6290d7d3ebe68083549f2f218c585c97714d906c632481f503ee06c40d98f96957b018c20d8c371f5e2af432481f5032a185c5858b3e957b018c20d8abd02de36266c481f696172c2c4634fab885210dc20e830900fe01bc03c8081051a0a0c14d8faf1f6e3eac4fd8a0515661df47df80870a0613044634fbf986e08b27ddc46713153ede14d828d05062af655e8fb69f731a5430e86b69f6f30dc7db4faf986e3ebc55e8fb79f7212cc4c5822b156627ec7db4fb9986e24da7dbc6bf0d7617ec7dac69113c12af661b862915793ebe61b8fab13f628144ff8ab316b61df45c287c50f8e1d0428184b30982262c11d822d01ee29940438183114a17442f38ef29f571afc35d85fb0c521a4458c493784562acc49b4fa58d2e2be27cbc189030e3e1e1e9800f08ce029447041b78d5e06da7c1c7530ae636e419a4f0d8e662a6a71ac9c10efa058c0af8e4b00d201d46f6c1231679370e2608a0a9b1b12bc5054c478f8a2eee4d58a3695fb0ca4516864192ea0d5a136c3d3091a0cec2e38d9d022a09b22f4c12101ce145662887c6854b0fa408a8367067216ec00786df0a6a3ae2136cd9d0d42129c0a584771b86003a133c3bb0f9503363c781528183137c24c8489198e126c7dc80c1117a22ac28b851b0a3a03340a082630e6a099c0d5826f04ee088406485a31aed099e0a08267082609bc13b868d0442032457e810c84cf0e5c1c787850eb637b459c810c84c705046128397071e1d6c6f685a304e9033626f80e5019a18e47cd8153184a0e5c1c78c4710920d1c0528f8c819b137c0d58263184a38d426f80cc84c703947d28faa8183126c66384890932137c0608263050a08340d581f5005207c420c806302de03940b1890f1566089c0fc8fae84c703047dc849b0932098c1d183a90a263e640728f9b1b4d098e24c8cc71f72126c13180e504ce1454060826d054a))) (q (ReplayFast.packedGroup 6 0x26c45e1890f15a6303c167837d06ea0cb41978fbf19961e5412c85890da21bfc0d083f915c6396c296420987920f1c2618c7504be0984104890498eb130c195837506f61c2c465869113be28943ca876d06ad303e45a83bb1a8d2b9663a88cb17ba073c6f68101051e0364667891112ce2434615890f15a625d4572861b08be126c5b887810af233b42c7858d0b6a01fc2a78c0f09920b3c12c83f90621303e11d89850baa265c2b5843f1e3d2b966f68dc7039e2b92185c31106161ba41568c3a95cb04045ee88cb051e319406c8ae5121e25d4569849b0f0233b42c680b70cd6303a6e3cded02022f744658639051e0364667890f179a25d456989ff09361dac3c0858d1b8e332c35d4fff9b5a2f5a7dfc0b508de303a7bec101092d245e48b8a049bdb1a5c6928bdc93cf2ff40fa492b8bc208c23c8c1271bd9040608085b489a724044f34431824e0d360338bd082033df4269834d0d2e04045ee88cb01ce01fc2188163121e24344888bcd156625d4615896713fe244c35b8fb90c5208c43c882ad07b23d2c116835b06161cc40fd876d13023fea3c8c1831632246448f81ff17c2133412e825f034237b2218c4d317ba01fc7be834d0d2e040446580e70f221aec4fd8a0513fe27f455989c11386227c7f48431167a001c3d589b712563ff411681ff13be08c45c083d91f7e1ce450c4fbf876e3efa7fec5cf0a463032495cb3d0c3a18a45f789de8f2301fc34b812b05fa133c4868bcd18562f0c4ff8f1b197a1adc7dc81fb03fe18a449589df05a230844b7837d0f220cca7fdc1ff13be0d444b783349ff31e4c3fe4f7d89a62f74039834d0d2e232c07386bb140a27fc4e089c315ca0bf42da87ab1196149c7be8fbf918a1f2a7bec6351ef936ce293855e89a72f7446580e7069a1a5c69283bb0202116c7df832705560c946d9834d17ba232c090812b1ff61eac61282bd09a61a827dfc8cb17ba0d3434b8db30d7628144e089fb16b62b4c4ba8ab30202116c1dd80e700c622840ad812102561eac7fc831f184a0cec3c08ffb0b1a3214118886300423efa7fdc12b0d2e1aec4fd8b5b15a625d455980e712261e042c68c851f060d627fcc2ab062e0e4c19483390f020d627f4c1271d8b01a40ad4b3b990a2cea73ec3ef0325134e26983d29b67232c5ee834d0d2e1aec50289c111820eec07387cb199e1eaa543c063064d0d360808a87069a116c6d983bb0c3622d47fb8e3d98d209226d9c61b18ea2dc61dd88b504ce2fdc73e87a8869b16d45ee8ff9150e232c073861d0c5201fc0b1890f121a24445598ad31786259c4898ffb02563b145b88691095e300c2ea83d51e2e08ec1678375065e332c1a64b7197ba3fec0958ff91196039c03f81631222259c4868bc3121e2b4c5598a870c5218747f488b502022be4762868d0d2220d42ea87fb124636cc78b8ccb0b120d342a785271c7a2b8c5b88c21049e08a278bc003000a39726d9cffb1ff22f7446580e700fe058c487897515662a1c314861d1fd222d436a86d30e7e3c5c36f87dd1b653b165ee88cb01ce01fc621434d865e0cb42c685890efe0d342a785271d893fee5ee88cb01ce3fe403f8163121e2acc4898ad312ea04047f4845f150e186c3d48d830f0216341ab8bef1f0702e47c14ff982023fa422f8a870c363fde45a8ff193ee2cfa7f4cc75150d397672e88ea9fcb1a4435d4e5595f21f2a71ec52300fe039c189831118be0b445878228950f2a1c35f4d459f4a39525b8c3d916312a1e5ee88cb01ce28144e08a8715cb333c1d54a87940a27045ee88cb01ce333c71e42498f960c9c160879a8203040434b88b51f4a2f7446580e704ce09244a38bcd1a3d09260808697116a073c7d286950d2235145ee88cb01ce099c211807b085e16d4572824902ea175411d891383fa08b2124c229049207520e7c6370b6904066a28bdd1196039c08083bb075629f4211842f0256243c4868bcd156630ac4ff8f1b0d6e262c31681cf0c4208a40ff89e0820335145ee88cb01ce0404095891302b6243c5e68ab313fe2dc411841019a8a2f7446580e70202244e0e881cb150e1ada080c9131a8a106c5ee82a11196039c7f2851f118a1aec213843313f6281455989c11a960404093815a9fcb0a84073850d09b236dc66387810d7627ec5028ab315a62d6c4e08d4b17de1634431815b1f7f1d3c67349139a8a106c5ee82a11196039c21d807b118a147c257891319ca31c2489c07b0256244a50fc22d1566287a7d8c6950d6d35166a285b49ed316ec54f4d4597ba232c073807d0c6e2b940ee81db1bca05cc0cc8197186e08b44a38ab3179a27ec0ad82530d6d2b9631b807d01ce24b44988b7515662f344fe843102b61adc7dc8127049a1a445728228817b01b46a2402f83ee07d405e802f1ed138763c084969b371e141cb4d218f02340e47288631c3a219a59dc8671ec608c2527c639149e23ea55ec5d710191dee3bd87690dad293643387cd105d015622f81f103ee0154526840f037e0fb46814a7b8532117c28f46c395662cea2bac22d1fd208c2218c12301ae056a17ec12b02c104060738fbe81b30edc45a8a7a80f301fc5ee8d21157a036418482fd060601fc03780791f6204041da8fed145a28dc515897516b623dc5b38575115622c43bb842508623fc22bac78f0aea1b0c2188eef06ee) (q (ReplayFast.packedGroup 6 0xe6c1728aa104da0a94253426d873630941e7826c87170d34072838b1db2113c47088f09db30e6c24888e1195e0e441b08dc087170d3407280d11b6a0e6c2488caf11c20e2c1b382c10f610e363b18ed887170e6c1c683391b820afc1c5800e9b830e6c18f48e1984a0cea251c7411b810d360ab80e71196037c07280d311c2128c80c86bb140a27fc4e0896b170a0d348108f710862290c4758955203a1e1c3c586d6a03b232c810901b09c20e740b08121072e0b3481187352039408e188830f07ae0aea7b8cda31ee20bf2810c72d0ede1f1a80fc8b109c20cec3ff889b106220e43e68860a03b22c40b082fd024213841ce8a9f08ee16ec19d88570ffe226a1a6c6bb140a1df42818507097212cc214898b0d722b143c8834c9ca310a42834b1388522db2251c4a301ce2354073815701be0394069807f1626049c5e84b13919601fc39b8d8f1486277450e8a230d7628144ff89c1170a0bf43e3874116261e0a251c0e71196055c06f80d309461e1c3c5901b1ece049c46a800711d61cdc4db86d707fb0ff430e86bd13fe2e144e18e510f8d0ff629e86bb13fe2e144e183fca03701fc46a44a381ce232c0ab84a311a92386073815711c2235280cc6bb1b1e27fc391872d170a1f0c3b186d7086223aa80bc12b0f713d9e0ab8bd0987b1f74416495192a623dc78d83790e8e0cca470c7851196128e39b8d8e82af039c46580df01ca034c34a869702ae1e148078d9102561b8425188d50e6e01fc80b816102fe24344888bc312ce0df4187831107ea130c1eb82bb12b21ae2251c8d511961e14251854d8c6a1ccc7f344a38d2e364480788e103d70b041d78a9308ba22c419382a1063e07ac61e41578d2e1a3407380e511aa055c31a84a30922300c50144a381ce034c06f88e111a90ff62ad86ed0f8d055e07380e511aa1a5c34a86911196037c06984a300fe01a40ab800711d62b144af89b70baa1afc50289ff11ee2e142a6895120321cac39086d71ece368c3e1874706f20dec1fe82dea033232c35f89ff13862e142ab87c50a52368c7b3c8e1148b1a5c2708a448a9b153429e87090f89128e07388d51196037c0698f67094505fe387804f02fd3d9e34a86bf17a627fc0938b85000e26dc29e87090e421f1229dc8cb0e66277c4f089b1167a292c297853b0de22a62522c6970d1a280a251c0e701be235434a8691094629142ac85e50d7e2f4c4fd824d1ecd29165ac8eb48947277c4d887910945238634a869111c21afc31489df13c21e4459e806902c22fa44878bcd097212cc1278ab3134e262c11583d90a0d23864fd8a05156627043be85030a0e12e42598257049e0584115806907b223824a8c8cb1a6a18d439989ff13fa2e144e1889f153a157403487c71486001c37689af148a36144a8501780fe1cdc34a869105fa244448a8b59146a156c2ae862913c21f1c3e286ed1b4505ee118822d03fe07ec0fe89df02fa05ec35c898109920df280ac5e500462c62778c7731de1404e14390118d521b3a5a4cb490d79403e34b87b8a01b09ec6c482769f2f20fc7cb8ceca01714fc0de50098a1a2f52803c7810b1d4016073849697ab05245ea5003886a14144d38bcd041140064248d1e9f7f0dac2814ee7897a3b9a7d2c9e114c53df66f18ced0425386e1558e1a9d1f3a3c2b94f1f9642218a72dc0e9141d38de13d82409c3b10d42834ded83b6094c0b04dc7885214026b6c0090212061c14682409a8f057c0b080d700ce2cf25d1cba315e1351619c857c9a670bbc54f833707a5345e0808d17086e141c68cc9a916fe345268bc8c70d2e2c9c4638c35020133fe260869717c52d1e44388ea920b035c562488780e6038c0b1410197ba0404482812b1936221a572c91f19e1221e080849b0202232c70e8f7d17ba241409583ab0f56048454f8329110e040446580e915ca33ec67f8d1e95cb221c5ee88cb116a231469985b4910f2f74482812b0246049c08088cb0f2a2b9434b8b471182231435d89fb13f22b4c5ad8b670b6a125c3c0858f110e149c26684c7158a34644c5488796d2048c093858f0b1a148c29388f5158a1d2c5648ce70fda221a63ac45b1c6d2d1e4828bdd02561eac1d587ca95cb22d40d14a25984a0c92482c0d902022f74465890505fe349248bc7ab0f9524161d586971a891e5646582ff81d2125a104c07b05f903665ee88cb01b203a47be40d982022f744658ded041203642e885b50c52148c17f807f00fa0a3c60742ff82b6243c4888ad316b216242c785590abe1d143718703159227344dd8d6d0ae508266f688b502021a5410486b70c36188430f845f1ffd082648b8bdc81b32f7406c8c4504122b945a38bdc841303645728ded116a04045ee868d0d223e944ef85d504ce248c4dc88b5119601ec17e890f121a24444ba8bc316ea259c5ac81a1041208ec26187950b6a0bfc2ae855f19e2149c0ea8197167a14f4384833085ff0bfc3e5837506560eda3cac1dd03b633c40cb8c0d0b69082645a88cb07aa10bc60181dd106a0f7418985b50f961ce41db85791cf506862118d1681b32b946f6810117ba0a3c06c8c0f199e243c4868bcd12ea30ac5e189ff04121ad434885d50f2a08ec26481a08f2b04041478c0f01b2232c2bc849a834337b44658bdd02022b9414780d9199e24346158bcd13fe1ad434889df144a) (ReplayFast.packedGroup 6 0x1f0c51b8a2b1382254c47b8b6705fa0df40208ac513ba001c4b8893b124e0dec10383c908e211bc442888904b218040d2420786661d4444288890c02100434c81a5042209620e4c0e90eea41320c0c0d7013236e43c784cf03022c744d38bcd170a0bf43e287c300ca1c7c394876511cd06060748157092d02666dc878f099e04ac0c08099146e270447b877d06fa0b3410381970332097c0af820905fa035c0748df700c6072436886d505b6119c55684fd075e0c9212fc181013228dc4e082fd00fa2352103c78f0256133c04c8a3711ee0dec4a989c1030236e412c826108de02d434c812b02be0bf40ab8065156102660c08db90f1e133c0958f67129e02640af890f121a2b4c6158bc306f60df433c825f040e096212fc25f16a9081e267812b0f1e0c040c0809902be24345e1837b08de0df47b3894f0cf2081c6158f270e0a243c5698db91396097c13282db13921de42b9858c93971cac2d942078f1e04ac267815f121a2f0c1be870506f630ac4878ad31b72081c34c825f16aa09642378211127624f413289cb0ee21b9c2b9858a96ab1c140cb8199158a37dc4bec72d1591097e3a387530b19081e382825f04c211bc0cb819912fa081c4758df70ba219ac36989b50e6e25fe29685888cf30c042d645bf80fa370a103c70504be09844be8197033606642e88df70e5a081a04cc6790f1e133c09585bf121a2f0c1bd8099209916fe180867902ae060417e807d1cb616fa4a7c6790f1e133c095894f06f625fc48a815f01aa41324a7c181099e04ac05a80ab18c2269c4a7825920a614140e48b54a0a70cb433c8498a05305d40b9864a9f5716642ae8993136e14f27b3c78f0f893ba64c98a150e7919e60c083010f1e1f143e186e30eea1d8c3bb8679121a40a417e46799b721e3c267812b18562f0c1bd837d0e0a264c36b895f177202d433c8ead87fe09625dcc37d06f623ac16d804b08de096233cc705000a0b7c2f8c73711a906060c081570602133c09585f11dba0a722f8c18102ae133c0958edd08be0c04464818102ae196c267812b02be243448a8c2b146a19e45dc85f10bea2caa2f8c45f1192196c0f88243032a105c13088310d1a17c43674bb9977207c41f58ccc97730c043c784cf02560654130868d0d9e251457d46798bae117c464865b167e31e430b83ed19990606180878f099e3ab45dc8ee90cf21dd42ec87c3146e1df428188c903022f5a774c301099e3ab46dc878f02563ba42818edd17d226844d38bc3170a0dec1be87c3015601043ba877701f13ba6148865b1192117c24b86cf167e1ddc34687eb1ecd2ee6148865b0256175c33a818b1dd2034412081f908f215fc0f88243032a105c5dc88c9167d3ba60c582910cb604ac76e88c908be2f5c7d581f09d5b0c042d68e5b1dd2126a34fc69f1d5941463e1813b0b1d3c9e0ff869904bd36e6180878f099e04ac009890d122a30ac5e18a3506f60df46dc82590f861d1c1ff80010f8a1c14371899312be0b7c39b85b29b731e3c09584cf002624345e1837d06f6245451a8003060211bc3e287c30e0a1b8c3a3826512da0ccc3bc85ac997b1d4c1998db90ae5004e095815f00260bf2180c6970f1e133c0958d871e4e363c50289f91382254c47b8b6702be32f4130837d1116004c054803f06021c142008df69e873d0c59f504f8fd6228a826c157141d412e4b5830e9e87412c36f88531e860f4a825c8010bb1411e4289046a09336b41e95047955a0f4c3ff8b02a08b2df43e247b595c21ed4821c2c1054941061b38337094d40fe15e845718b60a9281ec5032042141c25984b905ce10a435c503b8856141a152c39b06ce0cdc556831f184a0b9415283d29cdb048409587b707362a841c98e6d064940e6281903796f61f0a47eca4311fa020a81ac4b309721ae2819c7911c9540c60df81f2a05f1f143e3876f1b45406622d88e1203140b63998ec8a057109c219898aa05301f42df50278e3e2b22812c19704c1407639487bca0330ebc18f4f818fd620c216dc37b06fa0ccc4b6826505b627727b8c9730ba93d9e4458a779e3629da7a8ca6d1e372e143e14ed980ca2cf265ccb1103b532762fc894c943b1d8c3e14951895a29b2478cb590ab615742ee852e82af039c0ab85ac8f0726444c0895520450e2e3b188e6869b058416ccc4f0f8d09b63b7876320460b64173425b86ea0df43a6833282af055c1368f5101ca096c24c426d81ca096c24c826d0f0a096c0ab80e71196037c07280d3069a049c80b87b1148613043708a1d0a0626844d38b67170a22243e187430f050d366ed826d069a039412d839b091a127c1e98c2515c20b047c08f6684db039412d849f093209b42578dd909cd09b6072834d04b612641cd848d02ae1a841e98121184a0e4419c826d064a112c769844884db018c4508cb905e5096e07388cb04b61dbc0ab86bb13fe2e144fd8b5b0f8e1b94433425b81ce232c0ab86bb13fe2e145028953138227ec5ad80df01a609b40958f1b02c20e2c3e1878f1b461e243c68ac505ce00fc530825b03fe2134431438b81ce034c07280df1196055c136812b0d7628144e081610716368c5628f3b11a90e2e46587630d7628146c7838b0dae1c8446a438b92e623ac020895084db039c0ab86bb140a1df41a680e50716140c61a8507095e106c3dc839b193a)))) (q (q (ReplayFast.packedGroup 6 0x23ec26b885111561a3457b4ceb99d63554636861b0eb933ae1d18d130542126a1f7ca051382057c093812300be058c03888eb00c627fc5c289fb12ea0e8c1f78777198e2486612844306490fbe3e187c70dfe0fbc374835a87df1b5c0f5c74d06ad017e1f7829d051e040402f81eb148a24843bb8b3b13f62814559897516b62704116823106b637840af81fb07ba00840938b80967727b43bb8fe50d763ec435f862b13be27bc0af8791049a005c1168a9595b60d6a4f7c777121e24545ad89ee948b333c5e6891513fe28d47f28fb10d7e18ac4f090750ede1d8c6d19077159114ae67385730a563cca490d019075e0fbc14e805f08b629146758d35140a27044904a4585820fbc14e805f0dbe16ec15e8caf075e0cec612838f1d92048469a8c99152907ae0f5849894071ec435041eb87de0a74080805f03d63b5c1d141eb88b607ac50289c1199e058c0318da1064907ae1f7829d0d76017c1f7829d140618d4764862b02023ec434b869103d6368448a8a3520f1280e1f786bf053907ae667815f09c236847bf405f83d612640f5805f12e2365422d875d917a0e8c6d08a7483d7017c4b883a307de0a7434b8101051e1aec4fd89ff156625d45c281eb1d6e1ddc4f6835b0f8e048c093806304620aac0108a4711f907ae02f81eb07de0a7434b86bb140a27044b883a308b61d7436f89219cda2a846a9475d8746116c160851d91c20c7a0f5c3ef053a040402f869712e2365414e828f0d7628144e089fb16b62acc22d851d0a162cfc118816f0dba07ac19d880d0eee27b42fc8015167507ae1d1845b184a105c68381f30b76018c719838e80bf36541f7829d02020a3c22d88b103d60e8c2708da714061ebc490868d148a36b42d5883513da1d7423d868900c6017c1e983eb03e5248635d89fb12ea2d6c4904a039162365422d8f07167e17643fd85490dbd248636d87af203e3adc3bb812106ae0ca46d841eb87de0a741478ccf179a27fc4908b4103d622c46ca845b1b22280c785c4d7181f2cac7858b3e92430fbc14e8101199e245451a890f16b625d4559828f124203d63bb80f50f1a1f0a490c8b11b2a116c49088b1165524863ef8f5687df0fbc4908c0ea0db36541214c0f92e23654607405f80be06fa607c45b181d017e02f80590b51303e458824396563c1c59f87ff048617d42ec492187de25c483d885b025641b422d8ccf121e2acc4ba8ad320fa232c1dd8c0f052a344c28f878118060d6c118858f16d20f5401085e5057224840c1507d87de04ac4b8906d199e245451a907b20f941fe54286cea0fb16b43bc87c70e6616ca83dc3ef025625c483681011daf333c5e6891513fe28d47d88ed71fca41e66be89df13c241d43b98da305ce41de38f87c4a0eb1f1c3e187291b453ec630f8fb0a0e71afc40a8866a0db116c5608a9310b6057c4878bcd156627fc24b86bf0462186c634816f03ed2626512833a87df26241f78db991c2343e1d18d0e9313116c1f789890746228419c850d067630940a5838e950f040443b43ef9b720e8c22d906d0a3e0fbc83a88b70eee41a45438975145a25e448a815f024241ca836c45b07460fbc83a8caf09b2331c1f583e90eee41b483482e51c7d41d6464865b0a3e01541f58cae87df2a1c4ba8a2d12f22dfc48a83a308b6057c0b1812100c641d483b87770f861e141f78324a0ef22f4662507580c60e8c8398d871a7541ce1d1845b0eee36f43e38785205a0fbe6948c2507de32bc1e98c9b88ee2a7a543c3a308b62a1c2708d130a3e1ddc83988b0950f0e8c22d8c9b0a3e2a1c46488b70eee41ce1ad82ab20d20c9a836c45b063a40b403182d8950f0e8c22d8c9b0a3e1a5c54388cd20da331c612831d05560d4419490711bea0e3a543c3a30a3e22f43bb835b05562a1c7558bd6950f2a1c4f64c9b89b2326c3bb8cc6a0e32f344ff8d86a0df34a41f7506d80c631a46684c9b995e13641d1845b1936331445e8d2907de41a60318bfd0e660b621f7c32707de38fa64dc3a308b6326c1ad82ab150e32bc1d1845b13da41a4835cbfd064d0b6616c8162a0d3058c48a8a35144e1f1c39983ed18f1419e1d184d9184a2b2c1c7506585560c72831c78715914186334885ca0bf038c039815ca0bb19d42ec4ffd989e1f0a756cbb91d5a1de40748ffd02be221c66f8123024e01fc562905520b728d45bf9056a0b305bc11850579b0e16ca82ac7c71f3a3e84829c72315913ff65e6891513fe28d43e387351b0e2322756c4c10ef203a42818dc31346269c4ba8b8506b60c1c54d4b1f8e6a2fc458f4bb9977236e608085b8977316d40748bb8997b0ac43bf835a9773130477d4b559e6615ca558c5e10451272e237866b197925c602084cf12e237640804971808216e24a7c9bb129d23ce05c8cbc8e8b27344f085230b1e16243a28572856f0adc1ef88f292bf0aac18f494f93c218c47fe470f8e0a1c3c2ad473b9326285439d46798f02218a300c5e30bba2072200c15702560c0634b8d2485b71dd43bc8a0e84bf1fbc34d888a840f1fc41fb882283af186c2ae41c98e661f120d2c18b03ed06062f381d6808319e404c8db90f1e133c095804102be243448a8c2b178628d41bd837d0f8a1f0c38f87350e521d943bc89930dae257c5dc8005016a3ab416f40419b721e3c267812b02ae035c07481810392) (q (ReplayFast.packedGroup 6 0x22f45439085035e08f63c78b62835f2c5c14c814502da03447e7823d035e1aec25589fb07a211dc559838f04620b940b78e3e835f2f5c0d78108a10b13e446485b711621a5c7d98a86a107143427c4a3380ba0bdc0df86d90e32175c51950818e6e1f1227ccd9514f632bc22f8475180613e42088b3ea09303dc5628183040618944f04d0186b634042c74dff83160624730900c98771f6c185c9e1147d0c1e41b9048860b0c141eb8dfe85f703c417d8231128e2acc4e98977170a268c2c7858d06b60d5c3e187c70a06141c37a875307ae11a437f84b918750bee07882fb079212e428189a3134e2acc4ba8ad3170a08b41ad83570b1e16343e181ff03f61d3437a8f830ae627346d142fb81e20bec4eb8ad3129625ec516891306b60d5c3e187c707ba1d3437486ff18750bee078858f0b1a179401182fb0a06141c25983d904763af421a907d06b625d451687c30f8e1d2c37386ff0dad0bee4d189a5134e2acc4ba8967170a244c1ad83570f8e41f43a982fb060e1c8c182830aa0fb008c1ee86f51bfd41ee3be89d6a0330e9c6594ad995b208c44a38ab313a627ec2c785dd0d6d2b662f085e515b13f2e4008649167d3ece5918b049cc710747314c778d121ffc73d88a51ac6331c1c48afb056e03c463b85b49e5b19442ec4eb9846208b41098bb1127605f44c34e99934627ec28386bf08363a2263bc7791d3216ac3c287c3145a25d4569835b18ee163a74cc68d0d76176450282251acb1df45534d63893e3f2a665c75319952cbe7e685d895cf3a245fd48939afe1ae22f5c41f0d710ade45282b70bd61a24449809f071117ae15b88a5163620ba15bc8a5056e17ac41647ad909e1eb444d41078672041c1b349699ac60e42306c637169917ae4528689013e0e244288ae6856f22944b4860d0ffe1fec04f82b70dbe0e242ec88510bd63ae41e94969914a25a46b288a50c363cb4465813d0c8a3a647408507134e26a45c28b7f0f8a1af43c28b2e9d031cdc7404f2d9ce222942448c078f3e20ba5e3c2891fa1135e15684d692d3027c43686091689169e1678423178e068226bc42f1baa25a4189447d90a2135c44d4319914a20b215bc84f0711069655786bc806701f403f80630066069422d81e0843b0f5c15b41a5806601f403181a503c337c40f38287150a17640fb81f5031e06ac10e821b07a506962dc807d006601fc22483d3042e301c03e807f08c200cc22483d3090611f420d831903c21a9c143806900ea04840928277158a3ecc3c783731b4616c428288a9134e1dbc5c2907480670c64353807d050e01fc2dc8033034a106c22d84610e66301c0908275095e3984282878f0b4d311e5c287c4980f01f403f845b08362ea462341a5a03201f41438063034a07da321c4bf0f1e4112019c07d150a018c03e864320ba16e40f086a7050e01fc36785ad1e5a06ac1e9907b035206ac0a48d6f04d63a0c0c3841b08b6118471b873315e2171c23d8033119e3c344518a2f0fd6176444f8c07103d190e3538287035a190c796c2711e5a35ba77cc28710ee116c6618e0d8776147a623c5ad13b3039c0af41a580fa0a1c03181e7034a018c03e81e706321a9c143806900ea311c2dc8afb13b21ccc2d680e720321b3c45b88a90f1e1f147068a36988f01f4542806300fa079c18c828703ea06ac1e985d90d4e0a1c0c78d6f04ea16e4730878f1df10786353807d050e018c3c281e103ce311c54285d903ea07dc0c781ab035235bc1e9800f043609d477cc94516f612bc28184d49be3079c14381a5950a06942ec4c4780c601f40f081e70d4e0a1c57d8ef903560f4c4ec8c47091127664ec88bb0d9d311e03e82870d4e018c0f081e70b723be418c8afb0f0a01a403a87330f8a28dc3be8e65150a17640fb86cf031e311c2168df09df301f4143806303c23be22d3cb7b0f89079e14381ad0c8607d20f0c07f00fa11241e985a70d4e01f41438e0303ce078418c807d00fe116c2308785050e018c7d981eea0f711d413a4fb388361a9c7d98507134e2e144a24fb388360a1c7d98c47915222fc25f8733154b1f14240cb7b0a090c66353807d050e01fc031815320f62804715827704ea06ac0d483d3154a12040078a850bb2063c0fb841b08b6118418c87850f561ccc6234319953e0c641cc507b80fa0a1c03f806308aa41ec1f58aeea0f701f40d6807f08aa0a1c031901920f3281c0fb501980fa2a127bfc1f703ea06347144e05940209dc13a81ab1c093cce2108ea69def3b5c0708b3c9daf057c0b1803d1ded3afe0c4818b14023806713900c87df1a5c4b88a0513fe27045c28f9d1d6e38cc56483ef1c020394093826102c213040338065074633ec466849a9c030fbc0708e009d6f1e2c83b426192a627040938161007e09821f7c3ef1bb6057c0b1805f007a048c73ac073158939b63c587c49c671dcc39487c69b631f1c5d6cbad1469367e5028d8687df1a5c4b88d9f11f60fbc50284c10efa2c72410c82310421ca475f429582020a526aac66b0451354e093806502b5341e406883295ef0e8c470839094070af41608caf14050fbe1f78d8715ed33ae0af816300e21e4257bcaf70746017c2708ceb1162147c1508bd7184a1ffc73a4ceb80be0fbc31c86be96771ccc03e82d895ef017c1f78af708ba113c59d848695ef33ac22e844f1aaa) (ReplayFast.packedGroup 6 0x59e02e8413037e185c3248833167e1fa445c405b82ce016c09c8413037e38fc2eb8e7c80b32c5c1d8805908c20d9209ccaef03ea19540c9405980b219f46518b5f08c22c5c1d8832705820bac36f873f02720a6c1418bd90b6e29a44d389a9170a2dfc35f86bb1f72301c3148691214d301e3c686bf0d763ee4314869113c2423c564877121461f1a519c7cd165504e609c816c8cfb0a6454942eb87622c5c2308325064e0bac02c87fb16be28cc0b6829b0506123453489a313522d6c5bf86bf0c362f6441987750cf928ce651813880b3328c5af8461162e0ec4603816d165a422432d81f500b20c941938413057a0bdc0df8a3311763f2a651c461162e0ec46e74c07a1660a6a5afc461162e0ec46e783b1162e11845af829b2166349c09b800f01fe0ce460384e7153e2b841608366980f0af46034c83867e11e423a80cf0eb22a7a603c461162e0ec41934b5f88c22c5c1d88b5f02da373c09b4b5f88c20ec407f810b1a52003a573c1ab067529de02a8ca290eb1dc45af471b8f0a34ac1c94119893e04641e94061863201846578a771985018643a88bd06322f643bc806101821e3c3e18a3516fe1c6c6418b3e8e37117c35f860b8c6e16da030c7dd117a0c645ec877904861a5c53b81450f6233d441380f11b0e27ec569858d0ace16a438d80610b6e437c2a3845d0c161d7253bcbd90ef2294e3c7908290eb1f7418c8cc70fd62f643bc8417082a209c2798143051209da279c69709e5209e0a287b107520e5a279c78f14ee3b1a18cc5b706322f6427988270fc21f7443a88979b22229441a8a531eb5209e41384f30632229444b8e711059225e5ec82fb02862b9c31b889695cf03c4603822d03f20bec1418275095e398422c8ae6980f2acc74c4adb8a4a148c84d489599da2b6c489482789e60c644528bd90c36209c44a87ff198e225e0788779175e1afc5fd8e990e562814559897515a61df4118822d06b6163c283802308d60fd4182489597b20c6427988270c3622943bc8895175e2fec74084af10a22d1244acbd9063213cc41388a5112e22545a28851180d22565ec8895197e356a44bc8a51ab9209e45287e10fba209c6c8883510eb300c17d8e6089e70c6445288970fc21f743ef8d911cf620d455f887518063984427885109e61b7c2ec840d21ad15166c88835157e21d4427885109e61b7c2ec840f0a89225e44b8bd8937f26fc2c350e58d12176244bce7b114a123c740849b153628dc3be8aa7105d0c664528bd90ef21a3435886ab0bb21f7c44b82fb1cf60c6430d8645169a123c74042fb8ef20bea44bc6b10d1a2f64121849b21ce437c8728645114a364444b8c3ca1cf1aac2ec87df114a1174738882ea1cb2f6435585d90fbe126c35882430d1a437c3228e7108f9438e035812f032e0b4402850e182e608c27afc23b0d7217546aa856b1ebd11f6452847d0f3e20c286fd0d301021cdc3bc80f109ae1adc6a489fb140a27fc2928ab315a624d45c289c3122616340d087c10aba08ec3a587090dad4376040843b1836436e7d58310a1b3232c34686ab0bb242e43bb8ba48a8b151430c4d5d9aba20d286bc5450e3943563f082b69e331aac78c50d38c6a18dc12150d18d563c7415b50cf9d261b5a866c6370102384670886bca19718c40ba81dca1931e243b187be953329240218a990bc6277a206c40d082a20d2863c6370e66384447d50c59b2a3a0a861c2b906a543060a184bd028942fe31d8de6a11f1cac84750bd8cca218a6c2c8cb0f8e1f14375878d1b4626cc4dd8d85008542ee22585c6a1731f7c15b50b788ba0c9285acd7f13bd42ce8448282a1633dec56450af9ef61af2856c04f00920df2768ced1146d36fe6df8a36a153140c85489a6a1570b8447686d6a1532e1484050a793be35fc3e250a58fba0ada851ca37146a1df45bf8d3514d2090a850c41304f12dde5bb81dca13f1d444264cf98e4633e284ec8b1180616aa6f7c8b10b552f260cb8bc881d70abc0758a951bdd426e4f08da2a1332bbc71f841306393f861cf8fe0a12f1dd40478b170136203c09c8b05146e1df428184af097a0e7c19c900f153d4256428857ea12715fc41850919b2a20ca847c721159142361d28b1702d92fc65f88502a117130481c50899bb6090a79ec4611f860be40fa8b3f0c2e105c40686d91e792eb639f86de8dc71f0c3e290210ec642222e0c2430b82367c3be8e928b831e3c5d687c30f8a420439186e30dae1d942e050898e461b5a843c61d0ba9090e02a851b048542162ea86290d69090e02a83bf076a090c3bc85c300aa0efc84283b90752090c1da87790f1e421c39b85c0a10f1a5c6c7508580aa0efc1da82430eee3662121c5b71b2a01541dc83bf0e6e16443e38a3516fe0a6422f86bb0d2e090a6d8cb3f0fd61a2434b84cf0f1e222a27cc16b03e906be22f82990cba026c0fb4055853206bc24a8bdd09f236c453d849107d20fac3bb80550c36196c32e8a47175d36c627c8bdd035e125422f8299119222c434b849107d20fac3bb81f70c3619745238b4c89f32f740d78495079a2c5c04d84f90e6e42144648db11161421604d8b1717ba1cdc14c81af079a125427c8a7b07d6015430d8baf0cb513e627c88cb0f020cea27cc777067506be27c8a87117a3f740d750838d2e2d8a0d7c45f210613e445888c90d2e))) (q (ReplayFast.packedGroup 6 0x10a428388dd134a038c06b896706220c4c15a89809abb0ecc3e58a27076611846ae8b3f0e2630e4160815498730c7c1938415187135765138d5d076601544b88d11097e186c5fd865a9abb0ecc72a4d5b984a0f4a6a3c44b1ac534ce699839696272c4c35d4a278f56289a65fc38305ca0d9c06890e102053106230906a97670f5425784e714021a5c35d89fb140a2d6c3be8fe30a012dc639c90dc823f03cc7fd411b8236002c08f453b8a9614ea131c26307a529de86c86a484db0004136469f91761a7a02ec27b00b9289e1d087ca9427417c6a349cb85063f5247cc2831fa5236631a8f0e9063014c5094803914a364a3eacaa70f3d1e0e25e90028e6311745b8471b9176411a1afc35f1cdd1706513887683d309ec0f445a38e663a02265c27b1c09129e0738e5a867f1cd4816433d899623e2174c3b705d10c163748304847f054c75f402f91b200ba11cc239047d099e42d8eea83cb0eac70b41e3816a272a0b4c8c504cd00d601a8e7c810b1494398855e80ab01545ee405d842a3f24137405986722a7a02ac05503ca164402e816502d205ac04d81e3101e01645ec8085067a125c19e8775160a28d45bf8a3712d628b45ad8ab30e6e018c19f8411867614340d5826e867f22c405281f901923654248833b0a1a218c43383f3035609dc64281f1199a1a342d1816f0bb61ad4745822f0c3a03b484289df1e422cf44ae87d505a2408a19ec775160a28d45bf8a370efa28b45ad8ab311a61ac419e81f9042a141c28186bf045608b4431841d085211b431480ed1d7902162c881e500ba016465f824280ab16440f2805d02d6016402a841101090cf67aa827482cf1a346c7878f0d61021602e880f02d60154042833d0b2207940b28169013601640f1833f094e059c1f68e88867f0cfc2e3405580aa3442042c05900ba078c2c881e502ca05a40b5880f01fe0b2404285c7067e104665f8bd8867f07a42088d9683d306ac10a826e810b16440f2805d02ca05ac04d880f010a018c02c84a707a2119c23a8bb303d21074214823b0f061ae2164c3e906cd079619f81e500ba05ac0f18059101e03fc0478d9505910cfe0f2859100ba05ac53b805902ca05a404d8737101e03fc042808f00c62294844836705560cfc28189a5134e259c5c2830f0f8a0b3420bc78f0e350cfe25784bf153e168c6ad41e580ba05ac53b805901361cdc407833903ca190c45241e580ba203c064833d067201640f1859102ca05a424f83d303ca0cfc41887ff0822105c2e0826e867f079402e880f067a0cfc0f187dd10061b7a0f2c05d101e03240b4816502d629dc19c81e51882186c5fd859085930b245954d5b84ee2a7c1c781ab0e2928ce5ad8a3310cd0b2616483669a4f062c3514cbf81361dd484b8fb2996b22947ac4307914a0c1a641cee30a091e0e5208167056618a430e8a2d146a17545ad8b7f162a199435d42b38e6e432481090810f1a0b9a0f4c0a50a0e119c4d289a712ce2e14159848c83c7117c02c805d011e203c042857f089a320c0f481e3163611e465184bd083613f44d38b85134a259c2468467014a026c0318bdd05671cdc810908121920c4c188878d1a460acc3c14ca3965a09ba641c33d073e04dc58d8bb391de1c5454f405d80ba2f72461c4bf17c5210e20d8ed48b93345c461405d80ba117c20d8bbb1766210c02c85c90b86301e3ba8b0497673cdc02e4b5f89021f1a421c05d0afe210c2464b2f8eca35ea4f1c4bd0a09210e02e845f00b215fc233841b0a0e268c4d389a916b62e145bf86bb1fba1f9608590210f8e1f0c431872310f2199442682e714c1042e3b184a30f85017602c810b048616445ee908900ba22944218bb313c628dc51a877d16fe140c2838fe50d7e1aec25984b90852177c3f249e384862ecc7f990210e6e1c8c81e8ac91352278c5bf86bf0d76177c34a863c9087042c5ee859100b2090c844805d114a210c39b85b690871d8c5d787c7145a28dc51a8b5b0efa2dfc43388630a06141c7f286bb0bbe210c25c84290fcb1a54325405d8b222f7402e810b00b2090c8448b2f16be301c59f8b2b0ff61f92603ca3317673f744338a7114da1df45c2903d0e461f1a3f2c7cd0e7e1d8c36f88670dee1f945388a6f12961df45bf850314d20e7c82080d1176608b25afc61b02ce1972597c10b0b2242247ac45f59e0e2cba085c10b0b210bae5168b5b10ce1f3463c41919b2a41e209cc19103ed042e085828302720fac02d4139965a0a0c02e8139035206ac00783d301fe086c19e8475019e165c13a410b85060164005810b1f822f7417583b5028616dc2fa867d151712fc3c790a88cfb1ac47308d7306c917d61418f7f093e186c0b343659cc20f4c176c47904e90bae08582831fad0ba64628d108537063457741bf846208ac054821282cf1cdc7fa405d8b8e0a347e18a8b1dfd016e6ca81f680b30ec458b846100b20c9419382bf05820af402d810f051a3f0c0b68b2d02ce3bfa02dc3b1162e118419382bd057e016c1418b2d02da04e407f8e2880b72c5c23083b100b20c9c15e82c1057e0c9402d829b0bae195402e800f01fe06fc41985f5196a40c202ec6550bae118419382c1064a0ba402e82ed03e617d46838bf685372c5c23083b100b20c9419382bf057a0b040c981671b2a07ca0dfc4150e320f4c36f82f71905) (q (ReplayFast.packedGroup 6 0x1b44074847909aa0f3c142887313de1a3413a812102be20bc4878785019a2d6c84e8a8f907219e24f7c7790d762b644fd89ff156625d45ad8b8504620d6c1ee81c290e7121436880e908f21354142887312ae057c09082750d1a223c358878f0f25223e22d83a31a12233423b888f1aed255e5e689ff13dd1b46242847909aa119c1428a8f002212244ab845b0776147c23b88c5116a1b4456bc1530f5635da368c6f301d237f453e8cdf02be048401e8f1104ea23f449e868d0d7618d44fd86d116b632141094a8f8912121408d80e908f2135414286f308ee35bc13a826f0d1a06a435d800f13f6033c5698d4e94fb1bcc4878911179a2acc4ba8b5b113e27fc118835706b641cc7708de1190a1afc10e80211731255e24286f301d211e426a8467050a21cc22f88c50a3e0eac6fe8957121e2acc4ba8ad3046208b42bc835b0b1e163415785e50cd6060c4c0cb070425255e0b1892f80fe16d2439c0e91242057c43981211f5225e2490c6f3121e2f34559897516b627fc118822d06b6219c35f86bb0cce0abc30f8f6290e703a4379835b05620abc1ab816302be019c03f8121016209d4475868d136a1aec56c852d15ad21c64bc8977122a25245bf8a6d110e08c435f8c8510ce0f845cc451581ce1dd428a486d8b8a313c840482f81ce1dd47fe815e8f271dd45b147818b4215923bbc7850f1e16aa379c7810eee232a368c0e51fb51a1e1e080c08cef022c339c64703ed19c64978671035a3332327c64f0ce61b3a2fccb5d10cd17ce43b8e0c82731764542813883c30f4c10d88a103c111463c2878f09c616c214acab312ea2b4c117876b1bc616347478f7c84030ae44ab89c8837318e435f89ff170a28144b5873500f610ec7a387c506e20c420bcc4db07a20a1409fc1ab02f9027e24c849b198e122407283f302f20a540dc809f027e08040608779047a1e3c6fe868f0d261f0c5168ab312ea33b475c420188a2126c663817909b6126407282010756388c2f9890f156608b40fc81e502a642822f9c3ab01ca058c68f806312410806228849b198e05e426d849901ca08044a38bcd02be048428c82851ae514660728518840304fc22881b9013e126c663848902f20a5424c80e510e621c4116823103f205bc59a8d4b18a6080428ccc630b6908066638519093605cc1f9890f179a25d44ff82010a57381c35b45198c3618e4295420183f2126c66384db0932039419584c5040233b41a8877f0eda0aac2f984470bf20eec28c8d1f130209d4486812117860dd22fcc201098a0cac0b980e50bf2347c4c0890d17860dd41bb81290f2640042da9049159117e618f8415105d17ce31c8eb32002018c1dd8443064d04fe22881b9013e126c663817907e6126409f878515f2039406087791bfa1f0c5168ab312ea2b4c116823106b633b42c683dd151d11460bc86b10d1a06e404f849b198e12240bc8295093208f4228452b888e2caa228c6870be61a340728ce50d7627ec559822d03f2311459a423d81821de411e41b98936331c2448179052a21b424c88710bae1a1c46580c10d5a232c0dc84db07e603940be82850a561e3c228812104f207e41168947179a318c46a445181ca057c487890d179a2acc5e189ff0462314c0b986bb08a2381a295c80716890a5626d828b0ce62bec35181b902fb30b413b80c5044105e624a8489198e126c14a81790ce6365c57d41798a56126424d80e5052a017c66383f310e604042fc8913045a08c47b58bef0cee243c4888bcd12ea259c4ff8d870d7e17844f0817d02f2262a0bec0e502fa019c75e8cbb1e961de439a82b68cef057c0b1812700e605f64758c3702fa17522fcc499093603944a38ab3179a27ec6678d870f722d0409f452b8932126c072829500be331c1f985f90b9e174c57d809f02021de42958947179a274c4bb815f110e16341ab875319cd14ae0728913046214ac487897506b632ec1578ebc8a573dac07282311226337c0af888700fe019c75e8e5d0de632ec4da8d0112f214b44ea86d10da614ac2c64295998e0fcc24d849901ca0a542fc8afb0cee188434a891304621adc0b98a050d7227046754295998e0fcc24d849901ca33144a38bcd0cee333c14a4677956627ec4a38bcd0936126407282a11b0e29f468f8d12852b331c1f9849b0932039424a84890cee19cc57d85f91b2e33146ae8947052a2f344bb877914fa347c66f835b0886309403190649b2f0a74542820d036633326aec0e5198a251c5e68c62998b244c116823103fe40a2647c29d198929ee3ee8b2a94a3178c43249f5877e090c6618a7a8ef72f7415a88cb1b2e039c0b989f504622acc4fd877a93eb294415a8d971196039c1ea8c8f13ea10ac46e49f5876e330c14589f494a30ad46cb81731196039c513812b1aba323c5284d5d944e04ac6ae80d89b2f125c2dc8d5d856a10ac28389a916fe1dee0e786be856b16e46ae8d97076e394402a8d5d0b6a01fc5138d97076e232c4d38bcd02c6039c50789a7179a3cec443807f02c204944758f1113522dfc4d18b5b0d7e1aec30e862913be199443187690ef61c9c15a4d9780aa289c6cb8d1112e204041334d9780aa289c6ae88cb085216e472a84bf11861414349868f134e26a42da8bcd16fe01fc4438d938d7e05843148c779e22277a448c89118ed27665e689d8856b) (ReplayFast.packedGroup 6 0x28b451a8ad316b62dfc43386b50d262f6414a80f107c240542c740c5845e00840988055031e08342718cc309be0f5417680c5165619745ee86f30f1e1f0c08e8bd8818b08bc01082eb09c604c426f80550de62314287878f018a2f62176c3ed19850bae098818f041a137c271805500421bcc2e588c905a71e3c17587c2852b03c414a426b9b2a07c2117cf3505d904d60f48bd682631644098809b0c6a2f7423d8bd900421dd45d7413197b200842c88bdd0eea04d40c7820d050a09ac16983b90752146c39a8ff3145a28bc51a8ab312ea2b4c5ad8b7f10c6219c3e887d3026220e407884ab1bc633b41ad858d07d60abc3348aef03ee08bc0ca861b067a1ad4346880a85a70a140c7820d004209ac09a82ed09560fac0fb861b15de06a41f483cd17b203c45ee85910a3e23343ba82d302820c9c39a8f8915fa1f1a169c3e907aa0c9c07887750e6a3fb45168a2f156625d45698b5b113e378c676876b06b616346f08679055e19a4117884d084a297c41187f3130d09ae0c7820d050a0ed47e78fd6845f2ec475e822e827f04fc19d41358a120a140c7820d198609ac1698021050a063c1068cc304d604d40b68f8717ba138c26f8bd90eea1e3c46680c51a2109ae5ec8bdd08f62c5c03184df09c61e3c010809b210228dc4b58d67145a2d6c517826b0923124466142d383ce04e2135c6f31a4225343f682d30a6e1c4209ac135101e09aa01acb17064e2bbc0fa85ef00690bb60c7820d050a04c65eb8239113a06ac6b68ca2818b03c4010818f041a0a14062851f19860fac1ea82ed17ba1f0c0988a2d146a07dc5698b5b16fe186c2c78c850d6a1a4c80a829485db00840d7811d0f862f7208ec0f1145a25d45698b5b0ed6378c2c6858f16d23214433852305d903160788021031e04740d583d307aa031446287c3145a25d45698b5b06b61dac6f1858d0b1e321443386f50bc60bb63ec8a39031b271c2b940c5818a008208ec021031e083414284ab07d607c46ca80c5919a2f7205fcbff1ef900860c7820d050a0bb401088c1117a22ac060878f018a1c5424c87790f8628d45bf81311e022bbc0fa84f90c36330c287826b182206340b6811d017e1ad43468510872b02cc1ca452b8e9e212a27cc2ed0042230445e88ab0182031438a84990262063c106828515de07d42f785d90c1209dc0be8f2e898b06b40d584f907a504c63c787790f8628d45bf8a2f16b228dc47b896b00c6026c4078b1708f63c4c6b38635014a157c2ae80850a4e148c09884c50a5504c6856813118f9223e3ed881c8e2b2f64062cf01018913e63239078847b13e4347823c818b008428680c488f71cd43998bfc818b126c142847b04ee30b4062818f044111ee01088c1018222ac3c788bd05da063c10682850d1a126c23d87150c8e07d403181630fc7039c46a47158e66059a26ac1f103ea00a40c58189001e17641e98f91192d11ee5e6891513fe28d435e87c50c3618d439a89e6804311ec010818f041a135424d82850932039466381ab05da05f434686110c36182435b85d9140a17bc4e08aef0da3018c0b1461183e207d40b780630bb708c4682816289f303043bc849489ab142423d449581ce0a6e3c787c3145a28dc51a8ad313822dfc2c7816302be1afc35d80190bba1a4c63b416b8ef22c32010c18f041a0a14284849b198e06ac010817d0d5e176427c85ef02d62bba010c285031e08342848cc703560fcc24a849b077e0ed41dc841902fa00845998ccc80431e3c2ed814317b209bc3bc80f103f21f0c5168ab312ea08bc65d8ced06b6008475e426b84d60a6c596447b850a3562176c6a7050a063c663849b09b604fa0c7c6110d4e0a1426a82ed08f2184454281430c221354142818f0d4636246164451970a41520c7c3d10676121c0728cc702421844142845110ee145c42d80cd1b7a28dc4e0815d00c607dc0c78d6e88a30f4419d848701ca11ec66381210c220f3c2dc81530b661144019815d122a28d44a2461187a218445eb421b965a003c10d82748cab0cbc42646118da213541e8828508f2331c23b86110caa1f8c0d489f502820ea46bb838f04ea1c5444749f58caa0f44663833b08f21b4426a8285028609d43468bd90d62389c345878f166a36f430d8b4a8fc7050c13746558da22f72308c6d1079e184446289f48c23117c1e88cc708ee0cec23c86d109aa0f3c1428143178e2f6433e8e270d16195459a8e27028613541d48d77071e1ec430887e310652cd607886f30f1e1f0c5168ad316b6163c2c68c850b0205bc14a4ad981820e8c3798fef0d7e291c70d89fa8da3121436888cb08f2135414285a515b2116c59a848901ca27b40318b41145a28d45598b7f04621afc0b7861b03ed2d0637980e50f861e3c35882750242057c4878957156625d45ad80f4966b1354060815307461bcc13a868d08ee1aec6bb89ff16171e1478d4ad989aa11e436885a5090a232c1428b0b04ea1a343588ad90182406c4f64ad996462b62585c48509aa11e436885a501ca232c142812102a6057c1e0890f122a2acc4ba8b5b146a2b6469d895701e92b6624286d111961e3c3e186f3091116961428e2d185a169413746d187a21b445eb49ef9e221ae2439cb0b10cd1b463688488905f243c5e6891515a627fc51a858d0d761afc83a86630c3e18ac4f046d1890a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52638488e681eb03d40a481ab018a008432d81350c36026c35f89ff170a28144e089fb16b62acc32e818f041a0a145498bb710520b8c3c78f3b02161f1484781af04e7034c75140f5818a008432d81350c36026c35f89ff170a27ec5ad8975156603d432e4149818a008432d81350c36026c35f89ff170a27ec5ad89751566197419d80f581ca27b407a811d00c62b6209ac0c50042125c37982730c3604d40a483cd1b2a1ccc3e38a2d146a2d6c5bf86b50d2635aa1e6ca8504e505263238272826b052479a8273092e031404d8021031e08341428e2d01d2186c3798a851b2a191c39987c7145a28dc51a8ad313822dfc2c6858f026a1ad4291868d0cc610947d141499e6a026c13980c5092e00840c7820d050a38b40a483cc884b191c031807500d22bbc47585ef1aa2175209ac647014a0354212815d00c601fc60a8aef07a6061c2f7800f026a1762212c12516610f3654286f31b2a191c39987c7146a2dfc517889f16b228dc4e08a2d16b625d430d842515de018c2ae855f098a37841e6844501aa05740588356879b00941e644c5a17a1ad2222c53b0a7218144d78e131545052614282731e6a38b4542861b018a125c01086f3029209dc6ca868d0c8e0de63998b4c8293063c14282731e6a38b45428497018a026c10683790a3e16940a98149046a0f0421fc8a115dd0f36070835a86f309cc0628021119a3652139cf351c5a0a140c7820d03e2062c71381b7996e07c209ac8071b5206da062c135092e232c0c7820d050a04d41db8a8d10ee031404d80e70a1a0cec0d5827313f60de4559806316d608c2139c6bb0d7e34d4346861b04e50de609a83b7050a063c106809b11962a3407389fb140a2acc4e0822d02b607e40908410835f08c40b1816f1f7904d60c7820d050a04d40d78063079a2f5c1bc81ab028e053472143cd813610fc0d78063119600840c7820d026a0eac6848877116a0a1426f80e90de6031453e84ab10e2057c1e683eb06ae0484577832903523e2221fc8cb0042063c10681350756342443b88b5050a137c04d80e90de6031421f84ab07aa0fac222861b0d7e27ec5598ad316b608c4116858f0b1a378464286790046060c05b883f1301111634586f303ee22845fe81471a6a27ec5598ad316b608b42c7858d03f216047138274887f04d45eb81e5984a07920d7c8cb0042063c10681350756342443b88b5013603a406281af02a60de609a83ab050a063c10684df17ae06ac46580211a1221dc04d80e90de60314137827703d208d434686770c6a1ad456b89fb065219020d7ca7d02c504d6465809b01d20084062818f041a0a1409a84e3116a147c1dd81af06f210fc249892102c510fe07486f307a60fcc21f815d121e25d45698b5b19da15e43b5858d10c608ec3348a65109910fe090867c884b17bc11a8c7b0cbd0de60c7820d026a138c14288b50a3e0eec04d802100c601fc1bc84ab0c8e0ba21bcc18f041a04d42718285116a147c1dd809b00fe018c1f58672835f063c106813509c60a1445a851f0776026c11c83eb035e018c54181f684731aa4142818f004212ac11c907e835f0a1404d8135116a063c10684e3119603a4062802107d606bc4878162835f232c3548b5b0cf22a1441c880b03e104d604d88cb01d20084062818f041a06bc1dd813510ee16cc77c844507aa063448786d118310cf60948ec4831b03a46a686f312ea2b4c5ad8de306b61dac2c7858d190a009415c818d12a904d604d88cb01d2008437980c5031e0834142813514fa37f40af81630252018c19e89fb0d7e34d430d82ea867b2acc5698b5b0462163c6f0886707c23d8209ac1af067a04d4450433d835e0cf409ac4930016330c6b78134867b0eec0c7820d050a38b46088aef1986061c0078235106209ba175c4c503e906be010809b119603142dc81af0b690ba60fb81f5031208be0d583d2835f18d407486f31f2e1ce403f8d490a4e06bc487896502ba359c78989ee835f03a4379807f0e72352429385251f2e25d456985790b1a06bc1748a050d6a1a3c11742e9938225ac0ae8d6713dd08be291807f0e721a4c7bd8ae3131604a46b38e5902b906be0748125065a15b40ae8d23121a2f345e189ff06ea0de444086b4818b3654062413195a62d6c2c68b6910ba1d3c5aa40c5818a330c462818f041a0a52062c8cb01360ba407488c5031e0834142851f077603141f68b2b023b186c32d865d00fe34fa062c18f041a2314142851f0776232c04d82e901d2008437983d3095606ac6ca896303e208d4137812102ba28cc487409b831e08341428131018a026c1df88c50a3d026e0988055084a08bc01086f3031e026c25583eb160a06ba04dc131084a0bac0c7820d050a047404d833c884b0bac117813100aa00840c7820d050a2c5c0fb83eb0955047609882eb031e0834142811d067b07d40d681ab03220f4a08ec13100aa0bac010822f031e0834031811d09560a561f68b2a823b1cdc51b896b145a2d6c0988055052a008411786f3119222c4642838d10ce0474314861d12022d3c4f0899714723d947f1843f07ee0bb674887d8852b0bac062813100aa008411786f3031e08341428141075212ac1f583e9079a06bc0f881f7052a06a458b8f890f8e0ca451689751fb20d5a175c1311b290a5639b8b17148d0476379878f0f86) (q (ReplayFast.packedGroup 6 0x117c147816300c6258c7e181b280cf125c0148021020205e439a81670c56187c07a87c7146e28d44e08b7f09363f942ea89df031a1e440338c1c82cf05e401080290202059c24d4179804200a4080817903ce186c323873301ea2eba0bcc021005204040c7849317ae300c07a8179024204ac80b83a31c71079e22d828f03ee07d40c581b38bb206cc5eb41af8c6a1ccc5d7418f80520084080849707de361a033c06702bd0636379873502ce1f1c3158a3713be01cc4e08c1c80cf019c7a6417980c611ec1a641678de62f1209ad0d5180503366718834818f0e5c0638390813f30744ef4029804200a402f8157092e03a42d6409b874631d2014c5b3004200a44b8809f019a2a1c04d40cd804200a44b8807f0e6e16b406681351dda03a416c4135804200a42d6809f1d5a125a07ac6f3093503363ba8779116e0e74647409f804200a44b8809f116e323c77683ab0e6e055c03f85ad018b1de416c409f8042055c03f809f0e6e0b64051c7750b59027e010802912e2232c5438bb91dd9026e1d58cfa80a70f0424c4029950a01fc010802905fa245451a885b0b5a1a9414e86cf0b72301c04f402990b616b403f8eed01d2058c48a8a350b721de45824021850a063c106809b018a04d407a818d00a60084271885b0d52147c0bc83d306760fac1e081f7019a028c0a9822104e9008602980f5031e0834142802100c604e2010c0c500520084029809b026a16b42d980e70f1e1dd43e18a37138205740948a2d15a61634059858f16b6149c64288eb071a273c2b9413983ea079c0d5813907a500a601480cd80a616ca014c4df018a008404d818d01ea04d40c7820d050a01fc39b802907a60cec37980e50f8e28dc4e0815d0242033413a83eb03ee028c11040cd80a61a9a014c18d01ea026c0c7820d050a06ac01480a303e9014e0c680f5026a026c0c7820d050a0334072805302ce028c10e4167826a026c3f180cc80a7026c09a80cd01ca0cec014c285031e083407a822f026a136c0d58029001e014c65340cd826a026c01080c5031a03d40c7820d050a06bc4f68167014a08bc04587371a8236ec066829591623fc2117c1f51efe08ba0b3c167018a008409a809b031a06bc0b18bcd13fe1aec2fd8915146a40844888967121e2d6c5598231045a042c2f08667052a17544ef89e1078e11cc49182e7147e218462f87231ad22c5214ac167018a008409a809b031a06bc0b18bcd13fe1aec2fd8915146a40844878b5b13da03d40c7820d0cce084c49d894116ae261c31586e30f0a03346d1901e835f026c0c680f5031e0834142806300fe0baa0b3c135013603d40c7820d050a1afc4fd8a05156627040b3816300c641640fb41678042031404d818d026a1afc4ff8b852042034c06f81af02ce368c5628067047304a45e94167813604d407281af019a0a1419d81ab166103363c280c50f1e033426f839d153e0ce40b341af826a026c07380c5031a1afc4ff8b850be21f120c6c135018a026c0108285035e06345db823900c622840528bfd05a62a4c464878f08220a5435f8bd3140a27fc09489c1170a058c3e180df0ec62b1484742958136031409a81af050a06345db823900c62ff41698a9311920084208878f0c520a540b18bcd122a27fc51a86bb0f863dec3b1908e852b0a140c68bb705a6232411c8bfd0c3a18a4062809b026a06bc0318a9300421044390872b012635bc45080a501be11145e8868d0a1a0a52222c78f02523c4447589df0dae1a3c3b18b6288231e3c6c787c519221a3c3498a37146a037c4e083cd96fe364a169c09b04722ff403180c5026a008423d82d318d20522169c285031a2edc09a818f0a1a0cec0d586c502f90a560c6828515ce09da11cc18d01ea063c1068285043b2b9c0fa418d81ea063c1068285031a07d40fb81ad0356281c1e9418d813604d401086f3018a06bc0c7820d00c627b40c688c905a604d4062809b0042018c4f6818d119203d40c7820d052a08e20c6c09b17fa04d4062802100c627b407286f3035e0a1423d87c7145a28dc517897516b6270444f835b0ed6057409086a7031a138c42d82770b5a2a3c405418d8de62d6c6f08c85043a06342d641af81ea04d4062809b0042063c106828509be0e8c28f81af0de6039425583eb07da07dc0f8806311422ff40d689ed014a1704464885b145a28dc517847b12ea2d6c4e08b5906b63784642815d079a01242ad85210bb21b242fb43cd879a241c09943cd800e24043118424835f0e8c26f81ae81eb03d4323413f800e2b144838da3026503d606280f5027e1cd4010809b0c3604d403f8a8502931afc5d78d41140a27fc3b7876301a6037c4e08b8513862d843e281490ab9059e142818f19ee04d41108410827f0f3409f83a302ce06be19d8c251a1e22840a38339071d059e07a80c502ce1ccc010861b0de606bc3e34167831e04fc062802101ea026c30d81350cb22ff435f8db913f61bcc07289ed12ae12ac5598b5b1bc2057c116823107aa00f40578015170104fe32383cd018a008407a861b026a063c1428733150a059c7f7813e884b01d4012855e879b0314010861b09c6137c3c784910de61f0c0d7ca3516fe1afc54240f5818a008432d81350c36026c35f89ff13862e1450289c10cba03d403f8737023a40842ae87c70f8a2d8406980df0ec6) (ReplayFast.packedGroup 6 0x125a29cc2c1057a32bc3d88a03070e2bda28ec03709310f9e01b8499039e18dc01b85b705e6125c1d783e70296280c28e43e78c6e08f646a878f0f26039c3ba868f053500de31b8639039e186c11e8539074616dc01b806305e602344f685f907ce29d441988b112662354672868d0d2e09fc79c45f98c6e00dc11e85390b6e073c03189ed193d17c643c885c8a771b6c3d8814b0af616a201bc61b0c7218dc29c83a3064e0c945508c250a7620cc59588b1101a18542b286f9006e0fa4165453b99620fc437b803707a632bc36f83430f621e0454f45398a72073c11e86f30c6e18e431686210b6e14ec458878f0f8628dc51a89c116fe170473b89de8b83160406a80e10b4b3c442a4cb3d00ca058229dc1cf0de618b431086390c362cac3e6853b0a921e3c2fc87c28b03058c0af80711e21152637989f11ffe199433380e510ca2b3c116453b96561f3437987a50d7514e60e7823d0de618e430d8a5311623c2c31b823d0b6e04ac0e786f314a618e430d88b1167e1fec29c8549181e1b7c42a8d910b561a3446a80e91a49146e3168621146e28d44e08b7f0a363f944ef4539839e1bcc31c87eb09e6439228dcccf183a004c06a8ed8847b18dc31c81cf0c361d746bc83b9047a14460208da6847b1d746bc83b90936369c11e88d48a1f26bc296402984ce0c4c01483108a13198c4f844f980d23c5226dc42d1dae1ae2248c23120fa163a23dc3b305822fda22fc7350f8d116e2228ac888a303bc06e8ac4877f0f1c1df44458c5a18844f043bf855a218c32a83528757138c19fc6b117a90c060b88d5485ef105438c82f685d70b0419342d38fee066c12e42b189b20e3c203851e85331c8c39686d6821b1cd4086428589862b1a133c42f1ac100a61588d22804300a40108bdc84870bac19a420d909a15cc4e68a6280e721745518839209d00d63078d74804300d403986f3004200a42db820d0b22434c5d7420d804200a412187330b6d04763a786690ff900d60148bd9006a047401483b504ce01cc3ba802104862e44106403580520ed4010824305321cd419f845b0676125c2098034841b34d42db411d804200a4121811d0b6e16443998284823b0834039802917b21dd40108243053216dc2c8811d0e6623344ff8db7170a1e3c3de420d804200a4121873500e62f643ba87c7146a2dfc08ec029004216dc2c890d318d901ce08e80210052090c24c85b70e720b4c01080290202434c039411d9aae00a414c83b905a6047424d8cc7006a104c764411d804200a412181010e66083408e878f0f8a0474010802921a61a5c5a5420d9aae047401080291fbe2a1c45b86970912083418083ab21a60efc2228b4b0f7911160148fdf004208345438029162e0a645ec81450ef2114484643bf8756355c01080291fbe2a1c14c83a9041a2c5c08e88b70f0e1e2c5ec8145211a11141df877908a3346c1728d0e888b34a408443bf80520a640a2908d01a22f6401090d30d7e27ec5598ad30b1a21d456486d7139a3c5c5f78572875700a42db430180522c5c1d4802104860a6419f8c2520de0f4a106c02100523f7c54382430e6a047445b8697041a1262175c97314c90b4e0148590850b1a5c106c09b17b1047624d8029053234ec2c88029077e008412183b90e6a0ea41da80730c56187c5ec80f10ef2026c44a87c70d2228b451b89e1130e1754559897515a623dc4e48f17197616342b9898b065e1e2416784c906ed026e3bc8ba480e72f64033c779175d017e570898c80530834039845f01360084014810100ce055c02f811d050a27fc5c282d301ea1262169c09b0042019c0ab805f041a117c039811d117a29ec3d88d82850b361c35d900f1b0501ce106845f01360084014810100ce055c02f811d00e6361c35d86bf1fca1384458868d0d2a403c2d58839050a29c480f829d8de6218a142c1571382252c0af81e7049a2ac44ef407382ae27ec50289ff15a627045c2815f02c64084093812300e6027c47586e3043a1dd42c687c70e96414a10ec157043a2812106c02100520404033815700be1cd470782850f8e0834147c77511a90a1651b8a3513822dfc0f3818c841b0084014810100ce055c02f87350f8e08343bc8498841b383c46a41b39a6a23520bdcd370731026e01080290202019c0ab805f199e2f3448a89ff146a026c39a8d35031a1f1c3e287410f1a06cc173409b88be0084014810100ce055c6678915146a2f344ff890d16ce2f0c4878ab3013604ac02f820d0d763f94810811d0d2a36c414287c50f861c8c3b182e702f50a166d18ba713c108be197878906f508764e0901b02c5083601089711b31079e0af816300e61e420d9c77111a906367d886bb0d7e1a4475d40f582ae3e847ce8167159203d404f807320e2058a07ac1570601027e09381231589026e4b88157020222ac52288b080cf0084147806708be026c4b8818c8137019c14780290042040407a8ca10746026c45e88b100c622845fe86970366125c5eb86f3184a031c3c281a50f8618a430e8a2d146e2d6c4e08c85013d06ce14780f50a1a328207ac0f5004200a408084970936035407081b30de61a5c6c3843113fe2b1422841b380ce117c6ca818f91623ffa07ac02100ce117c14780f5031b22c4836417980c63f0a07ac02100521a5c5df80f482cf1c8c73640f580ce))) (q (ReplayFast.packedGroup 6 0x1dd42cf86370ac6168401b845b0c3618e4316862101760e6c08e8ea90d4212bc5d984e711a61a5c6c38be3140a27e420f877d16ce3c84685411d879e0af464440bb8a3a073c3ba86390c6e02ec4d189a716b62e1459786b2817700dc2d285030c7218dc01b851d0c16073c3ba86210c5a116c0e8811d0faa10c43e1841f085612c44c5823b0d7202ec4f045a58a0e00da1b6c58101c6035c2d240bb8a3a073c3ba86370c16116c31c862d0c421e243c6837306da1b5c3f186650cc6199c05d81610862243c3458f728177147430581cf0fc61dd40328071167a1b2406b80bb0dce28d43e347e38d762f44502806500e2270459e80d702bd10c65168a37146a2b4c5ad89c116fe05840b181250252038c47585d50d7610c433286f110ba283a3eac7a5145a28dc51a8ad313822dfc0b08163024a04a407188eb136a1f4629684308f4b2cbc3e387c30f1a3ba208ec60b039e18dc28e862d0c42039c0b182d9121e24545598ad3146a163c2c687c30dce04746d1479f8b0e2f9c42e476b808e0c4238ac06306720e4c54f8317095e382c1b34565806e182c22d851d1d9a14442a1c0e7141d144628e81cf0eea00dc31c862d1c3a268c4d389a916b62e145bf81c30a221aea178c14b0725000e31b85b50c6e150c01d860b08b6186c31c851d0c5a1884001808d0aca148433982f10eca2cbc5168a3515a62dfc218c4310d7519ce1cd815105ca0c941908aad05820cdc3d8839285e30bc430d86370c72000c2a1808d0aca1484305803b08b6147431686210d9219cc3b88715091a1d7655683068e2b00dc305851d0c5a18843478f7b0f1e12fc4ef8a6315924114368c4bf0e0a1c043688a79110a212c238850316a20dda368c9c111ee16041be80e31e2119ce290803b0862275c569877d145a2d0c33946c98c1618e431b851d0c5a18843ba843115a6274c5368a2d0d67219c345c7c30f8e1e343728ee88863163c2c380e301ae10c2178c61b0c6e18e40018543011a159429080370c1600ec22d851d0c5a188435d89fb140a27fc5698b5b0efa2e141788c6b0ce61dd43e187c70b1e161c3c680e301ae2b144758ac90baa1b948304673891a1f5418342f187360544172832508362ab45f184af11dd000e01b860b007618e431b851d0c5a188421a807b0cb20bc433986b3140a1aec32a80030eea22940b390b080071acc4eb86550f8e1c8c14c82e70006198c4ef46738a86003439f8765165e1f0c0a887850f0e1d244528acd0d761a342be85a88007000c2c680e311d50bc628e861b0c7218dc305803b0cb201ec2a1845b0ce6017c34586c90e7e1d943e187850f0e1d2417886df0da21c463ff85c68da330f441687cd0d762ae442e42f185e22eaa364c60b006e147403d8659086a1acc50286ba8d6719544e0896b02c6221c33b80d711cd1a2e28e860b0cb2195403d8b2f0cbe1b5c35d8bd1140a04944e08b468ce7147431b80370c1600ec32c865500f610d431686210ce6268c4d289a715a6259c5e680030cee05844438b3d000e23ac4ef89070dae1a4459781328ce7387401b40038caa000c06b81631222259c33b86730eca15b42c646778e460c4438587c48ce70b9c4c889df135e198c4bf465f8e461e343e246599da200da32ac7711f3d191e6178a2c8c831f843ee8e61112d183e4158aff1e89143e20f8ea688b714740e7850f0c16337c074845a8c1333a4433453981de371228dc50720f6163a287c6370a1e16da288c3c70fc9143e0e8851d006e18dc316862100ca01c4287445b979a27fc35d8915146a243c56987791536163c2c687c30dce198c3a586ff08b5143e07485071346269c4d48ad3179a2dfc0af86bb088e16343bc85b4888f02cc218c663158510065ec88cb1b2202643d842d7897e2a9201bc0370c720b5c35943018542100463842d78c7200dc22e860b00f6031422381cf13da331a157c639006e1174305807b039e03143cf8467083618dc316862101ce058c4878911156625d456989670d661de465d858f0b1a330408e898b055e0b5c56442af8ea615a41aa8b4f055e143a08ec9b313c20c0429640c58c7233cc01b406181d2031202fc0e7188500de01b81cf0c6e18e430d843100be047445e84530ca2369c595849b1f32389c030411d886200dc31b811d11a913ce2098398823b073c31b85b70de601ec0748cdf19ca0b6448789150e461cb45698a350b1a1f0c3a5866308b5017e01b81cf086218dc31686210c72186c02f86f309e622c459587cd0b6e01ec46a80e919be0b6448787230e5a2b4c5ad858d023a2172279c1cf00be00dc31b85b700f60ebc46a405f89e610c431c861b117a114c53d8b3f195e017c6638415104d017e30d863900be073c01b8f990935017e657805e89e710c401b81cf0c72186c28d85110c3618e401b84310a3622f459f87eb039e369c7f584f28a37073c31b85b70a3608245e785388bf31c8c4be4539a0423f942228da30f861f143b190528863182c30d8639052a126401b81cf0c6e18b4310807b086223521d7c697075e1aea218c539092d0ebe218879317a228144ff878b0f0e0eba29cc77501ce058c16c890f0e461cb45ad8c308a3b18dc46a43e78f6235c21d7c12313822e14443902111cd08f61d7809d131100de30d8639006e0a5401b86370b6e0ebc0e783e7064e0c9428e8539047a) (q (ReplayFast.packedGroup 6 0x1f1c37f8119023a000c310862d13be28a450b836d0f321b4c288873c81971884316800313be046428e860b146e28d44e08b7f0d7627c467580e301ae1e442a440bb94521dd43e387c30dfe1d243cc8ac906da1b943044003823a285c28e8097039e1dd431c86370006199433488410d7627ec4ff8ad3170a161c3e387c30dce1bfc2fc873c8007147404b81cf0eea2b3408e81190a3a025c0e78775017600dc001845b0c3618e431b86bb1fca1a3433181bd135e191c51487750f8e1f0c37f80cb0f3217e417a8990837b147404b861b0c7218dc01b860b0d761a3408e8a290232073c3ba80bb0006116c3168279145a1f1c3e186ff01961e642fc81bc84f32b4c13c411d8a3a025c0e787750c1618dc31686211366278408e87c3145a28d45698b7f0d76198c33282798b1a161c13c82f2823b18b431089e11366046428e80970176073c001860b08b6186c31c8637006e1e1408e86bb1fca1a343318665019615940de84f102a60e6c54f85a90b7635120dec51d012e073c3ba86390c6e06f413c8a2d0f8e0bd634586e70f3d09e65698b5b0b0e1bc442e41bd8a3a025c0e787750c1618e431b862d0c421e943ea8a2d00ca01c456987d081971e1439f878909e2054c2d4857d01960ce413c8c95153e24cc209839b19ba228c0de82f50c1e215c2eb86d910660f3c3f4411d8eea27ec50289ff15a62d6c4e0877d170a1f1c0e8811d0ad216342c382f381c614b20e8c6e70dca41842c3411d8dfe264c50a8a210e7a1e6403d850306e6058208cc51d012e073c3ba862d0c42046408e878b03a22b244f08f7b0d7627ec5ad8c8483a3047428e8097039e1dd401b862d0c4207441c489e11ef620f435d82ef93f627fc5ad8b8510ba1b943e341d18eea268c4d389a916b62e145bf87c70d761b942f8411d839e147404b8775006e18b43c987c31ef6102c51b41198eea1e1c3e18a2d16b60e3204bc037039e18e431b851d0232111450b81d105de102c51b80970daa1b4c3b2873d0f8d025e01b86390c6e147430581cf023211140e886210c5a277c22d82ef081628dc218811d091a0e6c556849f07a6309419282f3012e0ce420b411d806e18e431b851d0c16073c08c844503a2188431689df08b60bbc2058a3708620e244d38bcd073629e405d87c30f8a1dc456486fd0e0213cc23384b5155a222c2a0868d0d2e1b7c3d881530a763aa4179811c89e700dc31c851d0232111453181d108b6182c0e786210c5a277c177840b14f228dc3e287c30ee22b24380846308620e244d38bcd13462acc1cd898b10960f5444188850d2e12bc0a986a10f6215041608aad197e23ba231c3c90976212c442443194c61e3c59787c30f8a1dc43688ac888171df41c4c50f0a0639fc28342ef83a2073c28e82ef0eca1e1c32c87c285df0744310862d0232277c0e7851d0cb2059c32a82e683a3186c31c8637006e147430581cf0176046422286210c5a277c0e882ef1cf610c42d2851d0c16186c31c8637006e073c05d8119088a188431689df03a20bbc73d80e70552000c49988a5166233ac5e689ff0d761a341c4883714f610162738896871300dc4d38aa685df229461e8b3f0dbe2c6c3d641d1914a1b743d987fb167e20b47c784070fc2118c2d28aa0823318e430d82ef023207444528cd483a3046428e80370c16116c347840507121edc01b860b08b6018c0e8807b17c60e6c25784c1023a054c699411985de00dc22d861b0c720464205868f09e61aec0e88b6c881722944288307105a102c556849f08c513ce22d851d0c161a3c1c4c05f141d046622d851d0c16186c31c8389023213cc452868f0d7628144e0853f0aca15061cd82c1064e018c2a181628a7f00dc30d863908b613cc452868f108513ce6b18c3d081629ea1c4c565071110163478dd2871318e428e80370c16116c30d8a0f091a2ab4183868f097e017c0e88be282331b7c22d82ef0a3a18e43d88405114a0e2424f81190aca139c23fc7ff0896200a202c637006e116c2dd87610af6000c00784050d1e3b52202c41b086a0e6c1798dce85df101431c87df0bb21f843ee80bb006e116c30d880109e611fc34782ef10de2cfa177c41b17c612bc25f84c10f62054c38e86a105de118a279c6390fbe176440086dd0fc21f7401b845b0c3621a47a184f30d56151432044f388361a3c42c8be315fe12fc26087b102a63aa2202c6390fbe1f843ee80370c361b7c27988390eae213c429875f10d21a3c1e986bb140a27e43be8b6718d63d0c6858407080a13047c944f38c721f7436f87df0bb202ec01b845b0c3611fc34786bb140a1df463587b10a7e16ec3b088050b36165c30c840f09e514fe31c87e107a6116c246447f9b2222946c040bb8c6e18e429f80bb0bb21f7c28e87e308b6168431b85630b3e16542a080bb0aca18e42b086c90dbe11fc2ce80370fca1aec502877d18d622944278389113204623f2c6df0d221a3c4528897109e0e2427781188fc7116c2d086370ac6167c2ca85410176159431c85610d921b7c23f81cf0c16186c01b851d0c5a188422285a513bd11fe1cd811d08fd1b261608f0888ff1a841cd85bb0ec20e4c23f8d5a8b4b285c531836d179a24544d38a350b4a1e3c3e187c50ee22cbc368873c8b4b141c20d842b083e3eec18344318c1600dc28e80e71d9902ee2b2851d039e) (ReplayFast.packedGroup 6 0x1afc35d861b0bf611ec20e8467096208ec2f8890f156618240738231045a178433385d48c1336b42e3446788360ad420b80210be6281435f861b08f61aec2fd8a7101b218242338eb11346269c5598bcd110e1864307892f05f9183e2fd861b0c1e018c0b08f110b6a27cc51e86290d3a199458a46198042039c1188a0d045a3b742f0803d1e91183e13d82e88c13008420d82b5082e17cc50286bf0c3611ec20e80d917ea17c22ebcd6f1bfd11ee1d9847b0bae2cfc18f808905ed17ce01080d913821df475885f1096e140a2f8c6b91166221c7888a128baf0ecc23d83268b973cec218859b82be058c09284f8882f008425f82b501b2140c4d189a113522b4c5ad8bc316ce2dfc35f86bb0bf61a3c2eb84171e4218a42da44178c36106c43085cb0f9a20647c042b58042036415a84170d7e1aec2fd859b097e23443478503134626845698b5b17862d9c2eb85b50c523dec7908a3f1629175e2fd83c907ee0fec2e5883b10f20df41bb8125025223cc199896d130e27742ee80e30b11172e4308863110a177c37587691ff1166e68a88c6882f008406c841b140a27043be8503095e12c425b84bf13161ae446384370766105c0b0815f00c6038c06b80e7158a09ec01d8327057e0cfc0074417824a3c440718ed70b690ad64b888c71a3229a206cc3db07ae0364215842d0436166c14f841712e229a44d18b5b10ce1dd446382b4882f0f6c1eb80d90b360a7c214842d08560f5420d839b0b4a0ce420b82b50f92052c54f839308ea356a20bc41b01b210ac21483db07ae166c14f85a50296105a2d2c39b1a52395a2d0cdcf001d105e1ed83d701b2105c2cd829f08520f543ba8fe3176629b458586a08b37036410d8417085210b421583d700aa1bcc7f18a7114da25ec3be8b8514d20e945ee8a690de61f0c5d983530a061e1419490c1153d105e20b8590826f04dc846441781b216e43ba842d0856196c10d842907ae0f6c20d859b0522168445789710982140c4d189a712ea2e143e1841701d20d6a20bc39b1a523a0c005833905e6105a2d0c2910eea196c2d985a109823cf428180631142268c4d38be91b8602945ad8b85024e038c42f87c30f8e2b143a4908e8b431a943678f0520b9166e3ba83d901ce08c45678fe2881f0a44836421b881e086c2dc4433952a08c210dc40f0d4e0f5406c842b086610b4207865b083610a458b8af503560f4c02a828703ee1dd42ce83d704360d6c4bb8a6d1fc5086e14380f1030e11d410d443381b2106c2158429085a103c32d82870b3a10cc07380e91d06166c2e381ab1e7110ce3ba84330b42243a2cdc40f0d4d10ce06c8775085210b41ed84330b3516865ad8fe28b3b02240d481f48b2b132c2a9c14d0b3910ce3ba886712a21bfc3ba886714da274c2c7858d0dce1d2c4c98a150e7a154c0b1440f81b210a4216842b07ae0f6c1ea841b081e1dd44338a7114da29bc4e0897b0efa274c5c28b7f08660a7c3e187c70a061afc35d868d0b2a057c0b1858f0b1a02cc2aa803d003223f22cac61b095e1e1406b80e701c609ec2ca839b1c123aa42cec1471d05165613d861b095e0dcc5ea81611d06155401d88fc88670a0c58b805506b61f0c06880f1123a3f0c3c78e271cc2050c806440f97ba0364216842908560f5c1ed83d9078e106c14f82b5118e10cc25f8503134626a45598b5b16fe1a0c35d86bf0d1a1a4c30d85b50c5217544a081bf04f6103c044814f11b1103e13d8e8317aa3ce420785c6886703641ed83d7053e10a41ea842f82a61eac754429f8de603a4439835a81b30f5c1ed83d9078e0f5420d8021086610bc06c8cc3053e000c2ca83bb118a14fc28f828901ce2aec11845958042000c3ba8bb4853f330c464828b0bfa2edc2f983a307721bcc074835b12f225d44bb891513aa28b45368b4301d21bcc010858d10ca1d3c334884d0b82298206cc021085e10cc1ec83d50836165446480d9195e0e8c28f8c93053e039c118894914de16e43ba8fe281b3165406c85cb083600842198595119210bc06c83b9053e147c1ea8c030eea1e3c2cdcf511fc5165601080030b36040206cc3d7004210cc21783d90256165400180d90b371dd435f8ab91fc516564b888b102561654073823113b2251a2cbc6cb1fed165614b8ac10afb1bcc074857b86b633f40af456f82a61a9c26545699e66140c28384b50acb10b411d4563851633222b0cb5912ce1c9c387830e8a93107428245458de603a40af803d0a86275c50290070b1a1aec35f85dd003217ec2234543807a25ec3be835b06ae141c28183d7002e02c474e45418242057c0a2453f84fe2b7a29dc0771b65082e2e887db147226445218be1108e15bc105898e8a3b232c0018bd90d7a27f444f89ff138628144e0807d0aba34b45b08dab02c6029c00f8df88a231e7480c44f3891a11b61e98aad1449116e1928445893e12346ad443181c62412209c8c708170e8471d408d85ca023419243638856107c11d42f585de40ec11d42f3984a171a177c41f1c9909e628385030856107c2368f21037b26144ce84d0823b0afc160800f0dbe1d64067411989ce1a82065cd1b133e0b941b1838e81771dbc1774097857e3eb2001c62d0c42147430581cf012e1dd408c811d0006277c06580bb037a30bc48741bd8c7218dc28e860b039e025c3ba80cb0f86)))) (q (q (ReplayFast.packedGroup 6 0x37c07380d303062c644658b81123e248c332810b148221844318b150dd6204417382dd11b600fc02281608c33269c5e6861901a61886057815e8c3326a45bf86bb0cce1afc2fd89a316b62acc109893b127a25044c38a650bc2177c118886710c2039c3a1884d11961dbc30c43f98462039c465822b07f20f241fa8503134e26a45c28b7f02161afc35d85fb0cce06fc49d893d1282261c53285df10ce21843b7884d0c33188413243f98462039c465822b01a608141e38fe307b60fe43b1876f10c20b9c33681bf12822994426878b0c4221f430c8d8e8c43232c3c58503134e2e143e286199afe2352102c5db08d60814239850310c226a45bf86bf0d7620642ef85fb169e28e458a45db8bb60fe45d88be1133a1744333866d14721aec4308863162a02ec50289ff102e1d8c173877d170a1f1475b85030f1a13420d3c245034e008435f89fb140a27fc5598b5b0efa2e14118822b01be055c07380d31196140c085850708d60fd42ed899d07f23c4430c84d1085a3adc2b48bb10dae19b405d43f9927a0fe435c4619804208ac118815701a611ac1fa85db133a039c465810b09a21864459823b2042059c36b4619883608c407280e702ae04841ea84291d52015c3d845db927226141fcc21307b619b4430424596ea3ad20d3c1d5034e094c3618244834f075402281dd07f2176c06f80e701a62b144ee88cb000e28fc49d86bf124e27ec4ff81a715662d6c5c285cf0ba608ac0df83c708e6218458a80bb102e152e09f87c4848b055c1228228826b04d4241d0d1214a225a23eccf10bca30120bec4bd171501ae168806b062105660dc85b3036a06e42c8815702fa008403d812b02b2243c559891116ea2d642d6891315a61dd42c7858d121a1e343c4873716d2149c36b8da308fa152c6ea81a1047511f6871855d11d618942b5894e82fb06e42d681b50f1e05f40dc859102ae00843c4847d09061cdc30c8e70890706e42d9447d804201ec095815912222d644b38b750f1e1a943c48785106a300c241847d0e6a18642d9447d8fc211f230cc07b025605644888b5916ea18ec21d8c1b1f0a02145e48faa89071e2430d813d0c7e10ec39a8c1b010a2f2486d4319909e2afa0dcc021006e06e45ec83190b6e1dd439b8bae863306e43c78483063227fc4e18b85140a25ac49a81b917b2008401b81b50f1210ec39a865517922dc42db448380420eae01b86be86330c6424c41b9804200dc0da8849041106d60be80210f1e138c0068289051600dc0da81b8851f1e3c35884e30f0a39c441a41b980f61e3c35881b90d7e2f4c3208897140a0adc37089c1110e183a0dac02102fa1e3c271800d051600dc14486b10eee20e435f80bb0c32368a0bec0210f1e216c45588b1006e1cd40dc8ff4801b1e3c35887850eee20d40518933001a053c7818274814730b4241817c80234084147878f0146188413f84e30d620eac06281210c1e09dc008800f036a2f5a062c021018a01ec5e94621804201ec0958021018a2f4a147d081051e1f0a30cc02100f600dc35f8bd3140a049409489c1158a037c2f940a38b661cdc05187c68c1f368c04f8125025204fa304d0210cbe1b5c3c486e28beb170451b8f670be917063be8e510b8117d65028a3714e21afc35d810b0cbe40842fd82e7159227cc2f9890f179a2acc4d3822d14d2199c34e45f382be058c09281291ce917064e0877d02be058c7318eb1024a04a47bb42a5886e106c1528437114a360478e84370836229459542a5914a214460740578db20e6c1608327063e0a9402b81148b03140c3ba8f1e8a331bcc0788ab312ea2d6c118822d06b619e4433866d0bce3df45838c5e88cf11bc05a8bb0853f119c14f88cb01d2058c0e7841b0b6a01f435f8a050efa146463585f48a3303a40b1815f024a13e46fd4467853e073c75088a6853f073c2338a050efa0a7c63588a6853f073c23389f916ce28143be89fb15a6106c14f85b50006186c46580e902be04940b1803d199e154430e86290c6a3bdc2c489df1f9a2cac3348e270c8212fc68544678006232c074815f024a058c01e81cf0d760a7c45c88a7086e10842168d350c5623f47bd801713160cac7e28c6a853f232c074815f024a073c20d85b50bf6000c46580e902c6057c01e86290c6a3bdc4ef8fcd0d1e3d5a0e7c8cb01d21bcc06c82b5039e37f428c815f02c600f423386bf0b020a7c4338017060629b447e89d30aa2163a2c0c61b08361f3440c8b2a8a331bcc4878bcd12ea2d6c4d389ff19da219c43185030d7e1aec2ef866507ea17ec32541cf8492073c3798519121e2f345ad89a713fe219c63586bf1032231a28cc2490de6073c6fe82b501d2337c0af85450252231c21b84670d7e34d440c88fd002e0a7a233c9fb140a25d43be8fbf06ad073e12480e90de6036401081cf08ce231445a86bf084e3e5c50286b913821702233c021039e0924074846720020eea233c021020203a428c846719a514666228eb288cf146473985b484930924622824900061afc50289c1056a40140b144179ef20c9a15ac00301b2107c35f8a0513821df4758898b0d72160407184311e2201945e942498042119c21b83b30842105c15a80d9083617cc35f8a0513821df4758898b0b962ff412445f3804210dc1d9841b1c79119e20b82b50042036420d85f3140a) (q (ReplayFast.packedGroup 6 0x26604c8134851f008401b80f51196031445e828f0cbd1a76062849881eb2f6407a85ac89db2bcc42884ec81eb232c06280c10042020434e815702c6245451a88bd0e6e0a8463880f509c2429453b88968d3b031424d46719592099451187990d2e0e14668851d81c2027a10ec487027a303a062c5ad0042232c01b86710a3a08740628bd88a3b2f6446580810e6e05247f7851d0d7d1a0e4e089351bd9147650289ff1382270c0b0816316c2157c0918e68859f1a5c28e87ef149d08765ec80210ce2232c01b87371fde08744588c710542125a10ec8cb0e6e02047f78c6d0d2e28144ff821d219a0e144e089c30092048c0b18e690abd0ac61678cd68283050426f83a9092e10645eb840705620e5c3ad8d368cf33fbc24b46718ce2232c5ec8021006e020439b8fef092e060c35f817117a62ebc50289ff0ede27044e1816316c2034c09f46719196008401b865f8e6e3f9a062c12b10da056406243f187e21bdc3f4464b8e6638d451b87c688cf055c21c85071346269c5598bcd1aa6377222fc73700fe1f1c16c8a2d146e037c5598b5b0efa218c4338c851c3a3a7c41f8f6316ae06fa1e4ca67134e2e1422f40b58de612bc50084f10a060f544d18ab312ea2d6c233822d04620d5c64283c9016a192a32cc9a7170a26944b389a316b6042c81086770dad119e3798ab312ea2d6c116835710c619b4233464d88721ccc5f9464b8de60d5c43188670ea2179c7b883348c8f108c16a83108c7f3e7475b8e330dad18f600188ad1f3918e6001816302c2075406a8045026518de3e28c91146e28bc06a89c116b22d8477b462d8f0e1e2c17346098d5619322edc7fb0d12151a2e9c459079e1aac2ec8d950fce303c44688328ae30154010857111421ee41cd87148ba3231c3e545718f72046415e83cf0736321a298c7710e562eba268c0e718c50fe642883078afe0c1a19bc50704620f640e642b385063f4213cc985133a2524537898b156627ec35f86bb04da134400185fb13ca08ec4a38b850d3a182433288b310322182136cf7b10fa177c4304239846208ac054846b0443199c5d841cb87ea2acc0e5846b0455072e5598b5b046208ac05485da834f29a428385ad03960f6c1ec81a716b606cc43386f300a9069e46589fb145a1afc35d86290c3a08844f081a7205d0886332866710c22b3c11541cb9196141c7588c6b14d2140c25b85ad13161ae445989e5056628b451b8a3513822dfc35f86bb0c3a2f6434e81b3017617ca0d3c8cb0a0e3ac428184b713160f6c21583d5083629a46358dfb14c6186c46a872b211e368c3b187c3034e1aa414388af0ce21b3a0d9cab316b60fe20d3ca2d146e28d45ad877d16fe219c4308eb118d61aec3b186651099060e0d38bd28177174407388cb01a603940ab80df0442060c00181730d7e27ec50289ff01762d6c4e08b850c6e218408587cd0366137c1ce81cb0472018c03d806500fa23842988ac5216e2b2475b8ae11ae108e600186bf13f62d6c4ff8b850216281449a80bb17a6076c0228ac5027e28fc31641cb873a232c00186bf13fe2e14079841b03962f4c0908239102e10ec3e288e11b3508e646580030d7e27fc4e189fb16b602ec2e887d9147228fc4e38a43136601242b88ad1131e191434787b9203d06ce06f80d301ce232c2e882210306000c35f89fb16b628144e089ff170a05cc05d86370efa03940ab80d11c3a06cc20d8087039610e402b88d317a62b84090903f1d51060e11085d10ba6039c46580d301ca037c01081b307b2021c0c18b810f76247c49180f712b227ac520899b162a29c45368a6f12d61df45c28b7f0a061afc1fa863d08821cdc034826d0f8d06ce079815705ba18640d98be28443199435d8a050efa08840b983d90a0e0082110c6650d7628143be893513f62acc41e8845107203cc2e880e502ae037c1108003047209e47298c4d00ca2f4c02281da84f3000c0e58bd304f2394c626427989c604a435887b9073a35c42d588e1087622c211cc003108a03cc502877d13f62acc2e885d302ae140c283827907ea072c11c8c4c8443008475e850307ea141a0d9c5d101ce232c06980e502ae037c346868f0cca06cc35f89fb140a27fc05d8b5b138224d43be8b8510c2140c1f0802109c618dc1ce81530f7208846bb8cab0b760cdc4708857087637ba31bc10b0c6e05840328ac5147e2b246d19077162918de0858f110252183c51e8ac50c5b1f148138b148443055c271802101ca0e740a987b919562a7c4708337067201ec1108e248367037c00180210a06268c5ad886107c2060c4918a41162a20640d946198a0e26a45bf86bf0d7617ec00189a7170a2f344d18b5b15661864115822d0bc2037c07388cb021618b4332886107c206ca316c98716323d8c52f83c710c221f442646198bf6093c333846b0c5a03cc0698619037e2ec443e893b10c21f5c4c3462d82be02bc75c42dd8a0e26a45bf86bf0d7617ec4d38b85179a268c5ad8ab3078a0f2416e84bb0366199c30c815f0462058c057803d0399186607380f3119606fc085893b1282261c53285df1de506ce28389a916fe1afc35d85fb0006268c5ad8ab3045608b42f080df01ce060c58c89230cca29040d98b1485bb0f241e2850713522dfc35f86bb0bf6000c4d38b85179a268c5ad8ab313421864115822d0bc2) (ReplayFast.packedGroup 6 0x12fc5c540438f1a0ff437686eb1a6a18d439989ff13fa270c44f8a9d0086181440e43fd8f121e3436b43df8ede2eba053c37706fa02c43a384f9211d02663b186bf0f0e2aba000c0a70b86026400083c1886e305a1c5c18b12850dc63c784bf0902420219fc07f0e6e141c4d289a712ce2f345c283110b8a0dc43e240a780fe0264000843711961cdc2d686351c62141c4d289a71352259c5ac8bcd16fe0c4c188855d0b8a1af421285ff014e05fa023c6a3099500060008bd8803b139c2764001808e01fc04c801d146e30a4000401d803a011c04c877d0a0612bc260848280030074023800105ab435427384828003232c04c87370f8a1f1c3a0807f0982370c3c58be9209a00040918fa11e61009625c8548803b011c03f88cb01321cdc16a801d02ae324416c8a0b11ba1bcc3b1876f096610a401285ac803b0264023807f185216b44658099008e1cdc19f801d0f890cfe51b8a3513821df45bf85c50663140c12b86ba803b232c04c82d500fe1cdc3e390210de61d8c19884b3004a10a472888dd134a269c4b38bcd062619dc2e2801d013e2b22012c07f0e6e1ae411d895905ce1c2c3848025122227f42e28fe504ae421430e8e108663232c04c87370f8e1d8c379902105aa01fc5f485031416048c09389a501f2259c00e801f061e158485542e192c201fc39b87c51b7628dc51789c112d60b842e242d580fe1cdc25c841d0a0a083c4d289a712ce2f345c28313062217143e390210cee007416a812307150b860938791003a007c187856105c1011e0238bd885af12fc27f40bb8f1e0b5a023c0bb0132020421a88cb0e6e3b3470e89a5134e259c5e68b851eda0c442e287c50f8e19dc00e8047014e1d0437788e6840b22bc80840bb97b202ec102809911962a2c147d0d51cc2120a102c5ad0176081405d827b02a62bc4247844d035613ac134c1e91b2a1352102c23900fe232c04c8737040a1f1c16c8a37145e28d406989c10efa2d645bf833104d10816465809900fe1cdc11c820504d2034c77d8c9111ba12ec25a888108520a3a102c8cb01321cdc10287c5146e28bc51a89c10efa2d645bf833196c23a7c3148f7b0d7508164658099067e1cdc03f83310f0e1e2c10284b500010cfe03f8737085239444d289a712ce2f3418880470b89081635c898b040a18b2000c00100fe232c04c873717d2140c0238049134a259c5ac830f0ab6157437a85dd171d0cc625d841d05aa320a134c07f0e6e09a419887c51b7628dc06f8ece866312d425d807f0e6e2204589828f8f161ae44dc83fd0c5909a65f48a0b0266037c484423989e2120a102c07f0e6e1bb437782050abe27144e0896b0b8a011c187420580fe18a47bd86bb17a22814023904a817702ec5ec41b3a01a132c22c8fc2817302c40538356815b02b405c835681eb196c4579012817716b403f88cb01321cdc05d80f503661bcc3e382d9146e26ac07089c10efa107421481611d6227ba0d9c09911962a2c062cd95018903d605d807f1196026439b81a70bea269c06980df179a2e140b08f3b2102408409f40c59e4a045c0628d6f1e52061c0d682691aea38da062c27b093a19f205dc07f11961cdc05d8fef01ea1afc5e98baf140a27fc3b789c1170a270c5b081630f8a034c06f813e81770314358815309e201fc46587370c3602ec37989ed05b209ec6ff833f059e132c80680d11e56003c3f385330bed02ee03f88cb01321cdc07a80bb0a0e237416e89a50cb2034c06f861912ce23ac3b58be8817703d404c86290c3a031403f88cb0e6e107421480bb138a281451b8a710d761f14810810b13e2199458a8a39147e28f44c889b312b21c2c384855b004a14bc00f891102c502ee4e0894b0efa02ec0b081630a0602bc079820504722ca2012c96716b2408c18780250ab502ee4e0894b02c608ac06f80bb16310316465809911a601fc39b80c51fde03d40c186bf140a27043be8163021b021c28340f59b2a0432062c8cb01321cdc30e8629018a1bcc3e38a2d1d2a28da062c61b1196026439b80f50f9a0434062850705ba18644d18aa517c62d6c43c8860821b0b3c08640c58c3a03143b7845e81eb187403f88cb01321cdc14780f503660b3e0a9827b0cfe08fc6ba8e270d9a1164265428f8c3a186c03f88cb01321cdc07a810d0367141c46e82dd08be269432c80d301be18643b7896712ba23ac811804717d1043608b823f1c6e3cac07d8217001e171c2bf81ab1e5103d630d88cb0132234c20d8b2a818b18a430e8429083a3c84469873708be1d8c06287c51b7628b404381b2818b1e2c31686d7147a3a4c5908b1481332f6407a8021013210ec31d808111961cdc0628bc90412169c486891117862dd44b38b5903ba0c4c6d5842507ba33042f2852f135e26cc5218be11b460cc2062c5ad01ea232c0108099087618ec06280810e6e0b3c3dc84e111561a7414788230fd620d434690c7021a2d3438487670ee619c2147ca5714aa1a0c5bf88fa81eb2f6406288cb018203d445b828b051e138c35484990782147c663849b0812028c580428f9196008404c843b0c76031404087370f1e32048408a37145e25ac5ac889f1b5610944128cc107be178c6ef40f5818a232c0608021013218ec32f81b5093502665ec88cb01ea031445e869d07820a3c04c8562851f232c07a80c5051e))) (q (ReplayFast.packedGroup 6 0x2cf435d868f0d263edc4ef4115800211840838087022a08e685c88a51ead045646584bf0c86140c2aa8b88820f041c00d823901ca35044658733022a01d403488cb003618d469a80e5140a27fc4e08b8502be38cc102813e8473021c11c8106848b1ee40a981188473000446581530a9a08d63c28203893e3aa208ac7c51c8a28d2083c087003608e4083820301ca0452101c00300fa318c46e8a0b121e2f3420f842b096a2acc4ff898b18a642ba08ac001010e127c0688560820f021c11c88cb00360004083810d81ca043474d816314160fd448784b515660452086c0e500d201d40868203046a423c7ce8767048908d6072820509f1080e0728203046a1f1c122c117146d080e10187c4846b1d9c3b980e50f161b5c47582058d7e27ec5028ab313821884116410d80ea01a4072861d0c5215541018f9d0f8a1f1c3b9810c840703945168e8d146d045645983d9046104363c5862d0dae2b244ef88eb1ef6080c50f410780020e6c08688a1028e0ce4083848d172904361cd849f09e5021e465801b010e043408a85031d62141c0d384b7085601f400182790d722f4c6a58f10822b268c4d389a916b62f345c28b7f02163cec35f811502c2058c09280df158a072e847902e822b01d42aa87c7205e1f143b784f90c1e034c0af40878e6618d435f87bb175e05244fd8a0513fe1dbc0348075156627043be8b850a06141c3e2842d0396021c0af822d015e04fa086c10d09e2006c4658001029a0e6c10280030d7e28144e08c6301a21ed408a4205873613c4230805715c204567048115207e025e1cd8ea9012e41020a6c9ed01ca1bcc034814d0aaa1afc4fd89ff036f2acc5ad8b85031f08c45cd867e829b1bcc07289ed1fde1f1c5168a37156627043be822d02be02bc19b410d8036232c469810d031e05340d38643134626a45ad8b7f071a1afc35d908f0c523dea0c7c7330c6a1afc5d78a0513fe1dbc3be8b850ad23adc04c414d9196006c469810d0952000423080570736054c3d88ea9029a1c54450414d857a0e6c193410d80fa000c35f8183140a27043be810d18c5045e4e0854302bd03163348862803716b400d849b0036008401b80011196045c06284e3004200dc13f845d152622c47f784870926338c0c785a30bda1fa44a186db1d5d045e46581170036008401b852f092d045e00d8021006e000446580a1018b1ccc33c40a18746137c010845d092e2f5c2438493184a0d24236831f0db607041638347014205341c7401b803616b2053c6a9050211240d584ef150a06da00dc1170002232c053801b018a283c2508af108be39843ff90b9114a0adc4a1886b1689031605381170bee120a053c8cb022e000405387330c8603142508af1089206ac730827b0cfa1ac45ea8d6f11423902062c7330c8618d413d86831c8e171c7588e650a0e11240d584ef085a08ec1ef83fd16921a346168215046a10fa053c8cb022e000423080c5141e2bc41f98105097e1e3c3218c6b0c721cac39089a1134e1d9c5e18bcd0dae3cec47682df014e0ddc1a78a0a820b09ec0d584ef1b2a07c41c581b6818b0004230827b022e232c10286b1018a0f0c0828bd511423f0c806814f2189041623086031cc206240828c18840b118413d84bf0f1e190c281872b0e4226844d38bc316ce2f345c28f3b0f861bcc3b185c70dae0fcc0d588ed12e60b7c1be8377024a0ccc6ca8deb0b3a3a0c3468f38822f045c2d641e9827a0812023cdf1114203ec0a383eb0316011a08bc1e9119600040a981170e6610e42a58507093a269c7548b851739045e0f48001022e09142e18238822f045c24e856083d309ec0008153047e0b3c2508af1140211240d581e9087d0b3e00082cf05c618d446587331fdd0b8e0a9827b0b8e127417184eb0cfa3aa47c887131011180e13d8f3e859f000411f82cf0c06041604481051141180e000846104f608fc3668fc688bf01f4635845f097e1e3c32186391342107c5f48a0b0e420d3c5e18129024a03846fb83768037000c03e88cb0e663b4c21c865f0a0e237400d89a5134e2dd45ac889f170a076c55586031b09152e001807d0e66193421c87730a0e23744d289a701c203545ac8bcd170a2d842a581608b87000c46585c31712000c28185070a1e12d421586b90c1a3f9c31e8d7e8c1b1e1c4408d7f0c19170e00188cb17121d9c3b9800300fa140c283850f0b8612d421586d70d721e2c39086368bef232c3798dfd0bea12dc25885f702520dcc3388bbb0f851a0e39986351fdd18e6635878f206d0916001807d048a18e435f86f3119627ec50289ff16b61df45c28507085619fe50488668c73000c37986bf000607544fd8a0512ea27040b081630c72011405c80e11211091600182448133026436b465f8c7610e45bb8506890701f400185f517a612c425b800300fa232c094812506e6197c33888dd09060772338c00300fa10ac4c586b9158a007c6bf87631619007e3e28c91145e007c619465f92622dd45c289a50f8a1f0c283872b0e421d8c32cc3630dad17de001807d17a517d60018bfa8bc7000c75045c58dae1df42e1c5030a0e12d41b1456182a63aa43d887b7208503260b6827501921e9a2a4c0e50a672124631452f8de61e3c58644ed88c2196c2ce44d5889211541e94483803603e2240ca01029a09ba22fc003084b) (q (ReplayFast.packedGroup 6 0xd45ec40df8762127c24683d3184a106c21c8b170649035615f81872131015e6df87c2806b006c02b84bd006a140c72385ac80af015c01a801b01ca28dc4e0877d1c6a392c07080d501bd039607289a916fe0c6c01a40e5919600d439987c500ae38cc3e3874100360bc46c587091c9e392c2818507096610b44c580e51c6a281418dcd350b5903964d8801b01c2035427c80e5183903e604f815e80af03e401a801b209a015c16ac07d1ccd08be22a8e5e81f3232c01a8733003602a402b86f30c961f1c07080d5146e27043be8e4b01bf2cf40348c1c81531ccc03e863b087202a44e28a3714ae36ac2ae87c50f8e208c39786050e121d8c0e582e70cbe119c57240a98872270449a877d02c2076c1288b1c80af16b402b8001006a006c31a8e470a06141c257841b0152055c35f80ab9c6a2812054c7b9073612742e38119184a052c1c888a106c20c7202bc0350036372c2d64035803600d425e812b1196015c773850317d2038406a89a1134e01a418d88eb17862e14117908f0f8e1f143b983fc80af006c01a8057209a3b9a02bc01b006a12f4095805700fa2fa202bc01b006a12f409588cb0002037c773850317d216b44d0806900ea30ac5e180f9015602a41bd837511d209643c6869507fe24a201ac03500ae0b521a7c09f02f50d2604f816080af015c465801b05e31304281834f134e1dcc3b38b85069205ee564908f1cd9015e01a849f00364134178807d00ae370c868840480af00d400d800100ae4294260817a85e3000424f839b0036118402b840106a612341e98c251b820afc1b082f1001d0d4e0448672869f130428189a7170a3e743e3908f06930c6c6e1851d17d10c6e03a84f9013e035476e42f58dae0b3e17a84b30a0500d601a85ac859713045f842c7863e0d841c9417b88362ab41078157091500d6465801b00020b1c37982cf006a01f40018fef0e5600e41a4874d069e03840bd83c708560c6c28381dd13460f74165417b82f612e42598be10d72255460e82b90596243a1a4c1a50f8628dc4e0877d02c2095c281431b925a2dd44ba89a506a60bbc1828506862b2ef4085421988ae0f941938aa1058a1b7a01cc7210e56362c586403591960b1c379800100360b3c17187c70e421cac3e187b91b161cfc3a6834f01c200d403180891142052c2bb8039063608641ea817b097212cc45986b90a0e2de460e421989ce0e641a084a48073052c3dc86f300720f3c1ea85d30b52176c0bd84af1e8905ee2818be91346027c4ba895b218500e62738a9f072e0d046ad4035858e232c00d86f300020b3c17187c70f861cac3908d8b0e9a0d3c068873f08c205341a48219062a00d41c0817a806b00041a487b9006a174c1b485a90aee00e21b4c3cf0bb63d1218ac4af06d2140c19189a305560b2e4ba8352806b0d243dc846109ce00d401cc039001d086637987c30e9a0b940bdc32305560d4c4bb8a6d021500e60c3817b15420c5401c403589ce1ee4005857704320e641918341059632c437c83d30ffe164c613803510650d3e1ab897912ea24545bf89a302c6057c281855504ae1af210ccc2506fe0f4c10c80ce86931ee42308d29064a0c9c55086df058a3b6c0a58461064a2a8469484e708da2a7c19bc34106863b6c36f42e38de628b451b8a3512ea2d6c3be8b7f0a0e140c7f284b9096622cc1eb83db06a60d6c42f909f01aa090e3a88242859f1bcc2608b370a06187431489a3134e2d6c5c28c851f3a42d43e342c780360b1c00182cf02ae14ca167c2c700020b8c3dc90bb093a0b3c08c42e380062cdc00d42cf82a2052c00785c7057e30946e042c7803600046ed828e856f122c236428f88c215c40a585a484f324f4021ca3d0085098e14484df0772125c243849304c509ce6128182847339e477f41cb8fa610b455541bf8f863bd451b401b80362f620d3c0030d7d052614587c50f8e1e3c0a4418398160e3a0a4c85b0de62eda08ac3a309be117446485fc820f27043be80d381a637ea01cc0390a6a1b7a072c8f11221037e46580df134e3ac42818507034e12dc21583630d72262c0698915146a03943958d7f07fa2872072c7c50f8e1dbc1fe40df979a2e14069902f211e1d8c6bd40d39e7609cc2cd40878c5a1ae200fc3f50f861f1c1ab835b0e9a11a41eb8892803716b400d801f004201f404380d301ca3aca069c8cb0036007c043802100fa00dc39981490931021e4658087003e008401b801b01a60a3c03e86bf03062f4c4fd89ff02e204a40928b5b170a2b1408581ca81a7232c043801f004201f401b801b01a61cac39080df0a92126206fc18301322f4c0b88129024a23aa069c0871196007c010807d0822006a043c01f004201f401b801b1196030404387330291021e000801f0036232c010807d018227b447083a308ba015c1f3404399b206fa00fc01b1196041c04387330c6a010c5e98129024a034c06f801f06e6282a069c6350e662b144758dfb137a26944d389a916b22e145bf855d0f8a1af438485ff0a79010e399811501a6049476e815f096e12c45e68915134e28d46fd85070f8a1f1c4dd842d0476010a08ac0690e6601d427c88eb1bf626f44d38b850f8a010c3e34087820e021c00d811500fa09e414741158002118408380870036045411c8279897e140c5f48a0b135204a409280df16fe) (ReplayFast.packedGroup 6 0x327482e4139823a0a1c04b802b074e0e0c1c8865b09da0d1409c81e18d4e054c13a4139800203a41438611035607e40f0822d079e251c62e8138868b0a1c1a28e83028e085407d8d2704e90e46000809700560e9c08e83831e1a1ccc5168ab312ea2d6c1c883e780021de4074851504623784030803d017200545cd8b8087230d14023438182260e047ae4387a0d237c21a2c2870cea1a8c8068a850aa50b16000877901d20e1a08ec09700560e9c086c367122a28d4162402b823a0d14015809707220f9c21f84f114020434250443f8002025c08e834507061de4074843f0f0a1f0c5168a3712ea270466f8063064e0aac1ad443f812e00ac08e834507060e441f3843f08cf043465a443f89422bc4247846d184a024c62543e78002025c399863500cd0e4608e8345005610fc20383e70721117e1ad8c2512bd0f9e04b83e70f7110fe08e8345070600ac04b84f114020f9c219c65b11761f8459543918002025c3bc80e9080e3c343998a2d12ea0e442f48acb153d0e465788357184a0ca41c84407850e196c45d8f9515f6054c71543e780021de40748f0d0e6628dc1c3c11700c10e0e000809708c23c346b28a36868b00ac61f811d012e0d143d583379a52280469e8153153e0e5c612833707a50d163d5802b023a135461f8a0102a6326a1a1c2ab0af50d0609e8a7e862f13c422b871b15d1047604b8367122a28d408e82c5979a269c487897500fa0b0e000877901d2282c00f8506823b00ac04b8367179a27fc3d587cb196622fc31d86be80570b1400080970de603a401587850f8628b451b897513821df41ad82ab154e0472015c001012e0b2437980e900560b0c18b832705560d6c4ba89a306823d5454f434180020aac090857c862f018c450814707050b2600086f301d201f41b38ee51416243c48a8975146a007a161c001012e03a420d83431dca13942308a9f1e1a0484628402b8002025c37980e906520d5c4bc8975122a268c51683671e1a118469482c900563094550831706820f4c1618345043100ae192802b18962a0450042c98002118408ec11d064d0b1600080970de603a416282c905560d6c4bc89150f560fa45008df5153d0b263d58001012e03a416282c9079e0d0c193806302a60e0e6c68a9e8687106c77284d4859328040a98a9e858b000404b86f301d20ca41ab897912ea24544d182c9184a0b945508367068213541e98343064e0b1416186df068b0d140074343823a00021a0c34306821b7c5538eda86cf000403e8cde8593000404b86f301d20ca41ab8979122a25d44d18aa7023a0c92139d05d01f504760318cde812f00b404b80c10736127c24683d3184a060c24f83d3193204720c1c2c1057e044c3d88ea8823b000418f8a0f0836302204bc09709be04740bdc39b067630942218182823b0e6c08982bf090a0d9c2278387063d025e000802d0eea025c3c287c3146e27043be817b14020e6c553811d00020e6c03e816302c2039c09082730b8d05ee1cd82c907062a0208ec5a51a52051c19c838f06ce3094550811d08f20f4a04bc39b02f6025c15e82c907ce115c19c85bb18b60c7c1f686df05ca29ac2194097873628047548e090226025c15f83670b8e0e1c225831e82f700040168775073605ec16483e706721934450417b800200b43ba8ea9080e0484031817a87df000431d85250e5e237c481402d87de00b4217443385821bea016c39b057a0b2419c85bb09f60fb41f186df0df634e40168a8887df0fbc217440794020e6c7548e09012e044c15f85c7064e101c19042a798360a9c313441197de2b3c64244058942139a200c00317c90ffe38f87290dad0fbe1cd83e687d710b428343e7857a307a1efc15112e2053a1eec6451b4d07d613d8fc31b1207d21edc5c7020b1134082415782ae3b9a1ebc70506ed07f65b38c2b14921ae40fe883f04ba066c59243c7899a1ae21ccc6f320710e2e5eb81bb0ffe309a1c2c00306ff3b2c35f437b89821a5c5c14369804a140c7288e4886c3000c6464299959a1afa09ac015002e10ca072c27b0cba2ff423082f91f86250c2ca4039893a3aa201ac0030de62c3200dce930531000646a85ad119600e43998361006a008400d803701ca00045ec807d02560d3452d8cdb05fa1dcc3b3878d0d221a544888da305ce2d6444f89bb153100e601a8039026a0d8600d800112e22f62000cbd9000216b21a9c2971941000601a8021006e00041d1803900360d4c0ab82a118c634bc6894353806a00e424d431b87de31b201cc03917b1087642d821c82f71ccc1a640398b5a0c6c0bd88cb01ca00d400085ad09c20e8c010807d0de600dc4f68fef0f7200e439f848717ae30944b4417b9196039401a801b0b5a008403e86f3006e31b434b8fef140a27fc1c281a50e5627045c28123024e1e1c7a0817a81cb03945ec431b803600d4010807d05fa2f344ff83aa81cb03942d640e18f0e18ec399815700fa056c487890d12222acc6158b75113e2fbc6eb90bf01c2131c0fe8259038a089a072c01b01ca055c01a8021006e1afc4fd8a05156627046a5822d04623fa40b98e53186d039601a849681c318ec399815700fa056c0708911099a21fc44f86b9103a1f3c31640e18f0e18ec399815700fa056c486891118562d6444f8f271b5642fc21386b90c5a1f3c2948ca8806b))))) (q (q (q (ReplayFast.packedGroup 6 0x2073c0e7000103a60748000887f148c00040dd81ba000206dc0db000110b62b5800081af035c00043e78a4a00021c8c56d000103be077800081db03b400040e381c600021c1c527000103c6078800087031dc4000436d8eda00021a2c76500010d0e3bc80008633161c00043058b12000216ec58b00010ae62c78000855f1634000422395c600020e1ca9b000105263ba8000823b0ecc7548a9f08aa0ce42d240cd893a280205fccc706b608c41f9907c80570004050802100560abc03e80bf01ce14ca05fc00100420abc35f8a051382337c24b402b80020284145802100fa00ac06680e7017e318c48a8a35023a1ccc4648bb70ef21f0c3c784e300190476000828b00c2052445b8bb6817f000407380a10516008403e802b077621dc1118bb70de6337c4878ab312ea2b4c6a58231045a0d6c5b4858d02e60ae433580bf12a9033600080a10516008403e802b023a070c4648bb70ef2337c48a86a7146a1f0c3c2878f09c603320e1c00101420474010807d0e66018424b411d877621dc29f40a1800200ac050811d014e251c4d389ff0386039c69a86bf00060a7e2818507046212dc25883d9116509ce03e800303b9070e000802b0142047405389a7044a07842818507097e12c45078af10ef2041481d81c2814f00045e68b85014e172c59787711b46423c3e241e180021dd40f08106823b0004050811d01ce00ac16e822504e60a7c4878bcd1566269c4ff8231045a140c35f83d908d6000c5f542738002039c2838e9b1346269c4d4806900ea2b4c5e68b7f04e6057a16ec3b301420474015822504d222e42468cb3155a05563d18155058230e457642698002039c12482dd0a0e186446e81e9934626a476e806900ea2b4c5bf8272823b000401581e9097e028411284b1096e09a4182811d020a2bc40e786f30a0e237428d89a90aa22e1a08ec001118e01f41b38ee5121e244415a842b12ea2d6408e43058002231c3bd8a0f131609245d485ca84d3000446380d701c603a43bd8a0f13161ae412484f91e222f2a112c179044909060828af083d307a412080a10056140c4d189a713522b4c5e68b7f1e7609a45058edd00ea09ce00086bf0d7618743148551088e1622134c00108c2035c07180e9167a1afc35d861b0c3a18a44ef868f118e11ea120cc59014108965028d3483d317d4050411d8002107c20d800306c604743b6877f1cf61b5c57686610dfa1e6c36f86af0631047600086b912b20d6c1ab832f023a157c29d85250571047600086e9060a1cec29387030ab1028601585b90142047411281df800212c425b84bf01ce07a423082870cb603d430881ad03be2bea0f4c001096212dc0738c63122a28d4000807d1dca2cbc215836303861ae43b881e8844b04742dc81e5005507a61fe8d7f1921079600080e700023b740838a0b0a06049409487710eca01d427c89a711d60ff48478c46823b0284015811d097e0794140819083cb16e4050802b023a078625884b703bf00043ba80a7134e141c10d88b30387070c2f540a7814e00020e1c00106da245451a87c7165e35fa0c8c67b03d10476000811d0942283c0198c48823b00042dc802b0eea041e0008503134e029e5e68b850b961f1c597908e814316e401580a1096e12c4053800101ce1ccc0838a370f8e1f143b883fd04760f54216803311b9029e000802b014212fc2dc8733014e047403e8061141d029e00085b90eea00042dc802b0e661f1c51b89c1145a25d405084b7097e193405380e906ae0cf41b5815d00ea00cc1ea8eee82f300043be89c10b9637ea050c5b90056028407dc00101ce1ccc0838a0b1dba28dc03a87c70f8a1dc430740a18b721ccc01580fb01422bc422481ab0091028600084a7014103ee00087750f8e28b451b89750efa2c7400084ff083601240d68fc920ba03a41e1835b05560c9c45081df01f504e610b84d4814f029c2e34131850e2bec11681f918f504760538af0814301f45a940978002149429187fc80931a9c1438f39114237c2015c001012e03a4015802100fa01243bc80c1023a27b459d80a0823b00040248779004203a459d81148093047402481e5198d04763d5816880930004379802100fa03a431d811d0d7e27ec50289ff15a62d6c4e089351386401c2c6815b0a4e02cc09c8049008a15740ed8725102e418409841398002163405985ae823b137c1d18877051617f4227847903c1011e27886a915c20d02015c02b074e04741c18097008e04e405a846702f206442508a00832309ec578848f035609a20bcc001074e1de4074812106860e020a6c4a1099504e6023802b074e04741c18097016a101c2198a00816b00043bc80e91e1a28b451b897513821df40af85030a0e0d5c05c846907ea136a023c00100560e9c08e8383012e1de40748047035e053409c80b5095e13c4505850316f2151205ac00104f602d40c4868d128605e4672418984f609d470c81b2827300040908381055615f205ac27b11a6054c11f8e2b016a089470040b584f6090407d82171142064425240478002025c01583a7023a0e0c3bc80e9027212bc2788a0107aa011c0c48a0d016a045c2e78a3714e2070a0c4c28709da196c0c48e830d9a09ca023c001027213c4257809700560e9c08e83830ef23c343998a2d146e2acc4ba8b5b0efa0f9c27f80470842) (q (ReplayFast.packedGroup 6 0xc0d38203066a27ec1d181530f72125c598856712ea3674833900b0b5104ee2ed85cb0b6a1ca438f856b007e052421c859b1752057c0b18f8b024a02cc6c582af02761f0a2cdc56b0b6a166c01f45db8ad600fc2da81490f8e174e51a8b7f0b9f069c2d945cb8ad600fc2da81bd0b3716cc2c2c1490006069c19a89ff0e963c6a2b5c56b0b65026635f8a050efa15a404c456b8ad616d4010803f02922ebc35f89fb140a2d6c3be8867102e141a2b5c5b5007e00840a4856b0f8e28b451b8b5b0efa219c40c85068ad7008440d8815174107664e98a6d10cd012e06b80e301d2039c15d895512b6290c07b804b030a07622b2c149175d11a63e982ba87930f24234854581d21612234c56b079316d401f814907910dce41d883d0ae50dbe1458bb686ab151426d42438de62acc4ba8b5b17de3dac4898357053a090c84f42fd921e2f345ad89a713fe219c28388190d7d022e24e84e680bb0254045811300b9031e13d8d6f04ee2f5471440b9895e130470440838006076a01fc5b508d2020c51b877d0172140a009c12b04b2333c17e8013007e035c47e40b98172020c51b89c1145a25d40638a0f01d20d0c0af836b06ad020e05c85b308d2031c1b98b8d0aca268c4d38975179a283c0f588ff01d20d0c26d815f0f862c7c01e808306de005c1aa456588d20dcc28144b79f621afc3158fe513c10dce05c8469018e283c0748343096e1f0c4d3837318c112de25884b7068638cc3e185070aca0ff222dc6b1030e175a0f5d075070211ac6d19076829b054c265413396fe069a05cc0c7141e07ac06380e908b6268c4d38ad3179a2e140af8163007a04cc05c814c82670d0c31f890b0266150e05982ae8173116c4d3834301d22f340af89a312ea07ac05c8f8c88b711a428180e903d611a406384af0b9609ec22d815f02c6048403185430b36194c0c58ba28b37250c80645438686166c2a18a3688b7245451a859b029b1ac40a9814c866b1afc56a82ae83d7031c2e781ea84af0e6c22d41eb88d2174c0f5815f02c6095c19a80c7141d0cd6091812706862c7c47e801716de140a12bc4690b6607ac0af8163018e283c12b84b3066a2c9c725433582461e4400c8017068625bc2ed8a2d12ea2b4c1aa833505b9176e1a18e3303861f0c38f82e70e961d347d782dc83d711a40638a0f179a269c48a8a35121e25d41a18e3303861f0c38f81eb0b1d174e2d98469094e170e2e1815f000610e45c582571da5173e0748a0e86933e2c1a445bb9d6e16ea2e6c46b0f85172e73584688b8710e45d445bb88d61f1c3e1872920c511ae1c08345159111a6063849a849b0cb41ab40c7818e11ac2d98469086e039c28389a3134e26a45598bcd16fe08b40af86bf0d76199c30f862b049a27c22c6c16305b23244488891507020d144b38a350cee362a2b5c5b31f36008224ac1750c660772235c0c70b6611a421b80e70a0e3dd446e4469818e16cc0738021006e4002162c1c3058a28da094c0610931031e06385b4817f02fc15c40c781ce16cc06384691346269c4d48ab3179a2dfc118822d02c6057c35f8015015e04a400188fc88d311ac1a2838108d2039c1018e6507d6140c25886b904760b9c1fe871f0f8a363c5168a3715662704116815f015e0882235c0e7040615ac0b1815f024a04a423589a3134e2acc5698b8504620ae483a8023158911ae6fd8503158a0dcc00c858888d3039c773820285431e3c24a87c30d1e2c8a101c021006e3acc35f807100ca28144ff89c1170a057c2aa812511d62b142c981bd8e3e1ca456440c7818e0a842d980e704060d0c2d681bd134626a4559897515a62dfc1168357055e1aec333846f1f0506f61f585030a0e10840de846b08d22b74116420381ce16cc2dd839b04061ec4160858c8b77018c7598bfc8407031c10145ad868616b4559897515a608b41ab82af08de19ac7c145ad934628b42cdc5690c7d031e15085b305f6376c3dc858b0736367422280c7001e0afc0e042a18b66008401b80c107460a84689831b0931080e0a9820287ff155411d83ff0b271f143e3838107f9163e1738e4a8b1b1114190458b893e139a28cc0e71b850cd63a983348383031c65640278382009a000c519000107460e880008b13414400045318a62000206cc0d90001086e10d800080bf017c00042b5856a0002124c2490001161e32a80008a8b15140004585a00a00022c0c581000110c6218800088a3114400045838be20002248c491000115f680380008af3172c00045778f4a00022b6cbc10001146e28d80008a7714ec000406180c20002268c4d1000114e629c8000875f0ebc000456b905e00022b0c9bf000105ae0b5800080cf019c0004085810a00022acc8750001155659780008aa72b6c000454b9ebe000214dc29b0001026e04d80008237046c0004549980e000228ac5150001125624a800085f70bec00042db85b6000229ac793000114ce3a280008a5f32f400045299a02000217fc2ff0001149e4438000894f129c000452596d20002291ca1300011476681800089f7283400044f38bd20002277cf0d000113962bc800089b7337c00044d599ca0002263cd49000112a65488000894b322c00044a1956a0002242c9d10001009e013800089071734000447b961e000223cc8e50001119e5758000889f160c00044478b0a) (ReplayFast.packedGroup 6 0x18c00c865d08c207d200cc5b300a6178c00c85b30006058c031815f007e02fc7c680a5016603141a18334818b19cc1cd85a0803316cc02980030836109401f8aad08ae106c029815f024202fc00d8f8d0166006428383431346269c5698b8505ba1f0c06281c2803328041cd844511dd00562d9803f002a243c5e68ab313fe1afc35d80030d261a3c49584d2802b16cc029801b007e057c0b1803d00c60814230811704ae1e3c25f8125054223f41c08345002a006428189a31342269c5598ad317862e1411483050f8a078c1eb8ee8826b2214332888a822f00f40298343026a045c47e89d70a8508162d98053017e000c35f8a050efa31ac00182051f190a6e14d8a370efa3a7a14dc1670b99014e05f801b00a6008401b80c10f1e05ac24c4053817e006c060803f117a158c029828b0cae22f422e865108a6122459f86a307a620140d841e7800610d41bd40bf817e13046ec85b2817f16cc01f801b004200dc63689fb156625d4569849b117a0084180891306863e6405f413f897a3732038c6f3057214a428d89d706062fe200dc5b5027e052400d803f00e216cc1c2865d03ce0a6c358845b075e243c5e68ad313fe0ae415786bf0d7617742fd8508875f09ec0af81630242018c0fb84590afe398410b8274812b1ac413d815309e2031c04a81b285370e140a483e9075e1e3c14d868f0a690fa64878bcd122a2b4c4ff8a3505720abc35f86bb0f861f1c3a585dd1ef617e21d7c23f04f60d540b1806307573c940fb41e7827e01c42d98385029200fc0f389d7140a0ae435f86bb1fca177434a84d2861305241d78d8719fe27fc18484ac870b000c80041d9852215bc11f84590d9901c600d803f0b660e141d5861b000611845fe807103b20f2622d8c7283b3000c0a4803f199e04ac4878d2515a61a5434882b901cb177426940718b660eac0018bfd0c360e1401f813f0292006c07280710a421e042b882e3038607643e1407182920ae42c48ad3145a01c21d5c149007e1afc2b2833513f627fc5698b8505721f0c373874b07171bfc7744385827e052400d803f11a60e1432e8bfd1e7a09ec34b8d870a6a27ec4ff878b0f0e2b4c5c282b907921f1a1c2c0030d7e0cd450289c10efa057c0b1838901663e2a09fc021027e01ec2d982ef804200dc69f413f827e00840a4801b007e16cc01b86bf13f627fc5698b8505720bbc2bb86e7175d0bbe458845d00421ee427083a3011a3c641c5853e827f00840a4813f0f1e1f0c51a85b316fe0eaa09fc03f0042052400d83a3192600dc35f89fb13fe2b4c5c282b9092e2ebc3e180c59f3a1bfc1e4401b803616d2032c0030d7e27ec5028ab313821df46a58231045a354c0b982ef186d006e0a4801b027e0194062802104061f0c3e3902104fe1c8c2fc82e714c2362c2f985c1179a275c53889a7055e218c7588669109903160a4807b05b2058c391872d121e24545698a35055e1f0c766874b02b2362a032c13f029200fc0328021018a080e0a48a2d146e2acc5698b5b0efa08c411682af10c6140c2838b9b016e11cc3368442818b1f0c038c1d90f8d019601f801b027e1ac403282030f0a052445884e30b5620e443181d912a101960a485890f8628b451b8ad316b62704157815f02c602cc038806513ba290c4e489af070a03142b943858da61d3c528852c827f006c0a4813f0042055c1c281e7146e29c43e187c72042042c37f8d8a83cf27043be81e706d10e1609f802102ae006c0a4803f07d207643e384f3070a28b20ecc27f0dfe076213fc74b04fe128a1f4cbfd0cba05242c487c30a4228b43c08385848615c209fc01b029204fc03d82d902c61c8c396890f122a2b4c51a82af0f861d2c6c5878302b104fe10183850f0a006c0a4803f07d20b6428a8063024204ac09f43e9870a052401f86ff0b66000c19a874b03b10e1601f801b02921f0c51b89c1199e057c0b18541202e018c09f8203870a16ca09fc3a309c228ec54f817b08ee0fa4255401b829200fc101813f004215ac3e187c70f161e1c0ec801b13462acc5ad818e83b30f2477482b90dca07622b5c149145a28dc5598ad316b61df4118822d055e321443185070a062e6c05b847308870fd45d8413f840605242218ad3055e0ae42b5807b027e058a2b5c03f0ad6245451a87c30f8e1e2c3c383c88ad7057c0598f8d054216ca221c203029200fc4878a2d02be058c3e187c700f61e2c3c787871f1a0f2405782b9078f275c4a5822c8407052401f8203004230d40dbc9a3036e269a101c14904062b4c15c83c70f161e1c221807b075e16ca221c03f0792416c3e343c98dce3ba21e3c14920b61f0a13fca6d13a60aba101c9fb20ad06f63c5862d078e3b0a09dc4431ba103e60a580588133052c1ef800e807f04ec2a280990ad616d401f85b30292000c0d385851d662ebc5028071037a270407c40998132039c0748497027716cc5f6856a813300fc2da856b013204ec0a4813f0b66057c0018203066a02cc7c6413f979a27fc2e7413b829210e428388dd1346269c038806515662b4c5ad8bcd170a08b4157847902be1f0c05b813e813316d41e4813b0132166c01f814904fe1f0a2cdc7850f1e0e8c64f8d7084ff174c2b54099827615ac2da803f0bb61c7c39485b30006026209dc56b079200fc2da81490d6204ec13f84e30b66))) (q (ReplayFast.packedGroup 6 0x23401087c7146e1df405480d701c60384819834c81c300440348b3d1c9502a6046802100220524325408d802202a404682ff00f502c63848d8a808b1384090901713d100fe02288cf004202c400880e100220114467802100fa1ccc0308045119e008401f8496816707540cb819b0a790256008863b00fa2dd45ac889f03ba14ec77e8184808b0044059802102fe10dc1b880b3004200440be81610e6602541408045047e2a147ca81f1035a41720bfc0b3004205840088733012a05f41408045009206b482e8a851f290586008873302920b2a093c01102be048c76b40b38162004405980e180560344066c149167502c621d80b0816700fc00880a9008218ec1a9831b092d00fe008863b00fa052439980e7098e0e0c01f80cd0f7a28b451b8ab315a6270448982af1fd2056c81580b31589033600881490e6601f431d80e7098e0e0c23387870f162b2404f80e0807f00440a4873300fa18ec07384c7054e00fc3de87870f16104404b4045819a011420d8011024e00840be816106e20f8c2b7417d829206bc0084161808a0044093845508361ccc0a480210f8e28dc3be80cd05ae15ba093c0450836052400880b10056034459d40b1802201f41f7863b02921ccc5828a37145628bc4e0893512d62d6444f8311062614ec2ae8a191dfa38bc103804f0b32012c790815d0162183c3c390aa8163004403e855d0a7605241888313009e012c0ae8fab02fe02c405989da819b01140088733012a0234010409581ce05242b587c6811b039c03dc14916760042022c41b02920044399807b0a2e00443998149083601ec010807d07de0114020808d0f0e1e2c564801100fa05243998b3b069a049c218408d8022008431d807d02921ccc3de8a37145e28d449a8b59113e2dfc0ed81dd0a763bf441281a703321f4c1a9818505c2247a03dc4c116bd011620d814900221ccc0738045145a00fc569863b057200842a88518808b00440a48a1a807f039c0088a2d146e28bc5598ad31382227c48982af05723fa450c8efd104a208c1c1847b0fa61fc4114854b1d7900e64a18f52802b0d5c7c182ae8023005407480e70022283a00dc0e7141d004e3cb8020802316d401c801501ce03a401f8045002616cc008801b07b601142d9801501ce004c008801b029200fc095807b140a29c47f286bb0d7e1a5426985df10cd006e0018b89012900460108011006e22b2009c039008a16cc00d801501ce00fc0468013012a19742308bfd0791025615a8506811b05244d189a716b62e142aa86b2802701142d980390036022c09584bd0292005407180d7007e3ac44f180d911660fdc3638789011a270400988fd02c1023651b8a7113ae05242bb87c70d161b9c0e88319041a2172009c12b01ce03a406b895311ee0984009825b0d2224fc108408b80060ad40be407b93821df4066405d873a324a022c05d0072005407380e301ae00fc2d9854500f6011404a407b807e005401c805d0b6615140a480e300f6023405780cd121e2f3448a8ad313fe28d404540cd8a460da2057c79106d102360a489a3134e26a45698b8516fe022e81087c30f8e3f9435f86bb0dfe17ec6c584d30e96177418c407b886a01ec0018b8b17a61afc128820480bb00e400a80e701d200fc1cd87b92176023404580ae807316d401f8149003600e44b8878f097e1f0c51b89c10efa01746e685051d62086c20e858280bb052400d80390f1e1f0c51a8b7f12e2005407385b3007e234c35f861b00062ff413d8f3c807316cc00d80390612005407380e901c6035c01f8045019a08fc13d865d00ba0eaa022c43500f6000c5e986bf0b5e0114102ca05126a020a01cc01b0b66234c00a80e9007e0e6c01c865d08c22ff46208b2b167e0c941f884150e322af201cc01501d216cc00d814901ce000c35f8a0513fe014c5c281530f861e1401c41c1898205240e08a370f861f1c3c385f903eb027c5f441c193821df40b0809f1d3d031607480e7091502be1cd80f9001e0afc17981c080a7038c06b89c10efa0d241c4401b8a8a00562da80af00a616cc00a801b007e0e1432e80c503ea081414d86b108b62ea41d7429b999e2de44f14205914a106c1528a7b1b2107d632e87b903ea22942ec87df091e39ec84940c5807e00542d98053015e0e1432e801b114a031477386b10c820a6c1028897112230f214dc65d114a13a42bf8b2a818b1ee406282fb0d6213c4102c65d114a225c2d5909514f5031632e80c483eb197445283f91b0103162468306815f006c01f8015114a02bc2308f071e5902be00a801b007e02bc06241178686283a062c48f0c8a1d7205fc40508fe2bc2057c5b300060dfc029c0210b660e1400d803f002a11741ee403d94f6144200ac5b5002a16cc029803d122a28d40b38587179a269c1f48345219d00f600a85b300a602fc00d803f02be058c293803d00f61974057878f024a2b1414d40af80c600f42d780c5015e09ec11f81f6815f02bc08b81f51346269c4d48ab3170a2dfc11481670d761afc2f0801883eb045c1a28381015e08b474989470dae2e140b34117816602bc1e382ae818b106c2268af1015e02cc28389a3134e26a45598ad3170a2dfc1148305055e059c35d85e500333dec2354015802a16cc05f803f00322f344ff81a70cba11845fe81f48033005405f803f02c6) (q (ReplayFast.packedGroup 6 0x245451a890d1856243c5698ab3029200fc15782b90c4a153c3e085531aaa071c677402d800e125c24c802d01b20454073804b121e2acc4898e530089012e00388c9092e31c40738011004201f40ad81210a1605ea022cbe1132a10f2016c007022a125c2dc800708ba00b430d82950042004401686250c6205240738007008a243c48a8ab315a62d6c51a8559055e0ae42a784a10f7a1e2c3168bdb012e28f442e8cd91aa901160108011005a18940a480e700fa354c0ad812308223774111894713a60ae2016c14901ce0044010807d007e056c0168044807f039c008807d121e24445598ad316ea244c15781dd2196076c0b98199032e066c2a5402d8292039c008807d02461044016892d1bca432c65c402d8292039c5598ad316b6352c157838d19cd001e04c80ab007e00b40038011005603446a0402d807e004403e8021044a00b2019c1a904f6167457782330bde389c138402d8022026401680e91c62012c01680e9007e004431a8007006600ac1d3811b187e02d40b18bcd13fe069c03486bc816b00cc008807d0f5600b40038033074e012c61f80b508360cda05ac03301320e9c0258c3f005a001c008802b023600fc31a8c2300d31a340a6404b813200b4074803f002218d400386bf0de635044fd82fd066a01a403a897502be02b42d7402d8132001c019804b01a200b4055c011078200fa025c099002238c401983a1000e012c61f842e8097001c008802b007e012c0818d410066001c172801100560e84031807d045e0d7c5008ca4809700fc00886350d7e28144e089fb156602640038033045a07e4025815b024202ac05a88d10f5213c408e40b58066289a055c03f002218d435f8a05126a001c21c82a9171a020c2578e2080970044003803300fa012c27880a8809700cc04c803f0742012a054c7ab02a6047204cc0330132039c3ca40a38d1e082a04cc021002200fc03e82ee811b25d45698b5b06ae0abc642829d107e3e0a03dc6a32019001e0038033002200fc1128100800f0044003802100f6038c046807f086e00fc2838bcb13521e445bf818c811b00cc03d80e90742039c003808d0b8e12742248c251a722e4a046c007004200446e58007006601ec07480e7011901ee008807b007d025605285a4811b1eac14883a70b8e11246128d39072602641ef809301a901ee0038021015634d2025c8d1122d001e03d80e901ce00fc5078033020210e407380e301ae004431d807d034e001c50289fd126a1df444f8ab711ae1c940254007800e130421c8982800f10e407380e301ae004431d807d16ea2d640ee8c1b03b603cc0cb8b3d000e247c4db8c0d088e113c1118cf10d3220f45cd866f14dd01ee01f80330b860402025c0110c7601f45ba889f03b620940cc87d317c2246404a403f8b7200ce01f84a7009600cc718801080a31fc409a84628067012c019807b00220144015873301463244030878f02060444358808d04f602240d480a88147012c0088733006601ec028802b00c601f413d80a3122a28d40e187c5020604443c781a90d6202a660a8e61018d028e02580330022029c4d385791bf501ee0088733014e269c1f58e6500f6245451a8593047612c407d407b81a60042028c0331dce012a019c03300a2004401f873300c2283a028c051009600fc00887330066058c16c8c91179a24541c083450f0a269c51a807b015213c46a082870d5222a432785b1106a028c30b85d881533adc2b486d68067004402580b500a200fc39980331a6a28144ff89c1170a057c3e28121046900ce0088051009602d401f8011093e00ca028c03f00221ccc066863500a2045c5d7405181520142066c03f00221ccc0668061141e0146025801102c62f344d3873305b20d141c0858f009600440b18bcd134e393c4888b59121e2acc399890d19221c24385855b0a0e0e0c11685750a06091c1258050819b00fc0088733015203340af8915146a070c50740cd807e02a433d808d0522033445486a520fd03360088075013e012c2dd8e35146d02a6008807500d2023402580a90c5e03344878bcd1566269c1f58e4f186e140c11384b31d79033600880a90c4618bc025873300ea038451b87c50f0a033405a8069024e057c2a089df024604640ff83d5039a40d449b40a9802201d402580e1146e033439987c514ae27140548345070204a44878bcd1566269c727858f002201a403a87070aea208a094c78501520d141c08011009602d401f8733024e150451e8d8b02321c2438383d50aae180444740e19c6a0042066c04b098216ec04f8edc8153012c3258010811b012c03dc2d50021012e008802100fa1ccc094803f80221ccc0a4803f011a02a43e38a37145e25ac5ac889f00f6034407180e9014201fc21b83110626012c67c8d6705a210c44ad8a4b1be6188c3fc881f0f9e11a2025c17d00f6039c074808d00963f24140803f1661012e0088733029202a43e38a2f113e023403d80d1014210dc77e8a3712d601fc1898311126a18ec1f781cb009501ee0088733029202a43e38a3702f202a4008873302921f1c51b89c102be048416c807f00f60234101803f02fa1aa42658455070d02a6046814900221ccc010807d0c7602a4068802b08762c141f78a37145e24d44b5889f06220c4c7178efd009502a600880cd004102360a480110e66) (ReplayFast.packedGroup 6 0x245451a801d86862c12007c0070082196c0078461007a0074032c00b00560bc4008403d917600f2020c5b900370044005810d0055003e015800b01d23b9c007800b01d2004403f8163122a28d401685b8801f001c0078461003603642dc800f0056002c074800700220bc4457840f0486243c4d18127206a140a00dc007001e11842dc800f0056002c074800700220bc428388af1346090c207400f8016004401582c90b71002e032801b0116019402080070016003c2e4809108363d62048c011001e01fc0158163179a269c003800b0b9201044f1840a81170044007807f0056058c5e689a7000e002c2e48041027e102a032c0650082001c005800f0b9200ac008807f081609244924065801616e2020c00b12e2001c00785c9144d003e00580070766004c003800f08c2002c1d9802b12e21eac2d28339029603e41c98c2508ea13da007c007001616e4007804115f20ecc2e8404181ce038c001802b18da283c502877d0082027c1c440418056000c0088c6d13f22d9c5028953126a1a5c26080e301ae01f4003809102ee03cc47180d904e5003e003800b0766003c009c8c71ca9003e008807d000e002c2dc802b000631b450289c102b604844b887ab076601942e3844b184a0b1a005c01301ce038c0058a0f00221cdc03f802b029200b41a68a370efa02ba005c01301ce002c0038041001e283c0158011097a0524083400f88c20e6c2b881510296003c45082bf05e60c72020c01300360264001801100fa00ac009800b01161ee45e981210082046204cc007001622bc00980e7013211842074099802201f40158c290026039c00580070f721a94457804109ce1c4441a404181ce1272009c0130056002c773803f8056004403f873705b20d146dd8785012e058c48a8a35005a24445ac8d8b0b1a1c240eb82a4805b1524008401380563b9c005802d0026004403e803e803b196c4578c79106e0072009c0070026118400588af081e00ac009800b02ae00b6003828e8027004403e800b002600ac0168c911dce1e14003800b0d4a162c1a0402d8056004403e8163179a269c04b8721005a0d1417a402d8056004401684bd020d00b6015801100fa058c48a8a350f861e140098bcd134e001c3528f550681004e015801100fa058c48a8a35179a269c0a487c70f86025c39082f5002201f40b1890f15a61d2c157400b80561304005802d03ce004c6cf402d8082039c507802d008101d60a48ba480830044020807f001602644b8801100ea02540088d8713f628144ff848515a627045c28559069e057a04cc01100fa000c698400b80560044005807f00a6038c0e084a680a7004403f80419b8600aa005c0530036001c02988bb0082196c230800b0cf60a4434f86ce801700ac6e180070082014c4b8806308c2196c45d839b0b4a10cc5cf846d064a2cfc005819307a22a84406861703e502560038461012a026204bc01107021cac16c4053812e00b6003805308c200b44b8839b0b4a0ce40a580ab05820af43d88393018a356a055c39b05e60c7a04cc39b0022018c27c8327064a423c1608aa11759014e071814900561304008807d0596014c51b87c30f0e07d48474097805a25c400380410cb60a4404b82f907360ada04bc02b00c6370a020c02b0b7e0042016c1490056130400880e70a06160427d89a3107620f476e807515a6339c157402b805a03a4008802100fa00ac01fc163179a27fc0d3402b8b72001c01f88bd005a004402085630d0e00ac08d849a808300fc0038041027a36ba034c42d033a33ba030c343211e2734126857280830044016802100fa136c48a8a3506862c140088041005a008403e84db121e25d401f80e9000e0e8c22e834308be331a022cac90dae278411d8625034100fe01680e90022008403e82ef000e011401f829718ca144c10e405d87b20612022c02d01d20044010807d05de16e40168011004201f4022804b8e6e0182022c03f005a03a4008802100fa0bbc00388c90de60d4c3c787c3146e27040ae812501d20044379878f0f8628dc4e0833d14562d9c5168ad312ea1624157838313ba27241ab832f06d615cc41e8663111100fe01686f301d20044010807d0236011401f804b02c603ac4878911156625d45698b75046208b41ab84e5055e05d405b846f0cd601740808bb10426108c49d8083130e067c4ee405d807e16e2025c007116200b4074801108ba1cc40158169077604040d187a1202e1b2c2bd851f0556137420b4045805a008437980e9002201f4022816301d6243c4888ab312ea2b4c4b3852f045a13941ab82af016e11bc335875300962ec4109893b04ca27743938646809725c47c14045807e00b408d8007002200ac0b489710f5500fe01680210de603a4008807d000e136c487891515662d6c51a8a10805b125c0088021005a000c35f8a0513821342016c007119200b41458d0d076e00fc24b402d892e008401680450412245451a85b90022056484040458b72001c02e803f805a008424c801101ce318c48a8a350a9100b600388c908ba00b41b789711582165c00388c9092e00b41b7803f09320044010807d01ce04ac0ad890d178630ac4878ad31566001c06c814912260abc022819909920fdc12c81e306e900fe01680071192117424b802112e22b0424c8597002201f4073812b02b6)))) (q (q (ReplayFast.packedGroup 6 0x350a00dc0db158900666c389ff1386281449a89f90d2e020400581a103f900465168a3715662b4c49a82af0342152a007c0070b21002e0a480810e6e02143168a5c80132d6c68e4007805e00b400d800b000e009c082800f00220064015800900fe136c48a8a35179a269c487897501d2237416181cf15e100be005802d004e001c35880110032002403f84db121e2d6c074803f09e21ee446388350b5639ec41c829c804f004400c802b001201fc26d8bcd134e31ac008800900fe00ac00c80e91416002c016801b047e00e401580190012004403f84db179a269c74f8af1179a27fc4878b5b001e1aec13680268013001c00d8461001600b413d802b003203a4020845b0012282c2818063135207dc5bf861b004d002600d800b005a010400386b1005e118401580110142006425780c70012024c01883270786231c57c832305ee319a020c02f005612fc00c80e9001e004450581e90a0500be017800b02a600b400d80070d6213c40c4402f8016006c0168007047e054c01c802f0d1a06242578af1005600640078bf506a900be005802d003608fc01c802b0032003c35d8a0513820d54578402d803200ac008800b023602840178040803300b400d800b000e00641ed8041802201fc007800b01ce017c0b1890f179a2acc4ff86bf0c3a18a45cb89f0803300b40178a0f0082006401584bf005a004403f800f0492083c28288c301c6269c4d486930d1e2f341e64041805a019400cc01b0016006411f85c70073002c00d827b000e06ac226826a803300b40038019082600be0078011005601fc0738e868033003c008807f01ce058c5e689ff0d7e18a448a8a3500be00fc5828167003100b6003801b08c200ac008800b014200b40818089029e00ca016c02d000e006c230800f001600ac008802f04d20ecc45c8155196500be015802d0022002c05080d1000e006c0538947134e0a7a016c02d001e120c008402d8056004400580a10036001c23085a50186051c05485710f5610bc2758c5b07da00b432486ad106618542d4402d8036001c4069090804f1afc007401b803600ac0078ea50021006e005800f0006004403e802b0142034469f400f8b72001c007865b00160a1c00d88af01ea009c33a905d035a1824344804b0b3e00e2013c027001e011c016401b805600440138737058a006a013c007001e196c0058287003600ac00880a108c2046c01780270d5203d46ff86cd20b9009e01580270016003c143800708c2196c00d80110142046c2768e830d4e01245ea81ab09e9009e0158011001602840078287000e118432d801b023613b474180c3005e009c36281890b2a076427583ed008216a43db8d068083001c00885470e2e20ca013c007001e196c00582871f2a076482e400f8b72009c0058007001e0a0400d802b00220b240c8400f803603a400785b8804f00ac00d801106ce2f344d3800b02363874050401b8b72006c0058007004e0a1c32d8041008e3f24025805300cb00ac5458010808f001c32d800b050e004439b807f01ce058c487891515662d6c51a80471ece1aa407a81b1026206b473084590c21014e082848b07a5010600380270cb6002c143801b005a3f240258a010082044c7928f28809711646704041800e196c005828700f609bc0c582171e9d00b6015801100fe002c00380e702c6243c48a8ab316b628d40238d8d080d009e015801b002210d419f801b004e283c0158ed10059009e015801b086a004439b807f01ce318c488896706220b34007800b09e21ee40a98c9506ba0e5a00dc5b90056004400580a10036001c14384ed0206118432d802f0096009c45d80411f29009e01580110016028406880070292080c3e1827f0f8e1e146bf80951d52266427d88dd07aa0fd4220401b8b7200ac008807d00160284068800702c6245451a801b0206283c4a28a0b03c21e14257839b1c11006e015801100160284068800f00fa058c48a8a35121e2d6c5598007004e011c00d804b83be0792007c02b002201f40b18915146a2f344d38a0b1dca025c25a842b001d011e0038149031d01060058287000e196c0178afb0d821b340d68fa704e100f66bf85928037001c45d839b0016011c18b82ea801f00ac008850f0d7218b43e187c5068a35fa005c00b01d200f400780070036010468b804b00a601c40458e7b080a0192045c00b0082003c074801100fe058c5e689ff134e243c5698ab300562fbc4898f6b1f72022c27e8dc7083a14cc4c5408b801603a4020801100fe058c4878ab3001e01c41168bcd13fe3ee41188f6b12262fbc4ba802b0972093c35b8629169e175448c823b18be32ec1b6811e80e3002c02080e9002201fc0b18bcd13fe269c4888b75001e00ac001843503b613f412a86b680cb1ea444d88511b2a0c1a029c00b01d2004403f8163121e2b4c4ba800f00561bcc038835709aa0abc21f80ad1995012e00580e900a5010600580e900821bcc025897515a62d6c1ab82af10c619a42388f828097003c015800b01d2243c4d189fb0662057a020c00700360e9c45c89168037002c008801b00fe012a00dc01b000e11840328041000e32d2020c01b00ca003c015800b068603a4003801105c6070c3e1872b0e4209fc6c5400f801603a4007803d999e2f344d38a690055003e2dc800b001e03a4008807f02c6) (q (ReplayFast.packedGroup 6 0x8c2000c0390002002c3798019005a1cdc5828a2d146e2b4c5ad896b11ee1df46428863071a20fc017878f06e2398c25f842900f208ec4c58023139e00141688573061e0ddc1a582ae805f00040078019001600b439b86f3160a28bc44f8a2d16b632141c6804110c620fc43389750a7228d45bf8a370efa2b4c00a80dd009213fc02284bb10fa01bc01786b511d61f5c84340498002003c00c800b005a1cdc3798b05145e227c5168b5b190a0e340208ad312ea10a420e802e808b00040078019001600b439b86f3160a28bc44f8a2d16b632141c68041146e1df44b58ad312ea0c4c27f82ad097600ba020c635086e379a00cc0010016003c3798021006e00b439b8b05010228b451b8a2f146a2d6c4b58b5916fe099c2af86b5087e1a4c00c82b11e42218a00cc00f004200dc000800b0de600640168b05146a2dfc35a80810e6e28bc5ac855f087e3dec51f868d010a28dc4b58267145a2d6c020808709be2f5407f88cd0d090106000800f0d2e01d439b802c806b04bc610402f80161bcc4318867071a20f441f898b17c2273451c801501ba0102011c451055e16241ca83831589006601c800f00161bcc00c802f004602dc51681090f850066000800b0032003c01080370d7e05ac4fd81b50045006600780190d2e04046e986bb13f6008e00580f10de6023200cc00b0de6006484584c10f1e02da00cc001001603c43798021005a0204582841101d628b451b8a35156625d45698b5b126a08c47b5891309ca3bc41578867071a179c5888bdf008a1a6c3fa86250a6e181a000c0390016006400084bf01b1000600580190002008c01c802d019a003c37981af006a026404b8461006700cc053403580161bcc0018107006a0a642988b8b0f160122011c00f1bb60062000c00f0032002c01180c518d6268c4d481330001031601c8023001e006400580f10b5a02dc257810701321184084809f01890426005887b11022ca414e40c5812e05ac2b6861b018a07dc2ce8fa6820f002c3798003006a21ec14c4023801e006400580f10de61a5c2088dd30d7627ec559897515a62d6c1188f6b122615f4157829d1736008c2528f8306e608041ac40d98f1e0e6205bc00b01e21bcc28185ad036d006600586f3004200b405480b700fe003c01c80370032033429f81070f1e1f0c5168a37146a2b4c5ad88f716fe131443186b50d1a1a4c43e81092012025200cc00f0072002c3798d8713fe2e145a1800b0de602dc00780210072361c4fd8b5b10ce00dc14c883f107a20ec4ba807f015200b46508077119a117406c810d012a029400c87850a1a02a471c8bd68033361c4fc8b67140a254c49a869714ba222c380872b1afe24f451e8a4904220064169410d80ee014c06880a7066a0b947c1831d05560d6206cc07f1942233441f883b0042361c5028935006e02a400586f3099a21ec52e8487092635fc23686b900c603641f081dc816f00b4010800b0de603c4007803705321afc19a883b107a20fc4fd89fd15662b4c5ad889f18a608b4118852510ce02dc0b98573139226b41e582650fb21c94013410980a612a405382b9055e00ec1ca8222806310d4200800e801700e401880550016003c0a4800305321afc4ff8b850f8621ec5fd4007800e16f206fc00701bd032600380c8820f001c1314105800e0aca065c0070195040e003823c81ff001c0a040fd800e04da07dc0071a350156003805481eb001c7f940e9800e4232073c0071fc1038e003908881c3001c20c40db800e272a06bc0071f81035600388f881a7001c67a40cd800e050a062c0071671030e003880e816b001c08740af800e0ec2056c007073d02a600383b8813b001c04e40a7800e0422050c00702c9027e00382828133001c48e4097800e2c5a04ac0070f4d024e00383a48123001c1de408f800e0ed2045c00705110226003828c810f001c13e407f800e0a4a03ec007075901ee00383a880ef001c0a24071800e2d92036c00701f9019600380fe80bf001c0474053800e05b2025c0071551012641d883f0cb1011e21f86310abd010e03b806d158901062b9831907ce10fc3ec403f800e346c07f87a70ce500c60188039800e2f72018c00f0016052401686351a6a1ccc14c89fb13fe27f441d883d107e2d6c5c2889f1bce11e43de81cb0842021a017c1490c7100ae39986428017002c24b4019878a06641fd81810fb1002e0038021001e182c1da8019051200ac68688c502920a6435f883b107a20fc4fd89ff15662d6c5c289c310ce00c43de878f0b6e00bc040800b010a09e2018c007076a0a2468688c500421b94016908f1afe2d5c021402b800e2f7400380190512003c010860b0292233435f8299176e27f441d883d08761cd47914019800e003c010860b0202361c0a489fb140a0a645598b5b126a20ec433802b005a00643c78a5d0e56423c6bf8a3d19b208ac11881fb01da2b14036819703a90066003802d00560084007860b0202052414c8d87140a24d40188a5d10f600bc00c80811ba900c60808737005f001c0a2833b09b205ea016c0070b6d00ae003800f020205240108d8713f62d6c433860b053220fc41e883b13fa227c4fc8b6713fe2e145bf86971bc211e43e98c5700561e2c0de887b0b6e14740cd8733084e081c201402b82921ef447a871f102e13344104027884e) (ReplayFast.packedGroup 6 0x13600784bd1719012e057809501420162024c00f005e000c0248101001e05245d787331b6a040a024c00f17da00ba01fc00100fe3192017c00f005e000c02281010d7e27ec5ad803e808b003c0018c12807f000422e88b10292293400089f6805f00cc01790bb015500be0078001006602bc001802f09c20404458845d02920cec14c87ff0276325c6138839168a184c0dd402f80023a14000800f00060a8c35f8a050efa254c49a89fb16b62b4c55980af0292219c01680770f7200fc08c80e7079e0f540318095067203e42578501083e00bc10f8175038a033c2b38335063203cc1f3825d0fb21a4434a830a802f0c4418680170575010e1f590350a09006e076801a808300043d78f68806f351c019809300960254193403380020afc16082bd1a562b8408c402f83aa08c4115819701da30da015c06501b5001e000815309e2025400380a7016a0b94704838f0f5e0d1a014c00109ce00a469582bf064e0c8461284648053032c02940279a3a2d1200ac0010152344a008c00109c603840a9827707c610241b240058116023c68640018022009c002802900aa003c0168001002a033404f8c6b134626a4559897516fe1aec35f868d0d261a3c30d8629130e2d3c49d8919005639e47018f390afe030c174402b81e208c41168c5f06a20cac1968212802b003c6ed8026802300ac0138005005201540168039003a2df4013800f0002001401484c1095e01dc04f8e2b0022015407884b5005600b41a18737003a28b44ba8ad301361a3c00a4011813e39e411f86811b2a0042014c00f00560d84013c02b004200e40168737008a003c01b8066800b00ac016800f07820012008c1ef00da030a002c001093600140148101004200dc022802b087600040178739010234d400889fb140a27fc4fe89351386227c6f28083092a15740428a19104a009c411804d12361c34051402f8b6a00a60108005006e0114015843b00021cd41a187c7145a28dc517896b16b2227c3138825004e208c3f6802d0102157429d808504ce0c446d2804f0065001600285b88023375462a8074800b000424d802b0e6a008421d80450686000400280c10f1e1efc517889f0c4e28dc4b5806b16b228b4569897501e233b465d85b3010218ec29d8f6f00520ac4777802f00810016000849b008a0d0c0158735004210ec07885b3010218ec58284d7054e28b451b8ab3126a244c24a8005002100ce21f80a3187500ae01c80330f1e00ac00080430092025c04f805508c20d0c3e18a2d146e2acc3be823900aa0084078829e8093003c019878f00920d0c04687c28093010c01580010092003c2f180328093022c45e8bb6808700cc3c7802d0a9a003a020c3910ea900ae01c80330f1e00ac1a181bf008100ae02480330f1e010402b80510086015402080330f1e133c02e802b0b6500be1a28847005d01766c38cff1b1e27e44098a7280af0d0c02b40438086014634b800e8087010401984cf0bea000402888bb00660104021841b00ba1fac581405d8f1e133c445879714f1010e02080330f1e133c28289a118562d9c02e8ec700f202ec020803300e2133c28289a7170a26945ba80510e0216cc3958b430aaa11ac1738a4900862b140b88de503a618940cc87f680f304b46f4407180060dea028c041006610e4052805100e21a5c2d940518f1e133c58e89a7170a01e44d08b6704be268c4ba8ab300020d0c07887bf06ae1c7c19782e714c2014466240a58e6602ea038c03300821e3c2678b1d134e2e144d08b67178630ac21c8a3100ba3b1c44487f100e101e61c0901c80e300cc3c78041099e02ec2aa87290dae23b44b982df06fa0ddc09684710665010600080a900e201042dc407180661e3c00786970ada011202ec12f2049001600280bc808304040458e14806700e4020800100ba030403c800f005a00cc04681c3011a0d0c3e180030e421cac038888117f502360998a3480e3000c1a186bd034a28143c385c48067021c0a98093012e01c473c80a70066305409c848080bb003c34b804106860174260808d01c6000c6e4408d8d2e00b431a837880bb003c34b807900820d0c0008021006e00b403f8ca10d7a22f450289ff0e6624d45c289c30a761ef43c287870f16023403180951b4a431c052843f07ce357c5648919158a065c0ea805d0105023603f80770126014c05382e51b3a0f946574079801e01040788343000201e406085ad011a186c001802d012e118404f81f702de08c44a389d3170a0ae42a781c2811b03c41a186bf17f627ec25d84b5156625d4569849106b501e6007804101e20d0c00082fb1b0e008401b89fb066a2acc4ba8ad312260ae46638bef04620fcc7c1907d06b101d607890e080830004507800f0082015400180010d7e28143be809300ea127c2468d63155a060c7554075807e01dc00780550002126404984c10546039c04a83390a02106c6b18c250726387c3d840498002283a020c00f008a00040168d35140a1df40208501171a106c04b82568083003c022802d1a6a27fc5c287330082072443f804918de025a020c00f008a00042608d87140a1df402040498f0a024c43f80b918de03ec038404580021262020c0df0a0100be4c583cb13c2297c21f852b0631008e0c380fc80171bcc43380f1001612942be401981ba0932005c0f119b2))) (q (ReplayFast.packedGroup 6 0x54005401192ea015402b8013002200b2009c05500c600e2008c03d007201dc1a1802b003a00a403080d1003d0036008800d0032004c0164019805a015401c8343003a28b451b8ab312ea1df400c80690036009c078822d19da32ec11080248037015401c801d146e1df40348343145a25d400c853912d62d6c5698737003600ec01b886310ce010c018805f169e008c4758a3905a201bc1764031807601544208669108a0c642a883e71d8200c458440438cca0172002c043000901ae1f58004801f12dc00740018002362a001c003020901a6731800480cf000408c405580060152032c0031cf1018e17d800480c3000c074405fa10a003a02ec00113e1016e732800480b337ec002405794d20012029cd35001d014600087b8809f0004358404d80022cc2025c00109e1012600085aa808f000c0614045800a1eec00740418006027a01fc003012d00f60018088807718a400740378c3a003a01ac4b1000900c62148004805f10dc002402b8a0e0012014c5030009009635d800e8027003c00180010022027c02a809708c2004c1a1800b01e2006c35d861b0c3a18a40fb89f102de198c1188a97055d002e0018461012e027c005805a802300b40018005001a015453489a7170a004400ac01d00710046007800300360154009855503861aec3488695005a003c31490b4801b0004007800300aa01dc00d861b001a027c27886b104ea00a40fc834300220054078822d0d76251c2fd89d3170a0abc15c801d0cc6039200ac00100061ac427880c700be0052008c0010006027c59881a900ee1ac42788275012e118404c8fa703ed003600780030036186c02a86bb0d221a540068029005a003c31489e1005e0014283802500210036002800300aa025c230801305f6022400681f6804f000c00082408047000437983bf0fae3e92010c0010006027c278815301ae02b406a802b04ed002e001818b0015006e35f800e802b0004001808909e2054c0d940118a0610a4259898a801b000c0448093004634a4053400b800600040c389430bad00160108003802a00b40408001001e001400a843b00161ac400d808b09c6033413b819500062dca002c00100161ac400d84e3002a22c401c8005068600340168737093603d45eb8a2d0ffe2d6c013400d801e000400d8039001622c400286b1011600442718003001a05aa017cb7b003900a6000807d1d2d006e0078361002b000400580290116138c05486b1019a006c00a88b503da147c1f183648037000405488b108ba147a00ac00f0002002c014808b002a00b40a486b1019a00bc3998a5d0062138c00186bf13f62d6c4fe889f0f0a01cc3e78da3156609d40fc8277053208b441c801b114600ec49940318002002c01486b1019a00bc271808b04ea02a43dc8edf153d00be00080a909c6022c13a8215012a08dc0294029801e2fb401680290026003c00186bf140a27fc3be8b850a0e40ec758802e802700040488012805f155420f8363007a1ae2014c001001e002c00184f102a6024c017868d000e1ee40148035153e03c41a1832918fe1afa003c0010126054c278808704ea085410b8006805f000400780930016054c27880030d621ee454f8329005200bc01880358002004a018c00f068631fc35e402f8002024c0a984f101a203c404380c8805300043dc809302a613c4020824500960862005c0390052002c007834300a1002e016800f0052002c1a180030e6e0204018802f006a28144ff893512d62e144e182670f8202142ae855f0f1a368c07b89bb19e202ca01ac00f005e1cdc04080030052169c1a186b71f721a4401a84c7087e154c2ea87c1146e24d44b588f704ce11f411d81d504a60a1201ac00f005e1cdc04080030052169c1a180dd01de00dc3e087890aa6157c2b089c50ae625ac47b89c904ce0f2c4ee84c3065600d201bc00f005203bc06e8081000628dc517893512d62d6413380470abe11f458881d4805f003c39b8081000600a42d3802f068603c426b81b9098e22543e0843f131628d45bf86b71f723ed2018c00f0002002c0408737005200bc4588343000601ec06980f11fde131c1f380770f7232ac018868d0d6e27ec4ff8ad3170a270c15787c10aba1d2c0584031800222c42068cc6801700b40078029005e02a401f80f10686000c35f89fb15a60ae4559891300ea27fc5c28a0512a625d419a85590706002c6be87c300ce01846d183fd085a2b1409780688017003c0008029005e02a401f80f100061afc4fd8ab312262d6c5698343066a01dc3dc8cab17de368414e800b0e9e28e452c884c805f00dc02780310002003c01b802905f6000c0178049008a02fa024c00f06861afc4fd89ff16b62e14433810b0f861b941c54037801e00a41a18003175d00be0248a050efa29a4014802f05f6000445280370d5617643ef848f1cf6168a024c1a7001d00de00087b9180100be00780290686000c35f8baf0a6228144ff87210efa2e1416783150dad00a60178499001e00bc08080030d7e00a401689ff170a1522017c00f06c200a6014802f093100a6022802f141e003c01780370872000c15186bf140a27fc3be8b85005201243998c6f175e010c29887c5068a1c1c17340498002229c2054029813a02bc24f8028805f003c024802f009a04040a48051835e00b2027c7330059) (q (ReplayFast.packedGroup 3 0xb45828045145a0024024400b800200140058041019a013c025827503f2000c078822d156627ec006400b8096014402780ad004203e402340058072000c0068a0513fe1df45c2806b00b60ffc01a80288003000c0058039001a27fc5c2800109de00b2000c9ff170a281400787350b0e1f1c3e2834500021c2c017877d12d601ac0028959002d003e056805100ee00fc0198c1f00cd002e0058a050efa015a005c003001600e2006c0530059002e00781eb146e1df402c4003801a27ec502877d13fe2e140088003001600b2001c00d13f628143be89ff170a00440278ab300aa03c4116802903f212bc001400b80aa) (ReplayFast.packedGroup 0 0x60004020804f000a0144025804d001600e400382db00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700049 : (runProg 6 (evenMask 217) (s700049,get4 s700049 0) p700049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  intro h16 h24 h39 h40 h46 h64 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3033,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z626,Z3762,Z626,Z626⟩,(R u25 Z1356 25),(R u41 Z2182 41)⟩,⟨⟨Z161,Z3231,Z161,Z161⟩,⟨Z807,Z3898,Z807,Z807⟩,(R u89 Z1490 89),Z2374⟩,⟨⟨Z277,Z3368,Z277,Z277⟩,Z999,(R (R (R Z1629 u16 16) u30 30) u64 64),(R u49 Z2577 49)⟩,⟨⟨(R Z481 u9 9),Z3543,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1179,Z1930,Z2754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3075 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3820,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1401,Z2230⟩,⟨⟨Z189,Z3262,Z189,Z189⟩,Z825,(R u94 Z1545 94),Z2414⟩,⟨⟨Z300,Z3418,Z300,Z300⟩,(R Z1038 u116 116),Z1712,Z2634⟩,⟨⟨Z529,Z3614,Z529,Z529⟩,Z1231,(R u104 (R u103 Z2010 103) 104),Z2818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3113,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z719,Z3849,Z719,Z719⟩,Z1418,Z2255⟩,⟨⟨(R u65 Z226 65),Z3305,(R u65 Z226 65),(R u65 Z226 65)⟩,Z922,Z1563,(R u104 Z2463 104)⟩,⟨⟨Z334,Z3449,Z334,Z334⟩,Z1082,(R u103 Z1797 103),(R u49 Z2682 49)⟩,⟨⟨Z565,Z3654,Z565,Z565⟩,Z1250,(R u104 Z2069 104),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3181 u30 30) u46 46) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z749 u16 16),Z3870,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1440,Z2271⟩,⟨⟨Z259,Z3322,Z259,Z259⟩,(R Z962 u17 17),Z1588,Z2522⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3503,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u94 Z1126 94),(R u104 Z1845 104),(R Z2731 u118 118)⟩,⟨⟨Z594,Z3704,Z594,Z594⟩,(R u25 Z1298 25),(R u41 Z2121 41),Z2985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3046 u121 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z634,Z3767,Z634,Z634⟩,(R u89 Z1370 89),(R u105 Z2197 105)⟩,⟨⟨Z175,(R Z3235 u64 64),Z175,Z175⟩,⟨Z811,Z3904,Z811,Z811⟩,(R u94 Z1530 94),(R Z2378 u109 109)⟩,⟨⟨Z284,Z3385,Z284,Z284⟩,Z1009,(R u94 Z1634 94),(R u49 Z2587 49)⟩,⟨⟨Z497,Z3559,Z497,Z497⟩,Z1187,(R (R Z1946 u40 40) u46 46),Z2791⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3084,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z3824,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z1405,Z2234⟩,⟨⟨(R u1 Z199 1),Z3293,(R u1 Z199 1),(R u1 Z199 1)⟩,Z829,(R u94 Z1550 94),Z2418⟩,⟨⟨Z306,Z3427,Z306,Z306⟩,Z1042,Z1726,Z2639⟩,⟨⟨Z543,Z3618,Z543,Z543⟩,Z1235,(R u103 Z2029 103),Z2822⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3121,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z737,Z3855,Z737,Z737⟩,Z1428,Z2259⟩,⟨⟨(R u65 Z237 65),Z3309,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z933 u81 81),Z1570,(R u104 Z2475 104)⟩,⟨⟨(R u103 Z341 103),Z3456,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1095,Z1818,(R u49 Z2692 49)⟩,⟨⟨Z573,Z3665,Z573,Z573⟩,(R u25 Z1261 25),(R u104 Z2074 104),(R u104 Z2874 104)⟩⟩,⟨⟨⟨Z148,Z3185,Z148,Z148⟩,⟨Z761,Z3874,Z761,Z761⟩,(R u25 Z1458 25),(R u41 Z2293 41)⟩,⟨⟨Z263,Z3326,Z263,Z263⟩,Z970,Z1595,(R u49 Z2526 49)⟩,⟨⟨(R u104 Z397 104),Z3512,(R u104 Z397 104),(R u104 Z397 104)⟩,Z1148,Z1879,Z2742⟩,⟨⟨Z608,Z3730,Z608,Z608⟩,(R u94 (R u89 Z1319 89) 94),(R u105 Z2144 105),(R Z2997 u121 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3055,Z35,Z35⟩,⟨(R Z643 u9 9),Z3774,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1380 89),(R u105 Z2208 105)⟩,⟨⟨Z179,Z3248,Z179,Z179⟩,⟨Z816,Z3911,Z816,Z816⟩,(R u94 Z1537 94),Z2386⟩,⟨⟨Z290,Z3394,Z290,Z290⟩,(R Z1014 u24 24),Z1642,Z2600⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,Z1196,(R u104 Z1952 104),Z2802⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3101,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z3829,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,Z1409,Z2238⟩,⟨⟨(R u1 Z206 1),Z3297,(R u1 Z206 1),(R u1 Z206 1)⟩,Z896,Z1555,(R u103 Z2428 103)⟩,⟨⟨(R Z322 u39 39),Z3436,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1056,Z1750,Z2644⟩,⟨⟨Z547,Z3637,Z547,Z547⟩,Z1239,(R u104 (R u103 Z2060 103) 104),(R u103 Z2829 103)⟩⟩,⟨⟨⟨Z113,Z3135,Z113,Z113⟩,⟨Z741,Z3861,Z741,Z741⟩,Z1432,Z2263⟩,⟨⟨Z247,Z3313,Z247,Z247⟩,Z942,Z1579,(R u49 Z2490 49)⟩,⟨⟨(R u103 Z345 103),Z3465,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1116 u24 24) u30 30),Z1833,(R u49 Z2699 49)⟩,⟨⟨Z585,Z3672,Z585,Z585⟩,(R u89 Z1277 89),(R u41 Z2086 41),Z2958⟩⟩,⟨⟨⟨Z152,(R u94 Z3200 94),Z152,Z152⟩,⟨Z772,Z3879,Z772,Z772⟩,(R u25 Z1465 25),Z2366⟩,⟨⟨Z267,Z3333,Z267,Z267⟩,Z981,Z1599,(R u49 Z2530 49)⟩,⟨⟨Z470,Z3524,Z470,Z470⟩,Z1167,(R (R Z1894 u33 33) u39 39),Z2746⟩,⟨⟨Z614,Z3753,Z614,Z614⟩,(R u89 Z1323 89),(R u105 Z2149 105),Z3006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z652,Z3801,Z652,Z652⟩,Z1392,Z2221⟩,⟨⟨Z184,Z3258,Z184,Z184⟩,Z820,(R u94 Z1541 94),Z2398⟩,⟨⟨Z295,Z3412,Z295,Z295⟩,Z1020,(R u94 Z1646 94),(R u113 Z2616 113)⟩,⟨⟨Z518,Z3585,Z518,Z518⟩,Z1200,(R u104 (R u103 Z2006 103) 104),(R Z2813 u39 39)⟩⟩,⟨⟨⟨Z87,Z3105,Z87,Z87⟩,⟨(R u94 Z707 94),Z3842,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1413,Z2242⟩,⟨⟨(R u1 Z213 1),Z3301,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z907 u17 17),Z1559,(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨(R u103 Z330 103),Z3443,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1071,Z1774,Z2648⟩,⟨⟨Z557,Z3647,Z557,Z557⟩,Z1244,(R u104 (R u103 Z2064 103) 104),(R u103 Z2833 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3157 u109 109) u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z745 u16 16),Z3865,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1436,Z2267⟩,⟨⟨Z255,Z3318,Z255,Z255⟩,Z946,Z1584,(R u113 Z2506 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3493,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R Z1120 u30 30),(R Z1840 u40 40),(R u113 Z2719 113)⟩,⟨⟨Z589,Z3697,Z589,Z589⟩,(R u25 Z1291 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R Z2970 u57 57)⟩⟩,⟨⟨⟨Z157,Z3225,Z157,Z157⟩,⟨Z776,Z3886,Z776,Z776⟩,(R u94 (R u89 Z1479 89) 94),Z2370⟩,⟨⟨Z272,Z3340,Z272,Z272⟩,Z989,Z1605,(R u113 Z2558 113)⟩,⟨⟨Z476,Z3533,Z476,Z476⟩,(R Z1171 u24 24),Z1907,Z2750⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,(R u25 Z1344 25),Z2170,(R Z3025 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3034,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z627,Z3763,Z627,Z627⟩,Z1366,(R u41 Z2183 41)⟩,⟨⟨Z165,(R Z3232 u64 64),Z165,Z165⟩,⟨Z808,Z3901,Z808,Z808⟩,(R u89 Z1492 89),Z2375⟩,⟨⟨Z281,Z3372,Z281,Z281⟩,Z1003,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R u49 Z2578 49)⟩,⟨⟨(R Z483 u9 9),Z3553,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1180,Z1931,Z2759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3077 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z671,Z3821,Z671,Z671⟩,Z1402,Z2231⟩,⟨⟨Z190,Z3263,Z190,Z190⟩,Z826,(R u94 Z1546 94),Z2415⟩,⟨⟨Z302,Z3420,Z302,Z302⟩,(R Z1039 u116 116),Z1723,Z2635⟩,⟨⟨Z530,Z3615,Z530,Z530⟩,Z1232,(R u104 (R u103 Z2011 103) 104),(R u103 Z2819 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z724,Z3850,Z724,Z724⟩,Z1425,Z2256⟩,⟨⟨(R u65 Z227 65),Z3306,(R u65 Z227 65),(R u65 Z227 65)⟩,Z923,Z1567,Z2464⟩,⟨⟨(R u103 Z335 103),Z3451,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1083,(R u103 Z1798 103),(R u49 Z2686 49)⟩,⟨⟨Z567,Z3656,Z567,Z567⟩,Z1251,(R u104 Z2071 104),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3182 u30 30) u46 46) u64 64),Z141,Z141⟩,⟨Z755,Z3871,Z755,Z755⟩,Z1441,(R u41 Z2287 41)⟩,⟨⟨Z260,Z3323,Z260,Z260⟩,Z967,Z1589,(R u49 Z2523 49)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3506,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1127,(R u104 Z1851 104),Z2736⟩,⟨⟨Z599,Z3706,Z599,Z599⟩,(R u94 (R u89 Z1315 89) 94),(R u41 Z2125 41),Z2986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3049 u121 121),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z638,Z3769,Z638,Z638⟩,(R u89 Z1371 89),(R u105 Z2198 105)⟩,⟨⟨Z176,(R Z3236 u64 64),Z176,Z176⟩,⟨Z813,Z3907,Z813,Z813⟩,(R u94 Z1534 94),(R Z2379 u109 109)⟩,⟨⟨Z285,Z3390,Z285,Z285⟩,(R Z1010 u24 24),(R u94 Z1635 94),(R u49 Z2588 49)⟩,⟨⟨Z498,Z3560,Z498,Z498⟩,Z1189,(R Z1947 u40 40),Z2792⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3085,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3826,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,Z1406,Z2235⟩,⟨⟨(R u1 Z200 1),Z3294,(R u1 Z200 1),(R u1 Z200 1)⟩,Z883,(R u94 Z1551 94),(R u103 Z2425 103)⟩,⟨⟨Z308,Z3430,Z308,Z308⟩,Z1044,Z1731,Z2640⟩,⟨⟨Z544,Z3619,Z544,Z544⟩,Z1236,(R u104 (R u103 Z2057 103) 104),(R u103 Z2823 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3130 u57 57),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z738,Z3856,Z738,Z738⟩,Z1429,Z2260⟩,⟨⟨(R u65 Z238 65),Z3310,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z934 u81 81),Z1571,(R u104 Z2479 104)⟩,⟨⟨(R u103 Z342 103),Z3458,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1101,Z1820,(R u49 Z2693 49)⟩,⟨⟨Z579,Z3666,Z579,Z579⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u104 Z2076 104),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨⟨Z149,(R u94 Z3191 94),Z149,Z149⟩,⟨Z767,Z3875,Z767,Z767⟩,(R u25 Z1459 25),(R u41 Z2294 41)⟩,⟨⟨Z264,Z3327,Z264,Z264⟩,Z971,Z1596,(R u49 Z2527 49)⟩,⟨⟨(R u104 Z398 104),Z3515,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1162,Z1880,Z2743⟩,⟨⟨Z609,Z3732,Z609,Z609⟩,(R u94 (R u89 Z1320 89) 94),(R u105 Z2145 105),Z2999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3061,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z644 u9 9),Z3787,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1381 89),(R u105 Z2209 105)⟩,⟨⟨Z181,Z3250,Z181,Z181⟩,⟨Z817,Z3914,Z817,Z817⟩,(R u94 Z1538 94),Z2388⟩,⟨⟨Z291,Z3395,Z291,Z291⟩,(R Z1015 u24 24),(R u94 Z1643 94),(R u113 Z2612 113)⟩,⟨⟨(R Z510 u73 73),Z3578,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1197,(R Z1975 u118 118),Z2805⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3102 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z702,Z3830,Z702,Z702⟩,Z1410,Z2239⟩,⟨⟨(R u1 Z207 1),Z3298,(R u1 Z207 1),(R u1 Z207 1)⟩,Z897,Z1556,Z2435⟩,⟨⟨(R Z326 u39 39),Z3437,(R Z326 u39 39),(R Z326 u39 39)⟩,(R Z1067 u17 17),Z1756,Z2645⟩,⟨⟨Z548,Z3639,Z548,Z548⟩,Z1240,(R u104 (R u103 Z2061 103) 104),(R u103 Z2830 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3140,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z742,Z3862,Z742,Z742⟩,Z1433,Z2264⟩,⟨⟨Z249,Z3314,Z249,Z249⟩,Z943,Z1581,(R u49 Z2491 49)⟩,⟨⟨(R u103 Z346 103),Z3467,(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1117 u24 24) u30 30),Z1834,(R u49 Z2700 49)⟩,⟨⟨(R Z586 u16 16),Z3675,(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u41 Z2090 41),Z2959⟩⟩,⟨⟨⟨Z153,(R u94 Z3203 94),Z153,Z153⟩,⟨Z773,Z3880,Z773,Z773⟩,(R u25 Z1466 25),Z2367⟩,⟨⟨Z268,Z3335,Z268,Z268⟩,(R Z985 u81 81),Z1600,(R u49 Z2531 49)⟩,⟨⟨Z471,Z3525,Z471,Z471⟩,Z1168,(R (R Z1897 u33 33) u39 39),Z2747⟩,⟨⟨Z615,Z3754,Z615,Z615⟩,Z1341,(R u105 Z2150 105),Z3009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z658,Z3803,Z658,Z658⟩,Z1394,Z2223⟩,⟨⟨Z185,Z3259,Z185,Z185⟩,Z821,(R u94 Z1542 94),Z2401⟩,⟨⟨Z297,Z3413,Z297,Z297⟩,Z1021,(R u94 Z1647 94),(R u113 Z2617 113)⟩,⟨⟨Z519,Z3586,Z519,Z519⟩,Z1228,(R u104 (R u103 Z2007 103) 104),Z2815⟩⟩,⟨⟨⟨Z88,Z3107,Z88,Z88⟩,⟨(R u94 Z713 94),Z3845,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1414,Z2243⟩,⟨⟨Z218,Z3302,Z218,Z218⟩,(R Z908 u17 17),Z1560,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z331,Z3445,Z331,Z331⟩,Z1072,Z1775,Z2650⟩,⟨⟨(R Z560 u73 73),Z3649,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1245,(R u104 (R u103 Z2065 103) 104),Z2840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3158,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z746 u16 16),Z3866,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1437,Z2268⟩,⟨⟨Z256,Z3319,Z256,Z256⟩,Z955,Z1585,(R u113 Z2507 113)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3495,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R (R Z1121 u24 24) u30 30),(R Z1841 u40 40),(R u113 Z2720 113)⟩,⟨⟨(R Z590 u16 16),Z3699,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1292 25),Z2117,(R Z2971 u57 57)⟩⟩,⟨⟨⟨Z158,Z3226,Z158,Z158⟩,⟨Z804,Z3893,Z804,Z804⟩,(R u94 (R u89 Z1480 89) 94),Z2371⟩,⟨⟨Z273,Z3341,Z273,Z273⟩,Z993,Z1606,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z477,Z3534,Z477,Z477⟩,(R Z1172 u24 24),(R u103 Z1913 103),Z2751⟩,⟨⟨Z620,Z3759,Z620,Z620⟩,(R u25 Z1345 25),(R u41 Z2171 41),Z3030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3035,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z628,Z3764,Z628,Z628⟩,(R u89 Z1368 89),(R u41 Z2184 41)⟩,⟨⟨Z172,(R Z3233 u64 64),Z172,Z172⟩,⟨Z809,Z3902,Z809,Z809⟩,(R u94 Z1528 94),(R Z2376 u109 109)⟩,⟨⟨Z282,Z3375,Z282,Z282⟩,Z1004,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2579 49)⟩,⟨⟨(R Z484 u9 9),Z3555,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1181,Z1943,Z2787⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3078 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z676,Z3822,Z676,Z676⟩,Z1403,Z2232⟩,⟨⟨Z194,Z3291,Z194,Z194⟩,Z827,(R u94 Z1548 94),(R u103 Z2416 103)⟩,⟨⟨Z303,Z3422,Z303,Z303⟩,(R Z1040 u116 116),Z1724,Z2636⟩,⟨⟨(R Z536 u9 9),Z3616,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1233,(R u104 (R u103 Z2012 103) 104),Z2820⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3115,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z735,Z3852,Z735,Z735⟩,Z1426,Z2257⟩,⟨⟨(R u65 Z231 65),Z3307,(R u65 Z231 65),(R u65 Z231 65)⟩,Z924,Z1568,(R u104 Z2469 104)⟩,⟨⟨(R u103 Z336 103),Z3452,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1084,(R u103 Z1808 103),(R u49 Z2687 49)⟩,⟨⟨Z568,Z3660,Z568,Z568⟩,(R u25 Z1256 25),(R u104 Z2072 104),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨Z146,(R (R Z3183 u30 30) u46 46),Z146,Z146⟩,⟨Z756,Z3872,Z756,Z756⟩,Z1443,(R u41 Z2288 41)⟩,⟨⟨Z261,Z3324,Z261,Z261⟩,Z968,Z1593,(R u49 Z2524 49)⟩,⟨⟨(R u104 Z386 104),Z3509,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u94 Z1138 94),(R Z1868 u116 116),Z2737⟩,⟨⟨Z600,Z3722,Z600,Z600⟩,(R u89 Z1316 89),(R u41 Z2126 41),Z2987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3051 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z639 u9 9),Z3771,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1378 89),(R u105 Z2199 105)⟩,⟨⟨Z177,Z3243,Z177,Z177⟩,⟨Z814,Z3908,Z814,Z814⟩,(R u94 Z1535 94),Z2382⟩,⟨⟨Z286,Z3392,Z286,Z286⟩,(R Z1011 u24 24),(R u94 Z1636 94),(R u49 Z2589 49)⟩,⟨⟨Z499,Z3561,Z499,Z499⟩,Z1190,(R (R Z1948 u40 40) u46 46),Z2794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3099 u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z3827,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,Z1407,Z2236⟩,⟨⟨(R u1 Z201 1),Z3295,(R u1 Z201 1),(R u1 Z201 1)⟩,Z894,(R u94 Z1552 94),(R u103 Z2426 103)⟩,⟨⟨Z314,Z3433,Z314,Z314⟩,Z1045,(R Z1736 u33 33),Z2641⟩,⟨⟨Z545,Z3620,Z545,Z545⟩,Z1237,(R u104 (R u103 Z2058 103) 104),(R u103 Z2827 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3131 u57 57),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z739,Z3859,Z739,Z739⟩,Z1430,Z2261⟩,⟨⟨(R u65 Z239 65),Z3311,(R u65 Z239 65),(R u65 Z239 65)⟩,Z936,Z1572,(R u104 Z2481 104)⟩,⟨⟨Z343,Z3460,Z343,Z343⟩,Z1102,Z1828,(R u49 Z2694 49)⟩,⟨⟨Z580,Z3668,Z580,Z580⟩,(R u89 Z1272 89),(R u104 Z2082 104),Z2946⟩⟩,⟨⟨⟨Z150,(R u94 Z3194 94),Z150,Z150⟩,⟨Z768,Z3877,Z768,Z768⟩,(R u25 Z1460 25),(R u41 Z2295 41)⟩,⟨⟨Z265,Z3328,Z265,Z265⟩,Z972,Z1597,(R u49 Z2528 49)⟩,⟨⟨Z400,Z3521,Z400,Z400⟩,Z1163,Z1881,Z2744⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,(R u94 (R u89 Z1321 89) 94),(R u105 Z2146 105),Z3004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z646,Z3794,Z646,Z646⟩,(R u89 Z1382 89),(R u105 Z2210 105)⟩,⟨⟨Z182,Z3252,Z182,Z182⟩,⟨Z818,Z3915,Z818,Z818⟩,(R u94 Z1539 94),Z2389⟩,⟨⟨Z292,Z3397,Z292,Z292⟩,Z1016,(R u94 Z1644 94),(R u113 Z2614 113)⟩,⟨⟨Z512,Z3581,Z512,Z512⟩,Z1198,(R u104 (R u103 Z2004 103) 104),(R Z2808 u39 39)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3103 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z703 94),Z3831,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1411,Z2240⟩,⟨⟨(R u1 Z211 1),Z3299,(R u1 Z211 1),(R u1 Z211 1)⟩,Z898,Z1557,(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨Z328,Z3439,Z328,Z328⟩,(R Z1068 u17 17),Z1757,Z2646⟩,⟨⟨Z555,Z3641,Z555,Z555⟩,Z1241,(R u104 (R u103 Z2062 103) 104),Z2831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z743,Z3863,Z743,Z743⟩,Z1434,Z2265⟩,⟨⟨Z250,Z3316,Z250,Z250⟩,Z944,Z1582,(R u49 Z2495 49)⟩,⟨⟨Z353,Z3488,Z353,Z353⟩,(R Z1118 u24 24),Z1838,Z2705⟩,⟨⟨(R Z587 u16 16),Z3677,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1288,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2964⟩⟩,⟨⟨⟨Z154,(R Z3205 u118 118),Z154,Z154⟩,⟨Z774,Z3881,Z774,Z774⟩,(R u94 (R u89 Z1474 89) 94),Z2368⟩,⟨⟨Z269,Z3337,Z269,Z269⟩,(R Z986 u81 81),Z1601,(R u49 Z2532 49)⟩,⟨⟨Z472,Z3528,Z472,Z472⟩,(R Z1169 u24 24),(R u103 Z1900 103),Z2748⟩,⟨⟨Z616,Z3755,Z616,Z616⟩,(R u25 Z1342 25),(R u105 Z2153 105),Z3016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3073 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3810,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,Z1399,Z2228⟩,⟨⟨Z186,Z3260,Z186,Z186⟩,Z822,(R u94 Z1543 94),(R Z2408 u39 39)⟩,⟨⟨Z298,Z3415,Z298,Z298⟩,Z1036,(R u94 Z1648 94),(R Z2626 u116 116)⟩,⟨⟨Z520,Z3608,Z520,Z520⟩,Z1229,(R u104 (R u103 Z2008 103) 104),(R u103 Z2816 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3108,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z714 94),Z3847,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1416,Z2247⟩,⟨⟨(R u65 Z221 65),Z3303,(R u65 Z221 65),(R u65 Z221 65)⟩,Z920,Z1561,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z332,Z3446,Z332,Z332⟩,Z1076,(R (R Z1791 u33 33) u39 39),Z2652⟩,⟨⟨(R Z562 u73 73),Z3651,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1246,(R u104 (R u103 Z2066 103) 104),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3179 u46 46) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z747 u16 16),Z3868,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1438,Z2269⟩,⟨⟨Z257,Z3320,Z257,Z257⟩,Z956,Z1586,(R u113 Z2511 113)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3496,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u94 Z1123 94),(R Z1843 u40 40),(R u113 Z2724 113)⟩,⟨⟨(R Z591 u16 16),Z3701,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1296 25),(R u41 Z2119 41),Z2983⟩⟩,⟨⟨⟨Z159,Z3227,Z159,Z159⟩,⟨Z805,Z3896,Z805,Z805⟩,(R u89 Z1485 89),Z2372⟩,⟨⟨Z275,Z3351,Z275,Z275⟩,Z997,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2575⟩,⟨⟨Z478,Z3536,Z478,Z478⟩,(R Z1173 u24 24),(R (R Z1922 u97 97) u109 109),Z2752⟩,⟨⟨Z621,Z3760,Z621,Z621⟩,(R u25 Z1352 25),Z2177,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3044,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z633,Z3765,Z633,Z633⟩,(R u89 Z1369 89),Z2195⟩,⟨⟨Z173,(R Z3234 u64 64),Z173,Z173⟩,⟨Z810,Z3903,Z810,Z810⟩,(R u94 Z1529 94),(R Z2377 u109 109)⟩,⟨⟨Z283,Z3384,Z283,Z283⟩,Z1005,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R u49 Z2586 49)⟩,⟨⟨Z496,Z3557,Z496,Z496⟩,Z1186,(R (R Z1945 u40 40) u46 46),Z2789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3081,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z3823,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1404,Z2233⟩,⟨⟨(R u1 Z195 1),Z3292,(R u1 Z195 1),(R u1 Z195 1)⟩,Z828,(R u94 Z1549 94),(R u103 Z2417 103)⟩,⟨⟨Z305,Z3424,Z305,Z305⟩,(R Z1041 u116 116),Z1725,Z2638⟩,⟨⟨(R Z538 u9 9),Z3617,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1234,(R u104 (R u103 Z2013 103) 104),(R u103 Z2821 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3119,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z736,Z3854,Z736,Z736⟩,Z1427,Z2258⟩,⟨⟨(R u65 Z232 65),Z3308,(R u65 Z232 65),(R u65 Z232 65)⟩,Z925,Z1569,Z2473⟩,⟨⟨Z340,Z3455,Z340,Z340⟩,(R Z1093 u81 81),(R Z1815 u97 97),(R u49 Z2688 49)⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,(R u25 Z1257 25),(R u104 Z2073 104),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨Z147,(R (R (R Z3184 u30 30) u46 46) u64 64),Z147,Z147⟩,⟨Z759,Z3873,Z759,Z759⟩,Z1447,(R u41 Z2289 41)⟩,⟨⟨Z262,Z3325,Z262,Z262⟩,Z969,Z1594,(R u49 Z2525 49)⟩,⟨⟨(R u104 Z388 104),Z3510,(R u104 Z388 104),(R u104 Z388 104)⟩,(R Z1144 u118 118),Z1871,Z2738⟩,⟨⟨Z601,Z3726,Z601,Z601⟩,(R u89 Z1318 89),(R u41 Z2127 41),Z2988⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3052,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z640 u9 9),Z3773,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1379 89),(R u105 Z2200 105)⟩,⟨⟨Z178,Z3245,Z178,Z178⟩,⟨Z815,Z3910,Z815,Z815⟩,(R u94 Z1536 94),Z2385⟩,⟨⟨Z287,Z3393,Z287,Z287⟩,(R Z1012 u24 24),Z1641,(R u49 Z2591 49)⟩,⟨⟨Z500,Z3572,Z500,Z500⟩,Z1195,(R (R Z1950 u40 40) u46 46),Z2796⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3100 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z696 u30 30) u46 46),Z3828,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,Z1408,Z2237⟩,⟨⟨(R u1 Z205 1),Z3296,(R u1 Z205 1),(R u1 Z205 1)⟩,Z895,Z1553,Z2427⟩,⟨⟨Z317,Z3434,Z317,Z317⟩,Z1046,(R Z1737 u33 33),Z2642⟩,⟨⟨Z546,Z3632,Z546,Z546⟩,Z1238,(R u104 (R u103 Z2059 103) 104),Z2828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3133,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z740,Z3860,Z740,Z740⟩,Z1431,Z2262⟩,⟨⟨Z244,Z3312,Z244,Z244⟩,Z941,Z1573,Z2484⟩,⟨⟨(R u103 Z344 103),Z3464,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1105,Z1832,(R u49 Z2698 49)⟩,⟨⟨Z581,Z3670,Z581,Z581⟩,(R u89 Z1273 89),(R u41 Z2085 41),Z2957⟩⟩,⟨⟨⟨Z151,(R u94 Z3197 94),Z151,Z151⟩,⟨Z771,Z3878,Z771,Z771⟩,(R u25 Z1464 25),(R Z2300 u46 46)⟩,⟨⟨Z266,Z3331,Z266,Z266⟩,Z980,Z1598,(R u49 Z2529 49)⟩,⟨⟨Z459,Z3522,Z459,Z459⟩,Z1164,Z1891,Z2745⟩,⟨⟨Z613,Z3739,Z613,Z613⟩,(R u89 Z1322 89),(R u105 Z2147 105),Z3005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3067,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z647,Z3799,Z647,Z647⟩,(R u89 Z1383 89),(R u105 Z2212 105)⟩,⟨⟨Z183,Z3254,Z183,Z183⟩,⟨Z819,Z3916,Z819,Z819⟩,(R u94 Z1540 94),Z2392⟩,⟨⟨Z293,Z3399,Z293,Z293⟩,Z1018,(R u94 Z1645 94),(R u113 Z2615 113)⟩,⟨⟨Z517,Z3582,Z517,Z517⟩,Z1199,(R u104 (R u103 Z2005 103) 104),(R Z2810 u39 39)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3104 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z705 94),Z3832,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1412,Z2241⟩,⟨⟨(R u1 Z212 1),Z3300,(R u1 Z212 1),(R u1 Z212 1)⟩,Z901,Z1558,(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z329,Z3441,Z329,Z329⟩,Z1070,Z1773,Z2647⟩,⟨⟨Z556,Z3644,Z556,Z556⟩,Z1242,(R u104 (R u103 Z2063 103) 104),(R u103 Z2832 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3156 u109 109) u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z744,Z3864,Z744,Z744⟩,Z1435,Z2266⟩,⟨⟨Z251,Z3317,Z251,Z251⟩,Z945,Z1583,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z354,Z3491,Z354,Z354⟩,(R (R Z1119 u24 24) u30 30),(R Z1839 u40 40),(R u113 Z2718 113)⟩,⟨⟨(R Z588 u16 16),Z3679,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1290 25),(R u105 Z2101 105),Z2965⟩⟩,⟨⟨⟨Z156,Z3211,Z156,Z156⟩,⟨Z775,Z3884,Z775,Z775⟩,(R u94 (R u89 Z1478 89) 94),Z2369⟩,⟨⟨Z270,Z3339,Z270,Z270⟩,(R Z988 u81 81),Z1602,(R u113 Z2557 113)⟩,⟨⟨Z475,Z3531,Z475,Z475⟩,(R Z1170 u24 24),(R u103 Z1901 103),Z2749⟩,⟨⟨Z617,Z3756,Z617,Z617⟩,(R u25 Z1343 25),Z2169,(R Z3023 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3074 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z667 u73 73) u109 109),Z3818,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,Z1400,Z2229⟩,⟨⟨Z187,Z3261,Z187,Z187⟩,Z823,(R u94 Z1544 94),(R u103 Z2413 103)⟩,⟨⟨Z299,Z3417,Z299,Z299⟩,(R Z1037 u116 116),Z1657,Z2633⟩,⟨⟨Z521,Z3613,Z521,Z521⟩,Z1230,(R u104 (R u103 Z2009 103) 104),Z2817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3109,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z716 94),Z3848,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1417,Z2254⟩,⟨⟨(R u65 Z225 65),Z3304,(R u65 Z225 65),(R u65 Z225 65)⟩,Z921,Z1562,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨(R u103 Z333 103),Z3447,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1078,(R u103 Z1796 103),Z2681⟩,⟨⟨(R Z564 u73 73),Z3653,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1247,(R u104 Z2067 104),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3180 u30 30) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z748 u16 16),Z3869,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1439,Z2270⟩,⟨⟨Z258,Z3321,Z258,Z258⟩,(R Z960 u17 17),Z1587,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3500,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1124,(R Z1844 u40 40),(R u113 Z2725 113)⟩,⟨⟨Z593,Z3703,Z593,Z593⟩,(R u25 Z1297 25),(R u41 Z2120 41),Z2984⟩⟩,⟨⟨⟨Z160,Z3229,Z160,Z160⟩,⟨Z806,Z3897,Z806,Z806⟩,(R u89 Z1486 89),Z2373⟩,⟨⟨Z276,Z3357,Z276,Z276⟩,Z998,(R (R (R Z1628 u24 24) u30 30) u64 64),(R u49 Z2576 49)⟩,⟨⟨(R Z480 u9 9),Z3542,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1175,Z1924,Z2753⟩,⟨⟨Z622,Z3761,Z622,Z622⟩,(R u25 Z1355 25),(R u41 Z2181 41),Z3032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700049 ok700049)
