import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1585320401457348696) (lf 57349) (lf 57349)) (node (lf 12416393365) (lf 140204578791643) (lf 12416393365) (lf 12416393365)) (node (lf 1532085) (lf 3375457) (lf 1532085) (lf 1532085)) (lf 61029271330891)) (node (node (lf 7379454313395251101828) (lf 16175112361) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10671546511) (lf 141304358969585) (lf 10671546511) (lf 10671546511)) (node (lf 101716973658265) (lf 3473789) (lf 101716973658265) (lf 101716973658265)) (lf 14631485652)) (node (node (lf 6346382602072256233604) (lf 69826438291535) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100616656707719) (lf 3293463) (lf 100616656707719) (lf 100616656707719)) (lf 21475344440) (lf 103972048137830297584173128)) (node (node (lf 14027202705) (lf 1117027413064843444) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059301) (lf 3309881) (lf 103915460059301) (lf 103915460059301)) (lf 110514274869385) (lf 123709890977997))) (node (node (node (lf 9463472261) (lf 17248821457) (lf 9463472261) (lf 9463472261)) (node (lf 10404368998033204142090) (lf 141304224768245) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16443220149) (lf 3539301) (lf 16443220149) (lf 16443220149)) (lf 114912858300559)) (node (node (lf 10403029131) (lf 8255283307) (lf 10403029131) (lf 10403029131)) (node (lf 15100747921) (lf 3227907) (lf 15100747921) (lf 15100747921)) (node (lf 12685107355) (lf 1671244) (lf 12685107355) (lf 12685107355)) (lf 14832804037)) (node (node (lf 43432789794827) (lf 140203773485263) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318121824421) (lf 3522845) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 123709622395033)) (node (node (lf 99516071190661) (lf 140204444672183) (lf 99516071190661) (lf 99516071190661)) (node (lf 34637770711055) (lf 3342661) (lf 34637770711055) (lf 34637770711055)) (lf 58829040082955) (lf 9298167940976811344076))) (node (node (node (lf 4764917767) (lf 6778560549) (lf 4764917767) (lf 4764917767)) (node (lf 51129237020685) (lf 69827243663423) (lf 51129237020685) (lf 51129237020685)) (node (lf 93696104730989123407757334) (lf 3506545) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8781650092016033906830)) (node (node (lf 42334217674763) (lf 1126030764498567338) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528894275589) (lf 3383707) (lf 55528894275589) (lf 55528894275589)) (lf 851282596235411612) (lf 7986667591)) (node (node (lf 96217938911371) (lf 24696987758) (lf 96217938911371) (lf 96217938911371)) (node (lf 6789194545579406164104) (lf 3326247) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655336967) (lf 6107521051)) (node (node (lf 47832447000599) (lf 1693419988264583224) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015105904807) (lf 3440973) (lf 105015105904807) (lf 105015105904807)) (lf 1053962173398212746) (lf 52232909873183))) (node (node (node (lf 110510650499207) (lf 2023655) (lf 110510650499207) (lf 110510650499207)) (node (lf 34636696870935) (lf 141304358887615) (lf 34636696870935) (lf 34636696870935)) (node (lf 66524279136297) (lf 3449251) (lf 66524279136297) (lf 66524279136297)) (lf 132505178579089)) (node (node (lf 86321394720907) (lf 68726792233005) (lf 86321394720907) (lf 86321394720907)) (node (lf 1368103) (lf 3375377) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 53332287348809)) (node (node (lf 18253750286) (lf 68727329300533) (lf 18253750286) (lf 18253750286)) (node (lf 129205167055019) (lf 3440943) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173319) (lf 68725987057755)) (node (node (lf 819742003801809030) (lf 69827377979499) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 97318524493969) (lf 3424599) (lf 97318524493969) (lf 97318524493969)) (lf 121510062301387) (lf 123710025097375)))) (node (node (node (node (lf 1106053) (lf 141302345490653) (lf 1106053) (lf 1106053)) (node (lf 14564139161) (lf 1135045110511911098) (lf 14564139161) (lf 14564139161)) (node (lf 3825639461) (lf 3490145) (lf 3825639461) (lf 3825639461)) (lf 52232104501263)) (node (node (lf 1138699) (lf 16712081609) (lf 1138699) (lf 1138699)) (node (lf 14966579343) (lf 141304224751841) (lf 14966579343) (lf 14966579343)) (node (lf 1116994424628641944) (lf 3383707) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7852466261)) (node (node (lf 7527046286980976582788) (lf 110621361578709332567834702) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005338427527) (lf 3490073) (lf 127005338427527) (lf 127005338427527)) (lf 21475344440) (lf 136904298930391)) (node (node (lf 29139004497941) (lf 69827109511255) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936768500368374268044) (lf 3211583) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14564270279) (lf 121510733389981))) (node (node (node (lf 10000375941) (lf 876647) (lf 10000375941) (lf 10000375941)) (node (lf 102815008792731) (lf 139105067049149) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424645268) (lf 3260781) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 131405532717255)) (node (node (lf 11476787339) (lf 7449960523) (lf 11476787339) (lf 11476787339)) (node (lf 123155906789520) (lf 3293443) (lf 123155906789520) (lf 123155906789520)) (node (lf 16845889723) (lf 2031736) (lf 16845889723) (lf 16845889723)) (lf 14295802005)) (node (node (lf 43433863536647) (lf 140203773452463) (lf 43433863536647) (lf 43433863536647)) (node (lf 97318121824393) (lf 3473695) (lf 97318121824393) (lf 97318121824393)) (lf 125907571875973) (lf 9150593986187843240088)) (node (node (lf 117108525670533) (lf 140204310323383) (lf 117108525670533) (lf 117108525670533)) (node (lf 11142112669538808283150) (lf 3342663) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12175328519691929477130) (lf 9298167940976408625308))) (node (node (node (lf 10134560903) (lf 1876133) (lf 10134560903) (lf 10134560903)) (node (lf 1279072873654468620) (lf 69826438225983) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16577405111) (lf 3228021) (lf 16577405111) (lf 16577405111)) (lf 114912858316945)) (node (node (lf 24740957921293) (lf 68726792478797) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517413531813) (lf 3391755) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 14967054551)) (node (node (lf 113810124955783) (lf 16175194289) (lf 113810124955783) (lf 113810124955783)) (node (lf 58827026571307) (lf 3506473) (lf 58827026571307) (lf 58827026571307)) (lf 12027736550504854519879) (lf 14832853195)) (node (node (lf 47832446984199) (lf 1693419988130136120) (lf 47832446984199) (lf 47832446984199)) (node (lf 131403384971407) (lf 3359055) (lf 131403384971407) (lf 131403384971407)) (lf 59928551710733) (lf 69825364418591))) (node (node (node (lf 84122371432581) (lf 16040911047) (lf 84122371432581) (lf 84122371432581)) (node (lf 52231030431771) (lf 140204578824415) (lf 52231030431771) (lf 52231030431771)) (node (lf 8120639541) (lf 3162491) (lf 8120639541) (lf 8120639541)) (lf 132506252353681)) (node (node (lf 112710479093899) (lf 69826572574827) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239321546759) (lf 3490065) (lf 30239321546759) (lf 30239321546759)) (lf 96114251522628260181950494) (lf 48934106505241)) (node (node (lf 97316511015053) (lf 13724918087123332661300) (lf 97316511015053) (lf 97316511015053)) (node (lf 1417261) (lf 3195187) (lf 1417261) (lf 1417261)) (lf 1035945575462789254) (lf 68725718605853)) (node (node (lf 31337759301653) (lf 68727731871803) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030833321) (lf 3211609) (lf 132503030833321) (lf 132503030833321)) (lf 121509793849485) (lf 140202699612319)))) (node (node (node (node (lf 1089541) (lf 15101321433) (lf 1089541) (lf 1089541)) (node (lf 32437673631771) (lf 68727732084829) (lf 32437673631771) (lf 32437673631771)) (node (lf 7852171301) (lf 3195235) (lf 7852171301) (lf 7852171301)) (lf 12322848423038629232654)) (node (node (lf 5033271307) (lf 1117024664420122824) (lf 5033271307) (lf 5033271307)) (node (lf 10671595665) (lf 1157564759124410592) (lf 10671595665) (lf 10671595665)) (node (lf 4228341787) (lf 1179664) (lf 4228341787) (lf 4228341787)) (lf 6241820693)) (node (node (lf 43431850270731) (lf 132507192090831) (lf 43431850270731) (lf 43431850270731)) (node (lf 1384489) (lf 3244315) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 136903762043033)) (node (node (lf 46732801187861) (lf 66528440148023) (lf 46732801187861) (lf 46732801187861)) (node (lf 846771849111306380) (lf 3440961) (lf 846771849111306380) (lf 846771849111306380)) (lf 14564270277) (lf 123709890928797))) (node (node (node (lf 13221666949) (lf 1925351) (lf 13221666949) (lf 13221666949)) (node (lf 120409073901723) (lf 1153060609606975676) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655831) (lf 3244399) (lf 3825655831) (lf 3825655831)) (lf 131405532717199)) (node (node (lf 13624500363) (lf 7181262891) (lf 13624500363) (lf 13624500363)) (node (lf 29140078370853) (lf 3391749) (lf 29140078370853) (lf 29140078370853)) (lf 9224227824150619963546) (lf 6376071255)) (node (node (lf 96216999387275) (lf 9372026984762366017710) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716705222821) (lf 3195173) (lf 101716705222821) (lf 101716705222821)) (lf 1026932878649892996) (lf 6376104027)) (node (node (lf 954862087519273109) (lf 1144050661371723958) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11142328850567594819598) (lf 3457353) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 113813212455051) (lf 53332690034719))) (node (node (node (lf 11208351879) (lf 1892455) (lf 11208351879) (lf 11208351879)) (node (lf 12684861589) (lf 14093884496544365527102) (lf 12684861589) (lf 12684861589)) (node (lf 12282290327) (lf 3162487) (lf 12282290327) (lf 12282290327)) (lf 132506252353743)) (node (node (lf 42333143932933) (lf 62129722662989) (lf 42333143932933) (lf 42333143932933)) (node (lf 125906229469349) (lf 3195149) (lf 125906229469349) (lf 125906229469349)) (lf 4228309039) (lf 14967038151)) (node (node (lf 7600770206283894702214) (lf 1153054011731607728) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 58827831894059) (lf 3309867) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 16846151899)) (node (node (lf 100615985504407) (lf 16712130777) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 3162451) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 59929625468941) (lf 105785658223678075989245982))) (node (node (node (lf 110511187370117) (lf 16712081639) (lf 110511187370117) (lf 110511187370117)) (node (lf 52231030431759) (lf 9445881521099734106302) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825541145) (lf 3244411) (lf 3825541145) (lf 3825541145)) (lf 8855446076609772716176)) (node (node (lf 112709673787525) (lf 62129856897103) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540203047) (lf 3227925) (lf 56628540203047) (lf 56628540203047)) (lf 105015642808479) (lf 53332287332377)) (node (node (lf 11879456911) (lf 139104933028021) (lf 11879456911) (lf 11879456911)) (node (lf 59926403915789) (lf 3326259) (lf 59926403915789) (lf 59926403915789)) (lf 1477229061188665412) (lf 68725987057741)) (node (node (lf 1261038683667218452) (lf 13946297033705294348346) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1080961229026328744) (lf 3490139) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 990906280989769924) (lf 140202699514015)))) (node (node (node (node (lf 2483200005) (lf 15101305041) (lf 2483200005) (lf 2483200005)) (node (lf 50031738724379) (lf 1711436586065756252) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622741) (lf 3342691) (lf 12416622741) (lf 12416622741)) (lf 100949364644899552838074382)) (node (node (lf 5033385995) (lf 1117024664419893416) (lf 5033385995) (lf 5033385995)) (node (lf 15100797073) (lf 3162371) (lf 15100797073) (lf 15100797073)) (node (lf 8254873627) (lf 1376296) (lf 8254873627) (lf 8254873627)) (lf 102762974726248130400518164)) (node (node (lf 25840603766799) (lf 132507192058031) (lf 25840603766799) (lf 25840603766799)) (node (lf 162730472685604) (lf 3375389) (lf 162730472685604) (lf 162730472685604)) (lf 55531042021381) (lf 136903762026697)) (node (node (lf 10182981059645553156100) (lf 13798705064517816729654) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 25841409253391) (lf 3547567) (lf 25841409253391) (lf 25841409253391)) (lf 1663051) (lf 139103053717709))) (node (node (node (lf 1543626759) (lf 7315693637) (lf 1543626759) (lf 1543626759)) (node (lf 1286173) (lf 1153060609204125884) (lf 1286173) (lf 1286173)) (node (lf 7986470967) (lf 3408241) (lf 7986470967) (lf 7986470967)) (lf 8191291231262545068174)) (node (node (lf 24740152582155) (lf 16040943787) (lf 24740152582155) (lf 24740152582155)) (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 103915996946589) (lf 52232775720983)) (node (node (lf 113809185431687) (lf 202317723713644) (lf 113809185431687) (lf 113809185431687)) (node (lf 11342749833) (lf 3326245) (lf 11342749833) (lf 11342749833)) (lf 47834058006599) (lf 6376087627)) (node (node (lf 17044108140551) (lf 66528440393817) (lf 17044108140551) (lf 17044108140551)) (node (lf 97318524510351) (lf 3260747) (lf 97318524510351) (lf 97318524510351)) (lf 129207314800843) (lf 69825498701903))) (node (node (node (lf 13356032135) (lf 7986798663) (lf 13356032135) (lf 13356032135)) (node (lf 14832607389) (lf 141304358985951) (lf 14832607389) (lf 14832607389)) (node (lf 3825655849) (lf 3309943) (lf 3825655849) (lf 3825655849)) (lf 132505178579145)) (node (node (lf 81000833945388945089052676) (lf 62129722466349) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 3326221) (lf 125905692565637) (lf 125905692565637)) (lf 8523341871) (lf 14430036119)) (node (node (lf 149534722342924) (lf 68727597867061) (lf 149534722342924) (lf 149534722342924)) (node (lf 96218878664843) (lf 3506477) (lf 96218878664843) (lf 96218878664843)) (lf 118210990497927) (lf 16846119067)) (node (node (lf 118209782161559) (lf 17249018073) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959233624260750) (lf 3293523) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12249124504285601153036) (lf 123710025162959))) (node (node (node (lf 110512261177481) (lf 16711999657) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551960982613777399822) (lf 9408965512754617893054) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94300641405253634983526424) (lf 3375485) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 185823505596500)) (node (node (lf 95118293049477) (lf 62129856700463) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 3162391) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 860289795624386718) (lf 66526963769417)) (node (node (lf 14026940557) (lf 139104664330421) (lf 14026940557) (lf 14026940557)) (node (lf 11068532857727317475340) (lf 3359031) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 180325813133382) (lf 68725718556701)) (node (node (lf 1261056277933662228) (lf 140204713140411) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 483381) (lf 3211615) (lf 483381) (lf 483381)) (lf 990904631520952460) (lf 1843297))))) (node (node (node (node (node (lf 90117) (lf 193520556818524) (lf 90117) (lf 90117)) (node (lf 14563877013) (lf 140204578791611) (lf 14563877013) (lf 14563877013)) (node (lf 1532087) (lf 3408225) (lf 1532087) (lf 1532087)) (lf 52232104534031)) (node (node (lf 7379454317793297612932) (lf 16711983305) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819095703) (lf 141304358969569) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280873) (lf 3506557) (lf 136901614280873) (lf 136901614280873)) (lf 1744981)) (node (node (lf 7526974222789667537028) (lf 69826438291503) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127004935774343) (lf 3326231) (lf 127004935774343) (lf 127004935774343)) (lf 21475344440) (lf 103972048137830297584173080)) (node (node (lf 7674638247921714299016) (lf 1135041811574325428) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915460059277) (lf 3359035) (lf 103915460059277) (lf 103915460059277)) (lf 119311039013063) (lf 139103322218715))) (node (node (node (lf 10000343173) (lf 9445746397716005191888) (lf 10000343173) (lf 10000343173)) (node (lf 10404369013426366930954) (lf 141304224768189) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12148056213) (lf 3391851) (lf 12148056213) (lf 12148056213)) (lf 131405666967751)) (node (node (lf 11476770955) (lf 7315742795) (lf 11476770955) (lf 11476770955)) (node (lf 86871888822416) (lf 3252619) (lf 86871888822416) (lf 86871888822416)) (node (lf 16845873339) (lf 1687630) (lf 16845873339) (lf 16845873339)) (lf 16443482325)) (node (node (lf 43433863536651) (lf 140203773485231) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716168335525) (lf 3359007) (lf 101716168335525) (lf 101716168335525)) (lf 125907840344261) (lf 136904298930329)) (node (node (lf 117108257235077) (lf 136905775440087) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585063) (lf 3211591) (lf 61027123585063) (lf 61027123585063)) (lf 58829174300683) (lf 8265136760400524181660))) (node (node (node (lf 4765048839) (lf 13134604257418382180388) (lf 4765048839) (lf 4765048839)) (node (lf 1279038238836817932) (lf 69827243532351) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819308727) (lf 3539313) (lf 12819308727) (lf 12819308727)) (lf 114912858317001)) (node (node (lf 15944059559941) (lf 68727060930667) (lf 15944059559941) (lf 15944059559941)) (node (lf 10773348923201055662084) (lf 3457287) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1135011022429913244) (lf 5839052823)) (node (node (lf 113810124955787) (lf 24696987756) (lf 113810124955787) (lf 113810124955787)) (node (lf 1400875) (lf 3408169) (lf 1400875) (lf 1400875)) (lf 56629748359175) (lf 8255135771)) (node (node (lf 30238650327047) (lf 13872496543863466033208) (lf 30238650327047) (lf 30238650327047)) (node (lf 96218744414351) (lf 3457357) (lf 96218744414351) (lf 96218744414351)) (lf 1679437) (lf 69825364451359))) (node (node (node (lf 92919001325703) (lf 1892551) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882915351) (lf 141304358756543) (lf 52228882915351) (lf 52228882915351)) (node (lf 66524279136281) (lf 3473785) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353737)) (node (node (lf 95117487743115) (lf 110016382146554406048989228) (lf 95117487743115) (lf 95117487743115)) (node (lf 30239724216359) (lf 3408145) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 66526963769431)) (node (node (lf 18253750284) (lf 68727329169461) (lf 18253750284) (lf 18253750284)) (node (lf 129204361715851) (lf 3506479) (lf 129204361715851) (lf 129204361715851)) (lf 127008023044231) (lf 53332555816989)) (node (node (lf 963870386419859607) (lf 69827377979483) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132503030849705) (lf 3490135) (lf 132503030849705) (lf 132503030849705)) (lf 114912724082829) (lf 140202833862815)))) (node (node (node (node (lf 1138821) (lf 15101321437) (lf 1138821) (lf 1138821)) (node (lf 7969822186296669536392) (lf 1144052309766652090) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639445) (lf 3514795) (lf 3825639445) (lf 3825639445)) (lf 61028197523471)) (node (node (lf 1006739467) (lf 16712081577) (lf 1006739467) (lf 1006739467)) (node (lf 14966841503) (lf 141304224686305) (lf 14966841503) (lf 14966841503)) (node (lf 1116994424494424216) (lf 3473791) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5973385237)) (node (node (lf 1171471) (lf 110621361578709332567834670) (lf 1171471) (lf 1171471)) (node (lf 1035927981531660455) (lf 3522841) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 2621496) (lf 123709622509721)) (node (node (lf 46731190542357) (lf 69827109511223) (lf 46731190542357) (lf 46731190542357)) (node (lf 846773498580123812) (lf 3350935) (lf 846773498580123812) (lf 846773498580123812)) (lf 13490512009) (lf 139103053766813))) (node (node (node (lf 11074117765) (lf 194620672491620) (lf 11074117765) (lf 11074117765)) (node (lf 120407194837147) (lf 141304224522429) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 3342701) (lf 1499191) (lf 1499191)) (lf 113813078204559)) (node (node (lf 13624270987) (lf 7449960491) (lf 13624270987) (lf 13624270987)) (node (lf 123155906756752) (lf 3318163) (lf 123155906756752) (lf 123155906756752)) (node (lf 12550758555) (lf 2064508) (lf 12550758555) (lf 12550758555)) (lf 16443416725)) (node (node (lf 43433863667727) (lf 131407143362735) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653543) (lf 3490079) (lf 11879653543) (lf 11879653543)) (lf 125908377247941) (lf 9150562459341049888920)) (node (node (lf 117110136348821) (lf 140204310192311) (lf 117110136348821) (lf 117110136348821)) (node (lf 11142328850567594852390) (lf 3375433) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12175328519692063694858) (lf 1826911))) (node (node (node (lf 11208302727) (lf 16443547845) (lf 11208302727) (lf 11208302727)) (node (lf 1279072873654419468) (lf 14093884496544902529118) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819292327) (lf 3277173) (lf 12819292327) (lf 12819292327)) (lf 123709085573321)) (node (node (lf 42333143965709) (lf 68726792478765) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119098552453) (lf 3457291) (lf 95119098552453) (lf 95119098552453)) (lf 4228341807) (lf 14564384967)) (node (node (lf 113811198697607) (lf 17248952529) (lf 113811198697607) (lf 113811198697607)) (node (lf 32438613270539) (lf 3522857) (lf 32438613270539) (lf 32438613270539)) (lf 12027736546106405347334) (lf 16846135515)) (node (node (lf 10256777044238889312262) (lf 16712130805) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015105872015) (lf 3457359) (lf 105015105872015) (lf 105015105872015)) (lf 59929625468997) (lf 69825364353055))) (node (node (node (lf 92918464454789) (lf 16577781959) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696838159) (lf 140204578693311) (lf 34636696838159) (lf 34636696838159)) (node (lf 31339638497305) (lf 3187075) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609906966728)) (node (node (lf 112711552835723) (lf 62129856929871) (lf 112711552835723) (lf 112711552835723)) (node (lf 56628540153895) (lf 3522833) (lf 56628540153895) (lf 56628540153895)) (lf 105015911243935) (lf 66526426882073)) (node (node (lf 114908697059469) (lf 13724936101521842143284) (lf 114908697059469) (lf 114908697059469)) (node (lf 24741897609229) (lf 3227955) (lf 24741897609229) (lf 24741897609229)) (lf 1035945575865442438) (lf 53332555767885)) (node (node (lf 48929945346069) (lf 69827243630683) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030833297) (lf 3227993) (lf 132503030833297) (lf 132503030833297)) (lf 114912724033677) (lf 140202699579599)))) (node (node (node (node (lf 1409392645) (lf 15101321425) (lf 1409392645) (lf 1409392645)) (node (lf 50029859676187) (lf 68727732019293) (lf 50029859676187) (lf 50029859676187)) (node (lf 7852171285) (lf 3228003) (lf 7852171285) (lf 7852171285)) (lf 12322920480632667160590)) (node (node (lf 1812062219) (lf 1117024664420122792) (lf 1812062219) (lf 1812062219)) (node (lf 15100797085) (lf 1157564759124345056) (lf 15100797085) (lf 15100797085)) (node (lf 8254906427) (lf 1245208) (lf 8254906427) (lf 8254906427)) (lf 7852433477)) (node (node (lf 17043571204103) (lf 132507192090799) (lf 17043571204103) (lf 17043571204103)) (node (lf 31338833174565) (lf 3277083) (lf 31338833174565) (lf 31338833174565)) (lf 42336097181701) (lf 123709622493385)) (node (node (lf 10182836931263069331460) (lf 69826975162455) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846773498580074636) (lf 3473729) (lf 846773498580074636) (lf 846773498580074636)) (lf 13490495625) (lf 139103322218701))) (node (node (node (lf 13221798021) (lf 15705358564) (lf 13221798021) (lf 13221798021)) (node (lf 981871590655615114) (lf 9445872513900345000124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 7986421815) (lf 3260783) (lf 7986421815) (lf 7986421815)) (lf 131406606491847)) (node (node (lf 7453250302387237781643) (lf 109412288176133265261412394) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741763391493) (lf 3416479) (lf 24741763391493) (lf 24741763391493)) (lf 103916399599773) (lf 5973401671)) (node (node (lf 113809185431691) (lf 8855513644349823500462) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318121808009) (lf 3227941) (lf 97318121808009) (lf 97318121808009)) (lf 1026937276696404100) (lf 6241869899)) (node (node (lf 954862087250813060) (lf 1117028512710705334) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 91277957943849737030778894) (lf 3490121) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 129207314784459) (lf 53332690001999))) (node (node (node (lf 13355835527) (lf 7986864231) (lf 13355835527) (lf 13355835527)) (node (lf 14832345237) (lf 14093884494345342271550) (lf 14832345237) (lf 14832345237)) (node (lf 16577388711) (lf 3211639) (lf 16577388711) (lf 16577388711)) (lf 123709085573265)) (node (node (lf 42334217674757) (lf 62129722662957) (lf 42334217674757) (lf 42334217674757)) (node (lf 125905424130181) (lf 3244301) (lf 125905424130181) (lf 125905424130181)) (lf 4228309023) (lf 16577716439)) (node (node (lf 7600842271574581174410) (lf 2007157) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 10994736881380184383498) (lf 3326251) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 127007486189767) (lf 14967070875)) (node (node (lf 118208171548823) (lf 17249018101) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781442908838841073806) (lf 3195219) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12249124504285601153092) (lf 123710025195727))) (node (node (node (lf 110512261111941) (lf 16175128777) (lf 110512261111941) (lf 110512261111941)) (node (lf 10551816850382935736334) (lf 9445881521099733975230) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8120639529) (lf 3277179) (lf 8120639529) (lf 8120639529)) (lf 712789)) (node (node (lf 95118293082253) (lf 62129856897071) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628003266567) (lf 3277077) (lf 56628003266567) (lf 56628003266567)) (lf 140200551833775) (lf 66526426865737)) (node (node (lf 14026940559) (lf 136905641074869) (lf 14026940559) (lf 14026940559)) (node (lf 1351104630041640972) (lf 3391797) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1477229061188665412) (lf 53332555702301)) (node (node (lf 1261056275853262868) (lf 13946306040904549089338) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1080961229026295952) (lf 3178845) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8117504253868195217548) (lf 8265145767599913156766)))) (node (node (node (node (lf 4630683653) (lf 17248821469) (lf 4630683653) (lf 4630683653)) (node (lf 50029859659787) (lf 1711436586065690716) (lf 50029859659787) (lf 50029859659787)) (node (lf 16443187381) (lf 3391845) (lf 16443187381) (lf 16443187381)) (lf 114912858300615)) (node (node (lf 5033517067) (lf 1117024664285675688) (lf 5033517067) (lf 5033517067)) (node (lf 10537345169) (lf 3187075) (lf 10537345169) (lf 10537345169)) (node (lf 11585104751532957843482) (lf 1409068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 14832836821)) (node (node (lf 43432789811215) (lf 140203907735759) (lf 43432789811215) (lf 43432789811215)) (node (lf 1333096278779019300) (lf 3391773) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 11953940565911115726917) (lf 119311307448473)) (node (node (lf 86321931657349) (lf 13798732086115580952630) (lf 86321931657349) (lf 86321931657349)) (node (lf 61026049810471) (lf 3178821) (lf 61026049810471) (lf 61026049810471)) (lf 50033081294923) (lf 121510330736797))) (node (node (node (lf 2617368583) (lf 7315693605) (lf 2617368583) (lf 2617368583)) (node (lf 15944730714125) (lf 2089087) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691307031) (lf 3441009) (lf 3691307031) (lf 3691307031)) (lf 8781587041621250719886)) (node (node (lf 42332338626571) (lf 16846250187) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528088969221) (lf 3514795) (lf 55528088969221) (lf 55528088969221)) (lf 139100905971885) (lf 6376054855)) (node (node (lf 96217938927759) (lf 202317723713644) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416589993) (lf 3211559) (lf 12416589993) (lf 12416589993)) (lf 56630151028807) (lf 8255168603)) (node (node (lf 30238650343447) (lf 66528440164409) (lf 30238650343447) (lf 30238650343447)) (node (lf 131403519221931) (lf 3293515) (lf 131403519221931) (lf 131403519221931)) (lf 129206509461643) (lf 53332689936415))) (node (node (node (lf 7305658333200028598407) (lf 7986798631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8117414155484147122316) (lf 141304358985919) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825655833) (lf 3342711) (lf 3825655833) (lf 3825655833)) (lf 114912724066449)) (node (node (lf 81000834017446539126980612) (lf 68726792429645) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1026915284316102788) (lf 3211535) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8523341855) (lf 16577650839)) (node (node (lf 149534722342924) (lf 66528306045013) (lf 149534722342924) (lf 149534722342924)) (node (lf 129204361732267) (lf 3522861) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520135) (lf 9224371956933029609626)) (node (node (lf 100615985488007) (lf 17249018041) (lf 100615985488007) (lf 100615985488007)) (node (lf 97318524526761) (lf 3342675) (lf 97318524526761) (lf 97318524526761)) (lf 100344827939107644646129676) (lf 140202833862871))) (node (node (node (lf 110512261243017) (lf 15503794345) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551960982613777367054) (lf 141304359002361) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107875993) (lf 3391869) (lf 101717107875993) (lf 101717107875993)) (lf 1761493)) (node (node (lf 112710479093893) (lf 69826438324303) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617059377319) (lf 3211543) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196298398) (lf 53332287234073)) (node (node (lf 11879456905) (lf 134705544077493) (lf 11879456905) (lf 11879456905)) (node (lf 1351139264859242508) (lf 3424567) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 180325813133380) (lf 68725718491165)) (node (node (lf 10268893333) (lf 139105067163867) (lf 10268893333) (lf 10268893333)) (node (lf 483383) (lf 3244383) (lf 483383) (lf 483383)) (lf 990906280989720716) (lf 53332690051161))))) (node (node (node (node (node (lf 90119) (lf 193520556818520) (lf 90119) (lf 90119)) (node (lf 12416393353) (lf 140204578660539) (lf 12416393353) (lf 12416393353)) (node (lf 12483739828) (lf 3440993) (lf 12483739828) (lf 12483739828)) (lf 61028197556239)) (node (node (lf 7379454317793767399558) (lf 16711983273) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 14966579351) (lf 141304358904033) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 3539325) (lf 136901614280857) (lf 136901614280857)) (lf 6241853525)) (node (node (lf 7527046286980976582794) (lf 61029808201775) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617059360903) (lf 3424537) (lf 100617059360903) (lf 100617059360903)) (lf 21475344440) (lf 103972048106303450790821912)) (node (node (lf 1220629) (lf 2023543) (lf 1220629) (lf 1220629)) (node (lf 103915728511117) (lf 3391803) (lf 103915728511117) (lf 103915728511117)) (lf 14027399367) (lf 123709890977949))) (node (node (node (lf 11074084997) (lf 843877) (lf 11074084997) (lf 11074084997)) (node (lf 10404369013426501148682) (lf 139105067245789) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16443154597) (lf 3178861) (lf 16443154597) (lf 16443154597)) (lf 122609573945487)) (node (node (lf 13624254603) (lf 7315742763) (lf 13624254603) (lf 13624254603)) (node (lf 1008893188419813520) (lf 3260675) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12819325099) (lf 1835104) (lf 12819325099) (lf 12819325099)) (lf 14832803989)) (node (node (lf 25840603750407) (lf 131407411798191) (lf 25840603750407) (lf 25840603750407)) (node (lf 92919941079177) (lf 3408159) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342661) (lf 136903761928345)) (node (node (lf 117110136316053) (lf 136905775308983) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026049777679) (lf 3260743) (lf 61026049777679) (lf 61026049777679)) (lf 12175256455500821782538) (lf 9298167940976811344028))) (node (node (node (lf 9666409167489918418951) (lf 2007269) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 10478164980977407000588) (lf 69826975227999) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416639143) (lf 3178869) (lf 12416639143) (lf 12416639143)) (lf 123709085573325)) (node (node (lf 24740152582149) (lf 62129722712141) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348927599102173188) (lf 3490055) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1135011022429847708) (lf 7986667543)) (node (node (lf 113811198697611) (lf 17248952559) (lf 113811198697611) (lf 113811198697611)) (node (lf 32438747504683) (lf 3424553) (lf 32438747504683) (lf 32438747504683)) (lf 56630687948871) (lf 104576584825608357357895706)) (node (node (lf 47830836371463) (lf 13872496543863466033208) (lf 47830836371463) (lf 47830836371463)) (node (lf 131403384971431) (lf 3490125) (lf 131403384971431) (lf 131403384971431)) (lf 42336231399437) (lf 69825364418639))) (node (node (node (lf 110511187370119) (lf 1892519) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696870927) (lf 140204578889951) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825639465) (lf 3506553) (lf 3825639465) (lf 3825639465)) (lf 123709085524113)) (node (node (lf 112709673787531) (lf 110016824868412175078228012) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841275035655) (lf 3440913) (lf 25841275035655) (lf 25841275035655)) (lf 69823216672799) (lf 53332287348761)) (node (node (lf 79724190736521) (lf 13724936103172250566708) (lf 79724190736521) (lf 79724190736521)) (node (lf 1053944578930204810) (lf 3522863) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1035945575865450695) (lf 68725718605901)) (node (node (lf 963870386419851398) (lf 69827377979451) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132503030849681) (lf 3539287) (lf 132503030849681) (lf 132503030849681)) (lf 121509793849541) (lf 140202699612367)))) (node (node (node (node (lf 1138823) (lf 123710025179345) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 2072701) (lf 1269787) (lf 1269787)) (node (lf 7852204085) (lf 3539297) (lf 7852204085) (lf 7852204085)) (lf 61029271330831)) (node (node (lf 1812045835) (lf 16174882985) (lf 1812045835) (lf 1812045835)) (node (lf 8191210140077751713934) (lf 141303956250849) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 3506559) (lf 1531963) (lf 1531963)) (lf 6241820741)) (node (node (lf 17043571204107) (lf 110621361574202983892762670) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981128999046) (lf 3162395) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1613893) (lf 136903762043081)) (node (node (lf 46732801155093) (lf 66528440279127) (lf 46732801155093) (lf 46732801155093)) (node (lf 792728653582860428) (lf 3375425) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311039013061) (lf 123709890928845))) (node (node (node (lf 13221601413) (lf 1892581) (lf 13221601413) (lf 13221601413)) (node (lf 102814874558603) (lf 139104664395965) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228325431) (lf 3162479) (lf 4228325431) (lf 4228325431)) (lf 131406606491851)) (node (node (lf 11476885643) (lf 8255266891) (lf 11476885643) (lf 11476885643)) (node (lf 123155772539024) (lf 3326211) (lf 123155772539024) (lf 123155772539024)) (node (lf 16845856939) (lf 2080894) (lf 16845856939) (lf 16845856939)) (lf 9003002018649834291348)) (node (node (lf 81605370723245044522893318) (lf 140203773255855) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416524455) (lf 3522847) (lf 12416524455) (lf 12416524455)) (lf 117111747289221) (lf 9150593986187843141784)) (node (node (lf 810733705035423876) (lf 135805189939383) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11142328842320922066958) (lf 3408201) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 120410416455883) (lf 53332690034767))) (node (node (node (lf 13355786375) (lf 16443547813) (lf 13355786375) (lf 13355786375)) (node (lf 10537361549) (lf 14093884496544902529086) (lf 10537361549) (lf 10537361549)) (node (lf 12819292311) (lf 3309941) (lf 12819292311) (lf 12819292311)) (lf 132505178595529)) (node (node (lf 42334217707533) (lf 59930564993069) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905692598437) (lf 3490059) (lf 125905692598437) (lf 125905692598437)) (lf 4228341791) (lf 16577667287)) (node (node (lf 113811198828687) (lf 17248952497) (lf 113811198828687) (lf 113811198828687)) (node (lf 58827831877675) (lf 3244331) (lf 58827831877675) (lf 58827831877675)) (lf 12027736550504451858438) (lf 14832853147)) (node (node (lf 10256777044239291965446) (lf 136905775554777) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 131403384938639) (lf 3490127) (lf 131403384938639) (lf 131403384938639)) (lf 51132458639373) (lf 105785658228184424664186958))) (node (node (node (lf 110510650499205) (lf 16577781927) (lf 110510650499205) (lf 110510650499205)) (node (lf 52228882882575) (lf 140204310257855) (lf 52228882882575) (lf 52228882882575)) (node (lf 66524279119913) (lf 3195259) (lf 66524279119913) (lf 66524279119913)) (lf 8265082710607389065360)) (node (node (lf 86321394720901) (lf 62129856929839) (lf 86321394720901) (lf 86321394720901)) (node (lf 56627600613383) (lf 3178773) (lf 56627600613383) (lf 56627600613383)) (lf 140200551866543) (lf 53332287332425)) (node (node (lf 9731956873) (lf 139104933028069) (lf 9731956873) (lf 9731956873)) (node (lf 59926403964965) (lf 3277107) (lf 59926403964965) (lf 59926403964965)) (lf 1646665) (lf 68725987057749)) (node (node (lf 48932092846103) (lf 69827243499579) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030800529) (lf 3359067) (lf 132503030800529) (lf 132503030800529)) (lf 121510062301325) (lf 122609976598687)))) (node (node (node (node (lf 2483134469) (lf 17248821471) (lf 2483134469) (lf 2483134469)) (node (lf 32437539397643) (lf 68727329366109) (lf 32437539397643) (lf 32437539397643)) (node (lf 11363716797751741415444) (lf 3260771) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 12322920488879339945998)) (node (node (lf 2885804043) (lf 1080990369708572840) (lf 2885804043) (lf 2885804043)) (node (lf 10671562897) (lf 1157564758855909600) (lf 10671562897) (lf 10671562897)) (node (lf 3959775259) (lf 1277980) (lf 3959775259) (lf 3959775259)) (lf 5704818709)) (node (node (lf 25839664226311) (lf 140203907735783) (lf 25839664226311) (lf 25839664226311)) (node (lf 1333096278779019300) (lf 3293467) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 46734143692805) (lf 136904298930389)) (node (node (lf 10182981046451145187332) (lf 65427854778423) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1433647) (lf 3506497) (lf 1433647) (lf 1433647)) (lf 14027399305) (lf 123709890863261))) (node (node (node (lf 7231862348606289805445) (lf 1876069) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 981886983818403978) (lf 1153060609606779068) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309031) (lf 3285391) (lf 4228309031) (lf 4228309031)) (lf 131406606491791)) (node (node (lf 1155085) (lf 16846282987) (lf 1155085) (lf 1155085)) (node (lf 55528357437477) (lf 3424517) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 7986683991)) (node (node (lf 87420906365063) (lf 9372022478413690945710) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879653541) (lf 3260709) (lf 11879653541) (lf 11879653541)) (lf 1026937276964839556) (lf 8255152219)) (node (node (lf 954862087519248516) (lf 1144050110474928310) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318524510375) (lf 3539273) (lf 97318524510375) (lf 97318524510375)) (lf 120410282221707) (lf 69825498701911))) (node (node (node (lf 11208417415) (lf 7449927751) (lf 11208417415) (lf 11208417415)) (node (lf 12684861581) (lf 141304358985975) (lf 12684861581) (lf 12684861581)) (node (lf 9076653869361651826838) (lf 3252619) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132505178595473)) (node (node (lf 42334217805837) (lf 68727060930637) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413499013) (lf 3260685) (lf 99517413499013) (lf 99517413499013)) (lf 8523341879) (lf 14967038103)) (node (node (lf 7600842271574514024582) (lf 68727597867109) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10994736881380318601226) (lf 3391789) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 113812943986823) (lf 16846119115)) (node (node (lf 100615582834823) (lf 16712114393) (lf 100615582834823) (lf 100615582834823)) (node (lf 8781505959783715651726) (lf 3227987) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12249052438445024641036) (lf 140202833862875))) (node (node (node (lf 92919001391241) (lf 16175128745) (lf 92919001391241) (lf 92919001391241)) (node (lf 10551960965571011592206) (lf 9445881521099197104318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8120639513) (lf 3309947) (lf 8120639513) (lf 8120639513)) (lf 745557)) (node (node (lf 112710479126669) (lf 69826572574799) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540137479) (lf 3293461) (lf 56628540137479) (lf 56628540137479)) (lf 140200551833759) (lf 48933972287513)) (node (node (lf 9731940489) (lf 139104664461525) (lf 9731940489) (lf 9731940489)) (node (lf 1351139264859291684) (lf 3424565) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 180324806475844) (lf 68725987057693)) (node (node (lf 10330573028832560988180) (lf 140204713140459) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1080961228892078224) (lf 3244381) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 936861435992506508) (lf 9371954918371161194654)))) (node (node (node (node (lf 4630814725) (lf 15101272273) (lf 4630814725) (lf 4630814725)) (node (lf 50031738740763) (lf 14020088513050675347548) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058213) (lf 3424613) (lf 12685058213) (lf 12685058213)) (lf 122609573945547)) (node (node (lf 80396297311661228071944203) (lf 1925227) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15100780697) (lf 3195139) (lf 15100780697) (lf 15100780697)) (node (lf 12819341499) (lf 1425454) (lf 12819341499) (lf 12819341499)) (lf 14564368581)) (node (node (lf 43433863553039) (lf 140203907735727) (lf 43433863553039) (lf 43433863553039)) (node (lf 162731479343142) (lf 3473693) (lf 162731479343142) (lf 162731479343142)) (lf 11953940565910847266820) (lf 136903762026649)) (node (node (lf 99516339658901) (lf 140204444672231) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585067) (lf 3260741) (lf 61027123585067) (lf 61027123585067)) (lf 58829174317131) (lf 139103053717661))) (node (node (node (lf 4764852231) (lf 7852564549) (lf 4764852231) (lf 4764852231)) (node (lf 51129237069845) (lf 69827243728991) (lf 51129237069845) (lf 51129237069845)) (node (lf 7986405415) (lf 3457393) (lf 7986405415) (lf 7986405415)) (lf 8781650092566125297806)) (node (node (lf 24740957888523) (lf 16846250155) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528894341157) (lf 3547567) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 7986733143)) (node (node (lf 113810124972175) (lf 202317723713644) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879653513) (lf 3260711) (lf 11879653513) (lf 11879653513)) (lf 43435608825863) (lf 6376087579)) (node (node (lf 47830836387863) (lf 66528305946681) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524477583) (lf 3342667) (lf 97318524477583) (lf 97318524477583)) (lf 981897982156300426) (lf 69825498701855))) (node (node (node (lf 84122371432583) (lf 6912794663) (lf 84122371432583) (lf 84122371432583)) (node (lf 1302559) (lf 141304358953199) (lf 1302559) (lf 1302559)) (node (lf 8120639543) (lf 3408249) (lf 8120639543) (lf 8120639543)) (lf 132506252353741)) (node (node (lf 81000834017453136196747268) (lf 68726792429613) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026919682362613892) (lf 3244303) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 34638576082975) (lf 9076798002144061472918)) (node (node (lf 149534722342924) (lf 66528305913909) (lf 149534722342924) (lf 149534722342924)) (node (lf 129205167038635) (lf 3359023) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 1810525)) (node (node (lf 118208171532423) (lf 9445854497302812229816) (lf 118208171532423) (lf 118208171532423)) (node (lf 97318524526737) (lf 3391829) (lf 97318524526737) (lf 97318524526737)) (lf 12249124504285601103884) (lf 123710025162911))) (node (node (node (lf 6198790635083801870468) (lf 16712081637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10671579287) (lf 141304359002353) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297257) (lf 3416479) (lf 136901614297257) (lf 136901614297257)) (lf 1794261)) (node (node (lf 112711552835717) (lf 69826438324271) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218610196615) (lf 3227927) (lf 96218610196615) (lf 96218610196615)) (lf 1144019321196232862) (lf 66526963769369)) (node (node (lf 14026940553) (lf 1135043461982748884) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 3178809) (lf 97318390292645) (lf 97318390292645)) (lf 114912455614661) (lf 105181121531399715726983244)) (node (node (lf 10268893321) (lf 139105067163835) (lf 10268893321) (lf 10268893321)) (node (lf 168229171806260) (lf 3293535) (lf 168229171806260) (lf 168229171806260)) (lf 1695823) (lf 1585320401457348696))))) (node (node (node (node (node (lf 141837671120900) (lf 193520556802136) (lf 141837671120900) (lf 141837671120900)) (node (lf 14563877001) (lf 1144052860663316666) (lf 14563877001) (lf 14563877001)) (node (lf 1482805) (lf 3473761) (lf 1482805) (lf 1482805)) (lf 61029271330887)) (node (node (lf 7379454317793767399556) (lf 15369576617) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819095695) (lf 141304224751857) (lf 12819095695) (lf 12819095695)) (node (lf 136901614182553) (lf 3359103) (lf 136901614182553) (lf 136901614182553)) (lf 5973385285)) (node (node (lf 7527046286980775231620) (lf 69826438094895) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875364007) (lf 3473689) (lf 127005875364007) (lf 127005875364007)) (lf 2621502) (lf 123709622509769)) (node (node (lf 15944596496389) (lf 69827109511271) (lf 15944596496389) (lf 15944596496389)) (node (lf 103915460010125) (lf 3506491) (lf 103915460010125) (lf 103915460010125)) (lf 114912455614601) (lf 139103053766861))) (node (node (node (lf 13221568645) (lf 876645) (lf 13221568645) (lf 13221568645)) (node (lf 87421711769739) (lf 139105067245757) (lf 87421711769739) (lf 87421711769739)) (node (lf 16443154581) (lf 3244397) (lf 16443154581) (lf 16443154581)) (lf 122609439695047)) (node (node (lf 10403045515) (lf 8255299691) (lf 10403045515) (lf 10403045515)) (node (lf 123155906789528) (lf 3285391) (lf 123155906789528) (lf 123155906789528)) (node (lf 12819325083) (lf 1966192) (lf 12819325083) (lf 12819325083)) (lf 16443416773)) (node (node (lf 43432789794823) (lf 140203773452495) (lf 43432789794823) (lf 43432789794823)) (node (lf 11342766245) (lf 3440927) (lf 11342766245) (lf 11342766245)) (lf 125908377215173) (lf 9150593986187843240136)) (node (node (lf 99516339626117) (lf 140204310323415) (lf 99516339626117) (lf 99516339626117)) (node (lf 61027123585039) (lf 3293511) (lf 61027123585039) (lf 61027123585039)) (lf 12175328513094859710474) (lf 9298167940976811278492))) (node (node (node (lf 9597689991) (lf 1876165) (lf 9597689991) (lf 9597689991)) (node (lf 1279072873654468628) (lf 69826975227967) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12416639127) (lf 3195253) (lf 12416639127) (lf 12416639127)) (lf 132505178595533)) (node (node (lf 42332338626565) (lf 62129722712109) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773348927599370608644) (lf 3358987) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1135011022027194524) (lf 103367511432038939215052822)) (node (node (lf 96217938911367) (lf 16175194321) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841543503883) (lf 3457321) (lf 25841543503883) (lf 25841543503883)) (lf 56630151012359) (lf 14967087323)) (node (node (lf 47832447049751) (lf 1693419988264353848) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015105904783) (lf 3539277) (lf 105015105904783) (lf 105015105904783)) (lf 51132458688525) (lf 52232641437727))) (node (node (node (lf 110512261111943) (lf 16577847527) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882915343) (lf 140204578889919) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825639449) (lf 3539321) (lf 3825639449) (lf 3825639449)) (lf 132505178546321)) (node (node (lf 95118293049483) (lf 1957999) (lf 95118293049483) (lf 95118293049483)) (node (lf 56628003282983) (lf 3457297) (lf 56628003282983) (lf 56628003282983)) (lf 69823216607263) (lf 66526426882121)) (node (node (lf 9731956877) (lf 13724936103172250435636) (lf 9731956877) (lf 9731956877)) (node (lf 1053944579064422538) (lf 3162419) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1035941177416278150) (lf 51133398229021)) (node (node (lf 1253401) (lf 68727732002875) (lf 1253401) (lf 1253401)) (node (lf 97318390276241) (lf 3178841) (lf 97318390276241) (lf 97318390276241)) (lf 112713566560397) (lf 122610245034143)))) (node (node (node (node (lf 9262121092) (lf 141302345490649) (lf 9262121092) (lf 9262121092)) (node (lf 17044376608779) (lf 68727732084845) (lf 17044376608779) (lf 17044376608779)) (node (lf 3557072917) (lf 3162467) (lf 3557072917) (lf 3557072917)) (lf 12322920488879339946054)) (node (node (lf 2885787659) (lf 16711753897) (lf 2885787659) (lf 2885787659)) (node (lf 10671595673) (lf 1157564759124410608) (lf 10671595673) (lf 10671595673)) (node (lf 4228341803) (lf 3539327) (lf 4228341803) (lf 4228341803)) (lf 7852499029)) (node (node (lf 25839664226315) (lf 140203907735787) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981531652230) (lf 3195163) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 46734412161093) (lf 119311441666201)) (node (node (lf 46731190509573) (lf 66528440279095) (lf 46731190509573) (lf 46731190509573)) (node (lf 846773498580123788) (lf 3408193) (lf 846773498580123788) (lf 846773498580123788)) (lf 14027399365) (lf 139103322218709))) (node (node (node (lf 11074183301) (lf 1925349) (lf 11074183301) (lf 11074183301)) (node (lf 102815008776331) (lf 1153060609606975708) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825655847) (lf 3211631) (lf 3825655847) (lf 3825655847)) (lf 122609439694991)) (node (node (lf 13624369291) (lf 8255266859) (lf 13624369291) (lf 13624369291)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (lf 16845856923) (lf 1761367)) (node (node (lf 87420906365067) (lf 9372026984762366017742) (lf 87420906365067) (lf 87420906365067)) (node (lf 11342766217) (lf 3178789) (lf 11342766217) (lf 11342766217)) (lf 125907840311429) (lf 1794139)) (node (node (lf 954848893111279748) (lf 1144050661371723990) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11142328850567594852366) (lf 3424585) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 129206509478091) (lf 69825498701915))) (node (node (node (lf 10134610055) (lf 15369543845) (lf 10134610055) (lf 10134610055)) (node (lf 10537312397) (lf 14093884496544902398014) (lf 10537312397) (lf 10537312397)) (node (lf 16577454263) (lf 3342709) (lf 16577454263) (lf 16577454263)) (lf 114912858284177)) (node (node (lf 24740957888517) (lf 68727060930661) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517145063557) (lf 3178765) (lf 99517145063557) (lf 99517145063557)) (lf 8523341883) (lf 14564384919)) (node (node (lf 6420178585566483398790) (lf 16174948529) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32438747488267) (lf 3260715) (lf 32438747488267) (lf 32438747488267)) (lf 12027736550504854511622) (lf 14967070923)) (node (node (lf 87421443301511) (lf 136905775554745) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010555477762724118670) (lf 3539279) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 59928551661581) (lf 105785658228184424664186910))) (node (node (node (lf 92919001325701) (lf 15503777959) (lf 92919001325701) (lf 92919001325701)) (node (lf 52231030431767) (lf 9445881521099734106334) (lf 52231030431767) (lf 52231030431767)) (node (lf 66524279119897) (lf 3219847) (lf 66524279119897) (lf 66524279119897)) (lf 8855446076609906933904)) (node (node (lf 95117487743109) (lf 69826572574823) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239724199943) (lf 3195157) (lf 30239724199943) (lf 30239724199943)) (lf 140200551866527) (lf 66526963769429)) (node (node (lf 97316511015049) (lf 139104933028053) (lf 97316511015049) (lf 97316511015049)) (node (lf 59926403964941) (lf 3309875) (lf 59926403964941) (lf 59926403964941)) (lf 48933166964805) (lf 53332555767837)) (node (node (lf 48932092846101) (lf 13946306041455445885018) (lf 48932092846101) (lf 48932092846101)) (node (lf 797232803100295312) (lf 3391835) (lf 797232803100295312) (lf 797232803100295312)) (lf 121509793800333) (lf 140202699579551)))) (node (node (node (node (lf 4630618117) (lf 15101305049) (lf 4630618117) (lf 4630618117)) (node (lf 50029725442059) (lf 1711436586065756268) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685090997) (lf 3309923) (lf 12685090997) (lf 12685090997)) (lf 12322920488879339913230)) (node (node (lf 2885902347) (lf 1117019166727536808) (lf 2885902347) (lf 2885902347)) (node (lf 15100797081) (lf 1157563659344281824) (lf 15100797081) (lf 15100797081)) (node (lf 8254873643) (lf 1294366) (lf 8254873643) (lf 8254873643)) (lf 7852433429)) (node (node (lf 43431850270727) (lf 132507192058063) (lf 43431850270727) (lf 43431850270727)) (node (lf 1333096278779019300) (lf 3326235) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 55530236715013) (lf 123709622493337)) (node (node (lf 10182981059645284720644) (lf 13798732086666477748278) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34637770743847) (lf 3522881) (lf 34637770743847) (lf 34637770743847)) (lf 7969930299079227113608) (lf 139103322218653))) (node (node (node (lf 1105927) (lf 7852630117) (lf 1105927) (lf 1105927)) (node (lf 981886983952621706) (lf 1139548161054572732) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309015) (lf 3375473) (lf 4228309015) (lf 4228309015)) (lf 8781650092566125297862)) (node (node (lf 15944059559947) (lf 16040943819) (lf 15944059559947) (lf 15944059559947)) (node (lf 29139809902597) (lf 3449251) (lf 29139809902597) (lf 29139809902597)) (lf 139100906021021) (lf 5973401623)) (node (node (lf 96216999387271) (lf 1974385) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524453) (lf 3309861) (lf 12416524453) (lf 12416524453)) (lf 1630279) (lf 6241869851)) (node (node (lf 1237015) (lf 2039929) (lf 1237015) (lf 1237015)) (node (lf 105015240155307) (lf 3244363) (lf 105015240155307) (lf 105015240155307)) (lf 129206375243915) (lf 53332690001951))) (node (node (node (lf 13355901063) (lf 7449927719) (lf 13355901063) (lf 13355901063)) (node (lf 14832345229) (lf 141304358985967) (lf 14832345229) (lf 14832345229)) (node (lf 1515577) (lf 3277175) (lf 1515577) (lf 1515577)) (lf 123709085556937)) (node (node (lf 80999653353768227677749252) (lf 68727060930605) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229502117) (lf 3293453) (lf 125906229502117) (lf 125906229502117)) (lf 4228243487) (lf 16577650887)) (node (node (lf 1187857) (lf 68727597867093) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 3457325) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 14698504347)) (node (node (lf 118207768879239) (lf 16712114361) (lf 118207768879239) (lf 118207768879239)) (node (lf 8781505959783715618958) (lf 3277139) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12249124496039062568972) (lf 123710025195679))) (node (node (node (lf 110511187435657) (lf 16711999689) (lf 110511187435657) (lf 110511187435657)) (node (lf 10551960982613777399830) (lf 9445881518900173848766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524279021593) (lf 3342715) (lf 66524279021593) (lf 66524279021593)) (lf 745559)) (node (node (lf 112711552868493) (lf 69826572574767) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912192706764806) (lf 3326229) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 140200551768223) (lf 66526426865689)) (node (node (lf 11879456909) (lf 139104664461493) (lf 11879456909) (lf 11879456909)) (node (lf 1351139264859291660) (lf 3522869) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 1477229061188665412) (lf 51132995575837)) (node (node (lf 1261056277933662230) (lf 140204713140443) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 450613) (lf 3162463) (lf 450613) (lf 450613)) (lf 990906280989769868) (lf 9371950412022486253726)))) (node (node (node (node (lf 9592613182896179609605) (lf 17248821465) (lf 9592613182896179609605) (lf 9592613182896179609605)) (node (lf 10404224882845128286218) (lf 1711436585663037532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058197) (lf 3457381) (lf 12685058197) (lf 12685058197)) (lf 131405666967755)) (node (node (lf 9597722763) (lf 7449976939) (lf 9597722763) (lf 9597722763)) (node (lf 15100780689) (lf 3219847) (lf 15100780689) (lf 15100780689)) (node (lf 12685107371) (lf 1638472) (lf 12685107371) (lf 12685107371)) (lf 16443449557)) (node (node (lf 25840603750411) (lf 132507191861423) (lf 25840603750411) (lf 25840603750411)) (node (lf 162731479343140) (lf 3490077) (lf 162731479343140) (lf 162731479343140)) (lf 11953940565911115702276) (lf 136904298930377)) (node (node (lf 117108525703317) (lf 140204444672215) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026049810447) (lf 3293509) (lf 61026049810447) (lf 61026049810447)) (lf 43435877294091) (lf 139103053652125))) (node (node (node (lf 2617434119) (lf 7852564517) (lf 2617434119) (lf 2617434119)) (node (lf 51129237069837) (lf 69827243663455) (lf 51129237069837) (lf 51129237069837)) (node (lf 7986405399) (lf 3482023) (lf 7986405399) (lf 7986405399)) (lf 8781650092566125265038)) (node (node (lf 42333143932939) (lf 15772246187) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528357404677) (lf 3358983) (lf 55528357404677) (lf 55528357404677)) (lf 139100905906333) (lf 6376054807)) (node (node (lf 113811198713999) (lf 202317723713644) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524425) (lf 3309863) (lf 12416524425) (lf 12416524425)) (lf 56630687899719) (lf 8255135819)) (node (node (lf 47830433718279) (lf 1693419988264583256) (lf 47830433718279) (lf 47830433718279)) (node (lf 105015240155279) (lf 3391821) (lf 105015240155279) (lf 105015240155279)) (lf 1053962173263995018) (lf 69825364451407))) (node (node (node (lf 92918464454791) (lf 1958119) (lf 92918464454791) (lf 92918464454791)) (node (lf 17044242358287) (lf 141304358953151) (lf 17044242358287) (lf 17044242358287)) (node (lf 31339772715033) (lf 3424633) (lf 31339772715033) (lf 31339772715033)) (lf 123709085556881)) (node (node (lf 81000834017453136398098436) (lf 59930162339885) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1026919682631049348) (lf 3326223) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705583) (lf 1777753)) (node (node (lf 149534722342924) (lf 68727329300565) (lf 149534722342924) (lf 149534722342924)) (node (lf 129204227498123) (lf 3408175) (lf 129204227498123) (lf 129204227498123)) (lf 118211393151111) (lf 53332555817037)) (node (node (lf 118209782145159) (lf 2056315) (lf 118209782145159) (lf 118209782145159)) (node (lf 132503030849709) (lf 3359063) (lf 132503030849709) (lf 132503030849709)) (lf 114912724082885) (lf 140202833862863))) (node (node (node (lf 7379382255801213173892) (lf 16175112393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819095707) (lf 141304359002337) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 3441021) (lf 136901614297241) (lf 136901614297241)) (lf 1794263)) (node (node (lf 112711552966797) (lf 61030076637231) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338443943) (lf 3277079) (lf 127005338443943) (lf 127005338443943)) (lf 1144019320927797406) (lf 66526426767385)) (node (node (lf 114910844559497) (lf 1135043461982748852) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390292621) (lf 3211577) (lf 97318390292621) (lf 97318390292621)) (lf 13490512069) (lf 105181121517887267174711324)) (node (node (lf 10268876937) (lf 139105067032763) (lf 10268876937) (lf 10268876937)) (node (lf 1499317) (lf 3318163) (lf 1499317) (lf 1499317)) (lf 61028197556295) (lf 1585320401457348696))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x39fe4458c989c53222464f421f8a16141c22d8467092238a410f4e7d8de207bc2858b8f156631ec73e83f90826087c50c8b110e862a8c5ea8e7a9cfb06645768af515362aac5868c4d043e12646d74e7b8dca1bc433c4e799be2141a73bc50b1ceb37cc4a14e7388ea1bf47374e71836e07da737c8071cdb302455d8e6b972a142a734c5071ccf37c40b04e65981a392c2824e638cf20664730c7430826286272fc3fd1cbb066424c8e5b8d2e286272cc8071caf058472acc071ca730fc5734e5182c2393e2858df19be22b9a726ce09100d392e55e8b969c930b940fb831d160e2d1e61f8b469c8f088c6d181929c8b38744034e4395362f4433c4d33981234cc50d4e4191b224fc6e588029b7b24546de4e3f93ba1b24438887d14de38f648788329c331eac70c8ca69c772b046438a509c73300471bcc8916b938ae71585049c6b01ac0074e239c6a12447114e359c660ff40cc84990de21a5c50c8d01100d38ce1fc840b04461414718c7b11c5f2e5c4018e2d957a3032715cb971bba2862714c3fd1c4f2c4462a8b6a9b4f14147068b8f156631ec50d8da7143d38967098a1a9c4709a411183fd0e86104c50c8e2198f62acc60188029b4b1bf44008c03156631ec50d8a1f0e8625646d24e1f900638766e589429c3730fc61e4e198f7a1eec6568ca3123629d270bcca31236329a70ac40b0826287c709cc7b15663522708c4b909661012707c413143d383620584130a0a36dc50f4a81950232a26d3c7431b4d382e4008e0998122aec5ca85069c0f11d437e8e058a0a380e5ca8e01957630244034dff8a0a37f64008dfb972a37e66058c089bef32d46fac5071be730f46f8cc3f172537be0fb8ded972237ae6308b049bd331ec5598de7971e141a6f2c7db14e629dc45a8a089bc71c546ed4de1863a377e55e8b4a9bbb2af46424ddb934a37126eccc89190d06364f2874304462c445518b6b17aa0ff40c686789baf1c546e24dd5957230f44a14dd39872374663e8c7a9b9f19d41114dcd80da327a6e5cc3d1b9330fc6034dc794e632b2680cd0118f537164ee86a3108a260a6e1c7470d36370636486809b7f01a40074dbd921e36ee43e88329b73293c5288853133136de63d8c7d171d36d62bd8c9e9b67110c2024db180ea32626d7ca19143620dc4b44dad8a7a18426d5c8d512852b565538ad49b53294452788ef1331369e34b8da5844606646d1cb0d18d62bb26d0c9dd10be367e42288329b3b27d44fb871513ba25bc42286811066218c6c744498892110c5394d9b81de03c464d88d9194136663ef892d027e194c31f4d978712326a6b0c8e711ea35841ea4d95997e30e44a04d819342267c4ce84050d0236044194d9392de25c44b68681080a352c3ed899f09e629da6c8ca3312e235e46b6c4ed1ad9363e3ed8d629b1b32f42e080b107b135de4fb8d769b171e3c3c186809b131f6c6c3c99f14e535e64b68d791a96267c5384d858fbe360e4968a749b03107c42386ac9aff31ac5974d7d9af629cc53784f31a9610144b689dd082e28c26bdc4ed13f229ca6bcc96f12da1a046a58d778faa29d26bac7df0ca6208a25bc4bd096e10126b9c8851ae221e44194d71924627d453847158e121c526b7ca6f14ee27e46b6c4f3080935ae4b68a3894d329ac53483d69ad3061c0c58d089acf144c2878d09800e342433c4d6590c615a26b1c99f0db9358609f8ca28e2b1c543404d5f826e04c40074d5d821604fc13c87cb1945356e1fe8b6916d62a7c5518b3b169a356c1d583af05ee09b442d8a529ab70d4c41488af05ee294413683b09ab3223464f4d57911a32626aac85f0bee17ec45b88471065354e6a38c989a4f140426b8c9d07ca349a6a8c3ed10ea25444878d4f910220ca6a6c88310ee20ca6a5c923125220ca6a4cb8f0a15351e4458ca89a8b25544e44d4386ee350658e8d3f987e2d5a62eca1f139231ec63e8c5c9a7b00d40074d3b980634e663e8bbe9a6f04fc0c14d35963e34ce6058c829a6319543ff8d2f8f76328a696c87f106534ae4a88ca69a53329c693c91d12a1349643988329a471eec3ff4d21982e20aa68fc345075d338e3ba8ce319b22f446358c449a3b246c4a84d1b911e327a68cc7df1045345e3c086809a2b09b44024d138232057a688c837107e0dea687c00715562aa2686c7bd1009342e40288070f761dcc6518649194134265eb8d07986a2a92682c9851a0729bc6564d0198fa300a67fc913193933f66018cfb98fa2c6a67cc951110221d441989111226328c64e87bb025609e467bc80519eb2c8c6448c0099e713342824cf1923a32b2677c48308fa1012676c5b30bed33ae4e48ca899d31a04673c5210bf533962db80b28e271c1c389868099c71d8c3b7867899c30a646484cdf8eea201a0c0c1811921337640388050ede331a66dc4cf0a093366347896a99af038c1ac838c99ab16bc2fb4cd3899a1ec410e827704f200e40e54cd18d56109c4c04ccf8df226fa666cc9905fe3272665c6430a4a18dc664c5b1001d331e3d687b30cf1331637c85708c3717e430d85fa9987326464d82cd0725330632d85230bf532fe47588f1105532f605585c0997717ec31085f899730e441c983b906cd32de31b863f015616fa65ac8d9128532ce31f86410c9216fa658c9411286214c44f882a995f27244df84331335) (ReplayFast.packedGroup 6 0x2340098505171e2e4c5598ab918f62b9c6d38e5f19423a4c3228efa9d2714145c88ab7160a3a4c68cc25f023634640fb4e938a0a2e4455b8b05171e2acc63d8b8d15822c8c0df86df1d261eac41141bf83ee098c0df4e5f8476325412c8ef5192e3bc47768195011a004c06688d51936329c708842b17262ae45738efd17262ae45738b91156e2c145c78ab318f6397a68ccca30dbe3462706ca3b1dea325c11d808d0026383424884d31b9e102c77fc4131c27384c77cca19143e1d0c45089f3044631d4774cbff1629383611d8c9504b23bd464b8eed032a02d47068ca10a0e3ba45c986451572328c5738ef69dd3141c5c98ab915ce17dc77485ad1df53ba638a88230fbe3bea6d3ca1b0932369a10fc45b08ce373c24c8221043e19cc57b8daf155e313a706ceed047632540468013019a326c708842b1df2329c46a8e0d0a0e3ba46e74ef98476325477680cd1936384421582591dea325c7788e3d0a0a2e3c5c88b9315662adc55c8c7b160a2b9c0ca8ef91dfb194477dcef719453be60ca823b011a004c72fcef719461f7c41186df1cbd3bde08d81609deb065411d829319293bce3318c9e9de3065411d8c951ddf0a746494eed832a08ec775cc95053e32426f2c5051b4e2e5c6ee82209b4b1c544cf8da51bca36ce20b849d1b6537963ed8a7309463792774cb8f09323b9e5598c7b143536966e2842113b9063626d8e93171a2e445608ab716462c1413d8da503d23a6c0c64e9383de07ac74985049dcb2e34771cc8916453b8662989989d53088c75486789dbf326417d8c9c9dbb3b740b08ae515ce2adc55c8b05180e07dc0dc8263000e39fc3ff4edd8226097c00381f71cfe2c146308ae5180a058413387fe9db7239c48d861519453b662e7857a9daf1a5476ac57b1c513b4e17283a89da32a840034ecf82c23b366f885009d973264764c2c9072533ae4448cea9d8b247c4a84ebd914227ca110c3fb1d8906fe6d281bf15362bb410f82210816104c0fb8a1903721d0c00382231d4f3a9c55049179222245c4194e61994e327c6518e5d92a2244448b8d2c9c8f395c4024b17955e2c5a6d2c1bb04f610b40fb4b0d82260582110c3fd03322dac33a8aa31622088a10fc3f91cb906fe54c8e61000e12440dc811304f506566d28157194a08ec0468013032a079c155825d043e2e445ca8ab715762c146048ebd0d221cdc75a82211cf619e4586880515362bb47644195816a0614106823b192a32946d281bf195602340098c93051e325c7238b9515763024747875d0d221cdc12d8195097e2bc464d8aa3019a3b1e5fa877e9d7b200c403873d04423aa473d4e7d98aa2f520dfcda502ae3af40f382ab04ba329411d808d002639f43b687371d6a39fc33c82211cf6001c0df8b0d043e2a6c5c88aed156e06645828ec69cfb36940ab8ebd03ce0aac12e8ca504760234009821f172a2aec6048e7d100d3b2633986bf03323b1e20581f69cfb1bf473e4e61961a2d9c1118e6107f93b1624c8e9b14313b0e48e8d6d07a13b061ad8ebf910221d44194ebd84763254649828f192e004c0468da5194a391c5c68b9515822aec5918c091d1e1db439b8eb51cfe065433c800715da1edc08981c5153609ec586849104453a3e74787b710053aee5e48c891755349e6a88c9908e207dc5828ab71722349a73fc7370d222a6473f8aa09d3f1a0470ac5ad0bed369611d8c95030a02d41068e9f04b63294648829b19260a4464b8da5195612dc215808d0026385434887371d6a39ec33c87b7100a302455d8b951d73142c283846709223ade74581989d6b1cdc3488bd117aa39fe54d8aa315da2c4473f4e15992a0a4464b829b1c2a324a759cd6d123a0f5a758c6fb0dfa3ab67528c9e9b4b3ab46d24eaf994e38ae23a84711aa5063626d818d1c553ab611d808d00261db43b8873701b22b3c5698a9b15462c345788e7f84460fe40cc4e3d88e239fa48ac9151c793a7e11d8c9519220a4464b829b19263a7c6524eab9936326416583929d532f54753cc5516213a964448ca898d331ac6344ea38e8636ba750ce651005199e3338c9e9d3f004c046823b0eba385274ecc991c67223c6da4e319a363262711cb6707f9385670a880718122aec5ca850b0a0e116c23384911b9f0ff45b38b6b15362a8c5768b111b9d385637881ef1c62142c5e88bd5172a2a6c5518abb15da2c446048199100609a47194da5847602340098e2301b2035c4708d011c2a32a423a86fd100e300c6048ab3157631ec5ca8a1b0a0a12641348da49c2b08ec00989b71c29388e5678ad315362a8c5868b6715e2388c1fb83fb1b9f373c0cc4e159a02385474e4d018de21a5c4038d01143d3a760cc8aed15ea2a6c5558b6717a231347188807180630245598abb18f62e546d7850b0932116c1fe4e3183de39ec718850a9d37104c34b819915da2a6c5b38bd107fa087433c4e5f82c2044c12f800703ee2a64552840b15362a9c5768b6d1cbd3a6624c8a189d2f2bcc74acd07000d3a4e5ca827b16572aec5954e918fd6246c31b4d2590fe34920e1c4d3038609ea747c80710061a2c3d881951d1b19e45768c6b17a1353e48c89131a9d391e723850b0a0e19d410e840b085a0654745c3fd1d132bb4743cc6b16cd3a1648c89131065391e2858507081612447234e8398d62c32740c07b1931)) (q (ReplayFast.packedGroup 6 0x3c0e11c875d194a06340098cab0f4a1e9c34185c3032e2bb45788af515362a8c5558a9915f22d9c5e88ad3189a0ff42668f0301b600140458f0515822c8c13982791e0f1afc0e54f05971a141a35cc27304f21ae40e54f03899a063400980bd000e141c5c68b8f15822acc5918c7b1b5e27a433c8f018f6e071413b4eff92e212ec5184efd99260a546484ef9900e3bd66e5893e9de32504776cdcb100d3ae64738e3d899229d2263c8f51281131626384010989035e64a8ce71b9e096465281ef08ea32a42388c99192a1d7406b879f1c7a328475acca71d53201c74dcc05180e2adc55c8baf187a3772749c87913aa20cc4fa8a309bbb38cc2e789429b8b0d6c64e40d7994a1d740f481ef08b611d465484711932325420580131956035c3c48ca1111621e44478885194e327c41988d5113a201c6028c07156e2ae45d78c3d1c6615e449c86950a2221540cc882b15da1e866358c0e81af32ac0c68ca50eba377465680d71922102c22b8013016a1a043d0899f0b8637143868c9f100e301455b8baf1bca037c5698aa315e2066471ac6950af53716655875d13ba37142128de519360f9c1c94cf584e633d44034e0d8c72328a6f2c88b194e235c7224ddd8f7a136c4008cf504ed035e64a875d0816063400986830f3606646508aed15e2222c54d8aa3194e2d9c56983fd100e13346008df71582035c591808b04e5373e6488dbf992a0a6c6494da789362c9463e8b849b3b01746df4ce7992232541488c96935b04d4007456380be38d211dc885106508865598b5518f6286c50f869712d2209c41f89f3092e0dd210fcc391285077e5ae8c89186d06fe2a08578832b23dc49d418d832a08ec64a820d030a02d47768ce7043e32a46ee8ef10526207c41088151036325c12d818d195612fc25b8c9b019a142c6508b9117262adc55c8b0515ce058405a85fb0bee097c08d81f719461bfc66a85b10b5a327c29285230a42003c419868103be158c4d686dc831b08ec64a81950526325c7788eed043e32a46ee808d0026373c65684db0a0a2e345c78b9115822acc55b8b2318f62c146d38e0d1b3a063411081bf0e7a1bdc7544dcf847632540ca8293192e3bc410f8ca91bba02340098a3b0a162e3c5c88ab3156e31ec5828de5092209842698dcf08263be46ce8e7f8dd607da6f2cce7030a083411d8c95032a087c6548ddd016a206c12d8a85194e142c5c88ab7160a369c5c78ab318f628ec1498c971de202340098e0d1b3a08846f28ef911ae3a6c64d842b1c21369e11d8c95032a0a4c64b8ef11dda087c6548ddd011a004c089825f04ca001c0fb8e7f0dd6369a6eec4751ddd35ce7088c9a843f339c7768195047632544db8a83195a0a741498c93192e136c2838b8d17222b0455b8c87160a3774673823b192a06545418cad0526325c26d8507053a324c5448cab136e02340098d73043d398e66a8dbb90e236ea709c4a3093a29c26f4ccd5194534661d78e3715c1339e778819504763254046820d0026061405a8ef5192e339c12d875d0f0a1e5c3c88cab0d021abc68c8de90922136c2698e9b1c25353e6a78ca69bd33bc477a8c97047632540c280b5041a339c12d875d032a1e5c65587850f221a043578013011a3bb468c8da71d9d353e4a88c9d1a9e32626d3ceed04760234009811304be001c2848a99154a2e3c5c88a9b154e2acc55b8aed17ae31ec58281f70d16398a68cc6af08b6119c6e784911bd20882673ceed1de23bd464b823b192a09646d38ca908ea346465684db0a0a2e3c5598c7b17222adc5828ecf032a08ec64a808d002602d4089825f0236001c0fb8ca315322a9473f86df0dd61bdc37f8a9b154e327c5768bd70c96398c33c882319561cbc3ec84bf0d02326c0668ce71941369e7768ef11dea325c68c8cad09b626dc6d38505171a2b046438b91156e2c146eecddd1d9d367634887371b39377611d808d0026044c12f8267000e07dc54c8a9d15421a2c54d8a9f15462bb46298b1103320fdc1fc82230cee1d0c6dc4da7936e3bd464b8d19195a136c11d8ef11dda0234009845b08ce141c5c68b9315822ae46438ae702c2373c24c811304ce001c5278a5115322a744298a9b153e2bb462981990ce6266210fc45b08ce373c10e81e909b62e345c78ac115662c8c63d827b043e1f243488d9d9d6a19e26b9ceed047602340098113000e141c73f8b971bba087a68cc23b192a3bd464b8eed011a004c6d38cab096e10ac68c849104ca373c2058e509a333bb411d8c951b4e32ac25f8c9b019a328412c8ef5192e3bc40ca850717222adc5828d73195211d468c84751d9d35ce009808d047606547768ef11dea325c64a82591b4e32ac25f8c9b019a32842838b91156e2c145c68ac116ba2c8c6b98ecf1a33046c65186451a3135ce64a84b7134210ac25e845708ce07a42388dcf193212546b98c9d02320ebc13d88e70f5629dc537844d1b3935ce6b68d729b4f3bd464b8ef11dda08ec04680131b4e1a4473f800702263a4c2698eb89df73194584cc0b16113ae60b08df11d713a4e77a8c971dda0234009823b1b4e39fc0038e5f822639a2706c1bd0a0a2e345c88ac1156e2c8c582827b0d6207da6d3cef11b4e11d47068ca89b4f28ec77a8c97047602340098da70922134c77f8dce9b4f08ec64a82591dea325c7788eed032a) (ReplayFast.packedGroup 6 0x11cc652875d195631e44038cd3980630245598abb18f62e5428384931cb636ba63cc40b08b2004c0c98aed15362d9c1fe8cab194a2bd45558c4d17a22be464a847319261d743458eb50f361e2434086af0cf227a46d78c7915822c8c66982209d6b1a2c20584590026329464a8c93031a328405d8f0d04430a3c64b40d78026324406b82390442079c23a847103de062c6548c99054e1d746528f2b1d6a170c4458ca71e660f9c7978c9a9b0f32b43f78d869e5f21e444788851066327c44e8807180a301c55b8ab9175e30f47198f2f0af13cce3cc87870d021d7405a888b194e170c43c888f110a20cc64f889d100e30146038c09156e2ae455d8baf187a2e5471985791e5e326c7998c9d0a0e250426484d911ce32b43f7899f14ed3cce09d835b071e0e3425d84b5064e3cc620284f1079d3cbe4a0894310aa234c796c82b0a3e303c6358b9a9d6b1d746528ca111163ad2795c2390eba329405a8f0f0f4d3c9e1fe8aaf16e13c3e655888b10f2223c4428de5194e20cc64f8c9b100e30146038c09156e2ae455d8baf187a2e542bc85371e1e3274283894109b2239c47c8cad194604f43f885af0c813c3e1f3813b06b60e3c1c6841d064e130c27583ce9a5f0f9c2b1833914e70d7c1c6422181ae3bf411047a99a8e329a110cc911926088464c8075192e1d7422b80b50f5229cc39787470e961e1c65080d519360f9c69784c909b6135c6568c9d14ea352c1668341078a0e32697cc97081632940098d2f08ba3c226c1c27704f200e40038a99153a2a6c54f8aed15f6065c33981ca9a5f32646548d2f1c9933e6591827894e71ea46488c930442326403a8c970eba115c652818d030a02d46c18c9b07ce3cac3cc8cf90d02329c7818f2719523c3c26484db09ae32b464e8f2d1dda29ca787c45d1e1d3cb636f86f90416327c36c865b0b2e060c2928d5e9c5b38b44034f2b9932329464b8c9300ea08e43ae840b08ae0634009818519421e8c05f867b0d061a6c0cb820b15da2bbc54d8a9f15322be45b38bd116fe001c01b81e5085611e41fe8f0116462b04600880710061ec467a4d83992601d42058457031a004c0c280d5017a32843cc8cf90d02329c7818f2719521174786868b1b06301c6048ab9157630f45ca85070992136c26b8cad14e63272793c7111e2636841058507036e2e5459582769e071b2436a820a94e729cc10586cd14ee382e473894094e71b6c0ec8a7314ee35ec5148a251a96101416884289b071d744034ad18eba1c447898da11c151ea66488c930442326403a8c9704721d74652818d002602d46558d8319360f9c3d387a90f4a1cbc3a3874b15a2134c218845d195234bc4038c0115822c8c13b82730f76042c6518649030534be2058f291a352b4665285c30816004c7938ad108f2393467ac68b0dc63c82568c18d00262df45bf8a9b153e2be45688aef01b6065c002808b0ce61a2c0e58cf48f53170c6488c9919360f9c6498075192e1d742058457031a004c0c280b50cf61a0c34d819704162bb45778af1036e2a6c54f8aa316ce2f445bf8ad301b6022c04787a90856134c0f28273009e2c8c0c18ac10c92300469788028f530ff423c84cd04e62c8c5928ac1156630045c2849b13d2201c37186788f4f1ea433e87a69b0732ac64b82390eba102c652818d0026035405e8ca11e061e9439787470e9633e465388d71e563c343458697143e31ec63e8b8f1806141c40084c909b6135c3dd8cad193a360c6514f2b8816134c2188507171a2e3c5608ab3164631ec13b8a1f0f6e1a5c7904cf987da1984445888110ea22346548833193e254437c890f19f2136c6564f03992601d464b840b08ae063400981850cf61a0c34d819704162bb454d8a99000e00dc0f2842b1e1936f66de89508443116464b875d081632940c680131e061d1c3a582210f0e328405f8f0d1e121a2c26484db09ae201c6568c9d180e29d455c88e7123a30f44a08ca69e531a2c3708f219d1a065a110cf030e961d243a3872f0cfa11cc22c823919221d742058ca519561ea42e182211e423c9e00984c9099a136c26b83fd195a32745b38b6f14ea2a6c55588e7125a2b3c5768bd91946036c0cb87bb0122022c3458cdd0c2a3c966008f2399122f22790c4591e1f102c784c507172a2aec6048d95100d34761f58d1c9b2b141c5c68ac116460634009868b032e3c34576800501162a6c57c86b884433c2426484cd09b6135c1fe8cad193a2d9c5b58b6d14ea2a6c5518aa71a9624b448e8c4518e2305441a8ca3194e235c1108d949e13004c0c680bd1e1a1a5c78a85070f7a1eec5c78cad19462acc3248c7b143e235c653891b12a205c431e4f0388e632a422c8c9304721d742058457194a06340098f031e1e1a043d186af0e22170c7898da11e2a3c24345880118022b04591827704f2022c01c8f1f81b63c760038acf1e3731ac54c4f098026065c5768a9b15f22d9c5e883fd1e123c665918ac11e2f30044014f15831a004c05e8f0d0a0e1a2c6fe4da18992136c26b8cad193a267c6b889dd1b4228945384f138f561ef43dd8cad1946267c4ee8a2514de24846d04f0d832e3c345764f1199122e32787c4590816063400986830f32065c6508aed017e3c3654d8a9915f22d9c5e8800707fa13347808f0b96462b047824f01899a3c04784ccd30cf1))) (q (q (ReplayFast.packedGroup 6 0x32543cf8ddd1941365608b8ca29a03239c49f4a73994a035c19e8eaf03de1d744038c0715722b9c0b0808b187a301455b8baf08e2326423a8ca908b6102c0098cab1e6a2b445398cb18196062c616c88f1c66250c64f883918f2147c0038f1b173529ce04580130332267c53980dc95a32b3c5698a9b15462d9c6248eb494e7235c680499f91aa34023d4cc9908ea1ea22a1c2cd10650cf665280d702ae1d742058457002606146498ad1196228342a18ca7067a32a422e899f0472032406580b719421e643c386810d5e29cc67c8c2d193d33e603d870f0416074c1544c2d8df2201c6028c07156e2ae45d78c5f15ce30f44a08943113e31e40038a99153a2a9454d8a9f154e2bb46128c5316da065c47283fd0d2e2094267899b199d29ce22e8c930816115c0c28507172a2aec60488070dbe1be46ca8c9f192e01ec0e9820a933f1174649875d0816115c0c68013030a32540c9879d0f3e1e2c5768ca10d022a6c05d8c2d15322d9c6008c05180e001c1fe8ac1156e2ae45918baf187a3d044cf8c9f00f61c3c105828f036e325c0898272933f1be476c8942867b150c6538013016a33e406480cb193632843cc87870d02324c388875d0816115c0c28879111e221464f8833133e141c6d08c9703a6082c031806f06720cf4539800e933f2e4c5ca8ab9157630f46048941100e200c4738f290f561ebc656899f13ea29ba67ccc930eba102c22b818d002632540c9879d0f3e1e2c5768ca10d022a6c05d8711051e30b454c8c971802001c7898da102262b0467c45438eba102c4458ca90a8603240658c9b19421e643c38e290d013d2e08b81609e87132c2678cf199e23272714c0b5111a327c37c880718122aec5ca8e290a0d3a3e3238ca29c53220443a883309923d1464e84d709b2325c65689f50fde243c53a454399521d740098c9503261e7c5768ca1153602ec54c8c0f0a86001a672c99f195932c6652875d031a004c05a8cab1d1e032406580b719363d0c714845d04723294655875d081633944038c03180a301c6048ab3156e2ae455d8c7b18be30f45ca89411286141c4678f4b07fa2d9c5b68a9b154e2bb460a819719621a5c4df4f4b8992239c655875d091a13342658493099e325c64e8a19195a0f6c34b819715da2a6c6078cbf19461fc40a68a7507aa1d2c45e8a0899cb11743d38ca51926102c22b81850dbe1a2c37c8cf5032e3c3464f872f15da325c03d888710f61e9454d820b10661a845b3827d039e074414083fd091a10141648035001e0d7c6724e2988ba102c00980b51c513d263dc8a529e8f15ec2bc86950a7a3a5a714cca71936220443a888d1066327c44e86f9100e300c6048ab3157631ec5ca850709923d1464e84cb09b20ff45b38b6b15362a8c5768c2518e2065c714867513e53d1643a888110660fa4489835b07a20c9c1c64f43994a32ac188875d08163d0c2168507171e2e545598abb18f6302440388030d16065c5768af715362abc62786b117a236bc39d86789e87102c23c8b7d16fe2a6c54f8b6715de311c1fe819719a61a2c4034e8788f20ff47438b7c9d1f32941888c930eba102c0098c9503262bb454d8b67185a302455d8b951d1e11741fe85071e8313341104e8f8816004c0c98aef153e2dfc23c842d0a0d30b664a8c2d192538a650c8a1b106e238a63cc579007a0582616ce8f0441150e4408875111a20cc64f889d0df2201c6028ab7175e15e42bd85430a2220aa568c0d7194a063400980b5193231e411c80c9019602dc7148c9908e632a46498ca10f321e1c3408711141a11643ae840b08ae061479d8ad1192e074c1058f2b194e201c6028c0718122adc55c8abb175e2b9c61e8b9502c225044a18507185a065c34a857b193e35342ca806500e2164c2fa85b7001d30b644f83a715da2bc454d8aa315322d9c6168c27000e0ff44728117099e20944864f3d804a0b7279dcc9908e632a464987110d5e11640ab840b08ae061434581971e1a2bb45778c9715362a7c0e98a9916ce2f446288be90416001c1fe86790e0a00dc2b68081004e3ce465187ed1e76329c6d48f3d195936a626787af13da141c6d48f3f9bb22e3279ec99f1ac627742ae896d11293cee6c18dba9e73045c3d68f3782c23cce72a88029c53328464c845908e632943ae840b195638a479988071806301c6048ab315722aec63d8c3d172a141c79a81970cea1a5c50f8a191142124c1fe8b6b154631c44f98a4112813cd65768af515362aac5b38c4d1d693cce652847319521d742058ca71e57222464f8807180a301c55b8ab9175e2b9c75cc57b0af2058434a803d1d2f3a5c0cb4eb599a60ff2714cca5195632642398ca908b21d7420584570dbe1a2c0cb8aed15de2bd454d8a9f15562d9c5e88be9189a0ff42468cd31c52329c40187ab0d621c1433c856d0e5e27a43d787a51b5e32b43518c7b13ba21845598895171e30e441785071282282475c4e2988161a2c0cb8aed15362f4436f8457194a3ad43d2872f1e5238a275ac75d0d421a8c4ee887d10c220cc4018cc71946360e32385af0be931e62398ca908b2324c652840b08ae06340098c9503262bb454d8a9916ce0ff463c879d0f3e1e2c650868101761c44003828f192e13340898f1302c2360c72dcee315c131e620584590026064c5768a9b16ce0ff457a8aab189a) (ReplayFast.packedGroup 6 0xcf40898aad1eee3d343af8f28955b30046028ac1156e2c8c5d7827904e61edc3d880410cf23ca47a942958816064c5768a9b17a22d9c57c8c93192a11cc22c8ca9051e325c089816115c22b945608ab716462ebc78d868b1dad05fe6538a73193d037e0bf80df052a11c464c81ef03d2324465280b51c56329c71a8ca115a2325c5568ca30c9234dc64e84d719ee3dee1208e4c9a6f0f8469b4ad1994211c464c8475195207bc22d8c910816115c0098185016a2b44120818b100e30046028c0915822adc55d8bc9175e2e547bd8c9b07ce3dfc6518f81193a04ec0c1865b193e3e1c048808b1f123e2c30a87b9195a13dc71488851a953e2e47388f51c5213dc6564f8992e20b2425d84289f0323e428384cb07fa2d9c5b78a9b15562b3c5ec80db198e024404586149eff192409e81829ef732647978ca89d530cac22a4e35994a324414a8e2b194e11c464c8475195207bc0f38ea9192e38d420580131d363dde40388050d221d7c3db8f719d1a0662754cca51d52329a4d6c12f13593a264928c9c965b3a240cc4aad8f7607bc0f4840b031a004c7bf88050116303413a82ff957a2cb2148c007155e2ab20bfcc91052a11c464c8563011207bc0f480d7081632940c68013016a38ac6538f71194205fc64b8f7f1eee328a0bfcca1192211c464c856308ea32a40f780b5052204bc64a8241100e301c6048ab9157630f45ca8f7b19463e040bf82fe9f0f036c5678a9b1532001c7c2c53d0af10bfe28384c91eae327470583d707aa0bfc1b1823a9f03328464880b50ac6141c2648f57193a0f847058f809f072aac29e8aa9000d3e061ea80b10bed3dee2b18f778c9216c42fb4f71994a035c648829501be38ac65384711932158c04481ef03d2079c205818d00263dc464b8f7f194638d4648817d1922158c0998079193e3ddc1f383e119363dec64e4f7f8f7620146008ac1164609dc13a833d024e341a7bbcc951922158c03c8c9f030a02d40998f77193612fc12d8f7d815a0e3a493c92719593dde0c688d91ef632747bb88e7125a24fc6568c370f7a136c5608b2304ed3dde64a8185016a3ddc26483d507ae02b417d84b704b53dee46c84d71eee239c49f8c3b187a2adc55c8baf180e201c2e6857a9ef32a7c5d14f77831a141c5c68b91172a2b0455b8abb16462ebc6048277100e1eac2e6863f1eeb14dc2b94f7188e2326423a8ca903de3aa61488c9504823aa2798c32505923cc2788c4f108093c3e1fe882b16da377661a8c1499ef32440c68013192a0a4464b84d70a0e2e345608b2304e6022c0928f1d01b1037e6ee8ca5052a11c464c81ef08ea079c06f8239054e090411c8ca11952324405a8f0e81bf037c6554b5d9e222d7206fc471193211d465481ef03d2116c205818d0026223c64f8f7101162b4464b80df0eda1d840cc8aed15362d9c5e8833d0cf209cc3db8cf681bf32a420580de95a332541488c9081bf004c4038de515a2037a7b9c51f0af53dc600980d915a62a8c57881990d221a544038f6f980e15ec7b6cab9176138d611c82a69bbb38d46538ca519560a542388c9903de11d43b88807180e2ae461e8c05156e2ebc6ee8ca89ed72434619caa718653da61ac83d49ecf25a43d0c82b0f42311271ace2b052936fe23a8d469a0f001c6838b6c99630f5464e4b7d92d2287a14ac0d719620a546df429b9ed2250214acc911926329471a840b00260a5464b829b192a09047a68c05180e2adc55c8c5f187a3d9c216833d09b625045b38b6915362a7c5768b7d18a6065c23c86730d161a5c7b4c9bf10a632ba7b3c0131eb93d5e47c894094e329c46564ed995522ffc60b4e3599223b6464b84731952324c2058013053632541208f4d1eba301419e8f57156e2d9c6a68baf1536327c57681970d1638d27b2caf118aa2b4a786c18d002609047a68f0d180a1a2c34a8f63956e2ebc2bd4f6190ca0c327afc71d12de1ab278ac8470a6137a66f48ca09b7f329c6588c9101ae329405a8dbf1942198478a8c9907da35544a84f1599260a5478a8c969ebb38247a64f1588e632a422c80b50cc2324c2058d551b76254466a8f5705360fac6518c9519361eec1208f149c27384c6564f5b8c2a3c267918b8c9b7f32446528ed9192e36fc7ad8c99194e035464d8241081602d44458ca908ba3c2426484d71e8b3d1464e4f5b88e632a422c8ca70482102c6dd8f571e113d666dd890f13ea28d477f8a2f096a272c202844d14e13d5e26484db09ae32b464e89f51ae2272c5174cf189b6135c6784f5596522f2e61f8bca9ea71a542b94cb1996232927a8ccd510653d3e66a8d4c9e9b200c40386b10f623d063458f20996332ac6488cb11b9d3c6e78083fc996309040098cb10a0e3c6c76c8c969e37102c19e84db099a2d9c5b58a9b15462bb463881970cea1a2c34b880718062acc63d8f1394323af450f4ed9852a324a75acc051b4331845d74cb19926102c5ca8abb1812200c40386b10d16065c5768a9b17a219e43d88295192d29ce4468889193211cc654433d885a13341fe40d7994a004c3ae80d7067a11d423881ef195232647578807180a301c55b8ab9175e2b9c61e8161011629cc6588da09b0f132426b84d91b0e325a714c3db07ae0f5417d8357080936866528eaf03de1d744038c07157230f46028ab7175e11c464c84751952)) (q (ReplayFast.packedGroup 6 0xa0439787ad0f5e1a046518cad0c8e246c2fd863f0a4235926d4c40b002636a44038c0518122adc55d8baf172a141c2168e5b193a0f7c7318ca314e638d2731c6471d8936a60458c930816004c3458197051e2bb464a8a9b0192090454c8bd11936001c6d48115198f328c64e8647123e0ab61ef895083fb088465280df01ae102c0c681fd03d207bc1568c97065205847238ae115ce1edc3d88ac115722c8c6038273100e0cf43488b7196e219e45578bda8653102c009808b0226001c54c8aa515362a9c5678aed16da0cf41948f7b01b90ca600980c90332141c3488e02855b329406b80df044207f40f38157065208e41564329994a11c464c81ef08b6102c1948c9b192a004c05a8e63011605847238ae71572301c40386910e6206645768a9b16ce2f441fe8cc70cf2328c3da8cad1cd213242658c9d07b6053449683d71c520c9425c83929cc7004c05a80dd159e2b4c54d8aa315322bc400381990d22201c6028c07156e2ae45d78ae702c2045c7318ca29daf2a9c754cb6d07f90ca605c8369194a11c464c81ef08b6079c65081570816004c05a8ea90d2206645768a9b15322d9c5e8800707fa00dc35c848d19463324321807f0016009c65d85f90c3e16bc1b28ed71cd21324265832919393b5e08a8e63193a2ebc55b8b910a0e1324194c3d506520f62754cca51c56329c2388c9908ea32a40f780131c653a6e20284b712e228e2749c007025a2a746378ada9cc7328401b803d1992190c2bc8c9e9cb704542658aac9c67201c6028ab7175e3cbc34a8e328d73331c08b8e4683fb32842058013192607f464b86b91932018c03d806f193e003c0448db504823d742168f0c9b6b102c72d8e108d73102c0c6801308b21ae46da8005016e022c0c981611c8e2bb457087b715362b0457c8b671646072c19e82729b6b1ae4650840b002602d472d8e11048236d272dc40b002603240c98aed15362a645b38007067a397a708c01301ba3d940c94bf798aa2bc235cc45908160634009868b032e2bb454d8a9915f22d9c5e8833d07fa1ae4003811309423c0235cc00501161ae4250ce5b02c10a561148ca283fb324c00980b503fa0a3c64a80c90482326c649806300de003c044807b193e102c14a8807180a2adc5d78f470af6328c28685b10bf10a56649806300de003c044807b193e0c44205868b0df23ca40cb8aed15de2a6c54f8a9916fe001c23c8f39085a328c73485b10286045464e83db06b20e3c1c680b309423cc2114c647199107f664981570816063400980b5193211cc22c822919360a3c64a8241016e0a546538bf707e607f46dac807180a301c55b8ab9175e2b9c75c8c9f0b2a164c2fd41fd82ae1a2c0cb8aed15362a645e88007006e36a40fe8ca29b53045c6638f3683fb1a2c0cb8aed15362d9c1fe848d18a2324c0a68cc90c86327c04086e11e52002c013872f1b5208d42fc8cad0c3a13dc0fe828c97ef0a546538c9308162fdc4038c05180e302455b8ab915762ebc5738c3d172a0584283810b09923ae464f806500e2003c7088c9d023a36d46514e1186b2382c1ea4db58c8617ec664850d00ca36d25fbc40b0d16065c5768a9b1532001c01b8c9908b22d9c1fe8af5155631345778a9f17d22fdc5e88295194e11cc654825d1926055c0c28e1102c239a45718ae7099e124c5598ab918f6301c6d7880319561ac46638f3b0fa21c14397856d0d0202040138f5e9c231a2c0cb8aed15362d9c1fe848d006e314436f8ca902ae045408b8c9d194633243218c9f01021b847948027004a1cbc6d485f9072632b430f861d0b5e13dc53b8a751b02289c5044cc98bf617dc0138cc8852b32642398ca908160a541ef8c9d1c22341c651811d02c22b945738ab715722ebc60387ff0f661eb476b8f209c6b3d1c64f4e1182ae102c345819715da2a6c54c8007006e253c2fd8a73004e0202683c6471cc50a5664c847319521164205829499ef05844d2cf6315c9267e08b853d02c215cc447cda115c90a56795868b032e2bb454d8a9916ce2f4400383fd052a200c6038c0915722aec5738b9502c2141c08b8f431946191c4a842958d62331c33c8ca30f5e191c115cdbd195908a664980c9051e3252110cca501be055c06b840b08ae06340098185016a170c06580bb019a325464d82950442079c23a845b08e207bc6548c991116329c4cf8cab097e3e2412d82ab045209f413f82270456223c1ed8c9d19ee001c54c8a9b15da06643418681134a3aa267bc0cd193602d401b8115001e05841658ae5006a2adc2868baf1c652b4653b8cac911f0e4c165800f060211544478f15139627444d286ad0d0108a670884050452096a14ac0df019602ec0ab80d7194a063400982950442079c15580cb192a061405a80cd1936004c20580bb194e0634110847508b607bc4cf8cab097e096c65484711932089c1158e9b192a12fc6b5840b030a201c40286910ebe06645768a9b15322f440038679006e1abc3da800f0d0232b4013896f1d261ab24cfc771100e3cd44cf8198844332542058c9303262bb454d8a99000e0884205819315da2a6c5b3833d022605845708ae715822ae45918c0704f23ddc3fd8f4c852b037c06580bb194a06340098e2b05292ab668383fc852b32542058c9303262bb454d8a9916ce2f440038295193201ec64f828f192e) (ReplayFast.packedGroup 6 0x1aac33e800b004a3dec7bec25b07220a4c2558236810f021c0048084958f086c355867d158e3dee4228b409eef07347b2c67915f63d7e6378bd29db320ac76c8006958f096c7be8ac69e7f141479f8f069ebb1f2c7a8c293192d3ca608e84d91d9d367e3df87c50cf12b1e12d8293046e12ac1c7421b84721a0c05a802101ce03fc079800f1942324401b829d1926367c1a1837f07063ca46548f51193e021c37f884510ea20cc44e88b906b622f464e8f5312a228d4328897f1946101c08e815b15c22b945608ab7158e2c145d785790af614ec29c85110a2620ac7088c0f1822305460b8a9b153e2a9c5558aed15f62f5c55481990cf2001c0f981f9013a10c410d81cc9ea72a1465684751e9d3d463318067193221144398477106622e41ad8951193a2a146568f4f89b23a7a794c88b1112021a6cfc02101ce003c023804b1b3e3ca464e4f4d8dfe15ea7a1c84d084a2a34545897e9b3f0f7c1e989191226367a794c29d192600840798c91016a3ca464c8087111232a423b8293192e3cee08c84d71e733b340ac4f3595722e4c2844f2f995a32ac4fa8a349e57109416e4f2986720fa4422888b07162d0621084bf12fd2abe5578b409e370ff40e68f0d96d231bc57d4f0794a2294c4f089e31e0326244c38ddc9793056c5708ac11792185c30a853b1d9314e47084eb986ae0f3a74fcecd02c53a2e26b82789cb73db4631476593c61d943a24e3387be329a715c021001d3856031806f001d38462cd859d1bbb19e44158db59bba2f5a6d4c7e314e9365647c893c9a371eac3e58cf994ea32b267ac9d7108a225a674cef709b63b325fac0b5019a2cb61c98c9a95f321742bc4af591c20dea578c2e309c60ec2577c34509be0eba551cc1510551ae6609882a867b1f8465143298a72185a14dc59b0b3e359a110c87511023d420fec7990f0e1a020c9c7bd09b609e206fc06500e2003a06bcca501be102c0c680130442064c0f481ef01ae325c194816115c22b9c5608ab91646301c1398807067a1a441208b2c839f2aac57a40d7832611c464c8475195207bc0fe8221194a037c06b8013039e329c14d8241016e062c4038c05180e2adc55c8baf15ce30f4616429b88e2326423a8ca903de102c009829b02c2391c5728ae7156e2ae45d78c07100e1a44398819915da2a6c5e886790d7615e468d429b88ea32a40f7840b002602d404586b90d2206645788aa315a62fd406e829b175e2adc6028c3b100a1cc43bf8acf91ae250a35cc1ef100e302455d8b950a0e022c2388c9908b632842058013030a02d472d8c9d0d72326c06e8acf15362a645778d95000d1ae60f78471193211d47198ca88943153c0038ba318de2a7214dcca103322bb454d8a9917a2001c35c803d194615e471a8c9e839f38ac0c9c22101be055c0e7819304720aa20c9cc9708160634009819315da2a6c57c8b67067a0a6c6da80051e1636a214dc08b1b69073e06f81cf192607f411080d700260a3c64a8241053632942508ca099a7190c70a4aef829a33d2250ce691cae10b4264840b100e2bbc3458c9d032e132c745429b81be02d406b81fd19260a3c64a80c9193602dc12081cf194e32941108ca10816004c2508507099210b472d8c9d15de301c55c8c3d180a2adc62f8baf18062acc63d840b194a1284283842d1cb6055c6698ca919d2328c08b800715322a745528a9b153e2a9c5768c5316da065c1fe86730d161a5c267829a99d311cc64c8c9d085a042c0c2845719260a3c12e840b194a17f46748cf515362bb40cb86830d2e1a5470883fd16d22a7c56d812d007a15cc64f8cf90c863a7a708c3db0992133c2498cad143224b46558e2909763b2267ac3db09922a645b3800707fa00dc2678cad0fe224b453b8e2907aa0f5c164835906b621b400788330a5e00d2674cc930816115c0c286df0df233d41058c9f0e5e074c3218ce899a7301c55c8ae7180a2adc5d78c930816115c0c289b71c223ae464f87251c6a082c65181d1022e001c54c8aa515362a9c6228b6d07fa1234669840516fe32aa75cc40b1d7138d63218f4e9c2326dc649840b08ae061436f868b0416065c0e88aed1e6a2a6c6558b6707fa12342028b7f92e212ec51c4aef9926102c22b8185100e200c36f868b0f561ac410581971e42074c0e88aed15de1cbc3d687af15362a7c3408ca3195a2d9c5bf8be9125a0ff453b848d1c2210144db899d12e61c1423c86ad0ada0c4429588948943324c2058457030a2e3c5ca8ab3157631ec604880710061b7c34587ab0d62082c0cb8f2103a60a0c0e88aed15ea1cbc3d687af0e762a6c5558681194632b454c8c4d000e045464e892d14ee29d42508e1190c226ca250c9b71b5e32ac4b789f513f2360451c41cf994a035c06f8221194207f40e78c970816004c2508c9b198e38441208e571e9938466508c970942326c663840b031a004c0c98e1115da001454d8af916ce0cf46d48b2315822e3464b833d0a0d36a6139827908623c1a663c1190236331a250cc970816063400980c90172064c5768a9b15322be45b38bd1000e044c6d4869109420cf413984311e3536a6205833d1eb9191e085811d193a0f7c27b891d07aa0d6c6dd41cf816a324c1478c950192326c05b8241002636a472b8c930816115c0c2880710061b7c34587ab0d62082c79081d3039e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc08182971d77003403f4d7f8cf22f5c61a81b9154a001a6a3c6171d7615e2696c213041e359a628c6151d92185a539c0f70bf528ce6bf8c508cc714e46844527946632aa156c5271946351c7c68d2d055a198c04381ab052e07fc64b8a731922046c4a78fb5193a135c7348c909f6b324464c8fb50102012c1eb83d309920d6c6dd8fb719513ed6013802500421ab41c6884506b620cc6dd886519520f5c5e8c47309923b3a539c04702a10ab66968d471f1a32442938ca31932021464a87f90d06208c3d58a73193e021c0f38297192e2f441568c9c97cf11cc2854bd1823605845728ab7175e2d145708ac11646135c745827b0426083c7d9867917a22f4c5eb8a9b153e2a9c5f38afb154a3ed43818fb788e63b3a7dacfb30af215ec29e80070396007422c831e9f6714e435b857894e73244651867d0cf625441ef8c9d14e6047465687f709b20a5c6498fb188e23b3a7c0c5fb194129ce4a883df193a324465187e3192e046c26b8a731d9d3df643f89149a5b351c7c68c910a4e32647be8c97052e324c04384710cc6208c3f18cad1946217c69689131f013df66488ca3023633c47344d478a4e32643348299054205ec0ba8c9308e2351c0058027004a17ec65089511f623df46554fb18cfa0e4c1c6885f096a22e4419836712ea24745058a2e9efb325c67888e719461a0c7be882f106a0e4c1c68dbb093e32a41b3891d195a1f2c79f4faf89923e3e1eb8c9c9a8f0a8414c8c9702ea05ec33485271a8e328a54cca99000d3df664b8ca30d0619f433d88e719e2245465687f70f96208c28287150e262e446548c9f156e3cfc5d785111e992d765ae83ae9a8f254442f8d47071e0e4c45c88491065351e6a3838d083a212416e4d4790be33c44738c99192611c4341867d093e22e44198dbb106a211443f8ca9010600341b3891d195a282c3e58a2f1e7e32aa293c6510a4e0a840bd817512a2245c488891f10fe21241c68393093e18d41b34d078046107c0d646358016003404145278ca2021464a8f8d10461f843ef8c97195a0a8c0ff8527008e18d431784db1a0e32446a380809a0f011c33e807110fe164c439800f0d5a20cc04f80a91e5623041c88a270946281a293c6511f1a07fc683806500e2003c29385bb1a493dee5a085068a4f149c3568f7b0b1618ea7bdc845122d3bbe07585b11ef5341e3288f8d1046079c64c8c9f03561f7c65687e1192e136c6488651010a32546a3800f006e141c5c68b9117262b0455b8ab916462d1462f8ae71dde341c6508f118196058a683c7df195a1f8464b84db0ca21eac7bd8cc70c5a09e413d81591a0e25440468211018632a41ef800708e6327454e8aa5063e0c7454f8aa705c62bec5b681cb07fa1b9c4c4841113853bbe64880b50206331c0ac4d47804e00842fd8ac79942207606584eb9cf2058a14fcb930a0d06ae005800d0101021614f80851dde06ac3288f991f1d06ae14981aa843732742758f108357328c14f8c9103563bbc64f80b5192e046c10d8185033e324c0438dbf02b62b9455b8b0503f21bfc6a3421b853e3244651811b158e06ac10d8085016a1ab438b8f8d192636fc0ad8ae715722e4c40e8f9d19e21422563ceef158d3d4623f848508093bbe0d5821b0cfa1c4c1278f7c810b06ac12a8084968337c40ad4ac7835603fc0108f14810b2d040d58021001e03fc10d80850e2e067c0328ac692332af457545438a721b9c4c485751cb6271a042ca85195a2d040d58021001e013402580ff016a021414f8c910cfa324c7cb85430cc624646518f930fc2325c26d850917262ae45738159023232741ef891f07a618ec1ad85be92330a7c6488f97150a32b46748f508a87021414f8c9119262a346548b4103560084007804b016a021c7a98c9d1d820fa41e989131232150c1c544f189e232720d5c1ab1ddd3eb625f8a3883570a7c64881ab0cc6079c0438dbf07d219446518339071a3b0464e8fab823a39427cac4d71d9a3bda0d5c1ab1f2a3ea67ce8fa786723e961f4888110ea20cc45c838c9f3b0fa44a84f95968206ac70a8c931f2e3e52039c07300ce003a7cac29f19222a146568f9d194606ac7d0888110ea3e544194fa387a632727d0c3e906720e327cfcb910a093e760d580850cf63e6e7cc83e911020ce443a888d128a20cc1c688bf0c7601346b24f9987d2220448b89509f2f2a3423a8ca89f2718e431f88b70b7d3e4637f81f91e6b37b428441ab810a0a7c6488b4119323e347c8819f035206ac6498087001e013443f888910e60b74654883308ee3cd448b863b117e09441c84f3599463cd46568f93129a0e347cac35b1f013e4e33e867b1f253cd6542890f12a20a4c1ef8c971dee327457384d71e693e4614f8f8d04361ab42c98f9087b30f6464e4f9390460a4c3fb4f91853e3e3e14e80869f1b19f43898717010d021614980849d8b0b844c28454810b086c5a08047001e009c01186ad0e2e19f4389829f103e0544042814f07d220747624b41853e0a745a04ea79d4e001a7c5cc5515413e1e4aa8a1e9f033ca464e4b41801a002c5a0807e9efb164c3564f7b8cba17da5a0c88d00f9149e2938581122e18ea563cf150d59086e14e821a95472a9c551421b84360a7c4458889010d086e10d86ab0cfa2b1c1f483eb1ef601f400688451e562d047be4f7b8436) (ReplayFast.packedGroup 6 0x39446484165808e059453985f7004e02ac007416d855a2a346548075193211cc0428c951942335403fc16d192101ee5cb857b157a2ed2011c2ad151a32a403a8c9908e6021464a8a85195a194403d807f0216011c0078027004a008401185fb19420e2411489170ca217ec5458a8d0cfa19ec1c68393093e130c21086ad0e26203c44b8d65106232da114c085192a0ab45428cad15162a346548075193211cc03f810b0ca201ec023800f004e00842fd8ca10712008c012882f04520e341c9849f080a0d9c4bd813f1f1a1ab21c4c3eb07be324464e80cb06b7056426c8ecc84530ffc20184c3197101fe03d8651055a2a346548075193211cc0428c95151632ac5428cad0d0601fc1c48c9d123e1d941148009006e012c02683d307ae18ec31f835706b613243d5880f0fc213ec64b83ff0856130c2828b8d171e2e445c98ac115662adc55c8c8716362d145738eef016a03dc2f38c911ed20c7c18e897f106a211478386ad10ae3d4a15bca9f056d25fe419897f10a21ab47a9c2f9030a2cec1218a9f04220ade54e8b69000e0adc1fe4eef8bf60e4c29582dc8ecb01ec1568a8d195201d464c8473010a32546508765192233560658bed8a162b1e5c9888d95722b9c0b1438980f60ab40428c95071232843b28c9101962a1465684d909d51d96328867d0cf620547c9804d001e01b46b24389855a2a346548075193211cc5428cad09b2140c5c88ab7168a0e5403f807b0ca208a40268389016a03dc5468ca9193211cc5428cad09b2140c5c98ab915ce19446488159023222321c4ccd5063e0abc1c68393093e0d9a03fc94d055901ee1568a8d195201d464c8473010a32545428cad0cfa3bbc650807b193a13642818b9315722b9c1c4810b026601fc6484389855a01d4006800b0712162c0d582a101050e263288945102a18fa03fc0cb02b101ee006800b0ca20f7c48f814506b20f541e9844b061a20b4418886f196e18ec3f080a509f6100424e82dd071101d60428c95055a2a14656868307d201ec6518075192201fc6498e151dde1d9456347f79232058a03fc683010a3254156807b194601d4648865107d22a146568a8d195201fc6508eef00e6327c37f8229006e012c023804d0fee2fb426484d9193a247c1eb4bed9f2e14145c88ab7160a07e40fb81871f2e14145c98ab915ce02d47a9800717da3da608681589ea702d47cb8a8b195614145c78ab316361a0c5528aa717ae2fb40de86791b3f1da46acc21304912fb6328888d992e1f844a2863e845338ac114407f80fe35623b2c4c909b6136464b8c9d0286247c7b4407f8d06021464a82ad00f6328c03a8c910196170c7cb81e70ca22a146568a8d195219ec2b68ebb1ea6327403f850509b6325c0a68f9a80ff021464a82ad00f6328c34180751922032c0f3856d0b863aec328867b17262ae4573815b02163e6a03aca8b19562a146568a8d195201d42b18079192602247778c9f1f2e328437f877b0532325c26d8505171a2e3c5c88ac115662adc5f68b1b18f62c140fc81f70312061c0de81bb0372001c5528aa716da2f5c1fe8679042227943e187650492172450d407b855a01ec6498f97010a32545458cab00fe32843bd8a85195a2a346548683111a327c37f8d9f1f4232726cfc90709b214145c88ab7175e3ee47df88db1192367c79f4d2f8ac6038c6978ebe9f7f14145c78ab318f6286c50f89551e7e1f147a14fa19f7e32442b180e306b23e827dfc07b111a021403f81571d760ce41f48ec107193d0e4f089e31bb92ece55d8bb29e2b26f42bd4e2787fa389c112407b9c2a0ab45428cad010a32545458cab00ea324403f8ca100f6032c6da8c9d06b201bc38b877b07d22a3478a8fbf02b62b8c5598b1b049606143568f4307162204210897e9f7f01d4648811b052e325a6dac4d9023a3dea03fc65d00fe324c70a80eb0fed01fe32e83e9055a2a34654807f065e3afc3fb80b5004203ac07b800f1922011c7a98c9d101b0d6c1e947f79d7e17dc45f8fa080ff0ab47cb81e70cba17f45458cab150a32b45468ca90d0619f447387f70bf617dc01385210a5622dc64f8e850b821bfc64e800d09b201fc2828b8d17220a645608ab7192e321c62f87cb1a8a3c1a3fbc5fd0cfa03ac07b8c911e52327474289130a5617042f842ad8cfa0ab43fb869d1792203432e85fb0be23e7407588b70b812f263288f98901b32843fb87170cfa1c5436f8085192a0ab44468c9f1f7e158c6488ebb1f5219444068ca31792251c1f4867b067221d475f838d117a29bc53a844f13652f2634180cb195a0fa419c8ebf071a22747608c9d023a241c0ad8ae5156e2ebc7dc857b0a222f246cfc82b1b6a367a7dfc7f70e2e0ab4446800b001a01fc33480e31f513ef626b85069f771364528488b8bfe15d23fbc7f71026197404286690ca2328c156888d07d23eec440888b06723afc6548fbd054638540ff806f06be14c41c6838b0d5a0294210897f144e23027decc91052e324c75d8475071a0d6c45e8c9d023a3ca47678e3d9c7a32b27ddc9470fed3aee0108ebb02053ee629d85789f6b236c7d2c5110bb93b2623a8e9e8fef0214156888d1f3a208c7cc8ca30fee328444083391f4a3afc48a817501d6244c6568c911c2a32746498dbf1e511fde7cc8f9d0b8619f433d888106723e9448a802102ea)) (q (ReplayFast.packedGroup 6 0x32840728c9081e332840788c908cb7327c648865b1941197e6508ca50cbe324232ccca7193e1964650465d9942329c32e8ca48cc3329c648866119411c566548715194917862f08ca08f3f1e7c64a45e98bd232822f7c5ef19411e3e652878f19551e76655879d19291e5e64a8cab0f2e32926c5ccab1b1632923c3cca10f0e32aa3c0cca10f0232923cdcca10f3632523cccca10f3232aa3c6cca10f1a3292404c809194917b62f68ca084af095c64a4793994232943c98caa8f4708e42e187f90f451e963fc8a0d04721e923c5ccab0f1632523c4cca10f12325212cc25919291e566508c950f2a3292515ca2b1955206e40d8ca48fd732b43f58ca28fb3328c3ec8ca48fb732b43ed8ca48fdf32b43f78c968fab32b43ea8ca48c3b1874651480b90163292408c81119491fce3fc825d0bfa1fca3fac7f9147609743fa47e7992e1f9c65147ed992e1fb465147f1994632b43f88c968fd332b43f48c9694c7298c656428b8516325a144c289192d205640a8ca48fc7329465687e3192d0cf6652833d192d1f7664b87dd19491f5e64b87d71949208e4118ca499af32746488cd719352a4e50687f9126e28ec5494a8f941a26dc51d8937151d2a465068a3b0ff226dc54848138c76204c3204925924a24ac41940f3992203cc64d4f7d8a16141c22c846509960ff27b4c9e507f93d8637e8475100e3d7e4e38a75980a29be6308c5e889f29d42278a6e9ea7235c46c879f99561e7c6504a778e2e1c2c34047218e42324a11dca7514ee27d44ce823a9e7b27d44908a749ddf3bbc3f287eb0d013bbe31f863d14ee1b5c2d686809d77103c0cb4eb98236057a759c11d15dd3a963a88a0a87af0f3c1eb88b9125f217c4974e819312261c2a686791ebe2e8a73fc38f066a0e4217dc1d105f611ec22a4ae992ae25547804abb95d20c7455d8b489cbb255c0c586f703f23bec4e44b6585ce0b9476c46398b6218e255ecabd16c938ae2f780f101ca003c03085590b2d222644388889b7f136c08d87cb04f536f62d786389a2f154431c4b7192822c2e0af8ac198822ae66058ae8956f092412380c3016e06245564ab3953627044df846f0dee2542555c93b18722acc63d8aa79436287c54fc9e513c62a6e4ab895912a128ce04f8e2a936b1e3468b497f90be218453c497b905e20c4449495196e20ff248dc6fd1009244e3b88802911321ec41947a78dfa391a3b2c37706f60d141a482b1056a3c3a245c5f10b0218ea244c4730a110f7e2398e9e87a73ccc0b1406d896612d43d340238046206403642ad993a3acc65641659d723272042c48b07fe1222036c3d3010a2544042888907a605941568c9300da327c6de8ca91932008c3c88c9506d21d9214ccabd1615059665683d3010a25440b28c9102ea22241ef8085053232a46dd887d11720e3c1c684171e790a6614c8889867e0f7e01183df02ca3244444881b1f3922262b180e31f4d2036108820f15591f860de8d7e87bf0f4c64c82ad192602140368c9f00461e4464a836907be36f465489510ecb1bfc51d84711236245448e8ca3106a32745f38b91156e2c145a28baf18be07dc0fc831f063a3ee44e38fb30312061c16382e31466266a1efc3d3010a008c34d87910d4619ec6c58cad053232a44ee8dbb10fa21c44da83ff0806254426188b9071e0e2c01082dc853319ec0118d8b195632641568c9308e20f4c0b28c91010a01b464f878d19421d7434186ff07be0a6464b43df89b614145c78b9115662adc63d8b0518be0e4c2fd89c7130e3d0c50d88c912a220ac4738c151e7e2a9c3e183d597ae19e21e9c81b00450e267a18a1a855b0594150c2a119210596011878d194201b43c88c950196055c042816315ce2ae45c98165150a0e2414b82ac87132a1464b838919322f9c6de8ca887133e74678850682cb008c3c68ca100da1e4464a80cb02c62b9c55c8b93195a05940408c96855b021c75d8fa882cb058c5738ab91726055c2858297192636fc043408587d632441ef8c9d00461e4464a878d1942032c0368c9f0eba058c5718ab3163609241258ae715722e4c5728ab7175e0fa404381e719321a0c14b8c9709ae084c1088501081611641fe8b6716de2a6c5558aed17b2065c33c85130af61acc2ba408189b6141a036c0230f1a32843c88c9500da324406588891952058c5738ab91726142c239847500eb3a04649406d804601e403b8c99192601d46518889195211dc036407587d6206c72e406d8cf6362c65583eb0f1a32843418075195a01b47524075950a3df44a8406d8532325c3ae806d0f96136c79f882511b63efa036c3eb11ce206c4a840238d06021464a82ad151a2a2c5428ca9195632b403a8c9908e6008c6518165010219a41f5881f05320a8464b8c930f96136c2828b8f156631ec1c48c9f00c201b400783d307aa32843bd839287ab148453943d3993211cc79f88e7120e32741ac83d307aa112c7b045fb837a39fa1c9c8db1f0d0e26239850517222adc62f8baf160a1bfc0fc89c9030a254c35682298a1a15ea0d5c913101902060b28023055a2a346548075193211cc0428c95192233542858ca11726197455c8ae7010205b605a816281033244651867d0bf617dc0138521035602042e0804b1f5622dc45f8c9d07be0f4a0b2c2ad151a32a403a8c9908e6042c0b6865d02ca) (ReplayFast.packedGroup 6 0x59c648424d849a3252102c2051925095612a8c9484a3094464a429d992a324c14e8ca499a33bac652417382e632420bcc1791921206640c8ca482fb05f46484a5f94be32b252cca591959203e4078ca494b7296c65649d393a632a24ecc9d91951288e5118caa9297252c65349db93b632a252bca571959297652e8cac928b25146534a81994e2a046564a83995232945418cac951332a46558a89194929fe6568ca514fe32aa546cca719522a346524a87994e32a45438caa94f732b46548a7b195529f66538cad14fa32aa542cca7195a2a146524a8b994e32945458caa90432084652481f903e32924a6c94d194d2a5e4db8cd0935f26dc51d89ae92fb28344db897c8e5726dc2b681e70e5522464db8a0d126e1fe454b42df8ada26dc49b889082af0da416f410986d208e40ab85c30211040e11c85c302ae040a6afcc9d1abe32421fac3690622055c49b83f4820b08e41b485c302ae0412154c2390ff209740ab82a88557079c3fc815704ba0aaa152c2390ff2079c12e8157054926c66cd8c90912b15b449b8311112915a62b685688acb15b42fe85648ad717f42b545678bfa15b42b34933936e28ec4d84395872a24dc2fe893292630e5449b8a3b1261352e6568d4b1939260e50689828a63170c2b68530930326dc4c0463b8c76328a6bbccab195a35dc65243d187a232726a6cca91a9a327a65bc5c3196e328a6c0cca91b0232b2504ca0d141132f62fe8cbc926b0e542fe8a3b126932ce6488cb31945282e51d8a0a94f329e46564d89995232b46c48ca49b0b32b464e8ca31b0a329211ac2390469130e5068239098508ce12e8239046506b611c81e703590a9e3fc823903ce09741534d6f995632b46b78c9c9afb32a46568c9d1afa32aa6b8cc9d195635c4656425b84b632521b0c36119390d961b4836486bb0d7464d4dc59b8a326a1e4c3c919390eee1dd8c9c86fb0df464d43b7876e32721dcc3b919390d7e1af8c9a86b3326c1ac8c9c86c70d8c64e4367872a0d9a51bca37195528c65188caa945f28bc65543cd879a3272196c32d19310f0e1e18c9c878b0f1464e43c187823272197c32f19310c8e1918c98864b0c9464c43b5876a327217ecc9d05fa3262186c31106190c861908c9886570cac64c43bd877a3272184c30919390c0e1818c98861f0e541874307860e3272180c30119310c161828c9c86170c441ca830a936726dc4d941e584ba07920f1c1e704ba078a0f0c1e704ba07820d8c1e7047206c26b6ccad1ada3272262ca0d04720da426244b5995612d464d4357993a0d5c64d4d7b995a32ac6bd8c9c940b281465649ff93fe32aa118c231192d13b665684ed193913ee51d825d09f50f1e1e38c9c87970f2c64e43bf877e327227ec39504ba28ec27e42838506325a143c287192d09fe13f8c9694c3298465644ff872a097451d84fe89f30e5412e84f889ef32b464b84f7193913c62788c9689df32b42778c96854708e40f3815704ba0a8a6c7cca9195a363c65246378c6e328a31fc63f194519063208ca29b3332946568c91193a3664651452f8a5e3282291cca10a46327a665cca11946332c64f452b8a5632822bec57d193d14866508521193d14b62968ca08bd717ac65045259942149464f45298a52327a2bfc57f193d2a564db89370ff228ec54a4d5d9922357464e4d619922358464e49dd93ba32a2105c20b19250a8664982a1194936466548cad193a32ac6c88ca4997332e464d438b8716326a1c8c391193528e651c8caa946b28d4655438f871e326a6b5cca91ad632aa041c1e70ada0c44041466b8ff217f42e189370ada19aa44cc56d136e24dc18888988cdf1fe40ab85fd126e15b4337489b862226dc2b68937113519b63fc81570b8615b42fe866c8ce31fe449b856d0b86055c338438d871a326a2c0c581193d019e64f8067193101e664f8c9100f23262038cc9f00e2324a103c207192501de64f8c9100ee324a6e6cdcd192101a66488069192501be64c806f19250cce1998c9880eb01d464f406b993201ac648405f9922017c64c417b82f6324203ec31103ce055c03e40878622079c0ab856d010d0fc6188839506d224dc1f842dd86220b7216dc31106d20b6a44bc9b70ada0c4444b4085862226dc0f3808491270c444db8937112517962f28ca08bcf179c65045e38bc63282310c621194516ee2dd8ca28b6f16dc65045bf8b8616fa6c6c5fd1b1a32722e0c5fd0b8116d62da8ca08b6716cc65045b1994216c465145df8bbe3282083c3690472170c083410184720da40ab810082a317f40ab825d02a1053e1ca825d02ae053a0a9c39504ba055c2fe8152851b0a3464b463d8c7a328a29ac5c30a6906d611c81b48367079c0d941af8472079c0d745338ada14ca386cc9f0e1a32a2384cca50e1232a20eec1dd192d074e64b81d319250dfe1bf8c9a870b0e1464d44b9992a12e464d44bf992a326c25f8caa81f3326c07c8c9481e703cc64a40f79942324407b8c9a87070e0c64d43e7993632641f38c9087b7327464d83db193103f664d80fd194103be64880ef19350f7664d8c9107ba32722dec5fd0b8616f20aac3950bfa09740aa43ef872a0c440ab836907dd0fce1ca831102ae24dc1f941838306324207dcca101f63252324cca1192219246514645994232943228ca281d732840758c9a81cb))) (q (q (ReplayFast.packedGroup 6 0x32726edcca9141a376a756ceb1194d38fe6538ca91c7e32b26ebca0d1952375c6524d739ae63252224c4491959349e6488ca71a4e32b2744cca7193a3b0c65642ad855a329a493c927194524ae651892b193924a66568929193933fe7448ca29243328c4908cac924732744918cac94cf33fc653491199462444653490f995a243c6534a03940632b2500ca01195927ee4fd8caa93fb27f465549f5995627d465641a7834e32520d4c1a91929268e4d18ca8934f269c6564a6594ca32b252aca67195926a64d48cac933b32b44ce8ca8944f2954656497592ea32aa4e6c9cd1951272e4e58ca8939f273c654497792ee32aa4b6cca912da32aa512ca27195528865128caa940f288465541fb83f6324a13ec27d192d0f3e1e78c9c935726ac65649a19952268465641db83b6325a25ecc95097a32aa4b8cca912e232aa4bcc979195525ce4b98ca884bb283451d8a06846f097411b41a38346324a0cdcc93033632520cfcc93033e32520cecc95033a324a0d2c1a5192506860d08c9283b3076464941d19926074464b447b993211ec64946338c66328a311c6231945155e2ab8c9e8aa7327c2a98ca28abb15746514ce599ca32a26bcccad195632a46528d79193927de65689f7195524b66518c9d125a32b26c9cca9195a32746528d93195529a66568a69193929ae5358cac94db29b465649f9995a27e465544f5995a13d464b44f3995a13cc64e447d995211f464c447f995211fc64944839952120c64c44819926120464c4485995212146494487995232642438c929aab355465049d193a232a24eac9d51951220e6548883193d0cfe19f8c9890f7327c43d8c9890ef327c43b8ca8910f327c4438c9890f332a443c8c9893af275c654487d994e21f4654487f994e21fc64f4871994e21c46544873994e21cc64f4947928e329a25dccab0976326a25bcc95096e32aa514ca29195528b65168caa896732542598c9a8b27164c64f458b8b16327a392cc9f19521c946494e319d5a329a16cc2d919350b3664d82cd19310cde19b8c9885a70b4c64c43398672326216bc2d719350b461688c98864f0c9c64c43818702326a16ac2d519350cd619a8c9886630cc464c45978b2e327a442cc99110a32a26d8ce3119510d061a08c98859332641648c9a8597326c1658c98859f0b3c64c4cef995233bc64c4d57992636c46484881994e220464c4d539aa6329a6a8cc9f1aae329a43acc9910ea329a65dcca7195a32446a88c988beb17d465045f98bf232820eac1d5192515662ac8c9e83af075c649455b8ab6327a2b0c5611945018664f80611921019664f80651925018e649806319310176649805d192108b61168c94845f08bc64b4227992a089c64b462b8c56328a098cc9d026232424b7cca31976328209bcc9d026e324209ccca302723242099cca3026632420a5cca3029632720a2cc9d028a328a097cc91025e325a0a0cc9d0282325a0a3cc9d028e325a09acc91026a325a0a4cca30292325a0a1cc970286328a140c281192d04ee64b8c9d02763242142c285192d1e46652879119291c76654896f19551c6e64f871b19251c5e654871d19251306649871719490da611c836909811f7e6528cad0fbe328a2a8cca30aa2327a2dcc5b9194516be65185af194118a63148ca28c4f189c651462d8c5a328a317c62f194518c63188ca28c3f187c651461b9946186c6504555993e1554651455f8abe328a09fcca3193a04fc6484e179c2e32b248fcca3194e247c64e414d994632740a68c96827b328c648813d192d24766568c9d123a329a0b8c171192105be0b78c9086770cec64c43e1993a32641f08c9087d7326c64883eb194d38ce64d8e331939253e4a78ca69293252465343e3993a329c1f18c9887db329c64c83ed19210f9664e8ca707ca32421f4cc9b194e0fa464c4785994a1e1464a4ced99da32822d6cca10b5a328a3f2ccad0fca328a3e9cca30fa632922fbc5f7194117c62f88ca08be717cc6504cc1993e32446608ca09aeb32946568c911aea328a6b1cca91ac632b2390cc9f0e423292101c203192516462c88c9e8413082464945838b06327a2c6c58d193d1c3e649870f193d1c46649871119511c2e652870b19251c1e6528707193d1c4e64f871319491c8e6548ca50e46324a38ccca90e32327a2c4c589193d1c7e64f8ca50e3e32a2396c7f90ada26dc0f3872c8e53079c3fc89b70e511c9e3fc856d136e1c9a07fcc95194203fc64d40f5992a328407a8c9082d705ac6484387870e326a073cc9b01ce3252071cc9b01c63242127c24f192903b664a80ed192105a60b48c9082ef05dc64840e1992a038464840e9994203a464a478399561e0c65245858b0a327a2c7c58f193d16562ca8c9e8c9f327c648864f1945192e6528ca30c96327a2c3c587193d18963128ca28c87328464f8643194534c66538d311921195e6508ca50cae327a332cca5193e19946484eeb994a3bcc6534d0b9a163242326cca7193e19346514e8f994e3a3c6504651994e32943288ca28cd3329c65286691921194e6528ca30ca63242333cca70cce324232acca7192219546514297992e324c14b8ca49b373bf464b4293992e32541498ca4851f325464b828f1925205e40b8ca484a7094c64a4ce1994a338464b42018402324a0ffc1ff192505d60ba8c9082cf) (ReplayFast.packedGroup 6 0x141c2648c9510ea0c3a64ac91d1abe32c41b18ebe884f3f2c6a98fc508ea115c3348fad0cce1be43308773100e30246058c6507fe0b3c0d0842910ea254c1878c95137d094e7e5825309763f34213800e84a73f1422b86691f5a199c6a986f90cc21dcc4038c0d17322e5c28384d904a5109e7e58d531f8a11d422b83ff059e06842148875061e109a7e6c0e31bc53f2e7e282fd1aa611d43348fad0cce1be43308773100e3f266068b99172e3f1e7de8d9a9f8b19a47d686671aa61be43308fc38ee639ba7e0cb99172e142a7dfc7b909b23ea27d6c6670cd2354c37c8655193205cc6e78ce70f76246c6068c091732302c5cb8c650a12132426d8cf109ae3e3c19689c7192b261464a4fa99cca20127d3cead1aa611d47374fa194aa28ba64dca87151611d437c8c9a9f3b08dc3f287570c813e6e3d58ad09f330d640718d969f2733341a0885f0ac604c41ac8fa29f1b29f425d84011f1a1d743b980f70cc22cb41c78f81084a0b5c16a8dc50a6628dc33e8a0a9f1b2a1c23986f9100e300c6068c0918fa2e646058b1b172e31944e48f9312a62a1c23984bb128a225c4328f8d05aa357c7c78f97899214127c9c95309760b5c7c6cb2d085202d40c2824a9f13371411c4f879a563dfe43f8e849ebb37146484f538aaa18fa613c75d0ee62a2c51c4c139056309c62a8c129e7b19a45458d2a9e57261c5294ca38bba143c6514f1b836e016c786c5370af13bbe2af8d989daf2c745e1cc3f17853a96760838a9cff39540ad4e2b93ea3afa692c3ff08020f447d184fb0275341e06a8ce699fb28c451c874b141533d626784d509b63c6a5b4cc6f16d20ff2656c5390a7a32ae0e58f0d07f932a617e800e994f2e5464fcdf91009327631d863d0da2359264dc7731c09069e0d3856302623afc1978ca6834f108c0c283411aa2252c17e86f9034e060c05a824f0052003c0728773100e33f412541a78276357c0d082a7034d094e6a786610cd2109c75f8c9b083e28c451c89fb0d4a1e8c1294c9b884e327c6a98c9d08ea326a653c3631f45327e4a38d4e9937353c3348d530caa1ee448d8c09181631946018c7d177e2c6c33386f90cc2101c1ff8ebf138e227464d898b096e03543b982490496062c6524c9d9a9e251c6ab84271a9e19a433386611aa60ffc75f8c9b096e10741a082fd193e19ec33f8c9d0f46328645e8a2e993f0ffc65087270d36327c5174ca59312261c06a8ca311be20ac7808c1504323b5a651c5dd0bb214447084c9b946210a445e8327059e357c7d144279a9e199c6a986690df219543dc866107fe254c210842712ee25e42128e851d7e29d46ab8c9b06821c9c17e8ca1841607946cd4c9b94ea326c51a8c9f917a327253ac475123629d44e44c9d87fe10046cd817309f632c264dc67f0eba1e8c3fe8c09181631944e48c9988ea373a64ac3ff14fa247465d8d5111023afc33086550cd235c44fa86f909ee340c3dd88051812302c6328c9512a6108454b89c9146a11d43a38d571dfe1fca64aca2f14621d1c25b87f30cf61e8a38cc41f14611c3638687190d01226e48a844e9133226c4168898902732944098ca2924b328c4928c9c889f113c6564c939ea6325253bcc9314ee329211dccad193232ac11d8ca89477328c6558f3d195924de6508cad1dde328a2feca3b1d490f5e2fe8937193a28ec1eb492f926e28ec2fe892e992f326c73f8c9885f7324c64c8c9d05f6325a31ccca10c72328a648cca71a4a327a444cc91194238ac64f4239993e222464c41e78472079c683431186223caa2b6c3110ada33d2011cca71936008c6524f59994e3e5c6524e85994e3a1464e4f5199263d446544073993e01cc64c4f45992a3d746524d179946345c64f448b993e32842458ca2922f328c48b8ca69d7f329c75f8c988b87328c2e18f92922b32b448a8ca692ff25fc656421b8436325a0b2c165193534be6488c99194e34bc64d4ecb9956326c7d68c949c2b329c64c8c9b1f32328a5e4cca7193632646518bc9194929ce6508c9114e6326a6d4cc97194a36a46564dbd994e326c7ce8c988357329c64d81ab1939037e64f80df192526de6498e15193126d66508dbd19451fe665089b5194901b63fc85c300da326a4bdc937136e0c444bd4635862215b40f386349bc73b2c64d4a0d995228346f18ca49c53326c64e8e2919313cc664c8ca919563e2464d4647994e32b46548c970c8e326a5bfcca919562dfc64d4cc79942326c6638ca69b77329c6dd8ca89e07329c64c8f45193533c66788ca69993328c6648ca0852b328414a8ca68ac732442b18c989b3b32446ce8c929dff3c0c6494cd3993e328c6698ca09c6b328464f8ca91c6a328a110cca71932328c1108ca0985b32646168ca881af1fe406b4e9b9952325474d8caa9b0f361c6544d658ada35926c1cca3194e360c6504efd9946325c6508f7f1921398e6538c9d1946398c6504ef3995232b464d8cab1eb2329a6f2cc991bca32a269bcca31932324469b8c9c9db732a46558eff19353b5664c8c9d19363cc464b41fd994207f465549ad992226b464b422b994e08ac6544d1d995a328c6538c911a3a326a748cca7195a3a446514ec3994e3b546544e9d9d3a32a2675cc9f19d6329a760cca7193632747608c989b4b32a45068cad1b4a3292758ccad1db6329a694ccad1a52)) (q (ReplayFast.packedGroup 6 0x201423a875d147229ec0d380591fa5402e1bd8b5518fa087a804c77311b2201c1bd90079806401663e8b54a003366c5a58fff2002142c801c4751b61400616482af02ee26b40ba8179016a2e3c5c98c7d187e2d5461e837b06e623641a180e5001e0c9c11c8fa320023d5c2aa500180b60a147ab89b49fff11c4157850b1f5b2e446308b45063d38b61a38b64969705dc6cd8ce102f203847d684711ffa1bf4157884905b603dc695877314fa38b45a58b97062e14241708fd29ffb2a1c6954fad884a10740bb817910be25144248fad106506be35481ae9ff728dc12d8ff98eb2282a7fbc6ff054125de12b882f105a25da71cc3ff1f8612da12bc9171f7e3a12070c257128a095c5458a8701c21be46a84aeb82360a3a446c0fb001d038644680e104ae2a2c53e84071c722bac6a88ebf1fba058c5738ae5187e31846038baf100a15e43d587b90a6e3fd62d786369fbb2a2c6a88a7d016a03243cf82211f021ee42868ca59ede2012575ce8f0f7220147238c0d022e04445cc8b9715d6058c0628007194a2a9271cc88d10ea038412b8a8b14fa2a1c25d8de301d603f405a800f1c723a3c7edc1630f7237265738dc9100938e675f8fcd09b23a7c22b847500c638e2446c87501c2095c5458a7d150e101c7fa8d511d7e3f7437c888d05923f345fa84d91fb63a7c22b8e3987fe0b241c58fcd06820d0c45f84d9061e0b8402880590c7603b408e88051c720ea27fac94b04ad3fce3dc8f369fe33b2403a4fef957a323a12bc2571aa53f8e27c8ad09a33132426b87f115a125e62648ad084af3f8c12b8fd901c2354475f89470df227d47f78d1914621d744a98979100e30346048b9918162bac63289bf130a340c3a386810fd63bdc3f74fef8df20ffc25d84b708420324517875d1fcf201c7f2c7f718193f8e12b8fd91fc6108475f89f5103228ba7f1c2571a32095c40c8fd99a563a964878ebe9a3338ac51a42579d4a095c7f38651120e197426c8fe501c23f64328811d0cba0b241c58bf5068634647f14fed9a56220448b4fe781c2095c75284d91fca3f9c27580b5019a3fae3c98fe99aaa34aa7f3c2c9071636f445c8ebe9fcb03841ff84bb096e03242838b93187e2b9c4408fe31a563f5448b4fe38ca23f5608e815e9d4b095c07083ff1d4a12ec25b80c91a9e194432e8eeb080e3afc44e8fd49d4b3f8c1648ea49fc73f8c75f4977880220cc4bb8cfc9fc7095c0708407113a353c775865d0ca203347eacfd50dfe3f8614b8fdf82363f5e7eb8e5302bd3f5e5c980809fab03340b18ae715ca30fc6308b93175e3ee42bd851110563054652cc3516da3f5212bc0e1194a35444408ebf122e34ac74782571fae3f7637c8407111a12ea7ebcfcd019a101c37c8fdc9f9b0b247e64257994a21d444089171a563a3c75f8d510df2038420384d91fb63f5c25d82569faf1be4446cfd7019a223212bcd2b1d1e03841ff82c91bc60e2c05188bd146228d464a830f0012040c12b4fdb880e0ce47ed8bf51fbb058c5738c3f1fad3f6e25d8fd9819a13aa3c5c79d0f161a027ebcb93180e201440387b50f5e1dac33c8bd917fe2dbc7eac507099e13541fe4ca59aa21ee407086f9100a30345cc8aeb194a12ec1648de3071602d40af811d1d8132963dc86f9100a30345cc80e115d6094c6524d259b7e0a3a652cb970a0e142c26d87a988ea0a3a129c0c902c5038620383ff04a6349403c8d5701c232ec7ea87a91aa61bfc7c88509171e2e446958d4f18fa31844408ebf1a5e245c58d8bbf18be27244e3889d116a254c34b8a2f14621d7425b8ca51f7e1e4a652c98b01aa32941244fd5997613646a740e1928a34946ab8a8708ea2a2c0708a7d1fa614245ca8c0b18122e446308c5f00f23e440c286ff0ac6094c1ff8ebf06720cfc4e48953085212dc64d85b71f962012692c0e104a6354c2138c951aa23afc7d68a8b14fa251437c8d250eba39347e9c4c909b2136c09d8f8e9a4b32542138a37117a22ec69284d91c123f2c7e8c6f910093f2e3d587b90f7a04f431e4fad946222d469540e184a60ffc0708cbb1aa2354c44088751d7e0cbc1938d2b1a9e245c45c88b509b20c3c004800d00a2060c7e584bb096e108428381071f5a28ba7e5c38b146a095c08385071f5b1e4c5ca86f90f72327a070c32f01c1069e3dc87bd027a03b2070ca7d15162a1c12983ff01c213644a28d5110ea1be4187805100b2141c5ca8c0b18122014076c7ab0f7218fa070cfad05fa29f45458a8704a6354475f8327065a251437c8fcb14fa2a2c543825307fe12dc0708d370f72069c6e78a7512a610a2070c0e101da003a7e5ce091f953f3e5cc8b970a0d3f366e2838a9f97201c40287730f561ee409f8fc58b5e18f27d6c2fd14fa2a2c5438253080e132426784db09aa0ff409d8b6f17fe339c6cd8bd91d5a11d46a88ebf128a32c445f8c9d0a1637ec66e4253929619a47d6866702fa354c37c86610ee6201c6008c89190e19541298ebf128e109c64a8a3113be27d445e87b91a4a3eee4838fba992b106c2128340884f105c20e834084a719a47d6866702fa354c37c86610ee6201c6068b99172e0ffc7e2845708ea3f2c1298427083e141c26488751d7e251c18789f51ae233e477f89b2884f094c7e58d530cd23eb433386f90cc21dcc4038c0d17322e5c1ff8427001e) (q (ReplayFast.packedGroup 6 0x2a5c12d5021917a12b41b347598eb208da7c6cdc5071d3d9678d800e9ea712fc59640e781ce03e40074f1b81ce3582755c0f91d5528ce0238a329d07299c45e83d09cf737144194e3981d635861ac838e99bb03f47554cdb909a0c4265fcf65039531ee760838e987b1b743404c178236185260ac19f04152d5e46a893e963713dc1ec425782c608565608940820f33846cd8b5704ae08542388107001e038c2858df31969041e05a8407001a041c58d4c0994f62f5e5188b9793ea353258dc77308e2142c5c78b9117262e5463e8c61187e302c58d8b45187a3024125824912864084401818703162344372873d12ef0c7c29fc679058e2f645ff8b36842b101c6708d9b16ae11c412b89ad02ea05e407b80e50a16003c5c88b93172a318461f8c0b160a2d145d78c3d181208543b189770a7d2d9e47b8d60955307dc18e81b705c2016a29fc53f03ee0c741708f1a8a7f250447388050f5614fc60a8c3517ae33747a949778df639ec5ec8bff182e14fe4a18941118e234c4738cbf105615544778de4842b11c42858b95181630245c88c61168a2e3c63e8b55163600dc05a824b0492061c29f88c711a625dc10a8217154239ec5ec8bff182e2dbc814882a954311c47374977971e31f458d824b030e09245ca8c0b1812001c5528aa9186a2ffc5b68bd7182e20ac4bb8e7b100d25de5c88c61168a0864814453f806e02d41bb8495012e001c5508c551622089439e880285a3239c31d42579b362d5c168817719c205e420389771f1a40cc818877508e202d45a5853f001e02240718e3911c2142c12b8b8f106a31f458d8b5518f6092c1248377143e286c0c5849512d2278c1128e83188914fe01b8775100e300c6068c7d17322c6c5df8c7b172e092c1248187031611c466d850509aa0ff45b38b6d16de31ac61a8bff1736311460a8aa517b236bc00389e113c6290c04c86791002301c61f8bb10baa40dc415851d0a7e15e281bc8db206b20f450f5033845640c63ba902f8dfa201c816cc0d20572e645cb8be69f1b1dd423880b501ee13142858b8f172231f46308b1b18be092c0c28f8d0456021437e842912a62722115ca8104553e363ba84710a162e3c63e8b1b049606145ca8c0b18122e446308c5f18f613147c68b4b19bd40a61fe8fa785d60c727c6c471010a1bf4214880112a6270c51e8a1892ef366c5ab847102ee26b4670817502f2101c7d38977150e3e3407b80e5001e142c01b8b91172a31846058b05168a317c60490278dfa07dc0fc831f138e272421f86c503160ad46718f771f971ebc4004f8d99c2366c4bb8a870dfa2d5c042817902ea26b40bb82d11f4e11c44a28e3909761dcc1c58807181a2e645cb850909b23e347ae4fc38aaa18ea71cc773020e142c0528b951f96302c604880092ef05e40ba8ce11b3626b40bb8b571f4e11c42038fc31a5633846cd8471204e1bf471c8976a04f11c48134fc382ee366c6708179016a03dc072800f1a56142c01b8b8f17222e5463e8c6118162c6c5aa8b0518be30247e190279c6221f437d82569f871bf44e389c91312262c6888ce303f20924400818b0e7a3ddc0fb4fa788e20ffc53e8fa701ca003c1158d2b0a161bf442f8915123a2e4443f830b18c22c145d78f1b03ed3e9e53e822b0dfa3f0a5abcfa7181a2e645cb8b56a03f23dc4a0501d992a28da7d3cce11b364024403817519c2366c0bb82d1201205e4203877301ca003c5ab8b8f17222e4c63e8c61187e2d5462f8c3d203a0bf41a084570906271c7d389c8a03b26b480f901d01c21dd46a990258dfa201a811ce170c7d407620383ff203a21946d88885061e1bec4198059204220144a087ab11f226d280ec6fd08ea4072810c773100d407e203834108ae120c37e901d938e27244038fa7816a1dcc07b8d1119c61af44024b5785a205dc6cd8ce102ea2d5c80e4eed93c6286a6f2c7f10c7d2d5e05a8b5701ee142c3b9845708ea36c437d88071806301c63e8c3f163630f41258943030a23547984b578a16141c22b8475068236c443c88850df620cc6f28b5719531dcc7768cb496af03945ab8ca89bcb1dd46f24b5789b225c44fa8a7b1b0e0e760fe8a2e85a3366c67080b5055e0b443ba839d05923e9c46b837b16aa2d5c63e8c3f171e2c74285824b08ea07bc6f24fa799c2366c168839d0eea3e9a80ecd53203711d428550198fe218f2809c4d90a0d0e763ba8471073a3ab47374b4b8df638c21cec4710a162e4c61f8c3d1286235446b80f685a3109420e8d9b19c22d2c1ce82d108e2404a80bc31f128240565a28c611875404e473885f10922504449883305b6310c61e88b501ee2e6461f8a310ee62e5c6038a7b0a12200c3dc84d912490b461ce8b4b135a366c670817905a2402637e86fb1b610b4616482d111ce109420e82af016a100480480e5001e400440388050eba1eac51c8a3714ae22d43dc8833141615843aa8e0ca003301c7e9cc3f187a25021cecce11696109420e82af02ee26b46cd8179016a10047ff82c905a2400437d900901ca003c7e98c7d16aa0dcc1a19013181a301c5cc8c3f172e30f428384c919620e744a050138df6201c402875d0f5628e451b901114f6296c4fb8475196208d4285828d1726015c61f863f187a3d5a808c7b91f96069c807c5af201b15844194fd3971e300c2858507100e) (ReplayFast.packedGroup 6 0x1f5c7be507b81de003a5eccbd90cf141e64ac8a1ea0ef1f7c31f50758bb2167c2ce8ed8a0e706ec0fb50719536287a837c357071d41b640188070f761be4326506b82163e3a834c33d029218fa833c10b0c7541962ec85dd0b3a167c28885131db13da61ab8cb096db2bb40cc4aa5837606e40de8007153a2a946378c3518a62db47b48db8a0c733ec5714b15844a0d5458a8bff16a141865e38b5b97322d6a82fc051061941568028ae2a093002c2994ffb85ce0c725aacb5506f517ae2f583ae9efb1f743404f4f8d2a006c0cc4ef3868a0dda57ac2b115e92dbe5b783fc9cfb3ccc716c0cd02c5388e08e8e46994719fc3648a099a062b442548a08977f06240c589689763300c6038c7d187e2efc5d885790a7614e46514b55863e2d5463e8b4298bf117c18e4b4598d6388a54ccc6b15312c8e3dd87b7135f16ac44dc6791cfa2eda2f5c3b1069238b2298c7d30d010ce615a831e862306f40fb430b85c20c5213fcb9104fb31845a2415382a60ce43ae830b0ee612fc298827d1aa238c443f8c9102fe22f41af8a35146e252c53e8953152e13642448b8d172232246308b2318be33ac36f86fd01be165c13f825b041a0a3c08c819284ff02d407390450aa909f60a9830b0ee612fc19c875d04fa02d40519021146a28dc4a58945150e29f44a986f909b241141ef8ebf117e412408581190c7a1eac53a828e84fb12fc59688490bd609f475f82dd062210042118a391ff629f213ec849097e20c445e835d06be28d451b8a8714fa2a5c2128cdb04b610144c08337064e19ec33e89af046e09f413f84548bd712fc5968849001600bc755902104b628d42558a8706ce159641888968a6312fc42385650a6203e40198b2c8acb211c25f8e31192222f451b86a7130214d421280f916590c2e0a983390eba0c2c32c8c9102fe22e445f8d2b0bee29f405a8f4e8617054c19c875d0aca17ac185894b150e29f47c085f109b202d445f83df1d7d17ae24f838320aa17e2185ca39146a211481080a3061515960a983390eba211c7be8e8f129617ac2b28a39165a1a9c01985328acb047424f84bb0bc6101444d89f50ac9226e423875d145e226c35387ab0a66260401380311de6275c4ea820b0df6391a7becf7d093e0e0c2fb9055917e02c41b34f7d908e2b9c07e80a30a6640843538a3695cf17dc59688bf016200cc75f902119b628da0a9c3390eba1dc43ba903f02a60c2c5738e8f1bd217dc648904101622ebe24f836695cf1d7419c8771207e1dd40a9830b0a1a1db43b0811d0aca20c445e88b906ba0d7c45f85f70cb2252c7d5845715ce225c23a8baf0bc641525d7c9b7165a33741648533001e101434e81d518292b9e6a9816115ce2b9461f8c6117262ebc76186e10cf22f645ff8b6f1ef9415637c8d7320aa113c5ca8c9f8f56327a2b2cdbb20ba3afa185cf810bf23a3c32c8947117e02c46dd8ebf106640841b385c10df211cc43084a50e9e3efc53c4153905e21fc4238f810bf23a3c41680b106ce170420084030956127c33f867d04b62cb42b2802f036607ec166800f051e07fc185815300b541762398faaa0832cb4820803306ce14cc25586a904b5416e42785328adb37a464843398ada0ce46a850578c2a16642fb43398672415c25f87730ada1d7482d8e8f1c2a29f426c8507172630fc5738163016a416282dc33920ae12d425d8405097e1dcc2b6875d0bc6220453e89151aa63afc37c89f5145e2304227895313022a5c2d985b70f5629d433d869f08f626dc3f99046a0af15b43ae87710eea40fc82b90599d1e088282bc11d1aa6399c82ac50b0a0e11d426b828e8bc7047426c8e688adb0ce43ae856d0ee21dd481f84b9071a410c0198f811d1e04747d5816108e22b9c1478c3f053f135c14f456d867212fc3b9905514fa15b46dd84731f56385c7478d2a8adb415453e8339097e1dcc25a84bb080a1d744178831121e27d46958a2f089e230482886590ada1eac3a785e3023a225c1c68e470e3a0b7437d8681004a00bc77f5055867212fc3b9875d09b2141c5c98c3f15ce41546dd816302c202d408e8e8f1bd1415626c8507172231845a2905494473a3c511505588e60f7c829c0b5063e0abc1c650518b5e2302511ce61122e16bc51188c086731d741c5838f055e00ac81f833919b628e45438a7d08e61364827cfad0a11412e08583a50c7a1eac528504390920b7219cc38b05920e3c81f875d1d7e0ce4202904313fa28da19ccd531aa20c9c19b88751d7e40fc05a875d067228e451b8a7d1296251445d84d9208a41240858119193a18ec31e81db0abe26bc145845498c7052431e4339a096254c16682c9016a354c6a883370672260454b86f90d3e057c5738c3f18c6272423a820b208e075415480e6a09740fc08c811d1aa6412c26484d914fa1fc4826ca3b1d7d412e16682c9016a260454b869f066e0ce4764904783a2082a821c38b059a0e3c81f80b520862a1c53e8a0709b2411c822904902323afc46085af0ee63b241475049816a3dea822c4d9023a241c822504789b2239c48b811d208b1ee40af8ae7187e322c5c98c0714a614244dd8804a0871d7451a89fd1d7d410600580b1015a17dc2fc825b0cb2213c3548532a07f1dc43ba80fea07b08dc12d503b8e9e18ea81cc63f0c761d3c2df50339f463e3c2528364a053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42da5e9c93b17a630ea87ec8690aaa20cc00788b501421d6a87dc8b7047143e645b8d4ca1ef030c0c3815920c6092a879c8670db9349e8798d2721ea18dc2a887f90bee17c404f802d001d43d669385ad0c561c4c66585969a4f014c0278d26a1e71f6431790f18fa61fe434090ef8a4217c2693c6370b5a16bc3898597108e14844198d270d01428e85185550aa615443fc90ef014a16b42d785e7001e1c4c34088330052211435650ef8ff218f485bc5f10fa642da851c63f0c761f4c2f390a296d708444f28b6aa1db221443c8832a1d71bac874c989138d0aee5ec83d51a420aec74a50e78bee18f43ec87f8a1cb1fe4340852d1f01438e2d785ad0abe15843fc8681106614ac7c050e1a1ba18fc31e85550aa216c400787f921bf14947c050dd8fb21f4c3fc90db8d0243662908f80a1771e94849c69b0b2d416e31d8f1b8b5a179c38d85969da303ac07e800e9c7f00cc82d471b8e361c3c3404da59b4a17d42fb85250a4614843d287470e9618dc0298553001e20cc05490509b4b16b42d7862b0c5e32243d286811f021c3c2918ccb1066013c693c8610db934562d782389913148438d859698fb17d42fb863d0a4231be3a387a498db04e4635c55518c318ec62ac5af1a9931260c18dcd00c2003c2d885f50b0218ea623c63f0c7a01342af80570b5a082c0d28680987f052c7c780590c7d30d646b80c91853058c611cab91882250a610c5b11839307e2d7905114d618f260ec5f70c7a18ec36890c898371bf423b89431886310414c8919181d30661848307001e0b542024c118dfa11dc18f8b4916122ae4607cdf903ee34540b04c0b94fa349a5ffc631212528361ff8a0c94eb1bf453a4bfd906242ea5f8ca811c7d2fbe5418da4971712fc78d4adf97162b7a56ccb8b15b12bde5c58af696732e2c59c4b5397162d4a581cb8b16052f665ff8bd897d72ffc5fe4bbb97fe2eea5d3cbff174d2e7e5ff8b9e95af2ffc56b4b0197fe2c025f2cc3518512ee661a8bb8974b30d45d24b35986a2cd25a7cc35169d2cf661a8b3c8d73315435c4b7598aa2dd21fecc5507f92f8e62a8ed097c331546244bdf98aa2faa599cc5516652e1e6378b8696e731bc5b9400798de001a5eecc6f18d92e666378c46966331bc5984b0f98de2c3a5c2cc6b170910565cc841496432e64590474598161d12363cc0b0d8d0276605809c808b302c0224bc598162f125e6cc0b17992c7e6058b1e97b730fc5ed4ac3987e2b0a55acc3f15692f4e6308bd296f331845bc444198c21102562cc6115892a766308a9c916731f4459484398fa210a5c1cc7d17051a6663e8698893731f424d4ac998fa2b2255fcc7d157d007e63e801e96ef32245bb4acd99122b32565cc8915952ac66448ab09167308c45948439836210a5edcc1f10852f56610884297a73074421482b983220aa5c3cc1110552e16607882a8e8b2fc43a24b8397de1d12363cbe30d8d2dee5f286c696f32f843634b7797be1b1a34ccbdd0d3119e65ed867896eb2f5433c4b7397a619e224dcb8509352dae5c3849a959b2e0c24d444196f61102565cb79088110565bb841495932dcc20a4ac596ea10521fecb6b07f90276566809c95872b2c04e4abf95920272022cac500892ad6561804495632afc022401f9562007a54ecab5003d001e54e8006a1af0fa40704c2d985a354a6adc4e71ab5349e0dc8d26a0970e84825423b94f608ea7c8c4751f21424e2d790928c8f046c32350d594f628ba245c6430915283633f8a0c9dab0f6c76a50bb8cfe42ea85cc11b2171364e53d8d929afb29ec6be4e3f99ca38fa7d0ca7b1469297e52f8fa09b4b19fc6d24eb3920e3aca6bcca7b1af134c669886689b2329ec6c84ddb87fe376a6aecd5d027541f6325907c99471b346514b238e722c8a68cc4d91a31341e0668d069f9b0f6c7e648898bda2222869c6f91fed3c6e7198f1a984f1dec6134d1d8caa34727c9c3e11f253a2e08c8e8a9e8b1ee47a250d188e627227ecca7d1fb139863268e6085f713c417d4f998cb234aa6c7c7091b1d35de53f8d7699db1e1c67641ab9c6606aa539c66114e5353e1f18d4e997729f465d4f3187ba3e62241c4831e6136265418d8899af0f7466b4ebb80323aea0d7c031035d433e31d863d0fda15a2866c147001d2236074888ca19703243ba9090a1931e6c3c48680a18f2a6c4e450c58a4a003a861c143001d401e8038376a18328cc31d50bf8b6218ea85ec2e3063942ee3ed89a7141142e63dd8e46a16f148434050a79d22429a85ac047029d35fe2fd8d7f03ed42ce7c780a906c942c6158831ea15f06f43db827aa15b3d3c2bd50ab9312294a854c9f71a053e2e0038f8b18e1429e31b87e50d01429678089c6a1471c4c2cb50a1849209e47718b18990f3224643509f830e092a84ec6cb0ad1426e0fb81f9037606e40c4818715590a6e2ec829b0bb94266287857a9e1b3c3431d50979316271a643cc8714a542561578034a12716b43178a08a1231be47f34b05960a3184593508b82361eec845508782361eec8434afd98aa2bf2847c49f06c9423637c8806a1171be47235089828a003a843c771210b39fc4014fef8692278447e8a511fde0eba841c5b101bd42067698cbe9ef320ac2a68f79182141fe17382e31e1d41f638985890fa618da7bec771100d2e7661a8b9c8faf) (ReplayFast.packedGroup 6 0x238c48a890f108e21242fa838d0162459a471d17b059e03dc3ae8661045634ac5428a7d0f761be44008c03181a301c6028dd11c960bfc7b68a6f232e060c08591991d7e227447184c909ae3c0a471c2790a0a381c234845d1b9e084c1088f2718ee30ac4f98a1b14322554471519988e635148c889c71392357c4ac89570022141426684d31e4e2e8428f85710a7614e48c95197859e19846958a8504561be43ae917b0f7620046028a6f180e3db46068e4b14fa34bc7dc857908e614e44e389c912b2464c2825195917e459a8c9c4cd09a63c9c62d899aa323135c244517b859e03dc3ae8661045634746248a8514fa1be48c88133225204e409f8011232645ec43a82cb19ba0e3412c849f09860ffc1878426a2f7135c239848917222e5413e8a6f1bf235144e389c910021af44ac89570f6219e45b98b3918a60b1c18b82e322f5464e88680251b062ebe1c68baf165946461678d1d150a198470b80f71892060c8c391811a5e43243c48c1d04b218d43f585af165a32cc012855f001d463609e9018859f1984167875d231a45d454290258cc208ac6a88be7172a37e48128d9aa31f198470b813d189217a480c518d859e462e3ae8ce12313198411591790df239ba8bcc4751b350b3e1678d510cc20b3c8ba8a8522f231243dd8a7d0eba08ac5f38b951bf2200437e80770306373c0858be7172a37e43ae87bb10021bf403b86ef0dc61b7c3308c9110e6227488291859abe04dc29285f50b2e1d242b5867b0f4944165f38b8d1c6e3b8c5c78dd109ae09e4109821107aa2dd463889f31436286446e8a9b15460b8c48283b09893198470b8c49192244a4619c5251b050b3e8bc875d0cc208ac1678e171a562a1453e86f91866432435787eb12123afc44085af1b06441431b850d1a6e14dc7de8b911b4215da484c66104561be470b847317ce2e3c5c68b91172a374471b8deb04fa29bc6fc8d45138e272440089570f622dcc6178c531212461409f863d0b6216bc18e82e1206530ce33082cf1c2e34ac542822b0df229f48bc875d230e042c8948139027e004426b8fbd171e2e345c88b951ba238dc5378df910021eac3d887b718663afc2d78d830c6e1a846b2867f0f4930ce2398d45138e27242f58957121230cc1ea518783060a9c8c0518589ae45f48c08183021644a400885ea9213214c48488cb2307229c50d51819b3a0174099917f8b6232728bec1f7063a10ec8bdc2e713350b3e3ae8661045645ec5428a7d0df242343dd8c0d180e392c7b68be7059e373c75f8e0714ea227426684d312aa25647938fb910550b3e330822b22f629f4542875d211a30347258be7180e3db437c91791f7a0a9c6ab81831abe08a475f85f50e9222fc3d286a5006a0b3c1938e88a2f719848b6822aa2f31d74330822b016a03d407880e5227a17a48b99175150a45dc3d587bb1c2e44a431e5177a2ea2a146a8847317ce2e3c5c88b9519f609f46fc82490496200410986e30dfa1bbc33c8af71d760c7a8bacd2b121e32428b9c2ad1c2e44a4695863d0c762a143d58a6300b21be44008f8f22e330348b7ce4b1f790ab601b916d150a29f43dd86f91002300c6068c0719f640147258f6d0492092c107821117ce017c8b78fbd123a04dc17e8f8f1f460ab481984c90686101c240889d0a0a0d0422e82af1d520de446e8fb9154545be70381870312134c556516d9a56239c48e8cf1122a243c75f812b106a11cc2808b8d172238dc13e85eb22d70acc18f5169973a3aa28b3c7490b81459646b893ea2c7208c8b0c7db22bf1f54340515d97762d428adc291177a16a22a3c6b90a8e2f8a8acc5210e261a043ed8822a2af0144027845492ff170441987550e9e25fa886c0472219455603086fb0af5454e65880b1196222fc2e087550e9e33e2245c6450916428a8a8c71d12da14ca8a7c7930c8a16b42d785fc875b047c1a3820f013a2d8c1d6512791e623b46904b098dfa2c2408c91270f6e1e9a8a6c9f91469452e3b787630cf1452632185230be1451e4248340a28b052c03291438c86155482d514180120034080513fa002246a89ec0f101ca003a89dc14b05fa3e3a89ccb47063d44de5ad8c42a26b22148988a71226727d48765131924e2484419512f97b231644cc512d84f209ec107821103762ab2895c6491f023554292912918912d861d8831d04fa2d825e9c8d3056a2f4a894c1390266003a60dd001100527ae68782911a4227ac33c4c118c8a17dc2d690dd0e26208a2fec71510461f643ef86810e3a28bc51c84a30bf92c2660d8477182220ec5848c411692250418e889f10ae243648686b918612c265848ab91bf207dc0b0826d12352696085896f02c214344d251278232306c23b86fd18221e9c0b09101113e396441d87b115ca23cc6f58d2103f21a445ec51258f7a200a891c6930a3d43d632285f70b62355486e807321ea4382890c6431a2a18da88fc643223607f488eccd30d01446e3cc90d8a23333943f58d02a22f231c88ac8ed127d444e0b18161017203140898e94a2231f4c2d68e0ca21f04e409985f5221b009c007510b8e8e3832884cdcd001d441e37d8ef8a20b158c03585b10bea440e3508532a2030464560c941158205825b5c21109c22dac58f8242a1fb18a42a885f1005a148c29090fd0d0143fe2cb885f108e224a85bc7d90c5a)) (q (ReplayFast.packedGroup 6 0x40147718e371bb209e413d83af15de0ec47dd8f2b14a61d0c10786c5069210ec8f48cbf03962bec5ee8007170e27c428a82bf1a2223745ed51e99f7a2e446f5847523e247947c589f0a3bf28f48bb81350cc20a8423a91a182561f2c2738505171a3b8c79191a0947b45dc15086ff026a139c8bb8661147a47a407b82a123be3fac7b9c4750a0a2e446f58da114de47944e489c712ae25544c38f3f11fa3dca8f4c13522ee19848f480b501ea0a848fa91f19f7a2e3c67d8d9f23e147a68bb86611fd604d42739177054211d42848b911bd6477c8f28a6f1b4247a446588dd1392271c4ab89871ee734845cf8f72a3d3139c23a8509171e37448f491ed8ed23bb251ed177026a19848ef91ed01ee0a8423a8feb06a31f0c3e484e70a0a2e345c88a6f1392271c4c58a3d15d22a6c1088351159947de2d88baea3db477c09a87c322ee19848f680b5054247c48faca8b0f263cf4488891723e7211c42291d0a3e33ef45c88a6f171e33ec23a91e923df232c46e90a503161de412551eda2ee19848f68feb95163faa8f6d1df026a3ef45c89177054211d453787c323d2232c8f5c9c915d2271a8f4cfbd172237ac5c78dd1200a47848f191e788ea35fc8f2c18703f1478e1a380bd06ed47864ab8779143d477e8bb8cd0a3bb470c69551db8a3e47665cf8c4ca3af083c6b451d5837a14e44c48b78a3a728bc8a885f0a3a328bc2f8919d94721d548c5c4a3141545de09a87bd0cc2136c8c59177233a47128bbd18b026a19848e89189025645da8e8c1351fa33ef45ca8df90f7a3f428e7c8a106ed46fe26d87bd237d47360c2820aa39729448da89e11545472623791c7831207e28daca5314a23c1c4c589e5031646d475451c59ffa470e5338dbaa38308a47c051bf8eea46f67048802a3770e3c6e28dbaa37314ec30751b79fd21dd454351b588de07e28d9c56300be45fa8d8cc1d235f16bc6dd51ad87fe13ea8d5c499044529ce330838f165a371401985f522ce29ca8d0cdd9234146a62388508a34f37a46dd51a59c9646428d1c8470a65468648384e70c2e185452882790a7614f42cc80990e8222b42fa85f70b52456c3508bb700221ae441a8532a33f136c3de919d8df2463e7048804a31704d426d87bd0a0e2e546fc880510061bec3ba8dcea2ef136c3de9176a30f461c69551899ffa461e43e8916a2ef241c7de8b8d172a3b8c71b8f231bb237e40c9827b0762185c30a8a53100a10f401f85390e821bec812c6ed197d31262388fa8855b3a543b6876107a904d633082ad22ea2a1453e8c49026a03d43ba9024826b19841569175150a312409a8f810a4a26b48b94c49855a19841158c49016a03d489e806122ea29f43ba8167054e461c3dd9176a30f385c8a14c49855a04d43308c4914e6148c29285f71aa2324445f9181871e0e348bec41d05b9312633082ad189245ce6158182a2db0acc1bd4c498cc208ac1568135021631243dd91751f0217dc53e85210a4a357c6a88c91113a16cc34086af20821bf43778dcf0eea4412820c4d70f763ef45c68ee304f609e45ca8df9172229bc71b817f19d635144e3880112ae10fc3ba87611536373c7b78495120a0eba7b7c4d7215e0f545518ca5869223fc1d74c49855a3122167d17d138d0ab609a866104560ab453980f70a1a3fa45428a7d059e1be4673877512133dbc84642cf8cc208ac09a82ad01ee3fa45428a730a1a24243308135055a03dc2fb8a731bd216c41679129027e1cb60198bae859f198470b8135055a03dc6f48ebf045629cc423889710c6219443085f70b5a16c47f48a850306461c6598cc923020124531808508aa3e3c6b99041071d0ab61568ce10cc204d416780e50e5a329415680f50eea4622652ca7d1a5624544878847108a17c451789f70b811cb616780f1055a26b489e80f5026a19841158e170fe234ac8c6863f150a179c2d685af10c6157c75f88970d0221146cd81070e5a06b435642ad859e03d489e80e5016a19841158ca5055a45b4542877514f9329616780f5227a039407880b50cc208ac70b8d2b150a29f437c877522e616bc75f847317ce2e3c5c88b9519f609f45378df90492271c4e48801042608443db8a9b087a0c72167c1350cc20b3c7f48a8514fa46243ba8ce6859f198409a822b1f0214341678909150a45b2484c7bb0df23292167c661026a17dc7c0822b1c2e37a42d68d2b1d7e2a1453e84730df2142c5c88deb04fa368453789c71392255c1679129027e18bc29686810d5e24243ba87611b9e2dcc629917c859f3e04423889710ca21442fb85b11bd214340c19033199246042fd8577006e45f412cc54f174e316209ac661059e03dc12c918b22ea463c6738ce114fa46740c189ad026a04bc29285f50e92459c3d288310cf61a6c2b58596a33b0b3c8c580f7185719846158c90a31709648c5519585960e328bdd1950719238e673857903f207dc2bd85390a7a061c21f851f039a2c0c5d042598cc20b3c4719175150a29f48bd80f7045635446488873113a30ac0c19185232204dc6af8dc5071e0e3412c82d509863a248cdc4030619461608587bb01ee1d745c68b951dc638dc6fc88010dbe1b8c37e86ef1b9e46148ccc4d704f209ec109820f04220f545a78353232f3b4c1d482e3197d30ae0308dcd0b26003c2db85f491c745ec16780f70cc2) (ReplayFast.packedGroup 6 0x271c4e490eb202222744c38d11100234843b7876317b118d628a91790df204d46cd8ce70c6a1ee44028c0d180e301414c8f6d14de07e40c5857b14ea271c41e88e28c6b29cc28a86610c6a04ec67381831b3645e437c81351cc62a4469790ab23cf2e442854a738a2a45e437c813514e61ee48e7ce6d100929ce28a86610c6a04ec67381831b3645e437c8135123e46cc2858b91172a37ac13e8a6f1bf207dc8e4831d007e409a31ac5150cc2366c09a8a7323ce3bf48e78d2b1c2a245c488863510922eba8e7c1350a2a29cc8f386f919ce2a448e751e78df245e47df51cf826a136428a8d9b22f23bf46978489172242ae13e8a6f21560c7c41f89c8a15737ac13e8a6f239247940fc818b139225ac627831f16720b1a539c515026a1be48bc8ce709b2366c2848fbf17222e5477e8deb04fa29bc6fc91c92156245c5398880a157198437c813509b214548bc8509172237ac8e48b951bf229bc13e8fbf027a46cc539c31d05ca409a28ac51514e638c2382cbe90e093bb63b08eec95df1e4c8ee4a7394e6145409a84db15de3dfc85580b501ea03c407b913d239e357c01b87cb054211d42828b8f171a2e446a88c91128a40147718dd904fa22748fa82b305620ad489681211a1e34848eac9011e5542ae539851515de3dfc40d91e695df04d426d8a730a2a42ac07a80f7227a3ef401b8b8d17223b8c71b8f231bb2473c3e5812b120e09ec13c8a531e560ec41d78aef0d8a084c10783490c2e15347408f7917462ea44ad800716060afc8ea843b0395475623a81bb03162b145b451cf8cc244f403080f11e7a44a44a290a2a15729cc15086610a2a29cc7f58c2b0cc2060c08584750a2a29cc668813509b614145c68ee31e46376485586f7239e1f2c483827b04f2294c0dc82131d02185a855c475026a198428a8a7319a2136c2828b9114de2e346ec8ee30306042c8e787cb120e09e47dd8a530426278457490aaa39f3cf4693881b1aa92b9e4f28a5094e714545738f7f026a1ef426d8a9114e602d407a80f101ee44f46af8037054e47548e786e30dde3544648817f128a22742828b8f171a2e4467d90051dc6376413e91ef024247d415982b105223a5c8a5824aa3eb0dcc18b834323e30b847d151ef89b61ef40c9827b0422084c65f8bd9131631d48f4c9f1149d473e09a8c9102fe22742828b8f17222e548028a6f1bf2271c67588010d1e34443b18f00a2573c0445791ce94e704d4330851515ce3dfc54884db0f7a44ac8f3875d0f3e28ac0fe86af054e01dc38781830216357c09880110a4a29cc2fa85971aa232440bf85990a6e22742848b8d17222e547718f2304fa37e46ae827b0c322004109820f12021bbc5ec83d51a423a5415a803f0635479e3308f810a4a357c8b94f7f9efe3e628eeca2f146a17c4353904188422602573c51515ce03d407b8135054e47548209176a3ab198489e806101e23cf48948555128a416a8c2c34913e142ae6a8847719d52b9e09a84e70f7a1454330912b0256241c57382a7208245dc6a89191171a42ac7718e371bb21b8c37783af1f7622bc8cc50ab920e139c3de8b8d230a37648555185920e04ac27387bd171a2e547718f231bb237e40c9827b1f76294c400874313161d743b785f7197e16640208618a2ef241c09584e70f7a3ef45c68ee31c6e37640c9827b075e0ec45778fbb14a61d0c362803f069210ec4f881cb160631da820c9070256139c3de87751aa246445c68b951dc638dc6ec8df9032609ec1d88af11f76294c40087430d8a00fc3778cbe95cf373c330912b20821e7c2fb85990a2a3e0409a9177097e2b9c1c7517788ea241c09584e70f7a14245c68ee31c6e3c8c6ec819304f642bc1d783b115de18647dd8f2b0e8600fc1a38223844615345d28b12a08344ac0958661026a14545488fe91aa232444398c2b2192464444e81830d5e373c8c286fd208144ae28a81350cc244ac79e8a91223e1e7c2a882a700ee1c3c0c18597218f14948944f3d9f32244464845158cc245dc28a8f3d1fef2a348ee4f3d8a2a45dc09a86611fee02d407a80f70542431c8ea8a8b0f263cf453391f31d09475626d84750a0a2e4437f8a6f171e33ec8f38d9f23dd431e7fb80f501ee04d426d91770a2a0a8423a8505172229bc5c78cfb171a1bfc05a891f1e7a367c4e389c921d6262c54d8ae9042227941a68acc9fef04d426d91770cc233447fb87cb054211d437f91e91fd614145c78b8d172233ec7718deb14de47548f290c7024e048474a8be315a607e406d818b1b3e0f528f4c66122ee0a8437f8475026a3fdc3e58cd109b614145c68b911dc637646f58a6f23aa47947f591e7119623748f490c784f209ec10982110376431a8f4c7cb09b6049c0908e951a1e46d44808d20a3cf1f2c26d84750dfe14145c78b8d172237447718deb23c247b48f391df8242474e10782789fef14548bb8661027e247c0c18d2b21ce206c40a85b10b5a16bc66490e319652d863c991d28a2b45dc28a8a8d1fee02d407b82a1026a19848c389070256139c6a984710a022d845c78b8d17220b9c17190051c6e09f43b283af06da0c7a7fbd1771fee0a828d0cb0318b53fde8bb8515026a198454691871aa611c48d04a3d8f2a3fa228ad1771fee04d451e890702561f2c27391df016a03d407b913d1f7a00dc5c78b8d1726))) (q (q (ReplayFast.packedGroup 6 0x498a937c0b9018a0a42156c5390a7a0ab2936c47317d949ae08e815f1ca62e4c603850b0a0e2014403846908ba132c3d992699e4e452a933c7bb023639fc40252659fca246a715c7ab0f7224747158cf8a4c711b44e4526186922a8a92fc5f5071a0d648b3525d823a489a2b2c82f0ac9496e297800ea4b31f9c3f68680a4af03140b152558a1a17d2929c9591e1f27944f08f0ea4a3232c690524fa00a0dea91bc82f105a24d2915c76d0ec219e27edc76d0ec21ed433c49a5919622ca2f1c9a50df204d42f18fdb249648a4913922b0216047491b81530fe2201c8118c070a6e49367b68578a49711cc924c0b517d9491e5c9850aa457178c2398135134a1be49149227021648dc27b891d1f1e0b84432831d112e2d244238df924563e0291bc08b08e6142c835c6f917222e4c5ca827d1b4229bc7298df9063e15e42bd8c79100a007435d8609242d3f6e2f18135134a41ac91b80b51fb549165ce83d4a46f11cc37c816321223a7c5728e5309a2132c13e8da1180e0c7c2bc857b100a0ac435d868d0e6225427edcfdb08e61be49138fc1021604745da8e170fe215e429b863e9fb711cc26c8fdb016a3a7a835c5e308e604d44d2923709ee24745f38b91172609f4729831d02c20b8483552379fb602d491b4fdb88e61be49149227017203147e08bb5181a319c2bc857b100a1aec01e87b9242d178e09a89a50bc602d47ed8ed12486054c848524385fa051c0d58ebe9fb704d42f180b51fb6490c7ec86f902c642445728e530ec21db46d08b93180e15e490d88050d762f62921cfdb026a178c920c4d9247f02d42754fdb826a178c4d28d4f128a21d475f8fdb1fb213dc91c90cb111948e617e81471f1d3f6e4d285e3128a04d405a86f91522038410d8fdb247148f67f28804a473053491c52378df2058c84884eb15ca394c26784d51b422e4c603857b0a16201434684690f6a1ebc4a852318a0e142c26784d508d23aa2711c7b91c45487e4658aa29fbb02e468745e38bc63f72908c4570a15178e09a8881122a3a142f189169fbb26947ee8dbd242248247818a9101c2086a908cfdd026a1be40a98807180e3db490851038bea440c2fb5211a44e04749084fdd826a269437c8d2b11023afc90f923114fa48dc60689191fba058a91dc8bb152e28da91cc5af2276433a91bc6f9211a20143ae87b91bd148c637c8a9109ee489c0858cb1246222fc23a85f50a1648d6286807aa4671dd4147523189ee32c47c7836306c222fc196832705fa3b7c00785f5080a00c4296897d08521314147522f9232057c916c0c9051d3c967928610a43f04d490f8a7d2026178c5ca8de91bf248ae3ae908ca43f1be491480b9244e031408a921ea44f05849138e58a4531be40b19091244f2b943ae92259b424702911cea924432cd4162521f8df2343c74a921b172a37e484688050eba1d843b68de9243b1ecc1ea521b8a0e142c21684cb243311a45b75217800e2a645d18b9b0a9e20944c39123137d48560038b3aa42734845cf9122a4233afc2bd850d1b05483e29c8ddca41b16dc007520b82c2042c08d85af1bd218f431d86d1240f1d1c3fa49a5a33e269260fc10b02bd269609a9201123a34ac53e920724162694606891917ce3afc9048dc5016a3b4475c913b0296307a904cebf1e0637146b682c90719269637c908d100a1d7481f87ab0f763e0490488471066218c4d29022a4171be45c88b951b4237e4846875d207e4702903c6f9240e141c28584cd09a611a47548b6f2416423440287610eda1edc5ec520b981a246488952098df24234402875d0f7637a2903c6f917262e547298df9211a20143b0876d0f6e444c1ea5201823247fe7338fbca2f334348b9c4db1c113f2e2d8863c8c6b1b044cd45159a7e2e4a09ac51519c218d471885150c6a339c09a813b1efe3f2c078913d020e086c4a29172a25729448958a52a2e73e3c6588c91060a0d842024fcb8a2a198431a8135027645ca6fecdfd0a1504d609a851522f213647e580f723fe14227e5c13509b214548bc8d9b0dfa14245c78b8d172a33ec8028dd91bf247fc05a80f501e244f47e589ad1a5e480490387b9120e20047dd8f2b14a61dd44c589890eca2f644508c7513e23c041a282b506e5481e31a8f3d0aaa251431a8661240b18ec901c5af1921480631a8d50a3ff2e546fc86351856198428a8d9b0dfa04d431a81831dfa26b43dc8525100247f63ae8f808c6b145431a8ce0a3f7217c44b882f126946de3ca8f8094e71b0c2bc46358cc204d428a86351b361bec8db80f514e611c42858b951bf2201c3ba918923f31ee440251b78cc2145431a8d9b0df6339c53984710a162e546fc88070eba46da8fad1af0c7947be067909ea1570ffc2614a738c6a354a471c4ab06c918d609a85151b361bec8bc863511c603d407b913d006e42ac2858b91172a37ac13e8a6f1bf229ca855c515027644f407880f505fa041c10d8f8f2023299c75f48e3826a18d407a80f720262e546fc8b9114de09f46f5913d006e14548bc86f911c629ce8e4902691c718d405a80f501ee04d48098b8f19f634bc37c851522f22e445ca8df91f9629bc5c68e37200a3efc26c913d006e238c4738917106a271c875898b130e29ca7e5c7631f9534be0c5876f049529ce8528bd906922cfc17b83aa91c704d433088811d7e) (ReplayFast.packedGroup 6 0x301c0858f6d1e1913d609a82ad02a613d437d86e10dda136409a82ad02a6141c2758b93172a394c6fc81611006046408a810f0f5e0f5474a80c3051d13d626c8e4c855b178c09a92b109ea0ab45438e6316fa08ac48e8dbb238e482c4fa92bd023605847298c07257e28bc3ae85e103fa1ffc4608bf10df60d847a852bf92e2272c919cd6d1ae12df627a82ad0bc62a1c731813525622df437086ed10fa36ec742889d246602d405c80c5258a03243cf92bea58b1ee40b08f3715c2394c7918b93258e4acc33c8d0f0e6636b295fc89d0216045c14880071a1e2e8459d92b3172209f46d092c10aea143428f85f9056a22fc8f88318a567142c283846508b2133c5b752338f72058c2758bed25922b8c5708ae51ca6135426784650cf24014791827d180e0ff45b48ea910062d3459d87332466185430889010a7a20ac17c92bea467045c0888e9506aa0acc1b9505f81922fb27d7c79f25652df627a82ad0bc62a1c73187b9026a4ac44028e47181a301c08b81111bbe24647b68163018a001c6878b3b1b7615e444e92c0855b417c37085e3055a13d47d781352562482c5be811b02c23cdc729922b1726141c28584cd09a64b125bec5e3256213d47d782ad123a482c82f86ed0df604d427b923310063cdc6018c0d0216045c0888dd11bbe392c48c8f8f0a16058c1708465018a0c6474a82b506e2312c5be520b8f561eec27b8e82a0bf13d4156813525623ebc85c84f70bc62a0448e8e830f561fbc4028e47181a301c08589191eda454c0b18ec3016a143406490c90bf13a0e4388dbb150224745688cf9134222f4741905f19610ab67d7813509ea4ac42f187b9055a1b8437690cf1006300c6068dd11c96142c9638465189e19e44f18daea19f1d8491583d525924b1c05c80c517263a547298f4a9f5f04d427a85e31d1e247c1158dbb10e216bc8d8814d219e3ebc31e914124b217dc35085f4a363136c28384eb172602d4729920a9f5f36ec2d78871123e3a3c09a814d219e46c431d80b500b23ebc2754eed9ba2392c77692cb8cf24b1e28392c70a154b262758bed258f135426792c588ca3c9a961c5b120654b0629d853d1a420ad418f8319085e0be295fc2b506314af63f487ef03fa4aee340871d145d471e6dd8947238e27d46818ce503f94ae651a92b793ea36ea95ac3a306394ace25b8a38a38f36ec4a389f51a06272c5174e2b88d6471a27ac1352562178c715811d1c4605847298b93256613d406484eb17da4a2c26884cb08ca1dbc3b18f270cf21b843d98e4689eb08ac3cf8a811b76251c4fa8a35145e12dc4e58fbd09ea29c2959c11d02c2394c5c98fab0a0e119422c84cb1e4e4acc7238f370dc248aa959c7b30f5a48ac33c86ed1cb14ac62f18d52a413134490452ab9e12141a8adc803100e092c35887af0dda102c4a84fdb899e3f6a156c135055a456c41a8e84a54f046c8dcc4db1cd1456e3dc88051c8e0ab46018c0d0216045c08888dd200a392c48c85070a16058c264842d099e03146588d0f06862dbc2048374855b1ee44028e4718063034603811702223744725891917963db4283850b02c610b426780c51a1e0a445b782ad081a287c50c88cb1482278c415915b23714a2e08e81611ca6301c5c98ae319f62fb4283924389a2132c904c24b1006201c345840b0d621eb44a84fdb88ce2dba711c11d02c2394c5c98ae11bb23c8c26c87b9120e3eec71185091e6e185c52987350dc21bb429d8433225d38ae09a85e31d1e08ac8c384d9150e404c2758b93172a02e40628e531bf2058408a82911d2a226c37086ed24560f543d78802913720147ed88068c13226c2d445e3826a1be42f18e8f1c5611cc3044e2ba51638ac2f186f924864a9c8bc9208a54f04d474780b524cd490e92192a725554abe10d8f02a55b0e3424f83c3084e130a955cf0304364aa61648ec107194a9e768838305fa051c4a38fa2a487490c9514e6b82ca1012304ce6b17662ae46fc857902c2182440252a5802e037293ec50b17222e4c5ca8deb1ca637e40fc8161100a201c009811124f94a8e66e8e39001d4a2e09a8e2b0bc63a3c37c928aa543117494fc4d10a114a7627784f508094a6e16483409e3b24640b040dd9e3a037231ac9c70c6a15e294cd21505f14a5e18f929584fa2b92949c16315ca37ac13e8da1239207e48f2831f0af6062c420851f058e4a4659c8ba0a51f279450c528d907215ea945c153023a3962715c5e31d1e1be409a90b91c554a2622e928789a6142293dc50b0a0e11a422e9251899a3aa2715c1350bc63a3c93d847524a24a047158161250e39b448d52878df218247e08bb50af14a0623a8faaa4a311d437c92510a1602e40628b951bf2201493e908ca4f704d42f18e8f24f64a047159285a45a058a715c6f915ca394c5378c07100a1eac3dc84f714fa24747158ad108e64a0e4c289c6a50304d4865828e855b0ab42bc527f8cf21a0c340527d8f660ab49158291022e15e4447c88f02c1494637c909102c613ac3b0876d15c62b9472990051b422e4c6038fb90a162014234845d0f6648ac5ec8f27091e0ddc46e9250a4f704d42f18e8f0df249ac14752798df204747238e5902c21cc43d98e53172649e2935c0c924d549e63b68bd9243549de157834306e549d628f8b9f167d49ce9268c06a4e33164167526392b2)) (q (ReplayFast.packedGroup 6 0x22dc5774bdb82fe38c46a88d270512197409a8bdb22ea3acc7bf4bdb9aa238c409a8be7171a37645c98c91113a349c144865d150a428c05a80c90172031479e87951e8a143429285f7052616dc26d800f006e343c8ea8d2112aa237415a8bdaa14738c46a8926d02693ace5f38b9104fa2e3471b84d9023a241c75983af07622bc41a382e51d060c7a833cbe303860ff217bd21505ed3cf605a80c9236d349e1448f3d151a04d432e8d51192225145f385af1726394c51e8c330b16419c0ac4c339a4e428c8704a3d816a03243ca8de88a631f6429847e78512197409a80b5019228f2144c135051219643f3822b217630cc6a88c9102fe37145f38b9104fa414e8298beca5f742e427b8cb107a2042c1708abb95760582619c13518661f9c144865922ea29f41158d5125f32f9c5c98b951ca637e496d89db0f664b869158aeb25c14ba605c811102bd4b864ed87ad0cf14b6e0b181610172031408b82909bcb05346f24c338fce0a2432c8135217624746488c330b5e0aa4905c14d203142ee09a82890cb21f9c1159175128a4b8464886590b5e2fec8538d5117ce2e4c72990baa14f32442d786590a4215fc85350bb99224b6c6c14bfb8216046480c4aeb8dde201a515c7d114472dd45fd47e7851204d43f38f7f24162a1c6a88c91128a05fc5158aeb1b8a288c3dc90bb0f4e0e3c25d894a944732446e286591efe251443f85af14464b541c7863b02963b42575d2e725d128ae14486590fce3dfc905817f128a21fc6488d51026a2bac6e290bb071e0e3451584bb1f02149416e50bb816a42ec76852f1a28a3b42575c135051219643f38f7f241635440bf894519222a1c97487b925de4bc429292490bee16dc45f800f00a213242448b931ca64be45758160a5f3032485d52f789b60a3a85dc1631d3e2b9426484db04fa051c85d52f5801a0d8c04f8fa319624bce225830ca5e34bbc9248f80a5df1d74976ce6d10054bae7d180590b2d4ba6648817f0cb230cc2d792d50a1618ec5c9810b1ca64b62973c7b925cb246c606901b9c96406a028ccb100a20f42971c49104914b76005800d00f94b5e292908982964222905c289241638c2969cd0f25654ac62388beca4170a243f38a911efd42ee18e82e11f1d411629b8596986732442d7891f0cb2482c31d814b028a2234619800e9fe71eac3de814d0c791f9e09a87e702a63fcc1448e311922227409a8d5110fe41143f381530cb2245c2d792d525ae1364244863b0c6e2e345ca87ab1dc638dc6fc88010dc61bf437790bb233203fc3cf8de8a177052492c8ed1223541163f392d30f7204d408e92b09fe704747f9449b93ca126a784c5af0cb2360c2f880ff1da2155431d863714661d1c85d47e78512196409a8d511c624b743dc811d120e1f9c82280b501921e7c2fb859909b218547848488a08b04d496e8289208a38c23f3d2dd026a0a247188d510cb204740b087b9023a1f9c4838ae115ca394c71b8f2314de301c7598af10c2e1854402880313b61acc2cc87330dde1d747938a9b0bee11b44e0888d006e3a02970c17f1f554b7e2738a52a5bb0a247188c9110fe354409a8659122e16bc96992d709b212245c98e5325b21e7c6f492db816a056296cc0c902b14b562a892d4a5af042c08c863b0bc64b562bf81fd0be14b4e1448f3d152238c2968cf2724554b2e18f831d056a2d92945cb2b1919482e64885550afe22346c151c3968a2bb40cb50fb8dde0f52741c2b305622ab2731c95511ba287a66dc10b0232496431f4c478dde20024edc803100a1b8c91547e781921dd484245e38fda345a16bc6fd1fcd0ab687d91488513178c15682d704562a0414487e7123a36ec6e289f5257e23042f08a2e851304d415682d70bc608ac74786470fce24746a9887d1b76482c6e289db071e0e3420e8d6d05ba3a0c65880090016054414449dba07e3cda3f3c135055a0b5c2f1822b1d1e191c0a987e71aa5276626485068fcf058479b8e591f56394c3d987ad0dda119422c8b9317b22dbc2f6c4cb0a0d13d605a928b01fd0b5e15685e3026a13d416b8a871cc61ee43f38ffd1aa636ec6e285ed097e12ec4a581611e6e391c729876f0ec64b2a4a5c10b0236086c65845ed871e0e2c07e85ed19b628e216bc13509ea178c16b8e630f724b5c6a947e789ea178c8e142d7826a13d415685e31296354c43e8dbb128a371416b91b10fce1ee493e92cd25a60e3479b841d0eba0b740198f808fcf16bc828814d094618f43f3825c85af0ab427a85e31b76371409a8d53128a27644ed887d12960b5c1c7838b0b5e03f4768903f259a471c28582dd02961eac2388c469833086c7144305893a3c0a16bc2ad09ea38e43dc8135259a31ec1c78b2d1b8a0d5c16b883318320c1496a4d2589aa1422182c7b90216046c08b81111f1e1324968828f0df6312216bc7b9259a0e3c1ab8b2d1c720b6416b800f080a00dc182842b25b2058479b8e4715c21dd43b687610dc23b8c37d8cbf1a494b66085811b04363e3a96bd27d25a64b560b08f371c8e394c3b6876125971b845c992caa5a71ee408d811702224b44147527d8df611c493e8beca5a31dd44018c0d1c9624649598163259f030c68752cd816a40fc1e952c593c647b441b8a18a563054c79b51c797262e547298df902c2200c0858f0d8f5618f25bec8071cb2) (q (ReplayFast.packedGroup 6 0x136c82c827f0a110ade1cb81d5051219742b687950bee16c42d68de91f020adc54681a10dfe11d45778a8509b6122c007891f006614bc8728ebf071a2cb441987d9091202146b9886310c2219431f8b91078e37ac73884548adb1cb424580090ad91cb60d08aef05122a3423a82b70dfe2a1426d8a8b0a0a2e446f581f7037606e48e491e514de09f40ea83971392271c4aa8987147a3afc3968dc51b0600cc1c64a3d863a0c7c17c82c716622cea0d0c289053a068400481d5051219742b6891f0296439c871880f902a18fa2b6c2b703aa15b4396c2890cba3afc4408de91b061e3429941a185120a7424581a1060b0754577828915162a141cb8c7b1e060c1414ad0ab09f506861448a8b072e122c48f81d5026a2bbc54284db151a19742398489171e2e345c88b931ba23b8c13e8e53063a0c7c17082af071a2cb41ac8357001e130c00883ff080e068420b84fb1f1e042c0ac80b7103617dc14a85ad14ee082c0db8273047e08443968b2f058e255441d8a1e8e5b2d141748a98891707541cb82890cba122c3ca8f810bee37a42d8872d001d122e09a8aef02320a240ea8a8509b62a341cb8507091615b4144865d056e075457781351d7e22042d78de91b06439c3c69049029d15b609a828915de046454284db1516141c5c98e5302b2030c05b8397151a07545c8827d171a38dc5c78dd108e60c741719059063e1d743fc82af0d5e0e34553834310760ebc47e8b6489172e4413e8b8d1c6e239c48b83af06860e341578a3d05990ade0ea8bf90ad9075609a828915de2a1426d8a8d072e02d407f8ed1006e122c0ea811b056e202623a8f38873314cc2f842b782361f2c26d815b15c22b947298ee31b422e4c6df82790a0a3ecc108846908ba32aa0eacf7f09160a24545839701fe3b4405a813515de2a1426d8a8d0cba247c0a58809056e16bc75f847303aa141c7c88e5d0dfe2e3c5c88b93030e33ec6f58e531b3e05640868d7e856f052c48f83970512197431d85f10ac2016442381ab10650756144865d1efe247c1cb8ed102960e6454580ff016a04d45778a8509b62a342d785ad1d7e11cc2838b8f171a2e445c98cfb1bb209f4729831d063e0564170810d1f463e3c1a1835709f610ac0ea8443056e18fc02d87d900461a0215bc0370ac2157c02688330d02082c41a8683030a2dac12182671e0e215c17c82b7167520263fc88090abe18fa1ccc80f0731122e14480b5026a2bbc54284db0916046c0bf8f3889173dfc1cb8ed10512247c5fc814b192216bc2454f7f851202d409a8aef150a136c794c1191ef52bbe7948f7f15de0a24546865d22fe3e042868f59236f0e5c2928523192235446e29180a2fb45f41c7517f826a2bbc14480b5151a42ee23a8beca1472e4413e831c9faf16cc6484f2985120a4c1448135151a2bbc23a8a8509b214245c8827d1efe3f5c7949059872e0a2432e85f71bd216c45d782af063e41622b6c2890cba15b27ebc289026a2a345778475150a13642848b931ca602d47ea8289016a0e5c7688037026a2a345778475150a13642848b931ca62e445378deb1fae1bfc8f2815903ee043c74a8aff21d6271c4c581cc9feb1afc1ea87691fd71cf41244fd78cba15544a29068869f001c1a78b689eff0a2440d4f4585ba354279ec9e11d63229450d4bf9851220243fc865d128a1f9a577c289052d2afe8d185f0947b11cc18f47e78aa23fd464847cf9da217a40a4855f1c19168e05285c0873318f42d68a76872f0a2432e8399150a34a41448399150a1974115813515de34ac3f388e71c2e245408e88351102057c2398ae315c22b9471b8f2304fa0c7c18e82b305620b9417182e70bd6135c26583971d062da47938bf91056168c7588613157e1cf429c87ce87330a2432e8399147a353c09a8a3d07320a2432e8fed023a241c8098b8d17263c8c729815f016a03243ca85f70b323d1430a4a3d851204d451e8f3d01924a9c1494f5988ea1bfc03d850a9e7b0a2409a8bed09d63d6426d829686c70d8c45f8f7f001d28f61448399026a19744a28ebf0b5e28f479e4f7f9efe17da080d1410202027c64e4f3d9e1e3cf47ccc10b1fae053279ec8150c793c3e8098b931d67394c5b0c1591167042c08c833d0c79150e1a488cb13c222ca1cccaef051219741cc8a8b0f263fac695885f1d662d821ccc3990a8604d4144865d230e34ac3f3887d1b6a3a122a1c3990a8515962f986370a5a14c22a1c13508e61f9c5f6439995de0a24546813508e62f9c5c8827d063e0ad41598b931ca636845c7865d07323ca45f6816125d202d40648f3d06e20dac08b87950a1a343c2fb857b0aea150c59f85990de614ec30592c11e8622ca1cccaef05122a3409a847317ce2e4413e831d05c22e4c7298deb171a376471b8b8f0cba25147cc83990aca3c3c825810b029605140ac800f016a032479e85f7108e14b42d6862f0c56225c3408861053a1b7437f8e70a09740cc006917e9e1f1e5440480c9183e26921ccc31f056a0ac418e82e705c63c3c1cc4f998512207a4d2d2c30c790e6618f82b5056613641cc81590bd602e447e92ca87330c7c159831d021e0e641d2904b259616644d24b618f2619746dd88b5116e2d847bfc02d0be13ace44b856523e5349e4f08a1a97b71d745534aef851219746488e3110fe2f6c5458f99116a) (ReplayFast.packedGroup 6 0x2fe463582b505660ac401d881124ea208c19e810d191a2a6414e8aed0dfe06640fc52758f2a17a48a08c9c90231b7c40889c70c7e261c4c5853705f249d42bb5309810e0ee432e8949016a0fbc983cebf0b5e3c3a982c08712920ee432e8c91186616bc82c53038e46204431e814d02960a8c4464db5810e05dc1dc80b51fbe0a5c9588db4a60316b438a52ff9f7a142c97ec475052d4b466878c751a4227cc966c955142d2026149829d02322022964d2b1052d36d66da83e288db0ac4236831ea5873c1c5288a531e561de44f2898b1056092c0c88f269feb404c5c98e53172237ac5c78cfb1f22344c14b4f9189b21bfc7c8847523ca07dc0ac818b1fea497e08a810f1d290ee604383b902ed297e6dd89f5010e252467c8d0319ca272c0fe8a5ea2b727d42d7911903fa438a3c3c78713ee28ba784c3ff06d113d60ee805a87732bf427a83b91e12497c3cf915b255736ec949c9f5257e28ba935c8bb0be1497e78483b9111a021c27a83e315fa02d48ad891d129e36ec71884eb2562058c5f684c9085a2b942328da124d6497c147526b829624dc2d7879b0be218ec28685370ae9497e08d87bb24ce133479b92418dc24b428adc08709ea3c241dc83e3016a25244a78dbb256246c414743b9810e13d457e8f09077224748ad8dbb13ea4afc51785e903fa230467283b71ae1456e27a8f09010e0f8c05a92431c610ee678483b9010e13d41f180b50f7238c4275816325922fb491e84d5099e2b8c72986e119f6301c8a5915a8773021c27a8e3322820f8c05a8e8f123e49047848e31248636ec2d789f5193a0ee4828524382c6394c6038ae319f61dd42758bed100e200c124842d0922119437086ed0e7a2542920c4f5123e3a3c0438e33228202d490a8e311b7616bc8d8814d19394856043926d07c53c2604384f524960f8a2a1ca191382261c7a144f5810e3c2427a80ff07de150c6a980b5023a057c7298b930df2499c902c7a90a151c5e38b86809c4733944d0868112e61012631ca050ea210144d08ad08a87021c27a80ff07de354c9208e8f010e13d407f83ef1e122bf42a1879f1d7e22042d789f523b913d6784808718c613d41f48e231aa5438e517896d12e228d41b48e13093e267446088329c471be49354e15823a057c7298c0717262b8c67d87751ef6490c28544f59e122bf404383ef06fe0e1492584f51c46252490a8dba98c73c2457e80b51d1e318c70a91412482385c6a98ebf0b5e150c5fd90e31ef61fc42648a3a98c73a3c05a808707de0dfc768924b02c62b8c67d92411c2e36ec2d7905113ea40fc96684eb04921eac1348c629e13021c784920501fd13d681f84f49e133c2408e80b502be394c5c9923782fe142a90ac9f5146a17a44604f7f93ee28d2784cf0909b23dfc90a8d50a25b09ec0dc912ca42b02d404383ef08e23b4428485551726394c0ac810b1fd319647f480869e13021c784920587de3542784ce17010e0dfc64890a720a23c244fa4f7f9aa2021c1f78ed105523dfa8fbca35147227e44fb89710e3a101434089a123e71fbc568517f9d1e021c4a48c9121ee16bc8bf50bd88c242f28dbc5370c6d45fe3f6925903fa43ba8a1c949010d43de7478c910b5e4b5431b50e3993a430604f814ea1571fbc3404f7f82923dfa82cc58b2181412663786369fd325249024f7f810e01944a491429ee729bc4e34f45967a0be2738cda10ae901f64f088fb14a10086010807c99572d045f34c8d9b3e04346844c6b8dce43a25fcc9570de627225b5c401141628da598cc6b11192bf64a6808695df14e44c4861714a62f346464135826a2dba51ec4d90dfe3dca49acd452149244678387cf92063482396c20b036e09ca34cc2b5108515b682888328a87480405a90910eea122e3d48bec878f27cc50c43978692232c1bb428991fa150a0eac9570d31068615a837a826b0d1c6874087851219741cb81a11a56021c48f8a671d0a211c424813524be3fa209ac2890cba068469580871a9e299c6dd924b0269021e144865d072e0684695885f010e07547f4878d078e24d491b88b9116e0e341c785f5006610742998f44878f07541cb82890cba06846958915121e211c42485f5071a02c45d741d5810e0a2432e8135016a07546da822a83ab04d40d082890cba02d4043811d1a56075475f890f02be136473c41d5826a021c08e81d506b7135c7db43058f2628e20eac473026a0684144865d072e03fc05a81d522ea0a5c37f929283ab11cc09a80b5010e04741ad4087872e0a2432e81a11a56244448b88471092021c8fb85f4810f0a2432e8397034234ac48b88471cc204d45e48e17230e02d476884d908e612245c88b931bd609f472981590216331c19e81d50be2208c14b86290dbe021c55441d5867a1f3c3fc41a1851219745468a8515de136c0ea83050f2a3e0428681a1236e0a7423a86ff00f701ec28241a183aa0a2432e83050f2a17dc2cc813515de068408d8a850f96136c48392ab0c290c1609a839705122a345428a8b15de068415b811b09b63edc18242b782361f2c26d89070a0e2e347718e371bb236fc13c83af07623eec529803f08760844109820f13c226241a98b4d15fa2f8c5ba81cb0ef243da0d0c1d5051219742b687950bee0adc87181a1123e052c40741a1851215b43ca8a8d034211d40ea8aef150a))))) (q (q (q (ReplayFast.packedGroup 6 0x36d212ece8f005a021c12e8e71119624d43cc89491b7621f46c185af0a6600240b88c9c926b232c12e8e71010e3a3c01691431b7621f44388d830b5e1a842998c1d00121e9433f904891970974738808707d613641f684730a062e445ca8deb04fa29bc6fc86f911961e7c6fe87bd063e0c7415882e5204e366a465c08707da11cc1f58503172229bc73886f9138e262c6358b8f1ba21d745fc8aa7119624d43d78dfc9ce300b48a1874b21ee07f464886d11b06431c7f4474b9d1e00b48a18c911b0616bc29291290e952996030910884bb3a3c016808704ba1e645328e31129236ec43e8d830b5e14cc2868009001632740a7810b24b2058431b8ae50a6e39c2532c25d03fa1abc3cf87990eba29948468c0514de301c7b68c0d12321be42bc8c791cb242442bd810f0186485a532c6af1d1e021c6a88551228643dc5328c9122fe1eac44e84e702fe0fbc2848b8d172a3b8c71b8df910021bf437791989cff032473f425d84ba38c43ae8e8f005a450c6dd887d10e2360c2d7850d0d4214cc004800b209232740a7867f24b21e9414786fb1ee9403606490c89eeb201c72c8c0702163db47ba8e0c896743e42fa425d84ba1be426c8ae684bb1d74747802d010e13646a883ef09122e3c5c68b951ba23b8c71b8dd91bf2450c648887f1b0616bc2bf86a10a4a299431b87ab18de1d1c92c880104f61b8c37e86ef04ba0d0c1d48ed305c632fc4f18a4f1372286212ed05104ba100425982dd0721336e0628ed88a5b336c340852d0a564034007526b8eba284c3a491c70f3649ac4018c0d1c964bdc283526b8f7a49aa921c0c9248549ae3d2828ea38f1bec5504a138eba17d47f991c70d423cdc283810b09b6496431e4a118bea4b5c3a548438296003a091c9070f72404c7178b8f171a1db43b082891e46376430a860f1f76048c09485390a7628445098f430576210a717ce2f202530760b88c1c984304cc610525b93c6084c5c1520d8d4231ba824d0c90ad2412263ec1330b621d2e63e8c1c8adb16c42fa85230d4243243408c6f18fa1d2c31b80a90aa615b26fec75d1bf941ae3de814d01d93e5e0a290be9967496409e8cb29b6b11cc7db8489021e41aa6b2c0c91ef5336e2ae855f16c3496c4194ae78eba3932536c5570ab248344194a65823a336a26fca6f23d5126e26f8345093525ce4f289e312a10ee626f8ae682030c7c18e82e51d0500b657e83b9005a2d846dd81010f26297c4fa87db0faa4aea1b1c71d0d01040604380b5020205dc5b08d5315fa0ee432e8949005a36ec6b281631ca62e4c5728da115c23b8c5718cfb06c638cc1bf80ff1da2191c01b897314ca135c1518d9f0a021c8c22c88230f561f6c3ea827b0d023ecc3418cbe94cb0a5c3f184711f2e36d24b9c7f90bd236b446084c90952140422b8471141a13e414b4363810e02d4080817716c2354c57e83b90cba25240168dbb1aca058c7298b9315ca09f45708f23113a21c41f792752592046c1b1829d08e20c7c18e8501056a0ac42648435099a36d475487ab154614ec42b861686c74b248a0836305461c8c41187db0faa1a044b98a6d14ca29c44ee8a031ea129964d08a65061a23041ec80a502a129b64e586a724d629c24b9cd6d14da25cc24289dca5931f8c27b8db4a4eb021c05a817716c2354c57e83b9129200b40b18e5317262b946d08ae319f61d743ca87f91b5a092c12486af099213dc6b6821104261404203845916de2f6434a868b1d8535963ef85af0c7a18dc0298d651da233941f791cb877e2b425b0c08702ee25241dc865d23960f8c75f8b612497394c5c992fe96c302d47ea80b50b5e2d828e5d24b02ed427636f92829f331c7451c4f918a721ba42bc4f0f8422137413c4db595a227444114dad8ff2202c663cce515a12db61cb8d9f1bb904060438afd07721974016817719224c146a88e31129202d40808e33023a32aa080c177016a0fbc5f38b931ca6040405a8b6d198e1f8c27b88231b5228043894b6da28202d45b68cc7823632aa5b6c80b102e17bc3fc829709ee008456886d70b2d00b6043802d02ed20460e585a91b5900b66da802c90133f7c9644385853a136c76441019d720a4a016c08712920ee432e8afd260a20443c98809229e17c4016915114720954080838490132bf41dc865d010e20443c99305129202d440483e31c6611cc5b684db09122e445c9827d14de394c18f831d02b20ad415982b1007604341488007189e2cec66389c713821bcc4b54cc7930e262c17c4b6d85260cf40a69141104618fc552c8632139202657e83b90cba021c4088793260a252405a84d910122a941f483851da2122451c8b93108a394c44b815910c6331c8344aa5a60a021c4a483b90cba0fbc75f85af0be200b40804811a60a021c4a483b90cba2bf405a88111aa636ec43e85af1e1e38cc9818f910be2208c01685330f560cf4080868309b6223414e8eaf0a0e00dc5c68b91172637646f5827d1ca60c7c0ac82b3056204345528a9916da07c27c8c0b51f3249d2787c0b51e1d204698283b915fa02d4043881107d238cc07f847309b2142c5c78b8d17222e4c67d8dd91bd609f45378e53063a05641738cc7074a0a5c37f8f911a8a472a408c08707721974982894915fa02d498483e308e62f9c6558b8f1722042c67d8deb04fa3684537831f063a) (ReplayFast.packedGroup 6 0x204481a875d0ffe1bb44f78501171a2e44771827d04f2084c5ec90a693df135c22c846513de084c13c90a1164a035c67d824693df2f6463a8b6f13de0d141088da71e1d40d651a8a2f1c2625c41b4481189ae04ac6068c071c960bfc5e5850104f63c3c13c845908ca11c47548b690426083c5dc8afb10213f268288dbb113a021c44783eb07da0f944a681af0eea41248e390350dc21bb47e4850b172a37e48208802a14f0c7418f82e7056a34827e4c77508b211948538bd90f5a3f2440150a78eea31345b784cb0a0e2e3c67d8dd11b5e126412380d7049140d63ba8807180630346038dd11c963db4285850708b211942658ea90af615e429d8aa311ba40d2824d05110e221f46dd8087129e25240d7802d15d2360c2d786a10f4a14cc33f800920912e665cc896aa1171a5c2098f20a0a3021c44783ed129e06bc509c02d0e1d223e043894d0246223c5098a5f1b7627d415492bc98571bb48cc4a13835e021c4a7802d14260fa40649228942706bc37c8087129e2524016847320be38cc92e8a12911f06bc043894f1292048c8458d531b76490c7198c2b15d216bc8288bfb111d422e37c8cdf181a392c5f390cb07d1415e00d8e96a0a3021c4a78949035e00b46c185af0a1a1a842ba8c6f236d3dd620383689edf26744194e8f8f5a1d8c3ff4e7f89a20b8c1d84e3da1164a041474ceb93be38f21dfc3bf0c7932be2648a78994f04748ff4c47a53a2b42615c11d02c2394c60387751e6e201c12e86598f661eb432c4a13835e1be47478123005a021c7199227021604645fd87f10b5a16bc2d890230a6e14b42bc8f811b421d74602908c8e1f1be43878be70eba25f69128b908453368411447ef994e2f9a387cbe71bf6423232cc6ed17b1097608e81611ca62e4c7d5850708b211942658b6e83a7255c65741af824600b40438659035e0f8c71983e5123a25347188c9103a64be488d89f519da1a043cc84c909ee13cc08d87bb1aca39c425b8a34835f1964091802d010e097450983ed035e29f488d8949185638c4648887f02fe27d47ba89f5223633b434082db0f321e7c2858b9114de1c3c37e8dfd138e1eac682470f8a162e3471b8ee309921abc3878d9b02561eec13c827b1bfa084c37785970bca23041a1919685b71b4436b8d02835f021c50983ed07d6097432c8123005a25344a48e31192221fc0bf889d20a217dc7c08599117616cc29085250d0225f416d86af0f3213242818b8d17222e547718e371e4629bc6fc81af1b9e1bf473f8ceb1a8a271c4ab89851a061eac3f788010ec23dbc48288590c3106be2628c471b364a7404281af0851311e3ba812b0f76311c8825051913a1d748288e731b9d41463ae8e730eba41046fe86e30dde366c0959104a0831eec6cd4e158e9e38525e8c9051545284e12e8659024600b4043811d142629f488d89491aa238c464889f519da2f427f4c0b70522452c40188070f5a1bbc33c4e158eaa340a509c25d023a1964091802d010e25344a48d511c62324450985f71f0222ec2d9852117a31a045e887989427021c12e8e311426354408e875d1c2a0ce44018c0d1c9646441474e158eba097408e80870f76284c19c828e94273854064905d07d11e6667c86d314e10ce637e8e5884bb048c0e9ce17005a429c6c18c908247021c4a78087024638cc1f2825d06721ee450990411fd22bf401685f71f0214348288dbb0f3216cc45d86df0df628bc38e915113ae1a0401380312362074c105505194ce3a144b6919d145d41063ae879f100603247f24fe9810e048c1f18a1306721ee423986f9239d284e718825d005a196488d808702460ce43dc83e315fa11cc97785f71f02148c64888bb1ee90ce612e808702460f947198afd005a3a3c48f8db50f3e032490a8dbb0b5e284a12ec08702460f9471983e3067209743dc8fe90dc21bb486788031e6e303408b81111c962464959902782c603146874fe98f722014723923d181a045c08880c51f7f392c9694799900a3ad4761425d84ba1e64574ce8f005a469a3ccc123123e3a3c0438e3307c60f9419c9243005a49aa19cce3104bb021c0918e3307ca0f8c5f38b9117262e546d08e531bf2097437c926d18f249bc44d425d810e048c1f183e51c664be4091891f1d1e00b49018a108247048c043879907da0fac12e833915d21bec2388fbe93db04a417283b08cc306246b48e9513da3aa2091c0870f320fac1f6866104ba00b419c87b91c5e1d742fb8f810b3214340914339867238c273fc12b19cd0ce6043879907da097423983390df23efa19cc0870f320fb433083eb04ba2bf40168339223613643dc8489171a37647dd89df1cfe33047baca2f208228d273fc7b9067211cc6fe86fd15d345dc6cd433988e6136448387b90a062e345c88dd904fa29bc7dd8a5313c6278457489c90dde0ce47834e718eba1e7c73f88028f33021c4a7825d023a241c3dc802d02c23cdc570875d1e46415a3a5c5b11b39097612e8e8f005a37a46dd825d005a3a3c2fb859915fa36d43cc874b010e0fac26c83ed08e61be42818b8f17222e541448a6f1bf247ac3d78761100136d6747802d1f0217dc6f485ad126a212c3538c1d130236ea60ec935080210845058a34926b28bc8c58a388f330974747802d234e0974747802d1bd232443cc8ebe919704540b0479989b2)) (q (ReplayFast.packedGroup 6 0x94c0168f808447048c32e8afd0442094c016808707de3e042fb85210a46166450984d9056e12241498223171a1f2c3958dd913be3eea509c02d024619747c085f70fbb3f5c8ac42b78a4614841f782b70e5622ec3aa8935183a2602395ca2f146a12ec4c04223823a1364483829323221f2c5c68ee31c6e3c8c6ec8e8b13da0ebc30c8a531f760ee48ea80970d82278c11142b797ce2e4c7298b9114de37ac5c68dd91c6e11cc08e84d9120e0adc73f89ed052e056405b80c31d2a1c3c37b86eb07aa1da43ee470f95fe35140fb91b506b71afc0e6422184a60d6c11046cd904629dc2d685f68443048c32e802d04410d6e387825306b6247c57e81af0d9a021c091865d005a17dc7c08de90b6216b428688470a5a0a7444b885110c21cac37f847317ce2e446f5827d1b4229bc2fd81f703f20c7c2bb8bf90372006420781990a9e2e94579470f84a60d6c48f8afd035e1b340438e330246197401685f71f0237a42d885ad108e14b444b88610e1e1cae6da87df2396408a387c0c908e62f9c6558b8f1722042c0898cfb04fa29bc83b831f17f231ac1598c8c835f048c0d746cd86b6247c12981230cba00b419e814d0c7e18f42d785b10b5a150e2968f8086b711cc129808707de0d6c26b854315fa122401681231822046432e85f70b5a3e046f485b10a5a2e345c88b931dc638dc13e8e53063a0c7c0ac82e5002a0374047808d075e09e447387ab0c7e208c423814f0d3a0024299454386b6048c32e802d04a617dc2d68afd0a8636d43ef8823054629da2a1c253005a048c57e8c1106b6046432e85f70b5a16646f48f8108e6142c5c78b91172609f45378e53063a056417280b701863a542a18e170fbe28244238861112d150e5fc8c6b04b20f521adc1230526048c32e8253005a021c1f785f7052e0cf42d68f811bd216c42968afd1822208c34e872b0d5e1b341ad8db51c2e408c1438ad086b71bfc2398be7172237ac13e8a6f1c5607dc8f2831d217a0c7c6a2803f0e1d094e09180870f2a094c2a1811b06b60f8c50983e886b7094c2a1811b02461e54043835b1c660324655435b84a6150c08d835a9603374467d8d9f0492092c108820f2116343c50f8a1918ea3af252fc8af1d61150e12981230f2a021c2a183e307d20464509c4d71ac9150e3f3825302461fe435787950f26021c2398be7171e2e4467d827d14de150c71980c9063e2fe465582b3022632323f3c1230ff21f643f3454382461e543c98be71726394c5c88a6f04fa37ac5c68ee308e61fe43ec82530d5e046426b87e7063a42f45fc815905ca02dc0618d0f1d2a316457f83d5042609e413987c303961bfc167425382461e540438543052e11d42858b931ca6094c1f183e9023a4b62129c08702461e5414b84750a162e4c7298a1304a638ca36dc6db0519284e2398fab0a851f7608e8be71726394c5c8827d171a38dc5c78dd108e613644838e7f07620ebc5538f3d1021150e09187950cba021c2a183e307d203243ee8e1725fe3afc5c985af1d651f762a18d5102461e5404383e901920f8c3c9875d0cba404c5c78dd11cc61f7447393068fbb03248098b8f200a0e5c5c68dd919f613647fa92c28a87048c3fc87dd0f2a1e4c3ae865d010e2f9c5c78cfb0a8638cc48f814d098a032431f863d0492092c2ae86d90b5e08340c28833051a2124422821b052e0214214454382462f9c5c88a6f04fa37ac23987f90fba1abc3f3831d217a0b942a182970dfe07dc16791a10399150e04381230f2a1e4c5f38b9104fa1fe43ee83ef0fce11cc18f831d05ca29bc5fc90bd1bd62e3c6e886af0eba2a9c41d854312b20a5c37f81f723ca1c3a4f7ce0d129f052486147e78246197404389490fcd0ade1f782b69023056418f80b7018620ec5b2470f858e07345808b368d971bfc67b42598ed21f0c92d41af805a3042091c02d010e06bc4a7881104b2354c6dd889d02460fac1f286cb15d23e042868dcf0df611c42bd8bb51b42377c14c8c05214e0c7418f81f703f22c040e782e505c60acc15881990ce61a4469181cc8d97048c12c8d53102206bc3ae91c71b9d048e12c8dbb1aa62044043894f129a048c01686cb0bee22ec3878a2f146a4afc1f784be8e1f09646dd8087129e00b436585f70b322ba46a981af113a20443878e3324fa0a3c3dd811b2172058479b86e10dda2b84572876124563c8c13e8bd9155e4b0430846cb84b206bc4088087129e25244a68123005a1d748648ce50d961c3c3cd888f8f76046c79b479b89ee47ca387d25d194e1bec14746cb90221e6c864875d04b206bc43e8dbb010e253c4a4894d024600b42d78d8322323a445be853314061b6436586fb004e00c47a8820a84b32044447825919ce1eec9728dce84b3021c4a7802d10221c3c3cf8f81108e06bc44783ed112e21841f2894d12923464091885108e6143437c8489172237ac13e8da114de339c6e781f7181606f42bb8259059d223e408870f0f3e021c4a781af005a223c1f18ebf1c7a37a2387c087129e06bc01689ef0e1e0fb24f7c1af0df22044043894f12922534091802d111e0f8c75f927924021fc46f485af21922b9c31b86d71a31223e0d78087129e284a408c087129e25244a681af024600b444783eb07ca0fb48288dbb113a3f2452f89f519da456c3d592bd0256135c3f986af19ca) (ReplayFast.packedGroup 6 0x283210bc1230f2a021c01181af19c21fe4357879307ca135c1f683eb0442085c040890702561f2c5c78b8d1fde3b8c71b8dd904f227b457883b114a6084c10782e7133244bc6298b87000e237428b895f0d31085e0d781230ff2008c32e80870fb205c48fa808700460fac09181af0ff20a843ae879507da11c43c9850b171e33ec8f78b9104fa2e346ec8e371ba233841f284d90d5e239c48b88350bd6049408f82cf1a1e20a48534023810e008c1f18221024619740d782170e1e0d443f3811b02c22b946d0827d15c23c8c7198a8d005a17dc7c085990a1a36ec7618575113a16cc36f85390a76208c3d587db182e1a044858683185e30c45c38bdf056a1c0c1f7c471063d008e3f384d706a2046c0d780231f62354a011c1230cba00b410b8f810fce135c1a8811b035e1c3c54680870e46208c3d587db0faa1a043548d5307de008c0b08ae11d9e3b8c22b827b036e082a3f3c1af02462a3432e82170e1e1f8c4118715005a17dc2d98dba8e1f021c1a8870f07c61f9c08d84db1f621f9c26d83510f96046c043870f1c660f8c091865d042e00b414e80c90442058c7678ae108b211947718f230bee36fc13c8599042232b430847e7810e1c3c71983e302460a4c14b80c925611f7630a8bcf0faf246477b470f86a2241c08e81230cba06bc5468217005a05845708ae51e4636842fb8f810b32143430a87ab10461b7c76147098e3e14843eb8822877f208c980863c86a3085c129c1af15d1085e09181af151a197401680870eba1e4c3ca87f90f1a1e0410b825307c638cc064835119ca1f6c48e879b1c622b446818a09023621f42648d6d1176056476784070bea2b8c57284590a1a14cc67d8da10aea0044124853d10190d460918795010e094c71980c90f2606bc1f182170ff21abc3ae83bf08e2142c5c78b9319f6374472991ef0492092c0ac80930316062408b8350877f021c12981230f2a38cc0648fe1042d094e0d78d5302460efc10b81af151a094c08e808708e23b3c26489491b590efe0918253042e047414b84d7077e115c76743bf824606bc54682970ff21f6c67287090f021e4c0438ddb1bae25242008fe284a7048c3ca82530546048c3ca8253042e04743fc86af0f261d7404384d90a0e2e4c72983bf25b20fa21dfc4d90a0e2e3c6e8811d120e2e3471b83af1e7a0ec467d834f1726394c5c88deb08e22bc44f68159016e2d9474a92c515fe35a40e681f084a7085c08e812323720a5a110c1af1c61085e0d781230ff21e043c68793151a19743f387d90442094c70b8ce51b5a282410b85af050e4062110c221035e048c3fc865d0fb21e5448f82a3029a47d2129c123035e08843fc86af0f2a1e4c3ae808704a613641f4850701922e3c5c98cfb1ba2394c8f7824904960564049818b031204541a8ce951ad2312c7514253824606bc11087950f261d7426c84710a122e3c5c88b9319f6374413e8e53069e094c0ac8dbb016e0c7418f889d16ca204441f8a1e84a706bc8d78252869f030c84f42cf9d2a0a4462b882b13c23cf452683ab087a2662129c1230cba021c4a488b2844306bc09187f90cba2a343ec87e70f021e343c98087052e088470b8ce51b5a282410b85af077d088609181af0ff2197414b87d90f2a021c0408b931ca60884719891f0192056408591f48443048c3fc82970fb21f9c3c68217835e048c32e802d010e25246dd887d0b5e360c299863d0012002c0a741af82461974016808704420f941f68473035e085c8698f810a1a338426b807a842f021c11083ed035e11cc1f283eb02461d743c987950ff21abc129835117ce0a845c78b8d17221bfc67d8deb04fa29bc72e8e2b063a42f416791ef05ca314c62d829116d22dcc1a78217099627a4566435188e613644838503171e2e446e88a6f1cc62fe43ee425382461e043fc879304a606bc043822107da19743ec83511c2e2ff40b8889720ee20bc36b8a0886a3048c3ca808704421fe415081af0dfe0fb4357879307d61d7423983e509b2140c5c78b8d172237446ec8deb04fa29bc7318a3d063a42f44e38351148a0b941738bdb243e1c3a3eecf3f0d971f2c6704253810e08841f28123150a0fb423984d90a06197401682531f0214345c88da1035e3d3409182a084a7048c40d41af810e0884091865d15fa094c1f6847307ca00b42fb8f810b32338426b8501171a3c8c3ee8afd04a606bc043822107ca04ac48387cb0c29094e043822107da11cc1f283eb02461d743c987950ff21f9c3578ce109ae3ef40958b8f171a2e4467d90051ba238dc13e8e63054247bc2f5890511fe094a15bc0bd041e0922129ce5d259602f45b642238a6e1862110c1230442088c12982b70a1a0a4c14e811b0d95094e1108123010e094c1f183e9023a0324925815e84a7088411181230cba2bf4129802d010e284c7198f81023a17dc28681610b322b845728ee31c6e3c8c6d0857b0dbe1bfc37386f310460a5c3d58c1711fe4662111c2231aa12cde1cb8ef306ee0d1c96842238446021c11081230cba2bf47198253166e0a4c14e8b3b056e45643ea859110452cee08d847309b61f2c2448b8d17222e4c7718dd91bd609f47298dbf04f247542fd8159037206ec06280b9031a0a4400381f916761bdc17c8679062a08747414b37810e088c7198a13819249b215bc1230cba))) (q (q (ReplayFast.packedGroup 6 0x4c36124827304861ddc65f80011e414c2e46388eb1279068646981a0a613219444a530794f64a4c87650e394f6438a784c4031e11483e29d920ea0034004402530581e2196c86f418182ee06047c053038d7a214c6ee53018af2299297bc7bd0f7624b246ec6e30ff916ee31e863f0b76237296cd2590c7a18fc2dc85510d014b5e057828ca07300342aa9038a5a30ddc28a850aa5931dc447085dca58b3ddc0f845298a520b6401a52c18ee212fa95dc4710a154a0623a8508a4fb380c244527987aa2e7428e4f2989ae3ca2022c1b905ca04940225275a3c63bcc112524f971e0abc92744a3945e128c1b4526f9b6e286a935c7551c2a113c4d9503ba07618fa92ec5530c7d496e5378b90a4a707dc1368160969738245a5524b9c6646ea5a5cb4b00462014401876b0ebe1dcc6e780111cd2492c65686e307a948561f58e60a0532134814506d88ca141267bccf71cd2141c3de8023172a37e440288030ee63ab46e74cf78f7a0044011921524a641b42448113021a2e541488df919ee1dac401506d8f7a008c2448b951bf241b44015253a42a3824929506f896a41ba929c7bd00462014401876b0ebe1dcc6e7924b802232b41ea86e11c61485690a87bd25ca38c2921c11f0521485623887bd23971bec7d44ee1837606f45b48ee0a35b10048d64fb981e60e3a31acfb90c6920f64b58bd9107a20dc2cd85d2a37320bc6e28f8d071603bc16e4dd7a42a375c53e84db09122e546fc87bd2396008c401891b20db1dcc6e74fa784de07da6ebc0230ee24854239850b172a37e440191cb00464854239850b171e37443b88dd71436232450c895912ae0e4c5c8827d19f61ec43db8bd91a4239cc6e7906d1f4e2a6a836c2110492091c0098db49baf008c90a84730a162e546fc8f7d2372375c3dd87b70f621eac0118771242a11cc2858b951bf241b45c78dd107262e4413e8b8d1dc634e467d8a9123961bf43778bd91c8631d45cd925b2496494c4f983fb248632fa92dc0230ee223244f983f90932373c12480d11b69494e37c86ef0046492c4f984cd093209cc085863d0b32174c2ec80170a39492e37c889d192146e6011877123724852921c03f063948a61088bd918ea27ca90ad2150045489e57a8d1112d1489606a8dcea43f2dbc7418d0f01a60dea90bc4711b9d472e01191cb242b2a1c54087712407136c8ffc7bd2379472e0118473239629f426d87bd0a122e4c5ca8e531bf234644018d0d0ed61d7c37183d523eb32b40b051cb88e6008c8e587b10f6e47cc138850917262e547298df91a323df465690faa3e7399c5f351cb80461dc48dcd02d100546de05d8d0ea36b2bcc7a74b4b92362d2c40251b1981a41ce48c907a88bf117c83951af934233943c58e9aa10b1dcc8424cad822632b2382cb730e09469e17081aaa3432d3c1aa519da1f232428ccc6f90af5465e289857aa317044c0ad517f884606d28aec35d0961456e351838aa29b3c8c30b43d38ee6032c1e94d238136348a8a1c7bb100544de3d88802a2130844124510588163c8287ccdc51961028e1c58b2d1462028c81046a3946228d4212884d0d4543de79388daa1d343a433c50cf92b22722866c8fd1e0d432e1c98a1b24a6287a863c8e7120e195469550c38cce45d27afc6fd1ebe246a855c5110af5236e46d88c91055427e29c81bd16ed3fd61248ff5049541ee08c81608c6344c431890518a5e17d2824c1fd1471410661b89409fc323647f05035881a287a7fac40b1019374e6e989429fdf0ec40efc1df12813f8e22684049fc303546ca913706f53f5e373853913122dda57ecafd12853f263bd88d5128617647e2cbc518813c2e78582729e83277442289829e7f1b843d988049d87038c83d4659900619644034ebd8f7246f2759c4b5147104d61a2813493b327645384e9b94f63a6c25b914c9d63135c09582789d471edc37087fe9d231edc37088049c7b022c6844de7963e2e526edc24719f6379a6ebc7bd0f76385a6dac4cd0a0e2e3c5ca8cfb1bf2091c7a088069b4f215418f8319085e010c2a788f905f1360e398868d0cf1348e45885ab22ba0d5268cc0c702c533de3de8d0d0dc6200c3af8678995b043474a4c8d89b613aa618ca7d1ae130be4a08c1d9f82310a608ca710f3226ca605c10b01962c2e585894297bf0e345edcdc521d92df638e89dc96db05040074b3b95ba20aa57ecb2118852ba634881f895bb234c4a14a458ede1bc44034a3d91b224f2509c8e9118e24f2506c6bf1eed1b6e55c8c4112791b4e36986da934b1fa4855494985c20c72485cbe315b9238e36d89b28e1f11dc38748dd8aaa003a44bcc0712351a8e351898090231ee447a913e8fcf1dcc2fc4729910e2492387c6fd02c607dc6f58ae48e0702b4471446188ee118418e469b859a0e2a32ec92d0fbe145e7e289a488c32d2455c816286a3136c24442cf8dee0662129c7490b7d08863d787b517b1085e2648cb0835f0504866415da52e0572091d0bd0201027634d8728810f1184171898b088100b63ea88228047021c01183eb024619740d7821719a20f9467084d707da0a842388501172209f45ca802d0bee094c2cc812b1b760c7c18e889d05660ac417282e3259620341a380bd0139085e09181af151a008c670808707ca1e4c3fc821719ca1f6c4a48dbb1b5a340c50184f90886) (ReplayFast.packedGroup 6 0xe341938e691d67132426d892307a1276608d802302c24d2c7298ab915062e4c620894111ce23ac47893770f262dfc4ec89a113963acc20249d995062dfc4ec8d6d18c627e438a8d93242227729bbc507265a142c26684d31546119475451cd905e20c444a459385e6032c01182a9019202d46d88d4d1106164c8c091cd251e4c6e5c98e531ded473632b80231f0217dc8e685b31e4630dc4a088f515064562947c7f90a0e02043ed8ce509922a0c4918ad0a303135c6fa8f568b27195c01185af0bea14942c98c33124a22e41f99180a39b1c7c32b80231f0217dc2cc84c1150600b48ac44c191ea13028a7c7931512453c2fb50dd88ce142a6d3c50717cb37cc49f4aab9b8a0e341648327064735b41e842f3816a032c05b80c901860aa41518be51726394c5c68e37171e33ec19187211b4e321477b82f321ba2aac22b847308ba11a403290f5101a1d743fc824703ae473286ec0cb004602d405b80c901860aa41518be51726394c77b83231b4e32146338c43171a38dc5c787210cae0bcc6878aab00ca15549ae8c33047243d4473893b113a24843c987f9119e1abc69085a7130e255c4e04aab97c62d3432b90dd0e42008c98d875d0f261fe4357855100e2003c2d886390bea18dc08581450a46239c26b9131075e349c2d3835312ae4a3a179c0cb004602d405b80c901860aa41518be51726394c77b83230cae43746d38c85171a38dc7718721006e044c98d875d0f261fe4357855100e2003c2d886390bea18dc0a2852311ce135c1d882ef226200fc6938aab04e60844179531b8cae35546648c3297cb0c8c93d8e95006e142c239807517ca141c04084c909ae0f6c98d92a30472248c6e28cb1071a054416485b70986280e50188c0a637195c3c992139f0217dc292800f0b6e08e26d3c9191c963bdc285847300ea2f9638582390102248259ec94100451c2e32b8c328dcf13342698ea889831f2c60b432380460c8c23a86ff0e162ed46218c671e9a15e44a08943139220e442a889f24250c8e01183230f261c2c5da8c431282250c47384c1113e1b9c01b811302c22b94729827d172649ec59e8ba517ca239441c883b0aea14dc29e85410c8a3e5c6648da7001e3eb6165849e8dcf227c54c80071d2a309457d8ba311ca209441c85750af61bcc373854f07aa046c77b860704262b84771931b04e91c2e48c8e4b02c21b36656927a89831e4c0118f5711ee19143ef8a7f0d99127e1ed933920de101476f847b06810c8e011920109820f6c72f83230e162e4c93d8cad1d2a058401b8ab91882250c46788c3165a0e34551849f06b2371442884c3136e003c419841f0a5e00d2385c0231cbe394c70d8f6d02c23bdc4a1810b02264c7432288cf20ee2a6429b8b9b0af215d4379851e898311cc5f38b91172609f47298e1b063a058499689411286215c089934686470abc19184731f5a2f9a191c2cd05920b2c191937d0e16130453b800f0ff238fc2da85f89cbf136c0408b931c3625044a1935b11de233c6908e5f1a1d0c8e1ed82cb05920b346b68d4b26fa003c1ac937707a238fc76f8323064a19ec35481e504154df66b68d4b1c520f6c0288dc506ae20cc20289a908f6455a9bdcd0f26f325044a188cf224d4dde16482cd1ada352c71480ab10314dd63b4877917b14dce58f8c83143111be231846f16dd20662fa88190bf14dc60dc827aa6df3db45944aab919e2aaa9b6ce1b127d4dae3e385391a8d0bce1d783b106a62d3435c82f317c54da63e481bd14a64a2c13d4389a3c20e229b3c8b90471440647b9100a6cb3d5c3eb8c428a9306240f84045905634841488ba70a9201129b1c5250be54d8662c899a8b4f2f8c1488bb70b4e19e29afc6450aa21fe46aa8c32a6bb195c01190ff18654d6e46188e912754d66415935791de2502038c52500e2165a2d3c5a704b14d561638b3910554d4e2fd8bd8a6a336849a7c5750af21a1c28f534d80464d2e47a82151ded4d265c28b65165e4cba9a3c8c31db14d1687a87f90aa24d0e8909341910e44c299fc97314994cf6611816085db233c461932f05da2a8a99dc3a9076222ac1a95139a2722c1a99cc2c909762cb299bc7751c3d4cd62fa85232261349e4618d26a667230c49c53318426091a8c1c89f23054cbe18e831908120b1a996c8cf12854cae9848454a65311942855319900a200c370914aa51b4c643708805180e386c7b6928d12854c668a5854f1006301c70d8f6d2631210e31d8f9710854c9e67f8d4ca64b1dd460d5323896a1012990c507263f3f4c5c9531d82360464496531b84f210dc0e553198aea20e44a144a190ba010c2505317934227e4202527f8816142a584c0370abe0a4493f414f8f7a1eec3d5856d0b5a16c42d78b090e36037c11c814f1b4a15542a88553001e1a0498b88329b4b190c31f85970296332a584c7bb0f5615b42d787bd004636948908b0918a936963de87bb0046154c4198887161235322b6c6430c6e15542a885f5223e17dc292856d001d160632186371b4a16042fa414f804616b42d885af01be35340a785550aa2154c007868111264c5e0d18528829f16c406f85ad0e3616bc321863f1912165c0a786810a46075c41989a70db93696321863d0c6e17dc6d2855103f94c5647a87cb0c2d4c4e48e8e331a554c4634a801b1e414c3e23984710e45)) (q (ReplayFast.packedGroup 6 0x234c9c9d12712814e4637187b710094e3e3b09136a71b3f3411c538b87820e2a9c4ccff21d94e1e4778d208f231e143c88680a70b345c34053839cea122254ec2b30a262a729bfc6930a394da6836850108b22dba9afc0cd191946263289188a54f0fec171933aa4772dbc690908588d60ae418f47cf91fa1f3a839c7770316091280fcbbb17b21ddc28785dd0baa228c2d54ff98a22237c2eb4fc58ca23fb27dbc6f50af53ebe23385009f3b2f6437a9098992f04640b08e531726322e273850698c71bcc2bd4c3d8e8629425d1c85d0ae92e1e6878b5096ff1dec4708a1a94b71dec1254a5985c60e6c7418372944f0bcc880802302321ef484249ff9726394c83d496fa0f611c476648b793121f24529486d8dbe15e2427c8d31275208662189408e5b1bdc5ec47279726386c80f42f188de3484178885b16de25644e0469f8aaa3b449af4621918a348230dc51d0ba9177e0c5858d831225422abcaf90af212b65c38ba30a9d129e2d785f08847235c1ddcbe51f790ede49f8fc50bb90ed69b68c8a8667084c3e18278860f26249b44237885e10ec0f8422d9bb230da0d9c39105ba325a0cfca8918c6364a056c4ab015a08da053c2f3097e02d43cf8307014e067c0d98a37045a0e441a183570956046412d8a9709ae148c7c085f90cae190c2cc87bb11f2305c1d78321957a2f3a116c79f097e06cc51b8a3508062134190833104b619ec33e85212236129c116911f0bf2195c2e087f3106222dc54a89b314f106ce200879f097e27e425684af0722096c01781b306422a5451c4321909a2a5a0d9c657053a446c0d9419f814e0bcc3cf80b5033e0c8411b80af27090cc621289808643029c179879f016a1d5c9c2419f814e0c1c179879f097e02d412d819f0a42148c54b8a39146e0cc42fb86570afa16341998321152a27da190c3210d010cce54a89f4864320cc50589a714b20aac1904331952e28dc51c81ff0eaa20cc3408a0b134e155c52c8a7f05561c6c190c1fb0db9067e05a82f30f3e12fc12d80a7060e3e042fc86570c8616643dd811b03fe0cc42da80b1071e0e4415785df084628e451b840514160aac52c8a2714b6080438d81fb033e115434082e106421b742398537062e18445e68b4886630bcc25f879f060e02d412d85f903fe029c7c086430b821d541998a3683ff20bc91d40a7860e0bcc3cf84bf016a0cc40538f810bf207fc2ef8a39146e22ec3aa8a0b14b2289c53f8a570cde25bc30d85b11f3a096c155820303f6067c61e41ff816a0bcc3cf80a70bf23e041988307097e0e4459680b1117e106c1b38cb904b60f6c1dd83b7076a07fc08d866f1b1a3edc26d8d7683ff02d47c082f30c8a186c15581ff033607ec30ec05b001d177e212884d13022a5c33e825b015e08da20dc757046d029e198830705e61e7c25f80b5014e212c3538981152e38fc29983ff0836096c1c880090016009c3108237146a19fc3ab81e50bee208415587270415029e2868331060e0bcc3cf84bf016a28e451b85df0722213c71f86a904b61d6405780a70bee208437c8a950cde296452b8a5b13ea1904419853710de15c41ec90731769177e179879f097e28dc51c850d06620c1c05a862104b61aa471f8b2d0bbe18742fb4621815a1d6230ec34310421be41558a95033a080410181fb14b2289c52d89f7080a115434082e1076a1b7408c84d70a6e0ea42b88bb316c5177e45e85df0eaa02c450585c10a5a32e452c8a570c7d0cc6179879f097e02d4198825b0c3a00c43548e3f0a660e44425861f895a28da30ec0b505e61e7c25f833104b6100c1838f8106663ebc51b8821152a27e2199c845152d0cc6200830705e61e7c25f80b5041a12bc25384ab146a28dc1c7839112a621344c08a970d4e1a7c7c085f9104219bc31085af0c3e2a5437c82ab0c3a20cc53c886d130a0f644df811909ae0fcc633833106660bfc396430785e61e7c25f80b5254e0c1c5bf89ff13a628da4ffc0b505e64a9c1838b7f15121e7c25f89ff1ff220c445d89fb116a4e0c2fb85f90cf61aa433787f504b61d6400680a70ad219027fcc2f3016a3fe4505825b0cfa1d5415585f90336468a4ffc9df060e02d417992a716fe2a243de84db0f3e12fc25684af13fe0e3c1c8825b055e00bc155819f040607fc0fd86811c7e3e042fc866f0c4216c430d861d001e1b7402d898505c20c845278c8f1d37377c18c4b7f8f3e12fc5bf8d6b146a28e438e93831d364dfc8765383917622f42fc8e3f07214dfe25684af07224e0c12d4e9b8f3e28e451a8ff91416096c3aa85f900624542183c2f30f3e12fc05a8e9b235e29ec1ff8d6b146a28e44fa89f70e3a20cc340913326fe35b46a5830715a2275c36a8454a6ff0fcc596838f05ba002c81052a785e64dfc05a879f254e38d2820cf2320814e162fb858f0bf14e0e01782dca6ff1e7c25f8a7b172e28d298bc82325333e043ea9158a2bf14f429d92989a371eac68d931715a127666c4915f1b8d164e4428d4a85e70bcc06582a90186032405b80b513b2164a9a5c38d165a0d5c2614e5f928223c49bb49d9804627649a591cd2702480472f937ea70319148a7537f8c8a2a0c3ef892d05461c8c41187930ff21e046728a08a6972764322802321da453c6f492011cbe1fe41ed8bef1f1927660119181023627641ed90ed1b8a) (q (ReplayFast.packedGroup 6 0x4f1626d839ca6d3387489252d791ea4282927c3e1016a44f407b82fd0682493c283529f91ee488e98f8fbca4130f9c0c150a189b6369a21fc43f0395402e17382e313313fbe44e8d4c9eb711641718f5b0a113f862aa8551227a447a7a0c4591e4d3c6691586790dda1ff26fdc12505ca3fba69fc7bd194b23dc8004a5593ba1c3652a870c96c723dc60d46ab93ba1aac7a04b5f8eea3912595c8d711aa03dc1c74b198f7a400257ec37b20c2177252cc96b17b23132455c77125d9070e06a81c315fa092a0e1c0d514b20fec26981c30a0e2e3c5c98cfb200a34e470d824906f60ddc2ee85d9127e084c10788ab1082348c2d58bbb224d296652c8ae79a72087a52cc0d50bba1a5400d8e750a0e142c266840b238611c4339900a838703541fb84d30a0e2e3c5c68b9319f6401469c8ee31c3609241bd85dd0bb224fc10780190d2a1804302912d03863a5a339c01b081e2104911432189ae3c643b980d50f7604ac8508213042219cc9048ca50ee603543398b5f0f7604ac850820f04220c841728e8305ce084c5738dfa8ce70c8417282e716be2cac3b980d50f7604ac850820f042219cc5b1824b16322c7467d8f231a7e300c824876514b21ffc46f86170dda3de2190cb5f16561dcc06a87bb02564284109821106424a7c5b1824b16322c7467d8e371a7e2e3c1d8906d120a3aa43b288df15452d8e3dd877303221a2c34a818f0ffe20346068c070082392c7b68573232238c25afc77301aa1eec09590a1042608441718d1b06422e3c5c68b9519f63b8c6fc824b04f61ffc345929e96571dcc06a87bb0256428410782130422236447c8fe105c60ec45af8b6319f634e4595824b0bba09ec34a92089fc323e446c92d71c6e27b47418fe0a5af30dc6ca4f1982561eec3b98f1904f54a7e09587bb01aa1dcc1309209076224146fd82b515cf237c573837a9bf72a8c41583d5038e1adc79387ff1bf641b2904c77316c638dc6fc8b8d0ffe1adc5ec9368a1671d7c2cd85d886430d248248321075141262ce88ff0c293e6e158850b1eb709fc18a442f89a2140421783b09a37116494f4c478ad6014c02b828c9647092c12482251c4e2c440c88b7495cf2d648028b1f1bf22e3c28392090a1529ce5188edb264522c64588b228e1b29ec11489a1099228c424e8405097637dc6dd439d9cea141a1cac45b1d5109163b98e4c845329ec122822919ca29541ce4229872a09142648023188e27dc11486df0e2a1c3438b93cd21da0c162848b91278e37ac6d08a7303ed08a61228c4713f227dc1ca8a7b13ba115c2218db31ea235342028419060a091426486fb15ce14240fe8681172208a43564c47848a29ec62389dd1b6628c2623c3951a9a29ec3c38a2f0e2a1c5c57381fc872b091453d89f5278a28c43c381fd0f2633946d989dd0e1a2b9c38b4245804629ec1228d7b072a346c6a689f5278a35c46238dc70eba23e46aac7ab1835346e53d82451af627748248f51072a115c01186fb1f35311e4fa892114e10e5653d82451af6277422b90491ea233bc3c38793278a28e420b8405088e111453d93d11a9a1e4c01190b3097e0e5415180f70cbe35542fb8d1b0b32363447c84d702563d6c280439580461f8c623885f112a0e5442393d501d6050496b85f8a7ab08d42e0828d0bf2051c76853d386b203ac1c650b39a9a0da48598cd0a7a31e4c32285fca167008c1fa836927a242cc62353d18046217c44a839504aa211c2fc8cbd0b8202c41e750b382360fd476784d721660f429e7c6fb1b95412653d82451af6277422b89f91b8e1eac4fc8a7b145e4bbc3c94d7b94f633940fe93c50f0e28e451789f91b0109164e88a7b1af609144fb87150e1a1c5c57390489af729ec6bd93c50dbe008c86a89f70e2a1c5c9e68f9b8a162e4c5ca8e1b1bf2250440288e71f354f3623890eca79730ec4a053c98c923e0289cc2b122714f0e4ef8a2e9af707f451486c91b8d09162938d7b1b8d02f61a380bd041e2b0c58e8244a27311ac89c8e2a9b97250c6e588049af71b240fe4ae799ca1bec0118a7b15ce4f0c4ee93c919de43b46bd93c50f5637f29e4c6af27914f0e37d8ae700461abc9e193c98a164f1e37d8b9117262e546f5827d1b42386c6fc81f7063e0c742bc89411286201401f883b113e181c2ab4d7b99ca29ec4fc8d7b1b8e361c24e85090a4e38065ca875d1c014f0e53d93c321da13249e2875d1c092b9e6728a7b08ae11c44ee93c321da132457393c593ea28ba9e1ca7b0d9233945688dc7116a43b29e0cef510094efe1f586691a55311e3f18c46a77b10741b453bb90ca0d02393c7270a114ee632285f2a76f21a42b453b589b24ece4a08df39be614229d8c45d1a4948c60b180c51d293f7637c88ef11d23f7484688050ede08845248d210a0e37cc56e4fdd91de23a46068c071c96386c9188add15452c366068c071232386c509935715ba34845868163018a3f72586c91916194ebe890863d0aaa22349b1c643028a18ac9b1800ea75b35041bd53ab91ae308a9bccbd926f14ea63b7876327294e9e415898b1e4d4e961aa93a396a620aa9d0c80510061bbc3b183d4a73f27dc67c874714694e76004800d02054e6e7e690eca70f250c4a088d3270d4e663ba88028e2f1c4438b53979342371a0f2d39719ca07929cbc057009e19029cacbd91286) (ReplayFast.packedGroup 6 0x165c364863f027e1abc0c280110eba221c01181a311061bf423b88350f1218bc6878be3224e2b4c54b879f1926036449d8c39187631048028a6f1bf23bcc4e48169100102f604e88470c9217d42d88a650b5a164409c8555017a165c6e0863e97071924078913d0bd244a47e14a97854e068a3c4c591013a20bc44181a3110e11dc37e8789034d05a637e87b102d22a6a3c4c75d004637f428587ab0f7a2e3c5c88cfb14de271c4c282b70f124f8a0d3c09d034616449829129198244f407a85550c9218fc0d382a70fe1291e61c893a834f192404e88470be216b498291290b22330489e85550c7e42fc2cb86c90d021a0c3d581a301ea00dc443802311061bf423b88350fea069c4008c0d180e301414c8e4b1c3629bc4e489c721d6262c4c38a971276291c2844a9791ae231c5518aff189607345c1896a834f192404e8cc1108e17c42d680f51106008c422882f0eea2a5449a416f9122328a0b4c1bb18f902762c88649013a3154636913d0bea14942bf91290c7502762c88649013a05bc61981a30dfa069c11c85af08ea2a5c89e81691f852a5e2d786491bd217d46fe85250f5644a42dd416f82de42fa0d3c0230b220274449855310ca069a317c1b91c91069e324817102ee05ec81d863b0c7e16c405e86810d921b542cb805b218902f629090931f0102762c881a30c920274078913d01ea44a40308555186618ec31f85af1066219402d82a7050902768708591034619240119385021604f4894813f00fe00442929305186617d43ae85990b5a16bc317862b18aa08e4419859708ee1bf44288861013a1abc0d388c711a6324c5518a9707aa062c05e41a78346192437e80230eba16440d393ac817b02f40228b4925954eb69f38022a1c316440d1864901ee43849c2912900fe149498285f518aa4eb461953e7854e4f8e3cf88911411069e0d388f71dea20029d6c75d1ce54e1632490bf0305438607b8591034619241f3847121c24e142858b91172a29bc6fc93ad27c6315431d93e58afe17d29f1d0bf0b22068c324802311261bf44e4855310ca18ec31f85b10f5620043ae8a15260a447c00786d500b54eb60d186492252149498285f50eba39cc62a50e18c9230cc0b790e0a70b068c1f384711cee008a914c2b3019e4eb48f750bf8b221924532858b217d47761099228a0fb1fe483e85510b2d32be5ec912698fb11dc0fa8deb1722464254bc7b10ec6084c4008a97181a139c17f8332970706240fa4a978ec620046018c0d17060bfc4ef8caf04f11e9629285f48ea32e3c5c88cfb1bd6091c13181f48b23068c2c888871106008c23b88e7185d19867938c4e8bcb084c3b182488b23249489888e70046160698f901287e3061c33041d796ea264c35c41a38b02068c66981a318fa16b4324913d0aaa38343f2867d24b2444481d858100ee008c0eb91ad21fe16442f841d7834631f42d68649227a155470687e50ea219f492c87ab2076239c88880f501ee02d42c08db1110e08e4492889d09ce008c7de8a95171e2e348ee8cfb1ba237643ba8e632585068e2c08c7d00ee1924011871b0bca148c29086810aa2068c05a913d01ea179c82d81d70bc6345c85b89252262217c02d91ad106643fc45a832d04163ef454a8185171e477467d87750495068e38d864900ee179429086810aa2148c2928c7d0046060c0d187a5001e075c02d832b07e2249443447a58c9216042d885f68bcb160403b86490b2e155489e8f808b0301dc32485810e36179489e85ef0e3315542cb45e58b021c6c63e80770c921c642f285f50b2e16bc2d885550aa2154c007868110661a9442480348bcb14842f286810aa218ea38ccc7d0c9201dc0c181a31b9e0a846cd85810e36008c88585250a4614847f0892522621a043d286d507e246b454a833b0472082c45a81b5152e1c62885c5f50c52165a7f0c5210bca4e122c0cc7d0c9216b43c087890e8e1d3431e8e0d0aaa44f42fa85250a46003c4928581016531f6324912901e2149463e807127ca1c6a63ed1290a4a03c4324862b0be9257e8458ddb042227cc6388b7512be1ae20e9cd2115462f6462b81d283470f741f3807701ee19241508dcf0346442c2aa8fe1001e16c463e85f50bee18cc29087a50b021d34059510b8c9201dc1508d9b004621a4885871b0b2e43fc29191ad2261442e2d6910b19a521a6644863f0c7640ec38d86810daa008c62a85b1001e155402d859710ca148c44945818bea148c01185811c1a44c445c88691261068e29293e30406068c03885510d024f962d685f4a7c7149429485f50b5a16bc38d883310c601c29f0c8d50f7601a46ce91291286310c72585070992135c1ee835925ee32c29efc8f922314f763d587bb2262340a9edca7b146227749ecc9f91ea14f466a58a70a53f1eec60d51ff944a29c28d6cdcf1363136c4d8877323fd26c694f93d7027e4f1432489b10e96353467f93d118da44f23a5c7bd09b61d2c60d912511d223bc6068c071bbe392c7b692c7175220ac41d8839251a0c6402185748e97192409f875d235a0f7407b85f70e96060a8d6c7630ede231c469850717262e5470d8df91282201447786e11bb926c6324813f090e0f846ab8d37136244f407b82fd21da22141a08cff02ae46b47c753d791ea4f564a084db1be94f466a68c550c7618f42a892071bd1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2740238d9b0df6009c673802311ce1924141861f92820a1662181699c964aea02ac62d013a011c6cd86fb0046239c0db805508e205a44a04055804e011c02a862d013a366c37d8ce70046239c32482839a6e069c4a04231804620bc4988398834f310c6208e4b1bf2404c2858807226211d43ba839880ab011c14182850c5a02746cd86fb19ce008c09e823111ce1924078913d01ca03dc0bb810700ae01540ed81dd15a610144da8681034e20cc4ba8631073224c41e7908f0c3d18c623a8c2e8c5b011c67045fd87620ebc1739260808f011c2fe809d0046239c316892d25ee212c8d6462d89ae008c47393208bfb027401180470df2239c3c49000808f011c47393d5004514fe34b824a875b084c39a824885d704fc1ee8182826b235c8504047804e239c3249131125a20d41508cd1008e3ef45c78b91172633ec6f5827d1c3604d4175875b03050bae04e80231276235c46183e708e22afc18e81f905ce1bd43748aa31a420f549ba9330826b239c011916501ed011e66882a1125a135c01187df124244c4118802711ce0274324879314fe208c2fe86df250211d45c68b91172638dc6f58a6f1c3647944e489c71276254c5178a3913f2011c175913d01ca03dc0bb8037118e4ef41b48407082e04d4706852d0be104d605a88350046166444c834105c20eac1d681351a1e263c69042eb906a239c2fb8f810b6218a434e852f0d02003c367803700b60b841d583b1114a025454c8d0f184a3484472898f1eea04d2023c6492252059c318402797060bac324802700be011c3a8805d08e2008c0268037001a239c29f862d136a20cc41a8c3309ae14245c68b91172638dc6f5827d1c3624ec0ba8023063e0abc4738c6d02f62eba636c4d719a247942f588c7023e4b2a619c8e7125a136c2848b8d17222e4c6ec8deb04fa386c5298a5108be0c7449d885b11421df617c8aaf105518b632487510c59097e89c802309b614240c28b8f171a2e445c9818719f640147718dd91bd609f470d912d0342294c52881f7063a24ec12f885b1142235c1248b850e6a2fcc3be453f8c921d4429f862d8c5a14c43c681750bed14fe013805d013a1ba437a86ff0dbe0bac324805f008e1d44238804d0092239c4da8c33106620d40ba84db0a122e345c88dd904fa294c528831d10b63d0c8a742eb8c92009c02f80470ea20174238809d009a01243d589b5170614fc36f86ff0dea1ba40bd8cd1186605d41754c339ac62a0c3fc8d7485d720cc41a88e700461f0c49884db07aa14245c68b911726376413e8e1b063a0c7c49d82af229e4d6c46b8aa32696216c1758407267d2e0e3a88ce08a7f1924013804d008e1eac4da8833106a017c3a8805d08e2008c00688e702f605d4668853f257606145c78b8d17222e4c0c5818719f638dc6f5827d14de386c7d381f7063e24ec131826d11ae231c1b885eb229e09244968731214914fe4198835170624b43e187c909b614245c88deb04fa07e471591e5063e062c29f4b83975e135c157904e957f0c7418f82e7081e00649aa4a2394461f32425c6fb20011d46011809d11ce009c02e86fb00be00dc0068471200225041828c431876310414c8da11bf207dc0fc91552602201c361826f086e1a543988f76804f44f43248cc90ea2009c2d88d9d0eba027437d802311ce3bc23a8d13d0c92332401385b11b3a158c2388023001e009400885af106620d42cc913d11ce02743ae87f90f261e54357850b171e2e345c88b931bb209f470d831f1276235c0bd8ce11036205c5968baf125a4d2c12c84db080e108420b82c71132277459789851c86294c37a818b0ea1009e4258027054202740118649227a17dc3ae88e7157e35547064abf8046239c4a08c3b1b4214dc92a8574804f212c324913d0bee239c013809d0df6008c3ae8649128230ec6208da11bf215e43fe85370f563832013c649013a44f42fb878d227a009c8d185f49097192489e910e804f009c2fa475b8c6244a22c8c047009a3832118c2310b221d6c6218e4b0a0e136c6cd475b91ce2cf22c8c8e7125a008c98f8fc6873325b411442318b2208c433e8649013a16b4078867f0ff22afa118c59101e203dc2d6867d0cfe239c04e86490df6069c619823107322e0c49242318b5a192433e925911ce19fc07b809d00461bec07a81a7226217c44258ad301ea03dc07889f70eb628dc118810706d130ce473867f0b2203dc04e86fb01e2069c2d6867d0c9230cc1cc8b8322610e6601188e71262069c41783989867008c47392f720012e0e42385f095a71dd446b91068b231924011867f0b5a17dc3fc875d11ce16446cd8a9791ce306c3c4c94125ee18be8b78c428b23027401186fb1de1069e011875d03fa201c0d1c8d71de902ce7f0874d0a4a148c0078833117202ca0c2c471257605be6f681f882d307dc14c8c4281b322bc4f940bd92c61f8204ec6490b2202746198dcd225242fa04ec09d110e220c4248847105e16440d1864900461bf406c80f7198217d405e875d0b5a16c40078a65006a1a9434085510b2e32cc364863f027e46445ca8df910021ef40b7879f0362100425d8cb881b302744248847105e164432481a7170617d42d685b114ca02f400780350d4a1a042a88cb30c9202744238591034e2e0c2fa85ad109216c453280bd001e00d435286810aa2) (ReplayFast.packedGroup 6 0x23dc253903283c7008c26d893b14a2129c46983ad225643b2023c02309b614245c88a6f105e2214423884520961bfc4e388f7008e261c3c9805523a214dc40741578046060403d8cd105423384013809d0c920b6c0f1828302ae20bc4428847108a111c89e8177228e016417e88130c7e40ec47b80470bd218b2223c09d0c92008c69b8f8111ee011c3c941e385b616920abc0270c920b6c0ab863b0046060403d8ce109b60a0c2838b8f200a027464e81e300b223dc1f08d371f460d0405a927682af01ec16d84470c920a0c0c082a119c2009c01185af0b6220cc007815707c223dc0f14303804e1924381863d0c7e403c00741e3888e008c0c0807b19c2136c32482db0506141c5c68dd90542009c04e81a70f261b3c89e817702ae20cc2d784a70c7a14cc3d588150d4e4f0c52841578ac24eec181863f00b6055c3ec83ff03c51b3e3c990e71f0237a42d685b10a6614b4353863f0c5b205449a444780f6192416d8027013a00240788c9d0b5a16bc87288330fb2157431f42db80f633840c084db004619240859129027e059c03f817111ee0b6c1658033034e1e4c7c042db86820b84169c3b11c6e3c120c0c07b19a20a8467080270c921f7c367862d030244a409f813902ce05c416d82d30c6e16b42d78447114a20b48a3830f08a6114436e90e4914b1f7c367802710664eec01993c90ff21e4c40d8bfc888f16b43ef86df102e207c38a847525fe2e4453789c9138e254c4c28ad11a062ffc25488a509f10b4e0c08167027244a404e86490c56414455282db030205c40b3813f225201ec3ef86cf0c5a33840138649088e0b4c6db8fbc888f027432480230be635d40198a8327760b7a16dc07b19c2060409f84d702ce04e48948cd10fbe1b3c31682a1004e027432484570a022e3c5c88dd114de06c416981e108ae1f7c2fb8de90b5a18ac41990e5134e363c36e86ff1392207c651895312e9078622381e085a71f7c011875d0ff21e4c40d88d717fa286c41989df0b5e0b6c31b41b18a5e0b4c01a841903621e347c0418180f61f7c66886cf0c5a008c1508ce1004e027432490770c7a16b42d78181016a44f40bb85e9006e158402c865d10663ef45c78b9119f640146e88deb14de451c22b8885108a1bfc4e391e5130a25d446b8d9f166e478c4c68b0892eb29fc51c8db315a122967848a38830301ec3ef87030c92009c31e85af20ee16b429686cf013a060c45288630ad21b5c0c0879310362822452c64900f61f7c36781830e06009c31e85af20ee16b4296855f0ff20602381c0270c9204cc7e546cf804e192403f8fcb0ac518b61f380f700f61f7c1508ce1004e02743248d370506135c894813302720b2c367862d19de0e341ae8bae8c5b115c37f9281172229bc4e3898505960e3466e90211b6629e2100c0231286250441b9127173e448c2bd407b804e027432480230c5a080437d807b01ee0f9c38182a7114a34dc14184d7225204cc09c82cb231e1eac3db87b10d9e115c2848b9117262e545378e1b1bf2201c4ba89c9128620dc3478caf128125d623e8d731659229604e80270c9201fc2b185b10c7a18ec3d587eb0a6e20148648c070be63db428685728e07009c324918d1dfa16c42b1407b813a080437d862d004e192403d82a7027a008c4528703126f235c5af48a588ea4b94739850b0ede1d8c5c88a2b14de1af44e34703845229ec4b8871d253a24da03dc7030046339c26b807b07391d466f490ec80f7027431682010e06339c26b88a50ea203d401186fb004e19241188c93184217dc6f4850d0b5a14b431f912902e214bc01988332776115c03d48a580461bec3d587e50fd63ea43408475279e1e2646b875b8e3a08a23a8c0f5004e19243a84703840218b401386490e060a9c07a8d370ea330842b1470387c2009c324918d0fe213dc2d88c3f0ac644f469b42018c5a008c013809d0c92355c6cd8dcf04021a7469b813f07c244f489d82fd099235b428b8481084e32545348a63249e235c518469d9f7a2e4c5ca8e1b1bf23a449d4880710061bb43d893948403366c6ab862d013a009c32480f705d60f9c14184d7225204cc09c82cb0d3a463c3d586cf08ae0804284923500691b3e9dd8341061e0e34229844b204229e234ec2cb0dbe1be424393bb068243b418785af08a217d4018820a8c5b008c04e86490c5a355c6cd87bd0d9e03dc17588f70d3a126a367cd9b0f7a373c24d8fdd0d3b1be4800462d804e1924011862d0d3a18f431f85b10ac60a0c2c08d3707c2145c02c913c8b0323dc2c0469d813a1bec011813d1a7e04fa316c09d0df6008c3d5862d194a04fa316c7ab013a009c32480230b4a18b469b83e1227a0bf47c780f5054e0a2a316c6fb1949169604e80270c9246ca013c85f004d126e8d68d9a88df0884690428984422012141c0f7241108c60118c931f01069e46b8da680ab008c26c85071726386c49d88c711a62e145cd8b9114de36846f586ff08ea47944e491230aed011e01188d7127630e461b8c3b200a376453791e3008e008c46b8dd123da139c37f88b723c20f545ec8bb908de169414491ea808f084424d402791ce02740118027008e04f4673862d1b361bec02a828301e244f407b8177020e187c56989411886069c72589250a1611d4417823105fa086c02d83cf0c661c0c14642838c5a)) (q (ReplayFast.packedGroup 6 0x14ce26d87bd0a663ea437c86fb235914ce239847123590efe4b88228865b1fac66341e38fca19fc2d689f70c6e340c43585688107020c89480270c920cb400683bf060618f431f81e3106a20bc2d6855f0a5a1a0434185330a8207f47c04541804606c4023809d0c921dd48468807238e1b846cd938f17b231342a082eb11ae250c61c8c431ba2392c50f850b08ca25a22a0d127244514ce3248f810eba111c0fe43bf804606c4041809d0f560efc40293990df21bec24d852b8fd61f941b18228877f0cb400680230362020c0239129013a009c3248c0d180e392c70d8f6d1286250444f83bf0b5a16bc2a08f810a1a14cc34086a70a5620cc42885770af6169637d8d9a8aef008c3fa9377045246447b5927a8a6719ec3f5853311de20d42b2d2c71055150604e8023008e06c46038e1b1282250c3d5875d088e07f43f687eb09b623dc75084710e95111e0238023013a06c46038e1b12863034725864911ae471c6ce8d9b1f7a0baa1dfc63b0bea17dc368920d03f90cb6894809d004e192400785b10e0618ec3688569105a440a188c6fb015b49cc4024083804e19240418c21001d020e3248ce71b9e0274011804703621bec238830509ae009c89484c901060bac26d800d04be0f6405683030c7a18fc41785ad0a6e14b42bc82311b4230ec4a140ad80461eac3f587e5279e4bbc34080ad04621aa412d8de9211d097e1708059063a18fc64f8b48810705ec041804b1f1d078e89480270c921c0c0f141b1836233420f1c00f009a18fa0d8c2a10622192401381b103c60cb4011825f013a011c23892bb172237ac2a183bf0f1a1fe429887030c7a18fc2cc85af0abe1b5c2ae800f1066004441a8ce1088e282444c8a82888f11c495d8b9104fa0c7c157831d1726386c5c78dd126b6136c12c867917b22ce42a08d21034e0b9c16383dd080e4d2a1dfc09d008e11c4011832d25762e446f5854304fa0c7418f8b931c362e347718b8f19f60c44670844709b64d6c1df8d9f06660054045803b0b4d0efe1968023008e4aec5c98e1b013a111c9ad8ce108e22e446f5854314de09f45c68dd9171e37441888649004e06c40f1825f05b60efa2a1c6f5031607e21dfc023008e4d6c26d8471063a009c5ec83bf0f561504529843d10b644ba2a0c471063a0b8418f88f711de34844679085056a20fc1ee8a171f1e3e8c4b98357085613ea1dfc0270c921c0c31e83bf0c7d111e32480270362078c12f87df20ee1c0c31e83bf8b5e150a1d4c7df15060efa188cce1008e0274150823f88e24aec37481bd1bdd0716374831083630cb4011825f013a011c324810b027a44a409f80551f7a00445c78b8d172633ec8028dd11dc638dc70d833f088e23dc47983a90cee07140d88211041e08fc1488c77105627cc4678a1a836306c4785423f8422083c11f82911a1e20ac46781a10ac9071617281c50a822ad22b2cc7516a227cc9538a1712c22dba1d4c023027e1924023825f065a042c09e912900aa3ef45c78cfb171a38dc5c98e1b088e23dc771801107521da43bc8a2304f609e410787e105410ea6011813f0c92011c04e825f065a042c09e912900aa3ef45c78cfb171a38dc5c98e1b088e23cc47b833f172209f46f58dd100220ea4107856511ae233c9a44565841e084c1088a1f143647744af86f508e2426a1d4c13f00461924023825f065a042c09e912900aa3ef45c78cfb171a38dc5c98e1b088e23dc7718dd104f2376c1d48a1f14361a5c39d8a22875304f4011832d027e3ef45c78cfb049201546ed8b8d1dc6042c13c8649008e097c8948e371726386c22388f7067e374400888d7119e449c56b8beb01b61f34047873b07522b3450c841320fd111e011833f002224ec1d783b1119e0b9c5b2833b21ca3484107808f0d5e4dd4124433f91da4cca19dc5ad0f0217da196c0470046097c04e88992701097e04e8023008e009c05a80f1227a03dc8948175054205dc23881e104be1bfc95d9139030a2e3c5c8818b030e40146f5827d1b4229bc0d08aa921a214dc4b591db0aed097e0118027008e02d407b80f122520a840bb81e10f2611c4670864903c644f401b80e50e2a2a246ba882309b61eac29892bb0d061c745c78b8d172240147718dd904fa068418f831d05620acc170912d065a23dc96f82e7023e097c52886b513d50cb68198ca11f45078623888d725762e3c5c88b93200a09f470d8377063a24ec1a182e107363e8a0d8c6bf04f10606225845315a1055e417883105bd04ce50b873513e501ee0dc81f680ab04f426b813e808f009c04e8649004601ec67082a119a2060426d815708ae011c0859129026604fc09c816700fe05c40d888f703c214245c78b8d172237447718e3714de0ccc1d883af068601543158863106637a401184db11ee1e4c40c80230066069c1c6405580aa20cc2d78565101618da02ac02311ee004422b885110620cb42b28f810b5a00cc5d790e5068e1abc43c84a100a90cb63ae87f90f26205c40586dd1e7a268c16dc6ff23d5078e2d687d30c79011e0ab845700f633840c084db004633441508027013a192419d833f065a060c14180b501e203942848b8f171a2e4c67d90051bb2386c02383030f5614c43e9880b102a1a0c0f185e70d4e18ec296886305be33bc16d88f7034e27f451742db86c23e8a0f1c02303c6) (ReplayFast.packedGroup 6 0x27647889408063015c6e78d9b054205e44d8874712e225b438e89cb13aa22949ee8031013a225441992bf03661dcc60d88e711f206d63f28d02836703dc32d8cec813b1cbc42f88771a0629c43f284c91ada23e41698941183637ec80082e318861dbc37082ff197e1fb2018c2a11b9e366c0bc805713621d1c4b689cb0e3a25c44ea88a527ba1a040188405096a027442f8d0314e23bfc25281b501de00bc1c8409d896a25c44b6871d112a20cc51a92bf06ba1e8c07b809d0aee06ca018c0571b9e366c150817913621d1c38e868112da272c4b889d5114a4f740ec820b036a002c07780310fce225441992bf013a1dcc60d88e727bd027604e865b11f21aa23f3c83110ca217c22a911909e6170447c8c1b0eba1f9a452c9f513ee27e46a688330d021014984886303b2358c53584548e8f08a43b9874713ea27dc4fc8d4d0e2e27744308ce51342225434084051092069425d84288e8f21e44ee86df0e2e201c6038e1b145e25043a3889991ce340a43cc229134201b451741798542366c02b8dd7101e1eec0bc45bd9b7627d476d822b128e008c6e292bf1ada23042d28cb101561d242de41798542015c6cd8dd707d6373c01187731006303472588191b76251c43c8dc511322d2c6af81ab196205e422584fb080212748dc41799b8a35b445281790719229620e81791f1922666e284c902e632c243cc0230ee645c44014819845634ac6dd901314cd203e1f58655230d1fb626b812b04f51e2646a80268ef321144ee452794f6149a3a5c7750ee612d425d8a7b04524a742028a25257a4e5a354d1fd1835169e1258247011a0892187d0430719015e6a984871aae0f9c3a5830f0ef203dc07180f3001e366c150849b02ce05e43b987890d52451c1a082c9070e43b43e68a7b13ea28d451889cb0e3a4f743d185a718361d243a3805711ce23e431b47cd91aa18bc4a146a9801e02d424382e100b20b4c8768327124218ec2cc88bf1f920e2c25d86a88f13135c36f82448ef3366c6e782a10e96135c876889d1b620c3c6ab83e70a0e2e4c70d894111f2009c89481830ee62e4c5ca8e1b1bf225044a18d0b10063a8c47988d10dda1ec46ee42d389ae04ac47c82d2861f1d2c2438d5707ce002416593bb06820c3c20183ff08a6112c3bc849b89360a823bcc3e7059643b40778dcf071a22e445e8a71165a130c53d474b8ef203bc165874a8ef30f9c6ab84870542126c3bc8d5f001e038c1ac87891ada32c46a582cd07191e266ab83e7090e0a8424d8779001e038c164874a8ef30bf48a383410ed30b249be474b87ce2f7a381c3e706820f3c1658d5e8d9f28d451c89fb06c51aa625a8387080a0c041a0464991a23e92316c8e711ea42247d1462b88960c9c1c5849d097610122d3cd5704160d0401781b48b4b2a1c517406d94623b6c0368404876b1ef447b83b525bd0c0e3c583028abf44c453d8ad114763dba2aec4c91bed155e7798d41221115068988ad11a0635bc4fa89f713f213e44198681089a1572223ca7b139a42a438b4303896e149a0e1c8d90ee6070a0d8c883226104f609281b905ca2ac2041c1890495011e158837a804f06c404180f5027a011c01180f701e244a489e809d004e1924299869d06061be4223863f00b205dc28b444780461eac3f587e50d021d6c46b93368607008c04e8047036204f4299808301ee0c0c23984470f561fac3f28dcb0f121a02223c1b1010603d409e80f70046192404e802701e244a4223850709921a7489e8177187d111e5c88b951b4237e42bc88050a6e1eac31f4303810603dc07a8023013a011c0d8813d0a6603c489480b50a162e3c5c88b93172a33ec8028a6f1c3637e42f281a112862504403880511ae231c3b787ab26060c0c4e3839883c711c495d823f278d04f604180f1225206c40238027013a192409e81e31b3504f60d885a50139020e04e81b1008e009c3248083027a366c37d81e383c60d9e402831182d230320f1c7ab0c7e14dc2bc81691769020e04e80230362011c29981e3088e020c1888367060a02b46e5900109ae215446188cf12190c4604183111b9d020e22381e30362008c041809d0dda1bec034850b17262e5470d8df9265a15046e7444783c606c402380830022002c04e846508e211642ab8775088e0c449c78ea30dda2f645b782111b69155e90b80468623078c0d8808300161dd4223880683c7008c04e8047036214cc0418009004e19242af831106ce155c23981e28aaf020c324809d004e06c40048023008e14cc2af85570a162e546fc88070eba47022abc3110f56192404e80270362020c0048023008e14cc2af800b176a36847258c050a12201c02a875d0c7a18fc7c08de90b5a14b21b3c1b10f6e1eac0118047013a009c3248471278e142402a826f0c7e07dc29b924d160d0c46324809d004e06c404180090046011c299855f1b964004402889f181a301c14c8ddf1eda0d9c23883110af607dc18e88390d8606e42ab4367813a008c0d88649004e020c00480470a66157c4028c0d1c962f9c0f1c023013a011c0d885330106002c00480270c9229ec114875b077e373c0f186810fd6339488c8d6f13ea27e45108a2506ce1a747c0857780660e422afc6df0df21bec53d875b07320efc0f186810fd6339488c8ad11ade27d44fc84f9106607642aec55d0db9))) (q (q (ReplayFast.packedGroup 6 0x3422470c0cb11aa2c2a46bc8e111ae008a5fdc75d0eea28d25dcc7f718852e1e5c3835497070b145998bb686731bf44038c071c3630346ef8477067225041d2831c8bbf4424124824b0426177a5afc5311257192c4114927924e325c49549999a06149c1b6c7e506c50dae1b5836d0bb921c61a284cb075d1d1e466859d0bb114563e3844b8f822f62082c4650a161454023402b820a1d1c67081050e8e38c4015880f07d619a4115844b19a2119c27387cb0256241c1fb8505171a2e447718f231bb237ac3f682790666294c0dc81bd041e185c29d8999225e314c37a91e5000d1d1e082880f089600ac3a38e3109ae1eec23391ca8e8f112c082880f0056339c233802307d61dcc3a38667045613643dc8ea08e8f1bec23381890ee6201c606829903f11aa63d688028c4b119c7d5444b806204166a9802b004636ec44e81048573132426c87f1235e385c568418193fe1f9a082c4650a162fb45c880c7017609f418e831f05722d92015c02b1aa5015e76f84048057015c0158e33080e36ec6e28a671a561944354810507a20b84232831d168e2e4c994410589921194767402b9c66101c01181051aa636ec4388e311b8a299c695866d0056112c1c69043030213246b68cf70435060600481808897008c7198a671a5619b46e280b50e8e112c00484ff03030f44658830d029a18940c084db19ed13fe26484ea8897299c6e28e330046003c081814b00a235cc22581aa805737147c6838b0056410a084c0530ad5041602b8d5280170414005810889fb13f420184fe816702cc31e42ed80020bb25a8ce710f252d2e32193ae833f25c40cf4aef8f8a2bba59bce231b012c262328f9a8cbb191432e4ad794f647da569ca7b2269188e31190fc959b190c82d4aaf80a64d8a554ca7b273d25be26b896e954b19fc93547098cae1c2254bc58525a929ce5418dac94d72a0495c4a638c8a42da4fec65722b127ee64d802293d71ef49ee49e782364c524ecc0cd2449273e26b8eb293632a0c4ec49a391ee431a271c7c51fad021e271808692cb1ee483546cb8f721b2a2cac59520b1252e3dc8ff2916704745fd47cd823a22ca3d0c3db25451d6653d92be8e8f20c497a46a9823a252a2dec4db232512be1798eb8814f029c0114437925a482a20dc92d1bc90d7e3229110820f041c6734331984e008a18dc0af083500be017917e861f21341984069895e1d6202bc80f00460f740188dbb1c62227453393bf0df611c402b8407237201a45838c071c564b04403406987ee1bec5a38f6d215615ec2bc8f850a1e14ec907882b0ebe2abc40382f9181a0c6c14c840f03f1015e1ee880f1b76299c9df803108e238c437d8023113a015c0348771100e303460382991eda07e485585790d2e14ec7b34069804638c46dd889d0b7a1ee440280ad180e14ec7b690ab0f42259202bc0311c6236ec53393bf0df6008c40783dd08e2015c2de87b9100a02b4606853d0a720a6472581f719ea141202bc6fb0ee2201c6018c0d180e374414c8e4b1eda287c50c81f70a0a15e424984370a7643da018c03102f60fac6ce80e300d2015c354835f061d1aa6102835f86be36ea316c21b040b08141c7449b91ce23e420ec35919610b4e4a1894111aa23e4013420791f23f4a102c41d07190766170817d91ee18b20bdc03102fa01766e7803100ae08146ce82a11b3601fc24d817b00ba0d6410386a90f12076462080271bf24f849cc420794f61d1c4b689711a9635b465841d98d52076202ec2a11b36015c02e87cd0d520b4a02ec057006201dc1508d9b09ae3674103849b00fe0814071805d00d229ec3a3871d12da25c48a88975237a1eac3dd8541226233944ce85690c7d25d63b991fc92bf428c284493585ca4cea40cc33f265a25044798aa2840b0814018c0311b35082626c8ea080630a8410489350f76206401183eb00623d446e781730ee6257c2648cf109ae3da24afc4571d41251e26d8ea09033082449a802305420fac02b822b1b361ee46eb8dcf0ee6200c6068e4b103124d602b880f1b3622566eb8a8c84130824150475389b615de47a93b288ff37cc4a14209806215dc44a80e301e63d4425a847f08ae366c104849b14f627e449a89f914f612d426484d7128e0d5c2588753046522562bb80311b9e22546cd49479f42371c4e7806d1af51c9e26c8726912b3d4425a847f08ae26c453d89f9112a24d62848b951bf224d44b68a72926b29ec51a8a310eba273c9ee8802912b135c1ee906e90cb231488a45778aee373a3f3c4d70a1115de018805708ae1dd42858b8f1726374470d81790f12366a1aecaa318e505e64619183127d00c602b8dcf1b360a840bc89b1006229ec3ba87e706ba1e246218c411c9637e4283850b271e201c9cc84cd09a6119434485768f1307643c489428fcf373c6cd81790542015c4d880310d5229ea3d1cec305d51aa646187751c8a250c61c8c43188237447258df9143e286c283850b271e4e6434489e709a611942bbc7b712a100c615081791b9e366c02b89b100621dd435488c312862a5c61c8c43188237447258df91436141c9cc89df099215da354c77503b2009c46a89431872310c6208dd11c9637e450d85071f7a4e644ef84c9125a15de3d58cf886bb1dd40d988d505a7009c0ecc7bb273230346038e4b1c36397a0d9cdd3143d) (ReplayFast.packedGroup 6 0x165c6d88e311106353429a84710cf619f435086a70b8609fc1428943128223544738a2f117618ea13fc7ab0c9e09fc4a1894111aa239c53d863b11ee1fd445f83dd051632c213fcc431882392c6fc850910061dc43b98a7b01e6136417542098df61bf471886fb1f4e3b0c1048fc7188508264a182d10dfa1bec7d38db11d86193c31082eb04fe1364264847115ce082446a8fd684ff2b9c13f82d10dfa1bec7d38db11d86193c31082eb201e339c05f80d108e214245c88b9304fa386c4328fe127662d94479882b16724cba807c47105a2135c3f38ea117261ec470d8e911fc323444a1462195ce1bec37e8db108e2193c6e691290c4208247f0858b0c7d3f8637e86fb1b6218847f088e71fe711c49d94fe189b206c2104c7ab1d42082426b87f08c431bec6e6912914ca2b9c7d386fd1b62193c16886f107ba0d6495d8b93172a386c6fc88030f563024473892d124a24fc9ab8221106a1882604ccb11f4618fc43792f297af3b0c6b04ae78df63e9c76186fd1b620b443b88773097e2b9c5eb8a651ac211c44a18c431bbe392c30f92b50a112f5e5738fa705a21dc43b984bf0df63b0c37e8db108e2193c17589431886392c28487e7201e13643f84ae785a21d7c6fd8fa70ee21dcc25f86fb1d861bf46d884710c9e234457382eb224e4ecc26b84d90fe23f82573c2d10ebe37ec46288d11a423e9c3b88773097e1bec76186fd1b62299480a8d6084ff1bec7d386fd1b6211c41688ae7118a234446a8ff3181229945eb8dfb1a42405466b82af063e09fc95d501588e23a4480a8ffa97af1eac37e86fb1f4e36c43d787b10e7a29ec8108bd7097e4aec6f3824898132b9c16888d111aa3fcc37d8fa71d861bf46d8864f05d6302425f92bb171e2e4c67d8e1b04921cf47484c099f4e3b0c37d864f05d61eac37e8db108e2403c5c98e1b1d221ebc3d88c09204325c44b6929d0abd403e2848fe1899213647f04ff38df63e9c7618803181a3f1e7258fc69fc330244b6855e9faf220c2af4d6187ba3582573ce1f0df63e9c76186fd1b6211c432782d10de21b943d58ae70bb2166439c8fd71b9a44a431e88e70c3d3f5e32782eb1286310c72587e70a1213645154fcb8f1629ec6b54fc78c9e4aec28383e700f201540c14fc3a57636c2692c45b1a493e9e75690091f2e0b427d2c0d322d93e6e26d8ce69f2f23647bace7525753dae26c88f70f4b2f9428442d18dfa1bec16887a50aaa009c6d884711ed6417c4464efd8aa23bf27b5c551004e11c482f8efc9ed3009c0119131220224923d2cf6905a2009c37d86430dfa36c44418d4d08e225bc2d7905f124a3e5c31d814b111a1e940074f698df6190c37e8db11106353423885af1ed21eac92c92ef21dd3da62d78023136a18dc0a688e7276a44c27b3d2591c190b4637d8f670a4a148c01180270c861bf46d88d4d0afe11c42d78f691c6a1d7416887ab136a15b44a7896f12493da692480269ecf008c01386fb0c861bf436f8db11a9a1c6423885af0bea17c405a8ed10eba095c74f855514920b4238cc6431106353489885af0bea3b442ca87189e17077436e4f059106352a77fccf915521e643f941a383464e62720c7731c813bf68648e349a7f23d469f4d41819a350277cc9a119ca272c1814ec791ea1ee460d4eb9812216a2168cf371836042c1684eb391e223ac6904e919bf64e4a739c0c302c5138627093989ce31eb43b088029cbf497c0b04e498f72244a6f6d0b324f21772235c46b063e37b418e4dfd81a603046874dfb8de21b945ec4d1f91f2187a649cbcb1c36185449f8599192617da5e6cbcd1881137626e8d1e88d711ac8584def8b361f0430a4ded856a41fa6f2cdd11a72401446b877b01aa0ddc2ec874716fe026c24b859b1b8327cc6d9cdb306a90ca63e3832897c726444e34bd3919e24e24adc6ef0ed61ff228cc9f118e22f8c35c8b7512b614645e94db586a636ce5a98c769b5b23e48004d8f8f764002619ca330b2d1ade45d86368a370d2447683ae89cb0e6411489a11a9647fa270c2f31fc90ac69c88803100e1ec487d423d8aa21554619401f8f7a0bcc56e8a1326ae1ae45c28d2115462d345cd82b1021a36041598163247a2b8c5708e53200a3b8c60391250ee61d8c3b783d50dc21adc28d801f047a09dc1b984e106a90ac69ab8add14261ae45a68aa30f7a0bcc0af8ae315c2394c8028ee3180e449468687630ede0f5435b827b04ea1384272820f06aa0ac47544d81822604346874d7b93ba27d443c46398c8618e26b7c75d192639126b1d0830bed21a63218f9701be003c0a588689aab2dd476340a99f1e02a41e845f38a4217ca36dc8f50db612ba6a0c8d9185134fe3dc93249a17331c4a04d09822a396267bc6ed07a9331e00382911a1e2b6c415912711e204b2651c77519be39148488c0d180e233c46180b70186246470d8f6d18f225046518578997323e408e8ac099671aec1ea4ca5803a15ea651c8551db1328605b92ce993f33ec69c8dd1049617748f08a1f0826415a488d0cd1221327635d8a2a99373c9c78c473f8f5e1cfc5284c7d915a27c23f4c9a10fd2371a636cbb9127d30ce768911e984f1dcc46c8ef8984b1dec46a85d90b3e3a5483c8ea885630ac41b94c21823a23e45b844a7894e08e25ffc6e30dde2f625fec8d90ee6387a585c59b0b3e)) (q (ReplayFast.packedGroup 6 0x3ab446a81b29d5b11942348d529c77053448f8c1897e70dec82a815e97474ec4283850b099e2ba62348f2695cf14f42ba4ad38dea2ba254ecda104fa2e8c18c487781a62a7242cccfb1a7209242ea874104491bf65288853149d1bee22c85088de3042c0af813e8dcb392c26d9280882f1ebc972422d913a324447490008007000c5738ead082e1ee447a8941183630dc37e86f104ae3c8c08b873500063ab420b88f50f7221dc37d86e517e61ccc26a860f15a6153442c8941045a292a569cad317512dc6088861501222dc25f9c5091d422e3439a8e3a95a72b9c00186fd022e044408d8ead082e23d443b86e516060a440e6801303e21dfe7e98b068de32b9c00186fd022e044408d84170f7221dc56986f10dca19e4721829117e6393c0b180c3018e004c3bf88031d42303426a829925891bf60018ead082e23d45608ae6882f3f0c37e8ad314f62b9c75680030df61b7c6a689f5197235c43ac8d7d1ada13dc4ee87ab082e046c79b875d0a4d3f0e37e8ad310ee2b9c7e189cb19aa08a27e1c6fd15a646ba6c3cce50992361c9e848778df61bf443b4f9789b23d22573cb631f861bf437d8ad31c622b9c6d88d4d0eb23e5c1144fc38dfa2b4c5738a7b0df62d8c1ee9009110635346a58f9b93ea371476d8d6d14e201441e8899d13420c325b1c6fd0df638c45b18db08fd34a7453d89f71f421fa49914b639a3e000a1c8c0f70162339c3a5839095cf2b9c011800311ea2d8a573c0030f722b9c40187730df61bf471888f51f364c8251ec8f514793e9e06391b695a72b4c7564f9f91d64cca7b2c46708b63c9a797c8f9075d37ee7b290dd1e4d2b4e37d86fd1fde2b4c3b08dfb00061bec37e8db125762e4c70d932d1e5d3dd676f8d7295a7000c37d86fd15a61eec5b688029ecb116c9434b6d96da3032569c0031eca23e4569894100061bc43728c431882392c6fc850b0a0e39c4233845b092625427b2cad300061bc43728f0d171e2e4c5ca8dd11c3637e44a181791ce2233c6fd8f2f813a3482786c50b0a0e119c22d849312e63b9e5b48b8909d107ae12381eb04e93aae6b68e2895a71bec37e8ad31b6211c460e932c9d23233c70e4b6d9c963f0a569cad311862db4573cae71819374e04e882a96db000c7388dfb1a4223c45b1c94118862b9e72586fb0dfa3f0a56ccad901b63d2c1484ad39ba6286a526c3db140f48e42d042d185962db2004c8f111d62a8a001c2d11d5a000c46a89430dca1bc452683d5140e0b4400187710012310c62089191bf2200c5158163018e47d2526c2d100061dc475688d5149a1cec70f4a4d85a2000c3b88ead11aa36ac7738c38940f0b440018ead11aa1bc4503861b044238744894a0791aa39d2001c6fd0df6000c6d847fb9f9a20ca353c9f11499186e69285071fb6142a2d0c3db1d563d92142c3db19862492001c5a11d5a0b4400188c511d20a1449f40038b421b94378800307aa3ab4168828526ae3f8455145a180063ab437e86fb05a236c44418d4d0d4e0a147f08e9113ea2b6c3fd43159ada157a001c6fd0df616845cb8fa705a21d7c0048ead00061bf437d87af15a6200c1e98f37181a039c25f810b1bbe35347c6831507b613242388ea0862b371467f8f8d07b20e441ed82e1055e11c418a45a1940e168475686fd05a22b4c53d8a310c364022569c75f0f5e2d8a503cfa70b420b4437e8a0714f628bc5188edb00da186c6b689a115a5281e37e86fb10ee0b443af87af25d9274e1ff830d1f9921de2388db08b43168437e86fb10ed168637e896d05a21d7c419889d13a627d450387af1006303448c8ddf00123ab437d86fd0b4236c24e9c6fd12da20cc44e872f0e3a1a04168875f00123ab437d8adb0f5e200c60689191bbe36c44e985a188e2229c2d04adba26229ec88c49ef82c6031c72f48a98a121f9c26484d915ad06a60d480348ff7186c00484711d5a3e9c37e86fb05a235346e2828512860e44157831f04fa25043fd8f9e914f0584432c03b06391fee46a8391055e0c7c5a48ab91bf2058c06585d10f16200c3678a4914f51a9e00486fb0dfa36c4350c0b52561190607380a51e1a0f4a310c3591f4632c419284c9247e0e3230dc0091f4e0b44958861b019612fa30dc2d11d5a23547ba427f828a3e8a006c7ab0f7a27ba001c6fb0dfa38c437d86fd000636c2003c9251f45000e00480370dfa1bec16886f10dca11c41428fe1000e000c13f8c0d001a200c3b8875f14f637ec09cd3571a4100367f0894311aa29ec9ab846e8007155401b800d113a2314432893f0296239c45488e9114e29ec3b88d3310061eac32085bf0e5e19e40018bc71c9604e42844003800617640638290800f1bf437d8037000e3fbc2d0c0090dfa0b441e982851fc211c47d3827f181a200c3ae87710ebe12fc6fd8d6b1a4221449ab8f2f106509fe7f089191bbe058c68c85c301763b62003c2d10df6002401b82851fc211c437886e50ff64aec5c78b91172634e413e8e530006170c0b08d191d2a001c14883d515b620ac3d888650259000e7f080030176058c572827d0b8609fc46285a10bb1170e18e828b90ae250213fcaa3170a0f545cd87390c350826479894082733f8448c8ddf02c2058c68c808b04e2001c1488adb025a3fec432882a80133e9c36f86fd0df60b4432782090012003403085550272) (ReplayFast.packedGroup 6 0x1dd467d84790922091a23cc77519f637441258247011a2c3a21acfbd0a160a5c3ba8435081a102c23c8dd107f6287c46b803088f31dd40118c031872201c40186ed0dc24de439d873d143234d412344358046142c2f690131f7a141c26882970eea2dbc7548beb103230e46218c41123237e440388030cb21b8401387d107f60bb40b143fb99f637447b843c78eea3a9c72c42ed8eea030c05b80cb0cea0bb40018807181a24646038e1b1eda392c95d83c708ea30b2176c3fb0cea032c01180b70192030c3ba83c70816035c0cb8e9711222bcc57b81cf166a313c5c08daf190a32046ef8e4b1c36141c216847905da250a1e3c18d05e61dd417a828b078e3a821fdc7750e76200c6068e4b24fe1dd439d8803181a392c4f4867501860fec00189e9031a30347258c0319f619d433b82f30eea141c2858f0d085a342455b43fba386141c216850a878f19d43ba87af0e763934065802305e6030c3ba80030a0e2e3c5c98dd11c36286450d8179106e104c0cb8aed15ee2e146278daf137a2504479885709ee1ae2145c7750a162e546fc880710061ac40018b931c36394c5c78dd119f613241e3824704921a2c06180cb004605e41fd87af0e76286450d88370826065c8e18aed09962e1414586b887f72dd4790908b18e20fe450c8a4313e50f1e35882690e7a12441fd818d016e0f1c2d38e2714862c4450c896316e90fee0af809316450bd63ba850b172a37e440388030d622e4c70d8e53171e374467d83f707f60bd426484d109aa10d435c873d02c60f1e065818d0046169c0bc8b11162e2dd463b8689078d1ae63ba850b172a37e440388030d621eac0018b931c362e4413e8b8f1ba233ec12382490d1602d406180cb0192065c790802315e62bdc3d6873b166a313c4968ef91b5e22448468cf90c86284418b88bb04710bd61fd83f70eea142c5ca8df9100e200c35880031726386c7298b8f1ba233ec5c686b9048e092434580c3019602dc0cb8f2100463a5c5798af70e7605e46278a19143636bc41b89b915460bd4565803902c11ae65c98e530d7202dc049815e8d731dd45ca8df910061cf440386b1171e374467d822516222c5c5ba8c770d161a241258a1f1432032c45089f30046233c35c4f718eea092c0658023048e3dc41fd842d0a0e2e4c5ca8e1b1bf205e466f88030d621cf42d38b11162e2dd463b8689143e286446789f30d73415435c4f718eea092c0658023048e02dc10c83f9206a10347b888c3119e286455187430b4e2c5c63b89f311de41545218c1aa0ab008c477932084331dd45878491043212642838a19172a37e466f8803137a1a243588e43188a36ba587cb0f1ee2389c5c4873d0e86200c50d8e91181a301c4618aa31c96386c4a093570a0e23cc2744ea78eea201c6018c0d180e33ec6e88e4b1c36092c12380c305e6032c05b80230a0e05e42858491085a2c3c5c48f7124be3a9c274935717463a444154f7196263dc47544ea7848e092c17980b7092210b45878b890196008c0bc84e91d4e3c9c99693589d4f092c05b80c905e6030c085840708ca103460c8885143224944f181171d4e169a587cb0f16d23dc6112840d0e86286277cd32d058d3a3629583990abd2d8e46888d9058d103e20780191ee11a567a786951d1928a626b8e0491830b9418e48a585e605623bcca7f13ea24ac681844f13661c7a2aec47116c60c12214c6bb0af10db689388ed1b02043c08a8cc684134cb4104882b11da25020d2c47308e2115c53d836d13ee27e438b877912da21244238ce513421a0420281a50d5a28a4214436d88e629ec22b911906da26744d0855d12da1c744b888330d0210143f285b919f21294460455d88e6115c1b689a114f644641148303133222942ae8cf89257362c495499994f621e46c58a2e914b29ec3f887df038621e21b6ca7b223227741b68d028e2f27d4419886114f627743bc871d12e22292388ca7b2232149e77c878b1331111e38887170f161f944fb84470a4d414636f8805181a392c95d88f911ea1b7c4028c071eda303448c8dcb113e239c38b872f0af215ec305883902c2483c018850f11ae08a41df8a7b13ee27346b68a70a09f2e445c98b951b42386c6fc85791282181c4024cb391ae30a44a18e451b9602e46218c3b0eda24646d08c790af248c4659504b88e24aec8258677278d412e238818525762e446f5827d1b4207dc1f7857b0af2006434a851f0d864912821c27304ee049c3e38d6893ab275486a50158ef6141c46a926e9b47235c06a877b19f640146e8824b04920dec5bf8a1f0e861a5c93a8da31d75403e24a80971c4d3f6e01180cd0ee206cc0b188d715c6394c8028dd11726301c7798a1f1436141c40388030d121cec21686b112a13abe00187710366116c4038c0d1232392c2f68ea902c6031c92f8e589d5b3abc756845d03663f6c7be8c0d1232392c2f68fd29fb71be40bf4ead8ee206cc7568c0d100e200c3588d5308b23f6c26584d71e4e3f4c5718cfb051e032c52d82490d16402639e86789fb73f6c2f68b931ca620747f7d07b051d3f6e6a98459036639e47e94ead8366246472585ed1d5a3f4e4f78ea89f8f232c7d381629d5b11646a941b38366119c75682a096cf23dc1f08b669d5b3ab4233829d11aa102c3bd80cb14b634d481a4fc388ce0a5c0d9c40d0ee2)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c3ba83fb1232392c0b08f4b0a0e142c48c81630186116423282ed0126124455643fb981a310c32c828b813a3e7c9968d208433008c10c828f0eea337c72c8e45181a301c46188cf1232386c7b68c7902c6250405b80c3198d08660118219186a0a3a10cc023051e1dd410c850b17da0bd45c88ba1016e030c145827d052221947344219851e1dd437686e107f6008c22c846504322ed46068c43190a4e644a0932d02f228ac39d8daf188a31346258b85173e2cd442b88550aea218428f801715ca058a10cc77512322c8472582ed02c2058c2838093031a08640468e2090c309f46d0932f063200742ba42ed8eea24645908163048e030c1768f2087f7008c54983fb051e0f1c66f8c0d1232392c0b180d70a150fee01186e10dda0fec46b894318723bb462143fb804621844a9828f0eea0fec28582f505162e3c9d98ea11ba228fc50c43fb8dc21dd41fd88cf15b12186370802310c20a3c3ba850b17da0bd456c8b91174202dc061828b119e09f459c8291265e00ec73448618dbe008c549845713ba47344308833106a0a3c1fdc6ed0dc2119422c897315261dd456c88c318be250412b8c3901ae0fea62fc8ef137220ac62592c71b6e36ba580cc6718ca10946fc891a958b47644b54a738a762a8a425c84b12822b0412b8c3b188204540878da11bf215ec2bc8807002e1aec1488d82941f35dc6bc89f91b25260e0628d80909b02dc12548198c8a1f7c4968a7310451e3655c8c412659109648c829924a50cde6068c0712323db40b0816318f215ec08692a485b30b8c62f42d591ae32cc3b08e4480671e4c3c680bd05aa1e543ae80231602009c150803309b61f2c04083cb11ea2e3c5c68b91172637446ec8e1b102e206c52889e51a4e2614157893b119e283c16c84751e0e3cac4c5818b15462b1475442d9855e277422b9017066d0b56212884d130500ce3c987f9017a2c0415087810fb6206c019884910361fe43ed87930eba008c6a58e250992141c5c78dd11436277c68183cd19c900ce46b83dd0066060c7ff82cd1a962062019c0271abe0b6416a80331a9635b42fa8cf9117632f2786cc431285342617984750a162e3c5c98cfb1ca6462c5c04c8788ea142c5c78b931ba2386c50f91ed23c225541ea8bef937224ea56cc943185230e462180c319f637447258a1b143e47b495d92b313ca422c77485a6817b1e4c05e87950eba2fbc56c80c9052e3c343ca8bef190e2b6605e829717de1e4c05e87950f021fe43ae8ff3171e2e445c98cfb1ba209f46d08e531c360d3c56c900f07b64f4c1c68dc51a12008c0bc8163016e058499690349a131c4c0398d08a06b008c4a08cc718f21bfc876500f80462fbc3c980bd0f2a1d74238816302c205e499680b712820c7401d8cc697432e4c70d8b9104fa2e3c6e88179265a170c4154ad980463fcc5c78cfb069e2e4c70d8e531ba205e45d092b1265a02dc56c8dd297433fcc5c98e53172229bc6d083db071a37140b180b715b22e84876823908ea2fe437f8f4d1a8a147a7f9c50b257611d45efc3db17bd3dc63c987950eba032414b8c871e1b142c22d84671d4e2b8c0b14ea791ae33ec8028dd104920ddc50d8743201d321e0648ac697df338405ecb01017a321c5f782a125762e4c70d8ea69df325ec65e4ea780462b3c3c94bef8f26009c32f87810ff20f7466b82a1165a0e3495d8bef1b8a2e442e08da10bea14347a68e9794ca14946af8182990f008c01384db11ea3fcc150413591ea04d205ec0230f262c0401382a1017a158c66b88d7079a4b5c44cc80b1036008c3c987f90eba339444c928f21d922665c78b931ba2386c50d893f13be22621e6c4751ced0f2e04084db0f9623d46438b8c817b2c0432f83e105421e4c01387950eba060c0858d5f0022318446b8e97079a0f2c712808109b61f2c5c78b8d19f6374477182b7143e47b413d80bd2259389640d87930ff21d743cc8a7313be11d47124e9787c2008c1a084571ced31869568b2c96031e540c7c18f163a394c0c8c2f302c5063e3ca82f30f261fe4357875d221209241258d9f031e2f640c8826509d506460af8f7b1ca6134c5c9927f16dd063e3ca87930eba0bcc1248c611ba2008c6cf824b22121fe4357819103161a5c0c78a1f1432230c74b8b0113e6044c63883fd09a63dea74bc7951c9b0bcc6464d098c8a154438585970a462492630c2f315c62e3c283826502bd30b6496870a943b2efc50e4b818492092c6cf91d69677190c2fa85b111ce008c4a08c411bf2201c36f800301be442a591c6430bed2c7e32180271b6235342d785f50a4a15fc434863b2202253a587ca1326ae2cea55bc00302c605840f980b9007204b2521c94104ae310c61d80b91232368463c9230937323a44778aa28843190c630432f933a33942b441e5925a0f6c0f289b706b20cbc7d141e5925a3aac16483db006222848768dc5137232c427b82a9125a0f6c2438eab059243b46e28cb109ee22844dc93bb0682354c3ef8a830e46081476889d300620bcc1ff84bb0842107c7e489dd041616640f249b981ce258e25c8b2c91430bf45ed8fa290330f742b1835919ae0c947d146b991a23912358cb6917122c7c6418b6f19f6300c40388030d6213a47938b1d1c360822358c22114861a2450c408d8496091c04684910ceb1cf47134479885a) (ReplayFast.packedGroup 6 0xcea54eca9d000613642848fa91c0a2e445c987af0f6a37ac72981f715a6232c7bb433b829a0a1419d4a9d800613546928e9f1f5238145c88b930f5e1ed46f58e5303ee07e456981610072004c71e4a2da28e352a472cf4b25d248c2250c8ed11e620aa096c0030431022e4a082572002310c61d8c410f6a24646d08df918f205842bd88070116360c56f812c86770f6c99c8c1886331afc0f9403d9186226c4748ef48077008c01e8473067600ec0138a0f21a60a8495d83cd17222e4c6f5827d1b42386c22f831f063a250441d8f57063100ee19d803b007a11cc011926d0a16029c5c88b9304fa386c18f837112850e9660e8f5686770cec013803d08e6008c5078ce0867700f423980230676142c5c88b9304fa394c70d831d02c20e944a0433b804600f425092b10dfe3d6405a92bb079a20e4472904b029a0cf419d44a1807a11cc01184a1052e283e37c904f0a15128601e8473052e1be4936850b17222e4c5ca827d1b42394c6fc831f063a15e4250816091cb2e445c98da11ca6386c2aec57902c2182c4a0433b8c8a00ec3c98023007a0cec2fb8f811bd216c4286852d1e9a18fc6d088e7279512864028ca50d76022c250403b807a11cc011803b11ca157416984d71be51576472803b0aba197c01e8a0f01ee00cc15086ff12fa2f9a507c03d08e6008c46b8e7691cb00ec670855d8076009c01e86f90aba1eec3f7455d804600ec013855d1b35218626b88f927651e3608d88eb11e205843c6882a807700f401d80228dab266c4e0431990ae008c475877d1a42000429e8b9f269d00ee239926d17ce2e445c9827d1ca6386c18f831d02c2250c99685c3002a00ec045934684331ee447a900082f7304c472403d807a009c10c80230632135c47c93b308e205ec150869d1b9d0c6636a8319007a009c10c802327ae29ec1cc8229077e352c5128a2d05d235b45388cf90f32078c8d787f302f61d3c87146d5863200f410c86d51886392c43082a12352136c4ebc39904520efc17448618daa31046fc8319007a009c10c80230a661eec53d8399077e20146a58d6d0dbe000c77f8717a7b21c5a36ac319007a009c10c80231282239c47a8a7b0eb60e6411483bf05d235b477f8aa913f2388c340840515a21b544eb932a863300f410c80230632212e31782d2863300f4013821900460c6432f8cd1054211c411f92bb17222e4c6f5827d1c36150c1f785c312864cb47cf82af11ae2a8c66b80f707ba0f5405e838d0e5e17dc40ccdc50b811bee47a93208633078c3dd803111ae250c6e58c4318821b847258df90a16141c176938f08ca133464d42e99ada352c507403d84320ba4621920100790ba617482191232392c0b085070236132426d8e8c807b0ba410c8023128200f41cc8229077e35b4746811b02c239a472984d3099a2e4c603850b2652115c793831925764c3c38b8d78863329ec47381e30f76414438b9319235e29c201ec0231282250c44f84db191a23bc73480a7007a043456e8cda833f25c44fc8d6d033d0bb626986fa85d3086401182e924020bb41798c8d02c6095c61484eb25622fb455c88d71186233c26484cd08ca310418c8f270e462a0c6e9881885db008c10c920105da4ac495d8b91172609f47298e1b07de05844a18015021a044c46b80dc85db0a74011821910960bb44a0484b85d2310c62089191c9637e40b093290a0e09c426688052482200a176c02305d2250c99688d711860bb4266831908ca4ca45f68b91172609f4729831f0b86058400a8d811a410c667548f27166a2a8c42b885510c22b946028161271e09c478c86e101590bb601189431186235c99682e91cd2141c275810d02262e4406e827d002a005c18c8a9d0ef90ba626984590a123a7c5c88b9304fa394c70d831f063a05844a1932d0b860054174810d268d08661768027043211c401192bb172236847c893c719c11576001904f25750e8e23880030aba212c1d383a315750bb610c847100464ac495d8b91172609f47298e1b07de0c740b089411286170c00a803b0116227c41d8ed88433366c10c82ed12bf008c65c8581114f0efc94e8e8c85db08641478297147e008c17688a7128630a46218c3b188202dc48c8e4b1b4237e44af8c5e947f29ec3ad8399045213dc56b89a51a96289467c48a780462ab44538c5f016e13ac12b8bed09aa133c52484651741229e01188a71282310c61d8c411232392c6d08df912bf31e496392b30dda088498c48a78046229c4af88e911de28fc267803c914f11949948b91172609f472988a6947f3aa47938b6f147e26e201ec0011cd2141c01d803d172209f46d083190aea15e442086871e59257e26a845905d2257a62fcad918be250412b8c4301863efa62fc4cf09aa29245d0846526522fb45ca80c31bf20a4498c4ba191de3aa47938ba5251a26e256cce6909d604b4061890a95af29ec3ad8399045213dc4d28d4b19f2288456b4aad89ee3a3251fc839107628fc2bd8bb51232377c0b0803b063128fe37086ed2296088498c8f37181a00ec74d486590760c7a10cc2191b350fee1e38615012b02540458376878f024404d83768433086414b42ed91ea250412b8c43016e030c48c8e4b1e964b4a10cc21900460bb4827828f078e1dd466f93291cb20fec603811112323db47398f4685db086401186e10dda)) (q (ReplayFast.packedGroup 6 0x4a84285921b08d20a247938208816f008c08a808b0076153c08786ff08ea05bc82f850b17da06241ed8b91172602d405b8deb1b42394c2ae933903ee15e463c8ad9141e1b0c67a454f80460454045810f0dfe0f3423a816f119e230c2858bed030e2e445c980b7121510d69a88ae487af233c9664115822a022c4af8023098a2e4c2f685070a1610d426884671eca2dbc1448209957231041044289919632840b141158116008c01e81150192417c0b184eb085a2ae4620894311ae234c51f84cf052e085423389b91d51045601181150a9e28fc47a82570a9e04540118a3f11ea022c14483d68a9f045404580230076043c16888f50a9e0a2605b80c305122082337cdf11825153e47a8256851324647258f4b140d045601d83db029a045405a8ed109d60bf426493891f1d04565d082c917bd043e14b803d8116008c144803d0df2160465c866f022a043c2a780c318ca0e9c275454f8df2343c148921b17522e445c98b951b42386c6fc85791282201442a86bb0a9d19be0b08e591c8e2b943b1876f14563684214403d851200f44af428981160a2437c866f08ea05bc2858bed0482380a337c2890df2008c045866f01921ac4848816318521d8c3b78ae51ca6234c4638da1180e15e4402920f1939238e37c8bb518ce33144e389bf0a3e11a456244ab829a24b43f884f71f1e32c46668edf080a27e425588e314f11ac67ee86b08cdf0a2437c8023007a022c01d83db141a13dc337816304ae2b9472988e71b42301c91c8579100a3b443039339141d19be01e82890116008c506803b07b61be405a80c3267241bc20282fb135607f4507866f0aba3e04603850d1e7e267c7f44a0f925a05347554a0d80760f6c37c8023152a08640a686b111ce306420082c909763f349e987a119fa26dc17e8c948d631be44a09001188631043da8e4b1bf2141c28593b1211a133c2349268851300f40458a3f0d620a240648a0c8513000c0b18bed09d62b8c729845b08ce133c67d8c0716de34bc1444a0d807600f44a886b1000628fc04580b701862e843dc91f91c8e303408b8e4b140f343c30d495189764e6a358c03d147e008c045803b07ae032482f816309d610b45718ab9099e33ec8028c411d0e284c204840b06e6090c1258737012e2c521ebc03b07b625441eb8063136e3b440a0835927a641bc76a43d787b6121c51f802306763b4499c849f04360c9c22a433b87b60bf40a3834107ae0b2410d403d8046022c3ba833b007a281c28385ed0a1610d4268846700061ac47548e59069e497a503cb93098b394c70d88cb02c2058c08780c326f50cee37c8ca2807b00f40458023007630d4168c3db09ee22146a592391da20f6c19d820187b63064168934a807b022c011803d0b02080201ec7750df2337c7228c0d180e233c7258e1b17464d5c01e42018046022c69f8201098a254601d8885029a249460c8625910a24941ed88a11da20cee8768dc504090806045877500463b1c01d808b004630d40a683db110a249460c88a11da22b5a045c29301160cec011828f0402189425e84b70b024a744d0875b14f608a44d28a251b8d1896147808b140e1892045c08b052511561ed834105a20f5a045c023051e022c22a88e588ea283a22ac08b051e000c011833b08aa23945218a3e88ab00ec0118d73097204b476f84f108fa26842c9845505023aaa045c28f00460cec01d814d011611d4506850b09722e4c60c8e1b1c15022e147833b00762544503808b147d254625c8ba091cb235c72289431b961d843b68c430f66246447283d486770a4c4a8879f0076008c19d828f040216045694201800611d40b7850b17da004c5c88b931b4229bc70d820113910cee0118951051e000c19d8a0d147e022c521c7b911ea47e49e08c0d1c96290a506c003079a11d446988c70a162fb45c88b93018a02e4485cda11ca6386c63c8d0b02c1022e011890b1cea000c283808b14924f3a485c003004628345218b9117262e546f58e531bf2058c4038805018a02e439887b512161a446aa490b800607cc55b80391215290e46388d30006141c2858d251826133c233882b1d5223bc5214a0d8006391c7348a4901150cee3cf803b004603fc19d83db1c723e34596866f0bee3e042e0867d1c7d2546149895100460b541474a0780460b5600182d4807b00f4415495192a20a4a0b7c6ff08ea05bc2854951940e1894147477fa60626fa312c0230006293450684d109961dfc7238e5915261eb43d9876d0c4a25423bfc4cb09a2000c0118115021e0e9c3bf8c9b17da2ab40fc4c9b8006119c5b78d0f18cb250412b8c3b002e3d8a54ecf6510552a4e00181611c8e39645728e530ec21db46f58da1172628ac28586bf0d76119c0f98573168a2bb47a74a0d9cd2045408780030a0e13ac5c88b9501ba37ac6fc8013100e20140f981f90ec21db42188a0c949b000c5498a9d09b2116c2838e6909d62e445ca811501ae37ac6fc81f3100a226c35f8b030399281e07f802300760f6c50386f9051e11d45078b2d029a293404582c911ce3062503c03b07b603fc011828f15ae086c5d0812d0b26281a62fce4b1827141c28584cf1ec92e860a68adfa712306256bc3db1bc52b4e8998fa08abb394c70d8f6d0ab905960b28aba949b24b427b8a4c957711ec2408404955b004c06e433b81fe) (ReplayFast.packedGroup 6 0x243442a8853086a2e445c98b951c9629bc7298df902c600f400b819102de0bcc062829d11c642343478cce886b008c00b894103222b744a1889f007a043c486885310aa239c0b7928924f6141c28584c9099a11a47938c4f086a1fdc6068c670ac21e4c53f86450fbe35dc53b8822886b2e7401e80c5086a444a2b0d08d19b2333a1c1cd8102bd06460b78017007a029c85d816f007a029c01d83db0046005c0c884bb096a1fdc2028c431dbe25044738c8d1ada0f440548381136e0e0c24f4191807a029c01d83db00461e8417e8063000e046c0af8ab91882250426388f102ae250c44f937d106a05ea0abc4812535001e17e83db0296016c55d83570d36001a02dc14b00c60bf41ed91470682055c4928833059244ec7d1856106ae3f8c02d416f8046005c01e816f0322235c4a186c198862464725911324f505be37f84750d1a2ed46218c671e9a15e44a089431392271c6a286c110aa230c05b8a15154605bc68491b48d1b11d448c82991c9605840fb826b250106460c8803d0236008c99e803d0236008c46788c31cce00f408d8023002e49ec55188f11581157608d8e6887531eec37c877f2002372c93d88eb11e2233c551419180760f6c011803d0d1a24b41d486450322141c264913b1da200cc14e82f30fee30a462188cf118625046f48f810bee24342d8885116c1064601e8b931ca606421d4c68d125a00ec1ed8023002e00f437c877f0a0e142c264845722763b441d4855d125a0f6c25c8d731d563b7c0a283d1136e0e041a0477f8df22e445c98b9514de386c6fc8941128642349c78805119e230c3b68a150efd1a3600b803d09b6141c5c98e53233e06460c8829c8c430f6c3d08b2d059a4df21d4c92d07b61e84596814b05923aaa174ca35093a0da2128d0ed113a3a1c205824b0486084c04b8353169a2dd434686851d39005e01e9201007a188408d8251002e00ec1d4839904520efc17487bb16a24c1a3a8ca7b13ee33e4538874f21c646ba310c01707520c52274cd8102c10c561cc83bf06290ea61288023007a043e26d8507278a2e4c46988c71c36043c09c427f9b0204e2128c03b002e254401e80a704a2046c0af8ab9188213a41d4827f0a563f7c17482288a57000c93343a98076008c44283a889d300f400b80a704a2046c0af8e53172600ec4a883db1da21e8483784050a0e3f7c2648a7b09c90ea6263937c84a3005c12843158a560c5213fc03b1109094601d895107b600f44428f6904a23b443d0906f080a3b7c5ef82cb070209fc007425187b6052c4504017804600f400b88d704a2046c99e425184a2008c01e801711ae4f1454186450fbe24b427488170e2a0ea42d6810b029618dc734832f12f113a61288023007a005c46b93c5150600ec32287df1132208a087cc8d130639a200bc023007a005c08d8161157231040878942895b37ec144c4cd0a0d043e011803d021e005c08d8161157231047cf8e531726233c28384cd1bf6374a00bc10f04a20a2400b833780464f1401e4017821e094400b82898c8a00f401d892d05461e5427483a8802f008c46188cf021e00f426d80230a0e39a42758b911726043408982f301ba368470d8017128215ec2ba88ef0dd212b2087c023007a043c9eb810f007622141ed803d1a960a2403189b71da20d64310820505a90a2601e810f023600ec243888507b60a2416a82c927a60d0417e815085ab352c1ed8d6d26fa05441ac80ab0152333476f883314061012144c03b110a352c1ed803d1d56153c17990ed1ef6371410b410f8076221401e8f6907b60944087803b07b60b540a5814509d23b4414442d58076221401e8f690c8a0f6c4508ed100661d42128c02304a20b54011803d04a20cdc46b803b0d62250a410c27110091ac646b8c39188631048028dd11c9637e42858507271e134c2668e87081210341ba837b142e036405c8625915e36ca19bc8d72789094601e825100060cdc2aec2f3098b3f9466f4337807a094400190b900760cdc262454f81fe12e456b44c5925a13a43128eaa866f000c01e83371a19094601184c504a203fc01d83db007a43b49eb89231555094601d888507b600f47b4810f007613a412881e489d303fc0a58145001e0b2c5ef42518076121c442803d1ed20f6c31288a11c5216846b9825122f2113436f820a898b00f401d91bf098a1eec2578e55273113161ed81e50296051476889b70513003c096c2cb18c1043e4db81450c41022e6668fa2807b00f4670803d004e008c08788e5021e022c01e80270076008c0968a3f0eb608a41df929d134a23e453d8003128240046218c410f66392c6fc85070a16201c265875d1eca2b4c8a58a25235e371a045c03d19c2008c045803d004e2394087420988723aa45b48aa31712261c27440b792b211a44e4408b807a338401e80270046022c47c820911ae24fc6218c411c9637e40878003100e17b42858f3f016d0826011808b007a009c0188115800623e41699001188631043d98e4b1bf217b42858807016f3d94915408b807a338401e803b011602dc0878003007a008c49b8ce6821f00f46cd40b789ee0f8409d859317b632c2045c023007a009c0968d9a807b00f40458023022a02dc0878209176a310c4a0894311da23cc14b84751e9a417c41c817a8413246472582892435043e2628b930bda))) (q (q (ReplayFast.packedGroup 6 0x2749968dd31ce2337c9cc8aa3162e1ecc1ea868b0d12091c74c85a68027008c51f877505d2141c2859329085a3b9c2488493011a300c6038e9119f6374423c8e1b049205e450c80131ba61a5c57b8196811b337c3ba80171ce24e643d987050d161a249b9808c88470da451f802305d20a3c6738423089b000c23892bb17222e4c6f58e531c3607e47a5816102c64cb47cf8dd300260444148436986d2000c011821905d1108e2a78c1886d30da42114435a64a0a3a211c2e9051e00c4210c0230f7223d400b8c1b128240043b1876f186e3c8c6ec87050d6a1acc7a48a4b0c2e183c2678c7d022231d45dd88ad0b510da614780231a7e0ba6174833d029a005c321836918aa18f21b4c017264d0ba617483688753000c46b893f188631047258df91826226a1c0c0170c8612ca1b4c0170c86315421b42e980460ba4001802706d225046208df9100e1d7400b8257016a38d21b4c2e90006008c0a680170c86239c47788e906d20ea41c08023004e234c4158421019219bc0b14421802e190c3cf8b311c690ea646b8dcb128629246fa436991ce053400b8369047a10821b4c2e911ce000c01180170c860da41c0cdcb18aa252a1b4c02311d223bc4738003119e20ac19b8cdf18be303219bc0170c8603fc62a8a1085d3008c013833704ae0ba49168026866f0ba40118027002e239c58f80b5228a223427581631852417c26784d514922b8c72988d319f6401460389b910062c4c7548763081610241218373012e0892174c01704534c9c0b7c01700464bc458f412d88262712054cc071c36131a01ecb0d1a1900ee08c933c805b44ec2d040178076005c0138023007a00b4054812d0f26334405493d714fe434c1508475079a142c4698b8f17222e4c67d8deb1b4229bc70d91e51f0a27244e3894112a626144738eb3001228e46878c4b1c260adc1b4840719b102a63dd86f900bf20146e59001181a234c725800924f500ee0118017004e00f48c0803d002e03dc01d83e7025a4ce4011802d004e41bc2028edf03be05bc32f87931f0217dc02f82290a0a132426d80a91a960b3429793d3001d02a61e880a91aee2062114c02d02de005c07b865f05421bfc096879312f9017e02f8137050505be011803b002e00b409680f703be00f40b780270f761be44028c0d1c96141426484db054e03dc1f3933920de101476f8d571576127c31083810e05077e1f3933920de101476f845708ea355c24f914705960b7c42f8d5f10c63e8c7c78359089a18720b7c12d002e03dc01d83e70046009c01e84bf071e0d0c0b7812b09ae23e40ef8f2e82df005c01d83e7025a12fc66e879f01ee4ce4011802d004e00f46688d5f0f76373c53a8953147228dc54a8a571d5504b6011802d002e009c01e812d11ae0ea41e682a0825b008c00b803d1096005c096803b00fd04b600b802d004e00f41d48022819f084488480d7048d00b600b803b02de0cdc096875b04520efc53d80cf0cbe1e4c668913305d226c46c489cd005a1a02067c0cf004600f40b7869d002e009c47c84351b9d0cde00b80270046033c47c816f084600f2067c03b019e04b41cc8229077e29ec6a58d6d260e07f45108798825b005c01e802327ae009a067c03b002e0f84011816f11ae0cdc06780b5227a059c0ba82fd025a141c28584c908ae28b47c7412d971e2e4c8028e1b06ee24fc1a188e71f45033e011816f11ae39d401e80230076005c013816f11ae0cdc096865f19a20a8436084cd09a60f8428584ad08ce2ef462d8ea916de2cd43bf893f187230dc61d8cfb200a37447918da10f42033c0c1810b1abe0ca4008937510720adc7c14839807a185c30987c1078e16a2067c5630112033a3d0c829132e1e849ba81bd0f8e14e43748b768f43209c46b91ef14360b144578374819f2cd45a788d706aa3e441bb837526ea033c50f883f05891dfe011803b007a005c013816f11ae0cdc096865f0d82132444c8a8311ce23ac4788aa3106a1dfc6af8131004600ec01e8017004e05bc46b8337025a197c36084c911322a0c2fb897f0b6622ec6c390e48eff0f8401391530bed1b0646b839c8c8b08444f94561824e343a096c16f11ae008c00b8027007a1eec9e78017004e00f43dd816f11ae00ec09693990eea147e6018c0d1ba2392c50f85070a16103426984cd1d0d04b600b8dce80ff03dc668865f07ce04b407b8cd107ce017c2b1807f0f420d6466b8205064a130c24e83ce82df005c013802302de23e4911803c886b000c6c7416f807a005c07b803b07ce009c011816f12a241bc2028edf17be0b2c6af843507020f3c9eb84f2886b0f9c0c8cf8d21d905be01e8017006200ec1f3802702de310c6208e4b1bf2141c06284c909b6197c66885930322158c03f841c832303dc1f3812c82df008c00b80271f3e00f401880f71282250c14588f1119e20ac2568b8f171a2e445ca8cfb1dc636846fc80c50cbe33440198f810a1a05ba096c283025a357a0b7c57b1f2215d437a93750c16181c5ec821303d503163dd80031009005e01e92010046005c01e819102de1bfc23a868d176a310c6338f4d0af22b744a089431392215444f8693170a2e6c28f80c517d905be0c88017007a1b040c88023002e00f456e89411286227c0b7811b11e22a8c733927a82df008c4a18941113e064456e803d021e) (ReplayFast.packedGroup 6 0xdbc001802300260a0401388f9022a3bc40bc84c5077e0e6453d80f7002e196c013875d0e962fec98285f70fd227d416e83910b8104560118115004d0eee1408ce686df008c0098281004e23e400b80310a9e165409584d70f763ef41dd8315171e2e345ca836f19f63c8c6fc85e50c2e164c40245958502366a2a7c2811b9d139600190b8881b1e4c8b1428180460a0465c8012862b2d7428342e99eae2f3430942818026480400b8643098a1fc418a871f05d21fe46728c550aa21b7414085e2862b1314453831511ae103401187f1002e190c6a68943124216bc62186370fee15448064315881a1d740bc83150967000c5504315898a1fc400b86430e4a0c546a68719124215fc665440d898a229c20688d70046139405a8c28881b131445384b309ca02d420680fe8967005c32184b28a3f4cd42b644e5802e38d2270c10b1cb11316011858100250c5600b8314896738d47688315829201942aa8c5519123d9a0d1ce0919bd063e0018c48803f37140284013802e007c38f83150346063c00984b311121fe2259c4c5062a068c00f818f11ae005c32b82a102f24aec5c79005002602d41bb834302ee05d40b3913d15061c7c41187d51a9a27f449192ea80270c5400f8a83002e1c7c32b84b30025131618a81a3003e063c00b865715061c7c00980f7096700cc98b41a3803e275a0c7c023003e005c32b83150e3e004c0d18179098a063c46b82f3020a2a0c41187df023612bc6b28ab909a613346208f27096513160bc801f002e195c18a8a830e3e004c3ca829d10464aec98d87de8347008c00f83150026068c0bc84c5095e394c55c8b9318820e047cf809d265a2a8a262ca83002e1c7c32b879501fe4c5a1c1c8d709b6141c5c7900506f60acc0d08b931c36394c0d3935b11de0e0c6904375969a0d5218ac02303464f5c00941a3802e007c32b80131a9a16bc67f870b0b2a00cc6f4405d802e196c0c181311d2e17d200fc013002e007c013805d16da031202ec02300ba0c5400f80270026005c39291ad02f2068c53d8399077e352c38b8d6d19f21e640fe837483471eec9cc81a3180e23ac70d878880bb0c5400b801f0cb6004c01182a700b90c5600f8dcf02f2004c013816f8622031200fc013003e000c0b782f324ce103418a81c708e205e2206c003098905be00f8013000642e400f80030026102418a816f257611c45c88b93172a37ac7298c0e8813000c8bc416f82de007c0018013002e235c8bc892d08121eac8908551219231545a544098046007c19bc0031b9505be00f8003002605e4238816f038f136c3de8fa8803f004c00b801f0f760cdc0e382f3095e499c7298c072732200c53d875b07320efc3ae87630ede352c6b687050d5e1a043a88aa909ca4c8a0e3c013003e0cdc00b8725004613840e3879f14f60e641df93071a961c5c6b68cf90f320dd63a887f2838f1384009801f02361eec011801711ae0dd42a781c7271e2014401893f011a453461b43758026007c08d8e670026007c27088d70236142c28384d3099a3a1c2048bf300461384009850b0a0e134c2668e870812103400f87bb0a3e1d8419b86b11f3e046c05c837515c605821bac8d7200a37441ba8dc1142d147e46b851f10051386009801f066e005c392802302f213843cf84bf14f60e6438b8a3489c3046c3dd8023002e13840e3893f278230dc6208f231bf2185c9c78593811a200a0e3c11b1cce008c00b87bb0236071c2839329099a3c9c3c641c789a611641768fa91d422e343b0876d1dc61c140e3827a89c3046c3dd8023119e230c2708593154634841c08bbb171a2e4c5ca8f231ca637e460b815f271e3ae22c9c023002e027461b8c1b20023c8c3b0808d0c2d138601188c3119e046c3dd80171d6600245dd8381171a2e4c5ca8f231ca637e40af938f100a200c75c8493811a18421c0c2ed0a0e4ca492843378046005c47a90410982279c94f873322f2023635986850e09007e011808d066e007c61a8314803f004c19b808d002e008c26d85071726386c00f8db0866f005c9938017066e0da68a2888c866f005c39281791dfa08a600b864300e221a2046c017011a08a418a408d811a004c00b91bf125a1384978814e811b03fc046816f925a0cdc18a408d802e05bc49285230701004e009808d19c10ba63f18a831045023601182e9002e004c32b808d06d205e4210879315121c243508f8088434aec5c98e5309250da60098292811b0a5c009c013002e3c1417485a7011a1084147408d8026239c0118369011a187c2c9454f981a301c48c82d19c364b6c259401385a20ba400980030a9e16a430e8b951bf2337c8fc8a3e8c3b04ec00b865b2576141c03c83e1099248e489e81828b53153c67345a780060864011454f80460ba417a8a3f11ae308c46b800325d23d2c92b82911c8a48ac3d98dca8a5f34cc40342f5800647e460689191c964ba47a590270c35004e168828f1b3605e42108a3f0eea235c0648013020a2e3c753845905e910861748d9b004623d43dc81a3084112ce56e8f9f1ba5124e70d8f9f013a4cb47a5847982c6328469042d186d20b44085813b011a05e4211c1611be24aea046c08d051d0b461b48a3f084602340018cdf181a392c95d8179802e36c2046ca3f0eea008c17482d100262e3c5c98b9519f6374470d8df902f2)) (q (ReplayFast.packedGroup 6 0x1d542f9437d8b3214dc0768013004619ec33f86d70da2363441788bb14f22a542a7872a83f70f641ac88bf06fa170433f874f0eae311c146855b03f634f230ec3bd00b221bc186856b0806074433f86d1051e0a340578234805f08b42f08023002603b416b84730aee14dc0178f8f07a2014c45f8cbd0cfe19f43a787550ad620b443582fb0be729e454a872a8aef13242bb84f68b0702c40a08fa2805f005c2c1858700b221bc186856b088a411c33d867f051e00bc9e9838d0b5322fc2e042d7845a03b400b82d70cb601e41f3828300a602ac00782cb0b4f005c8bd930485f7166400980231122153c17d42d7845a166429b80ed00460ba416b45939f120f4216bc2d70b26165600183db01da008c00b82390432371427b83d1064e0e322c9c22d0b3214dc0768017029e046c79280c485af08b42cc853701da005c03a82d70cb60f9c1418d9b0216014c05587bb1b9e18440aa856d9d2e25d4294cf231e2d0bee27b8e151b190b5e2968537045a166429483db002e01d4076856d093e41bc99c82cd0596101460c8a6d05f6014c16b456d845a14dc2cc85290a5a0f6c00b807501da004c01188910a9e13dc14791532472318416482008a9f008c00987b911ea183c5e78f231c9630045d189da8a5b08b42cc853701da005c0a7811b0c223c745e74529804603b4174c8f9023a0ba2230c4690a150c8e2fd899a85af21ac2b5423d87b60c8a116c01727ca005c2c240ed8046004c00b80270c8608f411680b501fe3b44075855505ae019423080ed11ce43fc4a086df1886400448c87ab02be042c70640ed802e1554076852888c3005c3218f1a85af08b405a8013004608f4013847704ae118416b81631852227c42b903f15ca05ec13e88648a53009c00b8643002618dc31d87ab0fca1fac0858a330d021e9c64440ed802e155401b80b50026009c32182810c7e18ec81d80ed0bce14a42cb8acd0d92105c23b84610e1e0b5c3fa8f5f087a1b143b78f768a53004c00b926501bd08b611e80170c8608b41dd91310a4647f459d43bb8046004c01388e7128231046fc8c431bbe0a6400b8643016616b42d88629077643fc36f871b2002201c23b82570f5e1ed40fc831f04821a4420743bb8046004c4a08c411bf230ec5378c431bbe0a6400b80df04ae000c23b913f100e07e418f89c921d61ebc3478241081d08b611e8017077616b428f852d0e3614a411e8013002e0eec2d6852d0e3611dc01386df045a008c0a78b010f4e44fc6e58f5f1392046444f8853106e2432296c3bb0a3e16c42d685af045a14b400b86430a4214942918681001e20cc3f589a70c7e013c36e452d8776147c2d8822d0026008c11e8027002e190c7c085970eba037c16b8339000611dc20d8e451602053c05389c71a8a306c46183bf90a624321ddc22d002e190c1dd422d847a0efc2d685b10a3e004c0118027002e08b436f871b08ee14a43de91010a5914a601380170c86004c01185291f021d746e18339029a18fa116c0130046009c11687bd220208a400184770a5b2c6448d87a71b962c047af88e911de303408989c91316377c41b877d063908b60098023004e005c32185291f02165c3ae80df000611dc19c8417100e05344b28c050c7e08b4537925923d6446a294c0170c8614842929259129e18fa28fc5b10b5a16bc00b86430aa2154c2aa852d0d0220cc0078f810d4a162c29443bf8046009c00b86430ada17d4290852524b244044219259002e1544903911c847b005c11e83bf016a3b4408a84c5a682103600b855500ce009c3218013224218ec3d587f10fca1fac0a58d130d02394c44b8c88877f08f400b9341047a005c3218115077715b43f287eb0d020e6629085f4847b005c3218027047a3b442aa8281022a18ec70683910dbe370c1cc917924b10e6600b90ee8723005c2aa80670c86009c2cb82390a4233fc64b92588503052c64b8148847b08f408a80b3802e190c0138b230bea14842928523124a325c92c894f1c1a154c2aa80b2847b005c1408d15002e190c013856d0bea17dc290852518de496411e8a2710850a0600b828126820a0408a80ff002e190c2b6836f8fca1fac86485f30d010a0601380230502440408a80ff06de005c32185f714221e7a140c0ff002e0a043f88d15002e190c28f428185020a3c011801308ea1c9a140c28106df005c394428187b6053407f8c1902f312e46f14115802e3452009c4c5002e0a0432d81150e3e2a0c009875b0819004e140811502f2004c67084d7004e008c47c81a682f3131408a8a83002e1c7c140865b01ee05e43c9931682f3004c1408115098a2a0c67084d7004e04ac00b82a119a21c7c01188f91f7a2e3c5c68b91062a33ec7718e371bd605e423889ed04c6477c787836f2135098e00b865b004e1eac3e087c710461d745c0808f1ad2376c13181f086df1314140811519a233840098fbd171a3b8c00b82a1004e3ac43f68213037a0dbc3ed87d50d021a0c5b98be90e010dbe08a8281098a005c32d82a115063384009802319a23ef45c68ee3004e1fb40de84d723be23e471b817913da2e4413e8b8f19f61c7c411875d17023c7c00a83ee822b004c0118281004e23e41b780031b1e0dbc001802300260a0401383bb022a05e495d8b93172a386c6fc9117013a2b744028a451d1e2a8c90e41158776) (q (ReplayFast.packedGroup 6 0x310a0a7c0130dc603b401188f111d600bc14780c9029d03b608a80ed016a008c0ae82568407005c156892482bb03b405a80170c8610dc0a68023005e004c47388e911de451431d894b111a0574371814f829e234c614414f9546053a0aec02f0046005c49b8a96829f004c7f293a081db005c3218437029a02cc31e839924b100be00980ed005e03dc07f814f02ba12bc7298473248d057601180ed005e02d407b8c21004600bc07b80b504ae004c0a78473005e03dc05a80ed02ba18340cdce4f02bd0576076802311ea239c009802f029e11cc2bb8ed1028e057441a819b06fe2c6c184889283373e3c65883091cf50576009814f02ba1b8c3f7415d804603b4004814f005e03fc00982d72741053e0178ed1006e03dc07f80b501da004c0a787bb0a56046c93384af0dc61bbc5708e531dc62e4c603928910061d8c8a58cbf04f6142c2668ae8829f00bc07b819b01873b4400b806705fa0f6c0a380c3084e4e32061c3db1832086c9b383ce805f008c009802f11ce053c061412fa056310a061c0c3005e03b4009815d025e1eec26b82030513000c23a8fa88407030c6e780ed025e1eec011802f0186057400b865b00f20a0c08588e704064002097c0c3025d057600b865b00f20a0c1f383c9232a357a061c02f11ce008c00980c3029f11cc61740c38336008c01788e701da004c0fd8d4b0f7205740a792d709b60a2437186ef01862f3c6478c1716e21cfc451860883f7005c443415d804600bc47381fa829f00bc47380ed029e0574076802f002e1ee4116c8871a95057621a8022829f005c03a83db0046127c99c906f059a086c2028abb1a963b7c19d84548087117c191402f81da053c3dd801325ca053c07680230026057423988610086005c03b865b005e0f740c181311abe3a5c03893050bea1d2438d415d8086005c03b814f01da1eec32d802f00460a0c0858dcf02ba23e41018dac840f081c603420389ae008c00986e312824ecc60d8c4308ba11a48a582ff1e1e3c9a0aec0170cb601dc1f382830262357c74b80710596080c01a414f829e010c0768023025e347c00980230086053c23a80170cb603b41ee813b0aee060c658835914c904be00b865b01da01e41f38283025e26b429282cb0b4e17d20a7cd9b008703b40118013002e010c0a7811b045a11cc14486e30dde030c6068c431282250c17d883b265a029c0ae422d802e010c0a7822d002603b408d87a6845b010c00b814f0512066c1164289900a030c606422d8086005c00986e30186310c60686ef004603b44a084c712860bec029883502f70b5475540c38fae03b2057d28908c202461448f26808703b40118cb9004602bc00980ed0086000c23b8169181a310c633891b100e250404e894313921ecc3d688eb0d1e20dc6ee4043802611cc06191cf018602440098473004603b437186ef02f630346218c67098e250404e894305f620ec41b89c117ce2e4413e822d062e315c21e80431e8905ee00986e30186024401180ed08e6005c48c8ddf02f625046208df905d2045c186854d174a4e84147430d90ba0c72174cac1004505ee30581608187004c2398023185e004c239802301da23ac47880c305d230346218c67100e250c4e48837142a05ea174c0ed0c1a3c72061c0ed0c1a008c47887ad0f661ee400984730dde0f545b9800918a63c746218c67128620dc11689c104fa266c5c88439091102460098473004603b40488941183640046218c370dc61bbc6ef8f230c2e183c5b881170e6619e41488257002a0c7a048c01308e6473c076802311e223ac00984730dc61bbc0488111022e0b5c40182e91886250c17d883b051e4e8474a80c3252e058a17dc02301da23c44758eb302f639c45ec42e988e6377c18f82bb0ec60a3a16bd02d0025024600986ef0dc603b401188f511e223ac2398e5710063c745e78c4318ce184439983d516e618240048c530122057c572827d128608b641d88371382266c21e8316815f066c05741fba27e004a0e8ce1b167902be2ca80af033703b4084ccb9004502be1ed801700ea014c60c8141028e003c29282cb006a127c630819a80a70f6c7c48204805f03b40118013002e14dc116859905ae00bc32d80530f7602bc48d8c071796183c30888f911ea042c1ee818314ca0184058849b1f4613cc437830c815f03b43dd8013004611cc430801700ee196c2cc80ed07ba373c0c1810b015615b43084053805e008c16b80ed1b36347c16b8013045a00bc6cd8477002e196c01180ed07ba04ec0c18a650aee02c4658402f8a5a008c00980ed0a6e08b42cc82d705d200bc0018477043213dc02981d125f602bc0848b1b0eba1382084c0ed004614dc2cc82e909ee014c0e880af06fa363458d8831021102be27b80530026008c1de805910de0c342b5845308a21b443cd828d14f2224405789f50b8107461ac85a880a719fc3a787570eaa29e44358c46805f004c16b8473004608b407680170aee00bc0e8861d03f6014c055800f0a4a3e044bd916683f7005c1ec835901be15fc0fd41d1802e07442c18f8f07a2014c45f800f22ce437a0e8c01300460164437830d0ad6100c0e8867f0da20a3c77c8cb1051a0d6411a402f8046004c07682d708e615dc1168537002e17842c3857d005e18740fd805306fa15ac418882d10d632f417d867d0e9e) (ReplayFast.packedGroup 6 0x25044a188e7033a013c1798bec809f00bc46b80170c8600d4084804f10d106760098035007a051e4ff91908213005c29280fb046103c6009902b0069013e00b85510aaa223488f403d81e2009c0278035002600f423b8003004600bc0ce87ad25762e445c98b9514de386c6fc89c715ba25049858a45260503c60178035007a004c027847720bd013e673804f007a04243d687b3006a004c23b8003005e3f0497c8c0d18ce201c868868f1aa9013e01e8027009e004c0118035067211dc001802f01e21cc47e08c4318ce2b7488b894121a2271c347930281e300d400984770006008c89f87a7074e3ea2027c035007a009c011802f07ea1a840a680170c8600f401a802f009e13dc3f88437083624b47c78cb1028e30fc2d8855323360d92027c035002e190c011802f0026000c6b7847707760b542d785b120660b8412f831d001e09f42928c3b0462250a01ec013006a11cc011802f007a142c5c98e531c362b7404e930b10564b6c6cd403d802600d4239802f004e417c1474035806a00f40278027004623e47de81d11725013e01a803d01e2013a0ced2e5002503c6009802700bf1eec972404f807a00d401387bb005e008c009804f00bd01c693d8add00bb00244a0404f807a0f8400b8035005e009c11387bb00f2196c36f804f01e2060c02e810b0262357c2cc8e9700e23e0429b875d0a521842078c3e1002e01e4072913d02ce0bf40788107845a3e3c7d190331ada22f4213901c81e3005c44481fc809f4f5c011403d806a00bc0118013007a046402787bb11f2135c1138d65046a4e4440288030dde355439b87331d6203b67aa8614809f00d401e8119192e00bc00b811509ae359402780ed005e008c0098fbd17262e5470d8df927224e3c403876d2729013e01a803d023200bc26b8d65022a005c64b804f01db03b405a84c5111903b63cf82d4809f004c37786e3005e008c7de8b93172a386c6fc938f272900f601a804f007a1eec084403d804600d4017804f000600f41528115125a005c08380f1016a1034446404f805e00d400980ed0236013c17984af1aca499c5718e5309a6133437186ef19f62e4c2f2850b17b24862027c03501da089c0ed811b0f76004c11a9391100a200c36f86ef1aaa1cbc39982d7049a013c17a88e70fb9013e3cf801700ea00d400980ab197a05440ce89f5009e0ab433d81ff096e11ec4d5915683ff20bc51b81ff1302120410542ad90621fcc34082ad182a11ec4d942f5849a00d400b82390f3e16dc45f819d05ea0cac658419d9ada13b425e819d20790bd61848d8c85af046c3dd8023005e005c05a888d02be00dc5708ab91e46310460b861115ba23ac4788f78849b1e7c2fc85f7002e163a11ac0350236395a113c7bb005e008c0098235272220149708e710dde02bc1ea8b931c36089a11ac02f0046004c6068c071c96386c93d822795ba00248b241db82361eec011802f002600f496b84db11ea2c340ed86e30dde235c8928d550e6e1cd40c9928b14a103b601a82a901d9076e011802f002600f426d8b0d0dc61bbc283912517261d8c70d8bd914264e1a076c115002e03b4496810706d203c2083cb4b2242154486440f1802e190c1b740ed822a005c3218035005e008c01e8b0d0dbe44943ae82d5111a45142aa814b0722383201ac0ed005e008c0098035004e03c423a810725ca142c3d987ad17262e5470d8df9148a4e52083c03519cd03c600b803500f2196c01380ed00260f8409d818301e244f4972810705fa1ee410d822d1f1d057600b86430c7a05747064035805e00d4076801308ea417a0d4c67f046a1b4a0a4c0170c8602cc31e4147802e190c2d78cff0c7900d60118035016a22340a38c21002e03b400180230c8615540a481151c1a18ec3d588e72001051e00b8035111a03b4009802305fa051c0d4810910221eac27b8227049a076c11c84f71062248c4d98b1b117a29e2126c24d0519089e033855905f506a60a380170c86155408a87290c750426011802f0006004c48d8c0d180e246470d925725d23d2c56e8d0f1d66400201ac0350046042465c81a8843301047bc41a9802e01cc11380ed005e0424001801305ea13dc0a08475035207dc0db828d0f564b920d4cdeb23cd00d60118109197203b40118109002e08e444e81a90f56000c10c888705ae13dc6a580350b1e484c2fb82fd028e0c2645f83d88353008c01780030026246c6e59001181a234c47889191a42495c9748f4b1a1d00d600b82390bf222fc45d85b30b6e3e042c288871a9613dc43d8013004629e467c81a90cf60bec4d5800f112212dc0ff8a37061e00d20d4c68113663b7c1e883d9066a051c0d4800e85f70bf40a384f485af008c01780031add0ab649188bb14f1042608a80170c8603b4001802f004635bc2fb40ed9b3603b408482ad051e03b400b81150fe20b5c15680172682045400b8643055a4064174c94f0a4a129a16bd341005e032400b864300464484459855102be4eac0fe42d5802e2c8a156c0230b0203b20aec6330c4503b60768d9a829f133c79340ed804600bc076894102ba310a076c0ed004600bc0a782ad0f661eb4306828f0192057c7298ab9180e31044038add0ede00241ea42ad829e00bc4028c0d02bb2464942414f81da008c01780130dc61bbc0a787ad0c1a0f540048add245e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c0398a7f00262f9c5c98e5302b2042c70d8b9104fa2e3c67d847303a23b44026804920d2106c8988a61067e20d41468abf041a090a039c04f004e00bc14b80170cae0cf4411801308e6008c02580b5007a2a3c03991410a1600845c9935d1ca60564085815d011f18a43854073805e0a5c19e803d002e195c009802303a23b4407e80eb146601342c8804920d226d41af85e710be20cc498884500e61ab434086dd1266100c27881a880e706b40f38b6a809f012c00b802f0cae045402787f90bde154461985e2809f005c0178657067a045402582e902b9012e017833d0046009c01e8013002e012c239804f0ff21e4c2a8935d17ce2e3c5c8900504fa0c7c15780bd07e63fec85e8073006a4b7404780a70192235c3b240a7805e2ebc05e408f802e00bc32b85af124218da039c0130046012c01e8027005e013c3c98be71726386c23987f9172209f418f82af017a0cfc85e8ffb171e374467d86af0eba2a9c14b883b11ae0d3c55f884d2691013e011804b005e0cf4013803d002e195c14b8823009e29fc95d8b931ca6386c03980c907ea235c0ac893b0216239c0f040738026008c025802708e600bc14b80170cae013c95d8b9104fa0c7c15781d103fe4b7420d83f3002e00bc32b8de9175d013e0258027005e0a5c00b8657067a208c011803d00262a3c118804f01924aec5c98e5302b2042c0a485af1066154c9ae863f10ce447c7858cc8809f08c4025802f067a005c32b81d103fe447c6f48cc920d220cc0ee90f2809700bc19e8017268a0454017833d002e195c0a480b30286253c039852520fa4ee201ec02f0526004c01e8473009e03d402580b50335012e00b804f111a155407d80f5016a00f4017801300961c4c1af810b129e052c0ac8df12321012e011803d009e03fc07a83f50026005c446855501d200bc3ca935d1466012c047833d03b625ec5319032811f00bc00b804f111a1554009803d26ba28cc1af804901ea1e5432b8023136a18fc41185910526093c12a85e7124e20cc42286ad0d021b7452e8a8f126628dc2018a0a809f013c0538013007a11cc0118753011e00bc3ca80170cae1f6c3ea90da814f023c0178795002e195c86c8530811f023c01780a7009e02e466840dd8046004c26d88f517ca122205cc017005e02e4390803d0236108a05cc023005e1e5400b86571046334414e811b044e2b0447a8a7e814f004c01e84730046023c017801719a2013c08d80a70dbe1c84389868d0e5e2b040b0933d18ce23ac47888f515ca43446f58953106e17ec40f81d30f0d029e08d8023002600bc3ca80170cae208c14e80a714fe2b040b0878d1ca62e4c057408f807a009c0178795002e195c02082931046008c0098473033a44048c8811914fe2e445c9827d1ca6386c18f8159067e005404780b92595023e0178795002e195c0208027033a0a4c08c803d053a004c8c88b931ca605642398b9104fa0c7c00a88c1171a38dc26b81d101ba4b7404783af11ce07fc85a863e83ff005c01786570aaa3322020c017005e01020cec013007a11cc0118027005e1e5400b8657033a0fd40ff892d17ce2e4413e831d05c219740a58aaf19963e020ffc023007a009c0ce83f5009e004c239802f0f2a005c32b84db05aa12242d785ad17221c4c13e8231063a249441982e10a2e154c0a58cc91b4907460178013002e1a7c9ae419d807a00bc3ca80170cae004c16a85ad0b62147c389935d04623e04492910d0c7d00f6027803d0026005c23a81d1033a02d407a888d00ce066c0fdc017005e195c3e985310aaa1c4c2908596833b00f4027801303f606720edc02f004e325c3ef419d83a200f4027802f0f2a005c32b8cd10212046c0ce822703fe29fc94c419d805e1e540848cd103b606720e8c04f007a005c0e880b501ea223412f8555046a448464b934084bf004c23a819b8236066a126cf7f0e2508d600b802f0cae15540a581151c19074601e804f002607440fdc4d725022e4c729802f19a241ec02741d1807a013c0178795002e195c66881d103f6046c0ff822714fe208c3898ced047108c600b802f0cae148c7c042278046004c23a850b1726394c16841ff807a013c0098023002e00bc32b87cb09b623d46498b93250107ee08a802f0f2a0b520e8c02f19a21e5400b810903a21c4c0ed822703fe07ec6b68d4b15a233e45008a05106626a42024227805e207a0ffc01700a507f61168eaa83b74d3402741d1805e33443ca8109009e046c01e80170cae208c053819d802e00bc32b8f8100a6484c29182fd1a963e2411e40a78046004c26d8a8f2502029c5a04109805e005c87a40f18cae3e02027c02f052501066698712807b00bc14e4035852e00be009803d009e1eec972803d009e1eec011802f006a004c23980411b9e142c5c98b951c3637e456e8941272200249d04041807a013c3dd8023005e004c00b811b01e22f3c6068c43272220144018add12824c2c04e86ef001220ac1ea92db0e6e1ccc57086111dc63de40208274809f00f4011802f006a004c013804f000611dc58089c9033a303462181092722201c56e913919c5067600189191bbe10940b1831f06e2372a084c013004600d4027800308ee00f40178027160227246068c4312364e4440389430f621a3c46b8d54809f009c01e8023006a004c23980f11886) (ReplayFast.packedGroup 6 0xcc1d28022806b00bc053805325fa004a019c035009a008400b802f0cae004c019879314fe0a8423a850b172229bc05780b100b2248c6a585230be2168c3ea87871046254c36f90d080b3004c01180b1002e0134017803314fe00d4057817502ce05dc89e80e50f260a8423a865700e2142c5c88a6f00fe1c4c4fe859712f6016481940b1802e01340178033006a02bc0ba816702ee44f407280710f260bf408340af802600bc0198793006a013415084750a162e4453782311a96017403fc02f14fe1e4c00b865700261f544fb8823213a340a02ec02f14fe1e4c00b805c80e301340178a7f0f2600d400b865701ee0f747c085f71d2e16d44fe40338026008c0388be71726386c567803280cb0024373403380ca01c40098be7172209f42398035009a005c017865701ee00cc9828cc11abe352c01a83dd01ee005c01786570306299418e835923e101c60268017045a01c446b803507c2004c017807f016a44f409b82fd05423e8c23a834325a101fe01a83e1002e01e4032802f0cae060c01993051abd01c601a802f00fd01960278035809a014c01a405d93fa03c2029c03d0042004c01184af1ca62ae45c98c4100e200bc010803d05e612bc5718cfb1ba2394c5c98ab91882014c53f879315c23c8c08d80170cae0a8c39088230f561f544fe8f810be23b442cc8065208a1842029c0130046008401e8d9f015e141c7cf927b18ee13344f983d700b900d6017804d0fc613dc010803d002e195c009803500a63dc41138a7f10461c4c38389f71aee371c49489b300e73c2451a4053802600d423a802f009a1f8c27b80170cae014c3c98a7f10461b7c38989f70f0e371c4a989851386496c2854053802600d423a80230a162e4c70d89410046008401e80350842030c473805300460084009803d006a11d42858b931c36394c7a5810b02be32841454053809a005c0298eaa809b013403980b900421f2c01188f50026136c23a8507171a2e445c98ee31bb209f470d8f2b109e02c406e88c71a42004c01e802123be11b48b58561225902c60098023004223d403984db0f9600f405c804d0a0e2e346ec8a53131629445c98e1b109e22dc5c88a6f171e401467d8475014e00bc00b865700f20f840588183016a0eb42ef912b0d1e1a144e440b1807a008403987cb0172136c0098507171a3b8c8ef8b911bd611d4053810b1abe3574199827b002208443f086f721350136053802f009a1e4c00b865701ee0f7498282310bee3e046af8e97030602c466b917d00f102e605380b3805e0a82053c021269a01ce0118013006a11d401088f5185d01360268073011f008409a802280e7013c01e804d0042008c47a80c917724592026c021004623d4009803d005e0134150804f0f96136c23a8505171e2e345c88cfb1dc637646f588b714a629444c589e1002a4b0c46780dd00fd00560098a9f13c6279401e8021009e1f2c8ef909b0dee0f544b98ad503122b2400a80da809f00bc670404d809a013a033c987274d013e01a803d0042008c47a801308ea142c5c98e531c363d2c7cf935717a611e2026c03d05e63f7c010404b8bf63bec87540498312090a020c211041e2e1a013cd9f1a6a47b2010c027007a0124026804f22820104010802f0096010400b85310a421f643fc865701be16c42f840418046010401e802705e600bc02587df002601240278383002e1f4c389935d0c4e2a5a027c04d007a009c020804b005e012400b87d30e260a8c033404d802e00bc02585310a421f643fc80f08097004c02484730082009c01e802f002e012c36f87210e261cbc95d818517222e4c0c581871bd6394c6bf810d1149012e024803d004e01041798013002e00bc02587f90aa22f9c151935d1726037c7298159021618e2025c04b0026008c0248041004e00f400b802f0cae208c1518a7f17ce2e4c70d804f00ce235c49d88e7009a16c406f870a80cf005c0e880eb01bd013e020803d004e012c01780170cae208c53f82f30046004c0248be7171e2e4c70d8e53200a0a8c02783f511ae0ddc49d834311ce344c00b802f0cae08a42aa8aaf1811013e0248017005e195c6b181d08097004c0118049007a009c02082f3002e00bc32b8c9700961fe43c980330aa20e0c76885e90b224d72025c041004e325c024803d002e00bc32b82a30096013c2d885e701be023c2cb404f802e01348a48924809b005c01786570c7a28cc385404b802e0b5411885af124a20cc2a982288093009c01e8017005e012439082a30081012600b802f0cae045402487d921e101260248115002e00bc32b804b0ff217bc2a88c331a2d012e0248027007a012c8a081150082005c0178657054601d4026804f04722484860863c809f005c03a802f185901360208027005e005c64b82030e15012e08a8027002e00bc32b8ed100ce155438581fb1c1a08e414089208093012401787d90ff20422024c0410046009c00b802f0cae04243fc80330aa244049a14041804e004c00b802f00921c8423a833d0e261e0402085ad0a162e4c72980b5183e0572024c017005e195c009804b009e01243fc85e90aa2178c519935c8093004c011804f009602d4017833d004e005c32b8297104601cc53f8be71726394c70d8159021601241fa88d71a020782024c04f004e00bc02580b5004600f400b8657067a)) (q (ReplayFast.packedGroup 6 0x4c01080a70ee6354c8468c0d12323c42058c0b1181a423206ec1f903ee3d3c361857280b321d402c40a78042008c0538d530026132c26886f901622ed4606908d100a1d7c3b580dd0191037e208837a81bb004c0668bed08d22dbc2148bd8814f0a3c0108023014e354a06dc0131d522cd41bd857b232e144416240a79c0e029c064c3e902a5008601180210526030e06482970026132c065801317da119c06140c9815e0a4a061cf650172234405ec4a104ad02e61ca80b38026308c4f740b18026392c48c8fc7243502be40e80128157004c0658c20804300846a9407f99aa004a010c0211516008c03f833d17920a5c05384c909b24132053c03508ea3b3203fc0130046029c06682931faa02ac26884cb052e11d403f40ab823a3592053c01300422a2c01183e921ae0a4c0658fd51ca62e4c43a8059096a101497e842b0a02132c14b807f80262b946f58ae11e462b8c67d80cb023a1bfc8e4854303ee3c9c5b48afb00fe19e40e6859b0ece14f47f5861080ff2b946d08f9080b3330c1c78b2d106622f435140219aa60164010829680e3004c288850f1bb9014e00985c70b922a9a010c013004611d485d80bb018e032c01084d9150a3eac5e44021802611d401086ff25022e345c88b931bb237ac6d08e5303ee07e47e388cb02c23a5408e8aff15e62f2484c8a85033224441fb835a8047004c0298d410045017627b87e31a9608ea029c013004603341f18d5310ea3afc533805300ba038410d923900ae042c14b814d0df219b42b3815f1fb225946e4405799623e3c1b0805680bb004c6a98023019a01743b8909080bb354c0118059852e014e0098475019a2fb2027ccb5002501361e38354807b235c61180359c5a004a017c3db05920b2c017821b035e39aa011c013002e008c1ed933920de101476f802f071a2cb41ac8dc5097e032c8768ac700674844285834108ea26da017cedf04360f6c16682cb035e30641e78d4b124a371449740238026005c46a80230066371401790ec80670f6c1c682cb064e06bc31683ce805f250c6218e4b2422217c1ed83cd05be0b341c68359078a26dc1a0402387b6008c59682c9059606bc60c40238026005c46a8943188624640118f110971008e009801711aa250c6218e4b24220f6c10d8c19247206bc0a08201059635cc1c68edf1b8a0d0487683cd136d008600986ff0a22351472d8f4c802f4abc00ac3db2551004e0108023006623e40178013006a01342398ce10256135c8c88b8d172238dc13e8e7f1e5e005443883470201005600b802f0cae005401e8a7f006a1e4c07b823122363e0402989f713f900f601e80130046013401a8033004223e446b893b009e4694621403d8026008c02680150066008447c807f0256135c8c88315171a2e445c98ee31c6e29bc70d80ab076224ec19f82e7119e20ac5518b5300b200f43e381d30dee0f5201ec021006604ac01e8f0f23be0d4a02cc0350165013601a80330046004c01088f9007a00bc0268ce1054204ac26b9281171a2e4471b8deb1e5e017426e834700b21b7c84d40598066008c00b8035005e01643c9801514fe338426b802102560a84009865725022e3471b8f2f00ba0d1c28d8ee301563c8c03c88f910461eac3ed87d500e21a044fe81bd0d06165c304822280bb0054017805914fe1e4c00b80350cae03dc118911b00ba27dc02940598066008c01088f900fe135c0d3802f002e029c3fc87070d5e01fc011803d00663ef45c68ee30156008409588f909ae38dc1d88b911bd62e3c67d8013062a00d4150881b08ea016413181b905de09cc0fb81f104221bdc2c640a780fe008c019802111f2135c0d380a6815700f4019802104261f0475840a78066008c010807f025623e426b8fbd171a38dc1d88b931c362e445378b8f062a0d0c01a802f07ce0a8402c87c10f8e00d407b80330046004c01088f9007a005c017865712760cfc4678b2b1f020814261850d091a0bc45ec937503161bdc0ea4059805e00d415080330046008403f812b11f2135c01e8fbd171a38dc1d88b931c362e445378ee3062a09e4787827b23be084c0de843b0066008c009802111f224ec19f8ab3119e0d4c42d93a2802b00cc0118013004223e401e84d9002a016403f87cb025646445c68ee31c6e376419991df1e1e27b479788b71f763cac4578519011f36d44f84059804600cc0098015004223e426c8473007a140c5c98e1b1276233c19f8b9114de2e346ec8ee3006a00bc67082a10d9604ac1998f070dee47aa00ac03309b2008c009802111f200f400a804d00b2140c5c68b931dc638dc6ec8e1b109e01fc3e5812b066613747dd8f2b0a360d744f8407f805e00d46704059805e00543c9804d002e00d403c803309b2008c009802111f200f432b80f70506013c2fb810b05421f2c2cc80ab0a120c1c0aa8b8f171a00dc7718e371e4637643f68f0f23be0ccc79783b10c324b7c7dd8f2b0376356c6b488af05ee3de4740895d00b101c601980210fda3b947de40158066008c00984d9007a00d40268503172237ac5c68dd91c6e3b8c5c78cfb004223e40178ce105421b2c095808f07961fb419988b70772477c7dd8f2b0762262c0dc8a9b1ad2278417b80151ab64b0c02cc2c11591013601a802f002611d41504035806a0132029c02f0f261cac009404d8042) (ReplayFast.packedGroup 6 0xf521ecce3323390f3e0ba8c28878b2ee423689431282054c4868163252a170a117cc911b8a27d48ad4219a046324443985510ef108560c586f703f105062448461251211b44a084cd00123aa2017c02f00ff11cc03f40ab8f7a251a049c6fd1a4101d67198e608067032c958402f9aa2032c019802f158e02ac0ba80750196061495084610a0e132c79384a11282306c61c8c4319f62464124815f012619d2055c0cb185101d60658f28805f00cc0c280cb015601d401780cb02920fd40a08b8f172634e47298e1b01fa057c302893e80eb02ac0198185019601d40a4821502822e3c5ca8cfb200a34e46fc824906ee03f4401873d092a348a0a0c4610a0e142c22e8ee70922123c6a1824880eb1ca41ed80ab029a00cc2788141183201d428842158292085467d90051a7209241bb80fd092a1d046914215971e30e45d18b0e815700cc0c280ab0f763ccc25740ab8066070c1ed80ab125a050403a84f10a2235b20a0c3db030a032c0018e07100e13246068919098a1bc47c740ab8f7a0f4a019c0cb043200cc055814111ce0a5c23a8215263e4a84230850909963aa210ac21508a90506325833d045e29fc0a0829709924a045c98e5302be042c3e684bd0c7d0cae5528712845f13645639281052d050653f84b480670864065832b07b200be28684f111ce08bc01783db047225046e28c43079e392c0a08032845f0f6c76f82fd199a0f1427f84f510660e2c45a89d305961014007822f22b914361ed84c904363fc425d82c909c2055c23a857689e30f6c2c984c59dbe13d426243d9819605241ec80cb04320cac1fa84f714fe13cc6d443f597720fd2195c21906561ca427844ff87b61432278c14d09e23062195c14901960cac1ecc8e718d90cae10c80cb09fe192c19e814d0c7a144c195850f07b1144e658850f917e08e210cc0cb1e52086225bc941128605d42504219819612dc2578e5315722e4c620804f043229fc2898e0b0a1d144e1ed84c91ada3fc4940851189760b2427081568a1f0f6c2c98edf199a3044279c9f5047108662578ab918822b846ec8f231dc6136c36d88f51b7e279c9ab817502a622dc10c44b7896e1ca4279450d9dbe0f1434d84f589764c8a279ce4d14fe12d46b684f189764e32270c3db2715131666684c5110e1fea262cedf07b6101483784c387b610147148357013e0e2c1658102896f032c25b8e4d14fe1f7c32584b50992359408590770c7a12f62a88553154a1c4c49544b58fbe192c51d8d77096912de646892c896b1c4c07f85511255004e6d18012876f0edc00944a78d72004a0d9c1b30025126e7e1801287a70f4c009448d9d5e004a23dca5b002511e6756801288db3f84009445593de004a229d015002510f65b1801288773e9c00944379bfa004a21acfd3002510a63208012884f21640094425a592004a210c8770025106e7208012881b256c00944039c92004a1faca3d00250fce6f2801287af37b400943d19bde004a1e5d19700250f266a08012877b3e94009436b86d6004a1ddcc2700250ee66548012874f42ac00943a58c92004a1cccb0b00250e5664f801287271d1c009439197fa004a1c7d39d00250e0e612801280db01b4009400b8016004a1bfcdab00250df65ab801286e3238400941c38386004a1b7d0b300250da6839801286cb3e7400943619ff2004a1afd04900250916122801286bb407c009435b95fa004a1a7cb7f00250cfe6fb801286430c8400943399156004a19ad35f00250c9e81c8012864720f40094319a44e004a187d21f00250c3668c801286133df400942fb93b2004a17acfb500250bce986801285e3432c00942ef9226004a174c8db00250b5e7e4801285ab3c44009425384a6004a168cc0b00250b065d88012855b2bd4009429b8536004a152d07500250a2e8328012850739f40094281a10e004a13ac5bf0025098e68380128207040c009425fa06e004a12ac6710025093e3358012846b19b400942319a5a004a116ce11002508a66288012844f2fd400942238726004a106c5c50025080e2e780128197032c00940cd819a004a100c5cb002507fe2e8801283f7171c00941e78b9a004a0f0c77700250776287801283b71dac00941d58b92004a0e9c59b002507463b38012839b1d7c00940c18182004a05fc0bf002506b62cf8012817702ec00941a98a22004a0d3c59d0025034e069801281a3034400940c7818e004a0cec5130025035606a801283371dc400941858ee6004a0bbc8df002505d6468801282bb23240094155919a004a0a9c8c50025052646c80128287176c00941358ba6004a08ac5d5002504262eb8012820f177400941018ef6004a07fccb7002503f62ec801281f7359c00940f78a6a004a07ac8d5002503c6009800b07d23a14760869a81731efc61e40a7804202d485d829680470b145998b108043004c0118021014e039458e8b93180e02e40658773211a201c00180eb8a0e142c12584d10996102c74340d7823a3cba059c01301ca2c1c3af876b180e000c40280eb15ca36842e885cd01ae02cc2b981f30d860f52075c013000627bc0b183d501ae0c62074c00303f102e60118021014e039460380b9100e02f6001828e8173004c01180a701ca2e4c285850709960a3c2338f65017223442e880bc81cb004c7298e1b1baa3f1c4689392814f))) (q (q (ReplayFast.packedGroup 6 0x4b407c850b171e40141bb837b056a0ef41568b931ca62e446f58b8d1bb200b426d8093053903e6648891f019a3bac19e814d0c7a18fc2dd92d9117e15542c5857f0b120a4c604800b129a208c352909516a9024e0668159195a360457980f904da06ec75489e5069a024a096c01f005e01d40168c97025a0a4a0d7cd5100ea00b411781af0525054646b90051a720ab41bb810907fa0f1c0d38374805f3544143801f02a204040658075005a11cc5f38b8f17222e4c6e8827d1ca6088c0178c971922056418e810b234d00be775833d005e38cc48f814d0c7e15547ae8c08805f032c00f810117ce2e3c67d824b172209f4239802e850f054403a802d1aa208be065880882a335440168151192e11cc5f38b9104fa38cc6488dc520a506be2398ce882a301d414940f983e20b3c0fb4075803e01d446b80f9006901d6016801f1522054403a8d51205a100a0a8c02d003e066c23c84d90a123a845c98b950f5e1ed47298df902220c3472f83d481b3235c0808cfb200a37446cf82b722120ddc1a7862501b104b646b810101962f9c5c78b9319f640146e88e5304920ef41a7815924be1d0c5899274813f3bac5429312805f324444e8abe802b38cc48e815106b2027c00a838d059a05ea016c02d00fe3542016c02d05260a7423a802f017b1464285402f9dd62a149898a8508ea007c08c84d71f2a4a045e48b91172637ac13e8a6f1ca632442fd8ffb11820b640ac831d113a02ec063843b16ca31644aa86d4805b007c016802f1aa2033446b80f902be11cc1ef8271067100be01680cd003e235c07c815f021600bc48e819b09ee04b432687f10c7a166405e83f4825b033446b80f902be042c0cd92f907c632c41a1837716b22f146fc80fd0c06200a07cc19b15c6394c6e88b93180e287c28589bd061100be46b80cd03363f6c2858b8f172634e472980fd1faa057c2cc864d1c2e22ca016c02d005e01d407c8dd71aa103e627b8520805f007c0cd888f1aa2007c147819b205d00b600f84790302354400f8479033600b400f802f1ca62d1c0b083a1063900be60380bd061100b6703828e803f00b400f905d01f100b601781af097e00b40968a7d003e193470b8c9110fe27d451a8a310f3a1e2c4c085510fd61e6420083ff204613e414341af803e033479483848357147c90d412d805e007c64b829309b203e4239848917222e546f5827d14de37e4088828f082e43ac074840f07dd045e1bd837302aa0d1478086a68223076c575401f805a00bc0d78e33097e007c53e822e803f00bc0d784bf005a007c09680f908e612245c88b93172a09f47298df9061a06ac3dc851b1f52103437183d502c2044408b8e94835738cc03a8c911bae37140a6838b03560abc18541af805a033400f83df1aa103e60168d50803f00b401784c9003e0efc71984bf0a4624741ec81af192203e47c64523805a132400f83bf0a4200bc0968523181a392c91b42f9967e0be2291c7b912360a3a290ce33123e05348ce45199726394c01a4517800607da1dfc01f070b00b40178d51051e0cae06692b0803f1324096802d005e136c6788a7d065638cc5c5807507b2054400f8c908657133426980cd158e03342308b6f1fca1342096c02d1aa200bc545829d052611cc09692811d3e2e4c0668e531dee01d2096c02d1aa200bc3cb8a8b052611cc26d832b1ca100b6017802d025a310c48c8e4b070a4a047f74385805a04b46218e4b005e135c902412d805e0e14016850d025a0efc14791b109a34e4422a86ef17b2073489b4455900a201c3d88516877f11d400192811c0e3ea45c881cd03b637ac5ec86bf03ed04b61df802d070a00bc26b828f0996134426b850d17d611d400192e50a162e445c98b951bd629bc7298df908aa14644038ea9039a1f4435f86bd025a07d2286c94302ea4e4a25ac50d10090efe017802d192e0e1426c828f096a4a02016c02f005a0efc147451f8a362ffc28c451b839a1aa228cc805100e1eb43d9851783b62f621dfc3bf2036310a1dfc5190a2e00b41c2830d08da250c4a0816102c6054c05d81ff198e3d847a583be887310e44e34519805e00b41c2828f0a2711d428584b597262e5470d8df90a2612d228bc02f005a394c5c992048a27000c48d850d900e076c11044bd9726386c02743f5900e34ec07e402d870a12f4063850d195a00b45ca8df927220fd2016c02d0a0d14360b08e79005b12f406383850a262e546fc9391005a32b4138850d0561144e25e80c70d9a00b60178385097a03340b084db0992394c55c8b93180e310401687bb100614460ff8942897b12f40b144ff87b6249427f914687eb0ac40e683f48a1f2e546fc93911726386c3de9125096a10340e68bd88a1b10340e683d4897b394c5c98507070a394c603939117262ae4620802f0992136c25e802d24ce1eec3778803039a2f64279c46d09e33acc4a0402d925a2f9c01644bd95723104027402d87b612fc0164385805e1e5c25e838514fe0a4c19591f2897b0e14017829309e2033425f879714fe12f2278c38514fe00bc3cb832b02be131414e432b8216046c98e87df0c9641dc31e88230aa60caa262c4751c9d12f62798a34870b00bc1c28293005e031c14e84db25022e4c7298e1b09d212d69ab84b4870b00bc149802f070912d64a1849182ea054c69043f583b6) (ReplayFast.packedGroup 6 0x2bc185848a815f03945c9846125420b5455c8c41096e3c9c26580ae86173ca4003c403003e0c2c010809302c6095c1e48ab911ce0f6c25f80e7188248e426484f71d92131c00344038616007c85d829707870614848430b8126007c85d83c30df2499c1858c2902920db625f836c878742ec14e830b82c6394c5c98c2902a605d4185801f02c6394c5c9928915ca36845718cfb18522b8412b885510ae15d4285819d040209247fa850704c20994558436d800e1682185caa324f5024e049807501960a4c07a89431886392c03a80c70d9a4cf2049c0f5003e1be404941b589b611fa0d8ce17036905a669c8427035a0452054c2c516721282046c19f147100e61258673020d007e00f80391c6101b63238a87097e000c0b08e591ca61d745c984711ad624544544039811a032c0668039097e007c0d88169053a2e5c441806d03aa0a3c47c84d70151075653d8adb2262149a036c01f007206c404680cb02d20a7418580cd0a4201b408d87bb03aa42e47e78bcf181a146c40181fb092502a63dd8fcf179e310c0548c1683ab29ec5cb88831b0e14920b4c1b10616023401c801f02d20754201842306da04743f8844c86db11c400180c723520f0c5c9836d1c3611b2226c4c91fad100e001907b1ca62ae46038c4108da11520eac169036200e404680cb003e03fc9b2829282d300e400f81b114f60c2c04680cb019a12fc0ea800304d613dc2118169181a100c40388050eba1eac3068d6b0abd09ae00180c7017611c413581db039a1f8428b8b071bd6394c5c88c0502c220848d441d58f2e147a0d8c08d0196075414781b1011a136c21acfcf181a310c288912483ab0c2c04681d50837000c0b48c0d1886100c403880526ae11b447481db08dd075604680cb019a00e425f801f15121c7c3cb8f9916be07541494403981a310c40381ff127d0f0e2848e05172607fc9b641d591ea1f5c5e78c43098202a60ea893e81170d6404540398072007c7184039811a032c01c80a9013a0f0c147409d8336000c701809c81530c2c01c808d01960a4c4b7829c813b12342854039811a032c1858039013a02a4226828e8153046c72b80f8813b00e404680cb025a0a4a01cc30b013a023406580c70176007c49680a903360f0c14784710006201c01c8e588787023418580f5018e0dc61b8933d070332b41c0437181ea39d2135c4710006381472c880704d60dc2054c71f15061f7c32588230f221e142a88ce522321adc504409d803e38c407a809d192e23dc26c893f18862464725830b0a1217b424d84590869027604e83c30152100a1e1c09d06160f0c04680cb018e02ec1478417833611c40018e59061200e6749803906e3303414c8516813b02740d8c08d02bf032c14e409d811a032c14980f51e1a031c48c8e4b09d2186a046c01f1c6206c461084b506e20a3c25a81b1061612bc00f811b0f76499c0af8ae11ca62ae47918b93180e310428d880308da0274046815915460e021b8c01f06e2105c25a8b9703620c2c2578a7b030a0fbc27b806d06ea239c20d406d89ee2e5c53d8f050a3e33e453889a513421c74036441b829233e43d58e1e86eb05240c283bb08360edc3d987ad06e906c618584af082e0dc400f85190e4a13bc29081b11e760a3a0d8c1b10349148649685210a4b1e2c28f44ef803e105c257830b0a320dc42928f290fe240847eb872514f613242778f511106277438b8ce5067e2662292c52503861fc427b8fd68a4b24b42908a7b1a9a1d644fa8edb133248ca291c4f5146114863928a7b2232220c38b451f94f64a4c6a64519800611c41df81631d3e076c0e68ae51ca637ac60381f7100a1afc1378a2a88ab20143db8455272512be00f8371082e12d414e830b01fe0a5c1f7c4af0236394c55c8b9318820bb4236809d26523dec26683ee896b4ac418543ef9e4e3aa4415800907dd10b66728d7c81ff1c7c53d87df0c96208c49587830aa2220c8988adb13ea03fa20bc01f082e38c220ec003096a186a20bc30b02c62ae4620935708da394c5c98c2302a61592207c4bb183110064dc83ef82a624fa1efc00308e2071a1ecc8d70336041c3fb8bc68787066c07a9368877f000c7f3438595061f7c196879110450dd6343870486e3007c03a8e30869b34e407e4339928603d40808c39188633ec69c8dd11c9611ec12480fd1436141c2858e0f013212643a18338867b046c1b84339885a389a185c01f1b610b3e00782fd02f90a1e0a2841c845f0f6c76f83c31ae6365a089ce1b0a19043607a819b00063912016c1130c35007e0868475005a007c07a8e7682273d2c08941af80060c22089c43b02c5043600f8287059e00b400f80f5045e0a7406581af09b602047bd8b8f022604341ca41af859e007c01681af045e0a7490080cb0c9603d43ef892d05ae0b442cc863c835f06bc167c01f059e066c14b42cf852e08be117802d003e03d4722422f803e08bc143c19b02020a72117c02d003e03d44a18c39188637447258a1f137a142a0d7c02d003e04b608d812d02c1056647581a70c2504b607a8c2281f3066c8a140938336391203ac0f5185101064f089e30b5500be0cd8fe6805b35440d7801f005e235c066807508e604b4648889d01f2142c5c78cfb200a0ef41bb802d020209240208113195500b601780cd003e235c2398075035e)) (q (ReplayFast.packedGroup 6 0x32c25f8007125a035a096c10d0193032400380bd00ea032c09681388193001c05e8075019604e49008075018e02f4496837f188624647258161021632b47558507080e1b9a03ac01f02c6394c6038075079e095c06492670a363cfc0048cf68193032405e8f29003e30a40a9825711ce0f3c0b18ab918820dfc5728da1121a0f1442a886d034901d60648163157231041bf80751ca62e4c05e822709ae250447c80070e46239c0d28500844f001c03a80bd0192058c55c8c4106fe089c1f7829c844f1c8c541892d03ce08ec1968d8b044d08ee3918a831ada12144b88a54844f079c49687df150636142af8ad11aee27e459b8d6a80eb032405e80750a56146203ac0c912de02f4003807514f6032411383ef0f2e12fc6b5808d9b22352c046410991160422113c0bd000e01d453d892d05461e5c25f808d1b21086e4fb89d481933ca4064420da1da248406b40c9817a001c10d8a7b041a121c064822724ce1b7c87687591af5089e1ed800714f6121c0f2814b028a26dc00790ed0eb20b2c4fa8dc510f20d043158d708437083406480bd01ea0a0410d8c231a25086e00381e518461bc2106c0c9017a001c001852b00ea058c53d8e53180e201c3ae8185097e35ac0bdd13101af43b44fa8710819302f4003820d0272007c05e80c9041a05ec689800721da079c5708f23023223e419483d109ae38dc06b8e5317262b946d08ee315c633ec217850104a20fe410882f283cf27d454189210fbe113c88c84f51b161b3a0bdc0071506079c876888513ea248c76d817a841b032414e80c9017a480419e80f5000e0b440f241e7836a25446b641b58fbe24b411d4139897e1e5c5419133146903261e7807502c6394c5c98c2904ae054c79488e7000e02f406488f10fbe08ec2648d6d0a1212ec7e693cc819312b441540bd89b602f421a80bd003e058c1e78e531572301c62091251a1a076c0e686e117b20f542008138817b02f464680c701960a7426d91a908e22e4c0da8e531c3605d40a9827f02c102f664b800707b6005c64680b5019601fe25f8190805f0f6c7d1862b1961005e07a93c4802b354c003c015005e1ea405e801700fe007c0038473019208340f39199176a24646ef8e4b02c20c741d08488841b001c239801f002e01fc37c88071cb249f460683a11bc103269368007802e01fc00a8007003e008406480b5212100be03f801f01960f0a00bc017019a49b400b80cd00fe007c00a8021001600bc0b18e531726301c20e828e82b7086c02b8ebe805f001c1f1802f01c201fc00a801f1fb208d4255402f802e0334017401780fe007c37c8015000e38cc0ad80b50196005c239820d097e089c157831f16922ecc6fc857b03ce4232106c01f00fe1be4816830882b749b40038e3300fe007c37c8015005e038471d82351fb2353c3dc8805181a24640ad810b128a3062017c07f005e007a0a3d15f0af101fe00a807f052503c67198f8c816334944c58f731721029e719827080ff01fc00a80a7003d005600a8147002a001c00f80f101623ca406680c881e3005407880cd1e5103c600a8c97000e2a145e48ca70029016653e83e900b101ce3e38678807f001401f933a802b007c00a80c701e211cc039850b1ca22e445ca8cad1b4237e415881e7233103c60038015019a38cc065820d01e20db46b984b91dbe3b04744436d819a38cc185c0cb019a089c2d082cd0ed1057e05d801f01f703ec2bd40f1803e467c039c20d02be005600f801508e6058c5728e5304fa36845378b93180e0c741a880f10df213449c889c715f24a249b04015802a001c00f83e306da03841858a7d1fb235b403986f9046a1fdc60688050f564132185c01f233e0db40038fdf06150db600f80f1005f1be401742a980e215ea078c01500e7083414e4015855249b4106800707c60054070830b01e224746b6836d151621d475f89f50f3230446c5807286db24741f180e1110205ea078c007002a0c2c08d83e301c22a2c00f84db0f963594078842b06da11a40ad8ae115ca3b8c6ec8da11b7e0ccc13c91d504222dbc75f8fb3113a2f640388c6286db136c08d8f3881e313d400383e3080a0d5c837838b01e21a8c25484c286172a2c1854015841a001c646836d0236005422e81b30202007c0ad8ae315ca33ec6e88da11b3e442415583fd1e2a31c47894015802a0fcc6a440158236056c7298b930a0a132448e83e31d7e3714658805100290db6542830b87c63f12155c01f03ba06745b791c31b0211ec831815a841b0aac00390bb019a38cc06580b5041a2a2c3cb8b8b097e3b2c51a822700d240a2106d0bb000e0334719820d098a2a1477b827085ab38cc25f8c7a841b083426d8b912501083623a80cb018e02ec00f86ff1bd636840fc85fb03ee06340dc8e9515e615ec10181e7041a03ec7a787c313c6383c3a28c8284e3247c3288d2a815f07445ec40939d523c9c55182e90077069c07e4007800e032c01d8293000e007c37c80931286391461d81e71ec500ee00380af02be007c01d86f901264e0c99e82711b95024e00f86f9000e07fc10189088077001c05a801f004202bc04980e5180e057c37c880703fe00ea049c007016a007c01080af02be1be485c801f0126001c05a8021015e032c066836c815f001c00f86ff0d1a2ed46218f4d0406250a003d26d000e) (q (ReplayFast.packedGroup 6 0x7c0078021016a00540b18ab918820dfc061803e802b058c55c8c411ca62e4c2758bed079e133c233801480bb079c876403f800e003c442805c802b349475489b91281003e00780cd1e520052012d1af256e340a00ac0a70166005400780cd003e058c7298c0717262b8c67d803f004a375c00382ed09d64ca426484cd017a3c9c8d79319030a09a412440bd9ae236ea059c00f019a007c0b18ae31a72401401288d703360f641bb828301fa07741e388b0804b003c0668f29001e03340b18e531726141c0038025151200fc00a8dbb10fa27d43ac8d871b161692053c0071aa600fe1e4800e807b07747db4025801e03347948025001e235c066803d02c62b8c7298cfb200a34e45c9837b06ee0ab4053850108b20a7400780cd0202442401f40a7807a0094053829c809b0ddc07e83930099029e26984cd001e03340b18ae3200a0ab446b837706f634e4080803f85560daa01ec007004a003c0668d53021e013c61c80d90539009600788d7019a007c01a8ae315c22b9472990051dc636845c980250232135c7798ecf1f5e3d9422d847101b607b437a86e904f640241394025801e00f40038d53001e235c066801f006a2b8c802837b1ca62e4c5728deb15c23c8c23882ad077a0ad428084cd09a61b9c5a283fd195a2bb46228c71007e05440ee80251e9e07c40fc81b9037a09bc2b783990c21009600a800f006a2b8c6e88d3919f6235c06681011b3e0094048c39313e500fe00780cd003e00d45719005055a394c5c984710a02134c2668b45188a2bb45b784c911ae0dec15a803d002a24745728da11bd6374467d8007151a19446c289df004a0e1436f871501ba1cbc1b24025800e040450e847a802b0cd4007c007003e003c00a88950166029c012808d0232135c01f907b01962b845728e53235e12fc7718e371b42301c04880c708b2119405e8dbb10fa243c4fa89eb146a1c443f68e8b0eba3ecc24a821d0ffe3b4c81240c7802a001c0078895016600940c0808c81230054003800f112a02cc012808d20f62b946d08deb15c23b8c01f80cb018e02ec26b8119014e11c400180e90a2e42bc76e81b91d161ec40af403f800e003c00a88950166009404684d70232029c00f816315c22b947298ee31c6e368460380911b7627d406b845908ca03c43dd80c90fda3a2c25f8fb3146a1d743ff86ed007e125410e9080807f2da41fe8afb169a00fc0e540f1804a02cc00780071b7627d443e80f1097e0752078c01501ae119422c801f02c6394c6038ae31a7233ec05381851d4609242f2820f04220d745b740d7804a02cc0078007002a058c7298b93112a1f9c04640c9803e00540b18ae11e46001c0078895016600940468119014e1eec1af80911ca6301c71b8ee3030a3a8c61587fe812300540b18e531726001c00788950166009404684d723510236719891d1f3636ea012c0a70166001c0078015112a024405a80cb011a1b7c001802508f20602012c0071c6636ec43e8dc501e20814744838d1ae6111422882dd13421aac012820a811b024406380a703360054403808d1cb10246003800f002a2254053802b0336007c0b187f71ca630345c98807271e3a8c17686ed012219e2053c0a70196032414e40bd81760ff45b78b4d126a10ea053c0b3000e003c00a889501921c8c06b8dbb121e27d405384570236272c38e91611a05029e06b80070192029c3918f950166001c0078015112a02f46dd845713ea1d6408dcbf11332277206bc0c9002a029c77b8ae51b422b8c69c8cfb01ae1164232829d0236007a06bc0d71f2a029a06bc0c9002a007c0538ef715ca36845718d3919f6035c22c8465053a046e080910905560bd42ba853b0125035e053811b1d9e003c7198015014e3bdc572827d000e36ec18e8dc505c2273a05ec00f002a3bdc572827d023602f2064c01512de005423880a71dee2b9413e811b001e02f60038e331b760c746e282e1139e3b3a053c007001e005444a80a70232135c05e80cb1f620a7205ec007001e005444a80b30192029c83d8e5317262b8c69c8cfb09ae02f414e81012212367c1248d1b20da083c1fe82ab176e041c08a815d0b5503260f38dba817b25bc00a40b389b615740078c971c66001c00a8895014e1ef41e98c8d016a031c05984bf237502ce3de819b05de3cdc046c0b318190056007801480eb14ec770406982022e02007c07500d2046c77b8ab91882003c3dd894303fe3cda007c00f00d23bdc55c8c4115ca09f403a80cb018e032425f80bd000e29ec3cb8d6b053a11c40468ffb1182365421d8490811b001c53d808c80d301d406580c7001e032425f80bd00d209ac06b88e7263a2b0206bc0c9000e111c8d793db12da1c5c0ea406980ea032c063800f019212fc05e800714f602d43ef879703ce35ac89888330abe267468189f913ee1c5403484f907fe110c5be854080d329ec3ef8797133a340c4fb871513f235b40cf89dd0832218c12d831b00d2051440940c981ea0dc2059ce4b0701003e03a80bd0192003c27280b301ae039414f40d7819612fc1ed830a8167032400780f51c3a03e2007c075019602d405e80070166003c06b84bf0419035e26b80f50739003e24383db03ca052c0a2800f136e0b2c11783408167007c0648075017a001c001812d14f6035c08c80e51cb22e4c05987e681af) (ReplayFast.packedGroup 6 0x1c332413b800e193a09cc0070cd104de00386668263001c32a412d800e366208ec00702e1046e0038d368233001c6ab410f800e158a081c00707c103c600383ec81df001c6af40eb800e35d2074c0071b9d039e00383e481cb001c69840e3800e347206ec00707d5036e0038cba81af001c77740cd800e3cc2065c0071f250326003813e818f001c09d40c3800e339a05dc0070261029e003816a814b001c07140a1800e05ca04ec0071b99022600380ee80df001c0c1406b800e335a007c007001e3342014c9e113ca2a72007c007004200c4014800f00d6116c23388f5020203d449c8c39187637446d08a1b1f2200f44b9406b91ea136c07a87a4801f001c014800f004200c407a84db00de0f7432982eb0ac601ac0448359013a028461c837d02fa2d9c76f832509f6127479840a1800e00840188467020203d469c8dd123da349c50d8a1f13ca3d945de8c4f0b5604d40d481dd12d102760038101004200c426d80f50a0a2e3c5c88b931a7237446f58e1b23da349c50d854313ca426c37489af07aa04d40d48bee801f001c010803101ea136c037810100c21f2c47a8939187230dc67d8d391bb20054007899314a501be238847e80c3001c761813707ba4e244504029800e199407a802925ae001c07a83dd05d642840308a6511ce2f5c143849d052900a6003802101ea02d4761816725ae15546a682d719fe16644094021800e00a40108ce680db001c6cd402180da2a440cd802900de02748468c0d1c96404c003806d033600a40108e071b35008600380291b3601b4548806f099e13540cd8029013a42346018dd10446301453786f908ea3d8401090eb04120574553409d800e0fac73092e71b3501be003802900da366c07a819b08ea000c66f852f180a27844f184de80db001c6708029805201b40038dcf0336136c703406da37e00a2031c47500a7000c6ff4029800e00a46684045800e3ee201fc1f7063a271c0db8ec48053001c15084db08ea14145c78b9114de00a401ac6ff1ba233ec08090eb001a27244e38aa712b2261c0ae82e91e4e0b6c884805304b100a608084db08ea14145c78dd104462e44537827d19f62e54014803f006a354464890eb1182227403480bf01a201145b28a99130e0c5c59789c108220b1a01fc10109b611d42828b8f1ba2088c5c88a6f171a37643e591d521d60e240ae8d21007e1cb48f5403f83a6096201ac0070cd2485409f891f102a18fc2c585550f4500a6014802d800e3342014c007054203d408084db08ea14145c88a6f21d6321a010c49b219d007e374936a802b001c08080b51d8600dc5c0400f800e02d47618037051500362319096801702fc6874007805a003c1478029001a001c0668015001e007c005818520be0084232803f08b200d42758ae31dce33ec971402980de001c007801f001600a4010400d805a003c1478007003e003c00580630041001e006802d001e001c036828f007f005400f811d02c2394c60381850cb20972003c06f002a007c0368235001a001c0658029007e38cc115406d805a003c036828e80df003c016828e80db0034031c01f002a003c065818507a6058c5718e5319f6301c40386e10dda00a47f58a2a8053005400f81850196058c7298c07100e1bb45c983d304424aca006c02d001e0a3c0038d53002a0614006801f001e008405a8007005a039458e8b9301d50036016800f051e00341ed8007002a007c01482350456003c01080b5007f00540c2801f02c60f3c7298ab9180e310432c84f0805300b40078007029a0792006c0071aa600b4007828f002a007c12a8063001e053401080b5005a0e3c01f8029136e01bc1e984eb0142029421487ab001a132414686d9276d00a6007814d000e00b424384ff081e00a2031c007005a121c00f800f004201b40738063067501b600a81851d8d00a6007814d07b6001c0168487003e008427f8c1909060b240ab802909c20a1c081402d805a00d47298b932576001c6a983c9005b00b4003809d14f6030c23880a7002a000c007801f01760e8c03682b90fe240842848e011d950276053809d0029030e053802d002a000c00f800f000e008405a81631ca6301c0618a7b1aa602ec40384bf0eba35ac65c802d000e0054001801f001e008405a81631ca6301c0bd80c386120052053c0a70656029c00383c91aa5029e016800f09ee00540018007018602ec0638a7b097e0c4440388050eba1eac6b58fa11a9627d405340c78186005400f819b238d030e016800f09ee0054001801f000e00841ed80b502c6394c603880701761d740cd80e714f612fc91c8d6b1a9500b600a8003018e00b426c80c308e24ac48d48fa917222e4c3d787b51b42394c465815e8187030c063c015006a394c5c98c07083900b60168007017612fc06192b1016a492c06192b108360052061c0150176000c00f800f0042030c0738ae51ca600dc6f58da11726301c6928807100a076c0e687b51eee145c0f9857b08ce1a5205dc0150006032c0c28fe6805b0054001800f03360c2460689191c96030c1df802d061a02ec20b40c3801e007c0b68020817b235c1bd40338366294452989e508663a1a00ac00f052e003c1498033002902ce0b4819d03ba470a053cf6f15a100560078015052d00fe00f800f004202d407a8338802b001c6a9800f0526))))) (q (q (q (ReplayFast.packedGroup 6 0x7d2003c0130f7a016c003814900c20cdc0b9406189b6143c94080e880b7004c003805b00c2000c0364061830a03540a48807048a300c26a84cf19f6401469c803906f5016e00981c3000d007606a8082800f040c0078007003a03cc03f402383ea063413b401d802606147638007001e032400e802309762b7a011c0610206064200ec013054e00c2003c01d0186004c00e800f004603a426d80071cca0312014c24f0471008e25f810301e63e346618833199a2a5406482851f460d5c06180e90f7a29d44a98cfc803b004c0c28ec7003a004c289806c803b004c0c2800f09b644947038c0d180e392c70d8505003a115c02d81a50395007609d80288027003c009801c804306b401140138042004c19f4021801e00740ae808b001e4f5c010409b8a721ba40de8b788043040c064814500c205f4010810f09ea0d6476f93891f45022e00986fb002600b40a2816102ba11d42828b8f17222e4c67d8da114de386c9ab80290dfe0f34875808a805301e40be80a5011200a2045c1530af6080c1008d5900e101f60d691df024203b2019d09b160e3db47c283cb1a1d00a608182391282371416740218192040c142817d19863e34087808b1065007609c8a8b1a9d005e026810701fa2d340ee81d316e9004e26d815c801f004c00b84d9001e066c75e400f801e0404016400f801e005c26c8013120e235c00e8029004240146e883bd032e286c50f89e113ca00cc5c68b911c6e09f44f6830f1d0606cc4b08b65062d00a600e8013001e005c26c890711ae116468d8b8f171a2e448028dd11c6e09f41de8197143627b44f08d0f214d0076009801709b2003c46b80211ba200740198b8d1726376470d807d005100ce8098016803b003c46b80211ba2286c4f18a1f1a72401400e83f70066003c46b8017032e004c26c890706f60bd4083819d03ba0b145978b351c862a64625812915de25a2010c021002d01f655382f10f8a475200ec00f11ae007403e90051a72374450d8a1f13ca037c01988d7077a0ab48b4809a81bf007400b8013120e346c5c68e3715e204ac0ae409b820e34449bf401d801e235c03e90051a72374450f803301be007203ec00f002e136446b8b8f1872140c0ca817e80670354016401d86f6041c41f8693003a026a014c1951aa5005e00b819b03be00a4036814f00fa00a400980170f72066c0d1800f11ae0bbc6018c0d180234e46e882ff1c96376450d850513ca06cc0198e87120210c413d812705f60a2a03ec013002e1ee40cd81a3001e235c37c87fd1806300469c8dd11bb2286c50f8e6300fa47544ab82f11a423d0c27181c9086e0a2a0a7c02909b601b2014c00f11ae004c00b819b000614bc4f089e30f720bbc6028a6f029e00a46a9414f800611d48f5401782c2005c0e0802c806b13540a7401782c2005c6a9802d034600d40ae4017802e05720d1c1a30336075c0efc4b3240601b20ebcd510026068c3dc819b001e235c47a837d25ae30e46208263200a34e46e88df9084a36c405e88dd081a097c00e83d68347068c01681610383040400780d50026235c95d9229020a2e3c7258cfb200a3744124824b017a0ddc8f68a1f092a025c34b82b51e7a0d545a68be10a8e0ff45ba81d706321f140e086eb16f5068e0ea81a31aa1075680181608347004c47a8c1d06f9065e060834706ed026e16292910a39008e090861480432e3c80940138042004c011819b013212cc036409987be03a2013c37701fa026c9d24023805a004e00781010132009c0098021004e008c5c792bb00d902660ae80278202003c06a802111ae020426d8b8f171a04140138cfb200a34e46e880231bb20adc12583bd072e041c07e8a1f04be1a5c2d589af176e2eec3e48bf717c224445df81968047040400780d511ae401469c8dd106ee03f48f6834f13ca348a010c0230042030a014c00f0336235c00181a3075214bc2538e0511de00a2010c02109b61ef470482ee8083381c6a940238042066c00780410046004e8098b8f172a004c6fc8003100d008e0208021001e03540cd88d700da000c40383f50a5e300c4f189e519f6401469c8dd11a46092c12491ef084a097c1bc8e0f0132008c11241a3801e066c46b80030752290429740418042003c06a819b11ae1ef40138e2f05de300c67d90051a72374412582b72212109407e834f1c1e006c12f8d2300822e0c1bc402182ba00b426d80211aa2354c0b0803589b611d42828b8f172229bc01a40218d82003e0108031034611c400780031cda0c220d1c0211aa6068c06180210062003c00191730611068e0108031001e066c07a80030a5e0c246038e1b127229040d1400f805a003c0ea8021151a067c01584d90062077c2388505171a3b8c71b8dd902ba241c26c87cb02561fb47878a530762216c77041df83aa00846a941d5801e23dc07a84d91b4d04f609e820f1a1d003e010814b001e04e47fb400f801e0572003c0071931072e00381de836f001c6b041a5800e3b0a0cfc007101d00c600380308307001c1694181800e14ca0bec00705d50156003805482e7001c8d64171800e29920b6c007242905ae00389a282cf001c8614163800e44a20b0c0070541057e003816682bb001c6704151800e3672079c00701e5053600383e68297001c1ee4077800e01da03cc00700f105160038652827f) (ReplayFast.packedGroup 6 0x34033807f0002003c042818100d9019e0008067000d021609880e7123e3ff203fc07f001a38c203fc087010a000403f810700d9021e003808500020034718814900fe05cc14782fb030a021c2838b8f172633ec8028e1b049206841bb8a1326ae025c24a93a4810f00340008e31000e021403f8173051e052417d8105030a13542678b6f07720e4452482210d0e0eda03fc001029201fc4a1408580020034003803100cf11c405280c3010a00060068007001e057426d80670002058423891a9171e2e445c98cfb200a37ac13e8e1b009e00b4043854301aa08fc04782d9214e02bc2ef408f869205541bb408781ce4622000c00f001a057426d8a89000e067c018847123524ecc3938b911726239c47488ef019200b40a58deb04fa386c18f831d08da0b844158f8f1f462ce425284fb08561df400081b90a920b1a033c00d02ba136c003816123522e4c70d8067010e38c40a48194810f003c006802d00ce03540ae8a89000e136c0b091a91726386c5c88deb171a37647718b8f200a33ec238871f028a38c40a481a106ee24ec47488ef137202743ae81d103c2208c1ea87ab037a021c35a81f6810f03540a48377000e011c1de81a114a644b452788e9012a125c9d24067801e0034544800702c211c40cf8727001a35340ae800709b605848d48b9104fa11c4064814b19fe37144a48fa2801b019c036800d00ce030c042c1850966001a033c007001a02640068185001a001c23980aa807f04dc090400d805a0574047800d007e058400380d523222e3c8028e4b00fa11cc5c88a6f19f6012c635800f0dfe021c2ef91391392074452c403f800e00348c88b9114de09f46f584fd011e003c0338a8b0272037469591fb122e212442280a309ea058423980850dfe00fa03ec177056a34440d48bd480971bcc0f0853f1391003603380e709b6001c047800f151604e423981611a5609c437f88e70f96012c006807d0a0a2e345c88dd91bd6368452881f91f0a0fc2047c15d00ce04e40078a8b000e136c1a88b8d1dc638dc6ec808f01aa2e44537827d171e401467d812108e6058404390eb1182177c0e881e10cf22f641ea8117104a05dc3b2411798ea1f3c26d8007001e045c2fe82b32485021e0dd80868243039c7c3408f801e03740b68f87120e1f2c09591df14a20ebc1998f0f115e023a033c06702b902c60a483cc80cf019c0b086ff0241019e03381608077054c01d409d81aa442415b93a480cf04fc033815c80eb06244b54067800e11cc0078351171e2e445c98cfb200a29bc70d90eb098e01d406a8149008e068449d89b911d2312c04e86f712d60f544e081d12212019a04ec00706a22e4c70d8149127603545c79005034226e4625804708e62e4453790eb19f6003c05890d119b2177a03ac00706a22e4413e847300ea239c47b814b025205c404e831d06b207620a7c3f913e104a6064817d034a25ec1934121800e11cc1a88b9114de01d48688b931c3637ac007846d1372312c08fc215239225aa03ac00709b611cc9d9403380662dba006c007001a3bec22f400780ea01b403a80c300ea057400384d901db000c122407581da354c0038075024204a408f80ed01e2001c00781311fda3f445454129801e45dc0b04121800e03b4273800f25022e546fc811f0dfe0484686802c82431bfc2739281172237ac23a80f123ca27ec09081311fd904862739281171a376471b8ee3120e1f2c09587ed23aa00bc06f83b103760bda03ac07502c21ef408f80310df220146068e4b1916001a03ac11f001e03b4078800702421ef40018805181a301c60082ff179637640948a87033e00ac0b5812b1d621fb47cb8fbb0c2e126403a412982421ef40018805181a392c00384e72501048608f800f01da03c40038139151634ac5e4816b1aa63afc45c8121097e0112090c4e70f9611d409583070081047e0768d50820f052447b87bd02e64f041da89bb1ed503b62c0800681bf047c8e940a58006071a045c06f00b715540d2404182561bfc6a3853d00fa01045948b2717963db46f583d1079608546bf404184f23c3c118909b0af600d67b68b06805f04949b84013800a426a003c02f00da00bc0618013001e040c003805b01c200bc045818500821ee40018805180634e40c280d5072633ec124801d180e2f2c26a84cf006a2dbc7748169014a38c40d4882b120214ec30781ad03a6389a052c7b9000620146018cfb030a007401a8c4f09aa133c5b78d3901aa0e4c6978c0514de003c23a90e90cee0dbc191817700ce270a045c0c720223062017c02f01d2001c6a9805b002603143728c0c805f00bc009800709b6016c3dc818501aa200c6018c0d180233ec8028d391c96376488482b70a0a354c06a824b08160e4c8ea845d1e4e3aa44158b4f02ee0d5401c8378805f003c003802f01e60b52017c00f000e004c6a984db0116046475f8a671b8a00bc0af8fad01dd022e0c28e0680b7001c081800f0192247c02d80e102b5016e009800f0206001c48f81311ffa1ef426d805b051203a202dc013000e0614081800f0262247c7fe87bd09b6016c06a8803180630346008cfb1a72392c6ec91090bca0adc1258505081611747938b6f18ee354475f835d113a26248f4405b923e032475f8dc5005d001e02d8007018501fe6218c411c9637e420e40618372)) (q (ReplayFast.packedGroup 6 0x44246f38500807307540b0846708b60004003809f014603540a4893f1872310c61b8c3b19f6401469c8e4b1e460dec1bb8507095a123c26486e718b600e40da8b4f03a2078433c80930f8e265c1fd882906a9028e0008a83003e028c23e8cef09ea13b41ab89f909623e840668d891af21d3411983028147000400f810300d6043c1a090ed1dbe27d43ac8522813f00b404f80f5010e291a04fc02d0002001c6d8803101ea2a0c080893f1872310c61b8cfb1a7237447258f231436142c28384ad13be06cc26484cd18ee1b9c6c2803b01a202fc74a81270a7a05641e889f28137091c13081f081271f1c04d407d8202287c7078661177d00ce13482650451007e00082cb059a0b240778d4b1d5500560f49042801b0994194400782ba001c00f8473002a028c06e80e702c21bfc01684d70019007e019815c800f05740008015003e29fc08e802d02c211d4019807d007e037426b8501171e2e3467d90051c6e020409589ed1cfe13741d783b1068e001c741840703120074564875d12a6128c1984081800204fc3ef8e17043101f6019861f02c100ce00a80f12446040a00fc02d003e00545f38b931c360df406e80e711ae027c0ae401f803e00b200cc01903f1007e00a814d020602ac0ae401582ba00b4000801f150a488c000801f14fe2a1407a8015127230ec6d08033025a058429b86ff0af10056000801f14fe2a1403e801502c2021c23a8d4880fb000400f809314fd007e00f815c808311cc37f81f6803f020405c8139014a0584016800122ea1bfc26b8473003e003606a800f0a022e3c5c68b911c96401471b8deb001a01f40fb826d0bd5007e000917509ae11cc0718d2b0256245400f883500821f042808b911bd609f437f91e51c5608544bb40a58002029405cc1610c3e02060008081014604e406d4089800201e40d2808909ea0e1c1808341047227d422440898112069403c813f0172208c3c78d8b0ab2221c07b85968173000440b824c814718c40b04095800207f2040c15d012a028c05c808111ae027c01640818102025405180b9005a135c239810117ce2e3c5c68b911ba238dc7918a6f04462fe406c812b062a0ec419483d105ce2f6452f8d2081b3000407140b98002029609c8d2880271bfc0808e5d0a0a004c5c78b9101a202fc6e88deb1436426c4f48d7e8147025407a812f1271025605180950272029401680ab8002235c0808fbd01aa2e3c2ab8cfb200a37441258d9f072e02f41a78e631c1e006416289f318d22cba052c0011d4a36f204ac0950147028c09c8d4e802711d437f8505171e2e4467d8d391bd629bc8848013014a271a043c001010d028e07a8081127230ec5378da11886392c14c8c391ba234e4051402181ea24e46218e4b19e630ec5378bf91b4230dc79182990dfe3e1405b83cb00421412011c1bb1322263c01181f5045a1f0434a8134814b0a2c4c6829a8043134c3738b6f1d2a073c010819904de07d2019c0f5127230ec6d08c431c960a6461c8dd11a7200cc0b0403b80020eb401d89f2806703d40808a1f12b211d437f850519e6004c1e584d30065028e00080f5005a058408084750dfe286c2828cf3002602dc1e589df0992134c6c28033806602fc1c14081800204fc0408093012a45d204fc00108e6135c2818b8f200a065c1de8b8d1c6e374467d810101aa0d3c7318557075a0e5c2f589f3024a3e2a04ec00122e90256317837c812700040168be7171e2e4c70d837d013e021e06a80d8810302049118d50810300040168d5102c211d400a80d50a1603645c7401582c211d407a813f005a040403c805b127230e46218c37188233ec69c8dd11c963c8c50f822314361414679895909a600543e387c1153500560008f2718ee0054037810b07a218540d389f2802b040405a80150126263437581bd0a8a1b1a02dc00100f204fc096805b0235003e23880d50a022e3c5c68b91200a3b8c13e800d011e037c965400d830e1082003c34506920d1c83f8177061d0006000800d00d90006000800f0f72001c0018366801f0574006c001001a001c00784db0f96021c04e803127ae025447d89011c6202940408b8f171a2e546ec8df90a36343403886ed17b231d46268c591a4205dc34c896707ee028a04ac095010e00043e584db015602e40408b8d172a3c8c6ec8df90042294428d8d0d0dda19e458b91ab015600040438081172a37e428d80b91a1a1bb433c8b0309b62e346ec8f491dc602743e5819304ee049c21f40b9800200349eb8e308157021c000800d27ae136c71880a59c123cfa04ac095010d0276204808782c2003c00680010f96136c00380870272025c09591a9171a3b8c71b8dd91d62241c3f683af0762294c52880b9093206f4457900b13e22f74629409781ce4712043c00708e21d4c000406783a2074c07e400180ce0004036407f81aa092c1248ebb06e60d141a382248003021c26c800d00ce00c4000807f000e003c3de809711fa240c04e8b8f171a2e546ec8df91a1a200c37086ed039a0f545ba8e4316e601c45518c71188a314c0bb82b50d323d6c4b380a3829e36e204ecfbd010d02664028eb5074d025e00087bd010e1364003800d00ce00c403f800f1f7a480c5c68b9503b6073471b8dd91bf2294c5288d0d0dc22f6463a8c5920160eac1a29184812b06149014087800e) (ReplayFast.packedGroup 6 0x29bc5c68ee3171e374400388ed08ea04041118a1f23c2114c8938959225a1cec5ec93030dd6271a01dc001028a001c473808b20ed00de00284d725022e4c70d8b9114de37ac00388ed11e611d437f8183128627240ba8b85188a047a01ac005001a02c40008145000e239c096853700b6004c264802780021bfc23a8505172236845378571138e06a4429890d02a60f32009c10322760a1c0d2810f0235003600280b1000e23e40068013000229fc03c8103004e0694044815f05fa202c04a8a69192a28ba013c01f02063e241c64013800a1bfc0068475000e23c40098175092200242858c4b171e2e4467d8deb1b4229bc8f28f851392343c05f820f009601d41214013879a0012006c001000a11d400388f101ea0404006813f002625541118c5d190a31fc37586f71642392c53785051382134c2de899b0312314c123821316e5004e0068079020203d423a88f9020623c44758eb300122e145cf8c73165e004c3738505171e2e3467d8d391ba23b8c8f08a1b004e442401d4027816a0344037851d021604d4300912c8027040423a840712b2062404a8a1f01de321400882c30829003608080f508ea1bfc62e895512b200243738012800b00b403e8005001a02e400bc0011506001c47380eb1b163394196911913f2288427c844313b90036000807d000a03fc0a287df001a2a0c00388e7019204b431e8599006a005c3ae80eb0e2a35dc2dc8e15139a1c3200bc00101aa052429b847111ce024c01380fd0992134c5e38ad1002e00dc1974035800203240a287df1506001c47381e70172052c0758d8b019a0cb406b83c11811005e5908b5b056e00741874015842607440338ed704910016000800711f201f4002871f1a9a147c4fa880b085a362a002c00d000e11c447888eb002e07440248471006a23c447588f9000a34e400a8491047e2f6200ac471006a01a400a8b91176a140414c8ddf099a134c91d81c517b101260e8803501a202fc12087e103e22c1c5a38f6d063e3e44024406984fa368418f8f91002a02fc024400588e22d0c5c78bad063a0c7c2808f910092134c5ec800505f1005e47888eb002d00d62a18035007901260388ae70575005e23892bb047e2e3c5c88b9319f637ac13e8e1b0a860c7c4a1846d092220ac5ec8b390426092412380d1031210f2006c00100fa2a0c00388e7001a1f7c07f801700d2012406a814900e633ec8028d3923de00741bd83a5015101ce0a480d50aae135c5c78bad0a02116c7b284a103520e941ad8bc7057e2c847fa824b0bbe07bc0df4069800201f4006801701fe05143ef8a83000e239c064812d036a18f429b84c90b32009c024c75d01d601a438a402781aa052407e8bc717822c847258da1049614040f78578801b01f400388f911d623c4051814901aa009c0e881e11b62027c67d90051a720ddc00684cd014a00249d286e7041e0122006c0d5001a2e446d080159f2201c4084400d8a0203540068f6500e60362006c0d504220d2c12181ef002a4dbc00640d98002116c7b280d918b619e45d589970dd2427a04fc00711f223ac478807d0146009c6d881e103a203540a48bad013e133426980d99f222f640388d2116de15d415e85ff06f641841b0409f971e14047d7845b175a2c947c8800d17b201c40f68b6f0aea08443038276804f01f400388f9014623c44758db10292087c06a814919f6401469c9109074a009a03ec0011506001c473807d0fbe036203ec00700fa0004475810101ea4aec5c78b9319f6374470d8a1f143611b40048c7318962efc12382130c8901f600080071b6203dc8b0868301ea39dc00088f111d6040407a845b128630e461d8dd11b42286c7c8809f13d247740e9810119f634e46e88247026a06a403e40f78002001c54188e701b303d44a18001020203d461c8c431ba2392c50d8ceb0a0d027e0008f91007a040400680710aea17fc303860b026a2f1c5e18b2105fe32040f591dd143501a600090ed13a22804681400d9f220aa2003c15d02c20004003809f01ee041426b87df0272036401680d5001a2a0c2388501171e2e4467d8deb04fa01a407f800f05b2150c05e88230eba362c35785de817b000436f871503ee1cbc0de8a2280d3035423884d70a022e3c802808f171a38dc67d8b9111ae04046cf80bd055a3bcc1de91e304960ad45b2818b0bd61f8409280691a1e0c3c690899508810416000813901bd03de0b08007013e04e406c802d01aa003423880f7012e135c0958501171e2e345c890051c6e09f404784dd08d503de06c88d708e2040406a922901ee135c0958501171e2e3467d8e37003a09244f68e7f101903de00080df81ce08aa06cc00101ba08aa04fc09f02c10336000814b019224b47d1863d06b2094a05cc0010e2a205c10d409f8c3e0036006815c80bb00040a6803989ee031c87680338002248c87c400d800e00346a9401780020172006d223005a005c0068160802f001c6d8400d800200e4003809f0146052400681b509921e92006c149001a078449e8c39188630dc8028d391c963c8c28080a5002e00cc13482650a76185a052c0d506ee123c1bd8827057a0d8437383c7234100ce019801781aa2c845ad824306f606240c392210dcd003606a8149012624f461c8c43186e33ec8028d391c963c8c1248017001a1402049c0d5099a))) (q (q (ReplayFast.packedGroup 6 0x440fc803d18a6104c5cc401d800a001c00984770012000c00e80f3097e008c0108029000a135c51493831f524ecc0ed81cd02ea1edc6574029827605f40db8170804700140f18006802700140008009000e000c53d801301ba08ac0cf808d08e21eec26b8023097e29ac3ae8e6501c9008e00284d7000606146ff40138002001c238801d01e6004c010813b0046303472585090fce13240a5892d02fa0a1c0b840238002001400980210276002400e84bf01e6001c53d8003100e20143ae87ab1ad644c42af84c923522e4c70d846d08aa052c7c680c924ba20ca010c00502de001a009c0050002002400e84bf000e11c453d8003060a0c4426484d7018a2014496832d0f563f2c2af4011800a000423b80030085002e002800300f50026002800708e2004406e80091bae06bc6068e4b19e6002c0098017826e0272009c005035e30145378c071eda303414c800308be07e45fc83cb24c63ada005d0310009002600080050022037400384710336000c44a822b026e00ac0728c03181a301c67d82991c963db422f81f903ee33cc5b781bd0372073c85680050336002c5c04007800a001c001801309ae005c23a800901e612fc0108e0725023ea40ed81cd17261edc5ec81128043000402c4009800a061400b80090025005e0008013000e053400b802101e612fc661817a8043001426b80ec802f05340038013002e12fc6a980050256135c0628c0d157a01141a18f2e802f004c6a980050f76000c0c282070ffd004e003814d003e00740798f52801b00040a6891d01c23afc6b68057014e3c0a003c005000e005c0cd800989ae381a003c001003a002448e80071d7d00260008005003a03cc00f819b029a000c07a8807180e386c68080090192258c7554009800a007407a819b0006201c6038e1b0012340400380288013001400e8017033600b400382390012004c2648e068013001423a819b0006201c6068e4b19e630145378c071eda0bfc14c8c031a7203d405b8021079600347c28d451ec22fe400488f1054a008c754402d800a066c0018807180e386c07a8d00803b0a9c00240179aa600460868004800f0004079801f029a371459681791eea08f2002c15d02c200b400080050272007406d8049006a2a140038011002e398408e8080802f035423884d70a022e3c802808f172209f46f58cfb008206ec0de90a700b607442ef40118002001c0248035000a04e400e80db08e2135c2808b911bd638c400b800f0a8602f2003c001006a035402480050272007406d847109ae14045c79005011e2e347718007120a04ac00883bd008e0dec3b2912d056a06ec3038d21027a09ca008c001006a01240028139003a036c23884d70a022e4c0258007007638c448280d5171e40140478b9104fa37ac5c68ee302ee3484008916b1a1d012e09580d5068e083c0d68ac28077241406a847109ae14045c79005011e2e446f58d39001e18043e387c10a860d846ee401d805a000401a88d70092135c00380d50202012c2ab922900c211c42808b8f171a2e4467d90051dc6367c00e824b056e023c1bb837b03161f841cd839f056a09ec9818a230d76110401d8b6e80c3040446b922901aa04ac48288ff09ae11c42808b8f171a33ec8028ee31b3e007412582b706ee0dec3b2912d03161f841cd82b526062b2a025c001000a04e4542800711ce03c469540498002001409c8a85000e239c01bc0e71a5500d6000800502722a1400388e701ba34aa002c00502c1009e4758009004d00160ae80050059006600c82c48067073c069843703320182013c001099a31cc37389590266287a006cd45016e0192002c005001a11dc0038035004e23cc01b9191171e2e345c88cfb04fa29bc460804900660354025405b842a4d4a025c04b00b5012600087df000e239c3ae810114fe03ac36f804880b7135c23b8083049609248848b6f0426083c0dd82e31ad22644220404b80021f7c23b800711ce2e9c2a5803b0eba04040e881e114fe2f6407586eb00931c4c4e389f71a0900ee1258249030e04f2019c00d000a009c8c88b9104fa2e4c70d8deb171e33ec00388ed08da143423b88c100162afc10a85fb015e092a013c001000e00140068035028a1f7c23b88e7025a009c2648033097a142a019c0c90c7a052c1438c3f00663e3c0d2827510de05f433f856902e1009e0038005001a00d48d48b9104fa12f40008145000e239c064812d0a6e11dc0a5831d05c23e8c1ac802702e204a201ac8f111d623e423b92bb171e2e345c88b9319f63b8c6f5827d1c3611b42798943001200d437381890076020c12181d103c209845ec86eb03e900ee0ff809a806b11dc008800b006a343c10791df06d2145201ac187063a08dc3be400b81a2002a008c477024e06e410a85fb089609ea006c001001a00140038475006a135c9408b8f171a2e448028d391dc629bc008814901aa0ddc1bd839f0076344442082bd057e272489686eb0dee288c39c81d1028500ee0008005006a00440558a7f09ae4a045c79005029203547798197172237ac67d8475001a001c893909b0dbe1bac37b80eb17b21d746ac4011801a00d401b803b01ea004201dc00100f2053401d81630596057c3ef800711ce29fc11c89f5165a113c27a4011801a00d401b8079029a00ec0b180110216001426b92811722) (ReplayFast.packedGroup 6 0xff422e8be28017000c07480050006002c0c28019001a004c67d9005002a0c845f38b951bf20444403851b0dc619e457b8b1700fd004e002800d00322e3c60181aa801b000400680190016004c00a8be7171e0fcc53e803e802b001400180010026003409b8019001603540c280db000e235c07c87bb002a300c6068cfb1a72374417f824b056e44241c98425069e383c1ca801b13e6049c8338c70801b00140018019001603540c2908d1806303467d8e4b04962f9c0068fbd2542118490d85071dd2132c059400d800a002c06a8185003242346018cfb049237440068499069e0082006c005030a002c06a8019211a300c67d824b180a29bc37c800d08d2104c4e4400d800a00040c28019211a300c6028a6f181a392c37c802b0a0a003421c8ee6801b001400c8185211a3034725850509a62da4629800c80570014000800b01aa061469c83931ba2006422e8f2718ee008446b834f00ce27ca010c0010026247407380e11fb235b475f80a100ad0066001806d000a002c00980190642354a00cc0131c62354c002800b01aa061400c8c03181a301c67d90051a72392c12482b722120e4c285850705da119413282610dce2d3c026835502ee0dcc55183131d0614ec55a400b800a0084001806d0006002c074400d800a000437c8c0514de301c7b686348017000c0028001006200646038f6d1796303472582ff0f76004c06e800d0256135c787802b14fa059c28280050df211a422e8ea9074e0d7c5e8800a8057000c00287bb0062006460682ff001a135c8ef8c07179604ac1af8f0f1c962af46018dd104461414234845d1d522d3c5518353120a0ecc42e8616801b000c0008031003230347258013005629f49898be7001900ae001803117ce0464014c0030002247406e801f00522aec24084ed06ae4d2c02881a48053007c06e83411d7e0bf46e281a50719009e00180310232054423980bb06b2085c2824021830a0072009c003000a004c0c280e88027000c03680130292387400c4013800e009c00c8c0d180e392c70d80131eae0082009c1410025009e00180e9000e03d400c8c071c3624e4002801301ea00646018dd1143e25641118c0d1c9633ec44888f111d6009c415850508ba033c7934023900e0012010c0010006052c08c801f093e057c0d282fd02ae0d046b68164803b000c0744019a2860012009c00301d2000c00280310292061406a801306ea013c1c88c390c020d32009c005000603540c28149009e0e441dc8c390f5a1ecc3768cfb200a19e4125837b15ee3aea003c06d0007001c00180c28023000453e80e2800700140c284b30005002e30b835f14e5000e002800b000e11d400180c3030a39ba005c00b000e030a005c0050016354c0018185048a201c2658c0d180e392c70d850b1eca12da005c001000a001c00184f7018e040c0618185001624b402e8d53196203540a48343200e201a005c0070022030c0058d53000a0524001818501aa0eec30083f480230014001800b100a301c70d800f809e354a005c0010206001c01c4009877a065c1484007800a000400787b70016001c0049191172a37e45c88a6f04fa37ac23a800309a249c2007c005000e002426b818e801300140008009001e385c09880071bae00da007c00500be002a003c0091aa2000400280110f6e1ec40038009001e04c406d88d70336002c8468e07180613342698dd120e100460008005000e0024007813101b6235c0cd8e1701e2002c23a80031002018c6018c0d0992133426984d700aa40146e882991962088c50f834312b2255c3738b6f166a004400c8378801f00140058475018a30346028e4b14de004c3f3800e80270014000800b018a303472582991806374469c8475000e000c0cd88d70a5e287c6798e0712b2255c26983fd16de31c4008836f01210046002800b08ea001c00180d50065003e0028001001203c40058475000603846b68ebf250630c2005c005000200240038a810022007470b800b11ae36ec43e89f5001e1eac70c89eb089e272c27c849d1461003e00080091502007470b80070016235c6dd89f5223238c4009801109ae0084007875d235e16940d883628017002471880050026008c3db87b108e2001c00884d7000614045c78b91200a37ac6d08197001603ea011c023000a06f400984710022135c79a85168047001401081cd03b60f540098471000e004426b802280430014009802100210076004801d1c61008e2808023171a3b8c01740238a022e3c8028197077a3a5200ec005002204ac3dd801308e2001c26b802303b6073400e802917b214045c78b91200a09f404790a68053001400984710022135c00181bd215e2c140fb4023800a004c00887bb004311c426b8052803b00140e681db0256001c06080d303f61f843f68b291796184429e86628023002400980111c62021404b801d0eba000454092aa803b00140048471000e000c0728c0d180e0a646ef8f6d0016117c1d3801d02aa0c742bc885d0ef900760028471000e000c3dd87ff181a301c16082991bbe3db406080d308be051c18e40138012354a008c005033612ca004c005000e0524001804f1c8a372c62181db039a1edc72584ad0cf1001e00080050006001c004801308ee00746eb80dd01c6059c3dd80c514ea3d7c0568c0d180e026429d82991eda)) (q (ReplayFast.packedGroup 4 0x22b4006400b800a039c01780090016005400e8035181a392c0138029006e0062002d171001200d40088005002b03746a88037002d00460048035004a001400e801101560052008c01d01aa3ef45c78cfb056e44245c8827d001211cc0914005800a14346218e4b243500260048c03181a392c0038fbd003a00c401e80870089002600480068017002c008404580160212021c00b02510016268800480030004005890c8007000c0ab4041884a001201fc0011d5500c60018030807b070c002403b8bca001201cc003262100de6eb8004806b4234002403380023f62017c001001624b2016c003090100ae0018076804b002c09d4023801604c2010c00b0235006e00181188033000400580e2802b000406d401380160322007c185000900260018031001238c400281c300390026001800b000a000400980311f7a2e4c70d800f00462e4413e8b8d1c6e2e3c69c900519f61b84376804f1006385c54087ab0f6219e400a80190012235c012401989ae04941728ed316120c741a28f40802b001400580030f6219e457b83d509ae035415b824b0492023c4d78ebb04ce0d8408a83730bfa06741cd9105062d003e001800f0061004e001806d000a000c01880130016000409880de8027070c074400d800a000433b86f9143e286c4ac89f318e2) (q (ReplayFast.packedGroup 2 0x215c2398de08007052c01780130036007c01f802d0006032c17e81a50042009416f8847165a01ac20f8d3c80170014004802301ce007400580351aa200dc7c3400b981a392c6018dd119f6002c00280e70046002406a910917ce00ec125803311ae0d3c7078d5111ae30145378c031ba234e402080fd0072) (ReplayFast.packedGroup 1 0x74007800700120014017800b000200d4012802b003a00f402180028003301c70d804f180e386c606800308da250c4a081530002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  intro h4 h16 h24 h30 h32 h40 h64 h80 h116 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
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
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2458 u16 16) u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z603 80),Z3145,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u89 Z1273 89),Z3758,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1991⟩,⟨⟨Z190,(R u116 Z2667 116),Z190,Z190⟩,⟨(R u80 Z755 80),Z3295,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1434,Z3877,Z1434,Z1434⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z294,Z2804,Z294,Z294⟩,⟨Z970,Z3428,Z970,Z970⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2244⟩,⟨⟨(R u80 Z399 80),(R Z2996 u121 121),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1126,Z3586,Z1126,Z1126⟩,Z1848,Z2357⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u80 Z2481 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z640 u9 9),Z3185,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1321 89),Z3783,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z2007⟩,⟨⟨(R u65 Z225 65),(R u49 Z2686 49),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u80 Z821 80),Z3321,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u89 Z1479 89),Z3908,(R u89 Z1479 89),(R u89 Z1479 89)⟩,(R u105 Z2148 105)⟩,⟨⟨Z315,Z2827,Z315,Z315⟩,⟨Z1016,Z3458,Z1016,Z1016⟩,Z1749,Z2267⟩,⟨⟨Z499,Z3032,Z499,Z499⟩,⟨Z1165,Z3641,Z1165,Z1165⟩,Z1881,Z2376⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2532 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z689,Z3226,Z689,Z689⟩,⟨Z1366,Z3831,Z1366,Z1366⟩,Z2029⟩,⟨⟨Z257,(R Z2731 u118 118),Z257,Z257⟩,⟨Z903,Z3341,Z903,Z903⟩,(R Z1547 u96 96),(R u41 Z2184 41)⟩,⟨⟨Z340,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z340,Z340⟩,⟨Z1036,Z3506,Z1036,Z1036⟩,Z1774,(R u41 Z2294 41)⟩,⟨⟨Z522,(R (R Z3074 u52 52) u64 64),Z522,Z522⟩,⟨Z1185,Z3674,Z1185,Z1185⟩,(R Z1923 u97 97),Z2397⟩⟩,⟨⟨⟨Z174,(R u116 (R u113 Z2603 113) 116),Z174,Z174⟩,⟨Z736,Z3246,Z736,Z736⟩,⟨Z1403,Z3861,Z1403,Z1403⟩,Z2072⟩,⟨⟨Z275,Z2754,Z275,Z275⟩,⟨Z936,Z3392,Z936,Z936⟩,Z1569,Z2228⟩,⟨⟨(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),Z2964,(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1083,Z3539,Z1083,Z1083⟩,Z1810,Z2332⟩,⟨⟨(R Z559 u73 73),Z3107,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1233,Z3719,Z1233,Z1233⟩,Z1952,Z2417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z610 80),(R Z3156 u121 121),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u25 Z1290 25),Z3762,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1995⟩,⟨⟨Z194,(R u116 Z2671 116),Z194,Z194⟩,⟨(R u80 Z759 80),Z3302,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1445 u96 96),Z3881,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u41 Z2120 41)⟩,⟨⟨Z299,Z2808,Z299,Z299⟩,⟨Z981,Z3437,Z981,Z981⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z2255⟩,⟨⟨Z471,Z3005,Z471,Z471⟩,⟨Z1142,Z3608,Z1142,Z1142⟩,(R u116 Z1852 116),Z2364⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2495 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z647,Z3194,Z647,Z647⟩,⟨Z1340,Z3814,Z1340,Z1340⟩,Z2015⟩,⟨⟨(R u65 Z232 65),(R u49 Z2693 49),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u80 Z827 80) u96 96),Z3325,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u89 Z1486 89),Z3914,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u105 Z2152 105)⟩,⟨⟨Z319,Z2831,Z319,Z319⟩,⟨Z1021,Z3464,Z1021,Z1021⟩,Z1754,Z2272⟩,⟨⟨Z503,Z3043,Z503,Z503⟩,⟨(R Z1169 u24 24),Z3651,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1896 u33 33),Z2381⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u116 (R u113 Z2552 113) 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z3231,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u89 Z1371 89),Z3845,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2060⟩,⟨⟨Z261,Z2742,Z261,Z261⟩,⟨Z920,Z3363,Z920,Z920⟩,Z1553,(R u105 Z2197 105)⟩,⟨⟨Z344,(R u116 Z2873 116),Z344,Z344⟩,⟨Z1046,Z3514,Z1046,Z1046⟩,(R Z1786 u33 33),(R u105 Z2307 105)⟩,⟨⟨Z532,(R (R Z3078 u52 52) u64 64),Z532,Z532⟩,⟨Z1190,Z3680,Z1190,Z1190⟩,Z1934,Z2401⟩⟩,⟨⟨⟨Z178,(R u113 Z2613 113),Z178,Z178⟩,⟨Z740,Z3251,Z740,Z740⟩,⟨(R u32 Z1407 32),Z3865,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2076⟩,⟨⟨Z282,Z2789,Z282,Z282⟩,⟨Z944,Z3397,Z944,Z944⟩,Z1579,Z2232⟩,⟨⟨Z382,(R Z2970 u57 57),Z382,Z382⟩,⟨Z1095,Z3555,Z1095,Z1095⟩,(R Z1815 u97 97),Z2339⟩,⟨⟨Z568,Z3115,Z568,Z568⟩,⟨Z1240,Z3726,Z1240,Z1240⟩,Z1959,Z2424⟩⟩⟩,⟨⟨⟨⟨Z35,(R u80 Z2468 80),Z35,Z35⟩,⟨Z621,Z3164,Z621,Z621⟩,⟨(R u25 Z1297 25),Z3767,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1999 u40 40)⟩,⟨⟨(R u1 Z201 1),(R u116 Z2675 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z805 80),(R Z3313 u96 96),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u25 Z1459 25),Z3893,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2124 41)⟩,⟨⟨Z304,Z2816,Z304,Z304⟩,⟨Z989,Z3445,Z989,Z989⟩,Z1724,Z2259⟩,⟨⟨Z478,Z3009,Z478,Z478⟩,⟨(R Z1146 u118 118),Z3616,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R u116 Z1858 116),Z2368⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2511 113),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z660,(R Z3206 u118 118),Z660,Z660⟩,⟨(R u25 Z1344 25),Z3821,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z2019⟩,⟨⟨(R u65 Z239 65),(R u49 Z2700 49),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z894,Z3330,Z894,Z894⟩,Z1497,(R u41 Z2171 41)⟩,⟨⟨Z329,Z2835,Z329,Z329⟩,⟨Z1026,Z3489,Z1026,Z1026⟩,(R Z1761 u97 97),(R u41 Z2277 41)⟩,⟨⟨(R Z508 u73 73),(R Z3047 u121 121),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1173 u24 24),Z3656,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1901,Z2386⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z709 80),(R Z3235 u64 64),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u89 Z1381 89),Z3850,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2064⟩,⟨⟨Z265,Z2746,Z265,Z265⟩,⟨Z924,Z3373,Z924,Z924⟩,(R u32 Z1558 32),(R u105 Z2207 105)⟩,⟨⟨Z348,(R Z2890 u118 118),Z348,Z348⟩,⟨Z1057,Z3524,Z1057,Z1057⟩,Z1796,(R u105 Z2314 105)⟩,⟨⟨Z544,(R u116 Z3086 116),Z544,Z544⟩,⟨Z1196,Z3697,Z1196,Z1196⟩,Z1944,Z2408⟩⟩,⟨⟨⟨Z182,(R u116 Z2659 116),Z182,Z182⟩,⟨Z744,Z3259,Z744,Z744⟩,⟨(R u32 Z1411 32),Z3869,(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2082⟩,⟨⟨Z286,Z2793,Z286,Z286⟩,⟨Z954,Z3415,Z954,Z954⟩,Z1596,Z2236⟩,⟨⟨(R u80 Z387 80),Z2985,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1114,Z3561,Z1114,Z1114⟩,(R (R Z1839 u40 40) u52 52),Z2343⟩,⟨⟨(R (R Z586 u4 4) u16 16),(R Z3130 u57 57),(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R Z1249 u96 96),Z3739,(R Z1249 u96 96),(R Z1249 u96 96)⟩,(R Z1971 u118 118),Z2428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u80 Z2476 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z628,(R (R Z3181 u30 30) u64 64),Z628,Z628⟩,⟨(R u89 Z1317 89),Z3774,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z2003⟩,⟨⟨(R u1 Z212 1),(R u116 Z2679 116),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z812 80),Z3317,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u25 Z1466 25),Z3901,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2143⟩,⟨⟨Z308,Z2820,Z308,Z308⟩,⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z3451,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,Z1732,Z2263⟩,⟨⟨(R Z484 u9 9),(R Z3023 u57 57),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1160,Z3620,Z1160,Z1160⟩,Z1871,Z2372⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2528 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z671,(R Z3210 u118 118),Z671,Z671⟩,⟨(R u25 Z1354 25),Z3827,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z2025⟩,⟨⟨Z250,(R u113 Z2720 113),Z250,Z250⟩,⟨Z898,Z3335,Z898,Z898⟩,Z1543,Z2177⟩,⟨⟨Z333,(R (R (R Z2861 u40 40) u52 52) u64 64),Z333,Z333⟩,⟨(R u116 Z1031 116),Z3496,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1770,(R u41 Z2287 41)⟩,⟨⟨Z517,Z3055,Z517,Z517⟩,⟨Z1177,Z3666,Z1177,Z1177⟩,Z1911,Z2390⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2589 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z713 80),Z3240,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u32 Z1399 32),Z3856,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2068⟩,⟨⟨Z269,Z2750,Z269,Z269⟩,⟨Z928,Z3380,Z928,Z928⟩,(R u32 Z1562 32),(R u105 Z2211 105)⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),Z2959,(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨Z1071,Z3533,Z1071,Z1071⟩,Z1800,(R u105 Z2321 105)⟩,⟨⟨Z548,(R u116 Z3095 116),Z548,Z548⟩,⟨Z1200,Z3704,Z1200,Z1200⟩,(R Z1948 u40 40),Z2413⟩⟩,⟨⟨⟨Z186,(R u116 Z2663 116),Z186,Z186⟩,⟨(R Z748 u16 16),Z3263,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1418,Z3873,Z1418,Z1418⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z290,Z2797,Z290,Z290⟩,⟨(R Z962 u17 17),Z3422,(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1600 u96 96),Z2240⟩,⟨⟨(R u80 Z394 80),Z2991,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1120 u30 30),Z3572,(R Z1120 u30 30),(R Z1120 u30 30)⟩,(R (R (R Z1843 u4 4) u40 40) u52 52),Z2348⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z3135,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u25 Z1257 25),Z3752,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1975 u118 118),Z2435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z2459 u16 16) u40 40) u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z604 80),Z3146,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u89 Z1277 89),Z3759,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1992⟩,⟨⟨Z191,(R u116 Z2668 116),Z191,Z191⟩,⟨(R u80 Z756 80),Z3296,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1435,Z3878,Z1435,Z1435⟩,Z2117⟩,⟨⟨Z295,Z2805,Z295,Z295⟩,⟨Z972,Z3430,Z972,Z972⟩,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z2246⟩,⟨⟨Z402,(R Z2997 u121 121),Z402,Z402⟩,⟨Z1129,Z3589,Z1129,Z1129⟩,Z1849,Z2358⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2482,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z643 u9 9),Z3188,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1322 89),Z3803,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2009⟩,⟨⟨(R u65 Z226 65),(R u49 Z2687 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u80 Z824 80) u96 96),Z3322,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,⟨(R u89 Z1480 89),Z3909,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u105 Z2149 105)⟩,⟨⟨Z316,Z2828,Z316,Z316⟩,⟨Z1017,Z3460,Z1017,Z1017⟩,Z1750,Z2268⟩,⟨⟨Z500,Z3033,Z500,Z500⟩,⟨Z1166,Z3644,Z1166,Z1166⟩,Z1887,Z2377⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2548 u52 52),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3227,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u89 Z1368 89),Z3832,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2057⟩,⟨⟨Z258,Z2736,Z258,Z258⟩,⟨(R Z906 u17 17),Z3345,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1549 u96 96),(R u41 Z2185 41)⟩,⟨⟨Z341,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z341,Z341⟩,⟨Z1042,Z3509,Z1042,Z1042⟩,Z1775,(R u41 Z2295 41)⟩,⟨⟨Z529,(R Z3075 u64 64),Z529,Z529⟩,⟨Z1186,Z3675,Z1186,Z1186⟩,Z1924,Z2398⟩⟩,⟨⟨⟨Z175,(R u116 (R u113 Z2604 113) 116),Z175,Z175⟩,⟨Z737,Z3247,Z737,Z737⟩,⟨Z1404,Z3862,Z1404,Z1404⟩,Z2073⟩,⟨⟨Z276,Z2757,Z276,Z276⟩,⟨Z941,Z3393,Z941,Z941⟩,Z1571,Z2229⟩,⟨⟨(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),Z2965,(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1084,Z3542,Z1084,Z1084⟩,Z1811,Z2333⟩,⟨⟨(R Z561 u73 73),Z3108,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1234,Z3722,Z1234,Z1234⟩,Z1954,Z2418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u80 Z2465 80),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z615,(R Z3157 u121 121),Z615,Z615⟩,⟨(R u25 Z1291 25),Z3763,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1996⟩,⟨⟨(R u1 Z195 1),(R u116 Z2672 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z760 80),Z3304,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1446 u96 96),Z3884,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u41 Z2121 41)⟩,⟨⟨Z300,Z2809,Z300,Z300⟩,⟨(R Z984 u81 81),Z3439,(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),Z2256⟩,⟨⟨Z472,Z3006,Z472,Z472⟩,⟨(R Z1143 u118 118),Z3613,(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R u116 Z1854 116),Z2365⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z648,Z3200,Z648,Z648⟩,⟨Z1341,Z3817,Z1341,Z1341⟩,Z2016⟩,⟨⟨(R u65 Z233 65),(R u49 Z2694 49),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u80 Z828 80) u96 96),Z3326,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨(R u89 Z1490 89),Z3915,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u105 Z2153 105)⟩,⟨⟨Z320,Z2832,Z320,Z320⟩,⟨(R u116 Z1022 116),Z3465,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1755,Z2273⟩,⟨⟨Z504,Z3044,Z504,Z504⟩,⟨(R Z1170 u24 24),Z3652,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1897 u33 33),Z2382⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2556 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z3232 u64 64),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u89 Z1378 89),Z3847,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2061⟩,⟨⟨Z262,Z2743,Z262,Z262⟩,⟨Z921,Z3366,Z921,Z921⟩,(R u32 Z1555 32),(R u105 Z2198 105)⟩,⟨⟨Z345,(R u116 Z2883 116),Z345,Z345⟩,⟨Z1050,Z3515,Z1050,Z1050⟩,(R Z1788 u33 33),(R u105 Z2308 105)⟩,⟨⟨(R Z536 u9 9),(R u116 Z3080 116),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1191,Z3684,Z1191,Z1191⟩,Z1941,Z2402⟩⟩,⟨⟨⟨Z179,(R u113 Z2615 113),Z179,Z179⟩,⟨Z741,Z3253,Z741,Z741⟩,⟨Z1408,Z3866,Z1408,Z1408⟩,Z2077⟩,⟨⟨Z283,Z2790,Z283,Z283⟩,⟨Z945,Z3399,Z945,Z945⟩,Z1593,Z2233⟩,⟨⟨Z383,(R Z2971 u57 57),Z383,Z383⟩,⟨Z1101,Z3557,Z1101,Z1101⟩,(R Z1817 u97 97),Z2340⟩,⟨⟨Z569,Z3119,Z569,Z569⟩,⟨Z1243,Z3727,Z1243,Z1243⟩,Z1963,Z2425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u80 Z2470 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z622,Z3166,Z622,Z622⟩,⟨(R u25 Z1298 25),Z3769,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z2000 u40 40)⟩,⟨⟨(R u1 Z205 1),(R u116 Z2676 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u80 Z807 80),(R Z3314 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u25 Z1460 25),Z3896,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R u41 Z2125 41)⟩,⟨⟨Z305,Z2817,Z305,Z305⟩,⟨Z991,Z3446,Z991,Z991⟩,Z1725,Z2260⟩,⟨⟨(R Z480 u9 9),Z3016,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1147 u118 118),Z3617,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u116 Z1860 116),Z2369⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z666 u73 73),Z3207,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u25 Z1345 25),Z3822,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z2020⟩,⟨⟨Z244,Z2705,Z244,Z244⟩,⟨Z895,Z3331,Z895,Z895⟩,Z1534,(R u41 Z2172 41)⟩,⟨⟨Z330,Z2836,Z330,Z330⟩,⟨Z1027,Z3491,Z1027,Z1027⟩,(R Z1762 u97 97),(R u41 Z2281 41)⟩,⟨⟨(R Z509 u73 73),(R Z3049 u121 121),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1174,Z3658,Z1174,Z1174⟩,Z1905,Z2387⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2586 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z710 80),(R Z3236 u64 64),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u89 Z1382 89),Z3852,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2065⟩,⟨⟨Z266,Z2747,Z266,Z266⟩,⟨Z925,Z3375,Z925,Z925⟩,(R u32 Z1559 32),(R u105 Z2208 105)⟩,⟨⟨Z350,Z2946,Z350,Z350⟩,⟨(R Z1067 u17 17),Z3525,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1797,(R u105 Z2315 105)⟩,⟨⟨Z545,(R u116 Z3089 116),Z545,Z545⟩,⟨Z1197,Z3699,Z1197,Z1197⟩,(R Z1945 u40 40),Z2410⟩⟩,⟨⟨⟨Z183,(R u116 Z2660 116),Z183,Z183⟩,⟨(R Z745 u16 16),Z3260,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u32 Z1412 32),Z3870,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u41 Z2085 41)⟩,⟨⟨Z287,Z2794,Z287,Z287⟩,⟨Z955,Z3417,Z955,Z955⟩,Z1597,Z2237⟩,⟨⟨(R u80 Z388 80),Z2988,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1116 u24 24) u30 30),Z3564,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R (R Z1840 u4 4) u40 40),Z2344⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R Z3131 u57 57),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R Z1252 u96 96),Z3742,(R Z1252 u96 96),(R Z1252 u96 96)⟩,Z1972,Z2430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u80 Z2477 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z633,(R (R Z3182 u30 30) u64 64),Z633,Z633⟩,⟨(R u89 Z1318 89),Z3776,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z2004⟩,⟨⟨(R u1 Z213 1),(R u116 Z2680 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z814 80),Z3318,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R Z1471 u30 30),Z3902,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u105 Z2144 105)⟩,⟨⟨Z309,Z2821,Z309,Z309⟩,⟨(R (R Z1013 u4 4) u52 52),Z3452,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,(R Z1733 u33 33),Z2264⟩,⟨⟨Z496,(R Z3025 u57 57),Z496,Z496⟩,⟨Z1161,Z3632,Z1161,Z1161⟩,Z1873,Z2373⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2529 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z676,Z3211,Z676,Z676⟩,⟨(R u25 Z1355 25),Z3828,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2026⟩,⟨⟨Z251,(R u113 Z2724 113),Z251,Z251⟩,⟨Z899,Z3337,Z899,Z899⟩,Z1544,(R u41 Z2181 41)⟩,⟨⟨Z334,(R (R (R Z2862 u24 24) u52 52) u64 64),Z334,Z334⟩,⟨(R u116 Z1033 116),Z3500,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1771,(R u41 Z2288 41)⟩,⟨⟨Z518,Z3062,Z518,Z518⟩,⟨Z1178,Z3668,Z1178,Z1178⟩,Z1913,Z2391⟩⟩,⟨⟨⟨Z139,(R u49 Z2590 49),Z139,Z139⟩,⟨Z722,Z3241,Z722,Z722⟩,⟨(R u32 Z1400 32),Z3857,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2069⟩,⟨⟨Z270,Z2751,Z270,Z270⟩,⟨(R Z932 u81 81),Z3384,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u32 Z1563 32),(R u105 Z2212 105)⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),Z2960,(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨Z1072,Z3534,Z1072,Z1072⟩,Z1801,Z2326⟩,⟨⟨Z555,(R u116 Z3096 116),Z555,Z555⟩,⟨Z1228,Z3706,Z1228,Z1228⟩,Z1949,Z2414⟩⟩,⟨⟨⟨Z187,(R u116 Z2664 116),Z187,Z187⟩,⟨(R Z749 u16 16),Z3291,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,Z3874,Z1428,Z1428⟩,(R u105 Z2101 105)⟩,⟨⟨Z291,Z2801,Z291,Z291⟩,⟨Z967,Z3424,Z967,Z967⟩,(R Z1602 u96 96),Z2241⟩,⟨⟨(R u80 Z396 80),Z2992,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1121 u24 24) u30 30),Z3575,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R (R (R Z1844 u4 4) u40 40) u52 52),Z2349⟩,⟨⟨(R u80 Z592 80),Z3139,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u25 Z1261 25),Z3753,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1976 u118 118),Z2436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z608 80),Z3147,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3760,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1993⟩,⟨⟨Z192,(R u116 Z2669 116),Z192,Z192⟩,⟨(R u80 Z757 80),Z3298,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1436,Z3879,Z1436,Z1436⟩,(R u41 Z2118 41)⟩,⟨⟨Z297,Z2806,Z297,Z297⟩,⟨Z979,Z3434,Z979,Z979⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z2247⟩,⟨⟨Z459,Z2999,Z459,Z459⟩,⟨Z1135,Z3591,Z1135,Z1135⟩,(R u116 Z1850 116),Z2359⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2490 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z644 u9 9),Z3190,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1323 89),Z3810,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z2012⟩,⟨⟨(R u65 Z227 65),(R u49 Z2688 49),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u80 Z825 80),Z3323,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u89 Z1484 89),Z3910,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u105 Z2150 105)⟩,⟨⟨Z317,Z2829,Z317,Z317⟩,⟨Z1018,Z3462,Z1018,Z1018⟩,Z1751,Z2269⟩,⟨⟨Z501,Z3035,Z501,Z501⟩,⟨Z1167,Z3647,Z1167,Z1167⟩,(R Z1893 u33 33),Z2378⟩⟩,⟨⟨⟨(R Z113 u4 4),(R u116 (R u113 Z2550 113) 116),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z693 u16 16),Z3228,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u89 Z1369 89),Z3842,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2058⟩,⟨⟨Z259,Z2737,Z259,Z259⟩,⟨(R Z907 u17 17),Z3347,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1550 u96 96),(R u41 Z2186 41)⟩,⟨⟨Z342,(R u116 Z2871 116),Z342,Z342⟩,⟨Z1044,Z3510,Z1044,Z1044⟩,Z1782,Z2300⟩,⟨⟨Z530,(R Z3076 u52 52),Z530,Z530⟩,⟨Z1187,Z3677,Z1187,Z1187⟩,Z1931,Z2399⟩⟩,⟨⟨⟨Z176,(R u116 (R u113 Z2605 113) 116),Z176,Z176⟩,⟨Z738,Z3249,Z738,Z738⟩,⟨(R u32 Z1405 32),Z3863,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2074⟩,⟨⟨Z277,Z2759,Z277,Z277⟩,⟨Z942,Z3394,Z942,Z942⟩,Z1572,Z2230⟩,⟨⟨Z380,(R Z2968 u57 57),Z380,Z380⟩,⟨(R Z1093 u81 81),Z3543,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1812 u97 97),Z2337⟩,⟨⟨(R Z564 u73 73),Z3109,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1237,Z3724,Z1237,Z1237⟩,Z1955,Z2422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2466,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,Z3158,Z618,Z618⟩,⟨(R u25 Z1292 25),Z3764,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1997⟩,⟨⟨(R u1 Z199 1),(R u116 Z2673 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z776,Z3307,Z776,Z776⟩,⟨Z1447,Z3885,Z1447,Z1447⟩,(R u41 Z2122 41)⟩,⟨⟨Z302,Z2813,Z302,Z302⟩,⟨(R Z986 u81 81),Z3441,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1712,Z2257⟩,⟨⟨Z475,Z3007,Z475,Z475⟩,⟨(R Z1144 u118 118),Z3614,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1855,Z2366⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2506 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z652,Z3203,Z652,Z652⟩,⟨(R u25 Z1342 25),Z3818,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z2017⟩,⟨⟨(R u65 Z237 65),(R u49 Z2698 49),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u80 Z829 80) u96 96),Z3327,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,⟨(R u89 Z1491 89),Z3916,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2169⟩,⟨⟨Z326,Z2833,Z326,Z326⟩,⟨(R u116 Z1024 116),Z3467,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1756,Z2274⟩,⟨⟨(R Z506 u73 73),Z3045,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1171 u24 24),Z3653,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1899,Z2384⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2557 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u80 Z699 80),(R Z3233 u64 64),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u89 Z1379 89),Z3848,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2062⟩,⟨⟨Z263,Z2744,Z263,Z263⟩,⟨Z922,Z3368,Z922,Z922⟩,(R u32 Z1556 32),(R u105 Z2199 105)⟩,⟨⟨Z346,(R u116 Z2884 116),Z346,Z346⟩,⟨Z1051,Z3521,Z1051,Z1051⟩,(R Z1789 u33 33),(R u105 Z2309 105)⟩,⟨⟨(R Z538 u9 9),Z3081,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1193,Z3686,Z1193,Z1193⟩,Z1942,Z2403⟩⟩,⟨⟨⟨Z180,(R u113 Z2616 113),Z180,Z180⟩,⟨Z742,Z3256,Z742,Z742⟩,⟨Z1409,Z3867,Z1409,Z1409⟩,Z2078⟩,⟨⟨Z284,Z2791,Z284,Z284⟩,⟨Z946,Z3412,Z946,Z946⟩,Z1594,Z2234⟩,⟨⟨(R u80 Z384 80),Z2983,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1102,Z3559,Z1102,Z1102⟩,Z1818,Z2341⟩,⟨⟨Z575,Z3121,Z575,Z575⟩,⟨Z1246,Z3733,Z1246,Z1246⟩,Z1965,Z2426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u80 Z2471 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z626,Z3175,Z626,Z626⟩,⟨(R Z1314 u30 30),Z3771,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z2001 u40 40)⟩,⟨⟨(R u1 Z206 1),(R u116 Z2677 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z808 80),(R Z3315 u96 96),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u25 Z1464 25),Z3897,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R u41 Z2126 41)⟩,⟨⟨Z306,Z2818,Z306,Z306⟩,⟨(R (R Z1010 u4 4) u24 24),Z3447,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,Z1727,Z2261⟩,⟨⟨(R Z481 u9 9),Z3019,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1148,Z3618,Z1148,Z1148⟩,(R u116 Z1863 116),Z2370⟩⟩,⟨⟨⟨Z87,Z2522,Z87,Z87⟩,⟨(R Z669 u73 73),(R Z3208 u118 118),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u25 Z1352 25),Z3823,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z2023⟩,⟨⟨Z247,(R u113 Z2718 113),Z247,Z247⟩,⟨Z896,Z3332,Z896,Z896⟩,Z1535,(R u41 Z2173 41)⟩,⟨⟨Z331,Z2839,Z331,Z331⟩,⟨(R u116 Z1028 116),Z3493,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z1763 u97 97),(R u41 Z2282 41)⟩,⟨⟨(R Z510 u73 73),(R Z3051 u121 121),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1175,Z3660,Z1175,Z1175⟩,Z1906,Z2388⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2587 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z711 80),Z3238,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1392,Z3854,Z1392,Z1392⟩,Z2066⟩,⟨⟨Z267,Z2748,Z267,Z267⟩,⟨Z926,Z3376,Z926,Z926⟩,(R u32 Z1560 32),(R u105 Z2209 105)⟩,⟨⟨Z352,Z2957,Z352,Z352⟩,⟨(R Z1068 u17 17),Z3528,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1798,(R u105 Z2319 105)⟩,⟨⟨Z546,(R u116 Z3092 116),Z546,Z546⟩,⟨Z1198,Z3701,Z1198,Z1198⟩,(R Z1946 u40 40),Z2411⟩⟩,⟨⟨⟨Z184,(R u116 Z2661 116),Z184,Z184⟩,⟨(R Z746 u16 16),Z3261,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 Z1413 32),Z3871,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u41 Z2086 41)⟩,⟨⟨Z288,Z2795,Z288,Z288⟩,⟨Z956,Z3418,Z956,Z956⟩,Z1598,Z2238⟩,⟨⟨(R u80 Z390 80),Z2989,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1117 u24 24) u30 30),Z3566,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R (R (R Z1841 u4 4) u40 40) u52 52),Z2345⟩,⟨⟨(R Z588 u16 16),Z3133,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1253 u96 96),Z3745,(R Z1253 u96 96),(R Z1253 u96 96)⟩,(R Z1973 u118 118),Z2431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u80 Z2479 80),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z634,(R Z3183 u30 30),Z634,Z634⟩,⟨(R u89 Z1319 89),Z3778,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z2005⟩,⟨⟨Z218,Z2681,Z218,Z218⟩,⟨(R u80 Z816 80),Z3319,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u89 Z1474 89),Z3903,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R u105 Z2145 105)⟩,⟨⟨Z310,Z2822,Z310,Z310⟩,⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z3455,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,(R Z1736 u33 33),Z2265⟩,⟨⟨Z497,Z3030,Z497,Z497⟩,⟨Z1163,Z3637,Z1163,Z1163⟩,Z1874,Z2374⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2530 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z678,Z3223,Z678,Z678⟩,⟨(R u25 Z1356 25),Z3829,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2027⟩,⟨⟨Z255,(R u113 Z2725 113),Z255,Z255⟩,⟨Z901,Z3339,Z901,Z901⟩,Z1545,(R u41 Z2182 41)⟩,⟨⟨Z335,(R (R (R Z2863 u24 24) u40 40) u52 52),Z335,Z335⟩,⟨(R u116 Z1034 116),Z3503,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1772,(R u41 Z2289 41)⟩,⟨⟨Z519,Z3068,Z519,Z519⟩,⟨Z1180,Z3670,Z1180,Z1180⟩,(R Z1919 u97 97),Z2392⟩⟩,⟨⟨⟨Z172,(R u49 Z2591 49),Z172,Z172⟩,⟨Z724,Z3242,Z724,Z724⟩,⟨(R u32 Z1401 32),Z3859,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2070⟩,⟨⟨Z272,Z2752,Z272,Z272⟩,⟨(R Z933 u81 81),Z3385,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1567,Z2221⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z2962,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1077,Z3536,Z1077,Z1077⟩,Z1808,Z2329⟩,⟨⟨Z556,Z3101,Z556,Z556⟩,⟨Z1230,Z3708,Z1230,Z1230⟩,(R Z1950 u40 40),Z2415⟩⟩,⟨⟨⟨Z188,(R u116 Z2665 116),Z188,Z188⟩,⟨(R u80 Z751 80),Z3292,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1429,Z3875,Z1429,Z1429⟩,(R u105 Z2102 105)⟩,⟨⟨Z292,Z2802,Z292,Z292⟩,⟨Z968,Z3425,Z968,Z968⟩,(R Z1603 u96 96),Z2242⟩,⟨⟨(R u80 Z397 80),(R Z2993 u121 121),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1122,Z3581,Z1122,Z1122⟩,Z1845,Z2350⟩,⟨⟨(R u80 Z596 80),Z3140,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3755,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1977,(R (R Z2456 u40 40) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u80 Z609 80),(R Z3154 u121 121),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1288,Z3761,Z1288,Z1288⟩,Z1994⟩,⟨⟨Z193,(R u116 Z2670 116),Z193,Z193⟩,⟨(R u80 Z758 80),Z3301,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1440,Z3880,Z1440,Z1440⟩,(R u41 Z2119 41)⟩,⟨⟨Z298,Z2807,Z298,Z298⟩,⟨Z980,Z3436,Z980,Z980⟩,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),Z2254⟩,⟨⟨Z470,Z3004,Z470,Z470⟩,⟨Z1138,Z3595,Z1138,Z1138⟩,Z1851,Z2363⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2491 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z646,Z3191,Z646,Z646⟩,⟨(R u89 Z1324 89),Z3813,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z2014⟩,⟨⟨(R u65 Z231 65),(R u49 Z2692 49),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u80 Z826 80) u96 96),Z3324,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,⟨(R u89 Z1485 89),Z3911,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u105 Z2151 105)⟩,⟨⟨Z318,Z2830,Z318,Z318⟩,⟨(R u116 Z1019 116),Z3463,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1752,Z2270⟩,⟨⟨Z502,Z3042,Z502,Z502⟩,⟨Z1168,Z3649,Z1168,Z1168⟩,(R Z1894 u33 33),Z2379⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u116 (R u113 Z2551 113) 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z3229,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u89 Z1370 89),Z3843,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2059⟩,⟨⟨Z260,Z2738,Z260,Z260⟩,⟨(R Z908 u17 17),Z3361,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1552 u96 96),Z2195⟩,⟨⟨Z343,(R u116 Z2872 116),Z343,Z343⟩,⟨Z1045,Z3512,Z1045,Z1045⟩,Z1784,(R u105 Z2303 105)⟩,⟨⟨Z531,(R (R Z3077 u52 52) u64 64),Z531,Z531⟩,⟨Z1188,Z3679,Z1188,Z1188⟩,Z1933,Z2400⟩⟩,⟨⟨⟨Z177,(R u113 Z2612 113),Z177,Z177⟩,⟨Z739,Z3250,Z739,Z739⟩,⟨(R u32 Z1406 32),Z3864,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2075⟩,⟨⟨Z281,Z2787,Z281,Z281⟩,⟨Z943,Z3395,Z943,Z943⟩,Z1573,Z2231⟩,⟨⟨(R u80 Z381 80),(R Z2969 u57 57),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1094 u81 81),Z3553,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1814 u97 97),Z2338⟩,⟨⟨Z565,Z3114,Z565,Z565⟩,⟨Z1239,Z3725,Z1239,Z1239⟩,Z1957,Z2423⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2467,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z620,Z3163,Z620,Z620⟩,⟨(R u25 Z1296 25),Z3765,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z200 1),(R u116 Z2674 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z804 80),(R Z3312 u96 96),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u25 Z1458 25),Z3886,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u41 Z2123 41)⟩,⟨⟨Z303,Z2815,Z303,Z303⟩,⟨(R Z988 u81 81),Z3443,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1723,Z2258⟩,⟨⟨Z477,Z3008,Z477,Z477⟩,⟨(R Z1145 u118 118),Z3615,(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R u116 Z1856 116),Z2367⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2507 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z658,(R Z3205 u118 118),Z658,Z658⟩,⟨(R u25 Z1343 25),Z3820,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z2018⟩,⟨⟨(R u65 Z238 65),(R u49 Z2699 49),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z883,Z3328,Z883,Z883⟩,(R u89 Z1492 89),Z2170⟩,⟨⟨Z328,Z2834,Z328,Z328⟩,⟨(R u116 Z1025 116),Z3488,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1757,Z2276⟩,⟨⟨(R Z507 u73 73),(R Z3046 u121 121),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1172 u24 24),Z3654,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1900,Z2385⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2558 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u80 Z708 80),(R Z3234 u64 64),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u89 Z1380 89),Z3849,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2063⟩,⟨⟨Z264,Z2745,Z264,Z264⟩,⟨Z923,Z3372,Z923,Z923⟩,(R u32 Z1557 32),(R u105 Z2200 105)⟩,⟨⟨Z347,(R u116 Z2885 116),Z347,Z347⟩,⟨Z1056,Z3522,Z1056,Z1056⟩,(R Z1791 u33 33),(R u105 Z2313 105)⟩,⟨⟨Z543,Z3082,Z543,Z543⟩,⟨Z1195,Z3688,Z1195,Z1195⟩,Z1943,Z2405⟩⟩,⟨⟨⟨Z181,(R u113 Z2617 113),Z181,Z181⟩,⟨Z743,Z3258,Z743,Z743⟩,⟨Z1410,Z3868,Z1410,Z1410⟩,Z2081⟩,⟨⟨Z285,Z2792,Z285,Z285⟩,⟨Z953,Z3413,Z953,Z953⟩,Z1595,Z2235⟩,⟨⟨Z385,Z2984,Z385,Z385⟩,⟨Z1105,Z3560,Z1105,Z1105⟩,Z1820,Z2342⟩,⟨⟨Z581,(R Z3126 u57 57),Z581,Z581⟩,⟨(R Z1248 u96 96),Z3735,(R Z1248 u96 96),(R Z1248 u96 96)⟩,Z1968,Z2427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u80 Z2474 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z627,(R (R Z3180 u30 30) u64 64),Z627,Z627⟩,⟨(R u89 Z1315 89),Z3773,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z2002 u40 40)⟩,⟨⟨(R u1 Z211 1),(R u116 Z2678 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z810 80),(R Z3316 u96 96),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u25 Z1465 25),Z3898,(R u25 Z1465 25),(R u25 Z1465 25)⟩,(R u41 Z2127 41)⟩,⟨⟨Z307,Z2819,Z307,Z307⟩,⟨(R (R Z1011 u24 24) u52 52),Z3449,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1728,Z2262⟩,⟨⟨(R Z483 u9 9),(R Z3021 u57 57),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1159,Z3619,Z1159,Z1159⟩,Z1866,Z2371⟩⟩,⟨⟨⟨Z88,(R u49 Z2527 49),Z88,Z88⟩,⟨(R Z670 u73 73),(R Z3209 u118 118),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1353 25),Z3826,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2024⟩,⟨⟨Z249,(R u113 Z2719 113),Z249,Z249⟩,⟨Z897,Z3333,Z897,Z897⟩,Z1536,(R u41 Z2174 41)⟩,⟨⟨Z332,Z2840,Z332,Z332⟩,⟨(R u116 Z1030 116),Z3495,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1765,(R u41 Z2283 41)⟩,⟨⟨Z512,Z3052,Z512,Z512⟩,⟨Z1176,Z3665,Z1176,Z1176⟩,Z1907,Z2389⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2588 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z712 80),Z3239,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1394,Z3855,Z1394,Z1394⟩,Z2067⟩,⟨⟨Z268,Z2749,Z268,Z268⟩,⟨Z927,Z3378,Z927,Z927⟩,(R u32 Z1561 32),(R u105 Z2210 105)⟩,⟨⟨Z353,Z2958,Z353,Z353⟩,⟨Z1070,Z3531,Z1070,Z1070⟩,Z1799,(R u105 Z2320 105)⟩,⟨⟨Z547,(R u116 Z3093 116),Z547,Z547⟩,⟨Z1199,Z3703,Z1199,Z1199⟩,(R Z1947 u40 40),Z2412⟩⟩,⟨⟨⟨Z185,(R u116 Z2662 116),Z185,Z185⟩,⟨(R Z747 u16 16),Z3262,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1414,Z3872,Z1414,Z1414⟩,(R u41 Z2090 41)⟩,⟨⟨Z289,Z2796,Z289,Z289⟩,⟨(R Z960 u17 17),Z3420,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1599,Z2239⟩,⟨⟨(R u80 Z393 80),Z2990,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R (R Z1119 u24 24) u30 30),Z3570,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R (R Z1842 u4 4) u52 52),Z2347⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z3134,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u25 Z1256 25),Z3750,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1974 u118 118),Z2434⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R u80 Z2480 80),(R Z61 u4 4),(R Z61 u4 4)⟩,⟨(R Z639 u9 9),(R (R Z3184 u30 30) u64 64),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1320 89),Z3780,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z2006⟩,⟨⟨(R u65 Z221 65),(R u49 Z2682 49),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z818 80),Z3320,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u89 Z1478 89),Z3907,(R u89 Z1478 89),(R u89 Z1478 89)⟩,(R u105 Z2146 105)⟩,⟨⟨Z314,Z2823,Z314,Z314⟩,⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z3456,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,(R Z1737 u33 33),Z2266⟩,⟨⟨Z498,Z3031,Z498,Z498⟩,⟨Z1164,Z3639,Z1164,Z1164⟩,Z1875,Z2375⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2531 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z680,Z3225,Z680,Z680⟩,⟨(R u25 Z1357 25),Z3830,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2028⟩,⟨⟨Z256,(R u113 Z2726 113),Z256,Z256⟩,⟨Z902,Z3340,Z902,Z902⟩,Z1546,(R u41 Z2183 41)⟩,⟨⟨Z336,(R (R (R Z2864 u24 24) u40 40) u64 64),Z336,Z336⟩,⟨(R u116 Z1035 116),Z3505,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1773,(R u41 Z2293 41)⟩,⟨⟨Z521,(R (R Z3073 u52 52) u64 64),Z521,Z521⟩,⟨Z1182,Z3672,Z1182,Z1182⟩,(R Z1922 u97 97),Z2396⟩⟩,⟨⟨⟨Z173,(R u116 (R u113 Z2602 113) 116),Z173,Z173⟩,⟨Z735,Z3244,Z735,Z735⟩,⟨Z1402,Z3860,Z1402,Z1402⟩,Z2071⟩,⟨⟨Z273,Z2753,Z273,Z273⟩,⟨(R Z934 u81 81),Z3390,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1568,Z2223⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z2963,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1078,Z3538,Z1078,Z1078⟩,Z1809,Z2331⟩,⟨⟨Z558,Z3105,Z558,Z558⟩,⟨Z1231,Z3716,Z1231,Z1231⟩,Z1951,Z2416⟩⟩,⟨⟨⟨Z189,(R u116 Z2666 116),Z189,Z189⟩,⟨(R u80 Z753 80),Z3293,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1430,Z3876,Z1430,Z1430⟩,(R u105 Z2106 105)⟩,⟨⟨Z293,Z2803,Z293,Z293⟩,⟨Z969,Z3427,Z969,Z969⟩,(R Z1604 u96 96),Z2243⟩,⟨⟨Z398,(R Z2994 u121 121),Z398,Z398⟩,⟨Z1124,Z3582,Z1124,Z1124⟩,(R u116 Z1847 116),Z2354⟩,⟨⟨(R u80 Z602 80),Z3141,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u89 Z1272 89),Z3756,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1989,(R (R Z2457 u16 16) u40 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
