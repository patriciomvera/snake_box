import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s697827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192058031) (lf 57349) (lf 57349)) (node (lf 1253401) (lf 3522863) (lf 1253401) (lf 1253401)) (lf 105015240155307) (lf 5033746447)) (node (node (lf 22541666164741) (lf 66528440295481) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506572230797) (lf 3293523) (lf 121506572230797) (lf 121506572230797)) (lf 4228309015) (lf 8120967193)) (node (node (lf 24740957888517) (lf 140204578693311) (lf 24740957888517) (lf 24740957888517)) (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 33539064438813) (lf 141302345490593)) (node (node (lf 1224988445433233416) (lf 3490065) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 25841543503883) (lf 1630279) (lf 57731139051561))) (node (node (node (lf 2483200005) (lf 132507191877809) (lf 2483200005) (lf 2483200005)) (node (lf 101715631349897) (lf 3277117) (lf 101715631349897) (lf 101715631349897)) (lf 97318524526761) (lf 123709085556881)) (node (node (lf 110510650499205) (lf 69827377979451) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551960982613777399830) (lf 3490145) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 3825655849) (lf 1810525)) (node (node (lf 95117487743109) (lf 141304224751841) (lf 95117487743109) (lf 95117487743109)) (node (lf 56627600613383) (lf 3383707) (lf 56627600613383) (lf 56627600613383)) (lf 4228341791) (lf 1925351)) (node (node (lf 97317584773261) (lf 3522841) (lf 97317584773261) (lf 97317584773261)) (lf 102816082649227) (lf 4899512329) (lf 7181262891))) (node (node (node (lf 1006706695) (lf 68727329169461) (lf 1006706695) (lf 1006706695)) (node (lf 1270046982769172490) (lf 3260741) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 483381) (lf 696341)) (node (node (lf 5033271307) (lf 68727732019261) (lf 5033271307) (lf 5033271307)) (node (lf 8191210140627843104910) (lf 3539303) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 136901614297257) (lf 16980353229)) (node (node (lf 17043571204107) (lf 3293443) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981531660455) (lf 2031736) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015642808479) (lf 15369543845)) (node (node (lf 46730922074117) (lf 3473695) (lf 46730922074117) (lf 46730922074117)) (lf 59927477723149) (lf 58829040082955) (lf 62129722662989))) (node (node (node (lf 11208351879) (lf 69826975162423) (lf 11208351879) (lf 11208351879)) (node (lf 51129237069837) (lf 3342667) (lf 51129237069837) (lf 51129237069837)) (lf 7852171301) (lf 5839052823)) (node (node (lf 13624369291) (lf 140754468896988) (lf 13624369291) (lf 13624369291)) (node (lf 1008894837821472912) (lf 3539313) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341803) (lf 6376054815)) (node (node (lf 81604190059559036492267526) (lf 3178761) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 10920940888539839889416) (lf 55530505183301) (lf 16040911015)) (node (node (lf 1237015) (lf 3522857) (lf 1237015) (lf 1237015)) (lf 96768634421388) (lf 12249124504285601153092) (lf 69826572574823)))) (node (node (node (node (lf 1106053) (lf 1144046262788374758) (lf 1106053) (lf 1106053)) (node (lf 3825410071) (lf 3277107) (lf 3825410071) (lf 3825410071)) (lf 96218744414351) (lf 7449665551)) (node (node (lf 40133852274697) (lf 8121032761) (lf 40133852274697) (lf 40133852274697)) (node (lf 990879889489084556) (lf 3277145) (lf 990879889489084556) (lf 990879889489084556)) (lf 7986405399) (lf 12691900401952093700120)) (node (node (lf 80999653353768227677749252) (lf 9445881521099734106302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 3219847) (lf 99517413499013) (lf 99517413499013)) (lf 4094074909) (lf 1153045214564942032)) (node (node (lf 149534722326536) (lf 3227925) (lf 149534722326536) (lf 149534722326536)) (lf 58827831894059) (lf 12027736550504451858438) (lf 66527500509225))) (node (node (node (lf 9463472261) (lf 132507124760752) (lf 9463472261) (lf 9463472261)) (node (lf 828746454143238280) (lf 3277119) (lf 828746454143238280) (lf 828746454143238280)) (lf 132503030849705) (lf 132505178546321)) (node (node (lf 92919001391241) (lf 140204713140459) (lf 92919001391241) (lf 92919001391241)) (node (lf 88521357615247) (lf 3195235) (lf 88521357615247) (lf 88521357615247)) (lf 66524279136297) (lf 68725987057741)) (node (node (lf 112711552868493) (lf 1157564759124410592) (lf 112711552868493) (lf 112711552868493)) (node (lf 10846928735012546469894) (lf 3539327) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 8523341879) (lf 7852597349)) (node (node (lf 114910844559497) (lf 3277083) (lf 114910844559497) (lf 114910844559497)) (lf 1053944578930204810) (lf 114912455614661) (lf 16040943787))) (node (node (node (lf 1543626759) (lf 139104933028069) (lf 1543626759) (lf 1543626759)) (node (lf 102814874558603) (lf 3227975) (lf 102814874558603) (lf 102814874558603)) (lf 1532085) (lf 7852433477)) (node (node (lf 2885902347) (lf 14020088513050675347548) (lf 2885902347) (lf 2885902347)) (node (lf 88521357631633) (lf 3359083) (lf 88521357631633) (lf 88521357631633)) (lf 136901614280857) (lf 123709890863261)) (node (node (lf 25839664226311) (lf 3375365) (lf 25839664226311) (lf 25839664226311)) (lf 31338833174565) (lf 860289795624386718) (lf 7986815079)) (node (node (lf 46732801122309) (lf 3227941) (lf 46732801122309) (lf 46732801122309)) (lf 11068532865973856059404) (lf 129206375243915) (lf 62129722466349))) (node (node (node (lf 13356032135) (lf 13798732086115580952630) (lf 13356032135) (lf 13356032135)) (node (lf 51131384569877) (lf 3490125) (lf 51131384569877) (lf 51131384569877)) (lf 12416622741) (lf 6510272537)) (node (node (lf 15944059559947) (lf 69827243663423) (lf 15944059559947) (lf 15944059559947)) (node (lf 55528357437477) (lf 3309941) (lf 55528357437477) (lf 55528357437477)) (lf 8254873643) (lf 17114603743)) (node (node (lf 96216999387271) (lf 3358987) (lf 96216999387271) (lf 96216999387271)) (lf 92919941079177) (lf 46734412128261) (lf 1108016365720617126)) (node (node (lf 30238650327047) (lf 3309867) (lf 30238650327047) (lf 30238650327047)) (lf 61026049810471) (lf 12249124504285601103884) (lf 69826572574767)))) (node (node (node (node (lf 1089541) (lf 1657386792662171752) (lf 1089541) (lf 1089541)) (node (lf 3825410057) (lf 3424565) (lf 3825410057) (lf 3825410057)) (lf 131404458746023) (lf 1504262753647902734)) (node (node (lf 84122371432583) (lf 141303956283577) (lf 84122371432583) (lf 84122371432583)) (node (lf 34636696870935) (lf 3244381) (lf 34636696870935) (lf 34636696870935)) (lf 16577405111) (lf 1810587)) (node (node (lf 81000834017453136398098436) (lf 9408965512754617893054) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1026919682362613892) (lf 3342715) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8389107741) (lf 1153045214564843680)) (node (node (lf 88520417992841) (lf 3162391) (lf 88520417992841) (lf 88520417992841)) (lf 10994736881380184383498) (lf 1646665) (lf 8255283307))) (node (node (node (lf 10000375941) (lf 2007157) (lf 10000375941) (lf 10000375941)) (node (lf 17044376608779) (lf 3375425) (lf 17044376608779) (lf 17044376608779)) (lf 132503030833297) (lf 1080978823225868432)) (node (node (lf 6198790635083801870468) (lf 16980598971) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105014032031895) (lf 3342691) (lf 105014032031895) (lf 105014032031895)) (lf 31339638497305) (lf 51132995575837)) (node (node (lf 112711552966797) (lf 3162371) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218610196615) (lf 1294366) (lf 96218610196615) (lf 96218610196615)) (lf 34638576082975) (lf 7315693637)) (node (node (lf 7674638256168252850316) (lf 3391773) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 24741897609229) (lf 114362699792580) (lf 1126030764498567338))) (node (node (node (lf 4764917767) (lf 138555110105316) (lf 4764917767) (lf 4764917767)) (node (lf 10671579275) (lf 3375433) (lf 10671579275) (lf 10671579275)) (lf 4094107701) (lf 712775)) (node (node (lf 9597722763) (lf 114852565098911132447113276) (lf 9597722763) (lf 9597722763)) (node (lf 123705863954577) (lf 3260781) (lf 123705863954577) (lf 123705863954577)) (lf 1116994424628740248) (lf 1826911)) (node (node (lf 3154255887) (lf 3482023) (lf 3154255887) (lf 3154255887)) (lf 57728185999399) (lf 175926021685304) (lf 7449927751)) (node (node (lf 10182981059645284720644) (lf 3162407) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 97318390292621) (lf 59928551710789) (lf 68726792233005))) (node (node (node (lf 22541129293831) (lf 140204310323383) (lf 22541129293831) (lf 22541129293831)) (node (lf 10478164998020038606868) (lf 3440975) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16443154581) (lf 6510256201)) (node (node (lf 42333143932939) (lf 14093884496544902529118) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 16845889723) (lf 139653010940062)) (node (node (lf 711647915559436422) (lf 3260685) (lf 711647915559436422) (lf 711647915559436422)) (lf 6789194545579406164104) (lf 11953940565910847266820) (lf 66527500755017)) (node (node (lf 10256777044238889312262) (lf 3457325) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 61026049777679) (lf 121509793800333) (lf 7449960495)))) (node (node (node (node (lf 4630585349) (lf 202317723713640) (lf 4630585349) (lf 4630585349)) (node (lf 101715094462613) (lf 3277113) (lf 101715094462613) (lf 101715094462613)) (lf 8781442908838841073806) (lf 123709085556937)) (node (node (lf 110511187370119) (lf 140754200477880) (lf 110511187370119) (lf 110511187370119)) (node (lf 52231030431767) (lf 3318163) (lf 52231030431767) (lf 52231030431767)) (lf 16577388711) (lf 2056395)) (node (node (lf 95118293049483) (lf 141304358969585) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841275035655) (lf 3473789) (lf 25841275035655) (lf 25841275035655)) (lf 68723570745373) (lf 876647)) (node (node (lf 114910844559503) (lf 3293463) (lf 114910844559503) (lf 114910844559503)) (lf 129204361732267) (lf 7047028807) (lf 7449960523))) (node (node (node (lf 13221666949) (lf 66528306045013) (lf 13221666949) (lf 13221666949)) (node (lf 10404224882845128286218) (lf 3506497) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1080961229026328720) (lf 22683500628)) (node (node (lf 1138699) (lf 2072701) (lf 1138699) (lf 1138699)) (node (lf 122608365592727) (lf 3539301) (lf 122608365592727) (lf 122608365592727)) (lf 8120639513) (lf 12839492372788570325020)) (node (node (lf 7527046286980976582794) (lf 3227907) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127004935774343) (lf 1638472) (lf 127004935774343) (lf 127004935774343)) (lf 96114251522628260181950494) (lf 6778560549)) (node (node (lf 15944596496389) (lf 3522845) (lf 15944596496389) (lf 15944596496389)) (lf 59926403964941) (lf 114362699776136) (lf 68726792478797))) (node (node (node (lf 10134560903) (lf 2023543) (lf 10134560903) (lf 10134560903)) (node (lf 15944730714125) (lf 3539273) (lf 15944730714125) (lf 15944730714125)) (lf 4094074917) (lf 6376054855)) (node (node (lf 10403045515) (lf 140754468946164) (lf 10403045515) (lf 10403045515)) (node (lf 123705863905425) (lf 3441009) (lf 123705863905425) (lf 123705863905425)) (lf 4228358203) (lf 8523620447)) (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (lf 57727112224777) (lf 21475344440) (lf 6912794663)) (node (node (lf 99516071190661) (lf 3309863) (lf 99516071190661) (lf 99516071190661)) (lf 96768634470564) (lf 59928551710733) (lf 1957999))) (node (node (node (lf 40134925950983) (lf 139654554501302) (lf 40134925950983) (lf 40134925950983)) (node (lf 88521223397525) (lf 3162451) (lf 88521223397525) (lf 88521223397525)) (lf 3825655847) (lf 5704851481)) (node (node (lf 42332338626565) (lf 14093884494345342271550) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773348927599102173188) (lf 3375481) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1126004372998013082) (lf 123710025212113)) (node (node (lf 783713206178758790) (lf 3375377) (lf 783713206178758790) (lf 783713206178758790)) (lf 828759099802173576) (lf 125907840311429) (lf 62129454227529)) (node (node (lf 100615582834823) (lf 3408175) (lf 100615582834823) (lf 100615582834823)) (lf 11142328850567594852366) (lf 990906280989769868) (lf 8523735087))))) (node (node (node (node (node (lf 90117) (lf 140203907735727) (lf 90117) (lf 90117)) (node (lf 13745439023113) (lf 3162419) (lf 13745439023113) (lf 13745439023113)) (lf 131403519221931) (lf 7449862219)) (node (node (lf 40133852209157) (lf 8121147449) (lf 40133852209157) (lf 40133852209157)) (node (lf 720662262378037388) (lf 3342675) (lf 720662262378037388) (lf 720662262378037388)) (lf 7986470967) (lf 8120770585)) (node (node (lf 42333143932933) (lf 140204310388959) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517145063557) (lf 3162491) (lf 99517145063557) (lf 99517145063557)) (lf 68723570860077) (lf 141302345474257)) (node (node (lf 1224988445433233416) (lf 3522833) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 58827026571307) (lf 5839069255) (lf 66528037642313))) (node (node (node (lf 4630683653) (lf 141303419117745) (lf 4630683653) (lf 4630683653)) (node (lf 6789122479188201341064) (lf 3309885) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97318524526737) (lf 132505178579089)) (node (node (lf 92919001325701) (lf 68727732002875) (lf 92919001325701) (lf 92919001325701)) (node (lf 10551960982613777399822) (lf 3514795) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 3825655833) (lf 53332555767885)) (node (node (lf 112709673787525) (lf 141304224686305) (lf 112709673787525) (lf 112709673787525)) (node (lf 30239724199943) (lf 3408255) (lf 30239724199943) (lf 30239724199943)) (lf 8523341883) (lf 15705358564)) (node (node (lf 114909770817677) (lf 3162395) (lf 114909770817677) (lf 114909770817677)) (lf 129205167055019) (lf 57729259970569) (lf 109412288176133265261412394))) (node (node (node (lf 1543577607) (lf 13724936103172250435636) (lf 1543577607) (lf 1543577607)) (node (lf 87421711769739) (lf 3293509) (lf 87421711769739) (lf 87421711769739)) (lf 483383) (lf 6241820741)) (node (node (lf 1812062219) (lf 68727731888189) (lf 1812062219) (lf 1812062219)) (node (lf 8191210140627843072142) (lf 3178857) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136901614297241) (lf 14832738461)) (node (node (lf 25839664226315) (lf 3318163) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981128999046) (lf 2064508) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200551833775) (lf 134155788124324)) (node (node (lf 29139004465157) (lf 3490079) (lf 29139004465157) (lf 29139004465157)) (lf 11068316684945203691532) (lf 1486246156249423882) (lf 62129722662957))) (node (node (node (lf 13355835527) (lf 69826975031351) (lf 13355835527) (lf 13355835527)) (node (lf 51131384569883) (lf 3375437) (lf 51131384569883) (lf 51131384569883)) (lf 7852171285) (lf 7986667543)) (node (node (lf 13624500363) (lf 2089087) (lf 13624500363) (lf 13624500363)) (node (lf 1351717) (lf 3178869) (lf 1351717) (lf 1351717)) (lf 4228341787) (lf 69825364418591)) (node (node (lf 87420906365067) (lf 3211529) (lf 87420906365067) (lf 87420906365067)) (lf 10920940896786378440712) (lf 42336097181701) (lf 16577781959)) (node (node (lf 17044108140551) (lf 3195179) (lf 17044108140551) (lf 17044108140551)) (lf 1433647) (lf 12249052438445024641036) (lf 7584211047)))) (node (node (node (node (lf 1138821) (lf 1080995317913796782) (lf 1138821) (lf 1138821)) (node (lf 31337759285257) (lf 3309875) (lf 31337759285257) (lf 31337759285257)) (lf 131403384971431) (lf 7449862159)) (node (node (lf 40134926016521) (lf 13872496543863466164280) (lf 40134926016521) (lf 40134926016521)) (node (lf 990878240020267148) (lf 3293529) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819308727) (lf 1827037)) (node (node (lf 81000833945388945089052676) (lf 9445881521099733975230) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 3244411) (lf 125906229502117) (lf 125906229502117)) (lf 8389107765) (lf 1013431976714698912)) (node (node (lf 88520417992845) (lf 3277077) (lf 88520417992845) (lf 88520417992845)) (lf 58827026554891) (lf 127007083520135) (lf 108807751456828358694338600))) (node (node (node (lf 10000343173) (lf 1153054011731607728) (lf 10000343173) (lf 10000343173)) (node (lf 828750302635278472) (lf 3309887) (lf 828750302635278472) (lf 828750302635278472)) (lf 132503030849681) (lf 132506252353681)) (node (node (lf 110511187435657) (lf 17114833147) (lf 110511187435657) (lf 110511187435657)) (node (lf 88521357582479) (lf 3228003) (lf 88521357582479) (lf 88521357582479)) (lf 3825639465) (lf 53332555702301)) (node (node (lf 95118293049477) (lf 1157564759124345056) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192706764806) (lf 1179664) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 4228243487) (lf 7047258181)) (node (node (lf 6493974569610265067656) (lf 3293467) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1053944579064422538) (lf 110514274869385) (lf 16846250187))) (node (node (node (lf 2617368583) (lf 139104933028021) (lf 2617368583) (lf 2617368583)) (node (lf 10537361547) (lf 3260743) (lf 10537361547) (lf 10537361547)) (lf 1532087) (lf 5704818709)) (node (node (lf 5033385995) (lf 14020088513050675347516) (lf 5033385995) (lf 5033385995)) (node (lf 123705863954589) (lf 3391851) (lf 123705863954589) (lf 123705863954589)) (lf 136901614182553) (lf 139103322218653)) (node (node (lf 1140973575) (lf 3391749) (lf 1140973575) (lf 1140973575)) (lf 22542605918217) (lf 1144019321196298414) (lf 7047274567)) (node (node (lf 10182836931263069331460) (lf 3260709) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 90673421238057828838834188) (lf 128656552321162) (lf 68726792429645))) (node (node (node (lf 7305658333200028598407) (lf 140204444672231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51131384569869) (lf 3539277) (lf 51131384569869) (lf 51131384569869)) (lf 16443187381) (lf 8120885321)) (node (node (lf 24740152582155) (lf 69827243532351) (lf 24740152582155) (lf 24740152582155)) (node (lf 29139809902597) (lf 3342709) (lf 29139809902597) (lf 29139809902597)) (lf 8254873627) (lf 15101321375)) (node (node (lf 96217938927759) (lf 3391755) (lf 96217938927759) (lf 96217938927759)) (lf 101716705222821) (lf 55530505150469) (lf 66528037642343)) (node (node (lf 47830836371463) (lf 3326251) (lf 47830836371463) (lf 47830836371463)) (lf 34637770743823) (lf 121510062301387) (lf 7584210991)))) (node (node (node (node (lf 872488965) (lf 1657386792662171752) (lf 872488965) (lf 872488965)) (node (lf 10330428896601853558792) (lf 3522869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 131403384938639) (lf 1504262754990112782)) (node (node (lf 92918464454791) (lf 140754200477940) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870927) (lf 3277149) (lf 34636696870927) (lf 34636696870927)) (lf 12819292311) (lf 1827019)) (node (node (lf 86321394720907) (lf 141304359002361) (lf 86321394720907) (lf 86321394720907)) (node (lf 1026919682631049348) (lf 3391869) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 33538661785629) (lf 1153045214430625952)) (node (node (lf 97316511015049) (lf 3211543) (lf 97316511015049) (lf 97316511015049)) (lf 10994736881380318601226) (lf 4899528773) (lf 7315742795))) (node (node (node (lf 11074117765) (lf 68727597867109) (lf 11074117765) (lf 11074117765)) (node (lf 32437673631771) (lf 3408193) (lf 32437673631771) (lf 32437673631771)) (lf 132503030800529) (lf 1080987069898653840)) (node (node (lf 7379382255801213173892) (lf 17114816747) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122606218076303) (lf 3391845) (lf 122606218076303) (lf 122606218076303)) (lf 66524279119913) (lf 68725718556701)) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005338443943) (lf 1376296) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 7315693605)) (node (node (lf 7674638256168252850312) (lf 3440925) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 59926403964965) (lf 936859236700815496) (lf 68727060930667))) (node (node (node (lf 4765048839) (lf 138555110105268) (lf 4765048839) (lf 4765048839)) (node (lf 12550660251) (lf 3408201) (lf 12550660251) (lf 12550660251)) (lf 3825639461) (lf 974935)) (node (node (lf 10403029131) (lf 14020088509751603462204) (lf 10403029131) (lf 10403029131)) (node (lf 88521223381137) (lf 3285391) (lf 88521223381137) (lf 88521223381137)) (lf 1116994424628641944) (lf 6510338135)) (node (node (lf 25840603750411) (lf 3514795) (lf 25840603750411) (lf 25840603750411)) (lf 57727112241161) (lf 175926021685304) (lf 7449927719)) (node (node (lf 10182981059645553156100) (lf 3211559) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 95119232770189) (lf 42336231399437) (lf 110016824881924623630630956))) (node (node (node (lf 40133315338247) (lf 139654621749478) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164998020038606860) (lf 3457359) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1098979476296204436) (lf 8120967253)) (node (node (lf 42334217674763) (lf 14093884496544902529086) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528357404677) (lf 3277175) (lf 55528357404677) (lf 55528357404677)) (lf 12550758555) (lf 1843297)) (node (node (lf 783705509597364358) (lf 3293453) (lf 783705509597364358) (lf 783705509597364358)) (lf 828759099802173604) (lf 11953940565911115702276) (lf 66527500754985)) (node (node (lf 10256777044239291965446) (lf 3506477) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 11142112669538808283150) (lf 990906280989769924) (lf 8523735143)))) (node (node (node (node (lf 1409392645) (lf 202317723697256) (lf 1409392645) (lf 1409392645)) (node (lf 101715094462601) (lf 3326265) (lf 101715094462601) (lf 101715094462601)) (lf 8781505959783715651726) (lf 132505178579145)) (node (node (lf 110512261111943) (lf 140754200461496) (lf 110512261111943) (lf 110512261111943)) (node (lf 52231030431759) (lf 3375457) (lf 52231030431759) (lf 52231030431759)) (lf 16577388695) (lf 1663131)) (node (node (lf 112710479093899) (lf 141304358969569) (lf 112710479093899) (lf 112710479093899)) (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (lf 95509714816837451367415836) (lf 194620672491620)) (node (node (lf 88520417976457) (lf 3326231) (lf 88520417976457) (lf 88520417976457)) (lf 102815948431499) (lf 4899528713) (lf 7449960491))) (node (node (node (lf 13221798021) (lf 66528305913909) (lf 13221798021) (lf 13221798021)) (node (lf 1270031589472165898) (lf 3522881) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 1080961229026295952) (lf 761941)) (node (node (lf 1006739467) (lf 68727732084829) (lf 1006739467) (lf 1006739467)) (node (lf 7010483411371519295630) (lf 3359079) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66524279021593) (lf 15101305037)) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617059360903) (lf 1671244) (lf 100617059360903) (lf 100617059360903)) (lf 105015911243935) (lf 107598678076773038304034852)) (node (node (lf 29139004497941) (lf 3359007) (lf 29139004497941) (lf 29139004497941)) (lf 33538124849165) (lf 1663051) (lf 68726792478765))) (node (node (node (lf 11208302727) (lf 69827109511271) (lf 11208302727) (lf 11208302727)) (node (lf 33537051025429) (lf 3244363) (lf 33537051025429) (lf 33537051025429)) (lf 4094074901) (lf 7986733143)) (node (node (lf 11476787339) (lf 1153060609606975708) (lf 11476787339) (lf 11476787339)) (node (lf 725166411895472272) (lf 3457393) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124075) (lf 6510338079)) (node (node (lf 2080497671) (lf 3424519) (lf 2080497671) (lf 2080497671)) (lf 57728185999369) (lf 21475328056) (lf 108203214782563847118569510)) (node (node (lf 85772108734596) (lf 3326247) (lf 85772108734596) (lf 85772108734596)) (lf 792728653582860428) (lf 59929625468997) (lf 69826572574827))) (node (node (node (lf 13745036271621) (lf 2039929) (lf 13745036271621) (lf 13745036271621)) (node (lf 121506840682651) (lf 3195219) (lf 121506840682651) (lf 121506840682651)) (lf 3825655831) (lf 8120868889)) (node (node (lf 24740957921293) (lf 141304358887647) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348927599370608644) (lf 3424633) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4094124077) (lf 141302345490653)) (node (node (lf 1187857) (lf 3408145) (lf 1187857) (lf 1187857)) (lf 828759099802157192) (lf 112163609419908) (lf 62129454227497)) (node (node (lf 100615985488007) (lf 3440943) (lf 100615985488007) (lf 100615985488007)) (lf 11142328850567594819598) (lf 990904631520952460) (lf 140203907735787))))) (node (node (node (node (node (lf 90119) (lf 140203773485231) (lf 90119) (lf 90119)) (node (lf 31337759301641) (lf 3195187) (lf 31337759301641) (lf 31337759301641)) (lf 97318524477583) (lf 6375956495)) (node (node (lf 40134925950981) (lf 8121131113) (lf 40134925950981) (lf 40134925950981)) (node (lf 8117288054694580748428) (lf 3178841) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3691307031) (lf 12691792315561036808216)) (node (node (lf 42334217674757) (lf 140204310388927) (lf 42334217674757) (lf 42334217674757)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860061) (lf 141302345474209)) (node (node (lf 149534722342924) (lf 3178773) (lf 149534722342924) (lf 149534722342924)) (lf 58826892337163) (lf 6912811079) (lf 66528037642281))) (node (node (node (lf 4630814725) (lf 140753663541456) (lf 4630814725) (lf 4630814725)) (node (lf 720660063086346376) (lf 3211583) (lf 720660063086346376) (lf 720660063086346376)) (lf 132503030849709) (lf 132506252353737)) (node (node (lf 110511187370117) (lf 1702428837122228282) (lf 110511187370117) (lf 110511187370117)) (node (lf 10551960982613777367054) (lf 3539297) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8120639543) (lf 68725987057749)) (node (node (lf 95118293082253) (lf 141303956250849) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 3473791) (lf 56628540203047) (lf 56628540203047)) (lf 4228309039) (lf 1876069)) (node (node (lf 97317584773257) (lf 3195163) (lf 97317584773257) (lf 97317584773257)) (lf 129204361715851) (lf 7047028745) (lf 16846282987))) (node (node (node (lf 2617319431) (lf 13724918087123332661300) (lf 2617319431) (lf 2617319431)) (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (lf 168229171806260) (lf 7852499029)) (node (node (lf 2885804043) (lf 68727329235005) (lf 2885804043) (lf 2885804043)) (node (lf 8191210140077751713934) (lf 3211625) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 101716973658265) (lf 16980353181)) (node (node (lf 1140973579) (lf 3326211) (lf 1140973579) (lf 1140973579)) (node (lf 1035927981531652230) (lf 2080894) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551833759) (lf 1892455)) (node (node (lf 46731190509573) (lf 3522847) (lf 46731190509573) (lf 46731190509573)) (lf 11068532865973856059428) (lf 15772262603) (lf 68727060930637))) (node (node (node (lf 11208417415) (lf 13798732086666477617206) (lf 11208417415) (lf 11208417415)) (node (lf 33537050976269) (lf 3391821) (lf 33537050976269) (lf 33537050976269)) (lf 93091568025198314593222676) (lf 6510272585)) (node (node (lf 7453250302387237781643) (lf 69827243728959) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140078370853) (lf 3228021) (lf 29140078370853) (lf 29140078370853)) (lf 8254906427) (lf 8523603999)) (node (node (lf 96216999387275) (lf 3260681) (lf 96216999387275) (lf 96216999387275)) (lf 10920940896786378424328) (lf 46734143692805) (lf 16577781927)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (lf 34637770743847) (lf 12249124496039062568972) (lf 62129856897071)))) (node (node (node (node (lf 1138823) (lf 1144045712696983726) (lf 1138823) (lf 1138823)) (node (lf 1677893641) (lf 3326259) (lf 1677893641) (lf 1677893641)) (lf 131404458746027) (lf 1504262754990112838)) (node (node (lf 40134926082057) (lf 141303956300021) (lf 40134926082057) (lf 40134926082057)) (node (lf 990879889489035404) (lf 3342681) (lf 990879889489035404) (lf 990879889489035404)) (lf 12416639143) (lf 1810635)) (node (node (lf 81000834017446539126980612) (lf 9445881521099197104318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 3277179) (lf 125905692565637) (lf 125905692565637)) (lf 4094009373) (lf 1153045214564941984)) (node (node (lf 97316511015053) (lf 3293461) (lf 97316511015053) (lf 97316511015053)) (lf 10994520702001000833034) (lf 15436677319) (lf 1925227))) (node (node (node (lf 11074084997) (lf 1153054011731607728) (lf 11074084997) (lf 11074084997)) (node (lf 828750302635262088) (lf 3326271) (lf 828750302635262088) (lf 828750302635262088)) (lf 97318390276241) (lf 1080987069898653896)) (node (node (lf 110512261177481) (lf 140204713140411) (lf 110512261177481) (lf 110512261177481)) (node (lf 105014166282391) (lf 3260771) (lf 105014166282391) (lf 105014166282391)) (lf 3825639449) (lf 68725987057693)) (node (node (lf 112710479093893) (lf 1157564758855909600) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 1245208) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8523341871) (lf 7047258149)) (node (node (lf 7674566190327676371080) (lf 3326235) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417261) (lf 114912455614601) (lf 16846250155))) (node (node (node (lf 4764852231) (lf 136905641205941) (lf 4764852231) (lf 4764852231)) (node (lf 12550643867) (lf 3293511) (lf 12550643867) (lf 12550643867)) (lf 12483739828) (lf 7852433429)) (node (node (lf 5033517067) (lf 14020088513050675216444) (lf 5033517067) (lf 5033517067)) (node (lf 88521357598865) (lf 3457387) (lf 88521357598865) (lf 88521357598865)) (lf 833265998702641304) (lf 139103053652125)) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (lf 57727112241189) (lf 1144019321196298398) (lf 7047274535)) (node (node (lf 10182981046451145187332) (lf 3309861) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11068532865973856010252) (lf 1679437) (lf 68726792429613))) (node (node (node (lf 1122313) (lf 140204444672183) (lf 1122313) (lf 1122313)) (node (lf 10478020865789331144716) (lf 3359055) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12148056213) (lf 5839069209)) (node (node (lf 42332338626571) (lf 69826975227967) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528894308389) (lf 3211639) (lf 55528894308389) (lf 55528894308389)) (lf 12819325099) (lf 140202833862815)) (node (node (lf 96217938911371) (lf 3178765) (lf 96217938911371) (lf 96217938911371)) (lf 97318121808009) (lf 55531042021381) (lf 62129454243913)) (node (node (lf 47832447049751) (lf 3391789) (lf 47832447049751) (lf 47832447049751)) (lf 61027123585067) (lf 114912724033677) (lf 8523735147)))) (node (node (node (node (lf 1409359877) (lf 1657386792662171752) (lf 1409359877) (lf 1409359877)) (node (lf 88520954929301) (lf 3178809) (lf 88520954929301) (lf 88520954929301)) (lf 7010555477762724118670) (lf 1504262754990080014)) (node (node (lf 110510650499207) (lf 1153058410315284664) (lf 110510650499207) (lf 110510650499207)) (node (lf 52231030431771) (lf 3342685) (lf 52231030431771) (lf 52231030431771)) (lf 16577454263) (lf 2056415)) (node (node (lf 95117487743115) (lf 141304359002353) (lf 95117487743115) (lf 95117487743115)) (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 843877)) (node (node (lf 114908697059465) (lf 3227927) (lf 114908697059465) (lf 114908697059465)) (lf 102816082665643) (lf 57729259987013) (lf 7315742763))) (node (node (node (lf 13221601413) (lf 68727597867093) (lf 13221601413) (lf 13221601413)) (node (lf 32437539397643) (lf 3440961) (lf 32437539397643) (lf 32437539397643)) (lf 797232803100295312) (lf 1080987069898621072)) (node (node (lf 7379454313395251101828) (lf 140204578791611) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105014031999119) (lf 3424613) (lf 105014031999119) (lf 105014031999119)) (lf 3825541145) (lf 68725718491165)) (node (node (lf 7526974222789667537028) (lf 3195139) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100616656707719) (lf 1409068) (lf 100616656707719) (lf 100616656707719)) (lf 69823216672815) (lf 7852564549)) (node (node (lf 7674638256168252833928) (lf 3473693) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538124898317) (lf 110514207752328) (lf 62129722712141))) (node (node (node (lf 79187223900077411688054791) (lf 136355885383860) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12550627467) (lf 3424585) (lf 12550627467) (lf 12550627467)) (lf 3825639445) (lf 712727)) (node (node (lf 11476770955) (lf 141304224768245) (lf 11476770955) (lf 11476770955)) (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (lf 1116994424494424216) (lf 69825498701911)) (node (node (lf 2080497675) (lf 3547567) (lf 2080497675) (lf 2080497675)) (lf 31338833158153) (lf 175926021685304) (lf 7986798663)) (node (node (lf 86321931657349) (lf 3227943) (lf 86321931657349) (lf 86321931657349)) (lf 97318390243469) (lf 59929625469003) (lf 110016382146554406048989228))) (node (node (node (lf 22541666164743) (lf 139654621749430) (lf 22541666164743) (lf 22541666164743)) (node (lf 85837127663780156267462668) (lf 3490127) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1499191) (lf 6510256153)) (node (node (lf 15944059559941) (lf 14093884496544902398014) (lf 15944059559941) (lf 15944059559941)) (node (lf 55528894275589) (lf 3309943) (lf 55528894275589) (lf 55528894275589)) (lf 16845856939) (lf 6510338141)) (node (node (lf 783713206245908618) (lf 3326221) (lf 783713206245908618) (lf 783713206245908618)) (lf 792726454291169416) (lf 125907840344261) (lf 57731273269289)) (node (node (lf 87421443301511) (lf 3522861) (lf 87421443301511) (lf 87421443301511)) (lf 11142328850567594852390) (lf 8117504253868195217548) (lf 69826438291503)))) (node (node (node (node (lf 2483134469) (lf 141303419363537) (lf 2483134469) (lf 2483134469)) (node (lf 88520954912905) (lf 3178813) (lf 88520954912905) (lf 88520954912905)) (lf 8781505959783715618958) (lf 114912724066449)) (node (node (lf 84122371432581) (lf 2056315) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551816850382935736334) (lf 3408225) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 9076653869361651826838) (lf 2056347)) (node (node (lf 112711552835723) (lf 141304358904033) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239321546759) (lf 3539325) (lf 30239321546759) (lf 30239321546759)) (lf 1564735) (lf 1892581)) (node (node (lf 97316510998665) (lf 3408153) (lf 97316510998665) (lf 97316510998665)) (lf 129205167038635) (lf 57729259986953) (lf 8255266891))) (node (node (node (lf 7231862348606289805445) (lf 68727329300565) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1270046982769180699) (lf 3547567) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1080961228892078224) (lf 696389)) (node (node (lf 1812045835) (lf 68727732084797) (lf 1812045835) (lf 1812045835)) (node (lf 8191075032088930599054) (lf 3424615) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 94300641405253634983526424) (lf 16980386013)) (node (node (lf 7527046286980976582788) (lf 3260675) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005875364007) (lf 1835104) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 16443547845)) (node (node (lf 46731190542357) (lf 3408159) (lf 46731190542357) (lf 46731190542357)) (lf 59927477723173) (lf 7181279307) (lf 59930564993069))) (node (node (node (lf 13355786375) (lf 69827109511255) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069845) (lf 3260747) (lf 51129237069845) (lf 51129237069845)) (lf 7852236853) (lf 6376054807)) (node (node (lf 13624270987) (lf 140754468946140) (lf 13624270987) (lf 13624270987)) (node (lf 1008894837821505688) (lf 3482023) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4094124059) (lf 69825498701855)) (node (node (lf 3154239495) (lf 3457287) (lf 3154239495) (lf 3154239495)) (lf 10920724715757726105608) (lf 1613893) (lf 16577847527)) (node (node (lf 98966248267908) (lf 3408169) (lf 98966248267908) (lf 98966248267908)) (lf 96768634470540) (lf 51132458639373) (lf 7584211051))) (node (node (node (lf 22541129293829) (lf 66528440393785) (lf 22541129293829) (lf 22541129293829)) (node (lf 86322065875085) (lf 3227987) (lf 86322065875085) (lf 86322065875085)) (lf 7986421815) (lf 8120967241)) (node (node (lf 42333143965709) (lf 140204578889967) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 4094124061) (lf 123710025212065)) (node (node (lf 9346855575561) (lf 3440913) (lf 9346855575561) (lf 9346855575561)) (lf 1400875) (lf 125357748953220) (lf 66527500738633)) (node (node (lf 100065759912070) (lf 3457327) (lf 100065759912070) (lf 100065759912070)) (lf 91277957943849737030778894) (lf 990906280989720716) (lf 132507192090799))))) (node (node (node (node (node (lf 141837671120900) (lf 140203773452463) (lf 141837671120900) (lf 141837671120900)) (node (lf 1677910025) (lf 3227955) (lf 1677910025) (lf 1677910025)) (lf 105015105904807) (lf 7449698319)) (node (node (lf 22541666230281) (lf 8121131065) (lf 22541666230281) (lf 22541666230281)) (node (lf 990879889489084564) (lf 3211609) (lf 990879889489084564) (lf 990879889489084564)) (lf 7986405415) (lf 12691900407449786155032)) (node (node (lf 42334217805837) (lf 9445881521099734106334) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905424130181) (lf 3195259) (lf 125905424130181) (lf 125905424130181)) (lf 4094074925) (lf 141302345375905)) (node (node (lf 149534722342920) (lf 3195157) (lf 149534722342920) (lf 149534722342920)) (lf 32438747488267) (lf 4899528711) (lf 62129453998121))) (node (node (node (lf 78582687194285503361908741) (lf 140753663541424) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 828750302635278484) (lf 3244351) (lf 828750302635278484) (lf 828750302635278484)) (lf 97318524493969) (lf 123709085524113)) (node (node (lf 110512261111941) (lf 1702429936633856058) (lf 110512261111941) (lf 110512261111941)) (node (lf 86441664369572064459407374) (lf 3162467) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 31339772715033) (lf 53332555767837)) (node (node (lf 112710479126669) (lf 1157564759124410608) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628003266567) (lf 3506559) (lf 56628003266567) (lf 56628003266567)) (lf 4228309023) (lf 7315726437)) (node (node (lf 114909770817673) (lf 3244315) (lf 114909770817673) (lf 114909770817673)) (lf 1053937981860438154) (lf 12101532526851584983048) (lf 16040943819))) (node (node (node (lf 4764803079) (lf 13724936101521842143284) (lf 4764803079) (lf 4764803079)) (node (lf 10671595675) (lf 3211591) (lf 10671595675) (lf 10671595675)) (lf 1499317) (lf 6241820693)) (node (node (lf 5033287691) (lf 68726792364093) (lf 5033287691) (lf 5033287691)) (node (lf 88521357631641) (lf 3309929) (lf 88521357631641) (lf 88521357631641)) (lf 136901614280873) (lf 139103322218701)) (node (node (lf 17043571204103) (lf 3350935) (lf 17043571204103) (lf 17043571204103)) (lf 1384489) (lf 140200551768223) (lf 7449944167)) (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (lf 11068532857727317475340) (lf 13758980235) (lf 68727060930605))) (node (node (node (lf 13355901063) (lf 13798705064517816729654) (lf 13355901063) (lf 13355901063)) (node (lf 51129237020685) (lf 3457357) (lf 51129237020685) (lf 51129237020685)) (lf 12416622757) (lf 8120967255)) (node (node (lf 1155085) (lf 69827243663455) (lf 1155085) (lf 1155085)) (node (lf 24741763391493) (lf 3277173) (lf 24741763391493) (lf 24741763391493)) (lf 3959775259) (lf 12913288357932668993566)) (node (node (lf 87420906365063) (lf 3326217) (lf 87420906365063) (lf 87420906365063)) (lf 101716168335525) (lf 55530236715013) (lf 15503777959)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (lf 25841409253391) (lf 12249124504285601153036) (lf 8523751535)))) (node (node (node (node (lf 9262121092) (lf 1974385) (lf 9262121092) (lf 9262121092)) (node (lf 3825410069) (lf 3391797) (lf 3825410069) (lf 3825410069)) (lf 131403384971407) (lf 1504253957554880526)) (node (node (lf 79791760605869319544422404) (lf 136905775554745) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1302559) (lf 3178845) (lf 1302559) (lf 1302559)) (lf 12416639127) (lf 2056413)) (node (node (lf 81000834017453136196747268) (lf 9445881518900173848766) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026915284316102788) (lf 3309947) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8389107757) (lf 9445746397716005126304)) (node (node (lf 114908697059469) (lf 3326229) (lf 114908697059469) (lf 114908697059469)) (lf 10994736881380318609451) (lf 15436669062) (lf 7449976939))) (node (node (node (lf 13221568645) (lf 140753663295664) (lf 13221568645) (lf 13221568645)) (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 132503030833321) (lf 1008921229187940496)) (node (node (lf 110512261243017) (lf 16980599019) (lf 110512261243017) (lf 110512261243017)) (node (lf 87421577519247) (lf 3309923) (lf 87421577519247) (lf 87421577519247)) (lf 8120639541) (lf 68725718556749)) (node (node (lf 112711552835717) (lf 1157563659344281824) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617059377319) (lf 1277980) (lf 100617059377319) (lf 100617059377319)) (lf 8523341855) (lf 7852630117)) (node (node (lf 7674638247921714299016) (lf 3375389) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538124898341) (lf 114912455598217) (lf 15772246187))) (node (node (node (lf 2617434119) (lf 139104664461493) (lf 2617434119) (lf 2617434119)) (node (lf 102815008776331) (lf 3342663) (lf 102815008776331) (lf 102815008776331)) (lf 1482805) (lf 778327)) (node (node (lf 80396297311661228071944203) (lf 14020088513050138345532) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 123705863954585) (lf 3244397) (lf 123705863954585) (lf 123705863954585)) (lf 1116994424628740264) (lf 1135030266232406172)) (node (node (lf 2080514063) (lf 3424517) (lf 2080514063) (lf 2080514063)) (lf 31338833174537) (lf 4228358201) (lf 7986864231)) (node (node (lf 10182981059645553180693) (lf 3326245) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 97318390292645) (lf 51132458688581) (lf 59930162339885))) (node (node (node (lf 13745036271623) (lf 136905775440055) (lf 13745036271623) (lf 13745036271623)) (node (lf 10478164980977407000588) (lf 3408207) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16443154597) (lf 8120885273)) (node (node (lf 24740957888523) (lf 69826438225983) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528088969221) (lf 3228023) (lf 55528088969221) (lf 55528088969221)) (lf 12819325083) (lf 17114587295)) (node (node (lf 96217938911367) (lf 3244301) (lf 96217938911367) (lf 96217938911367)) (lf 101716168319113) (lf 11953868503918762827780) (lf 62129454243881)) (node (node (lf 10256777044239291973655) (lf 3440941) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 34637770711055) (lf 121510062301325) (lf 69826438324271)))) (node (node (node (node (lf 2483101701) (lf 202317723713644) (lf 2483101701) (lf 2483101701)) (node (lf 84122774184073) (lf 3211577) (lf 84122774184073) (lf 84122774184073)) (lf 8781505959783715651750) (lf 12322920488879004368910)) (node (node (lf 92919001325703) (lf 136905708437688) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882882575) (lf 3211615) (lf 52228882882575) (lf 52228882882575)) (lf 12282290327) (lf 1826971)) (node (node (lf 112709673787531) (lf 141304359002337) (lf 112709673787531) (lf 112709673787531)) (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810909) (lf 876645)) (node (node (lf 114909770817679) (lf 3277079) (lf 114909770817679) (lf 114909770817679)) (lf 96218878664843) (lf 40136939708425) (lf 8255299691))) (node (node (node (lf 11074183301) (lf 68727597867061) (lf 11074183301) (lf 11074183301)) (node (lf 32437673615371) (lf 3473729) (lf 32437673615371) (lf 32437673615371)) (lf 1080961229026328744) (lf 712789)) (node (node (lf 7379454317793297612932) (lf 17114816699) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 122606218043535) (lf 3457381) (lf 122606218043535) (lf 122606218043535)) (lf 8120639529) (lf 12839366271999003951132)) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875314855) (lf 1425454) (lf 127005875314855) (lf 127005875314855)) (lf 69823216607263) (lf 7852564517)) (node (node (lf 1220629) (lf 3490077) (lf 1220629) (lf 1220629)) (lf 59927477723179) (lf 114362699792520) (lf 62129722712109))) (node (node (node (lf 9597689991) (lf 138554908639412) (lf 9597689991) (lf 9597689991)) (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (lf 7852204085) (lf 6376054807)) (node (node (lf 13624254603) (lf 139105067245789) (lf 13624254603) (lf 13624254603)) (node (lf 123705863938193) (lf 3408241) (lf 123705863938193) (lf 123705863938193)) (lf 1531963) (lf 53332690001951)) (node (node (lf 3154239499) (lf 3358983) (lf 3154239499) (lf 3154239499)) (lf 57728185999397) (lf 21475344444) (lf 7986798631)) (node (node (lf 99516339658901) (lf 3260711) (lf 99516339658901) (lf 99516339658901)) (lf 792728653582860428) (lf 51132458688525) (lf 110016824868412175078228012))) (node (node (node (lf 40133852209159) (lf 136356019617974) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164998020038557708) (lf 3539279) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228325431) (lf 8120868937)) (node (node (lf 24740152582149) (lf 14093884496544365527102) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348923201055662084) (lf 3342711) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16845856923) (lf 193520556818524)) (node (node (lf 783713206245908614) (lf 3244303) (lf 783713206245908614) (lf 783713206245908614)) (lf 828755251310133384) (lf 112713432342661) (lf 66528037642341)) (node (node (lf 100615985504407) (lf 3359023) (lf 100615985504407) (lf 100615985504407)) (lf 11142328842320922066958) (lf 936861435992506508) (lf 7449927727)))) (node (node (node (node (lf 4630618117) (lf 141303419363505) (lf 4630618117) (lf 4630618117)) (node (lf 101715631349909) (lf 3244349) (lf 101715631349909) (lf 101715631349909)) (lf 8781505959233624260750) (lf 132506252353741)) (node (node (lf 92918464454789) (lf 69827377979499) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551960965571011592206) (lf 3473761) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1515577) (lf 1126021967398912154)) (node (node (lf 86321394720901) (lf 141304224751857) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (lf 4228341807) (lf 1925349)) (node (node (lf 114908697043081) (lf 3424537) (lf 114908697043081) (lf 114908697043081)) (lf 129204227498123) (lf 7047028805) (lf 8255266859))) (node (node (node (lf 1105927) (lf 68727329300533) (lf 1105927) (lf 1105927)) (node (lf 1270046982634954762) (lf 3178821) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 450613) (lf 958549)) (node (node (lf 2885787659) (lf 68727732019293) (lf 2885787659) (lf 2885787659)) (node (lf 8191210140627843104918) (lf 3506535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107875993) (lf 15101304989)) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 127005338427527) (lf 1966192) (lf 127005338427527) (lf 127005338427527)) (lf 140200551866527) (lf 16443547813)) (node (node (lf 29138736029701) (lf 3440927) (lf 29138736029701) (lf 29138736029701)) (lf 59926403915789) (lf 5167996939) (lf 68727060930661))) (node (node (node (lf 10134610055) (lf 69827109511223) (lf 10134610055) (lf 10134610055)) (node (lf 33537051025421) (lf 3293515) (lf 33537051025421) (lf 33537051025421)) (lf 3557072917) (lf 7986667591)) (node (node (lf 11476885643) (lf 139105000128732) (lf 11476885643) (lf 11476885643)) (node (lf 1008894837821505680) (lf 3506545) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8254890043) (lf 8523604055)) (node (node (lf 3154370575) (lf 3522823) (lf 3154370575) (lf 3154370575)) (lf 10920940896786378440740) (lf 46734412161093) (lf 16040911047)) (node (node (lf 98966516703364) (lf 3424553) (lf 98966516703364) (lf 98966516703364)) (lf 95119165653132) (lf 59929625468941) (lf 62129856929839))) (node (node (node (lf 40133315338245) (lf 8121147497) (lf 40133315338245) (lf 40133315338245)) (node (lf 121506572230805) (lf 3277139) (lf 121506572230805) (lf 121506572230805)) (lf 4228309031) (lf 6510157849)) (node (node (lf 42334217707533) (lf 140204578824415) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119098552453) (lf 3473785) (lf 95119098552453) (lf 95119098552453)) (lf 8389107771) (lf 141302345490641)) (node (node (lf 1224988445433233416) (lf 3457297) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 32438747504683) (lf 125358017388676) (lf 66527500738601)) (node (node (lf 100066162565254) (lf 3506479) (lf 100066162565254) (lf 100066162565254)) (lf 97318524510375) (lf 7449698375) (lf 140203907735783))))))
set_option maxRecDepth 524288 in
private def p697827 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x58c5f14c9f8f0a204a64ec7590655326e0c383f904b330644bc410982120964597822f036e039c35f828a993320bc59f4c97904a2cfa639c64718e618e264ac95112fe061a649cb0f19232a644d54c8f829e061a312c625167132365188c8b964226ea644c13f02be06c42158b36990f25644bc4c8595da219a636c23f18da18e2641cb33065e2cda640c36318ff1ca44224c7d913208a424d81fe98f70c641f94c79893607f263bc939000d31d6401882698df061c5fa855098d71ed440b4c4d8fb2184a625c2fd07c131263c888a69863078c60ac007047e26b66358938847708fc11cc94713590426084817b18622cf412c80bd04720804170828f0475268e50e851a8473039c0db822f04b22cbc59e8109047230c405e801b165a0b1c5988c15189a28e44a98aa11346315a614ca910d7130565a18259165e08bc00d81b701ce137422d828b03961b344c48b3b127603fc50f851a8477312c11d4c1195e229f211cc259165e08bc0db80e70472268e350828a8473006c05e8259186204240bd8c1504020b841478b3d1852137422d8239134624cc4c28c10985330c4084817b182a0804170828f167a096405e801b0d02312260acc1504b2006c05e84dd08b630a260ac259165e30c459682c71662006c05e8109167a31345188a3912b2254c4dd8aa118ae1a946398c6f039a18e400389850dae051c0f58933054a268c60a4c5798ae1b5c37b410984b22cbc11781b701ce04241454c6f8c8e24c4637893898e7191c53c8a7d18df24cc49d8985134e31ba638c67f0d022ce45a08629123e20ba637c23f0882074a60ec7ff18392f1659a8bc51665311e623823f18db29f4635caf1134d042659e8c3104b22cbc59582d302122cb2634c4b9096a2d04599891f17252c0e5828b02821725b40854c678a4e319637b8bfd0ab1318e5518a388213096459786a102121b145a14c618c522ce262fca030889304e4d3823e8213096405e801b18c2304c08581090fa2096400d8c5e98c3096405e801b0a1e13fc084896d1266268c11f4c1392da25bc499893b134626246094c5f8cea317c22a8463180330042ad4c5f83a626144998a79188d30c612c8b2f045e06dc6184c5d89d6233262dc98b18b32dc400349c392a6270a0f4c52703d20a9262bc641039a315631c8985160a29e2629c225091e08b2628cb051405313e40087fd0e4531362ad855708aa138c61440af815e2cca54bcb09152d312633a820f0ab628cc4a68b131892110411c8c4b934e24ec53e8c469893074c4c2898d1266250c4d18ae9047213ac5eb4c478cd219d431c4c4597ea155a621c55b18832fdc40d4c3f8aae30f65fa8186987719344664c39953e30de56e897e986b061c619c55b17eb2fd44bf4c3181ce0a0a617caa5185b155c615c955147530a611f8bd50395309e5fd86f6984b22645a04c239266308653c8638983f1f2440b8be70ded30763fd872298370fe454d8c19964227da60bc09f001d3056271823e98272fa4608c67503a5303e51d86f712aa2a92606c23f088a302e4d38af1140d302654e86f6980f1bdc5f3881a980b2b7456d4c0388c6234a600cbdb11a52ffe113822d00b207fa48cc91916812ff651c8bfb95462a825fcc55717ef2b6c5facadd146d267e57e899e93c325544f04bf396422c7a5f8c67d17df08b40558b3897db2b5c5f5cb1516252fa6220823e8143028459c4be795b62b7454f4be592162d125f1c09d001d2f860b1800e97bf127c25b8bd904452f7647a88f70e9e219a5edcb13162a28ca5ecc0a916652f5e46688cf0e5e21124b8c93f12e12f564d18b0513092f4e3c3881a97a314742978b3102d60b0a5e7c5770b712f3628885569797112422584cc97931bac35e870e978f1a443874bc585fe0f825e1c32f08992f060908123166a1f2459d4bbf8a1a0f5e1eb8b34977b0b641154bbb91b6212c5d88ba78a7a2e9a5d7c8ab175d2ee631386cb05ae2d6a5dbc6270b6d2ed62868b9f05f6280c58289c6976714f4456890a976321245c78baf8dd22432101c1e1036e080c5d6c22316592eae42488949753241c48788ad174f150c22649019092238247fc90111fe10725d2c1b9037a2dca5d1c5630abe2dce0038b730c712e86374870e973f142427e8444973b05a40b2800e973704fc37282a2852f11145028a07126e24ec4e989e517360fd41fc832b052e1d5c47c4b9b87221c643cf832b11ee0a5c1fd4b99870e054c1fc4b97810e2ccc5cac42f105d2e4e219882e9723223c1bd4b8f900a201c3914b8d8006005c1e683c30f6e0e4a416c80310592e2e1e48b89936a27c656e89f0970f16e42db85750aee1c8c2c5800e970b2b7c40c4b83807a003a5c0cb1514c920ae4158b3e96ff2abc38d4b7d86fe0fe25bdcb0515c52de6397873707992dde003894312812dd61bf83c296bf2d7c0038b7394fe2dc6569893c96df241c5a24b6d8ffa2cda5b5cb1513612da64dd8b2115352d9e4018b4496cb226c44c884b10de11325b1c4c7098211325b0c5c50bf12d7e353863885a30b445954b5d8a4615525adc9210e252d6608a839707b52d5e24d887696ab11c442a4b4f89722d3c0578b2c96a70cdc17e844c86672ccc1998b3696a31b4c31c4b4f893e12dc1bbc37716652d365998b3506020f825a5c61d0aea17f25a4c7dd0fc61c6a5a3c7c91035) (ReplayFast.packedGroup 6 0x2cb459e889908aa006c0548b31197e0b4c597826704ca33846674cbf96562cf444c8cbf166502a65968b33093e02a2671c0e717e1333e00d8d14997f2cb40db849f197d02a605481b7059a08b263ec7eb10312e4e054842717c124264848b44913312dc5a08b2d1656115424f801b036e039c5c98ce31676333c16682d316622cbc133826519f6345454f851d0a5e14ac4a88b45166e2b6c44c87d9171e20645a587871671226644c889b045231f424d886b1096212402f80650e4611341d1841e99c7128459684550212006c66782cd05a62cc4597826519d1333e596849f036e08b2557c94115322aba5c9cb2d17262caa5f8c28d165d2e4e0558b3908aa006c673496f93122bc44b7482f8212006c1328cce84472cfc5958c57167a2fc41118b3a904b2e4c599422381ce188c2fc8b2d08aa127c00d81b719c62cc4417882508562d9c6898223165e099c1328d15985e33ea111c2d3050a06b411180e100be05e2689c5c717c5338e07386230bf206dc16685c717c608b266eccd914612fc65958b3d19ba2cac59f8107166a10c422a801b0c522fc266fc00719be24c25b3c52f0a562d9a66ecd13165930864e08a7395ba29ca5f8cce716712d2662b8b3d1686338c68a8b4916552fbe36d82a297c30b345a8c16b03552d2600d8b3d04ce09946828b2d093e06dc073855708ee346c59882cd17e21f1c59a8b4916663374054842d17be0dec0d581f517c12d265f887bf165a34142ab8d1b16620b3423b8455036e2fbc66f8a0314f22a9c2228b4909ca206456b8adb129a25445898a9f119a1bdc3268b5097e32cb468285571a362cc4166847708aa127c0db8c2117de2fc466e4bef893e1e1c5f74c2190362b5c56d894d12a22c4c54f88d30dee19346104ce39656338c68a4ca1859a32825f0c2ff17c1338e59f826504ce2cb422a801b01ce34142ab84771a362cc41668d191676188c650842b166e147c6714d19965a006c0738107166a338c218851d1a16147c68c8b369a371154670cce11a2131264a68b13119a31244694a5595fa295268cc2cd02d606ac20d839717c5341622a8d049a2f190462a4d15965a2cac689c1b701ce2cbc169828c9a2311dc29084449a0f108420e841b065e0e542264c57841e315a655c3010e4532a649f893d0296001a62bccab1952341c62b4d0f80e634360a581869a17147c2918b6796ce2cda683c6c501fa1b0459d46c58d8a2cba62bc01b18ae341c59e8cef88aa33ba684c6d911f1341e59e8b43068e1a8422a8cdd08ee2f34682ca3912a62a8467dc6f70c8230860e889851266193c6104cdd88aa337425e4cf790021ff4391830119ee0dca653c47718a312f42228c511429315e59786c308aa006c0e589851266280c4988b2f167a2d0c59686a1021206dc0738b3b01da001c67d8b41194e129459884450a42315c27f8c2e994f0b1c6534cfb967a11540e58987126e285c5978347165a1a840db887b097a11ec23b869105060b1c598814718ae2da414e4ca99956006c5998ca901fa2cec3608cfa9a072fcc5184d01830e33fe61c86f6987726144c689331286280c5748c3a98b7316c0e84c3b9876111267dcb3d16862ccc25b84a10d42115432081d1130a26344998943140629e45748445187633ea67ec64f0c7133ee31c864f0ded32a659786c5195133366458978987713fc54e8aa1129a254c5898a390aae139461d8bd699532cbc361864108aa128400d81cb130a24cc5018445168613fc59e8b2f165a04240db8b3b01da333459882c7195132ae1078caa99f311342a0841499e71c6c2b98aa7160a28fa66bc44519ab251c5064cb58ece163a655ccab196a2cac66a8cd70d8233cc59d4cf788160f6a679cb33020e2cd42168b2d015233ca67ac2a1054601240038931126a24cc49b89851326074431b81f099e72ccc678cb2d093e06dc6788229092e0de2676ca3913860a8266bcb2b165a335459980a919ae2cd42168ced08ea33c6596849f036e08a40ff806506f133b659e8455003633b425e8cef8c82199c62a4ced8036337650b8937130e337266bcb43166209943508455167a042400d810701de2cec66b8b3f0f8e333c22a852708f6155c5188a3312b225344dd8b130542234c36b864d18a9335e2198cd699d7135c2264cd599aa2cc2674c0f1199d339e3208ce58cca315662a81d08c5318a44174cd58942115459e8cd500361484671c44519c3280c66fc933130a337632081d099b72a6c66ccb2114d9335e311882e99ab128422a82650aae28c44ac89bb0212006c32081d1199a261400280bb126626446644cd3800e25b4668cb051261333e3208ccd83a226144998931140629e400384450a42331c646855699972c845184cc78a42331c31c4cc9853a0a8c32bc65703e1331e36b81eb054132c636e852f19621bda662c52b185d330e42588d899832f9c40b4cbf815208b265ec51d121932ee4a88adb103532e63f388189943328404881b4996f14742ab4cb5836e127c5968b2b059a115459e801b0c8208b40e880ab130a2ce44998665184132ae1078caa87330e6459b4cb3960a2a9a658cb69054132ae5958b2f165a0b4c6554be381222f8a657c7e9102d32b60b3800e982f024c60b4cab836e32a60738ca78d220a0a5abc90b121a1d745ab4ca587f6205c651c9f716422b52650c1b1036a)) (q (ReplayFast.packedGroup 6 0x31140c04d698a5a23da65ec6391a62274a54bccbd16891b9e31c86e7152e29ea6b3c7cb1acb15842f44d638972331a6b0c00d016524f631c8a7f15a6078c49e80069abf16142c18cef155a29bc5c085e69abb08c45d14cef8c2633bc30a45fd825217f2589c94d1626234a46dc8db1685356e5068b9e9ab314446abc4b70ab535562fe8b3a883b107459b49319262001a659ccb307f102de005800d016d354e005800d0169338659b853b19c1130e26184c9089935462aa8cab97ea06023fec9551305106621784190ffa200465583d88a83150459b4d4f82a230d26a6c52b1312323a6a5c0a70136003a6a4c4470896122c68383aa9a8f106459b4d45893e12e46a1c89b1681350649284b91681107e20f8b3692a304944a84c31854a30c415149ad935a001a49ccaf1127134fe0f18d269a7b20cc4694d2d8f4e20a24a8c62b086234b2485c6ed123a242a49fc93f12a134ee66682a29a7307cc699c639132634c65848a7a955f1c6c55780069a5b0b5c0d84d258aaa340c67b4d158da21b9438582cb166134460a8852d18dd34162968cc693b711bc1884947928e276a67dc44503e62814584899299ef23dc47c889f19e3217442d8aa092b306044bc895914da1854309858519df160c5564ccb872a1052663c9890311321e29582a295f329b45908af898c7184c62bc183190e29b2212c425167d089e113822d00b230ee014800e9787025c051800e96e3089c5964aad8b7a2a8631c871b199629fa548c9251125285e376890c94071fac40a49bb921a2d124c8c5110ab52636647852f131326046318558930f039c07f83e187c22cd24b7c7d10f960bea4b1c7d10a2a0f3229ac3170a6a0fea4a9c37f0a660fe24a8caad0e35250e555871a9277160c30a49378b7e2e8a499c1b1036a058c60b482f902e206c46988cf0e8e1e5c3948b708c8f1b7429782a2851b06ac41181ac84cf0264052800e8153083c05441cb92862632054c82f051a2cf4054817b093e06dc59682670396095c16f822c83972cc422a81090036072c4c28987131224cc49b893b1322280c4b18a911a2225444a980051a6226ec4ac897914622a6c0c3855719f6191c69984450942339c047495392a2115400d81cb130a24cc5018d11131224ec5488931021225bc66380071a2a010c323829d1376256451885570a1e1ae24a8c0bb02fa331a133c0a9165a20bc62b801b036e039c6928b2f04ce09940748bc3167a33bc5968455093e06dc5a0895308ee34b454e8a9f129a2544589897f030e30ec22284d709ca285c0e8864d119a2d0c67b844d03ee08a250bc985130e24cc49b8931142e2a8261dca03141224cc49f8a15127a2a8625e8071000d254e61f85571472254c55086f70c82193c0e88985130e24cc49b8931150e001c0398688978702a407381b718ae20bc5968d25165e03ec59a80e904ca099c59e801b1a5a115459e8d050aae11dc6788b37093e30ec5a084b7166610840a58007127a24fc504844509ae0dec1bc82fd178534de2268d2999ee2d0a61dc87b165a115424f81b70c8208a40e881f7130a30ec4998b431406111426b8d289a6b2d0c5a288ab11b934ce27f86b89a630a74151847b0cad345622a8d1119f6345454d84fb12b211144dd847b053934be045818698eb054459b842518e934b622a8cfa905f0a3459e80a918ae083c4174a0d941a18e44a38a829a5728242224d29889a33de42588e099e3052428f8d26999310bc67b4a79885231d2417c06d08aa006c5968cf1166229e459980970146003c05c8cc704ce099468a8477105d331e22a81090036072c4b78985198e24cc23d84771262001c0a38187199a0a7253cc06d14f1331e22a801b01f6072c4c289331262280c0038d11088a051c27d8c3e92df006c087896f039529e625084550212006c32081d1130a24cc4988991140629e468884451992001c0a38d29198d332600280bb199234a6666818687b710bc1cb87fd10020f6a678cb2d08aa006c0db80e71a4a2cbc13380e900da33c267ec151030d33c632081d1130a24cc4988a79000e33f437b8a9f143f25444bf8d0c851b2cf4054817b18ae042400d81b701ce03f407680ff165e0a346958a1e921f243c5a24a1f966a2cbc22a81b7165a072c4c28989126624ec4988a03143e001c6928b311a22051c6968071008a010c599829d137627044ac895114622a6c4fe855719e233ec21086a9166e146c26d83f2851b02a407e8b2f01da05ec62b8b3d0212006c0db80e71a5e080414682e101fa2cbc0db80e71a5134be0368b2f08aa06dc59681cb130a24cc49880071a5a34945984d2d88aa072c4c28933140634440a3818712f225fc4ac895113762a7c15186f519f534ae1008d2905c20a32694c2470515349e44c844484470b1c1114d25858e0a32691c7d90fce341c2a38b449a43212c68fc2fd08e52d462138b509a3b093c27c4cad82c632b24e2c9551389346e65983fa928b001c4a389449a3307f415d49419286161c4a080069a2724dc5234cf98ec21c8a674c36905fa33e2670c5410899333e222871b1412332e5698aac997f10cc5ac87fd100232aa5bdcb7b140532ce66589f694af254452b4b71908a1c6c6598ae296930b2411140a9841e02a244cc00716e2282220dc41b166d0f6e391830107b5088e12182848153315c5a482231656) (ReplayFast.packedGroup 6 0x100459b439f873e2cd21cbcb35072e2cda1d0c3a1166d0e961d28b3687370e6c59a43a787c60eb41d343ab87c60eaa46fc8df1685236646c8b428827104c59b441188222cda204c409166d102e2058b36880f101c59b436786ce2cca1b4c36916650ffe1ff8b3686632cdc1988b3286870d1c1a14405880a2cda19fc33f166d2d4e5998b5316690ce619c8b32868b0f8c1a2433d867a2cda19bc33716650cd619a8b3286770cec59b4341868e0f8c1a0487790f621da0ffc28f03fd07f610081fc974f2d145d38b36899b08041a384cc90a722e443d885289a321ec10084d0899f21ec1a384ce872b2cdc1ca8b3497672d145a18bb3166d22de45b8b44916322c45a1424d849a2cba129c253166114f65a2853d166d1536471828f0a990ae615c8b30855b0ab459842b5856a2cc22a5c3e311c6152a2a4c3e3051e15222a3cb451662151c59b45418a822cc229fcb450a7e2cc229dcb310a762cda16dc257040205ec14782da8af315e459d4575967615d459c45a98b522ce22f6c5ed167515de59d8577167115ee2e685910af516be2d78b38925b21ec40786f311c624b21bdc37b166508b61168b2c845308a4596422b84562cb25decb2d167a2ef45954897912e2d0244ac8951681224e4498b408b6b16d459c4b6596822d945a145b38b662ce22dcc5b9167116de2db8b38976f2ce45958bb7167916c62d88b38969f2ce45a78b3297772d045a28b3716862eec59e43d987b22cd21efc3df166923864708b4291bb23745a143dd87ba2cd2480cb4112022d0a318c80f0b2217340bd86308c5b1bcc2e6880f0b2218b231ac6f302f6203c2c886348c5f1bcc0bd85cd0b2218ba2d5c5ab1671026e59c809b166502b659c8b2b015a2cca0cfc19f165506560ca8b2a86df0dbc59940a59672029459640ab96722cac0558b2c81430284595409d9656027459640a79672029c59940a39666028c596419d833a2caa1b6c36d166506460c88b2a815f02bc59c409f9666027c59540939656024c59941a5834a2caa0d4c1a9165502c61a3820102f602c2059c17b040216440594437868e0f8c1d6880f086d0c461a38310861f0d1c1d6830e89a70d1c43d820109a517262e48b3a8b9717342e545c78b8e2cea2e2c5c5167502d60bd8591068e02d209dc3ad04ae173409d413384ae0eb40bd8132826f0eb42e6817b026d05c60bd828f02e105ce1f1817b02e505d61f1828f02f605d20d5c1ab16550b061608b30858b0b1459842c385862cc20d6c1ad165506ce0d98b2a8aff17342bf41df84ae077a0eec20103b9076e12b820103b515f62c8857c87a30f4459a43d587aa2cd2095cb3502562cba092c125165d04a659d8b2b02522cd2216cb35166610b45954421966e2cd42108b32825f2cd40978b3a82432cac0908b3488472cd45958423166d05e61f1828f02f105de1f1828f02f605da21cc3e3101e05ec1d68438886b0f8c1a3817b075a10d221dc3e3068e05ec407843a836306c459541af835e2caa0dac1b5165504b659d812d165d047659d811d1669045e59d81171655048e59d81231655187659c8b2b0c3a2cea310cb3b167a1884595461b967e2ce430d8b3a8c3f2cec59f861f1679188e59f8b2b0c462cea2f5c5eb16751b363668b2e8be317c459d46cb965e2d0c3658b3c8d7b2d0c35e8b3c8d832cec3608b428d772cec35d8b3c8df71bec59e47038e062cf22f7c5ef16751b1e59d8b3d0d8e2d0a362c6c516851b0e59d86c3165d1b2659d8b2f0d922cf2367c8b904ae1bcc2e686ce8e0b1c1459e46e9968a1ba459e46f98df22cf237ec6fd16791bc637988e3051e1bc2377cb450dde2cc215bc2b716611c063808b3c8ddb2cf45a286ed16611bae59886eb16791c4e3898b3c8e171c2c59e47098e122cf2388c71116792d6659b8b2b16b22cd2414c829167d209e4138b3e925722e4379880f11c624aa493c8b910f6238c4078926925322e447186f310f624a257dcb3116862f2459e42bb85861a5c15d41259656049459a489b9226212c44d490d95fa2bea483c90d092a241a6e4c7c70f921b365a186cd1675371e35f870c9b8b1b2c4558bba857f0afc11582c301b2099a6e1c0890311370635e87129b7f117c0e84dbd829e06126ddc15112a5315e62b86149b73217442d8d318b1218e46988a46865f07dc19784bf093936de26281d7045936d641a883319e136ce18d8319155d25564aa8a009b6314bc6d7c14f1b5b1b941524225844a2cb26d5c8191b5306146d3cadf1b4b2a8c4c04da3919e234c6d0c8a11b3f20d441b8a0c9877034461d4d9d8c321aec3874d9b836a048c65681b29b3309cc1378517037a283650684449b2f1aa437b4d9599460fe26c9c05701b6003a6c8c37906e600b41894d8f87920f341bf838305ca0ba46674d8d896e15626c5ccff0311362628e852b1b0f0aec5984d85805204d2665c16d049e14ec16044d599962cda269c4d5088e134a4d0c9551341360e492889a9b0308cc1188d26927b079c49e4a7f94fe18e26bfcd6d119d0af615e8b309afb0afc59849b18a5e2f324d6c241038626b24a6c94d045e26c413940af815e2cb269ec7cb1a7932866508b309af703f46bccc33031135de62281889aeb1ff40c44d73892a1da26b0c00b1ac135c64678d6f94ce2b7458c4d6d913e2a82605c445181609026b5c52d02a2))) (q (q (ReplayFast.packedGroup 6 0x2da683c3470b2205ec6a94ce99a5a2cfa664cb3b167a367459c4c4b966a312c59943db966a2cdc59f83db166532fe5958b33167e2cd465f8b3699872cd459b8b3f19922cca656cb35166e341c5994ca196662d045a18d21166931d659f8b4518ea2cd2644cd2916812d9e5b38b3e982f2cac60b8b3297c72cac5f18b2c84472cbc596822316612d265988b2f16922caa499cb2b166624cc59846f39a162cfa054c6f301512d5e69b8b4090f72d1443d8b5698f32cb46508b2a98e3080463c4b93965a2cdc5998b2b17262cc253ccb3f166e2d1453c8b328c532cfc595862916712d465998b3716562d445984be1965a2cac59b8be1166131a659a8b331662348c59b4c619682330c5a14c5396662cdc59a8ce916610a3659f828d16552ffe5958cad16610a3e596828f17fd2f7e59f8c8916552f6659f8b2b18d22d0a5e7cb3b179e2ce2416cb45166e20b459f4bd198a62cb25e5cb3f168631c45954bc9868e08045e54bc7966e2f445954bc1965a2f7c5954b97967e2e5c59a4807968a201c59b47ff967e1ffc5a24801967e200459b4805966e20145a24b6d96da2cfa3fdcb450ff62cfa45ac8b5168922ce4598b44915f22bc5a148a9968622a45a2427f84fe2cba47ec8fd1689240e4818b44920b24145a2487190e22d12437c86f168121ae5a2886b1681091659782451661091e5978247166109e613c8b2e97232d045c88b32911f223c5a0484d909a2d02427c84f168521265a088491685235e46b8b42911b22345a048d591aa2d0a157c2af1661085610a8b2c85630ac45984415882a2cda436cb4110da2d120fdc1fb1661212e5a0884b1685075659681d5165d075e59781d7165907660ec8b2c83eb2cb40fa8b30842f085c59641f7965a07dc59844bf966612fc5964bb1968a2d0c5a08b3d17622cda455cb4511562d0a47fcb4511fe2cda456cb45115a2d0a2a2cb450a8a2cc22a1cb450a862cda260cb4109822cca263cb41098e2cca262cb2d098a2cca264cb4109922cb2265cb411666132c596421b84362cb210cc21916592ee65a08b3916862cbc5958bb916790c361868b3486032cd41808b32860f0c1c599430b86162cd2182c30516650c261848b3486d70dac5994bab96862eac5a0437386e62cca1bac37516650dc61b88b3285fb2ccc17e8b3485ff2cd417f8b3286f30de4599430386062cca5b1cb4116c62cca471cb2d17b22caa412cb3f104a2caa2fbc5f7167517ee2fd8b3a83f307e4596458b8b162ce204acb39012a2caa04ccb3901322cb204bcb2d012e2cca048cb2d01222caa124c249165d093e1278b3084a309445984243965e090c59842b385662cc20b2cb3702ca2caa0b4cb3702d22caa0b1cb2b02c62cc20b6cb3702da2cc20b7cb3702de2cc20b3cb2b02ce2cc2154c2a916610aae1558b3082d72cc459b816b165521d643d88e310e9200e5a28b3710062cfa0ccc1991655064e0c98b2a884f2cdc5998427165510c659a8b2b08622cfa212cb35084a2cda214cb37167e10a45994433967e2ccc2198b2a903f207c59f442b966e2cfc2158b2a885f2cd459f842f16651afe59e86bf165d2d865b08b3a8497092c59745f98bf22cea2f9c5f3167517d62fa8b3a96972ce45958b4b16752d6e59e8b4116b62d0a5d0cb4517422cf2386c70d16792d565e38b3c8e1f1c3c59e4131965e2cec0988b34824f2cbc59d81271655063e0c78b2a87a70f4c59a4119966a04645974115966a0454595428185022cba13ec27d165d047e597811f165506360c68b2a834306845954113965e044c595411b9676046c597482190422cfa2d6c5ad1671186659d8b3d0c322ce2313cb3d1672189c5954625967a189459f462b967e2cf43158b2a90472cfc6308b2a901f208c59f46338de605ec2e6880f0c650b3e5988b2d059e2cf2166cb3116560b3459642cb96622cbc1658b3c85932cbc59882c916550b1e5978b31058e2cb213dc27b165d0b4659e82d11661087e10f8b2c843b0874596419b83362caa0c5c18b165508861108b2c85ab2cbc59682d516790b4e5978b2d05a62caa16ccb3d165a0b6459542d7967a2cbc16b8b2a832f065c59541a383462caa0d3c1a716551bfe37f8b3c903b207459f48fb91f62d1248ccb3f12322d1248dcb41167a246c5a2492196822d0c4908b3c922f2d1459e89171685249659f8b41124a2cf248fcb3f1682247c5a14913968a2d044898b42922b2cfc5a28915168522464488b40923b2cfc5a2891d1679248e59f8b3d12462d0a383c707167922e643d8b5490e721ec471887290a322e443d8850925f21ec45c880f0de624ba189c3ad062504f61d6825702f6173409e413584ae17340bd8134973b2cdc5ce8b2a887b0eb41a3817b101e10f209cc257075a17340bd813885bf095c379828f02f60b7a170c2010de605ec14782e090f32f045954809901e238c404480b91c621e22c6c5910b190f8e1f1880f10152e3e5a28b8f166d215e45c885690ab21ec42a4baf96862d145d78b3c882f105c59b4b8796722e1c59d480d87c6238c406491192222d1216ec6f304ae080414782dc97532d0c5a28ba9166d0a2e1458b2e850f0a1c597428385062cba142c285165d0a261448b2e87470e8c59b43a9875a0ea21cec39d16690e661cc8b34881f103c59b440388062cda1e7c3cf166910362068b368803) (ReplayFast.packedGroup 6 0x277c57e8ad89c472c544f64e219226347a70fc3811b65387648f8c989c371a041664e19922a3262709c1fd0589384634e828a9c0f19f42dc4df98d0637d616c87129b37227446f4d1d987a3632155cd1d1b36248c155881d123e119c3b084470d023734262806906f60d141828b2a9bcb1c746f24bcb8d32237a4fbc31507f50aae6cd8923123e0aac70848758c3620a2156c22f054504b6096800e85572f2c6cd892313ee245448f887500da119c2238681098a0dec23682fd060a0c0c114822d01fe1c8c0328df9068a003c15682ab074a106a43acd9b1796248c48a891f1a3a21d407f81890d0225fc2628add0db237d41bd8a9f0dee11b435582c7045921d668e8bcb1b36245417e887506f534766cd89231c0a247a682c0d5001d21d64c3849f1a0a21d24fbcbcb1b36248c48a8e071c2627dc19984671bd601b446f8d1d0d42147420e813f0db234024fbce131c0e1c844fb4e0980da358c05749f79b3624542968bcb1246247c68e831513ee382407f867d1c2e260e0a88a3d1306061270bcb29154a29dc36c87f902a21bdc30a88f90d46011c6dc49f79b3624542968bcb1c1203fc0c489790ff2054459089f707f538262248e089a3b366c5e58923122a37142338deb00da237c3508d1d147a2a9470ac6d90ded347651d89830ab2062424f80ff1a39384e6cd8923123e384670688289c1f0bf41b94e079b36248c48f88291c0e383633e861a9c0f366c44e891512462f2c7038467062a0ccc29686d90ff2054447b83fb1c1725545944e079b36247c4148bcb1c0e248a704c2fd18960f6406a83aa9c0f18bc7014d9b888e11246cd884b16c62254703880b0eba209a4c0c981079a2a8c4f94e07909611245b18895104e23f446c4e058cfa380e34080ae9b37366c4138c1d109e380645588d88af700bc2bd4dff83ae37be12382869b3737bc6cd8c990ff214b42248dff05fa312c1ec882701aa1ea41d54dff9796054430f80ff1bf625fc4bc8add164228dc4fb85570ab20fec28684b9062a1b2c0eb82d508ce2fc414380d3178537ee0a881849bdf37ec6f78dfd9002209a6f7cdef0e4537ee5b688269bf3053c6fa8df7986e06126fac9c1146e14bc6d8855703c214340eb82289bbf0bf46ef4df386f637c602d83449b371b6433e8d9b12fe2b7454f86810dee02bc26286a106f611bc4704d9b97963264413861b1b3603fc0c28151165637be4278d1e9b37112417e8c4b07b2366c06a87a9075621d26f6c62f193137263ec882691330624222814b028a01fc44c4bcb9b922f2c4124deb88d611bc1b94de98da21b945ff82d105852f2e5e588e3015a1a0c48f4de78a1a156a5e5c4671b92209448f8923179619f40564dcd8cfa16da5e5cdc9105224546e6852d123e0c546e484470fb21d841a28009001a018403481b317960b2416984b90ab228c459089f702be0fea5e5cdc9035e248c48f8bcb08de0bf4182813b0e461e9446f85f10cfa16ca5e5c92306f62f2c2624de58e3e20326f1c69511bd37364918dc9066220a46e68413165606bc0d983051bc20dec16e84c49bc3044c08f800e9bbf0e641ec4dcd9b9205ac0d982cd1796248a6e4c8230c56372433e8dcc9ad31fe46b44ddd88d611bc1b84ddb8a56155a6ecc6ef0585375e2628dd583ae2eb26e9c2831ba31a445f84dcf92aa0fea6e6c4470892212c48f8b63112a119c1bd8765060a202c6e5cc1d104d37263158bcb11c5371e3508bf097fb2ff42ad446786ea119c1bc4dc588d211b41b94dc18c0617826dbc121173936764918c989b370bf46c283e11b2303541ec4d858b9a0dea6c1cb2b1051358635086ab124623826a9c84718462b8a555c71b159e2bc45554d4b90b623e2696c803104d3346423800719a22b8a532ca9d153e2c5456e8a6515b634b25a1c5e90abe2d0a6a4c899173d34b63da88110f32179a533cadd14cd28265048b9e90eb1124235846707b20f8406a8d2d098a131c22383991a820dd401485cd001e01746a488df10ea1d0c2bd85f090eb2cac39188750ed1352634788e10d02248a6a0c33306621c8c00780350e8534de0908c17001e0cc41ba4d2d922a236445483ab14f134a60738107059206aa691c16b0835347e46c868f11c1345605c800e940b2c245028444989f0cc40074b45860a0dea5a1c5e90bce15845564b419656209a59fc91514f12cf660e8906967311c40ee4b3181ce03fc07d86cd05110aee15d8b3091372d045a1889b1689241e4838b44965f37245974b37965e371c59e4b2d968a2d045a18b2f167a371459b42bf96722cb415f8b3096672d0c6e08b3c865f2cb45998b37065e2cc24edcb2f165a36dc5994347868e276a59acb3f1a822cf2595cb3f189e2cda261cb2d09862d024a8cb3f1682360c59e45cd9672352c5994591965e345459e4257967a2cbc59a8b2b12a22cfa0bdc25702f617346c24201840205ec2c88d60983b2d1460e8b3e95232cf459f8a911681089e1138b2c92172d1459e8b3f12162cc268cc2011a322cc2670cce1166134765998d1f16692e5668e8b3089ab135459a4419967e2cdc599841916692cee59f8b33172a2cd22fecb3b165617f459a4d21966a35245994a1796622cf450b8b4499972cdc6658b3084cf2ce41338b2c875b0eb46c88b329a172cc459d8d9b16552f0e5968bc3166502de1a385910402)) (q (ReplayFast.packedGroup 6 0xc5c1f94f3f8a023b0a79ec37f14153cee17283649e73079c36b82a49e6f0c4c1ba4f3583c20a92799c06d030124e600389391615278e58489e29e6319f43884f2f845e09ca796c58f0b653cae13982a3191626ba794c5611a7a35bc2f44b1f96422c7a793c1b904ed3c960ee8282926f179c49b85e89e472c8442c8b1f963e23e2790cf1f0246045c5ce8be303653c7e0da81b102ca2f8a01ec2e300793c6e0a786db1e35265657889949e3b025c19883789e371aa478cc6f7187330e40c249ef90660ba43bf83cd0e7627bc57e8ab49e2f216447c4f158706227c3f78f1391ee382e70583f89a271c6c2c48d1315513c462c4832b1e1f293454c89d89e1b0c6c18b8cce9e1716042d94a4195a62902784c5351b1d3c1e2d9837508ce15dc1894f05810e0622781c89d119d3bf60d98efd03693c0604a80a117fe003c08a81b09dff24cc77b8efd82422ffa77dc121001d2a0654086389df3179c2df85bd155d3bde0d981b1022a305a77acd9f11a53bce1ca83dc9de307541414eef8db61bda776c6bf050d3bae09f841c972f2e5c04486249dd3179c2f485bd0b7e15842b18aae9d3f1ce474f4ee785fa38b2772c39508353b8e24f8ee190b23092707c3331c1d3b7e5b5897a935709041c989ab153227a276ec08702fd3b6e53589f5947a27d276cc3c91daf388c4bd4ed585d21e044f64ed386360d8a768c1b50366034409d800902f13b3e02b817893db27b41e64e1f9c3e0fe2766c6eb0e1d3b2e35f87129d9316fc6364ec78c96008c0e94ec58a063b0e1bf83c892c70b944b14a0b94161112760c5b10b7201742c74cff99fe3aea75fc2471af93af60eb8b709d7703fc0c44eb985120a1c01881dc9d6f09341444eb5837606f44224d5f9abe18524f6c36513da2c544ee4eb3894e0d8a62fcb0518bd080e036820292632c144984c118c72304452d4eb196062612757cd7515493ab60a681849c3f0fec1c18e1e9d572dc40ef8ea9845600ac5b84ea79d0e1d8c6124ea583be08a2751c6c511b53a1e2d88e870b6d3a8645689089d3f1cac1b24e87805e15fa73fc6dd0a6e05341514e1785120a1c0188b389403186c64c43398d423a1c19c8a011c2e0f8474f891f19322374735862f1cfd3a7e33e8a009d3b0c5474dc49f06f13a5e1b28a3513bf2bf44ef4e5792f2061270bc3391d0e1a8470b4a0186723a1c3508a011c2f039c06a8e6b1d222372500c3391d0e1a8450086ab0c3617e46aa857519321ebc071891f1cd60eac2248e5694030ce474386a107c2280446e88e11cd613d439f846f0016037c226831105160a2419a81dd043a087c1bc4a0186723a1c1be891f122a14b474b861b02a21fe41fc8c9b140228f470b4e97867224542968e8706fa20a43ec8e9700da054464d4e9790521ea41f083418b6e16e43af87410e450ce674b8e790d523a1c35083390e3e1ebc74d85fa86733a5c73c86ad0d523a1c3508339068217ec2c6c74107c10d0638e80e30756112422584f305160a241f0858d006e077410a8301001e0b1c10e834102ea01aa19cce790d5a1aa474386a10e460f8473f83ab089213cc1458289006e077400783111786087c19c83789d370f8401d857c9d3317e46aa87af01c60eac279828b07c200dc73e4e979cf21aa4743837d0d42186c2fc8d5510521ebc2ba87d9183a1c8c29681510ebe326c74ac06d0b6d27f656e89fc94db184c2dd85f892ff054429687f90db2155c5188a3716422b74536897f0c2a166c0c34dcb9232372a749c2e307ad3a1e35083d907ba00cc0738e791d0e0d1c4708e91923e3a1448a4e8787ba39e407383d90d420c047478e8711c23a1448f4e8991621132743c3dd07b20c0473c80e70d4205447478e891d0e1b6448f818511ba25fc44e8add164a35a2744ce791d113a3e48a8dca9d1b0de424b82289d133a24745c91f104d3a2618082fd10a93a1629681510ff23a12743c52d0fb20544742c6d9030a25fc56e8b25146e23e444185589d0725fc56e8b249d030d1c1f04e7f8016038c2fc85fb0c3639f63a0857c9cf700dc0ee4e798d521ab40984e7782620f7273ac46f0e7e0c4a739c5cd06e90ea66a3841d09da0ea2738c8af11b939be08c8e6d81b60f72735c7ad09ea0eaa734c39907b9399e73382ff1cc6003a733c3e11ccb0464095800e9cc704647284e6182562f1272fc417082a2cac18083d706ea30ee02b8c3a9cbb0eb439f83729cb7034420a4a2d945e28b272cc0e707b935ce0ef8bac9a430cc459587231a42015c03183790ed312443b44d219a8e34846b983d306e5395e42a88de9cab0e643914e53823a39461cb83dc9c9f04bc5e243478e7e0d1a699cd3303e135ce1f083dd05fa0bfc180839507320e5c226800f0e46320c1bc8d9300ba35ca726cb4d16550cd619a8337001e0e7c3914d93882e364c20e4e4b8eba0de4724c0590939391e22288a5140e2bc45854e45829e184a721c7c5102d39062a3841e9c7f0bf4262837699bf005466f4e3d8ec20d0a71dc0870f0a38e60c48e379b4e206270ac6bd11b5335671b8900973f33545cf4adb8fce206456d8add153e385271bc68f11b12dee2228b7b108d38d63e5873511a52ff65fe86f6947728f451d855a9c67246464c4e319bba237a717c6811c5b2d8c1bd4e2b893e156a714cc1d1051389e29685569c4b02343c383651032) (q (ReplayFast.packedGroup 6 0x38a436e86231f4a3f545ce862307c200ec2fb868d0bf93e9631186f70d4219f433f85f91932037448f8be30d5a3e927eacaa5153e2a6c4e28a7317e63f527efc4cb06f53f7617f837a9fb712d42ac4fd998563ee27ebc009001605e27eac7f90a6e185430988f7054616142c385bb01961e742fb85c31f16296c00889430e4a15f27e7c6231f9e387633e8e1c9fa70b4c1444fcf8c4638a4297813f0dba143c7e7855714722fec37b867f0d5a0b4c78f4fcf8a5e1b747e74fd1925232627e7c7f91bb628c46458c1919b22fcc15283fb0c2a23e4243804f0b0619fc3388d329f9b2f8c7d2c2d303693e8e1c080bd07913e863fd8b869c533e843118e331f463dbc04a8fa50aea38a27e5c2e707993e8e3118fa11f462d2c7144fab8a563eac7e4c3830fe20fe27e3c7671e6f119c79b4fc587062aba7e1ca4d15e93f0616e80aa9f7f14ac15182a5046208cc53f89e707223ef663d83f3062e34ca7ddccd715ee21a27dcc52b1b193ede287850d0d993ed634080ab1c0d3e8e7d08fa30c4620a47d9cc1d1f6315d47d7c68d0bed3eb62ba8c1c9f57143c6ab8a311832322c5198beb0a560a8c1198a7f12d62c2c45388cf119a1f346cf893f062e1fdc1fd4fa78f2e233a7d0c6231c663e847d34fa9836a06c40b28c169f4f188c64c4fa38c4638cc7b785f11f4602547d2cc991c0e24727d1cc991f4319f448e4f9f8a1a376a7cece1f010a3e6e17383649f330dfc1c18cce9f2f29046954f958f8e205a7c9c6e90e113e460458e389f1f053c07381311b7a25e46458c1919b20a8c1fc8e45019608cc3d083910b863e3652f89e89f1725147c4ca610b853e1e4368c249f0b1e1465c4f838d261c3a7c0c06100be1272724c05b1c913dfe2e28b869efb105420d876110113dee34c869313753de6424857c9eef1f943ef8b7e9eeb22b446e4f738d4e18e27b8c009001a04ca7b7c123022e003a7b6ca8115ea219a7b5c2a3054a08c411981e51a4d3da61fd836313be27ea584c7c305d22c225f3c6f717ce20627b3c6dd0ded3d963bc876d127d3d8e3db8f618fbe205a73ec189030e03ac07b814718b134de72e8d429a431aec3894cf98142003a63bc14d18eb2064590cda7030d2c563df88331613204c5088ad8960f03d40dc817f1dbe09da582c37b06f21d0467c4afd893e08b2578c83311912bbe5408a7f16fe0bbc62c4ae58d7617e256ec5771aa92b4e08e812f001d2b4601d8e7c959b01841bc4acb8c9a20ba564cac90d5a1f1c07d8519031225ec6d28beb15be234c442881a95931ab43e380fb0a320624560c97b1b4a2dac5f58adf157f09dc19ec8d30c82118c4174309867e0cf4007830908992af61998d9306f12aee2178d209573246c7ae4a99923231d2517c1151a6d286e5178a1a92eb28bc4ba4967945e259a4c7ca2f131d273e51789ce93d728bc4f5499b945e266a540ca9915012a2e54c8a8a94bf2a6452f4a4d95322932521ca99148525ce54c897293332a644cc4ab795a62b4252ecad314b9292e5698a4a93972b4c4e5496595a625924f3cad313cd275e56989d692872bc44a1496b95e225aa222caf108892ad65788c7695672bc45774aa395e22b92524caf11491272657889c893ab2bc44ea4a0f9612283a4b4cb0912d1001e5848006947b2c2458349a596122692503cb05140d274658289d088cb28f42324055947a01524dcca3d137129a65518a6894eb2a8c53a49b7954626da558cadd156129ee56e8a7a92af2b744ab4a8395fa2a0a508cafd1421257657e895c929f2bf44a7493595fa24d23d1cb150f451cee58a873a92bf2c544af40cf962a033a013cb15004d2aa65908aa894fb2c8453e495b9642256a4a5cb2112951e8e56587a295632b343d14aa995921e8a3adcabf0eb52a9e560875a95072af43ad4a7d95761d6a39dcab30e7529ee55b873a94272ae439d4a11956a1cea38dcab10e35283e554871a940f2a9c38d4639950618e24b5ca7d0c7125a653d863888cb284c232495f941e11924aeca1108c911165038444819f25ac067495b92d2033a02ac95f00a9255e4ae8054929f256c02a494b92ae0152013c94b004d25264a48026926b253c0134007926a001a7afc42f055505de63c8115059a2f8c77e417582ee00340ba42978a6e0a5a690c00d1a413ca63e58f289d4f1c747534f5d8dd22cda5c6c013171927be3e689ee9cbf10a472f4e1592263852629c42118a52cb648d8b2c9c97244c46e4337866e392a6ddc7f91b752ec64898bb09777244c5dd4d37884e34da634c7eb18d12e6e5cd816a9e033c0477e4e0f8842383a7adc511120134a607f8d289bbf10846ef4b4f896e2d3a5ecc82317b133564248cd49bf319f46fc4bdf829e2f7a72ecdeb1cb937a636c8de89eb310947314d618d6a35825e3c52d178d321e0a68c868b231b642c84bc189722f025ccc53117312ed622c8bb49dff10b477f4ef7885a3bda7abc2cb1d95337e1068cde8a83248457d432f8a820cba7aac91b17412ebe48b8bae96c31b045b04f53884a32622fec6230bf932862148c98904b24544124c73898e32825a4c1131691097612e8c7296b3108c5ac4dbf804236fa0edc03903b53d4663c811717c53d3e12382849e9b099c5c34f4b82de003a096c11b02593d2627b82889e8f2fc414481d50486003a7a2c1d717e13d0e18b83629e83) (ReplayFast.packedGroup 6 0xf848568399072a0bf418090a0a15b393c729800ea1571294854c5250ab1429e29f85450899429617e83709c23384446e50a39cc60f8473083dd0602003c1cc839521432aec2264cd399a6043a81ad03503e1427e822832ca13b0d944ef897ca137273c5224fdd801e2f0c7ee5099894a425e2938558a12b156c2ab84af094a424e2908d2aa12314945064f47858e3d1a847c13f211b091c160508b88ea1132844c2c70511421e540904aa10b185430787991f15420e0ff8baca1031c74747507f83aa2fc283ec94505d21c6a83dc08b096e35e283cccd71ee541de67082baa0eb00cc1bd5073870624fa838c6c3051141be0fa800ea0db1b0c5f8506b83c20b12834c5bb0bed419e0a88180a0cb20dc831c8a1113e333a830c1b70505417e3528638a0bb278461583650776156a82dc1f5058e155c2ad851d093e2b341615059866205bc20e50578aae156c2918529095e34aa82ac2450899414e2ab855b0a4614a424f84af1a563c741bd8c59060e3452828c2c309de0af23d5c7ab1172237a827c5291a55413669589cb05f13b660a180eb07023b640c2504b8aae156c23b851f209312bc50550479f5e3552822c00713a5410e1ca84f8a07f3934414500f8b062a82803c13f03093f3e0a080eb030938a64f88a368bfb188c2fe900720820b442fe8623200e41041648f511c5240fc7e780e7022e04a47b7819b007e2804414891f0fb2405c79cc6ad0db214342968e27146628c45b58cd917e640c479c827311f2194c53f85b718b216040ab80cb0c2d3f3e80386231f9e20a48078fb116553f3e803903f1c5217f4311904105923d442968a011f9e20a448f87d90a22410c0d78095015a028400784b50172156436c8a3314622dac60c8bf31ad223e445086750ca62a044b58a7f134e09041398271003606ec62c8a0b02ba14d2821cbff02ce06442bb900b0b653f8647b8fe111f14106685809501423dbc5ff81b0a07f188c2fe86811ea140de3508d54a00f17f4311900705a240dc492903d8d763b3281dc6bb0e1d40e63648d54a06f188c2fe86831ea140d64eb8996a067030c30a503182023c9a817c37b05fe2ffa816c2c90361401e31185fd0cfe3d461668f511a153ce60de86a704ed17f671486230bfa401c2978f3901ce049c0948f6f0a1a00fc5008829124a247c3ec8bcd1fd31ab436e8a3314622dac5f9827711f2190432989691fd240ae54386889e7317f48038f39124a18a279cc5fd0c463ce480a902d205602aa816c6230bfa3ce4813502b85ba1b0c8074f398bfa188c79c80ab0b6e06bc031882920171d7c2c74f398c4638a429786dd200e17f480582dd036a2f7c3fc80ad096a15645188c8b18322fcc79c83fb0a6a23e43ab86751ed9402e3118e290a5e1b742fe9007140220a448f87d92016025405680a1001e12d405c85591462322c5f988f71142057c6238646a0171f640d7813f201639b40bc901b80c616da805c52f0dba143c2ab8a31191630645f986471e720a944a983fb07f223e40f28757070208fc4338ab3134d401e2fe86232016406c80350298fe6352a803d0070c4617f48058c99202a1c148075027835e40765e78b9ca01738a429785fd2016049c0948f6f0a1a3e7c01f8a31146a322c60c8cd917e61b940af87f9054a0a8c47c8d4b07f60fe44a9866304620e0c30a85891b72344c5238a4f1072001c4cd82f3203a408e24281f0a03b12e40f281bd12ba2812805d0070bfa188c80e82d92015407631185fd200e40746ce85111c5214bc25c90230aaa01b404a80ad014228c451a800f19162fcc4ef80b90cde20a43ec86e502be0a946b488f91a96078c44f867b10fe40965778364a047188c2fe9007035e06d464c8705204317e480fc0dd1efd407616b86c9036a06c404a817901b20a22806c8a111ed401e31185fd201a401c80dc1171ede025480b5019862a351a80bc82916da2e1a7f0ccf10f3e3f8280ac1b5202706c4808c0a11739403e3118b4b1b0540363119007024e04a471486811fa24012805c0ab036940261ee837d07f1401e71485fd0c461a0405581af1fa21b042fc80dd19d22e1a802c7f902be14dc36e8f9f1462322c60c8bf3054a0fe41fd89531ad223e4331804f0706121445281f12007266c5885001801e02547bf4ff3847e162452589a88bfb188c2fe8ff51fe617f4311900102463dbc5ce86831fdd40067f985fd0c463ffe3418ffd85b23c7a7fdc1551ff308c41514ff78d360a127f2c6c71fc93fce2fe8ff30c463fd64928c989fe738a43fc815f0dca14dc2fe86230d0619ac33b82d91fe606d409381291ede3e7c01f8a311916306415283fb090a34ca7f9c7f902be1b9429b806d11c61e2425b8fb91ed228c418c8317191634cc1524ff18f9a29ea74cce9915a20f5a7f7c2d9012206ca7f6c38101de0f227f5c8350d66234a7f4c6ad0a323f9e139827704622e927f2c8db1ef217ca70ec94519ee1fd438d45fd8c4617f470e4fe18f220f222fec5fd024e38a429786dd1fc13f8e356850d0a5e1b747cf8a3314622dac7118beb17e609dc1398233046219f433f86650ce2308c53f8639130a2b8c62c8dbf03860f3466b8bd70f9a35b43fa886111f117f63118e1d1c5214bc31185fd03621b7433f82d31fc31ab47eac6f7154a30ac5e64fcf99321ab448f4fa589d608fa2fecfcf027e))))) (q (q (q (ReplayFast.packedGroup 6 0x44ae4fe89c09fa30c2430d8fd0a19f1bdc333905e9533061c3408d0112f21a8466c86150c2616042dd8dcd0bf2026409645c981f61ab478c43098cfa0c2448c85c90d8243aa2e4c3090cfa246469683090cfa246441385fd0b920ce4184867d153224643ec90cf1839434628f8556a19f434404581871a0230dc8678a3722520f741f0837d0e7e326c6a185250a3e127c66b850b0ab544a607381310a224362868c30107c2039c098851121b201b40448fde861319f41848e8b21a219f4184891f2247335459543098612209c33e85c921a22cac89583090db217f488d83dd07c20e5439f867f0986350a184d123061144966708cac8613172486885fd0cfa0c24045830ba24a42b2184c5c921a2394c36c85fd223642bc1ee83e107320e541858723061244a40c38d01186e1a943328a370c722a04883850b09fe282c899c4a1226314a42ac51298db2053c0a58145225e11b4836867f067541b6288912886770b1c836430b8db2446c1ee839507c2394c186830b0e82003c226803f067611d489781871a0225e435086ad0d4a199464585fb0d360a2433f8d331b620b1a897c13f029e338420e5123a1a22cac40e9122a25b0e545b1512b8bfa0224045912509962b4c66151298d5a1bdc5528c2b0ffa447c0c4912781ea2dda891c5c921a21b642fe867d22462b4c88d91258112022c2658f1ca2470f843a09046a237039c73c8d8aa1a319f42fe90d10116431a868c52d0bfa19f486885c906723a2c3ec81510db2431c37b806d01122a94265895513ee0de2887c37d07b943462fe85c90672054436c87f90a5a25fc37b8511154a04c44aa90088b934344887867d0bfa1724045911aa24304b47a3510b8116061c61b8a372215447e2ad85570956128488ec5231415446e48f85fd104e2cac4248d43093e445488cc0fb222f14346bc51158d9a2382889cc3720be28dc2ab855b0a42149c882510fa1a2443c33e9111923234b2887c50f0bfa1724886c08b0db219943388a1f0dee44345524a1f8a1e417c53f9109220e03ac07b8a37143e3162886cc2b221718e4883c557220e156a884cd771af2441e2948523220b12ac66b51038b0a161c5bf82e906ca0d8423c832ca203212487fc6c111c143f64248dcaa1f7264c0f84f3d9a662a0479e8c7aa1eb08fc11c8a60a1a317f42e4808b0cfa431c86890f501f614346bb8d7921b2149428f84ab0d4e43e666b90f78cca18e287ac9190d9a43ae4808e8ea1a3022c0a88187186e28dc2878d4f0aae12ac250851f19ae433c680866520bd433e36990ca8b9319f42fe85c900da0224265837921a203ec28690cf19060ccc87284cb0db2438c356891f1d162cac4058baaa1c71bdc54e8aa516d630ac13b855b08aa43d2867d0d10a1a17f407d867d21c6433c0a8818512f630dc5b58a37153e09cc2ab855b09c6435629290d4a1c74344286897f0bf9434633e90d121ca19f42fe85c90112434403684cb06f20ccc78e837b00fe01cc87186d90a1e43ac391878d21b6053c29785570b3628c46458cd90c8e183c0658f8aa1b704b486d50f58aae156c23b852318a143ae36c812d19060c14183844d001e09241d080b9128a43ac878852f0aae43ce3328a3920be309a878cce102da106a875c4130b8e0392868c67d21d64344287867d21d624642e4806d0bfa0224265837b06f2372c413871d060a1cfc3ec8895120a21b448188fd0d860d14226824d00ca018434f82c50b761b6c6ed90ef99ba3912875c5c900da19f42fe808909960de4875891f0d9a3a2c3b0880d21db1e9446e50eb8bfa143c4bf50cb8ce218e22e4c5fd0cfa432c2e480fb0a1a06246bc8d7712f630dc5b58a9f21ca11dc24f867d0a46439c356891f1d162cac874c8491a85439e37b82770c9e19c422a8a0c8b93432c33e85c921cb246453c45c98cfe1722866c5232199172686585c921c71b3433e891f1d1643764808b2a8b9317f428785c9029e14bc61f45c9a19619f42658f1d025a0b1c86e90df0486438c0b685c90e45438e19983ad03ae0a0a86fcbc3001e075411645c9874a172412180e4a1bb0b1c865867d09963c7409685fd0e3a199433890dd06e639741bc8305112e2f0c670816d0486361c0fb880aa1bb0b1c28784cb1e3a1b6418a8c8321be061c6808979186e1a8482f8a371336286c2ab855b08ee07bc25e844f089a091414281d5001e02e40b690dd21c3161c4a550df8db204fc0a5814521ba1bdc55287fd031203dc5b950dd8e3a0b1c28784cb0d42417c4a2801101ee003c6bb8243044614746c3821706f6202c39f8896a1b71b0c7a350d982a2061c61b8a9f146e25ec5b58d790aae435e292851f21a9433e35086ad219d435613b86f70c821154869c64f1419432e33f90caa1a31b34867c9191b96209c42488db115a23f45b18894a19b12b450550cb8cfa17f48638919219a19f42fe90c71232432c6e550cd899634da865c4cb1be71c746128df31a8543262c28610a18f05440c38c37146e25e45f98cd90a5a1b643fc85590c2a23e433286710b0a11f47b650c58cca430e3388a7e9be71cfc4368df2982330442e14203840609da860c3d306e9080e2aa82a5093e080a85fc3d7072e2f0a85ec4d5089942ee1e990b999c2105285bc365216b0b8c1f050b3933207c2858c00716ee264c50581f11142217447a50af87ba) (ReplayFast.packedGroup 6 0x5fc03687f90dca05d46d883fb07f20a8c6b481e1062a08cc118889f00d60e442c089e90c2e297c2e15017a0a6405c184861f1fe1405e8cb905320ae0c24492861f202e3554341919ca02f0c244918511124a415c25c85fd01ce405c8d0c0891af1467e0a28d269bd737ac429519b8916134280bd1970612017630f919b00b916c651a89df06c501761898ad3023a0c2430f901700ba16c28cec3090c3e466e2ba8d82a32f0c244929057097217f448e83130a5a15645188c19232e04c48cd4f4f859607747a7519786260c248cb85fd124a415c25c891d0a5a15645188c19233705448ccc7f92011465e18489230a2217f44929057097224742968559146e30dc5188c1914662dac189861f01ce2b4c8cb81510ff20fec0bf831500da0224043846706f216dc268806700c6122c162822f041a09b28cbc3090dd546560038387140945e644f8795119d45de3649180a0af414c184861f2301414e18486baa07330ac2a9431386120c4c48e9176862745e4184861f062620a2582c14f0a5e0efe622818486270c4c2fe83091246143c49283bf0c3e1f6482b806d011201cc03f919516da2cac8298a31146e336461b919701ce03ec81c817d0d920b5458287410af217e426284bf06ea16ec22683310c26003c36886e51995465e0c2814f232546563ec852d02a237947138a31146e306461b83fb030a0c5481c837500763cda82bc7d9062617f418489230a1e249430f919501ce03ec07580f70d9217e42dd9197030e25e461b8cd9146e184482b858718b1465e0a78ff0a32b0c2430f85fd1af235dc59a8b6723271aec8c05191801e2f0c183837aa31f0e0c3dd889f0f45463625784a51102418c479518b86ea0dec2468344877f0c2430f83bf1b39440e0a88c3d1c4d0efe8bc8313061224943c485fd011612dc2878d57146a277c1b282e905ce28dc61b8a551466187c6888d79030e280407380fb20720efc1d8814b0d9215745bb85f90b4e19ac4ec85bb0cee161430491031ada1e8a8c4c1510dca14dc309861507f636bc15180cb0b0a161c24285c3230f0cac4a38a60a30b227c467518383ea163a8c0c2cf1e0d45fe0578378a2fb2ad40f484449fe30b2c783c6eb0e150c4e2fe83090c3e20a464c8925123a248c2878ff106262cac2ba85b90b9a1aec6aa80d70be50c4e3ec852d1c4e05446f28a31146e306466c8bf3186e0fec1fc8315070245f40bf806d1e0e119c1ba875f062600242c7517d82a21f6407380fb01ee1b242fc85bb0f4e20343a2859111f2185c42f8053208b41141954ff18612187c64c8923123a249441487d90bfa3fc4760cb2b100215d4760503981ce03ec81c4ff18a1e355c51b8c37146a277c5188c19096e14b40a88dbb07f60fe429a8319070244ec8be806d00fa0d4c2dc8e1f0aba20cc7f8517d82fe0d9407b877f1c3d45ee3758cc8a2f30c248bbc61f193139de2888e76a2eb355c51b8a39186e2fec43a9173a19e1b4c8b8c6730c7121d6500887500e201f44a24a0181d623ee0a2818490eb06240c380eb01ee052c4a24309940223ec401830910e9416e1128bd103fd23ee184861b11f620a2154cbf105520a2a47dca010612186c71986810bfa0c2430d8a011c66326448a87fb0ffe23ec60e857520b6411c08e8f4ca0b71a04823850f02a2039c0c28c37146e355c6ed915d015e3dc482d516383ae133a88dc6a11f6e2ff288bc0e70a1a04cc2ad8d79002228dc51c8071186e2fec0c286f7028a1a9c3338b7294030c2430d8c992236247c34083091402446c30d8829165615d464c891f0bfa381c0368267015e12dc72991171aaa3edc36680fb1af1445e07391170235446e184861b140217f48b188290db22cac2ba916f208e01b488d516f8aea16e28b6c41b00c2105a8b5c4e304e5458e184861b22c620a28b4c0870db2143c25a91650ab603ac07b8a391f122fec0a586f718b21a943348a7ea1c712d451d4f89830e30dc51b897919b21b6468086a50a1e287c32886150c1e441c3f68f88a0db1b6428780fb0d5a172437b90e302960514552906d185601f48b3cb77223d458e1848a010db217f430d850f0fb22cac2ba8cdb22c6411c30d85fd01ce046c8b285cd202d459625a80871af1458e28780fb0d5a1bdc54e8aa516d630ac3fe82770ab6082c0c44cdb8db216c42dc858100ba01b413380af017241b40968d550bee1a842dd86f719b61832836c6d920da052c2e4516183c208aa8afc9a9048145760578f2ca2b733c44455159910623e28a9c7f902a21b6429686f71a022a9454f895518561ff453983fb07f22f340c2861500a602fc0098cd294030c2430d85fd0db2280419c86f722a620a43d48aa50ffa28041ee85fd22af05448aac0e70309454e50083090c3620a42fe81510db20ce4406875f1d2a34028a8ca4f0b11453e36c81511a01453661b817ea2971a8414451498a6e23e28a3ccd720bd45161b2836305d236ca8a1c9c3164d450662f898503a144fe333913d8ce629fa89dc2e705ca349a89cc2e716ed2a6641987cd11a5280654c85fd0612186c5008829123e1f64296850f0aae28c451b8cd9186e1b640a88615226f061c2c08e949fa3090c1444a998bfa0c2430d88290fb23f4429686d902a2379474280e701f61b3454c85f900da16ec3d38613101a29dc3af876118563634783513587f6)) (q (ReplayFast.packedGroup 6 0x17bc69a45f1909217c448051db9ef223822f8c5f10e85436609980e700ba186c86c8131025a10d404d8c970fb205440c28979186e33645f98a3723b230742ba85b30b02184436185bb0be5476629686d91c4e23dc2878fb7222f227446e50d980ba477c2178f710a1a039c8ec91db0c3604cc88b8c9700da173460e80d70aea17cc35090d8a3bf017407391d923b6186c0998435010e0f548948681192e30742ba91dd90921d0a894ce792251476e0a88185186e2a7c51b897917e6336460c8e850a5a1fe436c83fb0ab21bdc30a88f90eb2128c35386531ed947660a8805d01ce061461b8a370266476421a850d1ee202bc7139116a3b3039c30d8ad323b204741338fa182663e8464b51d982a206144bc8cd90ff21b6430a858123a13dae15281e31ed5475e37789ba9f5b3eb464b4fc38b123f0c43351178c36445c64b51d58b0216da7a1c6c11a6912a62548f429e473c8c61251d3848e0af28e8c0990b6d473e58f8978a39b1bbc1238ebf00be0b0288bcc1d0ffe15d479649ef8dde3afa4aec0d102e504ce073805d12ba10a4212842b222e2494491850f20f604ca428c9d7065904ce02e895d084a445c491850f0852249448e842b101e207c0738d57146228dc6458bf3186e04cc096811b007e21440a786e50a5e36c48df8edd2052078403682d5044a16e45c3822b03ae15743c684cf13de24fc23a91cb932e472632a81f090a3017440f880f12ba10a4212842b222e249448e892302660c3e3648ff08267143c6ab8a3117e6322c0738133029e1b942978db1237e0a8c814804300da01f411885b916ee15744f78b7f03b7227c3f688f68267143c6ab8a37186e039c099813f1dba464a099cf710d76460405885b71ee21aec8c080b109a604ca058c029016104ce7b88bcf0b7204cc2ba81db01aa034c3758851061e11cc670841f058a1d9c24b8342a22f01744ae842b084a10a40739117143e471633e891e943f022c0c48c37153e45d448c86d90dee19943388a1ea22f01744ae842b084a10a407391c5122a247c36c84b72236445c0968681238e053c297818517ea36328e3c16f03ea37fe16382bb1bfe338288bc4b701ce143488b855b1af202e451c807100fa2fec4a286f70cce3dca8e2c05d12ba10ac2128429101e039c287916522ea2464836812d013216dc0318067160a470e16382250576075c67051758a1e45d28dfc50f1956355a748c49906852576073895d025204c40a88e91123a248c29691738a220efa748c95d0252039c748895d02520174098815101ce061461b8a37085e39e428891531aae246270ec08b1aed257602e880f01ce45cc492891d124614b428787f9237e10cc0ce81a1024e048c7b784b7007e154c5198a31146a388c60c87bb1c3a14d41fd83f912a60c6c1c0913b1e121f3470f893f1a5620dc0e1895c9c3b055c0af80e70a1e14b425b85531466388c3dd8a3117e62dac01f87f90e0a1aec8e090291ad223e442f8d8f0f9a22fc70e8276a3831b44385470583ea1c148c051bf8a1e039c8dec52d237705441df51b98b06217430a88f9236f29d459351af82a21fe42968557146228dc60c8bf3186e0fec1fc902911f205fc1c0885f00f64112013c07f004d0c261848a0aa34f05448d351ab8d760b3c3854e1d837a06e470e517380ba203c0739173086606740d081271ede14348d78915123e14b436c87f91c4e12dc5198a31146a2dac7118c1917e6277c47b88f92052217c42e8d8f0f2246ac4a991b30d4e46d65408b0f114946ce2868e2714662dac13b81b70d0240148d451ab8db21fe447b88f910be363c3c8885d007e055c8d586a71fc22bbc3bf91b187860f9c1af51af8d5a414c8d6c9190a5a3f5636c8fd4a0a71ab42868d5714662dac13b81b70d02414c6e651ab84ee06dc0af8681235307d4112517381ce3a440a880e722e624648d3c50f030a2fd4713517382a2039c2878185186e28dc54f85572156156c28f84af19ae45ca8d2c77f231f0ba439d50ef97e623c24a4cbf31291405e03f8c589e1f19fc1124e99938e0be268ec8a711991eee1c187bb07911fbe3f7918e8fab1c9439145fd85d20f32184c38116ed0176184861f00ba32622c6c08b0a2235aa189c6ed059e40ea02ec3130612187c02e87d50d9235542fe858c960f022c68e458d9052163459545fd861224743fc85fd00ba187c3ea86c90bf216ec80b86e50a5e249458384b921de1562674cf0f0b112c1e2fe83130612249480b891d0a5e01743ea861f0d9235542fc87f910522c1c674880d0ebe3a64857c0af0b6d2c1e0a78d8d1462306480447d58bfa0c4c1848925123a248c80b817500ba187c41490af0bfa0c4c1848925123a248c80b817516561c943ec85110dca14bc25b8d8d1a4a28cc51888350d662fac5f988cd11a640a444f8aab0fa905d6288814f0dca14bc3fc8bcd1462322c60c8bf31b620a8c1fc83fb1ad223e40278485046608c444f885d072227944ca8ab512d607c403d86b3160d01762fe830912462494189861f01ce04c408e8ad300ba05d48d288288e0b1c14112822b08d2077a8d2c51120f62cac341919ca347022c6bc519d97860cc41808374a32f05341df50579bee28da829c06704490176184805d02eb0c2449183130262144456980e70bfa405c48e852f029a155c5188a371916306466c8bf3186e) (ReplayFast.packedGroup 6 0x322c66c8c3702fe01b45cb807d0b6e2e1c16785810f1a1b94151861704623e2a548c11b0c3e04cc3fd870915222cac2ba86930be52a4608d81330c3e02c43fd87090da20174690850f0fb206846f2852d086a389c5188bf311f221645488c25098e215a3fdc11b0d7502c6099811b01621fec7ce503b80fe2dda7cec6c71a691fee058811b0c3e04cc3fd91b3192e307439287d900ba10cc3c484b70862143c0d0842b0236187c09980e722ba28cc5188a351c4630644ef87bb236240ec5b38f9ca0771bb481d51b182be055c8d8831305ce02348a251b38162046c30f8133192e046c30f813301ce01744018151030a30dc51b915d085e356409851af897235e28aec50f1bb6156c25c83129a43046c30f81331a411fee08d861f02661fec64b4f2d914e332641988ca99571ba466447fb8162046c099805d0dd233240d0811b0c3e02c43fd880301ce01740a88cab085e04c408e84b70a22156c51b8c3702fe01b45c34cab80ba046c30f80b10ffe30742ba880302a21fec073850f086a32ac006809b170d32ae8ae8f2d097201b4655855aa29b1a642f940b18266046c30f80b1229946a634c88dca29b1b1c46e86950e11451e36390d78e1e414e34a88dc8163046c30f81330162325a7b8c50f0ff2414c7f140b18236187c09980e700ba1f640588431085610cc0d081271d823cc46644ec18a1a14b425b85531466388c3dd8a3117e62dac36888f91a96217c6c787cd1e1d02c63ec80b11ee2435c760850f0a2204c27b8c11b0266039c02e8f71084a04c40a8852d02ea2f341678a37172e45327b8c03f01ce3dc428782cb05aa414c0a7852f0aae28dc61b8edd235e10a286bc0b1023604cc02e8cc921ae109409881750dd5435e08d861f02663dc4364871281632b4c096851901623b06073805d20f646f421444b385ca12cc1b240b1825a2b4c28c87d90236187c073805d1d82414c7f1842910022cac2ba8f2d00da02c48df814f059d414e37286df059e12e42ad8a31146e306461b905322ca10a2829c1510a5a0fe41fd817f0702011403d8fe9928a19ec31c4ec1825a2b4c3ec811b0c3e04cc073805d19921b447608fe38a32054429684351c4e3c545198a31146e2dac5f58c1917e630dc1fd88f91a963c3c0bf885f10ba1f34022832b1fd632f2787ccf711ee23e46a586b31142217c38d8277038e335a2d9c149033b050c62c411b833a16cc08d86230266325c78790d69f4321243608f399156236a787c05d023610ac09384310a1a389c5188bf3033a04cc36c8d690d82445a706c31b1ed9067608d812700ba16cc2188f6f03420674219818d0c4610ac09980e71c1a3ce464b86ad0a1a30747d0855b146628e45b58bfb04ee1bdc0db867f0db607d47874fa18d5a143424f84b51f421bdc54e8aa516d630ac1398f9f0aae08bc0fa8d889f431b4436d81f505862414853884d11293ce6706811b00ba045c0ce86231f41383608d81270d5a01747b7803f086214340d0819d0856039c7138a3316d609dc0db8e0d1fc63c3c33f81f49c1b017408d8431024e143435680e70856389c5198b6b04ee06dc29685b31ede00fc0d0819d0c4604cc8f387d91fd23ce48d445ef8466335a2d9c5ef00ba046c09384310a1a10cc25b855b146233647b781a1033a0634311842b0266383433e8c97183a1f642ba85b30b02019c36085f30b761a4c34d82bd02be1b6c30b4e0d80ba046c21585ef0266049c218850d086612dc2ad8a3117e63dbc0d0819d01ce1b646b491b31c0f227466dc6a111b917be08d862300ba06747b78127034210cc21880e720a5046e2f78cdb02361b340998d348237017408d80e70266381c66d85ef0d9a3874214808b031230dc51b897917e604b436c867f11ba227470690e78ab23b8c47a4e1da1ba479a66dc11b19b6200c02e84250a1e17bc09684290266039c8f3808b1c3a45946bc851d08ee12ac8ef814f0db614846808665228d336e073811b19b60174212850f0bde04b4214813323ce38748b28e0d8a3a14bc16381f502de0aea66dc05d084a143c21487d910422cac36c916519b6022c0c49109186e199454f905f0ded336e2ba8cda9c0f17bc08d812d0266381c7068c969c0f01744108b2b0cfa1a042ba80991c0d17be08d90e723d2200c09985eea3d3046c873880300ba109428684290266039c86c91e78c36325a8f2c49f1af1439e02e811b084a1434214813301ce478c0458e1d031244246bc85290a4625ec61b866516d62a7c7b990e6a3c7186c8f0cec1192d44a64018c96a1b3022c0c4897b16d61ab470e8d7904e611dc27188b389560f5633283a78ce2283208dc13307aa44a408d86cd1a69046e89490d901ce05440c28c37146e0f5409881330a1e19f42ad8ddb0aae127c28e811b093e30946a1886b23c20e9c4598722a3c3147442683a723b322dc34a844d10da243a1d3c51d23ad046e08d8131026601744108c1d0ff60e9c8ec8d42a3bf0b1c8e651d98d8604cc426873d0be61a6c349869917ca21b427c844ca253039c0a88185186e28dc4bc8bf307aa04c409987f923b10f5686c80e700ba05440c28c37146e0f54217850d1c4e17c433e81330bde440609990d7a20230722f8c151030a30dc54f8a3712f62dac35683bf21ae156a1ead0d900ba10d4045867d2252431c02e83d5026617c460e85ef992e))) (q (q (ReplayFast.packedGroup 6 0x3dfa6f2c6671f6517260a8861b0ade01743508de5192e246486386f7154a30ac36185110b92355c21750c780ba1b4c7d986c2a08f0b1c4ed90a71af93ece28885f101f603a407a842f096e353c0388eaf928a45c26f2c61b0ade02c47d9480f8c3602c464b8c1d0aea1b046aa45c58162325c60e8575208d15be058805d101e15bc21484250856171436c8de50116431c757910909f6143428388dd113a199433f867123c647a40a7818712f230dc5f98a3721cd47a616391e7848e0a228f1c5291419442e8998d2aa2131994338910901d603dc885910d82962dca884c08b221218e2757c6a10d9a1bdc07d8eaea18f19f46f2c56f101e478a2e2c05d0ade10ac21284290a1e44342e2497f81ee2dda406c24509851716406805d0ade10ac21284290162186c8f585f90b8a3552406c05d0ade10a42159175084915be6f2856f00ba25fc3118431101e02c4863880d0cfe17e42dd8d5523ce0b4c8fd51e78ff21b6428690051c4e0b345188cd917e6184c6b4813f113a06b446d809d1ef120366f280b112fe188c86385f90a5a1b6440791e70f4e20343af91fd17b247a42ac51fd815616da8f4ca3122a72fcc88b8d68a18f37943604e9582ba0c641fd4e85832645345ff4de580ba25fc21884330c4602c46f286d90a1e469435085f91aaa16ec2ae91e89bcb15bc3fc86d900ba25fc29684310a1e389c5188bf311f221644078c25112611ac42b8de523cd15be33e805d12fe10cc218880f0ade14b436c8d8d14622fcc6b4889d11ba1b042b7c4b70a5a1fe436c850f0aa628cc5188a3517e6277c6b488f9113e36d443f856e8f9b04fc70f456f91f221743398a7f19ee29043e682e90e760d9400c856e92ff1fe436c880f00ba05448a98e850a5a3a544bf90c7011610bc8e888dd113a35a459489550ffa0fe41da8184a3f723845f881d51ef13a560a887f90db2203c058861b23ce3a548a986c0a3f306ec5064e858cfa3a128fbc4fb14153a168a981510db202c402e861b0a5a3a142dd85f90d42474437b842f154a30ac6c651f591ba1a642fc51d18d421b3437b80fb1871454e02e91d122a625fc863850f011610ba8f9c1871a0225e48f8c6a119b229b274ac5f90b761e9c309880d14ee1d7c3fe8e95030d47be42b8d42a3a319f48a9c61b0162454a8d8c24509f145a61228288a1e70b4c0d64f8980e605240c34f1585d20d9267cc09519f113be277854a943f297c5bf480f816201744078f15123e46c421484250856143c36c91eb1aaa17e42e28a1f011603ac07b8f8902962ddc4a290f3223d17162bb85750b8e003c8b485c50e4545a62c5916923a147b607b8aaea3d71b6488d84b520da1b0a86cc50f01f643628d9c4c321b94536163914ca3633c5448f805d101e02c48a98431086646c46aa85f90aba16ec8d991e98a1e1fe436c8e27234a28cc51886a50fde33645f986130c1a35a40ab815d0b0616142cc88bb117e35b4577873aa3670174058880f2362355478a891f22a617e42bb85c7200146c678a891f00ba02c440791530862143c36c86a1234b303c71351538ff21b64296815122a61a842fc85bb0c2629dc5398c2b164a155c4618d68a2a71b648a986f70a1e2a948c7cc2b1c4d46263c0918ea2bb0784112514d83aa0892880c49f0ab143b61638bf0a1bb0b1c754500d8dba05346804f1580ba203c0588f150852109433e84b70db21a0488d85f90b8e099c7bf4f158cfa3c527fbc5c717c606b45ff80391fed402e28680fb077d3c56494805d101e02c478a8d550bf215dc2ba85bb1d0a2d842e38723001e162c04a85b69fcb2ffc0fa82cd05793a163fc86d90a5a3a140a8861314ee255461583f90aae36341da842e9f1f2f3c5ff4f1592521b0270ec68101563732548c8a114191fee41987cd234914ce299900c8be70ec41fb458d86ca0d8c18c913a834308cc29882a28267161462b411b90b6217c19640b18236187c09980b1192d04be44f88ca81631fec058811b0c3e04cc02e858d0d8e17cc09781a115224402097c12f11ba23847bc914c952304cc08d80b10b1a1b1c86e87fb0266046c30f805d0b1a1b1c3ec80e702a214b421a818512f2322c60c8cd907f20e0c8c489038dd61c222f9c6c71f061c3c2f980350d2a3f922c6c7fb0162046c30f813301ce017454881a10b1a200c0a88185186e28dc70e81310a22240a70eca9100ba1fec0d080e70b1a200c0a88185186e28dc058811b0c3e04cc28789039206127c2a8852b0dda35ae35d870892071aec38489031849163602e81a10236039c6b5842f084a16340984d6b8a1e2c14167808922ca35ac2144a918fb202c408d861f0266039c02e903d1a421b945488431085610cc0938f6f0a1e14bc4d8815f007e3c545198a311c46322c60c8bf3054a0a8c4a9853507f623e4118913b0636198c1e688670f9a24fc5794d218d763d52548c1330236187c81e87d900ba1b9454884250a5a3e3a548c1330236187c81e80e70a1e2c123fdc0b10236187c099805d1a42068464b87fb15221b1c70e8709201604c408e88dd0f4a2e1c37582db04cd402e36381a1086a402c006809b21da2e1a805c6c70e1204b480582db0dd5402e057900b0b6d1fee099811b0c3e1ba43fd87089523017469081a10236187c09980e70fb22a4421784250262047456981510a5a00fc5e68a31146e) (ReplayFast.packedGroup 6 0x1b4476080b911f2040443f914486270fac30f80b10bf20b64055901f051905d6189817507d6187c67490d901621a0c2fc82d51f050c4e1f5861f19d2436402e8313085210bc0a8850d01f6061461b8a371c4e2e842868f9f0ab612e4167431382ea0fac30f8ce921b202c402e808b0b8a3dc421281510bf2061c2dd89791916306466c86830cd619dc38483130da239143f88fbe9ee301741f5861f19d205d42e284352251171604584b722323fa4212417580ba0fac30f8ce902ea10a42178f7121b23eb488985c522a712e429581510ff21b942ac8a31191630645f98db10546254c1fd83f92052078c0f283811fc70cac11f8c9113b13dc67b883eb0c3e33a42e24f7182ea0fac30f8ce921b202c48fa805d08521fe421780fb07d6187c67490d91ee23f8c368870ea2270b543894fad85963b320bac17507d6187c67491e082eb0fac30f8ce921b202c402e85f90b763eb429681751b1a46fc8f58a310dca454a7d6c0b107d6187c7d68d54a207307464b417582ea46a2674d0d907d6187c058805d123a248c2fc8d550b7615746749113085210bc28787f90a5a05448818e27077e01fc0398a33146228d407589450fde306466c83f90c2618441d883b90cb216142ce86390e3620d4508511399d20fac30f90d9123a1a0c8c0814f0a5e2c1a7f4c1510a5a2c1a674c3eb0c3e02c486c805d0bf216ec6aa8923123a444c7f48429085e054429687f90a1e3d3c6ed86e51462322c60c8cd917e636c41fd8617205223e402784850656197c6744f4f8aee46043758f4f05961124223854b048e171c6be82c123e7017c0074fe9a2260fac30f80b121b201742fc85bb124624748f584250a1e3fc40a78d57146228dc6458c371b6247cc3378edd03c603dc0758fe8a3f719ec53f51f38dca053c297850f1aae28c464582a3045e0b5414451eb82a214b43fc91bf1f721b945188c8b183233645f98c871d2a0fe430b88f90a6640a4064865f1fe546fe16591e6a2270fac491891d00ba444c1f589230c3e02c486c805d0bf224740ba842501f647ac8c0814f237e01b42e38f7ea3d703ec2889164a23b2ddc294911c82eb14446ab8a37186e28c460c81510a5a1fe40ba8e952302021c0bf80e901ea316433d866f14fd469e3ec8c9682eb10d40ba5113885210bc07d91a6a1b30fac35d50c79d2a07c2845c36306ca0c6c1748b7e9fef19342318c549e8b008c62d4f43845e0a22626c0a306ed2a5e48a8d348adf149418b83fa87d715bc1f589151e85188e2838d2a8be31b348f445c9913a2a5a1f5c5c90ade0fac2f886231e8a325a2f8c3eb0b9202c402e85f1085e109433f908b189a1b0c7fb508b811605440c38c37146e14ac2ac85570cca19c425084ab09fe28327fbcc4d01160b1c33286710c722a047d5850b09fe0a245f88cd7048a075c8454fd3a14e243a7a2c67d1231313604581510d5a14446808fab0c371b4c8f145f18b9219fc28785c90ade02c402e8c4d085217c40a8867d12321b0c30d852b0db6376c1df8a37147203dc0758c3717f63e2437b8c5910431a943328a7e8c37186c8538820989b143c2e4856f0162017421a808b22ea436448c86c3189a053c36d81871a0219948894c4d8a8e208637782c7121e21b440fd169089a186e1638f448af31a3c4dd43eb8b9219fc02e861b0862143c2b78c1d1006208405883eb0d8617e46aa85bb0af2431c40f815f1bb63374626481f85a63fda1f5c05d0c3610c428784330b9215bc60e88031042207c05886ad0cfa3f4c2fc8d550b7615e486386f7153a2a9454f8e23185629cc2ab855b189a147c29284ab02ae05741f58a0b22762ddc08083c2a18f1b6c1668bff035a171c5f14fd38d5a143c86386f7154a30ac3458ddb1fa5431e36886db059a1a342fb873d0af2224c5ff8691120a0b027e9c2cd0aae1474348868d058217dc2bc8bfe8c37172433f856f100605442e48c1d00ba208440f87d90162186c217808b23e61b6c3698fd30bf2431c04585111f56478e3388a809fa7022c3388a811f5614443614fab82a2061c61b8a371a9e155c2508d1b8956147c505461b82a21f6421a850f0be219f426586c30bf23554568873d0af222542e386930d3624145e1800f06ee0c540328061058a14ac68d8dda8b9315bc2e488030c363eac48a8c969f5701742e4856f100610ac21284290c36325c8ba89188b9315bc7d589150b92186c0588c97183a1b045a54de58d2637927d8c0ab0b713eae02e85c90866186c2b780b11f563ec464b891923c617e46aa857723d6057c29586db1f7228c464582a30d0208bc7e951eb85922ffc1468095001e038414451e39f561b0a89bc7f7127d3ec67d585c90ade02c460e86c316953eae02e85c9086210cc30d856f01623ec464b89191f561b6c8f191371aa9478e8f18fab8a1e355c5188c190d5a3ed433386810ce615dc873815f1f55439e5ff90e6a3c71b6c34685f7226f15dc5ff868121cf02ac16681ac9f63172430d856f016230747d88b4a901f03a475745c98ade172448a880e9f6729fc037807b18b1379634c8b6e8be3143c07d85f08b93054430d856f016201742e485f91aaa16ec2ba8c1d192e24646f290e71f6610bc34090c71f7228c451b8cd9186e44dc30751098972156a873c05d0ade24646f280b10db61a04863c69b21113ece21a85c70b9a)) (q (ReplayFast.packedGroup 6 0xd5424f84a1096e12ac6738ce503f20234036822d036e022c5de8079010a4a94676847103b24a5493092a71236144434886970e1618843f386b510322b5c5b5929d03ea094400752a78d221a5c38652959242350a930d2a50a224a5431092611a42464c073812913621f1c71483cca52b144495286b50f8a206c56b8ae116d62fac4aa929d119e1bac0fa8bff001e0b0405c851d16ee282c45084e9252a151a952c62b124a4a6c915c68b0e2133b6046806d045a077c01881b701162ef403c808524c24a9467686b50f8a144494e922b103533b66c081e112424a9c5bb8a0b09fa148435e870d0aae1b4467652a783c216fc0aa92a30da20a7c4e086e914e61f9c30952a58dd607dc22684d714162ddc07885bf25424a8e4909216a5431ad43e2881b0bce4a7e5348adea53b36041384b3392422cca930c1e10c4206b409f92771a4249ec8c98d8124c149ee297852d02d549de4909146a4c30a746468bcc83f30234045849f19ca01b425b8bbd19ce08b40eb81d5010a01e425084ab049a1afc94d926106b60d540fc9298849b092c126927683f3078407381271bc2049493d81f90f922b5c570844d1c46271426b83cd078e282c2a7927516ee031414e529b8c56249438952998d7e0a22941c6e90e1949860fb81f524c1345637790a7058133966728ce70956128403c8085011a01b424f86650ce24a0c115822d14fe07640fa8d1518b14a5e2118be0a52b1fac1fa5293a51a09da948c6c1251f244c69a528d836e08b277dc1151df54a2e0fa82af001e04840d5461b8c361bda944cb6b170209dc2f1855f03a14a1e0b58be11b0e0454090906ea50b1b64617cc2f0ded4a0e332867104562a040fb8ceb14154a060d58ef117fd49fe12386ef211342247f2cde1023e3f92184c37f061149f642488daa4f3160c3074ce5893e01b4046808500f212842558ce719ca199493c527b824e2d1c0924f7592263dd45ab52798ce208ac116863903ae07544a28cd70172135c93bc00f03f2113293ac4e70192349a939c125051149c662c90c2a4df14bc36e86f7153a2a9454d8b81138a30ac5f9855709ba282c66b899916ee2c4405e80c301960a942f381f10cc623e447a878f11822292936c52b02be0a8a935cedb078d49a64f88b18a1f31b1446e4ce7895612840458079010a023416c82d3059a33966c08ce519ce19c487c85210a9e282c1388b6b153a49a287ccd8124ce13f45058b7721f22a94934c6f70c9e2a0287cc9b9138a09bc05d82a3053a1b5c6994ce58d4e339435392690a4243e2934c6a71b0249a427e90f8a4d31a9c2ab8a3314622dac645826d24d21994699526985420a7436b80bb16e5499e13892658aae498e4db8a3896d32da437b526183ae0754226800f09ae02e4693525f97c6058c0939261214e075c92f52618486361c10b925f8d86088a92ec9171741496e3338638a4b324547ba52578f062d1a92ac7fd185606240c2909500e601fc929c14118b149463e48816a49f22ac5f2524d8dd60af2925c52f1aed492656b8e230791491e34e88dea48b36a440d524390be23e2920c649111548fe418888aa47b1bac1615239848e48e291dc8b911c148e63658e1711c148de9198286a46b1b14143523383aa08648948d86a46305b4007522f91622372916c0c316ed48ae4dc8ae0a45301940fe5227a43e2dfa912c7c324471dec40d52218fb61edc40b521f8cd219d4540521d9156475a90dc6d105814866375870c99f712140278cfa97671bbc5d952178d7a1c3290ac88f11b1484e42488d892ef2ad44bb5211915a2e52907cbe513761d7443b520d90ee2422905c6c111b94826037807b16ed481e18083d8a40b01b41ba4d858f063612901c087030d480651b855aa3ff14bc6c651eb8a5e15620cecf8901fe3aec27d818500fe067469551e18daa2a028e0c30107b246a62058374a2f701f4693514580fa01c45198a3714722dac61b8bfb04e6061437b80c30daa3aba894c16d1e9530b62868c2ca20703444ae8009026d436603e82e7213a060a80fc07116ed3fa67f48a0aa00320d45404fe9948615c27c1c34b07ed3dc673282828c3f336430943eb85a240f2058c4b506c901761f5861f00ba249486c80b10e123c9e34985f886271cdc469417581ea3c9a02ec3eb0c3e05d4189805d21b237e27a7c2d917411fbe36886e505a21c3a02ec05d02ea10cc18984b7085610c41f5861f01622474491852d0a1e154c519867721b235542ae87fb0ff2349437282d123810c4e0ba83eb0c3e02c418990d90fde3b0616b870f19d31a5c14447ef80ba05d41f5861f06264364218850d086612dc21580b1169617e42dd85c50a5615445188cd9220601740ba842b02be1fe437286128f9b03bc11882728b8b0b448bd431380ba05d421984b7085610c41f5861f01622474491852d0a1e154c5198a31183233645f9831305ae1b242fc8d550b763d3c2ae87ef0ff61fe45ef86e51d2a23e4814861710ba344a189c05d02ea10ac1f5891d0a5a10cc25b84311246143c2a98a3119b23064519861f016243642fc8d550b76157418987f919d21fec2e2806d01021f341464ce98ff2069416885b70dca057c2c086168b8b01740ba842b07d62474058861f21b235542bb87f9124614b421984b70862143c2a98a330bf216ec3f78a3513be28c45f9870b2002) (q (ReplayFast.packedGroup 6 0x4d1610b8282a687212436588e0a68312d42ac8a37186e4bba99fc85d0cba23e299ec2c72677091c1415339896a156a8fbc50723ed4cde25c8558a66b29fc5208570a6670abc1415331859210cc49951978a56465a997ca81161d4cb67f68f3f04814cae16593298d7e1c2a993c2670b714c9635e870897b72f6c467494d929a28ca991c6bf1683091c5a053198a1e4592483c90710ed49f648f927c850b0b1c14253079322248a970c923192d2d0616582848143004414680a1154a27144aa8c2b260e15642ab84a109564c6496b9253029a4b8469584fb025610945a053198022374c28692e1086204841518b4107ba36041be8c7aa60f02845528c2b1fb5384618c835e81430a340508e10a5af017415193070549384602e92e70ded02860508c8b14623f6c14686dd0142322c54d92d7138230dc02e81d51b8e365c37b93190d4206140738e10a6431a7446e4dc783aa00246f082d31b8e1bda98ec50d0aad1e5e3cb88a484bb12ac28485548143017400886dd04ba191c1529307051a4c7405085590aae128425584b51ba61aac2868d810dee10c4090804f154a2d044aa87f907f5028611786dd002201745198a3114722e045f98bfb1b2e1bdc32a86a10d461aac5408b0f15ea4c7c0f281e30d0219fc5ee8c591046028427580cb017a16e4452855d0f22179298fc0091bc207541698284a63b4c6c51c8bfb0dee19543518a7ea60f4c1c55287fd1856496c98dc5590aae128425584dd1a554c1e37b86550d462a0453f925b186e28dc2ac8557094212ac26e8a0aa4b706140c380ed00e2316212ec6dd0022017412e9307263636340a38141147225145fd925b0d461bda98dc13f0dba002c004805d17c6363451c8bfb0dee19f4355882321e54c1e12e86dd260e4c6636e800900ba1bdc35086ab03aa053c6f082d317e14c1e0088aa5153630ac5f985590aae128425592e11ba6494c5798d2b09ba137c150866391ea198c5ee4dd383aa00246f082d31ba54b8600884fd1416056c0aa8b76a1e73784879425d896a0a342ac8a3917f628c45f992e1096a156451a899f14722fec36e80110542030c37b86750cd2097431c930704254b860f381e50dba017434086f70cea4b8298bcc2b0ab12d061f0830d16813f060d78fc103614c560f281e7190b281464253138abe158455053018a224ad609283dc8feb1834309804d0b110a6e1ca844c851b0a6c1469301122a14bc6c68a3314622dac7118c8b18322fcc95a842b08621fd436e852f24da057c3fc86730cce4b941fc52b5851a4c0448a852f1b1a28e45fd86dd0536017437b86810d564ad2988c50714151fd636e852f00ba1aac28681070a021a04339866704ee09cc1188a810c7229fc4f4898f1b7e0f341e187cf0f7a3f8449f87f507254c06146868105364c0428784310a220a3495ac2d325694c3e25b930d8ab64c2e51c930997f63bba983c07512894c161b1835f01020bea980c6db26014c0e2f085e7003e15c2980c05d0d520a3425b8bfc981f2c3c453428d80ba247c48c86a90dba303c14652fd92c62de442252f981ce041c879526f941644ec5bb810507990a3648c86dd0a5e017448f86a9053626c42ac8557094212ac25a84ff0a1e0b4c21881250dee2a944e2926f0c8e49b409f828d1cc62f8a937ca0b19220174354823f00060014937429b80ba0a6c48f89190d5214bc36e86f7154a1ff44e28c2b25ea15642ab84a1095612d427f8d2b24a6191c680807124dd0a6e02e84b70536245429786dd0ab228c451b8a39191630dc5fd92f50dee1a8c3338a7f0c72494c1528185030e010c0768944853712dc02e92f90dae4bf414d8559146e30dc97a92ffa4a644f297ec05d0ce62a0431c92fd146e30dc0c2818701da01c497a8944a5fb36346ab85270a424bee2858a0aa5f3017435486f7154a1ff46158d8d1aae149c290850b141634ac97a92531a02061403892f781da2dda97ac07d01f20622979cc8306f14bc641485810fb2185273dc28b08da39ea977c08725594bb61b1835d0e5a0b946674c6d819631b2975c86d25d31b147ba52e78d421aa469a52e58192139c63652e385d21f3c1e352e18d421aa446e8969113a2bb45ee52df8d8a238296ecb6905494b5662c899725aa07c2929c14724a540ae4b4902aa5b7051c0388d00a5b3316486252d780ba1aac37b52d58ff214d212dc25b14fe0f0c969c9e70725362e07e86ab1b1535761cb83d8804f08c407e8d5d14fe009c62c52d188da077a3a0c05d0e824b3e2da92cd8ece01a42c752cb873a13e23a0c03b0e8215fa964c49910154b1e66c8614a58b34d434589baa58708cc14e450184661402960d21f14154afe46c92bd88de4aee39f8854a3e708b411580d1006247ca558c89f0f722ac295cd2b10e36227c558c5bd0fda2ac204ac1b3036202546f052b58d024ad2832cd3d119e419446952b58cfa02ac41181b5256a06ca95bc85f20c54ad633e88231bc2018c70e52b39096347a958c7cb0f721c6a280c50104e54abe0af8e1e99db09cc6768276a55b05340c352ab8ff214cc6958c5902ae16fc30945038fa2140a954c15718b14a9e1be83d8a53b44d41524493888e124c6b952958b760392281c309078a0f1c28180f31a4d498622b845111a533b622a8d8099470fec651881899cf1abc5b94ce58dd60b020fcc35b069e) (ReplayFast.packedGroup 6 0xc5419987650a563ddc1fd8c25183224845188bcca7672da4398817d00da03f402e86190b6e16048fa852f0dca4d8453b89c518560a8c12f8556a3eb186448d86bb1f252ade3b587770f26287e50f85c28e63039c07e80fb16d2017407480f50e622adc8fa8a37180a4ecc51a890d13be18649f0878527d54f8602e861918fa206c40c878f0fc64f849f5d3e3007e4fa635d9146a7c724c44b0808ea7c312dc0388007128a274c38d872f0e66222c1af848706594f7e5d38416a76703f407380e901f603d45b48ab723ea4c6e51b8c37191d47d6398861927c6316401f931b0ab61564288852f0d8e245c8fa531b896e02bc98d8bcd0a564d8a9d5c8b50f614d9e1808722a28f451c6aa531b8c321b1c2dc91478bf215dc2e3800e956f03d407484b9156e2b844d08c2b27c6156c62c826500de32ae0f18212956f0b6c07e8b6901ce03a407d80f50e62017455b817d00de251462c93e3146233648a387dd0fce1f8c65589170e361ddc98d5147928a186402e881710321c9c3b5871b0f66451c48b86e526cd2ade9d980e701fa03a407d80f516d22ada74bc5210a4e34aa55bca7705b61cc430c805d156e1dac3bb8e972756205c3d98793228e245c9eec6e51c892ade16d87310c32017440d88190f1e2adc74b87bf228e32e448b4e9796fe24fc5bb93e3028e30f255bc7e300b91cc6341805d0f063a5c9ee93df14b22b8440c881b0f1e4f840a38187186e28dc9f18ab70fae1cc49f3c5870b4d4f9600782ff1f014f8e84c8a0921294f8662c86770cd629fa9efc7fd1856061c0a3925316ee4f7a9eec07316ee31649ee8ae118564f7e84a909926fd4f76045806d00ba1e0c9ee8f8119724ea29eecc7d00b93e062108c4b1de6113464184bf06e13a5e02e878327b614449ee84211f023a5c1f053dd8f0612dc6ab808b146a28dc4ef8c37180a0d8c697936f1032206c3a9814727353a5e288805d0f060b8c9d484b71aae022c74b53a986020bf417f8871001e1aec56885c70bf53e06288852f136228dc602881910364ea43f087bf16fe2ddc0a38073187d21c65d38b8f195a10848b68399072a1c8c2268871097e3e029edc511029a14ac5e68c3f146e01cc6028b7727b3206440d87bf1eed4f5e33b866b15014f563598a80a7a726dc58d88cca7a3078c15253cf8602215a9c3c7e90a6e05343728e3718fa328c0228ae115aa2ad44e2895519b227940d09386a79b0fe41fd839113ca250c1938ab4a79727ac31c53c98dc6079c8a1c8f922860a929e3d3c316314f1659293c3980a205a9e0c6e519ed35fe7f58d7ea587205c3d989430e3627944a2814d00de078c0c38c9b12f20e4464592c2a77f279c69553bd83c641129ddc9d306554ee63d98816a76f1e0c63e53b595c24ece3fe8c8ea76332ec58c53af95022bd443453ad8116323a9d5c7dd00b94ea63d987db1025046e4ef890d06c6046c44553a785f64e964e7871aa74719bc54053a194aa4e7e2d3863d0ae54e763368a7e9c6f1f9c71b8c8ea7371ecc55753998d761c329cbc6790c714e563c28d9f111529ee31f863d14f544d689a829ca727061c9c8cda710354e3e0398c76a71b216c553538b8fd6205a9c4c3f307f61e6c1c85387829a1fac722936907f14e064e28ae0a6fb222c856c73705f541e63f583f895cb186457245178a0a145c5054b6981ea03ec07480fd01ce41e49be8b6908423bcc8568c4b089a00fc23a8d48a6ff13f42848a0a96d34df412f826b0db62da4643537d8db64df40a6852b0aae28c451c8c8b17f60a8c13086f6a6fb053c9be852f0aae28e44e18bfb0c8e09847b3537da70241e407d842101ce3bcc625844d19062e3c18083d7072e4df4902937ea703039c07d90790842312c36d80f5270214745d38557146228e46458bfb1ece1a9c13093858c8e0a8492993838caa29fa9c0c0e701f641e42108ef3089a320c20b839726fa0de42608681097d4dfe16f86db030e34044bc8c3704c2322c51b829f0ab6078424f820904554df65e1867f0b994dee3a58047155d46163d99184a6f310841b94fa78f1e3e9a204c40907ad4dde2108c4aa6e71f8c38d536f8ef64c6e3df881aa10b21b44845079829e1b6c07e80f501d241e44a2931b1382322c5398a9b0dee3dcc3289084a63703d40749079000e264c62c8945029e03f436d9373010e4dbc7b986f7154a30ac9bb81f10a4e4c6a9b7d36f0dee2a9454f8c2b14e642143309377854a0a7c2938d8104be4dd6255855aa6df09849b75373829e1b6c680826126de3dca83cc14f0db601c46478d0112f230dc130826b191628dc151829f0ab607a42908655095641e298dd31b05454dc637b86651ee54dbe32a829e9f43244c7d0536d80e2061a9b5c84911254da63d08390a6cf3e2c30953658e2a16227c5c7931f154d8e21090ac8617022c210830aa32b10842659194a4eb10848cacf1d215943ee1fd83f9062e0c6493a919521f60a729b0c7e70dca18528bfc7eb07f6206418a878322fd38662178e18a6bf200c212882aa6bb192c0118c54a6b71b840f853598f6e1f7440a45fd8f8617f2543c969150e1a1a9abc2cf26ab1bb4386500f8b0a403a9a9c1231aaa17e401785bb035e04fc30953518246187456e534f858e4232649c8a719264cb29a6c3c91c52156a9a5c6a90fa217a29a4cd3904254d1e07e85111aed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cc2d7828a90e713cc31a88e115a2237a398c4f30b5f1a742d7457d89e60c2c073828917e218d492344f3805e0c2c073898707be15f4279869d01be237446f869710e62fc423888b9089a1c7c1d584210806100443b89170a5e363451b8c050e6121de49689110922126c340867d04ce08aa439c831005e03e41858873125a21dc2108403080212dc3c2891110b2222c58087fd0cce19cc53f925324b521de1d5871f0e421ea442a844710ee1524488487386fa0b5448b84b90a5e15645188a3718323014398814d15f11cc67c284208afb0c2c017898701ce0f7c144828b0afa237447084f508e222e4226871d0e7a1cc416a8b39001200ac341858f0b691cc644e837d05c2087c10a88ab10e614bc36e83ff029a1fa478943ff88020ffc24e457d81ce0c2c14581b705120f7c1be802f130e15f446f8ad10e612d3e53a86148e6300bc07c80ed06160b5448b84b90a5e15645188a351832267c398817d010e108457cc7e907f11cc610987078cf624f22bec30b01ce0a24145802f11721cf42be86830cfa0b522bec4f705aa1c1c59c802b0b7113de170821d0c6616e2017c30b01ce1b347c5802f0afa13dc46f873107be0df41ca84f3029a0a2c45c852b0aea35542fd86190b761b6c3f58e4507f21eae4aa8a768e631b3427b85afa57a237a27bc4490d9a22b427a84f707be0a2414580370b5e18d449688e08c6b1cfc45c45af83ba0b522bec57d045e00bc7c5830b0d9a039c34e86970d36092c0a788dd11be17e42fd88310e7a18642d785771172215436d800f17e211bc23583df07c20b84496822903c2019414f8377169e26fc3c2843b121a100c200888b10b224422bec02f1f160c2c36680e7051615f42ba88b911c2237c31a85f915a2186231ac8b9179515f6073830b0d9a17ec2e3830b0d9a3e2c073828b0bf615f40178d55029e186436d85bb05121a6434988dd11be20c495e83df07c20eac210840308020b8449684b70f0a087448885b510b216044458af90c1d15f638f87aa805f3e2c18586cd01ce00bc2fd857d257a2f2a2bec0e706161b3401785fb1aaa1cc47c583df07c2038c3d783ab0842100c200814f0c6a2c1c2978bae805f3e2c18586cd01ce445439e8855117215f4223846b17e20a2c004802f0d3a237434d81ff0bf21c1c1708228a22b0c2c36688df11c23e2c073869d05121a642fc870715a324b4455473186161b3407387310516445401c8ad10afa0f7c39e84f511bd4456073830b0d9a1cc414582891f16355495d911511be1c1c49688aca57722e439f83df09ea237431a87068e6311247c5830b0d9a039c27b84f311be4aec1ef40e1801603843984f9388423bca7c5c30b1c921f9c0a7852f1f26248436e8f8b276648bc060879d0b86298452e8975161a043c452801309be30fa9d9c6dd0a5e29dc66c8a73138a30ac56a8a9b164a0a942ac88190dee23e432a847b0c764ea63a48f6c9f1714bc0a787e711ee2ca459287fd138a29cc602818705460a949178817002602f40218f8a9f270c2c7c953878d3a0a227c9c6cd11c223744808f93111e22be9c388af0e454e1e4588b649f27392436688dd113a14bc612849f0ab228c45f987e70dca23da724c6cd251d2e1630c8f9296d3161c2c2909e957b3e1c22648078f2a2aba398cf790bf50c2e39880fd00ba2da407a80fb01d2039c40393b3157a4e1c1858e36957b01740a78abd0d8e2e14724852b18fa1fac570938f194630ac5bb85570ab211e49bf4e498d8e246c6448ba708423bcc5b1844d190621b41b9837905fe4ea472480b2970b053c9ee8d2f1b4a2b7c40c87d927dd2af60a7805d27b64fcc55e8d2f27e236943ee8b84957b2af49facb8f060234fa55ec14f1a7e4ddc5d3842106024ea4391808915794fce02e878d27e2108473453f1829e34bc61b8da5146e2b7c40c87e327c14fbe48d8c8911ba2e9c8ec53e18a222f349b7855b0a42149c49f84ab1a554f760a7852b18fa1fac5708ca318560c6418b8d490aad4ece3988b6901fa039c9d993dc900f1cc407e8b6901ce4f8440393dd991e25e466c86bb0c3201742fc85bb245e246c7c9522f8fce4f72403d3e101fa01743b68779100e48bc0a6852b27dd48be07e80fb100e01743c380e7084244b669f83011cd21c8a85fc4ad0ab534fe21083e0900f053c85f80fd00ba1e1c9f0873101ea03ec0748d3f0a3a14bc295880708422af61998abd225a105a69fc187186e28dc4bc8c8b01ea03a461f855904be13f428484a31a7e0a7255ec187186e28dc210833306f20dcc17f80b3007e2ddc55e8c3f0ab2128c9bf4abd8a3a14bc4038abca17f03f402e878727c21cc45b480fb099642fc0a7922f0a5649d2917c187186e28dc5e6922ea17f03f402e87870e62132c3bc876d27c22da407a80fb01d2039c85f93ef028e05344a284211e3a1c6c3c68723060246441cb83d6a17f14bc29593a9084242fc1bd53ef81fa061c61b8a3712f2322c3988b69187e2f342ac825f09fa14243638921053a240423d872319ae1e3438d53e18e6203f402e8b6901ea03ec074806d02fa4ecc3b687870ef2022403984cb128a2ddc38d878d27c21c8c180837706f60c54210852b1eee0fec60c8a31179a1b1c4908900a7c3132c02e93e106f210842958f77245e1ecc9f6cbcd27d72fdc40b522f8d8e24849178b64a7c3) (ReplayFast.packedGroup 6 0xb8627987e90a6e1b94170926c9caf0fec6ccc9ff1b4a0612279c0bf029a395c0668cd9245d0dae10e84f70fd214dc0a6836b030a25e46d28c8b18322b7c1fc83fb1032205c3b587850eee1ed43e48a0f0e36274c746800501923e4c195436b843a13dc13c87e90a6e053418580ed01fe0dac279881715c22b543fe89c512aa2fcc95683fb008a2ddc55a800713d2269c4c983f91b32110c27484e711e623dc14e865b03e136661c8879f11e623dc32d848703e22b42279c0ff06161f1436584f286d703b410e84f70fd214dc99b8a37186e30149568819102e01bc3b587770f6a2aba10ec36b1b3207940f187e9029a14dc10e8ae112aa0fec1fc8ad519b21ff427b8185017e4bbc822875926c136663f4814d0a6e0874570895507f227143fe836b09ee0a7427380c9029a0614956830b00de305269dc77b16fd100e0f38866843b1fa40a68537043a06144bc8c1907f60fe45f98c8b1b321b942014b61876e205a10ecd3b0fd214dc0a68b6112f230641fc821d07730ee440b421d84f20c2c365821c96c309e469d830b0d9636641b584f725de4ab4036808900de2d8407f821c96c3039c669861916c216dc5e785b90aea10e47e387229b3334ec3f48537029a36641fc89ff1b4a061407680eb1f15450e50793baa22b1fa440c5053837a47e2806ca0f158a1e2a69dc36b09ee09e43f4814d1032205c39387c50f661f1c69d86c9026240344bc8185255a01b4044806f0c32334c2fc80b91efd403627b87e90a6e05346458c1907f20fec3a6871b1b323a327c9c48505393a361fd83f9128a4f3402784e70539366629b814d0dca198a69dc7e9102e1f1c3d988190e4e13dc29b814d061606144bd897916d6322c60c83f907f61d345bf92c30cc62e6406486e3053a4f542428d9886d7053429b87e906d60c2c0c2897918320fe41fd81851b4a2b7c61b8a37077e156440c881709fa142423c874d0e4e1e54667471d915e23721b5c2790d7e09e416a8537029a0dac5f880e71d190dae29b82791a7613dc3f4836a86db202c38e91ee86d70b541b6836b1e271f1c28793eb1bb50db60ea81d705aa053451889790ab20614956849f01ce01b4115824d05110dae0a68c8b18320fe41fd837d06d6205c57087fd1856061495685590aae02fc022845108f213fc693436b829a1f14098828907ba0f7c117843b06d60a741b691609d1b2fc4143822f01a6089c24f8559146228dc6458c37053a05fc0f0806d044934ee13c8d3a9cf71b2c46e4d3b85aa1b2c49090530e19333640b929f0bd12be62428ad1847e0a72510c85911e523560968288911b21749e4487388f2121410944f78dca13da0e2c1c50d6209ba27bc7e9029a14dc43b897918320fec1fc8da515be2fcc645800308070a8c170c4e711ee206440b82e10f3e1c9c49f8943161a279445287c7072109e63f48537029a1b7413c84f705c20d6c439840310ee25e46d28c8b17e62b7c15288f91032195431d887f1ed921de0a6818500264ab2439c6dd0fd214dc0a6866307f227fc6d289c3030a02f473f4663817e032469d81848807053429b87e90dba13dc1ad82e108060c6400389451326198c1fc887310322b843fe89c525de4724152487386a61dec956871b1b4a1e54398cadf102d198e4ff8c191b4a2b549568353103113de13c86dd0fd214dc0a68ca307f627fc4fe89c3164a0a9447c86550c7621fc3a484891ed9100e36e87e90a6e0534170835b208a011402792ad07ff3334152435b890e12148a142e18e9a1d5c40c88f905372fcc56a42798dba1fa429b814d1ece40345f38aa515361ff44e2895517e6061473f82a507f623e400980bd00860d4c3a684872089087610e9321043a08bc279802f01f203b418580e71242244c297829b07fe1f843ed84f71ece09e42ef86a317e2100417089c1191630dc6028a31103615642ab849f0806061c036835b18e610847c98e8d089913de36e852f154a2a6c4e28c2b17e6191c15085590aae051c929847b08a22ddc5798a0b09be198a13cc30b043a09e42798913005e08bc49083ff0fb61f8429780f901da3d9c2ef86a3080227046458c37180a28c440d85590aae127c201818700da084411581d703aa0932201c451028e494c4a28a19144229fc38d851b0cd21dec22184bc88031b74297938487ff1b7429780f901da21dc1ff8f670bbe1a8c40b8ae115aa27146158bf30c8e0a842ac88f9028e195449e847d1a650ffe36e852f154a2a6c4e28c2b17e6191c2ac855711f2494c228847d09be34aa14dc7e91cfe27046458c05153621ca10ec4f3005e03e4076830b01ce0a2414584010806244c170852f03ae087c10e81d5042a1cc446f888d109215fc27b829b029a1fa443b83ff15be27fc51c8819102e0fe42ab87790f6a136c9e643ff9b4a270c7c48e7f156a13ac609429b81ce0cd41a3898707be0ffc14d433588423e4c1ee8379066a113243bc6dd11ee2c945938c0517f621ce40b85df1ecd1cc646a889d12261b74297802f112e216447a8b25164e29cc5fd8f670bae48ba2d7c14f26c1100e20080e706160a2c14484f312022374170821f115d100618580e705120a2c279802f12420b5464488dd11c22ce40058037130e0f7c73584210806100404384b5131a15f649091d889e70c2c07384f30afa16bc16a87311cf516be279830b01ce)) (q (ReplayFast.packedGroup 6 0x4af2a00c9c50ffa051c0c3804305494ffe03e8b76a7fb1f8440c53fb8f861ddc40d53f98a0e28329fbc4a5095e13ec9f9ca0b27e3199c9f7c67315010a6e14d88f6a7bb051c0378180a7b706140c4807b24a54f263c1808923dd4eee1e383c908b20be29c8c273271f2e241e64de38d16378a9c2c71b267f217c66b5321872627ac38d52c591564b12977c009001a04d296ac6ad0ded4b0e35e8d34a57b1dac40c52bb9036205c3bb8f76a53f1f6420b51f9815e0dea8f7d391031147663ed8b7e9cff03e403e81829b5f1d640298d129b331f9c40b4c419b4e205a5a7c5e50bce190c2b8493d8f0a31046c64133811604ca200c401127926568be8c12926b0b9c2b18934927b053c372852f01fe06144bc8c8b054608bc6d781e1186e28dc582900b0ab2143c365849f096a0b543898ea904560a243128d07026d1006372814f01fe10042978185160a402c2ac89790a0e1284645844525ae191c4d38003047d100636e80ff146228dc51c8c8b186e2fec0c292f50dee050492986a30d5626a411f840089e719242b841c98cc615440e0c4a11415009e10e805d029a14dc2798027011639fc49e81c10dca072249ecb071249198e2558550838313cc013808b043a01740a6818712f2336460c8c8b12fa14dc37287f91b5e3a5472286150546326c33185350b7a160c2738ba3072227944ca896b088a2ad40f881c105d603e449a41c98ff2022c07f818318c6315c4bd897912fa1ff42df85bd0b0e160c2c28e231702306466c8ba31b7614d489d81c90f021f3c7848b4314261a8441888c511c1072670f8cef0e3624d40e48cd68e3b350c424871c804f1b9401391d9127a13cc039807f043a017429b814d0ff2198c5bb8b4f13d2270461b8a7313fa061472283f901fe16f426d83908cc7053433180ed1b320fe28ecc93d004e14dc0a686e50ff247640c28979191630641518b4f01920fe28ecc7f90dca24f4279802700e601fc10e805d0a6e05340768b4f1382322c53989fd146218541fd85510b0a11e48224b4f89e601cc03f8c591352265c3fc86e5011214dc0a68daf054608fc22184e703e20fe42c18b4f13fd456e11f8443088242c249ec4f3004e01cc03f8537029a0c2c0c289791916306466c86e505460a941188b7713b21fe430a83fb0b0a12141954027829a24f40c389791916009c37281a0a06b15843e785e4804f053429b893d043a13cc0c389791916306437287f91b5e0a8c1fd8027090a13cc0a6818712f2336460c8c8b0a6e1b943fc8daf0c2a0fec02885850656160c81a515385e211848ad5135895a141c2a84e7f89e605340c38c37146e25e464585370dba39fc2ac8557054a19c433284dd08a211ec5064fe38e9a1d642d3493d843a0174279814d030e25e466c8c19191614dc37287f91b5e391430a82a319360fec2df85870b0a139c2428fe2804f0174185818112f2336430a85830b0e08c44bd81e5174a19e44ac8027127a2a0417a8a0aa1f72ddc4f45023974a3fce00a93e29f8f1ad43e888ce9e471ad413b4f1780f63daa63bc513079913ce37284f287d30c5c1f4913b07852b4658888a489e70534279830b030a25e464581a10a6e0a9461b8a3717e630644d883bf0ab2142423d87f919ae0fe447b8b110f3e2292279cc77043a13cc02e86dd0a6e05343fc8ad100fa4b5c4e08c8b186e29cc54d81851c8a175c37b4c77843a13cc02e86dd0a6e05343fc8c1b030a2c144bc8c371916336454f8e7f054a391437b86550d4613747644c1b80ba039c07f842f06721b8e1ee86f706fa306a279c21d0c4a13cc3718925043a1fe4372805d0a6e053463b806d0b6e160430a8a7714e61ff44e2895518562c940c282a3054a0fe41fd85590aae03b407f84e7090a010c228829698ef1fe43728537029a061c4c68979093e3c8a622cf1718491b8e10e862509e61fe4372805d0a6e05343718e450c2a16fc2c090af266e454c5188a3719162fcc61b8c45172e061a622c7f90dca087429b814d12462cd44c6807b0a6630c2371c7f90dca087402e8537029a29dc53987fd138a25546158b25030e061415283fb213240a407c80ed00864112279c7f90dca087429b8ad109e6189449286e295a305349568c9b12f2198c6458c1919b20a8c1528e9507f61854273831b0cc23fca371c08709ef1afc88944f38ff21b9429b814d1b1a12dc9a08a31131a322c60c8bf300e201f415182a507f209e406492d486d703fc28783be84f3217437188f8843b14dc0a687e904f20fe460c8ad513fe29d46d2821d09ee31f49179361102e4ab40c2877701821e4c9bd42e18eee1f0c409427986d6087413c814d05c22b443c187850c3242bc2c084f3255a25e466c936089e70874568878305c21e1427984f70fd214dc0a693e3008a010c1fd89ff138636ba568c4f306d613dc3f4814d15a20dfc622938f103224c4570896d0ffa0614185810e988b2b4426d84e708820b8427984f70fd214dc0a68c4518ee2b5463e4c778a6e322c60c82a30dc643ea622c14d18ee31149564c77a7c60114021913495a31fa429b814d19460b84279821d09ee1fa429b814d18ee011455a8007134e264c40c8ae115aa1ff44e28bf3030a0c2c568933f20453e4e45288f29f1719ec54042e1829a14dc3f4821d266e28c451b8c8b18322fcc60282e107f53a3614e81090425) (ReplayFast.packedGroup 6 0x28c451b8cd917e630149c08d0911ee2064a388653236a1dbc7b6546f81561f9ca33835b26a618743e4842328de06aaa38c7e728ce0d6c26584271e3a51c49a994650c3a51bea3782d2a8e31f9c6f08f6f28df1aaca2e546d85a6518c21388e328ca06cc3168126a8c71f9ca31943ea8d7160c8078c230f7e2a3c35c53818fce1b74353946d0c2618543c9946b201e08c43bc864727022062a36c7e70dba14bc0aa946b0c1a160c540859910322b8456a8c2b17e6155c2ac8d0908fa4dfaa35c7930b86296c332896aa8d31db45bf53538fce519c1ad86dd28d2109c47181b5035e0b4c09f8b9d28ba1aac9d986a126a551a63f3946706b61b74a3188190ede1c9c3c391fd0b0251a45188a3919b22fec3068f670b76175435085f8a8d302ac29794690e36514c1698dd3173a06b2a34c78d0f6a48845c384231ca5518e3f386dd0a5e2b8456a8adf18562fcc5fd85570ab2342447b8f6708a21284a3154678dba14bc3f3881715c22b5456f8c2b17e62fec2ab85591a1223dc7b3845108fa518e32984df28c5519621393a991c606aa536c37b06f20bfc1808333001e1c8c08a8e6886b71fa49d4946521ee4ea41ad87e90dba517435086ad0d5640140af8129276629b2a2fc42d035d517636e852f28b90d6e3f486dd0a5e51941ad945d9ece2f9c6328aa51536517c3938c2b17e611ec2ab88f911ee13f4284945c86b71fa4a3286dd0a5e1a9c355861d02be4ecc30a941f0c2616142c38a7f0f26275c7b28ca306b60caaa32c6dd0a5e205c5708ad515be30ac5f98bfb0aae156447c8f670ca611f43538d5aa75343dc47184cb0fd21b7429782d3045607849d4881715c22b5456f89c518562fcc5fd82a10aae156447c8f6709ba1144329847d28c718ec50653a98fd21b74297945f1ece18eca3089c11916270c6028a31164e20642ac88f90ca611f49d4546182be0a92a2fc6dd0a5e2a9454f8a9b138a30ac6028bf30542155c2ac881911f223dc27584510e4e11f4a2ec7490f22333aa2dc92b06d9516621681b486db132c4ed822b184a126c1b65453a20e156412e84fd28a5515e24481f0a8a30c6c18b8866a89f13fc2859452a89b1e3439150f78fd214bca26944f21ee512e40b881926de1ecca25544f8fd21b742979451102e2064a278aa516523d9ca2ac8bf11ed51463f48ae115aa30aca278bf3220e2f9c46188f6a89b1fa436e852f289a51445708ad518562fcc883855911ee114426f94538942335aa28c7e90dba14bc40b88190ede513c5528b291ece23e447b863b0ca61e448da8f6ca89f255461591070ab21144250835119ae136c1fa544d8fd21b7429790f7102e2064a1f876f0e4e1c6c3da87930f22187447b91fd164a1604539860ca1ef2a343f486dd15aa2b7c5f98bfb1ece43dc47c863b0ca61a22a25c76f0e3543dea21863b21ed51260ac83191945511e6608d96a88b1874a21c78717cd4e1e9c388dca22f445c47b51b58886218c8da4f358f420e042e1486fa5aa2a7c6028d988f53271479a449d893a107420a886f0f522022a20c7c70f8a04a41ee543f8f0e2062a1ec15f0c2550e65f181151ca14e0e3368a80a5bb0f3476d85e8a1ab075c853934e9f770c5c18d8fba97fb143c3548bfc957b226c55e464b820e192c13b89b516d6299c4f88c05146617a42f383cd0792205c40d85570ab61ce43d0845309c21d1c2938cce8c974354083864b14d62e044dc89f515ae14041e683c9102e206c22f879b0e5a1d1c667464b820e17a42f3864b00464b742ab855b0a42115466b9141096a41341e68e2315ae205c40d87990e561d1c38d52dd946628d451b8b6b1c46277c6028501079a0f2440d904d0f420d341ac876f06ae4bb286ac107087e149c2ab8a33146228dc5b58e231702322c6028273079a17a42f388170462008432586030c0e3dac0f48c5aa09b008c22f873920993f266158a6a8f57200c1f4c4291d15072629592dd0d56041c36d815f1e5608cc1f481c91f921aac08383e9287a1b6c0af8f2b046208cc3d5831922760c6c86a938287d31eac18c831b287a1aac08386db02be3cac11882330c6e190413b89af136a33644f894371b1e0fa43e786150ce2344a3d5d43d0d56041c36d815f1e5608cc3d594390c8209dc4d789b516d630644f88a3307f6198c3fb8d2b1b1e1f3c49f543d8d56041c36d815f1e5608cc18b94330f5628cc5188b6b191609dc152864128714b760af86db0d564b72a1dca9b0ded50e60af81070d560a440e483fb0fee4e0c17490d58f9e43541e65383927e4e0a0e4cc191462195454081c88f570e0ca1b87ab07e550de2de87f10c2550d6292855108f20feaa19c4a1286314942a8542f8b1e018c03382c4a85b09dc13982411816269c0e3896aa85728cc2ad849f1a8543564f98e23136e2fec519855721aa156aa14c91311b1509e7b28d2aa84b128c6955423872e04741eb542185ae1884690541f8fd6160c3698614a83b0d841fa82e7061136563f58d94a1ff244c87f4377979e350c61285b71cea21b4435837700d20d12a0dc6ed1fa5454e2299152a833301440c5417895e0c22a0ac68f142d504e5fb8818a8232064a07cbf70ab1503616182c103ee502e129844ca81308b411581d920dd415667082c3058207dc82a5407894a44c2a02d01701ee316280bc1850312010480b54038fc2))) (q (q (ReplayFast.packedGroup 6 0x1e1c40c8ae112aa3a5456b8beb17021ad43e285111dd2233c08188a1264d07666f182cd20de00440ec86eb089a135c95193278a5a1e1c3f4881915ae2b845c08beb12aa30ac74a852d0f0e144435a87c518d6154c4698ee9107e12840788d269ae741bc3c381f51df64a5c3f481f7059a15040d68511027e2ffc15b927b1032328c00881d90e162b5c5708317063235cc22686a117022fac4aa87c518d6135c1fc88d31dd220fc69580bf18b1378e31390e700723ec239ec1f720de1c8c4058c25124a248428888971062213439e81df001635cc35a87c511a62c646028bd30c4e4c9a6b9c621232531ae28887e90a5a1ad43e28bd315ae2b845f58955185646144678553114212842558d2b1e1a279c65186e387ea03141c845c783320b3450d906f12361bb438687110d421af435d862b0c4e1f14236c51117a62b5c5f594b511a506661668a1b03322ffc2368d7303ea07dc007844d049e345450d82cd03322ffc2368d7303ea003c08a81ab252e10c43f581f7089a093c1cd80e509ae41bc2968c6b0b8d11b6166822d298e111c224819917fe0b34238846d28120454a4182511bc60b02236c46d298e06645ff82cd143641bc3719408a9931f9c3c387c510211b8e08a8b59035a06ac21885110dc5531e0cc8bff059a286c837822d281211b408a8b59035a06ac377825108620b043f5851d11362f3451b8c05287e205c3e2861ca907152c94b54438a960b02938c7eb2886346c369815d02ae49c268dc7eb287e2b8456f895518562fec2b785570ab6186c68d46e38fd614b42ab9285146e1aaca41419982424a5c1668a1b033210c437183e1061a372a371c431035604fc02e86ab0a5a1b643fc86e2a35b017435591ad123d0f8e2969284833304841668199045a00dc1f041999436048494b906f00160b34116822b281206dc01c81f7089a135c1f181990a5a1fa4635861d1f6131ae36c86ab250a2f9c37b8c650a121dbc3bd8a9f094234ac6028c6b127d066612982cd1a2a06647d85105847222c45b58a330ab650cc88243e389ae19943388639150208e41f186ad0a2222c44da8c0526de3ddca1f48b184ee09c405e824087c7094c458945d15c230aca6286ef07c6429c27c43e3922622c4276839d258a2f943ae83e2a98b14b4a2954c3953e52fe602945d8fd650fa50dcdd3024a0b4ca5f945d143652be8f3822d0456075c13f81f503ee003c226868d07360392a2ec2d3177a4a64126c22d03ae093250dd4af0846049416994bf035a10c450d906e99d733ac66b4a1b8a560b4c3f5815f0db61ea4a2e8a1b0512184c30a822f0f264d4c93685d51382520ea41861ca97f52bc211843105a6049409f8bff0a561faca5f94c18db64e043d4c81715c21ea411554bf97fe0b4c5de805f02f2036494c54bda7d6155aa57c2d3024a06aca57805f045552be6e982d3024a06ac00780db256941be21688e309960de41bd82ff20de049416981ab00c239b4007506f885a238c265837b05fa0bfca5782cd17fe06ac6b9811520dd52ee49294b98c563262a57c8e3099610b41bc837b05fe0bf40ef822900ca52baa5bc5590aae114423c84fd18a152d64188d42a96714ac0af87eb0db60fec4ff8c1913862fec518926d0dee098c2ab54b187360f72a57c49703fd5246a4882d8a95b0bf443854ab92420b6444a822d1096077aa54c27704e6032c5d254a78eaa197c5504d658f8235926cdc81915aa2fcc6cd88f6a94b1b749e2c7e9278a45225c4cf3f1712140279cc6c51e71528e3e486ab0a1a192aa50c513037609da63bc2e518ed527e33e867f06b5527642590fea9371f7c3d98812a9331f843ed8aa09cd739ac1eb5495914e232a622d04507e51c3e48b86c70e1d1c063688701188951a63bc94688ecf1d9c1ba4f639f3e28dc60286651ec619c4a4a54979ec61a9ca4aca7f15023d9440c881b0f863ddaa49cf6514fd52461ad82cca8bf04a4a2f548f8f8e143c5fc8812a91b014c02683faa91714b45e6507387f60fe418d9072a9130cb4a43c9470e354e9e1b183650636117c01093a6a90b2fdc4095483980a50faa40cf65103151fe2138374a8fb14ac5e64cc18f8e3302a3dc79f114d51e63bd876f15413b4e3b78ed2a8ef0c645b9547585ce04049c79030a8e71a94a38c8d31192137c4534907920e2dbaa37ca991c3d51b65d69083092e0dc2a27c559289e155aa35c91311b2225445684c2a8c751ac36d9462a8d72f8c169946b17c6044c055835b05a61f1c3e490ff01c20a22a35c11324e6037c1ee546381562f8c47186a128861fac5978e62a8bb2cbc09282d3270206ac21684230d4214ac63286f7154a25540af87eb07f60d445f353819ba604fc36d82d306b62e7429587eb1436184c30a85bb0f264d4c35085d5024e17e42fd861d28d61a947bc90fea6a71b6c6328be70dee1c9c3a58aa516fe27144cc82a508f6014433081f0943714ac53b8cd9138a25546158a9b05460fe42ab86f7045e0edc350927290f33c747b7435ba8ce1b7429787e710f24d4c1ad945d0d561874a31938114ee33645398c2b15362c942ab855926e23424228847d143612f21adc87926a60d6ca37861d28e251b2a37c87926a60d6c316946f28e3374c5ce4879a8ce21e409387c9024921e61ad946710f22e743f386dd0a5e517435386ad0d5604a428687b70aae) (ReplayFast.packedGroup 6 0x2ffc6c341998736045421183dc832f066424f84c3112201742188eb7032e0b347a486ab04321b64613853b29a9309e2968c648433065c44892a510463adc218805d0332130c83789191a4643f47a484d7093e1aa46138bff0022086436985110ab628cc51c8beb17f6186c58786710c7244147fb928191a623343dc88a6984f0b340d581251df614440fa855b20a228e43688c269a4714fc2188803072a348a7a4c2cd024a09149404219893e1bdc5528c2b0ab6144409282189dcb105c8b6886b0685065e0cc84c311223adc837828d032e1b6c02e849f1dca14bca688c650d421aac46e81251e913b960cc84c3112210c475b906f051a1b6c02e849f21fa1aa47728826a9a3017435494d09dcb2d9c63241979d6e224436d92a500ba10c40cc84c305a6065c3558ee529a143f645690fd11b13b9628e8b670a563b92a68c49f18c9533e2978c64a54b224475b843120de05dc1468c989d6f224416c92a49bc70a3449248918332378c44882d920de130ca6794d1025218846db81ad1d6e457616c86211eaa14b43f3849f0a22154c5188a3719163014a1f915ca9a306646f188910986127ca6c851129a21f9c7218ae11856154c4d8851d0a5a535aa6cd4cf0332224416c84c3024a3adaa67c8910d7e06646f1889120de130ca6894cf1b6e189c31094c915c230ac4d8853b29ad533ea6887e70332378c288889105b241bc24f852d0aa628c451b8c8b180a533c721943f025206b48aec2d909923e3c3728fd703fe077c8ae54d18332378c288849f29a228ee51d8ae0a9af0b6421194d584a64a1aa68cde311220b6483794d11b6e189c31094d38f8a2f4a6dbc42305b23ff46db81b2a9a31faca678e431a41533ea1f86269bc7224416c94cf2545371e6f194110fd6371aa67c19911220b64837849f1666189c3c386eb0dd2532e29794838fce5042473d40f103522460cc84c3093e239c4488129024a048477d86ab2906532c5ff81f520a21b44632851d04a6361aa65c4c306b64e06456849f2701520e261849f059a52444569381a90622b4489851d0a5648541ca869709f122460cc84c311ce127c9c092971122532c456853f0dde485690a8be4a99714b43f4855914622fcca6794cb11b9224624f8913112214b43f4855914622fcca6788df29971a84a6554cf913a1b6447b54cd8a5a532e36c8c64a703130c24f9380a907156451c8bfb122623743508eeea7030d6c36d8913115a378c66dccdb18c9378e2958dc788463bca633c7b51ec1239e4738dc71bc6532c6334dc78332130c169812515c22b7c6158bfb0432108c94b81ab0db6371c5ce421985a6127c986824505060a2410c81d517fe1a2c828530d8a561562633c8e705a604940cc906f0986135c24f936f1bc6206c40b87870ede1c6c9c086a9024a1fac98692970a161b6c6338cd6a61b1fac9869296a70318743f584230369378e0cc84c311ce049483787c51bc620643f58423072a51026f1c2d30f0e18745e781ad2702439a473c19920de130c26b849f0d5a14442ad8a33146e28e45f58c0517f64b540ec94b511ce1f1409492970fd650fc30e8bcf21cd239e0ec936f1036205c467876f11ce286e45386cf927e2c320ecc7b31f4e205a0ccd06f143606640ec86cf06b6378c48994b51436066436781d920de0d6c6f189130f66520ca65c7dd102d520e3d985110d5a520aa63c7b30a221ab440d948395ae2b8456f8beb18562fec46988cf179a156c96a863f1146149c25586d71419378e0ec86cf14360664837835b1bc652d46128d4310d6520a9f0c6ad0db64b545f38aa5153e1f8c6158c0527c152d636d92d5154a2a7c6158c0527c252ae3b79460a90720c428886ad0f1a1ecc39188d30e7e2c7458d89b918562fec5e6947d08460f840738273052a4b52a30c7e31031378e0cc86cf03b20d6c7008849184a21ac6d6c7230de322ac6128abd073a39c434686910f62241427c46cf83b2066436d81d90332286c050c43120de0a3402e86ab0dee2a7c5398aa5185625544e288270fb22d9c12e80a11006372c936815f0e4a08cca1b8f0d07f50286837828d0862209c5b380a10fb2017435586f715362fcc54f8a73154a30ac4e28a9d16d61bc447b88f9113a216444a83470d9e49b4a62815f136208cc588943711491b3e02e86ab08622cac5b68b591092172c367851107c21a7c0738f2e9ae7200c400880a83ff14aca3041d985b24a9416c822d036e2ef40f081991436076459981ff1236171e374871083ff144429789b1146628c45b58c8b03fe039c791812883ff06b409f8dac83b341bc0cc8bbd03c2286c31386210f0e07fc29787e70dca076440c87190b7a2b8456a8c2b19b22fcc2ac94530c1a23e42508af70b06219a0ffd06f1436066416c822d177a189c3c38621036e246c2e385110d6a1f1440d8ad715c22dac5f58c2b04ee09c446985570ab6040c4188527095622546c0886d007e07fa2e3c2d90dd24a8a238c8572545076629787e70dca20645708ad5138a30ac5f982a1179a514c47b823315a106661668199177a08b40fa81f71df6171c39e81d90e3e1c844058897184a11c442b89208e7b10c431581b483b30664166822d177a07d477d8de314364a5c2e3873d0e8a07dc83787e90f0e35cc31081d90a5a206456a8bf3264e52ac95188590da223e2993c52d0fd2)) (q (ReplayFast.packedGroup 6 0x69c8d68243268a2dc40eb83dd0736113424a8e81112d069e0d383dd0736113424a8e811129069e22484470a96372c413884d120a22520d2c091086250e40cb409184960a3c0cb8193032a06a4055906f0f0e2f8c036809107de1b6ca31881b15c22b7c332867113c225546158bfb034a1bdc82f8a81289e1474293852b0a421054505831509560d8a048c193032e02ac125862d08da0a3c0d3906f0f0e24ac92f80910a3a151c5e68d2397ee31f2048c5110d5a06540d480ab0f0e2f8c635881915c230ac5e6855b094212ac0484c6b8fb21fac32dc39708350246055862d032a069c0d4878717c604540488819288a2b7c3688bfb0cb6186c06f8a0b0a3e2efa448c37d07ad11b60cb80ab20de1e1c5f1846d072e31f45708955034a41bc0cb80ab0f0e0a3c1258be3032611b41cb8c7d15be2fec5708c2b01be0e6c0ca81a7022a196c368862d25aa065c0c98195034e06645f18115268a497c6c38c25092a152a32dc2bd05824d1428e8bcc851f0a3c236c197032606a44488be2851f092c0cb8193035241bc0ca81a701561e1c5f18115013a0e5c1cd80df051e244c87b87e910322b8456f8c2b17f6196c2a584471d0211b232dcbe3022a02ac36c8d87268a53149b8446d8496065c0c9819920de2f8c1cb828f122643dc06f839b032a069c22681f71b0e125444b428f832e2f8c06f839b072e41bc0c98199049606540d3828f089a11b444a886d092a126c87b8d8688db065c5f1839b073e06644248b650e450a3e0cc8a108497065c0c981a7035206645f181150496196c147892107ba0e6c2368a119096350a236c44d03ee3aaa147c1970496196c0c98621032a069c0d480ab20de1e1c0488be300da1ad43e2828f12361bfc28887e729922b5c5708ad515b22fac6158bf314aa233c4699185114211b41cb8bbf0a3a33842a9844f0942335c5758a110e2a1614422855f0b4d2846670844f114214742a984a119ae2bdc6958a11127e219c2b085830b4d2efe161841b082a07dc71e4a1191421474670855311f2113c25086df1a562a4441e893e88db1e1c6358715264d0a3e0c986210f8a065c0cc824b0cb61ad4837846d0155092e0c98621032e06540d381a9015641bc3c3819917c60454048809d0496284448d828f0a221ad43e28bd315ae2b845f589551856234c0d28bcd28fa20c428e8895083610544368e3c851f246c612891b10da1af41478c8903bd284629787e70dca20645708ad512aa30ac5f981a5179a155c47c8921177e21641a388948497092c94c421b8da21c34372891a834b0df41cb87eb0a56057c1fc4193832e2f8c0d2824b032e2f8c08a906f034a0b4c110821b0cb614ac0558a11032639b2508d3290da21fac0af943f15c22b544aa8cd907f2184c1be92948cb70b4c5f18115013a2ffc12193452499086e0cb80ab20de06941698be3022a08843f5943f15aa2fcc570895513c2086c121809d17fe1e1c03686650ce20a0c0eb82171b12361c8538d090cb60c5c706465b86c20fd42d8c2e306fa0f7a2b2c6f705df1a847a3421ba0de0694169819717c6045411080ab0f0e01b429585b10fd61b6ca1f944917ce2b8431d8665138a34cc0ff41a5832e02ac837878717c6086c16c82cd032252440d282ef072e0fbc4898e011092212c5c78ba708350bbe10d82d9059a065c055906f0f0e0bbc1f7d4c727c10bbe83781970156086c16c82cd17c6524408a809d122638047bc825d0db61e1c3f58be684bb1aac81b421b832e02ac837878717c604540368221043615940c98a111d6e0bbc1f7865b1a4616c49bf87eb287e2b8456f8c2b17f6199412e8cd71a373dcc30d465b8a5a244c700884b089a07dc1288d8887df3adc3c380b90a221ab469186650a4a1fac9388d1b287e0fbc56b8ae116d62784a16801d06c10bbe837819700da02ac5f181150442284475b80b90a821fac5998511287e14b45708ad512aa30ac5f98553094212ac66b8d2b1416298457b89e705de196c44f83910b860fd418d93268cb723dc479865b28a218141fd4eb789fa147c6914b3392361bb43884abd92262af2508c19717c6045411080ab20de1e1c036852b0b622ccc50884fd1a47155ca5f8a36966714ac3c384ab0fd650422d8c4a1062e16c42ac4a11832e2f8c08a8221015641bc05c8d2b13ce14ac3f5815f287e2b8456a8955185633641fc947d07221e8430986d10dca1b6c48987108acb045473681b08437065c5f1839b09ae045411080ab20de086c25084ab19ae15941ee819329864dc450886d7219528463688449049e0b0436c90a68acb41bc10d84a109ae12ac5058d2b19ae065c5f18115044202ac04e806d1666371c5708c2b28fa1fac5ff8dc715c230aca3e824f0736045405c80e50b760bbc29f8d2285df371c56c8a5515aa3364570895515ae2fac28887870a5a3a5462c82ef142218342d386df0aca18e2508c5850b061c6c9ea918485df29543c385670f7e0bbc2d38a110b0618fc31c4dc78f0e526c9b7943f0fca24fa10dc19717c6045411080ab20de01b410d4d238dda0b02110c4231e3d086e1cd821b261a156c2ac85110a3a14b4908421b8f0e28d44ef836505c60f7a0ccc1970442348c218906f01562f8c10d84c30332064c08a8787093e1fac6e3943f049e2b846c493169a47065c5f184c30736224608a83dc8433) (q (ReplayFast.packedGroup 6 0x4da531ccd914c54c062df8b72a48b03f43e292449b4f0e6c0b948079a5e369ca1f43538d5a4b545f38d01154a2a7c3b7877b00e201f41a987fd12aa30140c283f7102e03a440352f98f8a511a778ce651de11f4634582888f8f1f443e3805ca5cf015c0b952d78dd635f287dd0fb07253e6e3c28f9a950b1a146118a84a0a714048298276a53f0c5494f52d18d3a0a1a962c5e3078217821d9c3b1076617a2952c37f0a3e0fe294ac1f50d8a37847a3528b86361dcc1b152818f7a16f42f34481931e335c76384a70902084a93fc05d01fe37ea79cc8491e7149c667786e11501144e28984ab0ab638a463b525f885618a28e7c42b10561b6440140298052473c21894b8a39f11c433f8029192b10c431446898862208c7804029992a11c43448029095a14247ef855a992b11c4344805d01fa2e5c25685091af11a263448471192a2e5c01484ad1a9932560148471095a3f7c986468988e200a42568689239e3f7c2ac851d0a5a4bac9b58c949fbf28dc61b805d0cea19a40a88dfb1fbe061a8e7c471095a00a402e850b0ab628dc61b86750cd2353c6fd8fdf80f601bc765c0ed16e51a2623884ad00522e5c1658d4f0a163f7a238c029012211c42558689239e0b546f982d51a9a022c3128ecaa39f00a423884ab0122017407e8509218b156c750ca37186e37ea344c02908e212ac34493750ab2142c284851d0a5a4baca358849192b30748824689812211c4344802900ba28dc61b92f50116061c2d990c48d13024401481511d4228dc3448c949d4300a423884ab26ea156428585090a3a14b4975936b184a307475084c28d130244238807100fa00a40a884ab088201745198a31146e28e460c8cd9186e2fec0c280ed156a27943449437239e1bdc29692e6a39f01749c4834b06a6319435086a90bbe17746d988e110621cea344c05d012200a42388151030a03f490884ab239e113c36886d90da6429c53f86a30d124bac9b58c1d121d473e02e814d0a564c345188a37191630dc97a86db25ad2a26424936b11fa50a2344c4ab0882142c2ad8a33146e28e45f58c3717f6484437b8b0d15121b4c344863f250141ae35f93569fbf1b2c90c4df38d7e48626f8c7f91a111d760fa8e6488e310bc4138b3b089e00a4627842f0122009c265805d184a350c3ae8df106024b241bc80af0c5e0b3c37584709be30dcc1bd84991be1313e265840d885e0c366e583011be60dca014c425081a497c18688271ea618ac312842516560c047ef802916c60e541ec402996560c042128cc306f60dcc1008029189d3f7e2128f530c562cac1808fdf10061b943ec814f09962d9c6618c2501ce21648e78180861b103492f8f530c56109490b8b2b06020c347efc06d172e3f7a186d25f089e485c5958301081a109418686eb0996415416783732322332c4cecc8308990c3620684ad24be3d4c315844f19c21894212843f00ba2cac375830d0a1206ec938899d0826103c72f499d86021d0c02e8f530c5603f4670842520d649fc4ce8b6b033209da93fc21303c20b1434e88d8a0d703f467086b507c209dc01a89b3026a267c069906b042549c607e88490d6a09dc4d989b5133e30dc33c8213030219b40248d38861b0c34846c2cb2119497e206805d01423d4c312808b242e2cac401925f24e249fc2859342861b103c0b7816d1cca003c18683d6a4ff017404592710956113c6bc855b01f203b451b8c371a1e061c62c813f24fe4a1e3758fc6a4ff19e49ce5271895614246bd525f8116496e255898ca49b2fd49ba440d884a209c5958cd5084a017441388030db2365c5528c2b0a164dd421280a100ba3d4c90b8b2b060218bc92691f9081a0f62926c40b07b147e62128e5f06ea0e5c2e64e2d899647e212dc50b089e14745d38ce10dba365c54e8aa517d630ac9308554827b0f5c1ca8e2c8273042412d400b8272002c09e4f0f8a223c3a8e8d1d10d8d0676283819c8e0b0024382457d909615f28dcc6df237137661638dd883530b1c0d4523385aa0a0a90bc425104d038606980e0a42339fc92d5205859a4a2a8f9c2cd250d46b602b8acca33b0b1c9a2512fa35a249249ac0851269441648992c4a1fb14ac9a050f78c32240a875c2cf242d087e10f9232a0df0f448605055801a4672820c91921d52c563bb8b14a06f10cca5d4fc7858e41527dac5191f8d3ea607f92f899c703f467141c5820607127bcc50f26013d26362927e9d6f0b2492f4eab810e481270ec67d1c39124e24584929b0b1e146c24e81859e49323f7c6d90fdd39de0a8912e9c1b18648c04df58a1e39da6b0c50f1aad300e33e8fb4920b1aec5d0484d861636f2236cc3b23e500be017805c87d718841f543ef8c4e37d20d3c4271f51069630e90408333358402e4037806e4b420cbc50b180502867a9862b012219fc4114091a0de065c5f18199012206946f181a71ea618ac36d80a11eb1069e04884312972065c0488431034a069c36d815f0a5602ac02e88270fb20fbc1be83f913fe306453a89c317f628c4309926d0cca1bdc2ab84dd0c763b221f7c09108624ad20d3c091034a1b6c0cc80a0834b065c048805d086206645f18115013a41bc166817717fe18ac0d281a703521aac8d683ef03ee0f741cd839f089a30946a1884b109a144439183e310d50fbe1288d868353090c9a28d86834f) (ReplayFast.packedGroup 6 0x185406385c2aa9f03042e1554d8fc61f745bf4d3b8ede34eaa98c1af1ca633e20c8c61d173a06445e753a58dba1aa47b392db25f234045528a9f0fc21f6c9d2541b8f7e1ecc55053cf9642205a9d2c1410ffa301497a936f155d3a4602d8e90a59f4b3c1bc512f95c21ff40c4818701ee4432237c46f0e7e215a881c5b318b201bc0c3503b8312061403d85b29cff1b047384d538db2365a57fc4b114b30d94a98836294af05145d14a518a2235ea45dc7f319e21dc42c28a8112d62c3c52d85c30bae173c6af85a714b2294452b87fd13c22fcc53e8aff1176419c6a98dc58296060a6a9ca8113b24c0419484b71cfe0d94445860505d6354c6d088f09177110c29484a511e6222c45d946a9abf01cc03f9300944301cc81d490ba02e34aa206c92524310dae20687c700ba03fc2878151030a25ec4bc8c3716d6388c5c08c19146e1eec1e68ec506d61ad413b84f51ace117c010943505f21fdc9d2436b881a01740a8890b0d421aa4165836b0a3a14b4376908d2206479a485c40d0a1e017407f8151077e017420687c701fe05440c2897b170217a42af8d670a1e30dc51b8e231d8a0f2454f897919b22fac296852507da24646af890b0c36156c9308a0a921741ac33686e689eb1ad413b904d0bd110360a8805d085e2884288912f01fa1ad40c2897b186e2dac5c08a3704ee09cca458c990c5e313c0dd840d093e131c5b1855109ae149427a888f1b960c043a1855d181616fc2f144f5a14e10bca0d890b183a13d49034a2194420b1c2658dc524673994830c1f5012e08aa510ca21085e0544044818712f225f460c899f0cfe249483087f90a5a331c1fd849f062a0dcc17e830110ae3512830c2cb011210bc37690611b9e48cc1b9837b00b63992830c49f098e2d8c85382451afa0b040f0805f12ba41841094a2181ce37140a88089030e30dc33f8925146e25e45f980290cf219b49e787f90a5a156424f84a3184a2a4451053cf924a4c8e16586ed166d48ce2178dcf06e60dec02d80b300564c8a6e7c42f0602372a6e2c42f02a201742658dc5067218bc71987f90a5a453c36c806d1b2e0de455283151b9d371626582c7085e24946a18c2520d60db45e180970486551c91983731b8a4f3aaa5ca4313d155263c2881aa7c304140798b768a2b11041728515119e4f841e2554789321d941a25545815a0c041bd55438ede1dec38d554187f613841fb445b8cd219d43f584b512d229fc540845b148e54fc03a808115c22b549808c5912aa30ac66c81570ab2156c308856f0a3e1624505831b0ede11641af445b896a19a433a8a7f150254fc57089a1185615642ad85250a3e282c22d845904260d74027930d1a7154fe40b881918ce1f043b7893eaa7b184c306875502ba1622a9dcfd119f154e65398c050c26205c2dd8b2f0bf129d653a8adeaa6f21247515535824e18740da553381b2036c14183d705fa077279dc6c90bf12df62988b7c896312c479d553185d23c32a97c11f1fae06b27aac6bf1ea954b65f58b811c4614643e386b5020e0f242f392811f6a0334274952b914e5446a888392aa53297c587552785ce0d7a49dc6e1127554963ce8aa0aa4751241fb552191a6233c41b8833127e34ac11984e50545547e54f8a730c29547630a86130b0e160c49b81030cee4c0278fcf1f1b6e04545f1551b80a60caaa24c0cd07212c563df8a498eee20422b3c15f0a6e1f9c37287852892328c63e831b062e2b8456a895519b22fcc1fc86150c2614cc13c88f70f3a03341c889e51492111455a89430b120bac2b38b14aa33204456b8beb0cd6368a584c5610ff515b63c288a516162ad44a1896b107215b45845517927e545658688a4aa270e44a88c9eb1621543e30e8f20aa1b216c42f8a0b149a2d0c2c44847911619cc42347978f2e23e2603c6ab0f92301aa85cb8f22095406a808eeeaa130e0c3ef83f888e7388c5b58277079a06dc1718472aa0f06140c4807d24a55416119826caa07051c0a08b76aa032a943fe884ca9ff335c8b854fd8ede4ff2a7dc8190fb20f748b68e64a9f3199c31d8c2992d630a29dad3b51b311ade20e80db082d191646588cf0c8a1ada83ec2e720f953de3f38c41109953d63649112a9e71f248f754f18f0e1f9c7c854ef8e221c3431886c6a9db1af446e54eba9ce205aa74d40902da094467254e79aea2b82a04d409045553965bb9468a9c72514a70c66b0c714dce4a29372900f1fac0a88806a9bf05b41cb8414a9bb3cb417c512781d2449a321c643106a234aa6dc85d152153663758ebea9af091c776405780ae5312a5dc1f52975015e02b82471b0d3dc67328f46856307d41588f70a9ab2c444534f4596d62e045f582770bd23fac46984631e8953460c294c7a5ea16caa62c22d0456075c0fb844c96272c4c4bd54c3848209d2a5fc1d7267552ee35f8f468beb18840d68bff0d762eb437580391afa1a6c2fa54b99ede07d40b382baa923238c1bd8037175951ae3ce88a4a81307dca04844ca8c71e143c180aea46b091c0eb9234a88f1aec70654398d421ad4a1c54458d7650e6310870aa7c30e0c453403d87920f14073803ca68b199c8b8486f8db221ba9a1c1d522514d063ec93c2a6531a3c27c4a6394c6183a934d26911a54c9e7868362826f075409b869501aa13e298bc2c10d8a0a1c14481d501a2))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc51c8b6b186e2fecace8189041a09da240d559096a021c240851114a24ce48b28a33146e28e45f58c0517f607649b7959c8903556408884812b424dbcad5933922ca28cc51c8beb17f60764ace55aba6de338444e88c1102e1f74ab390ef236311d422683952361568604384b515c21ff44d089e1185634340c38189267202ec66984ff0a16487c00d95a110e6282a240c087022219fc33a86692b5a56ac24090e3a1c62b82ad6ca6b17021ff454e8ad7030e1bdc3058e428903142c27f87c5010e12d4088867f0cea19a4ad58ae10ffa26846158d0d0ab23b2c2408638ab571f14721936f29561f745039525147e4c0aaacc67f0cea19a434095ab2b5a04a4aac8124ab5b05ac21195ad2b5f394467c55ad835606bc164861d2ab3144499c8a33146e2e046029558ab5705ac2118ce1015a449481295a9ab120f72ad3c2ff0602003c39187a701c956261ca840b16c60de29e3c0e71df600fc7f350bb974e32b2812cefb145e0cc41e984149b8319fc0568e2f1b8206bc77b81251df628bc16e83312175370633f80ad173a048417f840928fd31fe056861d203a517a088c67f0cea19a43408dc102221efcaad86f7243e18e436c86db15d231fc812850f119e2c7458c89f5185630142ad8557103612b4251872d19ae13841e250258c721efcac49025094608448778187119e182c9e350259a1a18e43df8725204a569c40b87eb0c160614073959b2b1e02e47a555a795ae2b845f58c2b119e1564877851d0a4a1084ad2cb8f2b4741649b150258f7e1c5c38a877b26de021c57091ef030e278405d9024ab133e3c25a936f17ee564a7c7c61d015a3e3ca2f555b8f7e5622088c6750cd2556c3d981111541564e2ad85590a2243bc29285271585506e6868189030a01ec982c14516ed2b0e30e842305923c02088c6810cd219d4aad8ac302221f1c6e0867f0fc6564c40c8be715c21b6c4f08c2b243e18e44e68ae9283612d499c944f0a1643bc23f9304ab271f8c34086690cea556c56181110f661f1c6e0867f0ede1d2cac986db243e18e4574941b146628dc5b58beb186e5664288827703762f5aaccc1312b320614ad1541bab4a128ca0d855b0ab21444292816f1ccd569687785570ab612b4108820f19ae2f5c2718b1d0ffa26e40c482752b4718741648efeab2719d433486f7153e29cc30a860d018e3042a0dc4a30ab6156428885250a4e04c4ac950ef89fe142c66b4ac38fce1b64a0d8be70dee1d248778a9a8223556c3d987c71b8219d4334959d154a2a7c54d87fd138a27846158a73180a2fcc0888ac30fce1b64a0d88190e9223c2088c4b52672156428884ff0a16559c4ba8cd708fe5684ac781110176480aad0c013003a0d72ab3c71b0fc6512a561c0e70cfe567c36d8ac30fc620643a58615027e053c30e842d2acd2b0e36d867f0d02039c503871b15861e2c40c87d90fd610849bb8ba7195a04fc1038d010c3a02b40c881b4840f081c009829f017a563aacfc67f0cea19a455080e70fc6566440c874b0c220304608559d81ce19fc33a86690dee487c31c896b0db21b6c4e68b7f14b61f8caa7959d10322b8456a87fd13c225546158cd92b3e02ecac78013003a02c4acc559f8cfe18443ac959f2b1e004c00e83612b35567e07380b9000602fc1fb8f4b096a4ce41af850b05f556763f180e71a761d343a595990c2229dc3fe89552b36563c05c80bf07ee3d2e69f959305fe3d2aacdc0110026061c30e80ad17fe517aaccc13f2b26054430e80ad28bd564e9bb8d3f224a0c045c7558f92ea04346868944aab719d43348681243e29fc574955b16323014ac6c81b102e1d1cac74dc18cea19a454087c50cea19a43408ae92b1a1bdc53f86db2b261c946e088c9119e117439487370a1e144427f8a0b1036128c57089e11856156428e852508fe0d7cacb8d53171d565e2109595a0b2399a918c2ff246134360378d0c9b831f1458c8b1b14ce30145fd8e4310361bdc3958dc0ab271f14aad8b19180a390cac8c7e32b1f1f7449f4c7f92f636945f58adf18fd563654e8a9f17d6301463fc8c9119e206c22e8c7e8e6b2e042f385e12b1a2e045f585e10e6a2322ac6c0f90ae1562e5409586ab132a7454f8beb180a2324394881aab0f44c4866958589fe4beaac1c33326cd56067078ddf9bbe1c8a7c9c4430a523e4a866d1310aae43342ad4e678842399a13dc2c304f60b124d1cc5f134555ce22383431bbd47766339572a2070c048ee4e2f88920bf4717503ba07603e40769102aaff1564abec52d251d55ee35086f6a6cf039c1cfc3dd07c20e7c9b3555b9192556c467557996c62af2abbc6f51192234c26f8c0fa43e303a765c5e901f23b2aabac91319aa15faab9d1310fd214b440b88190ab2155c47c88f70f8212b43a484df199d55c626a8b62aadf1dbc1b18753103155b63b787e51031488e3e092229c032124700556b8846394299acb6b1c462e0481883cd0bd21ce499a5569815a16e2898c4a32261559e05681ae962720c45898eba9f9704147e54fc98a1e1aa42ad8fc90bd1559629687e92ac74fac2ac55618e8e489aaafc0c716e555762969410aab7117442255598f8a205c9b787e30fba2ab450385e70bc228fc08185709983330496a5557801a058c68c4c1f8d56307aaaac88f1d4553ce07f94f2aaa71d547b655518c1a) (ReplayFast.packedGroup 6 0x156c2ac84ff21212c4e623811100ba1aa433f86750cd21a043e3850f17da03fc64086d912322c4c2ad8d79146601ec0378b812602179a589c50f0f8e01741088b131a89320634086690cea19fc0888c4717da01743548bfd042233fa5f6c50f00ba1aa40568823086616e42ae8e330db246945f64c478222017435486810cfe19d433484b5188e1f1c2878bfd0ab61b645198a35146e246490f86391c462fac4ef8c37161e2ba47e588d310ea4bf441180f3239e251428a807506323202623c1110cfe1a046239097104610c471950978d020444623902d123200a425a80871fbe353c2ac84ff0a4a4b02816c9191b8310946964c478222017433a86691aa62a94615958a97db143c3e386a91aa62a745528b8117d627149a585e1119e039c08388a1035e3b2493d8b9a89030cc404d8378840f19fc4118dc08223044490f86ad0cd2417c354867f040e12044c08bed0a1e231c8778e7908ea311c5708c2b2b261564ad0852508424ddc22683951be9311e563881b102e34ec3ec87e70fd6303e21085472b452fb6334811120be12044c0867512d6296c90f86a90dea156c5198a3717d630145638ac30f7e206c40b87290fce303c4654ac78fba4ee2561cac316fd260625684a319ad120633a8669022225ac52d921f15d21aa437a868109fe2b1c84b89810f8e1efc73c8b7f1586155c28f848095871f8c5188a3719b23014aa88a518e9620624c0c67f0d02044490f84ff0cea2ba456390971302081c334896b14b625a45238a7f0d521bd45f687e30fd624fc528881b0e5a1ca46238a77163a232c27495ad146628dc7118c37078a31fc0c28d0d2a9e2b0a623c7fd13ea30ac2ad8c470aad29463348675022229fc340921f15d213fc5638bed0fc624fc84b8981040e1aa433f8ad715c229447118beb0ffa30ac465855b0aae1cdc623c21109c2061c1e28f8e97db1a0433a8111243e2ba427f8ac713021aa437a8669102e311c56a800519b230443094ac788821c5c3ee8bec930313fc220921f15d219d43408981158e1c5c5f6c7b31146211440b8bed11952b1e27f8981040e044490f86a90cfe425c563815102ba3e3c3e38c46958f19fc088921f09fe425c4c0813f040e1ab43548ac70296311c3e38e790901311e27f84410cea19a4088896b14b625a4523921f15d21aa437a867f0d02205c56b8ad514a22fac66c88cb2aa24d944224981827e081c3348675022229fc90f86ad20be1aa433f87d90fc61fac3ee893f212e1efc56381450296251403d8981224a39e49bb498181ee0bcc4c08188958f187409384272059081e088921f0d5a1aa437a867f0cea19a410384ff0a42155c51b8c05158e04fc0a7815f0c3a049c62387dd212e02b421381ae988f205c3e387b3212e31fa563ca3119b2322c4b48a4705460a9411b81e3158e1f8c3ee85891822183a563ca37180a28c466c88170c261ecc608420782221ab4334905f0d521bd433a8ac721de3d2c1038a31146e1fac0af852b1916336460286130546205c3c980cb18212b1e29381e5105e28c464582a50542055462342078222487c334905f040e1f1c7a58a37180a205c40d8ac70fba34ea563c7c70cd2044482f8f4b146e301440b87e3103628cc5f59467243e2b1c33f8681217e303c46587290f153d2e4178f4aa17f1f1c38c87170fba1e2c40b948f15c2149c6158f4ba17e335a103c6690cea044453f905f0d521bd433f8f4b0fba1ecc40b8ae11856081c99c8c7e9e9719a433a811114fe487c82f86a90dea19fc84b8c7f040e2ca47a587e728ce14bca2a4f4b8222487c84b8e790cd219d453f905f0d521bd433f8c0f1e95425e99c8a37180a4dbca558b7e9e9731fc240820715c22c7440b881b11961f8c394893e840f053c3fe89c527b6081c0c3448188421efc5bf87452259044608884810db61bdc54e8aa5153e2fac6158c051e9607642ab852f09ca303a7a5c4810db61bdc54f8c05022213fc460881728ce3d2a561c5890c1d20be2519096890312043f58111105e294440b87bf0f221f1c40c8e430cfe487c69d8f8f15862a9454f87fd185629cc6fd95872b3d2b0e0a8921f161e1fac088882f14a2205c3df87910f8e390c37b959d0db20efc27288a694a319d43348ae11856156c2ab84ad09461394506482f8fd6044427f850b1182205c5708c2b243e282c25190a88903044433f86750cd22944240882f0a2222f446091b115ae2b7c5c08beb17f61bdc61186d92aee28fc38b879d260619fc0988ac32b424dda8d8c111118213fc40b87e71e971f74607482f94a2120422781110cfe19d433486812b5a28cc51b8a3916d62fac61b8c0517f620bc0ec86f70f8a1efc90f86d92b3a2c3c5bf88a7295613ac139959894a3044433a86690d021f1c28795ad146628dc5f58c05105e234c0ec881b102e20fcab0448199c2044424084211e9656c452885111c861f64aca4f4b99c2227433a866915c230acad6851109fe142c90f91b11415294624095590222294409895b11182205c3f38c6902da3d2aad8c48108421a046708111113a19d433495ad146628e45f58bfb03b21bdc90f86d10db22c3c45384d716c611344368c831222225c1b9873f171d294608886750cd21444ad68a3317d6076452887bf10361ca446955ad8ab6155c25684a309ca2a44ad5ca05144a14e2528c5111466)) (q (ReplayFast.packedGroup 6 0x1a846138d01084a2cac775434782221a0448f92b3068d0dde05080870346017407f83770a52331a1a3c34702223a221a3c49f03460444340891f014211d4260849126d6224c46b8377068e2cac22dc52d1fbe15621bbc0a100ba03fc8b284fb0a0e4b021a3c6810222247c41380a1084a3f7cabf41a3822222ac0888681123e068c449884b26d63074612890916de2e9c853848b0a921a2c92c41a382221a0448f886b10da068c424884b111e1c8c60e844d115e4964882868d09da1ec20d1c11111561a04088891f11b10286088867f0d0202844898a5b0346208c12acc97242630720d1c0a10d022f244368a5b03460d1c08889130cfe19d433487eb04aa212c447844d09ae487c31c898108b60ddc3e4881715c230ac2ac855b0a4a4c421bbc0ad0c3a0dda22dc0a10d022f240888a5b04aa21ac4248723068e244c22d8e7e97931a0408880a1122619fc9b58a5b03460d1c33a8669184a224c24f884b12d2291c6a287eb188e3b245f286ef19b614ac9868bc9282228c42db874b183202b474a85889d93127c1a381a30cfe14742458bc9099a02b42db4d4590463074412890909161332623c581093e244c66d8c4717c9336e3f586d10dde057c9868cdd0c29311e24f851d214e1b6c66d4bc9904618743f587c92ac5296e08880a111550d1e08880a111560d1a47ec913171e23f49b543478d0219fc088830d01420d1c5c7884904a90d1e34081110142068c33f830d068e244c5d385471096527444d94a32aaa224a1a3c68102220284882425583461a0408880a1122619fc33a866921fe3a8c3e4850d0d56041c99a942a83471a0408880a10346108c12a83471156244c9098b8f14b62e9c842844c94b7244c63043479226112c5e483950a7a43a46128b8f1dc909560d184230d020444050867f015a38bcabc8ba7072a481ca8541a38d0219fc08890910142244c1a3845b015a10b4abc88ad04aa55d42da81a306f23094034954684ab10b4004812105fe0dd48c583d72a8e1d8427689088347127c05081110d0219fc848834708b655e4456842d015a38bc48987672aea0774ab48255251e440c391839d07ba068c0c786912702345212ac86b0b161d7c77d800f16de242412a86d10d16147414586ab18c91d9e00482ff0ece462a22dc7eb0cfe19d4334845b13be29fc56c953e868f044436086810142044487f8a5b0cfe4d441a381290c3a17e46238cf91efd311e09480e307bd30b63f586db02be14ac9868c6523e228c252dc129022219fc30e80ad085a3e3ca2f81b50b6e018c16e86cd228d028633f86810142017430e8a5b0252311c6a280ad1f1e16dc2c08c2c9a8b14b402e87e70db219d425a8c2728221564350877b146228dc2fc8cd917e630142dd8d6911f2205c3068791294d311e0508a5b025201743f3867f0c3a1b643408bd9027e05ac5ce93b30c2615dc8344bd9884604a430e953094b7028402e87e70cfe187436c81110cd22f646a2852f28ce311c3e187b714b61b3409393510bf22e742dd8ec30c1a184c25a815b28221dbc6894d4597b2028402e87e70db219fc33a866902d63b0c25a911b1a8a143499c8a37180a4884a3c88189a8b05ac33f80a10c3a049c164953b1a893b0e30e80ad084e55a45e781af0aea3dbc1988f3697b3028402e87e70cfe1874340852d17b210dc05685b7179e16046168bff1a8a143452d94bc9a8b049c16481ac988f19d43348a7718562a041034c2d8fce1b640af93b30c292f6629680a100ba1f9c33f861d0db204443408bd914b61b3409385f90b762b0c0af93b30c252b0e16481a494b701743db87c30db219d4334850d0aae487c4b58a5b15852f6602e87e728ce205c0d28ae1185a0b22589ca8116fe21849bf4953889a2d8c97940a18db2044433f86750cd21a0405086f70d421aac90f863912d229fc5878a471a8a1fe4296895305922f645898c812a7e10b47308bff188d320657a8ae115aa30ac5f98c8121992f6629687f917b21a242ac8a331462388c66c8bf311f223dca9e85d70baa51ac26f8ec292a7351429687f90db2028437b86ab022219fc33a86690d02057c6cd8bd9212215645188c8b1832336493689531d92184a848c91f1929366e36c9467276617543094d458cd219d436c80a10dee29fc90f86ab0d42044433f8681061a1f9c5898423024a351484894670f6a1f041f08e69127e1d143918849060234ec6cd5091884605ac6234d458a5e49ec6234c81a26215645ee84df1301311e09282c924e606ac1218cf89627081c5fb8a6c861b247c92f4207a26247dc86640a18db2044433f8aa5153e30ac60282070ab61564296852f24f6028428682c9061a29b63f39250861b208c215809481432a9461586810cfe044436c82070ab249ec297852d0a3a2a7c6028a730cea19a4186891f01410c363f3881710321ed43e0830d295634ec5568a4d0fe90c3621180ad204a312c1ee95892249081e54d8bf3153e30145528c2b093e12d45ec80ad0fce477440b842709021f2453641118cfe19d43348681022201743548c47162610bc1868823040e38cc29686d91aa64a146328a9b0a16128c5f98a911ad10c36088805d061a354c55287fd18563434ac3941b17db03e497b430d988e0444589842f0d0224648728bed093e0c325f6c6810222311c58990e512323f7c01486750cd2) (ReplayFast.packedGroup 6 0x1f1c93093091635192e17784ab095e12b4229845708a2115424f878b1986024416c8dad12363d743e286b50c9536b60488dad0d6a041c13b9263136136b616c88e3045a2ef404881d5049a0b643e28a6d15ae388c5f583cd11a6039c8a54d458dca50f266dcb9d28c9330e3c584af095a0bbc2288455188d09261248288988f2c8448d8ac501fa3c8c76f884c964314bc3f3855717ee390a562c2d51eb91e2e17784ab095e12b42298451124a40dc0a78bb308e10bbe25584af095a114c2288455093e311c1778925158a11c43e3878b271e3c8a562d037124a3d5c835862506d62c823c5c0e701fe041c315933085df311c37584ad05de12bc623849f0956238c5de80910f8a114c228878b079a388c4f88ad716322b123c5c0e7020e52ea177c7c5093e12b42558c47059e4184227878b01ce03f466d8c810fd6205c56b8beb05de49823c5c7c5188e12ac25784ad08a6115c2288cc3079a27cc7118da515ae205c3c58a6d0dd9330e3e28c47095e12b466d8cc312f636945f58adf158b4984562881699b7311c3754cc38f8a127c25684ab095e311c167906108ae11443c5881715ae2fac93086a10d6a3dc2640cfc702de330a3c5c7c5158a234c3c593b0958b0b3c350870d0fce246a3c5c7470f8a234c58c8a670bd2179c3958799141e2b143c585a30311311e25584af095a114c22b8451089e127c3548c470f8a234c58e8b190ffa27d46158a67180a32045e488171036155c66d8185031217a42f380c70b4a010469cc01927c5336e28e87d901fa0b1c3f5842120b24494661c16d21bd320604883cd102e039c3f58b92988f1aa425584af095a114c22b8451093e311c04884330f8e234c58e89f519020f34219809111c60b340838d2902c6437a640c8e302ce34a41e64c47895e1aa4256845308ae11445e4847112320f8c25784ad08a2115c2298bc908e22464255842f0d521154227849f1e3a354c54e8b6b18c2330c6234c6181ce09dc7324c4799c210bc4148cad0c5e05b471682ff001d2f2635487c701fe49a41e64bb38f8e03fc5d4c3cd1dae06125b7c6311d992c86214892512a211c46128e5d06664b22547c5610e75296ea0390ef14a3155c2ad8523148f12bc66b4a23a5da1c6c19685610f024f9a49acce1048a0b1c91b48d980ba03fc20084fb1609224e52a89df0eea3f8c1b04675820a24d2334c1010a2512465b5845b848209ca108d11f09fe142c885420d894215620d1c6a90f8e143c07f8185008204445358aa52696179c6cb863d0032193caaf4111808227d461583cd0792156c2ab8453002e031488e40a1814219d433481a31f6604420d1c211034608343f386d9014219fc33a86690d02051422d806d010e223c53b87fd140206142108e2f0921223e0a280050c2618540608969030a291c6d2858915be2942108c1a3041a084405086750cd205442a4852d08b6004c2ac806f146218e460c89450de302fc83c449181ce03ac21081bf9de6254a088c6750cd22a04050845b029605140a7820d0db2084408886750cd218e46118945151e06fc0c480f501f2006c35c86f718ca2a9429489a1269106fe511897d186e267c51b91310ab615641038d3926fe148c10981bf0a35116e0d1820d0fce1b64050818712f2369466c8adf0c26185440b88190f261d2c3939226841b084405081110d02083422d8490899b05445908c7c8923244c9b58893109612440c38c37146e156428e950b0a561bbc92744919226053c0a886ef171e2ea222dc6810222244c106936b0cea19a431c921f042202840d1808700f601bcabc894509ae22b422d8a01186e28dc2ad85590a0e147450589090a4a2e3a22dc145115a244c1bb8559146228dc60c8c37030a02fc076802f20f22eca1bbc913184a4dac28e921512121bbc2958b8e841b19a433a86390d0204444898211014221ac106837700f601bc4a2814525d61aac07490ff1f4206144478723186e1bc451b8de686ef1a0408892eb041a1bd4340886b0222244c10880a12232362c7108fa109210836340886b0cea19a431c921f0222244c10880a106ee1b6c106845b223238844248491911e36b222dc68102224baa106c239041a021c03d806f2af22514456853f028a4bac26b80e9030a25ec61b8b6b146e22c4137855926fe1434117852520850dde34086750cd218e405081110dee2a943fe8d0d06ee01ec4a28145030a03a497543778dee2a943fe8d01031205144a280f525d5084608886750cd21a0424f8211157a135c22d4211842212d405081a30cfe19d433486810db21f9c1bb8b29164a2c9c3fe8a73180a2fec0c48187102e206437b80bb0e4e177c248878b12d22b12248c7190e963044306437783461f9c33a866906ee3424291845b930218e21bbc1a30fce1b6425184ad0cea19a4340921f0c723db450587490a46320440c43478a5a34220d1c0a102221a0448f81a30db20d1c8748c2510b20ddc25a83e90ff214b40a88c1b11f23a0c0c243e996560fa21bbc1a30142116c3408111123e0d1c8748b2b104e10941bb8428868f0d1c24f81a30db2017405081110d02124426088d90a9203fc26648d988523a2c48f8b2b1002202c9b545498a5a26246fd44cd923e484c2178e8b11ba2cac3508c2689230d1c24f81a30db20444340891f0142021c1bb8c612426133446e848d0916))) (q (q (ReplayFast.packedGroup 6 0x127ca3e948b209602bc7c385b7179e16e42ba81df10ae08a444b81f510d6163a7c3c05d0a22156c50a8bcd0a4a282c256947d288e410c22a84570c3a05443f588170f8e3d744bd8187030a03a47c34f5d8a222dac5f58f5ca08714445878ae11fbe30ac5e6855b142a149422b8a0a9fbf14443568ad715c22fac61588d3119a2854a4587b3114d3e1e2888b0f0d5a3e1c4668fdd03b230645188a152916229a7c3c51113d22c743fe8955185606145e68a1501ea1494505937527c601143f58ac71f0d3f764f488d303b21efc5bf8f7710321d34aa08f8787220fda68ed37722490426356855b14722fec37b864f014228dc6028c3714662fac5b5810904e209cc32080f501fa01740ec896b18aa3fdc5858441119a23ac45341098c9e0a542718f87021203a468e88b1181623ac4d388cd1f6721044b54f87830a030ca164f378d5a156c51c8bfb0dee193c51b8c05186e28cc5f58b6b087e110c79b85291f0e34740c282770312030c0208cde9a3b03f4084805d116207644d3823912d62c4431f8d1c9f0f1ab42ad8a3917f61bdc32780a114662dac7c34f8f815e2e1a79bc443087e1ab42ad8a3917f61bdc32780a114662dac79b8f8784e209cc3208f7181ea315279bca37186e3cdc07480c303093cde3568a3917f61bdc3278a3317d609044d3823912d62c4431f88d3119a1e4479b4f5d8d5a09dc07e805d1eba110c23b8bcd146e28e46028bfb03b21bdc32788b1134e08e44b58b110c7e233479bcf37114d3d76356827701fa017413880e901f603d45eb84410956498422b915f0f66233462c803f116208e458888a71e6e14b49b14f378d5a4a125ebc6ad1816138c2758bcd119a28e45fd86f7110e18fc3278c2315c62f5a775c31900ea0d8a772c6bd251d14162828ed7846609ca764c7df028605249b94ebfa6de55b438d87df28953a0e61593751d053a260c28189028605249ff4e838ffa30ac0c28189286628540a1814922f539fe2a785290a460d9422c8d2a80b71084180837b06e634fc02d8ad29c5f2dac711826d079a06e417c4bdb8a221ad45e687c517b538a6370861297ab1f1c08386b516d6388c5f5827704e60f34469864d265a2f546df4e058f8e3cfc7148a1495f7248c57d4df1859e1bac9514dcf87ea181c1f94d178fee05745574cfd9416302c0e585bf251133ae27380c918152dd600182e716ea302a3a0c05d0c5e325a1f1c52d1be10d3e02e80ff0f8e1aa4287825b01420d3c76c83e3030a062402087411792234c00b835516324f8c53385a10bd11d0624f8831110e350a1f1c50f0f8e25ec61b8e2317d628dc54f8ec511a6155c37b863f08ee434a1a7c2270a1e1f1c354834f12f630dc5f58a3711a6389c4438918869f089c3e3850f1db2028407f8ebb030a068c0a48919096e19f444393e3002e2f22113c0a1044e12dc217849f0cfa38141bd874106f1089e1a783e30d52096c24f8ceb154a1bdc368864f1b5a128467e851d0a3e14ac2a78cd7198625ec5b5822701fa3c8c3208638844f0b1c1138d17048a35f4144828303ea0754717800e9a2f0b1c7c394bf089933f624f83e3069e1aa46758aa51b5a1bdc327825b1b9e135c27f8a15146628dc5b58c3725ea345c36d8e6d00da33f268bc0fd1a2e3c8a736c2c72989373e24f83e3069e1aa46758aa51b5a128437b86d104b6330c61b8a370aae144436d82c7044e373c116822b298a07540fa853f001e3d1c717c39b0d1e2e526e7c49f0d521bdc36886db0a220b1c113933b03ae085c8538ebe844f0b1c236811921aa089a6d6c42f1b9e1e2c6128373012e551a675c34f04b61ff46158a15198612842178dcf1c6618bc7164cc39a56314497a85b32421285627f90d08f1710bc6e7837a869f1aa42968d53154a2a7c54d87fd12aa29cc5f98dfb0db205443fc914f01f203b4684861507f611f40238755069e4112325cf8917da12660c28189028628821f1c6a904b6192c3c58a1507c61bdc32786d1093e246425b84a50ce63814443842f06f20dec17e8301214e3074661855714662fac466889d122218e424c8cea9987147ca7f4a1584b6127c54e8aa5153e2fac3fe8c2b14e6155c28e851f0a4a14b45058d2b123212dc69e842f02a2061c0c2806d01ce03e407680fd16ee00fc023837b05fe003c50a86d1286e44dc30a4a1584860b1c73682c08f17096c27f854f198624646a98aa50ffa36b45058c5f1a5628544f384bd298e1e2a6d6c64b0a22127c23a84a1085e0b1c8308e6521be090c14181d729621132661c4a518c1192e3548027123212943258c61a1de4d123c5c7fd12aa061c0c280f901da2ddc02293888c974c2c6ed425b88a2115c22984ad095e0bbc32586a90f162f2412d80271bb628cc5f588d30f8a2464238425b88a2115c229864b0f162f2417786a9095612bc2568455093e108478e8e21072e096c23889190dba1bdc54e8b6b18c20f7212dc25b0c9618cc3c5425b893e12b4255845108ae114c325878b179238842108f1d05de1aa425784551986096c6d64e2188423c747ee425b88a2115c229864b0f162f2435484ab089e1f14930825b16324d046564dad884238cc36e86f7153a2dac6308dac99871aa409f8cc300da1b6c6804dad87b620a2661c4210d520de420986db0dee2a745f588d30f8a20a23c5c2ef0c961aa425784ad0122) (ReplayFast.packedGroup 6 0x19fc3f3891b07d52da67c3805d00ae346c99a878711ae2da436389210dd635243865335811a12d43c3851122ca4ce407480f5146a28dc4ef8c37180a0d8c697881910364dbc99a50cb81424bb268dd0cb0592049c02b80a11a35432e8658f8780ae02347c353418fd25572865c057011a12d402e87872196459499c8a35146e277c61b8c0501620d8c6978819103655bc00e804b01761e3c3998aaea197017486588d700ae12d43c387e71f22504471285230a520eec22c89a2a197015c04684b500ba1e1c8659165267228d451b89df186e301405883631a5e206440d936f003a02ec99ac04b0f1e4dca865c0570a1e04c4050905d8596346e36491e681df246c9aa405780ba03bc02b809125da417428690cb11ae51745708adf18562feca19855b0aae1994255851f19ae346c505505d81de015c82e52ed92420faa865c7870fce1b6440c8be715c2199461591071ee541763668127059a479a02bc05d100e015a7c1c7e91c4e2fdca1f4f718d9a0b1c09883e11bde3d1c14483dd03ae0754006824507561c7c188405781de3adc0778b6901de1b347b8805d1bde075c670805712263e843778b8f25d6243a02bc2c701161e1c3f388191f222b84073905d16623d1c24f824503ea015a6f7c2c71bdd3dc6077810b16d23ade3638de9924233ce167921896d3235c02e8b6922cd0136000808b00ba1e1c61f85570096013451a89df14aa0d842d387390c7a33ca5b4c05d16d2235e4898fa121fe151c3778b8f1376235c9474b698f0e1f9c36c8f9104d62f9a1f3c7e11a56275c866832d0e660d82085c2c70d9a473a077c05d0f0e3dc404887c710362b8461580ef1b8e01743f587870f8e206c570895515ae388c28782cd02160f9c1c08157078a0fdc1e4834920b90f9e02e82cd0f8e143c0858127086e3d44310878710362b8461594330fd625544f083e71d6e06ac09f8bff254a075457e858c87cf1e1c3e3881b15c230ac28794330fd62b545f98cd912aa278456b8e230a5a1b6474a85530a6612ac89d8cd706c20f1486583e7283d042e093805d0f0e206c5708c2b286610dc3f5895515ae388c03681f900f202140d58553027e147c08583811f060f12085d13b1262042c1e640ef9ee202443e3850f059a05ac97686211a4237a407793348ae70d941b1855305ce11fc5b440ef80ba1e1c04887c710362b5c28786211a421f9c56a8cd91c462dac2b980ef25e64c0c98483c90bfa184436880c9070a50e4807864104e915ce02e87870f8e206c56b850f0fce2b6452a8ad519b22b846158e230ab6155c883911f0942148c5228a61151a4cec00085870b4e18f42b987170d0e193caa8533b96ee44ec08083cca66b18848bb4de980ba1f9c3c3881b15aa33645708c2b15ae388c166806d03f201e40d6855301ce3dbc091851d0a52148c1e681f5227637a498452ed80ba1e1c7b880910f8e206c56f8bfb15c230ac56b8beb0a1e4bb499a86ad119e186c2ad855709ca28ac2508538a66b151c0b5930b8dde4d3a976c05d0a1e1e1c3e3881b15c230ac9765309a5e6184c981c0c501760f22979c0c1019a0f22976c665220e432a7b8cf7101163e1e02e878709993dc67b88f870d924bb497992f792364d5a979c05d0f8e143c045878710362b843fe921f185647bc687897f223d3e1e7b8805d0a223e1c8b3c7870fce20647c88ae101d203d43fe8c2b1a1e459a976c1310d924b261678f47051252ec5f8824503ae130c6708056950f18ec5434f71811601743c384cd1ee14b061229070a4c70abc3618284a25f435419d4f71811601743c38f710f8e206c8f786650ce203ac8974f71a4c6022c02e86650ce24a2428886ad25661ff461581871a1e2f342ad87fd031203d428884a109563dc406184e31a4d4ace5528ae10c3652ac563936f16fd4a2636186ef026249a619d8f4702de43527b8c6ad0ffa26e40c48f7104e1498e02e87870db21f9c40c8be70cca2b8482f8c2b289e441c29490eea25706848958b7ca4bf161449f525981ee540a928c8e111ba1a7470b524f8d92473a91bcae1244f1ff49d6521f81d605140c152158dd642328f8c8750c7147766d28adf26dd3ace18b8eb2a39f04c48f34d4981161f9c7c8881915c21ff461581871a1e053c05d82cf05964ce489880f51a9146c6830812ca2f71e0c92a8ae110353f9e9ee8fe6a297144425c8991146628dc5f58c0511a63fac4198a7f1afe43348a5515fa90a4ce24d8d3eb1361452e3b58812a25b1f1c5b58e2304e633ac1e4511d99f215dc5ce81ae988712e43c18c42a21726c429786e50fce2c7c51850d39d6a2342253c4a7063a0d8a868d22128064fec38d50cd8fb61f8449f50bf915a425e2618abca10b156c13b845519bd28965b58a9d0dee02843278a05144a335c4da8c050db245c429c8ebf18a141a613b8271017a138c605504388ee1ab42888b6b2086138c13850438d5a14445b5827704e202f46054dc7a8fa522c288855b1f0e1ab46e3845708aa410c5f58f5d11a61f1c048504380ba2b5c33886651502410c9ec4dc780ba14442ad8a15291651f45e685251f0e1ab45058d2b18a2371c56f8bfb0c35410e288805d0ab628545e685251416115c256947d2916412c58788570ef251a47bb87b3102e3f7c7c3c6ed059e246c9cc48578a22156c50a8bcd0a4a282c25584ad089e)) (q (ReplayFast.packedGroup 6 0xf040a887eb099a061c61b8da5146e2b7c40b91cf0ab214b407751cf811211442a784a31936136c3ca94268783287416586c90782473c46b43c1a87e455c044805d0fce493c28384fb078250f469543c18a5244c46638a3707824f0aa1fd15700ba1144251924f0a1e13ec46b8d2b0fce50f69cc8da515be20649108f64a49f2874165924ea87343bc31c51cf8a1e473a8abca1d05961b2402e801f2242025c0fa8dd727ba1e0ca098c7d15c21ff48ab91bea82707d416583e727624ffe13e8224a7bb132c83053db848e3a0250ec67d14394eb62628c851bf3338426a481f858e207a642c4bf098a113250ec0a11bf2144450e9291003e132c286850909fa144464292749bf3007c9d680a1099637e29d8cce102de361a9d6c0a10a1e4e6e1239071858e04c48384c8580ba14b43f48559282228c451b87790eda30645f98c05102e015c3ca879107ea23dc47986d5090e32129cccd0f1402501250ec67d14394e062108f1ca4171f7c3f2871a943b028450e854f08a2017400f938109fa314423a847d2732244ca4e844d115a482a9ccc7e70db234245948b25164e1ff46028bfb10321bdc2d2826b03114e0624f8df8943b1144287851109fe0284098801f058e314419d847503ae4b04226451b894611444c08c5f0e3628743e1851aa49b22947b28b0ca3cf2884a344df98d9a0b1c830912094774ddc85d4905922e37e21f5c52f147632e205dc9171209007e05d801f096e01743c394cb07d53cee6a285bb1e750fae00f867d07d6459e3638fff922e34d205dc01f0d0602ec1f5924d0d8e18848c04f43859a52e40d64d2f8dda1c3a403c12723cd15ce3f4852d147650fa1f8c08b0f0e0fc42ad40bb80ba201c05d43f1946a28dc4ef8c37180a0d8c69783f1103102ee00f868307d6007c33e86c70fae01743c3801f096e022c05d867d07d6459c7c28ae115b21ff44f08c2b14aa0d941b1855308fe148c7a184b31f36487c1748cd70ae629149cf4f438d8e3d0a05dc01f0d060fac02e801f0f0e493405d8a37180a20647c287d91d9b151c5d740bb80ba007c1f5924d0d8e12dc3eb8f8515c21ff44f0808b0f0e0d943f385591c72343c6978e7f003a02ec62c47d7922e4d5a1f5c01f096e01743c387d71d9a0fac63e852b147740e457043eb87d64934310801f147604a42118ffe94771f5c00f84b700ba1f1c51d9548a6cb28ec63e53498cd6166c37386149d9b017400f83eb249a188416886bb1d9a249c376870aa49b19f400f522782d64a5c0d48be296d31f1caa447d787d6007c02e87870a1e144427f850b02521f5c33e86210d920b5c5f8889302be31f429587eb19462b5418b8cd9141624ec555c6771501224e21181b5036200ac5ce43eb803e0174045922716d22aac44990ef09fe142c69583eb23bb053c3ee87e3030e477438d5227803e01743eb8aaa9e8704c41f34aab811612dc3c3907b1aae28d451b89df186e30141b283631a5e55249b7956f003a012c05d939a8faf007c2878511026219f482e43e785962fc47a381d702de4a1a02bcaab0fad007e00f805700ba1e1c1f392270a561faca2e941115c212d44e28c2b051e49dc2ab8f631f6e1b6c09382d31e8649b2913c3e7003e015c9138ae1185649349a2d2771fb614bc7d0949d009949de31082d924ed49361f3801f00ae0174a4f92379f4252748f6cb8f23d9489e1f3805d0f0e20643ec87e7293a47b65d391048afb160c2c2886687cf0f9c00f805700ba1e1c2be862121fe348416c84b5011a19b499c8a35146e277c60286792ade4dbc5638aa0a1ff14bc3f390cba826155a2bec7870cfe02443e3881b15c21994615855b0aae08342558521074d0f9e00f805700ba1e1c2878511012212d405094cb284101365d38b8f175d007e02b808b07ce0134570801f029a14ac61f404da44e015a00fc3e7003e015c045805d0f0e206402690ff293a2e9c0a78187187e30dc2938521146e2a7c9ba8cd70afa22ac5d8457d92261f6436d88ab26e24bac484404d80ba1e1c40c881b0f1e022c297924b0fc230fc017804d028248948f643e7811601743c384cd00ba015c045801f0f0e3e1c57088190fb20f9c363892111c223743f3884b174e15f27c3c7fd18560624106802f0a0e13ec73e8d2a87cf007c02b808b00ba1e1c40c881b1a9206244bc897d186e322c5f989df146e2a7c10683e71f0e1b6c27e850919ae4dc27c3c01f1c910f9e106808b0f0e14bc36e85590cca19c42558a0d0546051c1f38a8109be2bd45ee4a0d89ba2832106c527041935261e0802e803f015c045805d0f0e2da400f830b0a2206248f78d771af236943d987bf0a4212ac56f8d1b99ae559a00fc05d00ae022c5b4801f11274ab40a6852b1b4a30fc56f90ef1d7d007e02b92371126017402b8b6901161e1c40d936f003e1ecc290814f2ace061c9268cd69127017402b8b690f0e43bc91b805d10364dbc3d9956686c3540c5bf401f80ba1e1c40d87b30f8e4dbc5b4808b187e155c6bb8141028e28d466989df003a007c1b0889329110fae4eb808b0f0e20647c88ae115b21ff44f083eb1a5d2da604587870a4e12842ac8cc7146a28dc4ef8c37180a0d941b18d2f10364dbcab7801d063a05049cd43eb828e494c00e801f06c2224c196405780ae2da48658b6900ae346c02e87870a224ce451b8c051032) (q (ReplayFast.packedGroup 6 0x17424e8783078201b45108a2b1d6e2b8461585570ab6127c252853909ae53a2664c7bf19913ade40c881b158e1f8c3df8b7e9bd3017424e87830aca0f04629ccb915c21ff46158d0f0aae156ca038523095e34ac5059127030a051480b4c0f859e40f224ec3c10daa159424e897f0d8e37a4044957d02a230fa4bfc05d12fe28dc50a85570ab6371c29284ad130234ac50584991b4a2b7c60787791eca482c9dc4c0f9032206c3df920a92ff30dc602849927b251a43d98f6089333e248938498893b159402e86d507823b2424e80fb223206246bb847712f636947118adf100e1f1c3e188d70a463adc76c84ad219a34aa403c477102e206c1e483cd0f3613842299426893b3b2402e83c1003e108440388d718a6505c3f38ce1093a35e46bb8e39093e128c25685230ef21db402d8d2b127e1e34391833306e60de417f80b31b2605bc19b90bc893b007c403941719c2017446b8c530842039c7798b63089a320c9bc82ff12a602cc02c816f0939201e764856500ba0f0400f897f100e303c5c793f500b6039c8f252518842568a403c7e724a203a407a940515c22b1c40b881928d21efc3b68b770e3634345fa8806a4a31f9c6e18d791aee38e46d284a3095a148c3bc876d15be335c92854058ffa30ac687937196ee561a4bfc01f08421b542658f1d15a6132c2108e2126ee05b41cb8ce1082a25fc69fc3691a7d3b262b286d50782017404486bb25ee1f9c76480fb24ea1f1c6f85275a4ea205a764c08918a525fe16793dd15a6132c11581f729d225fc22483950666502c69f93cf0826569a36ac67d280a3b242b283c1286a4a442968557187e35dc51c8149028603d45fd8c59128a4dc436a90c2a86b501476483c1252201742d290caa80b19f4a02541f89aa32141bc540581425012a0bc4c700b65602a02cec911ae01742b283c1003e314c07d8b5f223206246bb847712f636942918b6b1c462b7c628922108a611541e1826d019226aa93ad26915c12d7e03f80730cca19c42d28b5f1032206c3e1949896bf03ec56b8ae116d6388c3fe8c2b030a156c2ab84770a4631442298455078609dc0628b5e98a7007c21081bf012e2f0c569816d072e508c7798c52837f1084265938115a6312c0df4ec980ba15941e0867d24ea3b240508dc69d931ab45198a3717d630dc60281d91f123b240c38189028603d45bb946927b13b2603f85a510364f6440c87bf14423b240748184a4eb49d42b2805d0782007c84280a127ff10842a384cb00b656929e7cad326ee48c6210912524620f82842cac900e616943e380fb15921ab440d8ad715c22dac3fe8c2b04e606140619084a4eb1594356805d0782028433e92751b8e432c5198a3917d62fec8c292d528d219c48f05275814249d29d6c4551eb949d62b2801f099641b493a52698ffa04440c25261811205446a784cd187e061c3bc876d0a3e36944c08adf24a32b1c38d51ad858e07dc2a289ee9db330dc6d28a3715be201c40b922110321f0c3b6871a92ff10841bc45f18dda43522b2c05d1db24944044897f24a217c42b291aca4a33b642f882cb0aca1b3402e83c1003e46fc890815101ce04c401f93dd0f0631f457087fd12aa30ac833807f24a214b43eb52518fd60fec2a9907908f2505a76cc5f10aca007c76c8683003e3b648d6c6cd1b132484165925092ff1e0c26645f1814225fc02e85650be2039c6c4908d8f0628726c4c05d12fe15942f881310872039c366912103ea0b1c1e0801f1bde132c13e91ad02a236241df497f8aca1b3400f80a111ab0b1c890809703ea375c12393b08acb01749d687c711aa498402e93ad11aa10e42b282cb0d921f1c1e0801f237e44840a887eb01ce025c0fa8f9515ae2b84711895518560f34171897f0a5a1bb49ff904692ff0fec2a98315093e0dc246ac56505961b249d6805d003e3b644bf86ed0a8e42340b7824711a925fe04487c70fce205c57087fd1856343c0c4921f12fe561a76cc2cb0d92448404b81f51bae504a2b2d3ad0f8e01742b2867d1db2498604481510fd64f3a76cc05d07824eb43e385651db2007c0a887eb102e2b5c5708ad517d61ff44aa8c2b19b23e24a0292a50ab650d4a0f8c5114fe1a9493050db858e418486d45658cfa4eb43e380a10ac92b2e56588d28acb007c26585650a8e49a48ef812ca4d31bbc36192688acb0b1c00f805d0db21f9c40b8adf20c22fec0968564a75b04c49d6905ca19714b43f490caa75b02849cd48078aae156c291898087830f0400f93ad0c420b4477f850d100d4eb61e0801f275a143421681291c9e2ffc05093a9859a4ea29d6c3c1003e4eb4403cfb70592201a9d6c2c9024e10b49d681ab013e305c121828307c20bf40ee88e2a75b10b47278bfea49f024c7334a1d82a21fac6d543c180ba0f0450e87830d06493c2668c7d15c21ff46158dfb215603a4510937ea49f14348abc01f26c63d6e0b7833108424eb478e4a1d8782144450e86c7003e24847ad8c8911ba1bac8ab8089287a493c0a88187186e28dc2ac852d1155493e286936308423384927833102de55c2a1eca1d0782144436389210dd6455c04488dd19123d6c02e801f093e493c0a887eb099a061c8e78c40a49f14349b1842119c20cc40b7905909aa1e9422683370e45455e167870c8783455c34191570112287416586c900ba) (ReplayFast.packedGroup 6 0xeb4044818712f230dc6d28c19146e2b7ca8485591db2206c40c87e50a350eb602e828f01c208741e08565293a3e84295814d0872007c26587eb076a3ab44bc8c1913ee0eb21dac05d0fd60a3c0a68d49076a365440b45658a5605342878557187e28c451b84ef183230149ec950928d10f0614780e10a56053402e801f0fd60f0401791971d5a25e461b8da5183228dc56f907907f6156463e881709b611e422891cf18a10f0614780e10a56053402e83c112fe465c2ab8c3f146201cc03f8c190de2334a1e0c0e100ba1fac147852b029a0f0404484cd030e30dc6d28a3715be15648e788168783142c27f80e100ba1fac147852b029a007c1e0818712f230dc60c8a3707f6156423c8c508783007c2658511026201b41e082d50d922fc4115828903aa09321e0c50b09fe1444070856515c20f022b2c07f00e60a3c070852b029a007c3fe8955185606149868cd318a211e405f83f28783017433285a523c64f62070c3c1246e15941e0805d051e051c0708089205e35249da41478a5e28aa070c01f099615941e0828f029e1b948e8852f2016051c49082d51bee025c5e1812d051203844704df785aa053c115822d03c207546d8824d13822cc46fb4f4baa060ffa76cc4fb0a0e02243bc876d1eca51a438d8d2b130220bc6638a3701ee30dc6f4d503030d28ae2ab8f4b146e1f0c3db8c051db20ffe5bf946927f9051e2b2850d051e0f041ff814715c22b7c3fe8bfb1cfa3d9c54986710d71051e1ff856507820174147801f244228ac6d28187031205040a38d4901ee539440d4a2ba4421b7427d85070a5e2c9c51c855918a211f447c88f51456493440d4a2b8f864334a8a43ff851e1b742b284fb0a0e14bc00f807f07fe2b844e28c2b0ab2314423d86650ce20a949298a7e87ff01741ff85a510350ffe02e8565244201fc14786dd09f6141c1e0801f1a921f0c1ff8da5030a540c2d293fd16fd0ffe2978b2714721564628847d08f623e43f08b7f2a060ffc0c24565803e0f04a0b828f005e01745158de901121594050804d205f053c0c28c37146e25e45f98cd919162c1429786e50fce36c42d7855911ee23e42c2845109be4c526f4c01f09964e022b2c3c1051e007c02d8fa10a5e37a21e0c05d051e0f0428787c70aca02240a78c3f030e149c2908c371b4a28dc56f855b158e206c25694268acb159402e828f0782143c3e38f4b123640bc4bd8c371b4a388c51b8adf0aae156c403830b158940be147891b109a1b247b0c2d525053d2e2978557146e3014910881b28d23b66277924b24b230fa277c07f1442540c07583be8783017414783c10112053c0c38c371b4a28dc56f882f158e13bc40d87790eda3b2638d90ef1d033d2c6fac5210aad13be02e828f0782022472c814f030e369456f8ac7186e28dc417801f0f7e13bc2ab855b0a4212b47a58d2b0e363d94a3044ef884214446fa8e4f26c604c4277839506624fd45d38d9312a539660a7818712f22fcc29786e50fce4ed461f88c111ed37a6210849f16c6331c697c3951cb120865c78421174e21c40b8839701ba1adc1998c830e464eac2264565814215922fac4c708ce0dec19983050e45159602e828f0aca17d43e3801f0ec2206c5638f650b4a1b6c0a788211a01342e5d3841b083a0e844ce47618f8e143c56b8ae11c462fac615855b0aae149c2908c5108a6115c1e283cd119651ec07586018f3e54422fac7c70a1e14bc2ab86650ce228dc60292212926206a2b2c0a1078113be09893768933132c2108f1d1ccd0f0600f9194856f1b6ca3390ff0fce231c5f3428f89320f0400f805d0aca0a3c31082d125da18046978783084e14b43f4881915c230ac2a984b909de52e4277828f003e126430083c100ba159497684270c420b44697852d0fd21e0c40c8ae11856154c24f84b911c606b42fa82b7288913be00f84990aca0a3c976860107820174213862105a234bc29687e90f0620645708c2b0aa612e424f88e30ec2342c0d68f6f024607d424984ef1d01342e15a8bbc8ec31b1c09391be851f0284147449d90d61d84487428f8cfa127400f84cb093201742b2828f11c60b341e0866504564a54948852d1c4e4a1451b8c05292d15962b286831a15371e02283fa9a171264685862100ba159460789270dda126416894449a1719f42b249ef894a50c22b2c05d09320f0400f85650fd627bc31082d11a423bfc3e38817231e2b824f7c0a100ba342c2b284990fd61f1c40b8ae11856007c16688e31b8e516c09389ef214e0cee0eb833a93df1bbc09382cd13de4d3c1578bff0d8607541424d0b893202840484879885a40bc0d545658932007c21385650c0318841688d0b1266024c7b745658142127600f8499084e2e4c2658878893315941e0805d093a1e0c30084990dab2b8463e44998ffa30ac24c904a8c031b5430086c700ba12742b283c11ffe314e3c18c528c031274341805d093a1e0c1e08de90c02455c3e3881b15ae2b8471187fd18560f249cc85570ab6138451484a50a7128ae00f93628c0337a402e849d0f0615941e080e901ea3b2476c8ad715c22b645f587fd1856295468781870aae156c8938931094a28ac51f853909ca1384664954d273e16143008b7f0f661e8a76cc0f500ba206c75b87bf1486449c6878587274225f2764c56501d21b546f48547059e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dac3fe8c2b04e609dc0c48185051e030c7f942ad855a0cec7e382c70d8633a2156c05d0db21f9c356851110de4b545f387b3154a30ac68e828fa20e550a0e6c50f0f8e49d205ec169036502ee5bb954c80b719e42cc8a810c221e84a34401f851e007c02e80bd00b61e0c15681cd0cfa18843638905024e159416b87eb10322b5466c8f3b0175241633e87830a1a43fc48241cd80ba016c3c180bd051e007c2168129039a057c29587eb10322b844aa910f20f10cd62168c4b1de61134641849f0972238c1bc42ad80ba016c05e801f055a143c3e3867d0c420cd42138c4305b23c8219ac05d055a016c3c187c710362b5466c8ae11856255456b8e230a1e0a3c00f815f0a561fac651950916fa27bc2a984af1a56275c52e8a2b0b0a161c19542ad80ba016c3c1828f055a0734691947c839b02f44a0801f03990ab605e89410252007c216828f055a0cd2054c2330a0a02a413849418cfa016a36ac52f0fce23e447b9029162a4ada02dc6d51282244c02d8f9c82034fac7cf405b82020174147805b1ec602f436a894112260284366812705a64e1a4a0c0bd051e1b5402e81010fd614ac0af805b03361b1c49089410aae432c5188a370ef2306466c8c052a1241e46a283ff14be3cd24a0c6210a1a049c76046d580ba04043f5805b1e260a3a080c101246e02f4147810100ba016c00f852f0fce1b940cd86c7124215942868557146219fe5f99116833702841ad4101803e02f4213805d00b6143c3e386d50cfe1884690810101ce3dbc0c5819b0662250474d855a928328cc51b8e23180a0f2440b837d0fb2351a080c05d00b61f1c0808a37180a25fc40b426183c601dc2c3895682030a3c02e801f017a016c3e386d50cfe1884a108d2105b2098429085270a1e109c2ad8e81095a29846958a0b139625fc40b8ad715aa2dac7118beb19b227dc08081af027e2e7449d801127aa28ac3e689409457184497985c28203305c05c810093ef27dc33693d493ef1c5c3e39031119e0be43cf83c48203272c4f387c7072619b41e483c527aa0404469873705f125fe02e801f051e02f402d87c70daa19fc31094211a420b64130851d0d76246c3ec8f7b0bf109863e3850f0aae28cc5188a3717d6322c6028ac7102e206c7b294690fb21f8c3bc8b0d0e3627ac4e782610dc229fc9ea81bd119e499c3f2c233114d0986130813f173a0a8c15280110462078c5bb426197d6388c3e38427035e305c05c8d0b089e1f9411988a70726233c13083c88fcb38bc15181010de3056c5bb467f8cfe02f414786db00b61f1c287801f0fca049c37847e5a5aa1ab43c7ca9d154a2fac61588d30aae156c22b85270a423142378c01f017a0b4c6e98cda8dab02f4147801f00ba1f9ca3389b10acb049c19a41cd8252188421681cd01264d8a19ac62105ae069a02dc0bd00b60244094801f085a393c05086210d8e24848ed8d5480b702f402e805b0fd60a3c295815f012204a400f842d066a155c5188a371832301483c881706fa510221cc6e51a8a14cca244335817a0a3c28880a1055b188436482d7051206d40d880d91d9d016e05e8129003e10b4a0b8ef316c6113402d8c8326f20bfc2168ef316c655ac60b8334839b517c5e28b9c81c319e454040bd851e03840e680bd055a30ac28d8dda855b01743c186d4817b0384341828f039a0ab48cb830b017a00ba156c05d051e07340708783055a00bc7568da515be31f2156c28f039a14ac0a6805d01c2007c28884ff0a160ab457087fd12aa30ac7c48ead10ee42646698d2b017e275c1fc83f30fca0caa156c05d039a4edc07041cd8872038414781cd0aca2b843fe8c2b24aa425407b80eb055915960e6843900ba03843c1828f27f6206440d878f029e1f8caa6893f212a28dc61b8a011442061a0e6c439039a01740708783051e141c27d851b15c24fec40c881b0f1e35240a787e3030a24fc61b8d2b146e426228dc4fb0a0e1ff461590991a56282c73e8fcf144113bea8181848873038434181cd01c20a3c017801f084201743c193630662025c0a781851b4a2b7c40c8cb90fc60f0440d878f10e21c9402b43c1898a42920e6c05d01c21e0c1478683039a143c3e3917b103603dc0758ae10ffa30ac84a82ad98b201cc73e41cd80ba038414782ad017a0c2c426917b186e1efc3d98a37078102f6147814f00ba03843c180bd22f6206c5708ad50ffa3364687818700fe334c06081cd0fba166c30841cd851e0174070878310362b8461590990aae14842ad84af19ae2c4456b8beb21fe0f044538cc8817b0a3c0a7805d01c21e0c00f87bf0f6602f42938521078228cc51b8c37180a061c40c8eb700fe1f8c0e5893f0e3634ac4e78837095e0bdc4af867703990f06147814f00ba03843c1909514ba24fc3f1858510322b8456a925519b2553c30840bd80ba03843c1828f029e155c61f83bf146228dc039807f191630146698eb7017a0a8c3708aaa855b007c070851102620ab433e86c905aa2fc40eb82b788424d8c1f0830110e10ab6147814f00ba03843c1852f0dca32e415b8ae10d920b544e282ad05110ed62e18610875b29fc69581bd2a09038614780e10a56053402e83c1075a465c2ab8c3f01ee03ac5188a3700e613bc4a28c19180a5424a34881b10321f0c90543ad80ba0a3c07083c10aca14ac0a6900b09f6) (ReplayFast.packedGroup 6 0x30dc6028bfb030a061c9b786f7002601c4aa6811d16ee255e060860e8d4b017400f86db029e1a942ab93751206148466b9591141647749b7807d00e2255a54ac01f00ba1b6c0a786a509fe142c8778d2b152a512c4b88ae115aa1ff466c8185030e391400980c1021d1a9629384a1041a319451886a5191640ac0f682a4952b01743ee850b09fe29840a786db003e43bc50591dd2a8601f4038881b12af2ddc5708ad515be1ff466c8bfb030a1bdc060895694c3053c36d805d0f7e1ecc3108a61152a24fc5bf890314be28c451b8cd9186e3914aa78184952b017400f94ab0ede2b545f38cd9023a1852530c05d0c421ecc3df814f0db6007caa6959114be240c5188a371472336461b8bfb030a1bdcaa78957823a183a481c20d0aae4dd484946218f661efc36d88c709fe142c37b8aa5153e30ac602820d1a3513560a7805d003e14bc3f39467276648bc2d7879326a60476328863b2055006e00d811d05a21aec00f86191e0d047600f801b0c32017408e862101f61aec46b81cd09a9235e376891b0e1107363e387e7039a53aa310c62100ba007c30c8f570d92248448d85910a1e1f1c3f3881715ae2b8456a8e230ffa30ac66c93091a1a27dc9b8462180ba007c30c82cf0a822ccc28787c70fce205c57087fd061e03ec93a8188861f007c30c9176823b017400f801b0c321884187811d02161b1c26ac9211205042e2889339146e30dc085411d823a135446b4905924243da46bc01f003647d208ec421003e173408e816d072e4ddc6708d3f0829135602e8421003e006c30c85b70f22131c5b18ce124a21d7c40487a711ae2b4c0b7833109a9235e00f801b15c91e4600f86190842120456993e8861f007c00d8619061d188600d833b803e511a085cc050c41030ea6f85cc8037030c00f801b0c3a042c5c7857501423ec2085c0a10036042c19d886e8037017408580c30fb2007c050801b0f22235c4a0850f0f8e255c40b8ae11856156c9ba855709421384ad5410b821605ac00f8bd88b872a54564410b8b86028436c805d01861f6408589050a221ab496a9285153a2b24291852902124eb462849058db2017406187d9003e19044828ac90dee1a9481586530ca22b04478889f117e205c5708ad5185633648838a612aa12b065948ac116492b265528a9f158330ac60291072895241632086d900ba030c3ec8a950dee1a844824a958a1613fc5528a9f18563014a25944f0a52335a4bfcaa5153e1ff4602887512fd030e05080c293ef01ec07b81888187030c00f89f70676151c00d8a2b8c3a05ac0558f42803728ac19d88d70d5a1f1c28680fb0036144c519912d09423cda515c33b11ae007c51586ad0f8e143402e801f01f62b243538ac114bb28040c2814b27c51a9e00a8017271e09da19dc01f0d4e0cec30e816b01560b340d68f6f03ea08ac2649076867701743f386d91982143419d80fb14ba30dc6d28a3715be48841474a5d8fce21d40c495430f6e49d2353c01f0d4e28ae0b58ec28d4f1b6402e87e70a1a007c07d8a2b12f625e461b8da516d6336451b8a9f15be156c2ab86f72442148c29486a718a240ac22a84530ca209b481989aa945703ec02e87e70db23304286801f140206140c4814b27c649d400a80170f6e26ac5198a6f153a2c8c2ab86f70a461a9c81586530ca223c4aa89529114926ae5b58e2304da0f0c27389aa93ef007c061805d10de1e4446b8547128210f44ab837d22da106c096816d04ce003c0ea92632299255e3e3850f13ee21d44bd8c371b4a388c51b8adf12ad27de3e3850f15d625fc56b8ae11c462fac61583c526ea156c2ab82e9094256ac27288cf11961a94422497fa44a2b1cab34957878a156c1ab881a92830b1c05784cb13b61bbc640479190de19043c886cd120b471c89046b98c762a5435c48b1954a2a7c3fe8c0510ea489491094ab0e3521be163801f0c3a02ac093816b03591e4602e87e70f8e205c56f8bfb15aa2fcc66c8ae10ffa1b6443a86f714c2417c329865111e2227caa846418996436a310c087158e52ac9b78d0d0312449c5bf45c38142188494440c38186170c050862191ae1444356805d27fe006c5198a3714722dac5f58c0517f60764a55936f2ace4b5449f82390da629fc320863f04e23174458401b80ba235c28886ad179a156c9ba84772b56138c2728621153a2a7caad8b6b17d6410c602827303b2233400d95670c9a263c0e846218d5a007c96a86d32056190431f93d320d1170e06180a12511030e05086d900ba1f9c00f810b018605bc0b68ad304ce003c0df86ad0a2221bc96a8be70f662a949e78c2b051d06fe163914d03aa4cca085c01f02160ab405781be855b024419d805d0db21f9c00f877b0ede0ab440b8ad515be33645f98bfb0dee1a9c81586530ca223c4684860d09ca51ac3ce86ce855b024419d805d0ede1dec36c87e7003e015c3c98791055a1a9c81586530ca223c48db860c855b017436c87e7003e1bdc1568a9f153629cc5f9861311e223dc0a5865f0a523f0a19dc05d0db21f9c00f8be710321a9c56a8cd917e640ac32986511a1223c430a860d0a4651ac0a28b0f14be1e742e142ad8db201743f386f717ce2a7c3bd876f14e6301430688170f26015a061c05d01221b643f3801f055a039c0988ad31cf2144443792d5007e2f9c3d98a9d154a)) (q (ReplayFast.packedGroup 6 0x30dc51b855b093e2af461288af10d61b044dd872304a61e9c34f46ad800e3922334c19b055a017400d81510fd6143c3e3881715c21ff46158dfb0142061c2ad80e701f601b424f82c7258239b20cdc007003e18640cd42ad81420ab231dccb30aad0ed663e835394ea1842156c2ad0d860d4c36042ad800e0ab49478353876a1444356805d003605443f583530da619a46fd83bf1d0625ec29281090c762c745b584ab00062f5c13946698036054402e87eb06a61b4c28886ad003e03d4074863b0aae30fc5198a31146e01c48158beb183230145bb863f1fb918ee28886ad0a4a147c08484ab144a335c8348b111d7e3fdc7ef43b58a22017400d81510fd6007c31d85250a3e042462884551eba25ec5198a6f15ae37ec0c3959b18fa2b1c40b80e910ae1efc52f937b076918ee61f83bf002603a426ac01f0aae30fc51893e31832371a156c007026246b440f424b861614448cb419b8d76235a0c9c0ad176d001e00386bb0326092c0cd805c8497001c35d801f0326187400d805d0496028404884371ea1092e0c980a10c81064e02e801b000e009c15686c90d8e18ec19d40078e4e1b9400d815f0a6e01743f4824b1162064c7ed8a31191630645f9926d03fe2df474a907907f654248a48d690192079c18d9451262a2bb451e89a5000e283c452823f0f7e19a20c9c8b104961c9c0c984d50036007c0568bb70b0224140938790920b0174372815f0a6e1fa47cf8a311916306466c8bf303fe41e41fd8617229207940f18f350eae461a3c8c01f0c3a02b45db82d70f2206b2458c7270496017400d86e502be14dc3f488b11fb628c46458c1917e649b40ff907907f645246b484e70192079ca28879f15da278c1c848b189aa04a400f81930c3a02b4a2f8bb70f23018c8a3424b803e064c26a861d0036017493b824b05b202ac3c88437036a06cca9a915d08d91e4600f861d05b21c2c05584cb215e2ef40338f6f1e4d1c9e00f819309aa1ae630e86a585a23c1a0c9c05d09aa066c00f84d50c3a006c02e8193014219fe7a884370c83007c056861d059a132c5e790611ede439a0c9c05d003e135430e80a103251356156801b004e007c02e833b09aa241431dc1510a5a1fa45e68511146228dc8658c3f077e3064602807b00de03a41fd8ac7102e25143a687270e35135600d8027055a13547f842ad80ba006c29684d5004e1fa400f81510db20284320843b0d4a0ab4458900b0dee2b9431d8b2507c6194c81542ad855a006a320c01b02a2009c33f864089ab006c013805d0fd2007c30c86d902a214b426a8a950142402c32088b10dee1ae443a8979186e369460c8a3715be41e45b08e2689ab007c30c84d50142017400d843b003e054430c80270d4a0ab61568f708d4b006c29686d900ba1fa400f87910b862b0226ac01b003e054430c84d5014219fe00d852d0db201743f4801f0cfe29dc5528ac08cff255461594b707f5135600f801b0c32009c050864085bb1ab47ea401b85ba007c00d91f488af246c00f86c91709006e02e801b0a5e19fc37287e705ba115c26a897f268a28c45f988f7113a1b1c49088dc89ab0b7449086c7003e186409484230e022d2c9a88d5519124474188942288af19fc22b812709a9115e22b87c700ba1f9c4d8801a89ab19fc22b897f0f8e143c02e87e700361b94297801f05ba186416b86a51fb6523c5198a310ede388c6458bf311ee23e444f88a11a76550c64889eb09aa33e405c823f07260a841e282e52629135600f84d492ff007c16e8619015a25fa22bc67f00ba0b7400d824b0e0214bc7ed8a3119b2115a5d4c4230252007c8134457884604a400f95af08ad2d6e2118129003e186416b90132a691c0600f8c7e8cff017400d852f003e0b7430c867f029e1b943f3900b0d922a544908b5b0e121c04572c05d186e4554a9c4701964a28dc8808700952b143c3e394bc8f1f27941c9467f80ba006c29782dd029e1b943f3878f0d8e248401781850cfe25e23c7c05d0fce006c297801f05ba18643c78e5900da1e448ea85ae8f2329dc66c8c2b15aa513ca25478f803601743c7806d1cb11e3e16e801f00ba006c29786190f2216dc24f85810ab233742d74457803e187402e81af027e05949b0911d1e150b76050805d05ba1e3c22b801b06b62a5491b86db19821f74a5a4a95803e02ac30e897fa03a3b0a16ec78f003e115c30e801b00ba04a40c9842305ba3f0480881b48f1f115c05086a5824e007c30e80ab05a6135680e81ac88af028400d86db09aa115c4268c37153e4b5491b44578036135491b8a950036053c36d805d003e143c3e3845712fe1a9437b8761902e04749638ad488af2a5400d84d5029e1b6c02e801f0ec22b1c3c78457146228dc6458cd9186e28040c2818701ee4f8c08e80430c1e0a9414f954f0a4243d222bc05d00362a5426a8761158e1f1c287814f0ab6155c293852118a2115c2298ba901d62f645728a6e97b3017454a801b0a1e156c2ab85270a42314422984570db61e3c26a8761158e053c00f80f701d62b944bd89bd030e4f8c08e80430c1e0a7c87a954e95cb1f1c7118beb078a54ac465478f8f8e143c3c786f6952b006c26a84991c9229860a786db00ba007c5308a950d4a205c56a8adf159333645fd8ac18c2a047437b46a5829e1b6c02e801f0d4a28c451b8a3919b2) (ReplayFast.packedGroup 6 0x4e6a10ac0a100ba001c10a87eb04b30cbc3b5877705b60974570881704b20ed6003879327e22dfa12cc05d000e1fac16d825d15c2205c53b832f0eee1dac0a8801f0c261b4c89e8a4b127e16243ca804700a6061c12c83f685b701743f582db076a1b4c22b43b580ba1fac33f8a7719b21ff456a8dfb0182196a1a9c007003e42ac2928a31183252341fc87951a25097602e87eb000e007c61590ab02a21ff44aa8dfb04ba061a197c15100ba1fac003801f099a31f457087fd12aa30ac6fd90ab0026097416d80c127c601141fb95410f4251247c6954e84bb004c02393e3011e02fc4b083f713a2327210ac01f015e4ddc892816d02de4f92087c0070b02043c197821506a61a0436d800700ba1e1425b825d0fd60e76295941084bb007c055861d0b76088421182d3035e04fc06e825d0c1d0d4e10a832f021e16ec2c080a1003e1874003805d0f0a02ac1669297035a1fac09f83531031085610a805d065e001c3c2810f0b76160436d814f0c1e29dc66c84b70ffa30ac56a81850ab6206c310802e842b01740038581021e16ec1978785058a028410a42c58fd605441da4215800e0cbc25b805d0f0a043c00f85fb042a4b341ce806301ba0b121cec01f083e0e5c3d78f4c858b003c3468adc842b0174003832f0f0a12dc2fd810f0b02007c2f585ad0b5219a4966839d083e0e5c1e786930d360b04a1782c50b1608545c14669821e17ac02e8007065e1e1425b85fb0b024b3420e839d80c61a4c34c858f0ec60e74488892d11b917ee28e94830a8d16ae00f868d26a10e762dd800700ba24bc2d58de4865f028408785bb0b02007c057832f0c3a10b4a2f8177036a04fc03180dd0db60b4c307817904bb447412e8cd928750cbe1ce8581021e16ec16d84211de6312c2269125065e018c33445ab80ba001c36c87e70c1a29dc66c8c2b1536296c867439d821e16ec2c08007003e1b6c0a7860f14ee1ff44268187030a199c009917112ce25d4047800503350b6e02e8007003e1fac0a8861114ee33643fe895518562b546fd8187215631f440b80130ed61ddc15b80570f2a0fdc022808f065627444b042b7800e42ac02e87b3142a1c6c66b90ef055b12bc2ad410f81420e741568007096e043c00f80ab00ba17dc2bb90e7185a2ea2087c2ad00ba0e740038785003e17dc2fc85ab0d422b6c0878b870e421b04497868b0d1e241a087c007055a12dc02e878501720adc3f584cd18fa504403e807115c2149428f8b7712621ff46158a0b209625b46fd8509021d0ade02e8007055a1e141ce85f90d422b6c2c082db056d0e7600f85a90bf60e7415646698ec6163a16dc6db029e3bbc16d8aa5153e1ff4539895703090e76003805d0f0a1b0c36085111aae28dc60293f11d6d0ade0b682b685b71b6c0a792db1dde3404552807d0ffa06144268cd2856f0e5c0068cb51c810ab633482db0b02007c2fb85f90aee16ac156800f170e01a403386c30d1e1ec41ce80a11c7e321475242ad8d42017439387eb055a517c09f81630db6547c37b42ad81421a8415b86db0da60ab2334c0a10cd11c9e00693628d5b10849ef4669803e16a430e82db0b0217ec35082b70db61b4c156866900c605cc9b1466980ba001c26a866902a21c9c22bc15100ba001c3568005018203340c28979186e369460c8a3715be0fdc85588190e9a0cac3398cbc855b017400380b9055a04fc06c816d0fd61ab43088a7719b230ac56a90ab10322224339855b15024dfc83842ad817201740038457055a054435687278c2229dc66c8c2b15aa42ac40c88890ce6156c540863926fe43bc36646ad82a2001c00f865b15c21ff44aa8dfb030e004c33993e3182201143d083f68cb701740038819156e205a15bc05d0dee2a7c539865b0cfe388426282b68cff1fac0a8861489ab135485d46698fd61354634465b80ba196c09f80db0c2a1fac21083dc8cb7017432d814f0c2a1fac156c421055a342a32dc4570c2a054421085470cb5115e3f584211ca10b6e16d8681000d0b6e22b805d0fce1b642c08007003e02bc16d842d28be3d440da813f24f60b4c9b08a7719b229cc4e28c2b15362c9432386f71a12098c320c8830aa90b6e22b86d90b02017416d864119b217e454d957a85b7115c2c0805d0fce1b6416d85f888af001c340801f0c3a16a402e86d90b02115c3208cd915361bdc35085fa8c831f9c2d78615027e054489284d5898a388222bc01f0c3a16a42c0805d0fce1b642fd82db8d421bdc54f8a730b5e185409f815108424494156c2fd2845066e009810e803701749a0849f21b5001e003801b0dd2006c0cd8007003e187448d8d6a8037028402e801b03361fac00f8091055a0b6c0af86db1f3e28c45648a3885b7066c048801f0c3a006c33f805c855b066c00f80ab0122017400d87eb0c3a049c16981ad2a6a04fc21b8641099614aca60419b800e007c0cd82ad0142186469082db000e0ab40508456855b066c00d805d055a14ac3f58151109a25e460c83fb1b4a2b7c61b8a37261a31f41a894b6855b135415686ac89ab001c00f8619123653d2156c05d0036066c29587eb152a054436d8a61055a465c61f863b002602fc26a42ad8a5613fc2858253261a319451b88c72785094e628847908f64a720cdc0070cd2527485386ef1f42244c0cd82ad00361ab428680fb1bf6))) (q (q (ReplayFast.packedGroup 6 0x21fc137855b0b0228c466c8bf30c1a5494478432f800e199c02e8adb19722b8461580fb0ab63dcc24f82c723610b6e2868fb711a903eea038a5080d3148c66b4057800e0174034877700a6007c333867311120b6c02b850d01f60ade88c855b146628dc7118c371402297400a801707860f343ca89aa80af151c02e8053003e02bc02b82b70da228dc10a8a7f180a0264ac88b2f102d0b6e03480071112199c02e87770ed6014c36c87e72236235428680fb223249d43db893f22790966811826c80d3014c02e800700d2206457087fd140230ac56b8b6b04b20adc28680fb0ab6155c0c28189094a12bcad5814b19be138c13642b78a8e007c057805300ae1b4410a849f01323edc2ad4259800e199c02e805300d220645708c2b0ffa2b5c711801f15b61a8446a850d01f64c7489e81890a46279c5c68a5c842b0b1c4ed8c8081333214122821f050901a602e8053003e02bc00386670ce601a4368860b14fe56449fd8ae10ffa30ac0c280fb058e276c640849f190a156c122850f166101a600386730cce01743f387e30fba014c00f80570a1a03ec55093fb0f862b5c57091ef1c461ff452e80170799015e029801f015e0b1c4ed805702da05bc00790df229a075424f82af22360a1202bc6ef1f8d014e0038053025204c402b8069109a199c3398c37096e28dc1068d5b0ab501a602e800700a6039c09480570f0a2874050800700ae12dc02e805302521e14569803f0262039c03488191c7250445708ad900fa1ff44f08c2b121a06142ad814509fa142462c8b771a562734a03848326fa107a034c05d0fce1f64003805300ae1e1425b85fb15a605bc00f8099042a1c9412c83d11c8201a4137c007003e16d42f68dcc84b3107420d833f1ca90856003866700ba564489e800680af014c569803f025204c400380570db602840a7884d0cce19cc4bc8c37191628dc54f90990dee3dcc5408d3326fe0a942ad8521148d015e02e805302522b4c01f80e7000e007c0cd87eb02a237ec0508979186e369416d832f1832336451b8adf0ed61ddc8558817056e0ed402b86130f2a1b4c78883f683372b4c00f809b066210840b78467021f108467090c10829014e08787d900ba001c029819b0f0a20645708c2b04b23ee4050801f0c3a439c00f857704290966087801f00a61874211956b07ba33e420781ae8337028412c805d021e014c0cd801f0c3a10b405681b505a652cc18a8379093e30b212cc053079d066e00f861d015a517c2098b9d05fe51fa029c10f0fb2017400382590f0a206457087fd0336014c2668dfb00fa01c4137419b800e1b6c333819a84b3043c02e848f0fb2001c0508258891f1084087801f07c20f747298e6926c60bf4180840b081e0e542e684810e4611343af848f00d5085600f861d1f5e4d42087c215021e007c30e8e1d000d0f3e00f861d015a517c5ff85770b5617da10ac05d000e085436d814f0b5a1e1425b86670ce6066c5708b011f0a52ac40c881b18fa16a4399936f005e06144be8c3713be28dc1e7835f06ca0834579804510a116b605082150db6017400386670b5a066c3f5832f14ee2b8472288170ed61ddc1da45ad803e02bc10a86db021e0174003866703362ca42d6887f0b6a15d49bb84570fce14bc47c45ad842a1b6c003866703362b84339805d103232e42d493770e4a115e41090ba833701740a780070ffa30ac4268187030a00bc12e8a4f219e417c54f8c0503362b1c162c76b0eee1c6a0cdc05d003e2f9c0cd87e3008e162212ed09921de0ab48778df519ad066e02e8a73180a183c75b80c112e6066a10ac05d000e08543c2825d0fd6054463e8c7515c201f403887fd1bf609be02e800718fa2b844aa81510fd6007c3338673101e334c06080bf058a0fdc3ac8d3084bb0854029c0a104de097400384b700ba1e14333867308ae2b845808f85103252ac40d85a90e661cbc4458539146a277c1e7835f15e6121c02988508a7312dc6c6855b0906136429c88691566289a22bc0070ce6199c137825d00ba1e1425b801f0ffa2784615855b08ae20645f38ad515b23364486888f0b5a052c69887150eb21d541af83631116116403e88c519a116b602e80070f0a31d40c2807d00e209ac669445780ba007c3f18609030e01c4698426f80ba001c25b87850b5a504440c8ae11856156c26c89e115ae2dac36986d90da219cc37a84570c7204fc0a2814b047244bc4a2841f048203d4010826e8b5b182c02e87e30da61b6400384b70f0a19cc53f89692b222bb422b8ae11602206c39783cf1116277c4348a350906363222bc6d3000e19cc31c8a2d0db21b4425b87fd1856061c0c28d8d0ab601b403e807109b2251429c80e908ea0b1c838912f103e09fc157822484bb001c25b805d0f0a007c12e881915c22b54333867313c2336430a888f029618e44a2807d1c7200741b2425d80ba1f9c3f187dd000e1e1425b86670ce6097409f81450296115c570881b0b521ccc2d6913d18b201f407a909d031116b6377912e8b5301742c5ca812a99115e25b89e1185636342ad84d915de107e1af836508fe01f429c8c591451097600386730cce01743f387e30fba12dc3c2825d14ee2b84580860f14fe25a4608959115da03040c2897d13be206c1e7c7330e5e222c434848706bd097600387fd030e061403e8071101e) (ReplayFast.packedGroup 6 0x12dc01787eb073a0302017c02f00a60ada05fc05d000e1e1429787e7290a3632029c01300ba001c3c2801b0d92007c30c870b0e120b5c16a814f010e02ec63a87e7122d00be00d8b5b056e053c009805d000e1e1400d86c9003e1864385870905aa00bc043891718ea061c8ee8c37146e0972009c30f00a6006c003823b0026039c093814f030a30dc51b93370a5e1ba2009c23b0da2014c187800700ba006c36480130a564cdc5188a371916306461b8c050fd6057c93683f9045e02fc1dc82d70511004e11d830f003615940a7801307521ba2009c01b0476159400986e884770c3c029801b0d9208ec07381270262001c00d814f0176061461b8a37266e14bc7ff423b80a60c3c003805d003e006c30c82590a564cdc5198a31146e2fac6458c1917e630dc60287eb02be0fe405f950905c24a941c083b905ae08ec38787c70a1e523c3b5893f161a2a4ca3d864484771b9481482a304761c6a1dcc7eb077237ea05fc01b003e02fc056842d05ae54d205fc30f00a637ec05f88771a1a334a12cc053061e006c364801f0c32159412c814f075202ec48b8708879f007c00d86190aea355205dc05d000e12e4287855b146e30dc60289f71a1a28049fd80bb1f290ea6029830f000e017400f801b0c321b9429787e72a7228dc99b4013861e053c02e8053000e007c372852f0fce004c99b888d0ed61ddc5188a3719b22fcc61b85af245e23dc686879d1a25096600d85650d920c3c0a7842100ba014c00384b9003e1864384802f122e096403685cd030e0e5c61b8da5146e2b7c84c93370ab62b1c28e85210a1653ec695876b0eee24fa12cc01f0036186412c402f80ba001c2978927266e00bc82b430f80361bac15bc01f0036186416586c90e15064616582888183006c82e405380361b2400f8619015e030402981270bf2007c00d82d50c321b24349870a80a7017400d801f0c321b2488980070322249c16a870b00a61f9c29786d1029e2b9451b8559093e37da0c8c01f00361b2430c82d501ef1ba438540c1803e02bc00d82d5018210b4a9a40c1803e014c00d86c90c320b5438580c101d7009c37440c1803e02bc029814f00361b2430c82d50e161b4421080eb215e160430a805714ee0de43748c2b093e47aa009c05d103231d45708ad50ffa33640c286130c2a004c060804719a503ae00f801b0d92186416a870b00ba1f9c3744053861e006e05080f70db60174029801b000e1e1425b911b01d606441d4850d0ab628dc60282b68753007c055861d024e0b4c0d6907f173903ae02e80530036001c3c280eb15c20ade3339225103219cc2c540eb800e006c25b80f700a61ff4615820d1b1a156c6b085210a0e3e1c5058d2b00fa01c45bb80eb2a0d03de050805d00a6006c0038785096e03dc15b850d26c90ade029801b00ba03dc21b8007096e1e1400f8ac30fd631f42668a1d28222b8403e807101d6149428f8c2b16ee4c442ad411795c230ac6b040f7800e006c25b805d00a61e1400f85fb01ee14342ad8a37186e301491294ab26b21c6c43a8a2a81ef014c00d800710de45d4366811721da03dc1e74117800e014c00d886f22ea07540eb91291f8e1bbc07bc05d0036001c3c294f915b5006e00d80f7022e064602e87eb02be014c36d852b03223e7c2868a31146e18ec66c8c050702196c309419180ba1fac0af80530db6007c30e8007024e54e451b89c10cce19cc6ed909924da141c5064117814203dc213801f2a1e0b4c00d8053056e02b42078191084e007ca8780ad0c3a045c7b7818b06621b041d488051f1d0ea620e8d4707522e9c3d68e308323007ca87861d032206ba207c0070ce6199c029850d00ba519c87f87c30f6e1dac550432f9842184a07bc0a100a6006c003814f01ee1434426900b186e149c29086670ce628dc2ad8a81209103de00d82b70db6001c07b86670dee19cc61440f78036053c36d805d00a6001c00f8aa5153e1ff44e28a73180a28040c2818727f603dc9f180470086500430a829f0a42553416dcc91047d0ade029805d000e199c8b8867304ba29fc51b8c0527f656447ca426f80a2344a12cd1470bf200347bf412d848e22ac34f401b8142006a02bc3310666163a00dc01b025a3dbc0fa812300ae007c16680af20c2089426281de825b006c00f861d21ce007c2bb861d1806001a02bc01f00361874003812721ce15dc601401b80ae014c00d825904de007c05782c7025a07d46eb90a72399096602b805304b209be286826e84b3015c029826f1f6e0962137c05d000e09bc6fd8a1d186e2224900426f82a201743f58053000e007c07b80eb04de22246a7855b27c628c451b8045183230141dc83f684df001c339866700ba31f45708c2b210d096640f84bf21b5006e02b852d00a6001c0a8900b0036222443f85591a060f8a02bc057000e222412c4057803e0cbc1378057079e039c02982db056d0966197826f00ae0f3c073805305b609621e8c01514b9096600386730cce0174029913d1502096451b8c0510324fecaa6425980ba001c00f855b0aae129425795ab09c613841e89591103238e46d58ad7028a052c5b5825887a3014c02e800727f61f0c92443cf8a8e04b41dac1f502de376202bc057065f007c21382cd034909be02982db00ae01743f386d9003e02bc00386670ce60cbc3b587771112)) (q (ReplayFast.packedGroup 6 0x1c3f580130a5a007405f80e30dca057c7dc8a31191630645f98ffb03423a5483c82791ad2352c3cf856d2a262292071c01b01c602fe00d86bb00ba0204003801d0f0a1fac29684b7002614442a98a37180a204c3df8a3117e6249c05d801f003618641f787ef0cf633da00ec0810a5a017400387eb0026006c00e86c701d202fc2868553146228dc60c8bf3180a0b8407a86e502be2df46b48d4b2a12545a07ac01b003a038e36380bb01bb007c35c40bf8036007436380e9003e02ec05680810a5a017400387eb00261864094842d28be02fc0d285f9027e0b6437285bb01ba15644468179146628c401f8c8b183233645f981ff03423fec83c83fb0c2e45246b48d4b03ca0a5c5d2879f208a344c6dc85091076038a074c01f017602b400d8619000e127c25c82d9177a1c2c0f086d1017e0cec040801303fe32347cf40bf803e02b400d86190252516200ec01f01760204296805d000e1fac009801b0a22249c05f8553146628c45f58c8b18322fcc00e86a1230a1714372815f221607fc6a583fb10be013c195952113a61efc507401d81020174003852d0026144400f80bb124e02fc2a98a3117e630646458a3316d61fac00d86190b8a0fbc3f7815f061e442c0ff82790a663fec6b48d4b07f610b442f81e31b3e2e9444f9045003a0a5c78780e385ea257a05fc0bb003e006c00384b90d760fba05dc0bb017e038a05dc01b0176459a071c0130102054402e80070fd614442ad8d4f146228dc66c8c37180a37ec63e8b15158e03d4074876b26f62dfc3088a5f2a9d02fe00d80bb017e007c30c80070972464a05dc08100ba001c05d8785096e4d0205dc013000e02040a8852d2016009c00f801b0c3202ec0738ad30a92026c25c8705181d02ee009800700ba02040a8852d0262006c36380270fd6007c30c85f91c1a16ec25c93370a924d045188a3701ea03a43b587771832336461b8c0507f618443098d0d102e411432c8352810302ec040801b22cd02ee003805d002614440718d57146e30145b4801301c614440038d57146a277c25b80bb0102007c00d81290d764d445a58b9d171e02ec2118129000e01743c2801f003618640d7806d19f20d8c1cb901881c702ec040801f0036186405680e322de2e3a071c0e30f8e02ec21380130a22001c00f801b0c32042c0738f6f02d20cc47f78d4709720df49a6410b8176109c00f80ad003618640d786bb26a22e72071c7010177020405d80bf8036004c426897b17d630dc51b8da515be459c003805d0026144412e8bcd158e42545888521114e3324ac892bd0e3502ee00d8081017e038c35d80bb1ffd038e00d808122ce001c05f84b900ba004c288855b146e30dc6028d0d158e038c58a88190ed60962071c05d002602fc085819b0fb21f8c071805d000e004c05f84b90a22156c51b8c05158e30dc686813f2252061400880e92b1e449c38d87771d6d038e0408a3a817f006c04086ed003e18648d5408181c6004c18583a90dca01743f380070a5e12e498e8a31146a28dc6458bf313be30147fd8d4b05c2043405f87b716fe048c03a808116ed048e003805d0f0a004c7fd84b31f361bc47b5410d80ba1f9c185852f0dca004c071931d14622fcc47b889d073a006c08686c7003e18640568427077206bc7b78123066251fc73a88de8773004c18586e5075214bc0718007263a28c46458ffb073a04fc5ce82a500221c1a071c39d00360434363801f0c3204a421185f91aaa447407183dc87530e7418586e500360434363805d0fce001c009801f0c3202ac16c852f1b6e543c213931d0f0a12dc05f8a31146a1f0c3db8c8b17e6277c9a88ffb1a9623e45ce8b7f10be06b47b7803f2912549c5bb439d86161b9402e87e7000e004c297884d12f230dc6d28bf3146e2b7c47c855911022062185c01b021a1b1c00f86190d4a01740038013061612e41ce850d2232156c03d806f146e30dc6028a01128a43421cec10d00ba001c18587e7075238ec0cd839c8753043402e8007061612e407383a90ab628dc6028f8507390ea6073800709720174009810d0fce0e743c28087282231d4294814b224e4dfa1cec01b0d8e007c30c85f9079e001c2108c4b10aa2f2a185c10d00361b1c00f8e0c847749d4a73410d821a0c2c187823a817b33e405e430f80261b9428c87c700ba1f9c003852f0972442ca47885d0eee452c3598d2484770c2c11d810d0f8e006c00f82d9017e109ca87430b8476004c08685190f8e01743f38007034a109c3c294851aad08ee009810d0f8e0174a7b823a821b01743f380070026007c00d8619026204a42118ffd034a1b942978511097215545198a3116d6322c5f9827911f223dc42f889f003a3c3c3df80bf18fd00760038da1002606943728ffb0cf629fc54889710376257c00e810c834b006c00f82d1034904c6098823a856f216c9c2423b8476004c02e87e7000e144425c855b146e30dc6028d0d158e500c58a825996fe449ca0d423b803e006c30c800700ba249c60741318026049e185814f0a5e45ca060c7c71c462fac1e488cb106e0c22029c233046243ea017c4fd0a122812009c30f000e004c25b805d005e049c09880e70f0a053c6d581850fba1f8c61b8da5146e2b7c84c8d8d0ab648942908507199d00be017801b0d92007c30c8f26805f001c02e80130f0a) (q (ReplayFast.packedGroup 6 0x7360e6930a860b001c287813f055a0b8c5d941cd800e03fc0e640f5859e4f740eb80f521bd005600380e5059e004c059842901fe005431881cd16650c0e16790df02da090c6724015800e004c059842901ca495c3c18ad716d6388c5f582f5000e143c3e480ff0d6a49147918feb29e601049818015032e316a17ac6bf237d0ab689484051899088e167908f030904c600387c901fe49a4a7940e5802602cc214810d1b4a2b7c61b8a3712f6388c085808902f21434050819a8167039409880b30026088c33e82ad0a8e338417081d7058e1b145f842ad800e004c072813103f63c743e480ff055a1f6440b8ad715c2388c5c087fd1d760614036837b05c60f1c1e680c509f614345108f4713d21a849408392855b004c05980e5026207ec111867d055a0b84489921c85c3001c28687c901fe2d7c6c58ebb1aee36944778730855b3c743628f468447039409881fb1e3a02cc12c8007059e004c11189170c621af45d042979242284212cc007059e248435e8b6e8447001c3e480ff24ae1e0c57094f324d21af42868f4683f7001c0098c85099614ec92b8ae1185638ac28682c7034b09140fd4131800e02cc0728013034a04c431791c51941064628382ac82633c741558ce112460b3c4138afb165646440b6819102621be46654191889a064468f41a581ca02cc00984cb0cfa06920fdc21f05050696003849f0556338407f8923059e2bec091850d0ab628dc61b8185027e04c437c90ea8263237434e8ce4825f001c35e863111ad03960038013021a369456f80e524ae30dc51b897b1c460224059813102f21434097419b848e03da097c0a1124204bc3658b5711c206466418e5c82f3001c3e480ff1aee201c2ad41318112127c5b19119048a028407b412f8d960b2c8b440e5826202cc00980e5165604bc25c891f21d104c60598013093e04be04491190142048e49186cb05964e1a07bc6cb032103963418e8a8167039405940e9a5e60e4a072c0070026143c3e380ff01d21f6440b8ad715c2388c3fe8c2b079a0b8c71580e481d3001c009810b0a1e1f1c07f80e901ee048c1bd82e3079a388c51981790253001c171850f027e2eca091c06d178605b40fd410b800e143c3e380ff011204348d08d7712f636947118adf100d03de00380130a1e03fc24f81a5234214ec265841b24ae04fc6d440e9800e004c28787c701fe0df41e489f31c4636945198ad7021a495c2658f1d01d203dc641833306d2048c2268303026217d207bc0f7000d03a600384cb01cb03a41bd40b3800e004c28787c701fe042c0948c83066202cc1718367079a27cc7118da514d228cc086812f1656104c20883052322113412780e50b76179c34986b5269d04be0978303225205e665b841a825f3384803841a8167001c00980ff0a1e042c0948331190605e44018b2b08261044392812f06f601b40cd844d089e02cc5e180b9000e2cac392850f0f8e03fc6bc8ebb1aee11dc4bd86f31a56388c5c089e713960f241e6839305f216f42b185e48167001c036850f01fe02cc3798d768337135c0598bc3049e039434c84f88167001c036850f0f8e03fc059810d234235dc008897b05de11dc7118c5f1d320f32097c013000e03fc287849f2342132c0d284d70f8e156c6bc8a33146e01fc7118beb186e0f241e68a01144227344f482f9072620dc0974179800e004c07f850f021604a46418827105205e422481a506f601b40cd81fb883614746bb419b800e01b40b6862f0335069624f91a1190905e600380130a1e03fc67090f1083604fc31789250e0605e41bd806d03372f0c59a8d7882f3338424f84d10132415c4c84129825205e45958307060a44a485c4179882e351c6708303225104a61b98375093e01b46bc410b800e004c28787c701fe0df41e489f31c463694519810b19060cc4199810d02463214226812906f60c14181872302630e94007412981d2001a091c3a307421c8c7159190821b001c0448eba8217001c00987c701fe143c1be83c913e636947118a331c5603de074837881eb1afc11140e980da3aea071c42105fa0bfc0358ce1225242f2009c0130842312c779844d07c201ae6418ce108420c0417f9129224a10545c7839707322024007875f03f60cdc1b7806a80371084625801a8027001c21080130c5e40fa009c0130842248c00f401380260376210903e817f24947a940bb800e16f444f8aa88027001c31784210026249400fce4d104d004e00f937700ba108442980811656004c413408186021d0a009d37719c2108440e801280bb15ec003401fa6ee006c00ec42116560c048d483d6803733842108013a0b248c2003c01b003a459c00d80070d76004a003c00700ba007c3c280bb01021fac3e38437102606947ec8ae08027004c288800700ba007c3c280810fd602fc0af852b1f7218ec5188a371916306460283fb1026526c18d87bf0e3624fc4f580e901ba1b848fd40dd8102057c00981a11ff60e4200fc01d0036459c00d86bb01ba0174009808128fa28c451b8c0519b230645198beb0fd6057c28880070a5618ec00f80bb015a006c30c80e30f8e523ca84838105c23fac3b5893f0b6e160450f8a7f0dc2185a074c01d0176007c00d861905b203da071c01f017602b400d861928be04a481040dd80361aec05fc0bb0036037200ec08100ba) (ReplayFast.packedGroup 6 0x24dc2bd8a6b0a5240e2304d00f0c2107ee21481fb0c11185e2c186df18ad18260099215225230ec83a45f98fe61fb4335830e83f7020400a8c85048a087c0fd45f7827e4a1a2bdc0071b4635bc49b41fb848a0b2c776419d91762ab2040c4290596004c0958e6522520cc40408ce108ce016437591d281030cc42149059082a2cac837805d1bd60202009c007002607ec0ce848f136a28dc54f857b01fa1aac33e80a10bd617b42fad4b70fd6054472b45ed800e1aac292861b26fd17ae2ab855b04ee149428f845518a115ee2bd81fb0b8b028418245b582a241e22bdc007002607ec0ce867d0f8a1aa405086650ce20b1c265906121be02e43f5881715ae2b845c087fd1f122e8c765448f800e30dc602848f0c96319c3e08f7728d220622b2c9bb183a2124a14419d800e07ec0ce86ab01fa004c2b2850d0cfa146493f897b186e2dac51b827704e6155c22a84e30142329a28cc0070a1a1aac07e855b223228cc51b807300fe2e0461b83a58af606120cec5b5074a07ec009819d0aca143c28c45658b6a004c0fd836b0b89067600385b5074a07ec009856501fe143c0ce84750bd6128c2d445eb8ab2331c5198a37011201cc03f8b81186e207c0c286a10af5067600384fb0a0e067461b8a370ab202846284565800e0ce42e282270ab228cc51b8565170230dc6638f89030a01fc2bd45c5800e10bc48f8dec8acb28dc61b8f890ac916d633e81fa8a33001c296891925d618bc64b8c1d1756130497443a5800e004c28c852d03f619f428f85250b6a0e9405091ad0b520d3c3e38d790b423f221d2c007123200a41d28a0b044e30cc32545b5800e246407680f901fe00a41d28a0b1a56089c51085b3186916b623083cc8b5712e48d045a98d8a207a28cc51903f6004c2ab8a33146e2e0461b8f890aca35dc1df807f0af61a848f4457b800e199433885a12abe178a2b2c00701da03e496c4519814207ea1d2c42f169a3a3a19cc42f067107ee003801303f60e9417a80fd0b52149428f85330a22142412c8d2b19ae02242bd85188a67147c292852d0a664bdc2b286bc8a67001c28f852501fa370c6d28adf0a6515de33686388a67001c04491a118ce12b44c085331a561f042bb45a9800e0bd407e83a503f6004c0a185110a1213f412c858b800e022466384a3130214cc695857b8f821ed42bbd20b1eca38e20a1c00701fa050a2bac4a3095a2604695871b13ce1614a2486108adb001c40a920b1aca1ac49c14143800e0efc2668d770aae050c0a487c10f6a01fc5108a37128a482ca3494188acb001c3e2848f146e156c1778c510a671464a12448f891e001a28cc0072076369456f881b18ce3d92266c0070aae28dc247cc37180a192c40d8c6728d1107e00387c50c621fac0a892611eae390c48d8ad715c22b545f5895518562fcc1fd855305de11e462888a10a66233c35085908827001c61587fd0c96412a1d2c00703f61e0c0098631081e0e9429684118dda4caa207c00701fa28721d2c19b03f61e0c0098c7d15c230ac5e682f486df288450541fb86de07ec00983a50a5a3b92202c6bd11562ebc93e8c1c87db001c07e91a0874b004c1d2836f03f60fb46f8800701fa37ec61b8a370a1a154425186791dca37ec61b8a37226a25e460c8dbb2706282a1f6c00700260e9407e8dfb12f230640a8836f03f610bc74587d920110f3e36583b98596248c90c43a9859e2bea1b7c00703f6004c1b780ff074a14346fd8c37146e389c35e8a96874b07ec0cd439d8112358a1b7c00703f6248c009842f06de03f41ce83a3a1020e865a683dd07c21c8c3d692be873b37ec4bc8c1902a214b48cc436f85961b2c5a6923b17e107ee00981fb06d50cde003851f0a4a054428787c701fe419c4bd897d1c462fac1e483ed07ca0dbc33580070f8e03fc71183cd1702054449b83370d5e0bcc373895886df001c2c3894f18ae197477a86af0dcd0d4e003850f0f8e03fc833897b12fa30dc7118beb14aa28dc76287bb079a154c4f782ef19ae317c58889c71e5a0be438d85630ee216142d3433b800e14b428780ff02a21fe48dc830300e601fc19b89f914660fe42a989ef05de0c2219bc0070f8e388c5c083c9126e0e0467343038a5a419c1818c37146e27ba0fdc00700261a0c16781fb05ea1ad428883370dda05446fd83bf12f630dc28e851f16d628dc139904b045e32446be82c103ea05cc05c8490866f14448de8012861727e44fe8beb164a0c2a187d313000d0c0e00381510ff246e4833897b12f225f461b8beb183233645f98a55146e0fec2a982ef06060c2c18785851fc61744308430f800e0cac4a392b08617001c6d186af152223cc43e88ca8607001c3fc91b90b0e0c9c30883031e52368c8c685d10b4d0c0e00386af0b9e2ab43be85a685c3001c2eb85d91b4507ee00380fd05e90736167824529764b5a07ac0070c5e3282072c2cf27ba03d467083028167106c20e83a31339005600384b901fe143c8d04013816610a407281fb002600540e6867d060a0b842a389130dde22ac4dd90e9171d0c1e91a8ce0860b1b148f441cd802a02cc21480e50026066c12c80070a1a1f2407f925715ae2b8471187fd185606142ab855b07924c0c2708477095e242a00ac007016610a407281fb002603fc2878015210a0c140e6851d0a8e35dc2ab8bf50345))))) (q (q (q (ReplayFast.packedGroup 6 0xecc00348bb9aca001a458d4c9000d22be6338006911f5344003487fa58a001a43ad301000d21be938800690af3d140034855a502001a429cc07000d20ee97780068017002c0034821a9a6001a407ce43000d20269228006826f04dc00347efa62e001a3e7d4a3000d1f2e97180068f934be400347c5a06a001a3e1d437000d1f065a780068f7f4b7400347bd9f6a001a0e4c1c9000d1ee65fe80068803100400347b79562001a3dad2fd000d1ece93780068f5f4ae400347ada5ea001a3cecfa9000d1e5667180068f23359c0034763a422001a0e2c1c5000d1d7e83280068eab4d1c00347439b2e001a399d2ab000d1cbe95880068e4f4a8400345038a06001a390d257000d1c3e4b180068e0f3aec0034705926e001a380cef9000d1be674380068deb3a9c00346f39dd2001a378ccff000d1b9e79480068d9b3c6c00346c99a52001a09ac135000d04ee09d80068d8f38d400346c394ca001a0bdc17b000d18c631880068c5b18b4003462f8c5e001a2e5c5cb000d18ce31980068d832d0c00346bb955a001a35cccef000d1ad64c380068d6725bc00346b19a7a001a357cd7b000d174e2e9800681fb03f400340ff81fe001a2edc5db000d173e2e780068bbf177c00345d78bae001a2eec5dd000d1aae35880068d531abc003455f8abe001a351c6a3000d17562ea80068ba3174400345d98bb2001a079c0f3000d03c607880068b7f16fc00340ed81da001a2b0c561000d17062e080068b7b16f40034105820a001a081c103000d15ae2b5800681f303e400345638ac6001a2b4c569000d041e08380068d4b1aa4003469f8d56001a34dc7cf000d1a663e080068d271ee4003468d8f7a001a334c7b5000d19763e480068bc3178400345e38bc6001a2f2c5e5000d17a62f480068cb71ad400345e78bce001a32ccba3000d18665a380068aff15fc003445b8f96001a194c7c5000d0206003801301024bbc005842f06520aac22d86ed214e18644ae8683059e503230cc92314f1116e00980810652248c22d852d0b55116e00380130102002c1948923085e039c30c81511bf615243fc83bf12f625e425284af237213f45c08c1917e6282c69583f913ce0df41ec82ff257e04d444e80b911e628841c8885b08b61e545a146198026020419489230b57001c005842f104e118e003800b085e2cac9038397081605ec837445b800e1ac40c0897917e619ac540937f10be3724479433b859e320c0fb833b187648f2194c0070026020497780e70d6a144419485ab059e116c376815112ba37ec1df897b0a3a2dac79782c088b7004c073852d08b50dbe17e84c506f50ca61948353923a29e2194c0070102144400980e708b6148c294832906a626d45b58c37146606142ad814505de0dba1a9c00700fe004c073845b0a52148c28885ab0d6a09cc1a9818512f630dc51b855b05de33f21a9c5290a46051432c836e8653001c00980e70102116c28e85110b561ad400583290312127c4bd8b6b04e608bc1a9445b800e14442d586b5268e2f341df807300fe28cc5188a37028a2dac5f98c37202e25147a2827313524ac43f9885b11e622841204329800e14a429185110026039c35a8f290016118c0a581450cb6282c66b8a05088a274c4f28329071a116c4da89b90c324ae222dc00719221ad422d465b800e144400980e70d6a3ca441b8659136626dc4868b1b119a239444586770cd61dc46b64659800e004c0a2814b0a46144435a80e71e4626b41394463800e14a429185110026039c35a8f29030225ec4bc87fd16d62fac66c8f230cb6118c50289d3065219ac30c860888c7001c29485230a221ad42318659119a16fc47488eb0c25196e5b580050cb3001c28886b50cd650b22bdc00700fe01cc28886b51e5215545198a311702336432c91b9126e1ee42bd4659800e1ad43f987ed0e3625142df85a10bc5191644188f48c331dc43f985852719182600386b51b461ee49588b7f19ae228480088cc873b10bc892841b098a0e5c71043538dd60b3c16080d11c410cee2178378810302041e7430b8d960c0e16592188103004c0408303067601b4044830b12ba17c416594d686170b2c185433b80260cec28e83371cca0b2c8e6433b8596004c073839d06a6399404b830b83ea375c85386208607001c18180810a5a004c07387f9067610bc185860909fe142c30c87cb0f72230415b88f313062ca230cc0070a5a1fe40a891b900e624dc4c18a6a8c13001c00980e700e614b43fc815123720c2c1c38f29073a0cec73281f500da0b2c304849f048e1bac56682bc8c13001c3dc852d0ff205448dc8553146233642bdc677000e357c30443878af6129430c430b800e14b43fc8151237201fc03986af0c72357c4a28387061613fc28581fb16462c945c08a730c890e1e00386af0f961ee445f8cf1201e23cc8db86108617001c29687f9237219642a989ef05de0c2c66b838707f119660038a3314622e0466c86458bca165c308462185965362181c0810676004c732803f000e14b400980e702a21fe483383030c2e25ec4bc84ff0a162e045f981fb1ace24dc3dc88c1056e23ca0fdc0070d5e230c31c933f11e502061658081002a07ec670861d83ae535a0cec0070d5e18e43e3850f146628dc7118b81186e0f340c1921f0296295c4a285e505e616f40ce4619800e) (ReplayFast.packedGroup 6 0x30dc51b855b0a1a485a29cc01f07a216ec25b840f0a7201c403e80fd0e0306140a28c59227d14e640189152232485a207c01f0f0a14e42078ae113062064ab68700881f12dc07e87fd1856223c2074701896e03f43ef8f77127e3a245fa840e8a73007c3c285bb0d3e0f4407e87010a7252ac3f18ae117ce38e43fe86d300fa01c40c281451d5d1c063c28699130647bc56b807d00e2199c3398b8110ea179a29cc7850d3e03f429c807d00e2287caa68b7f103219a456b8b810e01287e5218b77028a16fc0c2897b1702178c33985708a73287c3c284b70d3e03f40c489a51c7225ec4be8c370da6180cac88b81121a28dc29c85e3248229fa523c6690bcd28ee004857e945b1af43eb4a1f8f0a213461b8da5146e2b7c6c6826f2132260c40c85211153564469547b18cba0ba4aa688148b770f4448b92c28a9b29fc61b888e87a3007c1e880fd09df12dc2a443d1803e03f41e8869f096e13bc36c86f7134a3194552807d00e214a43fe937f260a0612277c4b70d3e03f42ad91451af113b636e94ce87a3007c1e88625124612dc27683a9010e44647a944ed803e14bc6c68419946e30dc42643d1803e03f43c284b71f0a1f9c57094111c721ff461585230a5201f4038818504de467a098c50d0c3204c457040c3896e1e14297893d1b1a331ca0886990cd228dc03e87e1186e13bc5bf401f81fa007c0618dfb186e28dc16fd0ab0cce19cc540937f2095030e0618625003e03f416f8e190a1a37ec8cb8c37075228dc88442df803e03f40618625004e0ea425c854884071894970401f8186289434f8429055603f400f89150db21bdc54e8b6b04063384454827707a228b2101c915144a1a7c36c86f7154a30ac4e287fd153a2e045b5842901fa0b7c0a7852f1b6206048058ffb008601b410185091e2e4f8c00880190bc616ec2768b2b083113b65a69207072e04d220cc91508520aac50f84930a9a13b42788ef30f6204d439180d10666106250fc429195a287c72f86b707320e548508170945b28ec51648a988520aac2868a2d11522caa516cce1224a287c89482ff23f1007e0618a79018610a4512869f055603f436c86f7153a2a9454f8a9b16d61ff44e28a7317e6291c41387d916561c943c98ce1003e09dc51683d18dee2a943fe86f10d020f423c9c14f0a5e36c472281810c2a40a413c80430f26344a523c0c3144a1a7c21486d90dee2a943fe82ab01fa2134670801f1456209c51dcb2b145b0b1418091f894571bdc55292690de1007e214850d0b56007a512c62513c7248c65048a988c62d32298c0fd0d3e2dac139814b028a2ddc55a8b7f134e216c68484e30921136e298840b89b616d2061c40b01861a7c07e88a91c06289421089e308d628a61278a2781c60dd2512c0fd0a1a197411d8a23146628dc5c08c37180a179c0c28607102d288e286826f0aae156c25295ab09c613845c582729153030c34f95008187102c061440fa15609bc2ac851f1a55102e07e840f02a237ec4fb876b0eee30dc334893f146e42ac1378d2b09fa147c1df426f895e14242ad40c384de03f4454842113c611ac12780e301860dd2127c42119060cc4199840b058a1c8c1ec87a52ae60bfc226800f049e4b2a4f1c4210a3a2894670446b8842416423580e313c511ae2108a1f08d60bf46ae85cc88d70ccc2108a1f144655cc17e8c4b08d60f641cb8d40915303f4286865d11521f6440b8ad715c2388c3fe8c2b079a06240c28a010ab6005c0a584b927c522a607e850d04de08ec766484f80da46bc057423b8cba24143f3823a858b1084513426f81fa09bc7569197186e369428484fd146e2b7c84c88af19ae0b143b4c81910361a64905426f81fa213461b8da5146e2b7c84c8a2904de245c42787690fb22e3c40c88170e4a1dac334871b127e2e7c84a484f884214745d38e09266e0bf420383c08ed310844278417083a1adc1cc839502e2173441d848100c6119c5a6844d0ed21c8a427c42119060ccc50f920d05fa22a462583d90e460e5c4278d4084df21346d28adf12f22fcc66c8c8b0a5e53dc3f38db10b5e500c34c866904f209ba514c50d0cba4fecac69094944f102c9034a259c120bf41ba84078842101c1ec4a2388420ccc50f8b451bbd287e6418421089a3bcc508c421089a32b41ca80d107b20bfc09a49f78fd631046fd47a18f420e4a4f1c6b71ce5125645694ec881b0f6417f83671cb604d219dc081124a0dac53c8081124a004c206800b06d610bc100817b242e2cacac492068403249416784cb184a11b4100849519c2383c4054201867635cc1ce417b840205ea206c08105961afc2064373885204ac73291290662485c595830106e6131c6fc8b62800f2f2400349d19766001a4d6cbd5000d26ae666800684b7096c00342ef85de001a4d2cd8b000d261e7918006844f089c0034983a446001a4bfcecb000d068e0d1800692eb2c84003497397b6001a4b8cbed000d25be9f0800692db330c00344f589ea001a4b4ccfd000d259e9a580068c97192c0034963aa1a001a4b0cc47000d19d633a800692bb2a3c0034959983e001a4abcfc9000d24de51180068e6b1cd400349119612001a485cd9b000d241e6a98006920b29b400348eb9abe001a474d52d000d2396768800691af53cc00348d59f96001a466d3a5000d22fea8e80068767)) (q (ReplayFast.packedGroup 6 0x2dfc2de88550f821a8c51f8667184523b64018915096e22a62148826911f0644291852927e50fde1e1868d07250f4e06b808f0a5e2d9c48a92170a42149c07f83d3146e30dc6de43d383224fca184c4b70a0e13ec695913b13ae0d941ae87730659035e0478a25003e189436589232226021c7d680d726364cda06bc08f003e189436589231f5a14742978b67175d023e00f808f111e2b843fe8955185642ac06b85590aae12bc1e940d781ae023c4478ae115aa33644aa87fd0a3e0c240a887eb27e237ec0c389e901da03e433386730c722514022804707ee4da4308488f811e035c9f8840a8fbf1b146f7440ba5761a642078f7725790f4e184840b13450c2607f8dfa840f28dc0dfcc050fad023e00f8309011e06fc10383d28faf4fc422ec7d70d32103caa692bc85171a8c54041bf803e023c18480d7014206fc3ef8ae11856501c2ac8d8d0aae127c25780af051506fe00f830901ae023c050892d037e28d451b890d180a172c25b878510321b14476923f11c106fe29485230a3a007c06b8309011e02843ef8ae115b2278448681bf096e1e142ad89a308ba1164445836506be199c339885b00e232f419641bf815e4fc4505844f10ee44a409581be90ef108451491248fbf007c18480d7011e02847c285cb9cce05bc0fa86c51bfd16ee05083d3858e151c9858247239a3bc489441119036205c3b587770fba1c6a047c08f146e301430c87850cba205c07f8c37031206145198b81040e297430380190bc9023e32e80ff02224cdc49e85590aae129425784fb1a5625942dd8ae10ffa06140c4804107a6023a2ddc4fb0b75044607f830901ae007c28e82070fbe06140c4813f2616010432e94070a46172c56b8ae11c462e0408885071a56282c4b28a4107a6023c5bb80c5018e1f2c3e043d380060f4a3efc65d12f636947118b8115be4fec30c88170f0a1dacaa687dd14861f7c27d84e107911f7e38d89cf13d61f7c0019321078e00942f485e50d46199c35d47dfa7761f0406683928b97501c29190d101f6141c66b4309829e0c2407f80f901da081c06b801f0b96061c43b93e30f2b00fc73345cb8fbe007c18480ff01ce081c06b8979186e2fcc51b85591b1a155c3d084df0f2a172a3efc30901f2035c33392ff003e035c103830901fe1f7c29780e70b9621de3b1913e8b974ddc2e547df986e369454f8adf0cce1b6c33986f70bbe2a043ebc81b102e1ddcaa64309861236f23d3c667146e30149f785388f4342642ac8557095e268a311d0990c4642521e9c019002e19744f383d315ae388c5c083c70f4217921e9c65d27f6186440b876b127e1e643cd926b0bc90c2606b801f12f625e461b8da51c462e046458a3715be426433383d30ab2155c2578309134613740a78bee8f2b1b7432243098cba4fec30c84fb102e1dac6958309127d0f4e06b8c370cce28dc84c8da515be081c00f852f0a420f4c3398a811416113c2e587851306553440c45cb8842101c82a8e66880f2e3c22b43d38a4230dc3338a372132369456f897b1702388c32e93fb0c32205c3b58309127e16ec84a43098f321e6c2f383c90d464fe2103c0a101ad04b6283830881af035c00f86cb025a081c3eb83d301ce46fa1e9c52d02a2152450e89f7077e127c25284af28c61974145ce6d09ae268a103c01f025a081c073819a843b245c9aa420781ae3a8400f80d70d964cdc2968ffe825b035c00f86cb043a245c7b0852b266e28dc61b8c051d5a4ab443b80ed00de48244a292bb081e1dac3b440d7803e1b2c0968207122e035c0a78f610f0a12dc0438187272630d44be8c371b4a1a6433489df146e2b7cab780b11b1a20bc49f84592125081e0968785096e007c36580c3040e1f9c7c285fb28222b8429185290ffa30ac3d6855b07ce039c0c4818500e205143108c5903ea34ac2838e64840f007c09680c305961e1425b86cb010e1f9c7c28e3918ea504457080ed01f21e540a58529134206dc4478c59132d030e3c284b70a5e030c6c6893d282203e451b86990cd21f8461b8b7f12e2540c9b6412d803e1b2c10389171ec2081c00f80d70fbe03fc3658917029e0f4c0c3828b08422e9c17e84071d55035e36585470dda46fc0968baf01ae1e9c2e547df840e245c00f86cb029e06147b083d38972081c48b801f0d9630dc6d28a3715be4cdc417855b0a3a14842dd828b8842399c73088e111ba0cc404d8b390d3a0a2c1ba830107a62e3c20b45bb8cba4fec28388a9102d081e00f86cb040e039c8df801f01f203b407386cb0a5e17dc05782d50b760a24117814f0dca323c15193e31382011c53993608bef14bc99b8a37186e301429c92091bd114e6a018538840f007c3ef82cb040e02bc4ed8a1f15c21ff42fb8184943f1b2c48294131ccd081e3ef801f143e06240c2813f0fce506c1038a37180a500c513c40f102d081ea039337040e147429184211416113c656824f01c63aaa50fcda515be24142108e670662026c513488f842619bc0f947df803e14bc704854d1b7a16ee16a852f12f230dc6458a370ab2127c11581e11b61153629784b9266e331c51b807b186e30140c294032a0614e6207881b102e1ddc8ec440f8d3219a45bf43d18efe3c5200fc01f0b7612dc1e886670ce6103c2ad90ab1ab5103e07e854d146d0f461e8840f122a007c25b88030a72) (ReplayFast.packedGroup 6 0x87c297814f154a27143238db1084a13fc28585b301da03e44ca45b3802e007c4838a9b17e62a7c5398aa50ffa2a745c0818100861dfa10fc01f002e135410f8681015e16ca3bfcdc90db21a9468488f70c2a217446089628b671094733833102de41541e08b2b2249087e4838aa518561ff425b8d8d0f5a156ca0385230a16087c69544d5803e005c060c6a5044e5332020c05f18e1007e00f80fd002e1444020891d0c4a13542d980c1100618045198d610f8118063e3865b16d6388c5f587cd0a0a0f243de860128f503063e385110cb603f46ed8b89146628dc5b58e2317d630dc13b83c9079a1ef47f580c128f63ac46df45b3802e13543e38041123a007c32d80fd0b66200c2a38a23142e28cc44e8beb0f7916ce26a801f002e16cc3b9c0fd1c0a1f1c2888dfb02a225ec4e883bf16d62e0429284f48b671f1c288865b01fa35845198a3716d6388c4d68c3704e6235476e85b313524cb226ac041003e187c26a86a78c4a24749af461f8c4a247459d44d5802e144407e8ea11aad010600f80170a22196c07e84d50f8e0ed42dd818503121a9c0208a2324a64252020c0410f8e144432d8a3316d6388c5f582772606065c66f44d5803e1dfc3b94457884a200c30f845708360e5c26a4457884a200c0b8839701a24ddc1eb830108ad1dfe07e86cd002d1dce0508017003e1dcc2a388030efe0e7400d816d1c42131425f8a108eff144432d80fd096e3cdc6bc810900e201f41df8c650ce605143698b728ee7144407e82271e6e04248dd401f802e007c48e86251eae13dc25c87730a1e156c5198a37186e0304401877f0f8310a4415477f81fe13dc7ab814f1db9030607f87c71c460f341e48beb029a1eec762838102fe3b74904806f00f62c3c4e68f2d05f210fca3d80c08ee7189448e935f123a2e5c25c8d4c803f005c00f80ff0a1e1f1c2dd8185029e007c00b83b51006151c07f850f0f8e16ec0c2813f0d4a45d4214841b06fa0f244f98a6917f6179c380c6050ded16ee352897b186e2fac51b88d3110e156a1dac50f01fe0d3c862401f803e005c35283b5029e1b6c37b8aa50ffa30ac2dd84250e022e9c17e8e631cce0f641f085cd066241ba380c8030ee61c0421293771cce0cc4240916d23f213441cc830115751dce2128e6501360cc4837916c8e0310940578e670c3f0cc482a83c110e116ee6ab8d8d07a71d8c2858e96876b007c2dd41a98a8e0ed473240a5814a099c89481a8803f005c3528227003e0ce629586db18c9036e2178828803f005c11386a502a2007c1e98017044e007c21781510a3a149419c8c371bf6061c07380ed01f2028406d43f78ece15fa06dd3e3007e0b1c73083dd001e037c06d87d105810f4e3408c650ab202bc3698a31146e306461b8dfb030e4fc48b880ed01f227a44a283b7008a135c9c443bd885e30743ff830123150ce651b8c610ab5007e0a886a5067231942ac86d3146e19cc61b801e8673054435285250a3e0ce461b8763161a34ac28588371aae31245194339946e31846ab408f8d9634d200fc76314fd005e00f8017011e1b1454b4017802e023c00f80270a5a031c1de81510ff21b6419c84b71b1a309c2a48a310bae187a19cc33918363c621dec01f011e005c01380c701fe14b40a8854927ee0efa06bc55914622fcc6328e0711ed031e36589230c4a3eb200bc01701ae031c6c68a37186e08f63d686730cce29fc10fc763028a32a2063c01f018e023c7ac8425002e035c15585cd1cce0cc42408375093e0c042ac8b2b146e30dc73b8681030a34bc64240c7802e023c00f80ff018e087c2a388ed0ab2331c51b8c37030a04fc59f80872615087e04780c701fe005c0a788ed13120612063c01701ae031c6c68a370cce19cc61b91f0818f035c36c80c701fe005c047801f1c1210a41558ce1047a28dc51c8c3717f6061434086f7027e0b1c3508fc7076e112c122821f103d0ede1638c85298908f66708559266e127c1638f1d06f2320c22682450fde1b147a3821f826e0a1a063c0ff01ae053c58281850cce19cc2838979186e322c51b86472132283200bc08f002e031c067c9151b81031e04783d3002e007c7ac80d7018e2a9410f8c2b019d087e00f80d70a3a0f4c00b808f1eb2148c29480c7154a27843fe84250a9e268c22c844f021e02841638267047a01c41db80e70d6a3bcc226940917a2087c31a827f248d0ede3d68700847b1eb40c4818706ca0d74076814b0ee6427a087c4250b9a399c198816f20b2043c00e40cf8ab61a0424f84b71c41031e36c86810dee1a846f781d5238e003a00bc3d30a3a023c00f80ff019e28dc61b8185027e005c48a88030479005e06b80cf146e30dc38380ff030a010451a890d14662e0471185230a52031c50093f113d2282c340850727c6005c1fb83cc818f035c38380ff030a010425b87ad018e141c17283cd07861a3406290fa818f34ac66b8a4118b22bac06280c70f961f0434682b7127e1dcc42340cf81fe0f4c28e80d7011e007c44789151006033c0c2813f047b4c2c07f808f1e0a22a2067c0d7111e06441e9808f11da156c26c95ab08fe03fc00f897b12fa2e044ef83bd167e01f403886670ce621d453f86391482316411c8145047a033c1d783b706be1dfc3e043bda7e225f44ef897b170223b459f83d106c60d743b982e7077a))) (q (q (ReplayFast.packedGroup 6 0x754225881f01f203b400d80170d7e199c339868f0c722a044a2845d007e2b840078c2b0736296c29f8b9481a335bc469409987a6006c03780170652026440d8ad715aa2e0466c81a30e4e179c2f286a9047a2a14328864f01a21f9c30641a38036005c194809910362b5466c83d3059e01bc0d486a10d52196c0d180d1124e48620d4c5bf0036005c194809910362b5466c8ad717020f4c03785e9047a06a428888090296215a0d4c2cf0b76034635f85b281330f4c00d806f002e221404c81a90d421aa432d8a850ca2193c06885b30fce203c53a860c8b6702bc1db82cf13b6190a0d4c3290bce2e045338ad71632205c46987eb0fce144428781a905e90266442888900361ddc3b583d300de02bc00b85bd0e3624fc58680990d5216ca04cc01b0eee1dac2de893f161a1c6c4e789eb0b7e221444483d3059e01bc057801706521aec30486a10cb60edc26b86fb13ea03441c985bb015e0edc12282cf0dda14fc16082152252026400893bb035103463f580d114ea203a37dc0af14ee068c32d83b7059e276c350832915c2205c3f386438dda24d410a4609803601bc05785b3002d16ee4938df28b670ca42d98511180116ce19489f7059e0edc4ed84d709aa1ff4615818514b604fc3768fc689ab0ca45708b1d102e23243f388a687a7005c352801b00de02bc194863307a6206c56b8ae115be2e043fe8bfb0bce1c040c243d38eee16e42ae89ab27e255321cec83705f509ee43a83210d7501be00b801b06521e1440d8ae1185627843fe827b073a3584037439d86521e1440d8ae118561ff40a7893d07a6355a13dc4b7010e343499c933703120d8c105c97109fe142c23f8a0a80df005c00d806f041616cc493827a86b3291439a427b859e37ca105c017003601bc376820b0a8e0e741ac86a10cb64d5c0d4827a873b0b3c07380fd014a52ec26a82c286b312dc00d801706521e1440d8ad9121a2b844f087fd15ae2e042f485e7073a0d6428bc0711b890e7603e802506c90d6631e85bf128a21d452286530ae220cc445420b802e006c03783290f0a206c56a8cd90416006c00b83290f0a206c570815112aa1fac2b7806f15aa336456b8beb1702005c00d8329047a068c2f088350b7a234c46484ff21de535211ec63d0345082e35481a3950a034632786510cfd01be194878510362b843fe823c803f1a944d2941b0416145c13b401b802e006c0d18625003e01bc1ac842901a2127c25c836f815e036c85740d1802e143c2ad8a33002e1f1c28780ff109e16dc71183cd05c603421acc50f01fe46f21a5c7c717d6026c32181bc80df007c00d81a30c4a01ba0dec7c71c46026c1e6870f11aa1ce47f441758c1e23bc308409b8f8e388c5c0870f0792179422292f30b7a1e3a037c4b7002e1f1c28780ff0ab635e45198a37185601b403e80711c462e0461b85b70b720f341e48a01030a16042ae82e906960d645bb83b30bca1aa42de860716fe33c4553401b802e01bc288865b01fa068c312801f0b6610bc00d852f013612e42aa8a33146e2dac61b866f1fcd026e29780fd237a02bc857809b0aaa127c06dc05706f1026e07e86e5029e14bc7958231146628c451b8b6b191630dc13b8db10302010c7f9401b803e01bc07e80170a2246f40d185b30cb6006c25c809b0aaa28cc5188a3716d62e045f58bf3186e09dc0ba86b1037a036c03685cd030202e40a58945148a15c42f185e90c0a40a4397409b803610bc28e80db014e173404d9129072e1bac20a841b19060f6c0698e1281b7189406d86250b6e10bc5b6834101a3015c1ba401b885e02bc00d836f19c1006e31280af0b7216ec00d839d01a200d409a45bb8c4a42bc2178b2b100241542c745b3802e144432d80fd096e45946ab86af160a0b3c5198a3700da01c45b58c3704ee06140db8145045a2f44267844f19bd01be03781a3003e005c2d980270a5e1b940a785bb0df612e42aa8a33146228dc5f58c8b19b22fcc61b8db12052078c0f381e50c1201b42e68181017203e4170894522a2183a304c027029e1b94312842525e216da2ddc14f0dca14bc25b8d57160a263451880ed01f2021c0388c8b17e62ad46d882a3134e456a087c5bb19c2043a037c0170a1613fc0d1801f0b66009c304806f0df51ede2f188c70bc91e4e0a786e50a5e322c66c8db10546183c0f285bf181901be25c814f0a5e4cdc4c68a31146e01bc6458c371b6206140f2877f92e2282a37dc4250c4a02bc2dc8e671cc241542bf4609829e14bc25b8d8d131a28c451b806d010e322c61b82d51b621d8c0f08d2b0456089423a91628b7710bc233937706623992087c42f1cce398c1988467021d16ce0d186250a631bac995427b87ce52ec05286fb04f613568a69128843f1d8c69541a3803e005c10f850f0f8e16ec0d18706843f007c00b89290d4a13542128907153a2a9454f8a9b17d630ac5f9821f0a221dfc2d985230a523724304853122f21eda298c145002e1a944838a9d17d61ac407e8b6b04e609dc54d8bf31816070c298460981fa005c61c89068b671a9428886b10db224a4814855505de12943048dc910ba342210fc21f0b661dfe00f80171252135436c890715362fcc2979029153e29cc5528c2b138a1ff454e8beb084a1a943588555094a37243af8e450bb21e4a2d9c01f002e24a426a86d9120e) (ReplayFast.packedGroup 6 0x34ac81589e70c7a17a43db845b0d26180c786952282ff1b341aa814d021e005c059816d1232001c31284f7010e05fc61b8a370a563f6a1aac017016605b448c810f000e193c2a3854d0d4a02846e087c70a1e0d54342897b186e2fac54f88d30dee1924369902a86ab143c3e386a50bd21efc4ab8a6b06aa35d2327c6cd021e02cc0b680171232001c31281d9263213da2a6c6251ead05b6087816d120e153455242f5924a3d5a087c0b3002e193c087891905ea0ed437dc0a1189d0bd6087801701664392087c64f120e2a943fe8dfb0c9e241c55287fd0166001c37d82f50f8e0624036810e85eb193c4838aa50ffa2a745c086a50bd2179c2df81850312028417a46fb8d9a193e00b80b3000e18944928f5702da187c2879197085220b20b6c0b3000e005c31289251eae009c582850f03b102ce003832902da27dc36680b30bee02842a3864f0d0b061409f930a8c9f1a94194897b186e36945c08a9f15be179c37b8603101d02ce0b686cd065227dc003801701661066050894082db001c00b816d083116263998a4f16ee1b7c2c485bf0c21190e736822d0a761bac9a1934e82db05b416580710bef0ca43f3881715c215363fe8c2b0a2e06143d6814518b22ddc108416d8652053c0b6818515c230dc407936f158e206c51b95912a86083487789028833001c20c82cb002e01c419489f7000e106416580170c12132c057836d0a621bfc10a4419802e0ca4003814f13ee06144bd8da51c462b7c4078ac710361f643f387e3201a246c396835908420d9c6a18c25090239941258c4b0b9a0f845d383690d6d0d9e21084c716c62e9c1ca86ad22da0d9c73283d686b3143c1e6424b88de2e420b6c7fd185617dca83820d01df13fc2858d2a81a318f481540b38d4a0ca4003801712560284057836d058e1b747b387c9153a2a7c3f087db170230142f48359103501c635f80ee803f2a8c4f24007803e034400b851122ca01c4003824b1bf625ec61b89ad146e156c11386250211001e00b80d100e2246400f8511016640b4474897b146650ac0c4855b10620d5400340b380e2005c00f851122ca034431281d9016604261678b3280e3005c00f851122ca034458280710c4a249416786eb0e2101c62888b050cb60b7448386d90a4614a40848a9d154a26941778b6b0ffa01f40388a0b04e648b40c240b38a2218044bd8a330a9900ee5c085e6803f005c068801f099602bc288803b0f8e10bc71683790602372c58291bd066602ca01dc01f015e005c26580d102da24643c58d430ee610a471692cf007639d20b6c0170cb6034400f8511015e132c58291bd085238b41bc82e3066602cc83687bf0c4a15742dc40b38852388418082fd02da02ca00fc0d1003e10643b980a10c3d106600b80d121ca007e288801701a246f4214801f081718947fa401f8a220b7448386d90a522a74552810916d61ff400f41d98c4a02fa059cb2b0e46338405940d18cb6005c19481d901a21444065881726de068c20581850f5a145c0a2937288171444194865b12f630dc5b58beb146e261c9ba8aca81a30764194865b002e1444065881701a2206a0ecc3290cb6144420585f715c22c7440b881b26de07643a3893f0832240a2fbc7fd18561536a83890288171444194865b002e053c42688091b4a1cc4068c1a30e8e03420d1c79903463e9a068c359201a17a439480d081971444194865b15ae2b845b58b8117d630ac4c382730bce233c4c88bcd032e032c275847718150f4e3fe8f3286b31cac80641a39632299c2f3407b88de350a037c3331015010e2a680ed01f217da00dc421081100665fb840a802f010c00d801700321aa41ac87770c1201bc0a783d30346061c0c28d0d09aa01ec07685d72a9a251471486388c131f9c4078ae10b671ff4615848389aa561a1acc4b90652206c5708ad90ffa30ac48684d50ab64cdc27f850b118a282c241888a80df006402184b90036005c194876b0eee01bc56b8ae10ffa30ac26a855b13d22dfcaa684ff0a1e142c46185bd0f46282c855838d01da23ea037c0170032196c0374019808612e400d8017065200642d9845d102e13543f38c37146e156c1e985110c11006602184b90036005c194881b15ae2b8456c8b810ffa30ac4868d0d09aa156c99b84ff0a16282c241888b0cf619bc45e801901da03e44a2887506b100662f485e70312006443a460980de16ce00d87770ed6010c00b832915ae2b845c087fd1a1a13545bf85bd0bce178407680f9128a291433d857080df005c00d8043097201bc194845d102e1f643f5854709aa30dc51b85b30ab5135668684d48b67143cacb44d592e2506a17ac14b1a7102661db824505ea1d7482340479cca52ea021c099003601bc00b814f035208f41e98185030e03b407c93e30086011c0d184d50d52175c2d944d5834616ec9b081a9047a0ca426a881b15ae2b845f589c5185609745888a8d0c121a1441a94708c132c442dd936106521b8430a82a50fc6148438d88a715e113560d185bb0ed61ddc44284d48b771f742de861089ab0ca438d894304ba2c2c5198c2b17d6135427f88d28b67183c3708a8483470ca453b8cd918562b540d143d3865230dc6d28a3715be068a11ec6a51ddd06a61948aa5153e30ac60281a384ba044204cc09901fa0b1c073806f015e0edc12280ff0506)) (q (ReplayFast.packedGroup 6 0x21c56240c18ffa30ac0604087829e0ca425a8087191e30d49c98c371b4a13fc285876f0ef628dc56f882f061503061068763030e240c03e9584816701ec00380fd002e030420c8017000e039c07f80fd00f603043528421029e1b6c11e8d01153e01b460280b3101e12041bc837b0fb20ccc18082fd05fe1c8c5d390bb12a6003c45a80d92595030600b807b000e03f4060821f859601c2060c00701ce03fc03d8421018201b42e68c8f072e369456f880f0fb2312c1eb83690d59030600380e701fe03f403d8017123610840598d4304963092059c4212b520d9a03dc00701fa03fc00b807b0166009c06081d9924a1532059c07b000e03f407f80e7002e076421280b3120e2a943fe8c2b0906087c16381a505de099c052824319c2467475e42ef9de639b20d2c2c70992130c67081a4843f241c5528c2b0ffa1b64352814f25b61d8c4b88210816701ec00380ff084a005c07380b3099602bc710837906660e7a059c01700f6001c07f81d9120e16cc552407b802e0ca403d80270fd214b440b8ae10ffa30ac05981c19fb6156450a82ef094225b2059c07b004e001c07e80e7002e02cc1658609099602bca5d822a8167005c49580a1015e0b1c1b6407b816601ec48387e70b8501ee059892b000e03fc00b84210c12132c03d8e2c8167001c07e80e7002e02cc30482d5038252ec10f853b19c2130c75e421f85aa02940e684c30c8507063f3880f15c230ac3fe8975029e083427f850b043d00e601c857e81cb14bc19480e515c2205c40d87db1a76550ca818c3d289d03963fe8c2b030e540c92982108167005c00380fd01f203b40738609099603943f38e59101e1b9429793e328022b82053c0ff01fa399a003c017000e029c059840d217e07046fd8c37146e2a7c1f4891325d630941bb910087d3080c84b90bf12261a7c37b86d10db614fc2b2429f8d3e14342f541c1802e001c053840d0166425c26b90bf0406244c401853d242e26ec48487ab0da24bac34f850d0dee2a943fe8c2b0d0a156c9ba81c08407244c1018a89183902ce0538007002e172c20690bf016605443f58dfb143a25e461b8da50ede1dec60c8a3715be425c2b784d7061612ac9ba85590a124bac1bb40b3802e001c053840d217e244c1f480b30a8e54dc5c791d6816710342e580b3002e053c36d818512f230dc6d28c8b19b228dc54f8adf0dee260ca5586a3023a40ac2dd82b90caa2dfc49f829f1922240c26e823e87d3005c00380a70b960fa42a3867e81a3197434f895913561b4c068467fa20a244c5c788fd242518ce7568bf52619172e0598007002e029c489840d099602bc8748c2510d618cc2db85b91476163a235c6c5251d103605080b287d321340a78c371b4a28dc56f820d130652ac1d49375077e148418543a98a1213f4185435591562eea185ccd71a561c6cac8846a818f1bb495140b3800e029c00b8ee4814f001c0538017018e02cc4bc8c370142322c5f98a9f0db21bdc35086a30d3e40ac32a86531b620f8c48f830b0e3901f603e901e857305142df860e816702cc0638007014e005c48f8189030a01b4043813f0db21a146fd814f05720c1451c8bfb0dee1a8434f82c7238607dc40f830b1a8639b4116884b0a76091409b8fc68617132449a84c2860b447c89991f68573247c0b6d123242d031e0598007014e005c48f862502da30dc51b80c70752009c46c81d8818f02cc00380a7002e021c25a9339131a1524063850d03b105b631281850312053c04383a8816702cc61b8a9f12f2336400380a7002e05b415c81510db21fe437b86150142047215cc91f0142132c10ad0e907d105b600380a7002e247c3128a25004e031c296815120162cea059c007014e005c48f80b3099643a46fd83e88167001c05380a11bf62892053c017014e1b643f380b312f230dc6d280a119b22a7c56f86f7102e04742ea860c81671f9c05386d90166001c00b81890d0a021c587866115aa2b7c66c8bf317f61bdc351811d2056183432985bd1a1223c429188a48167029c0598007002e05b436c821512f230dc6d28cd9153e2b7c37b89050142047433f85ca842b029c0b680170166001c6fd8185031204fc03683b50142132c1638215076e0c14116822b0d2e0ae409b428f8d4618e20b6c017014e02cc34f86d902da1bdc4d28aa500da1ff46fd8185084204fc0bf840d06a9029e0598007002e248418580a70fce043c3428c371b4a28dc56f898329fa205c40c8669051e550c49f84fd0a12413ca294685830a1eb428b9304821f19845708c2b223e043c3274661a9fa289a327c5590ab614a49bf45afa19a11ae3348816814f005c003892101660c2c00b8007016616bc4bc8da518322b7c3f3816d102e206434c8669201a1d143a680a70a5a05441fd40a7802e2484210840d1a8643a4425872319c20e64327846b014e093c89484148c9f10841bd82ff225205fa206c421098e2d8c6708395081a3bca2d7c017016606140c4813f00da05440b683b5884205fc2638355968a56020bfcce110ed05b6286823a821f12849bf40b3829e1f9c0c289791b4a322c66c8adf1b6216bc9178819102e0144330874b0b7a1a646894007802e001c059810f02da24641aa817f0a9a0ed43528227005202840a88dfb12f625e461b8b81183228dc54f8a150ab2156c37b85250da6) (q (ReplayFast.packedGroup 6 0xc245ae913a81df03bc25b800701161e0c83d91ef0312331c34c866912fa369426c89df15be55bc1b183650e3611fc22c8cd681f7217c7c940ef81de423400340ef82de03ec00380ef00261e0c0c48e3911ae36943ec84211cca2b7c82c8cb90a8d05be07d800701de004c3c1806d01120a4c30c8819084239943ec833102de0f048924293800e022457087fd030a04fc33e8291858e1bac30e8fc681f703bc06b80070f060a440c491ef1c7230dc6d286990cd21f6451b8adf01f6151c33e8bae81f709bca039403219a1c6c69584fd01f50a46003867d000e022407780d7059e0a44376891729dd0a4600387831972314c570850909fa1ff46158185280e2262077c0070cfa03ba111cae114fe1ff40a040ef8182035c0038783044638e407782d50d960aca077c007031230dc51b90991b4a2b7c3c191ef0cd21a640778007031230dc51b909912fa243452a897b16d61e0c8f7869912f238e406b87510e9e1d4c2d3863d04fe158c2ed866b1ab609cc676855705220a4c4a542238182035c003878304460b54365814f030a369456f8819056718c43f3925c8447001c03f8073018219dc335822312f630dc5b58a3704de42646c08d5b0aae09b4290914084ff09bc2ad888b09fa2dea111c0070cd619dc0a08a7e81df24fc1d4909481af001c3c1832901ae03bc40d8ae115b22784486822301ce03e407f8013011612dc1b1836504fe3b4c254831912e2273457a866b10d2222c419839c84ff052411180e701fa03bc06094bb0596035c2a394d8849709141db4223800e1e0c194881b15c230ac3fe82230826192c50a90ab25f5088e00387830652206c57087fd049603bc06580d702921bb42a3822281df0ca4003878310362b84615909901de03b407c829b2726540c929827e8537426400380731442316413fd585212903be00387830652206c5708c2b21321ff48bd814101dd092e125800681af249c0038783029209fc06b80d884ff001c3c1832910362b8461587fd0a5e02cc84c855704b613fc6958a0b028203b407c8a2124a64e4a0a0c007030a050480b424b86524f220a4c67d000d047600380d98c623d5a06bc0fd0652032c40d40c18d06001a059c52f11cd02963778fd280830b040208d7c80fb2e0424885bf0bc501ae45586cb1c95011613b904d0bd1005eaa58570800f005c00380fd008a01f448f806b011e028485f90f880d7005c022807d123e001c07f806b01fa039c05780270ff202940a886d90a5a028406b933d093e07540eb90e9184a0c4442c83df07c60df470540af81fe109490b86b516561cfc68f407d802e011403e800701fa11aa043c559015e319203ec06b000e03fc07680e7010e1fa421d852d07ba0df40598ae10cc225c403e8149193502ce00380ff00d6021c073843b07ba0df429689550b69029600380fd008a039c0594087800e03f407f80e7002e021c06081a5267a0b1c0ea81d72252338405294ae818303640358045000e03f407f80f901da005c36e852f0496128425580c10fb61f841338aa515c23d9c4c186a30bbe04745bf902b103625c403e95030caa0d440c3894f12f9099e4e28c2b2802155c62c89a3132e13748e482a0818314bc36e80fd01fe030461594010aae25c44d1866109be0a6a060caa515c203047b3424b8a5e036436e806b000e03e400b84ed0ab21a8c2ef8a31146e40ac6458c050caa53f44c18817054a1f6c1b040d9802e001c07e804501ce248436582d519d21c32043c0a1000e03f4022801712421b2c03d830280d7005c00380fd008a11ac0358087000e03f402280e7004e1712060c5df102d02be51b85df278501ae00b800701fe01140738421169a01ac48f8b2b242d01ae003804501fa005c23580af000e03fc21080e70182312c35a8ef300d61132057c00701fe108400b84cb015e3884ac18378818301ec0034087808a001c07e80e7002e021c1018a25004e048a043c017000e03f402286cb01ce021c94780b3804e066a043c045000e03f4365801706aa02cc00b800701fe03f402280e700f6021a059c00701fe108400b80451242132c0578e21184a0de43b29366810f1b2c49082cb01ee1c3412182b30b9a0ed203dc7e700f629dc570922f0bb2205a03dc52f0ffa27146158c8f1b6208142ac4045800e03f407f80e700f6011404380b30d4a089c0508339058e46b440f933d03ae09fc853844d1a2a22dc8e68da709f102ce0598087008a001c00b807b123203f4312854d21fa13da059c045000e03fc00b807b1232021c37d861e810f005c03d800701fe40b4022c07b000e03f407f80e7010e0114059843b0142030416391ad103e4cf40eb827f07ba1bbc853844d05820e6c8e681728183021c0598007008a0284352832900f603b400b814d01822a945708b1d0dee4dbc457956d0dae40ac49f863f161a51ca022c087065201ec00380fd01fe03e407680e7002e02cc0a887eb102e2b843fe89551856061c02280a100da4f8c26582c7235a0edc01f90df103e14fc122839b265102ce00b8087065201ec00380fd01f203b448d87eb102e2b843fe895518564c8c022c1510a56323c50a83fb0ab2011412d84791a4d021e03d800701fa03b407380170166021c06c854701420b1c0d280a5045a4d0c98540d9829e08f40608aa4810f02cc03d800701fa005c48d93231236) (ReplayFast.packedGroup 6 0x39c03280270086247401784ff0a1607ac6478d4d12f212946458c1921de34ac4f3839d18b107ae032852b01fa03fc07c80ed029a001c039829b1442316451889e9141626a46458c1915f24e22017c42f0745000e003867d00ca009c02180030a1a143c365891d1a69000e032814d0182061461b8a3712fa29544bc8c191916009c021891d000642ac0f5808f00ca05340c28c37146e25e460c8c8b0a5613fc285825d1a56275c4f3839d005e16f4a248dcf19361fdc195402f829a001c0c2897b17021edc2b0855f005e0534003818512f233643e1900f0c1d07ae0608065004e010c48e814d030a25e46458c1912fa2954001808f000e01fc032814d030a30dc51b897919b225ec5c0825d053616fc3db855f0b2e0ae4017c6e10c71000e021842f00ca14ac0a68027000e144428484fd1ebe42041d0883b070a07ac226847526fe00bc6958cd71332274c4f3839d05d6000c2b19389073f3f8c195439d80ca14ac0a68007009e07fc1a9c6e106a50bae295814d1b020baa0f5c42f21020e8445681eb257e36445e14385808610bc2888065004e42041d0883b1ebe1424295814d000e01b4039807f03d6113423a937f1b022664175cc8726b60a720f5c42f210222b495f918a809f0014027938880cb010c0f584b7000e1e24045806501fe1094647897d13be0d9417186b485c3277c4ec89cd06ca046c23090ac83d7010c03280c103d603fc21281fb81fa03fc35a8e67060252b20f5c52f0086019407f80e701fa0bbc17585570182019407680f901fa053c37281fb0a5e28cc5188beb191633645f98db1054607ac62c90b113522fa20f5c6e5029e001c2c381eb05c2183a0fdc52f088612942aa8a31191607ea175c04300ca03f407f80e705de0e1425282ea870b010c03280ff01ce03f4177850b09fe03e40768d2b0f2a3162175c6e5029e14bc03280fd01f203b4003885f05d626fc4e1890d164e40a447a86770cd622f46b6877d11150bae27f86e50a5e07ee15181e9182905c607f842516560c0435a4065800e19f403280070116062461b8a3723fe010c0b8891505d6023a0b8c04300ca001c0458189186e28dc8ff88030f1212dc4be89df06c60c541b28a551ac2355c6639099084a142c28e8e970d6e10744eb89cb02e200fc19687151fc6028e2b182fa80cb010c0328b3f160a001c33e80c10a5e01941758043000e248c365814f0dca028c28d8185165230dc51b855911ba227432240a38d96248c16a84291eb20bbc73388e111ba2f0c19892d120de481c45c4065800e19f403240978ac617a2032c1fb029e0efc00380c100860bac1ce814f070a060461b8a3712f233644bd8b811c46200c0fd82d508521474290852700ca1f1c31183c90322279c1be8a0b22da106c0b880b907261c6438b88550f361aa44374065900610a4032809701462f0c7328d93072e0da41eb43858182010c175839d029e07ec16a800700da01fc03287c713a249540c28b1d12f630dc7118a3707920a6c1c2839f09c20efa1cfc25d162206443e38623139653721cec1fb16090e6e05c8e20863b165c2f24311800e01fc0398583057230520fdc2eb01820b54021850f03f6019404b8e6680cb10a422b8ba70a86075c2628dd50782019484141fb829e142c27f80070a5e1b94188818112f625e44be8b8119162fcc52a8db120520c74877839b0ac21df43c885a70f6e19542ff81fa8737001c38d80d70fda19ac0fd431d8dca14bc42f81e903da23d446088c30e090c46372814f000e19dc33585a10b3623ac53187b685d7001c33e80070622022c3c484b7031225f461b89df146e0bac28684b30aa2148429393d714150bae0218311000e022c0c48c37146e47fc40184b70f1225f44ef8363062a0d9452a89791916109418e85510a3a149c35b841d02e200fc1cd856305d63f8c4288e968737010c18880070116062461b8a3723fe200c2128789096e25f44ef8363062a25e46458a5506ca0c742a8851d0d6e10740b8803f082e0df40a7897b16d60ddc22f826d04ee08c435594e286ef149c74b8d8118b216fc4ad431d8086109418a82e3000e1e2404583e107b220ec1cb813502e2004420e851d063a00bc5da89d30e2a15849f3832c863b053c0038485063a0a7415282310dc225141a9c6770c710c4602184290622248c69680430622053c491852f2016010c060842905560d4c25f8429104e388423183da86a7010c214844d072a3bcc1ec8463257e13c4508431180860c441a9436d91d20d9e519855a862314bc003865b0a221b9c0a786e51e5608cc1b3825b094a0c440c0897b12f22e045f9902901ad0d9e28880070af635421b0c0070abe158c2888a0b2282540c4c38edf03010c46252852f0cb61444003807300fe499467643098abe25aa177c4250556428a0a4c233054503be29084ff0aa9035e6958cd7127e1cbc061c5bd0bcd010e06b80ef01ce03fc07e80430186052436580f701822d041f38243048a07540eb843b07ba0eac38f831107c10ace36583e68187010c07780d70186052407e82938d963ffa021c0ef000e030406b80430cfa03f40bec0070d960b5448b86311741010e0a480d701de03f436580e7000e004c3c1804305aa0a241178e37008614bc07780f901da001c039817d1442316429c899715c22714615829d0546426432b416f896e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c44d90e9009902ce001807b0086246c5628329000601ec003865b0a22053c4268961077e20244bd85210a4e1de43b68b8117d6065c06b4081928624fc4f28d2b07220794118829c80f7010c040800300d6001c04480a70312369456f8c37146e01ec8f78e390cd202ca0b7c4fd130102ce3f180b280f7001c0448189186e28dc41780a70eda01ec334893f0e362824740407b800e02240c48da515be205c3b680a7186e28dc4bd8b8100f602ce417871b07523a02040c007011206246d28adf186e28dc194881b102e029c417876d1d92001c044818912f62e0403dc7990b3e1792021c0070a5e010c36e808101da03e407e807b011602843c388cd016612842558267154a2b847b385df17a502ce05985df09d901ee04080fd004e000c24c807b0103010c00380e501160202072c0070312029c61b8da5153e2b7c7b386a30cca2a0453f85af07fd020602180a1004e000c003807f018202040a787e7121502060038f67153a2a9454f86c317021ff460288bb1e960612021c003000e010c045806f01f203f407286cb124205bc00387870a5e3f6c25a8a37016630dc60286990cd23d2c901406fa9e2001a021c0270006108404089210086039c07e86cb169a39a4391807b09960b54710824916c9010e00180811242001c021806f02eb1b2c0b7c2d50c621c4a037c0430a5e000c03781892496331c4bc845109fa322c628847b1b6101be00180430102009c03684cb1242108414b895306f23094225806e8183000c265839b0181029e00386990ef247ba040c027010201ec00184cb08423c74053412788420f5a060c421000e01b4510837b06f251a418083332899020609380270006010c26582d5010208b411581d503c2093406086a10996108478e8e650511030672c80430652009c060881b15c227146d840c18006132c00385a31c4226ac05c87db23cd0206194806d0312369456f8d988087000c8178006805f19a434c87871d663b4c77593a7081e084c4cc866d03e5000e003867d000500562a390588007000c0608043062200bc25b8015010203fc003878901161c1c286897b12fa30dc71189df146e0f44254928b09660d8c2a88d8f0a3e1a347864043805e12dc00a80c1010203fc00387890116000c19b816e802b010c06080031006151c5d7802f0006020425b80ff000e022c00a850f22320a6c0178081000e022c0218003018212dc07f850f0f121f1c4f682e7002a3b54401891d0a8e285c44e89df06c60b8433b827b26ae1a846b885e6818300bc04080ff000e1e2404580c1096e14b40a887f920ce43644bc897d1832277c1e88e1e82df1f1c28789ed1daa154c1728a33146a388c4ef87bb1d8a4c9a091c5630b4d03060608081005e12dc003808b22321b2c001804307710306017808101fe001c3c4808b0f8e12dc28789ed018228d44be85530a2e487c2948523227503060178081000e022c25b80ff0f8e1e2428789ed05ca0b9c76a89df14aa03041b182e10cee09ec091818302ea25e42c38cd90b4e17e43084123805e0b84040850f01fe03044ef8007011612dc3e3878913da052c0a28387033a05ba040c0430006048c04080fd059624746f9408185660204003802f0116419c61b8a371aad0b86335800685670b84091800305660c4616582eb8d960872159c2e1005e12dc003808b0f120204833897d13be0d9422c84a906c630dc51b890d0246010c15984fd0a3a2ebc33b866b183a3eec392827e85c300bc040800701161e2425b906712fa277c1b18319251612a44bd8b810086048c48e800321de1cbc37986830d424d5a091c081005e12dc0038789011614b40a887f909de039c0918553146228d460c89df07f216c41b24123805e0204003878902a2022c29684b70ff23da418c84ef12e2039c18b80030566010cac28122856703f4663404783ea011a14dca3512fa154c0c1851d027e07ae375934e82eb001c0c18979186e336451b85530a4605d4695858510a103060038789096e243433b866b0116277c1b1885f0a520c7c4458553106628c451b8d6d17e630dc47a88f30c16060a040c02f008602040f580c1123907ae040802f00863704060c4b7000e1e24045907b186a156c07c814b146a25c4170408180860304040891c8183010c6e080818182020401780070f12022c00181eb01ce0acc28584ff0536282c4b88d0f0b0e052c4bc897d160e336452a81750ba6169a14dc0f9096e001c3c4808b10be14a4a038b07146a052c4ef890d12e20d9444589cd215907ae25b80070f12022c0c48cc712fa14a429189df06ca19ac22c8aab1415046e37688030a8e243c12380408103010c01784b7000e022c00180fd031230dc51b93071ab2019483d8007011603f40c48c37146e501c6c680431ab212dc3c4897d13be0d941718a55084a0f841ec8397026a004468f8e7f10622ed44eb856127ce046a032c8031d9900be00180430102001a001c065000e000c04592ad186e28dc7dc4003800e19f40018065005e03fc8cb402f80ca009c021891d0536039c017800305d603f407c80ed00ca14ac0a680070826155c53b8a31146e322c60c8c371f12323c62c8945132e07ac1a98c8703fe07c449d83110fee139c62241eb887e110c0f542eb80ca14ac0a68007011212e4637429b80ca465c001c0070cfa000c07f80f901da) (ReplayFast.packedGroup 6 0xd8c40a837d253d021e02e800300a62484021850d09f61b2c043840106a9017602e80070086043461b8a3712f2322c029800301361eac2978db10412154204dc05d000e010c0868da515be30dc51b897b1c4602240bc405d800e010c086897917e6322c02980030a1a13ec283805d0946153c4c08b1115ee021c3d58db10dca1e4c0f3858510ce1e5c5ee40878086141c27d805d094634ac2868007021a369456f808900a603fc001865d014e205c8668b2c80bb001c04480430a1a000c0298921131a023a029c04301fe143c8cb8053008603fc003808b0312000c02e8c37146e143c04d8551010e246c4bd8b6b17021f1c711835907921c3c2508ac5008603fc32d8505015d026e029804301fe001c04581890a1e1f1c4bd8e2311aa1c3c4bc8cd91702000c04385210a4e3a5c66b89e724a604cc16a809b0abe03a435085cf043649e431c40e98792179c42a80e88267149c290804301fe001c045818912f6388c38787c70a1e0f241ac8b810cb602be1b083b280a7000c04384cb0086143c3e380ff000e04cc12d8141124a10a469b814f062a27440c282e312f625e41bd8b6b1c462e0403683c900ba2b1432d80af130e09cc42a847b004243840294141810e010c28780ff0006001c0a3891b158a18044bd8a3302823a5c5e641338006021c26580430a1e1f1c07f8133124a10a40a789d1030a0b8c4bd8c3706f62dac5c08a3700da154402e85210a4e13d45624133810e010c28780ff0006001c0a3855b123628cc3008ac4810f010c28787c701fe001c044810d12f6388c043814d0a563b1463781279302037633c8576810f021c02187c701fe001c086897b1c460d6461b8a3712fa267c4bc8cd90112143c25a870f11aa0ba42a885210a4e3a5c62f844524a626145718b0b0136157c06e8ec70426078c0f382990b2621d430740dd800e022402e8043021a25ec5f58b8116d6143c3e380ff0cb6037442a88a681bb000c32d90d3130d02be32d85050089021e0218003000e042c04490e500bb010c28780ff2495010e02e80030086378c05780dd024e03f40438003000e3ce460e8740809f2814222899313ca013c0f841278086037404380af000601746f180070c5e325c0938f391839049e003805d011606244bc8cd90006010c6f180af1b82053404386db0f86049c60c8c8b0cca19c47df40dd810e02bc001804300ba378c003808b1b82089c6a64087815e000c021805d1bc604cc07e808f026603f4043800300ba02bc0218de31589021e099805d000e022c647897d133e25e4645814f096a03742958086826702bc00181270306017409984ab0942127c06e8003024e001c0458c8f12f62e045b58da5015e010c6f18ac5184a196c28288590f22035c3ba831b0fee16143ad413381ba14ac001812700ba001c045814f0086378c637851105aa03ac59b412780ba43f406ec0af0086000c212880300ba378c413408798de142c27f8086815f0174003808b0a5e053c64786e512f230dc6458a37054602bc332925b041a155c3388a0c815f009c001804300ba378c09380fd01ba0b5405780070116323c4bc8c8b1b62078461b8a370a5e26341068557093e56141158ea912e200fc05a412780ba0374093804300ba001c0458c8f12f62e04372814f004e000c6f192170fb22cac099861718c61c9442485bd128623841878acf0d421f4c2f44127800e022c6478979191636c40f0852f0dca053c1518c37146e33643aa8b05131a083416a84ff093e56141158ea91922266405a803f03e208fc2c182b881bb0174003808b191e30dc51b852f1fb501760218003000e10bc0a7805d0996049c3178e33004e3d4c48f8907154a1ff40b8806d0302039c06e4171885e0dec1808d82824f000c02e84cb008624940938dad0165049e0218003124a01742658c2510b2350c0a7852f004e1b947108397042a05c4073846f024d05c60018925085e209c21787d9165623e41808b2907a60dea02ec0a100b9021e0438e8c80bb010c02e80b30a56000c49280070112053c2178827085e1f6460e8c9b06024a9a059c003124a370202ec00300862494217802700ba05c4413408783ca078c3bf405d804e001c0218003085e021c90b8b2b058a0c04881805d06e9021e0a78007011206044bc8043000610bc0148dc90a5e1b940a78c8b054a2fcc66c8003000e23dc30a88f91142161498a407b923e485a021c00700f6010c045814f191e369456f80b30db62f4c2ef8d00808701ec07e8043000e02cc36d80a1049a07ec29587eb091e021c51b89c11bb607fc643845108f613744d141fb884207ea126c0b301421b6c0a7807b01fa03b419486a5047a09346808a9f018232ea126c007091e28dc98689c10a5605340018329099a13fc285866518a219c423d896b18260a72059c07b01fa010c001891b158a000c021807b01fa02cc035424983ca4ef2059c0070112323c6d28adf186e28dc0a78329158e203c9c9882f0fc61de4764407b800e02cc045878700f6029c7c886652b22430a0f9c821000d067600385e50bfe169a059c00300f602cc0ce8633029a3ab4295919708a225e460c86db0fd6136c129419d8086000c0ce8913016601ec0a786db030a30dc54f86f70d42240400184cb1136101a0cec6cd00f502ce050807b8086000c03d80b30307246c24a9096809b)) (q (ReplayFast.packedGroup 6 0x39407381391f06001a072c0070116419a063c003004e0b3c0038787011603f40c4897b1b4a2dac5f58adf025e445406340b38196000c0178027059e005405980470266026c07280e7025604e68d690a7039a1132095c1f315c230ac3fe8027000614b40e040e5800e1e1c045832923dd02ce001802f0165032e001802f004e0b3c00a80cb01b2011c0998ce101ca44a486e812b034904ce2648ebc81cb009c0f540d9800e022c013800301fa06244bd8da516d62fac56f812f04b1032e001802f004e0b3c00a8007019618c408485410bee039c35f92c88197000c059c027000e144412c402f802a001c25a80b307e202cc00a8007004e000c065892101b212d400387870116009c07e8dc30a1213f44bd897d1b4a2e044cf89df15be00bc759937f19ae15b2059c015004e000c00380b30596039409c90e303e5039601382cb000e000c09c80cb896a001c3c3808b065207cc9c991ef15c2278461583631fb6012c10540b3802a12d400387870116009c00180fd266a370c490897b12fa30dc5b589df146e0d8c05880b300de1544376847f0c621c24350827304ee138c22f95aa8167001c3c3808b01fa370c4be89df016212d41b1899f12f62e04013850909fa19b467d8213037209a445d82fb176a271c4e784a7063e24c438d85c1148d00560138003000e039400a80b306d637c2059c02701ca000c00a8007002608040594015800e009c00980e500060b3c9ee8e65099611b400a81430272001c013801301ce000c194865b0196205c0d1881b0fb23d94060912514321d546bc844f08ee12f2072c0270006001c07281490596053c099414980060394217800701120054013801301ce05ec41d814902a20dac83389791d1630643ec83bd0a5a344474e83fa8293000c492842f242e470459540e5800e0054013801301ce000c03780e512360362072c007004e004c073801500de02240c48da515be25ec5f58b6b025e03920a1c533028501be00380890312369456f8c37146e35dc8d080a70a4612b4037412f80060ca432d8abe802b001c01380130006005416793dd1cca14446f84015804e000c003801502920b2c097814f86d61b2c7af814d848e3ae2097c02702920b2c003801301ce0054001812f124248e2097c0070112062461b8a37142a142c0974149800e009c00980e7011200540c4897d133e25e460c80030a2214240bd883b09fa052421781511d161f641de86170a5a326c1fd837d062a33ec1ec837905fe127c09a8679042602e431c8ba50646335a0a4c4fd0a12001c013801301ce0054097c007011206246d28adf115e162c2928d2b19ae3d943b44015800e009c0098003084204bc1658e650266005409cc6310a81005600380270026039c04481891b4a2b7c61b8a370652142c27f8817014e1f6403780148267001c0138013000624941b9412f800e009c00980030a22142427e89210b56001c013801301ce02240c48da515be30dc51b80e501d7029c03740e58006009c097800680df001c8988d2b219a017640b88190cd23d92029c6711e79010e32e8bd2804f010c07f8053232e000c0218053004e143c286846a80a701bc075813301ca010c037805301fe001c045818901d604cc0a48c37146e25ec5b5869f0a02199402e85510cc612841d3405d808603fc0378007011606244bd8b6b00a603ac099805d02921a7c139866504ee1f342808e230a4e19c46118639130a335c6df8c770d1a04e20a4c50d01c9050640188ab121104ce02180070116014c35286db0de103ae02180ff000e022c0c48c37146e014c925820d010f13ec28383d480df014c02180ff0d9a000c0378053000e247c07a406f80a6010c3e7806f010e0396001891311563a8c424884b23d9021e029804301fe1b32037c053008603fc00380e50cca19c42d282230c31017605080538006014c490805d010e01bc36582d501d61c32043c05d0086021c21a8007011603fc7568c37146e25f44ef8979183214ac0a6802700a6000c25a85510a1a13ec36590410f0e542457f408780ba009c029800300de02bc043809a815f1b2c49092eb1eea13044558bab0dd22cf2043c043000e03fc02e8ead186e28dc29591351b4a2b7c4bc8c1912f6388c0a6865d2a12021c2a883c909460dfc6958f651405021e021800701fe01747568c37146e14ac89a84fb0b1501be02180ff00ba3ab461b8a371f3d0176001805312420174043806f015e04cc36582d50e1a086c374814f008603fc003808b031230dc51b8979191625ec711852f080236c42a882a3088608dc0f0849f09ce08ac75483c3016a0b9c01f8c59239504ce00180531242021c0378133008605040a3c49f00990506003808b223104ce0a7804301fe001c045818912f2322c29784010dca0522057c06f010e000c02e80531242010c28684fb0d960b5438684010dd101be021808701fe001c04581891b4a2b7c61b8a3712fa29544bd8b811c462dac02e80530cba01bc3c3881502fa143463b83cd079217f43cd87b10fc60674ac881cb0e36157c74b8dbf0aa209b425085ee810f000c02e80530086132c043809b0a1a01340218147000d026e001892102ea001a043c9210429017600180530086001c044810d12f625f461b8da51c46277c51b8adf00ba12d404385510a3a14bc20280ff000e19743c3843d0792) (ReplayFast.packedGroup 6 0x19c48f78d0f170225fc0768658815f0054003862f00e6000c05780b1123e3d4a058c0150db2001c04586a5120e3404552814b028a1ff461581890f5a25c462c8210815f001c04580150f0e1f9c7c88c750cca19c407680f92219017600a80070c5e01cc045800301fa01fc02e80a5884a38ca03fc015000e022c07e8189186e19c43328a37134a478431c864f223e153ca294073800e009c009800300de132c03982c7246501ce00a8073000e009c00980e71bf630dc54f8a3712f62dac317806f00061a7c2f586f70a221b642f685f51c3101ce0378007004e004c052854700e6477c7324073814a10840018015000e18bc71980270026039c037869f00ba0304039807f0652206a02ec0150d3e001c4d28189014e1b4c61b8da5153e2b7c30d86712a9a017453f407f802a1a7c05284210006001c3178e33004e151c00980e700de0304039881b10321a64057954d027e30e430d4073800e01fc039801515ae2b845c087fd074902be00380270026000c6348c6b18e600c409a40a5800601bc2658007004e004c00a80a51c4218bc36c811902e201b44d240a5800601bc2658007004e004c05293811cc9029600a86d900de1a7c4d280c115b5026e23a8f7481131b1400192eb1226009c4808c89183a0292037c0a1002901962248ee680531f1c1ac4015800602240138015124a0c0c35f8015800600a401382cf01361bb49518015000e01bc0458707186e28dc2868065286603fc4bd8b6b0006009c014809b25ee1a841398e230f8e1c3c7628fa30265019600a80ff000e01bc045870712f62dac2868003004e00a404d92f70d4209cc5f58b811c46022449285471006019450b87c7113a0f242f488d109ce157c3da801f01d1026e014806f002a143408d86bd011200a40138003124a33ca044c0030052009c04492f70d7e01bc01480150a1a0362044c015000e01bc3c381310d7e001c3188029004e4602037c0030052009c00a80070026002c03786bf25ed01be00a8007004e004c005806f01d60f3a037c06f0a5a009c0148003002a001c009800b0136143c20f407184b623dc47c88a108fa3142037c015004e00a41678003000e004c265846d00160a42017c51d03d500a600a802700520b2c058806f00e20bac25a8007021a30dc51b897d13be25ec711808901fe1f1c2878ec5286600ba038c06f0162001c00a810d186e28dc097406f816200a40138003000e01bc038836b015d01c60148027000601bc48d811c80df009c00a8007021a30dc51b80b10a5a44d44bc8c1900520b2c00180c700de36ec07f87f90112054430b83fb19f6091c365897d133e385c14381b70426127c4a8406f81fe01c403740c7802a001c08580ea8163009c01482cb00060054003810d186e28dc05880b50d96248490c40b58a1e4ce2058c029002a000c00380b50162042c59640b5804e00a4165801501fe031c037842901d61b2c05a4139894614a42a840eb804e0cec00340c7804e00a416580150a1e1b2c0388429016b0aac0a640718a0e13ec003810d1b4a2b7c61b8a37011203fc075402f8f8e1eec6c7877515fd00a600a850d000e043461b8a37004e002c99c8012802b000c038802f124a009c1678df300e2009c0018df1002a00a4003808b01fa062461b8a37018e50cc4bc8c1912f62e045b5802700e20544167865b2916261c13987910dda06dc1178139093e096c5b8822d03ea341c05a92e700220b0428e896919d608d464d83f30fe236ca09cc0fd000e022c0c4897b16d6196c139822f17021e444c38c37146e50cc4be89df004e154428e851f1afa0b040fa8173017204cc22f81c306ca0d746d9877506321a4c3794133804e302a063c00300e200a400a8511030613f42848007011603f40c48979183225ec5c08b6b02a2009c29687f90ade185c74a8c9b26fe335c31c8ceb0abe1aac0e285e30b7e2dda038c0c7004e0b2c00a8029000605449018c37146e01c4097c52d1fb5031e00a84b5000e0fb40038679018e4e0c9bf40c781fa00540038dc3186e28dc01485251fb500a6001802700520b3c063804702661bac6708fc71afa44a412291b2818f000c01480271be2031c00a80030052009c01789250236200c97b85472829046e003808b01fa06244bd8b6b130e196c61b8a37004e2f344c884770a46096c88f80cb992202ce03e80a38ac6157c8a04029805e10940018925016600bc09780b10146000c4928015005204e2058c0270596000c492811a805303e407684b5000e022c0019405267200a461a8b1d146a28dc0a589df12e225144e680cb01ca035c05882fb0d660c4a06bc7750f02035c8bc871a8273028c8b28014825f028c00a84b5000e022c357412b8d761832051c02f084a000c49280a3016737f405940a3818e000c0178425002a028c88880f901da001c0958c37146e561c06580e08257001c27f850b096a022c686848309aa251462c8a35146e27a4ac2898b133e277c1c680d706c621cc33c81d281af1dd43c087ae8147009c06382cb0006005403880070116062461b8a3712fa29544ef897b170213fc285913121de34ac4e580cb01ca1e4406b87750b0a02c405185a681cb1aa431c40cb8cda001a063c02f00062494288800302d902ce35e8cd51ce21c8a017c015004e000c01782cf019602cc0638047013604cc0f98ae10ffa))) (q (q (ReplayFast.packedGroup 6 0x27a075c0030355038e00181b281b3000c09040c7800606ba060c003036902f60018b588173000c02c82d100de00b404880b9096a22c45fb89908173000c02c82d102d602dc60b80a719c20bf45ac40a78006305c1cb8423014e105205bc00316a23bec19880e3145d02c62638ce080b3000c02c802d01220b5c03780b1096a493c00d40b18fce14bc0588787282102c600187e70dca00b4048852f0652006c60b80b9016215545188a3719162fcc60288f903b623dc40894691eca22843b68c9115e608fc15081e5080502c60018c17072e108c7bc401b8006049421181ab173a0bfc00d947e815f020c03b8b76814f0da45ac405f9d36155202cc3290fce26c2016c00300be00b402c82c9014e19f434440a7805a0ca405387e9102e2b7c5fd8906814f000c02f805905920494016842302d606ac33e80030d0202aa02cc05f005a016433e80031c361a2202cc02d00c219f402c4061865214b43f493ec80b300b416e800300be05ac211802d0a3a028416680ab17c247cc08a9205057500b6001805f05a2016409280610862095c39e8bff005a000c09283e080c3017c02c80610652249c05380030f0614b49a0893d093e12e402388e31779029e00186271ead01860018059024a017c168842302d6004c12b80030f060ca43f3881115c230ac092805f00c21a0c6c68b9280c3000c092851d0d06489a02cc00300b21444030805f00fe18ac218868302ed01fe3c190ca80b3000c03f805f02d6108c32d851105a2029c3158efd1dfe06c425b80e71df61bac2aa8059129a0af2053c07f0a22018432d83290f061f9c4088ad715c22fac615866b0aaa12946d1407f80be01fc001816b08460b443158efd03623bec3758059178d01fe294851100c2196c19487830fce5462030c00300be0b44344862700de0ca477f852d0fd212dc3c294850aa5017e02f867d125201840018c9480c31b74352852f06523d9c54e8a9f15362fac6028bf30daa40a421f850b0ebd017e001807f0c5610c402f812504ae01847378fcc814b000c95a40618006018402f82d700fe049439e8257086202947678fd7016e54ca052c00300be0b5c03f81250c56224c045c00305ae049435f8bf080c3000c02f82d700fe049439e8257027e14bc055806f015a1b943fc8fb9111a28c46458c1924da0fe433d92e480bf000c03f84310c5614bc288808905b23c7c3fc86e50116029422d80a7096e238c77b873d1fae3bec030805f0782077c5e040a78cee3492052c52f02be1fe48dc86e50cb6029458c8a6714e622fa052c65b0a221ac47f58da3094a3492045c00305b210c431580ab0e7a06cc80d8efa8113144432d852f097215545198beb0d6228c45f986e5205219bc6bf86931f162dfa03fc52f0652249c03f808901161e0c05287e910222b8456a895519b22fcc372815f0ace4f1481487c326c2329483c885f291a10e419589d513c90296001892700fe0224045878305ae0494194852f0dca1f9c4088ad715aa2fac5f9866b11ee23e444f885f1b6a19dc67b8a8115222574ac282ed0d62336c350870d0d2e4c7a045c0030d7e0fba044c3290a5e1f9c9f5933680df000c211806e80ff01fc3c1865b0a220ca429786e50fce204456b8ad517d62fcc33586b11fd6233c8148d6c80ff000c493862700fe0b6491583ee80ff0ca432d866f229501ce001865b278d01be00186270026045405e8efa80bb000c0738efb007e1bca013d0b51c4900560788b768027000c31390148017000c3138f00800f1f9c3e4400380ba01bc013807f00160b1c8d6807300fe009c00385470005001e02e87c7011203fc00a8dfb13ee30dc1a79200800701743e380150d4a022403f8003000e004c04580b10e0e1bc448c880312f61b444dd8beb1e05004e00a86a5014a001c013801300de002c163805d002a01b45e18c3b0de2034c90d40a5804e01bc0058089014a01fc02e930b02520ab41bd400b811201fc02e80ff002a009c003800b0d3e146400984ab011602bc25087071aee25ecad58b6b22d5022603f805d00de009c287850d058e46b4039c07303ae1bbc853844d048a1fba03fc05d01fe001c03f823b237a02240608d770116029a060c07f0112005402e80ff237a08ec00385290a46029c04588b31af1029e001891f002a03d400340a580ba03fc0378003000e127c8d184ca811301fc00a86d900ba03fc35287c7145501fe03f805d01fe01bc00a850f011211d403981d7089a02946fd854912f211f45f983e2814b009c122806f00e6075c0ea82c700ba44a46708fc70d8a04dc144408980ba141c27d8015000e47dc6959399186e2a7c30d8665051501fe02e8027000e002c03f801280e7009c03787de80bb01cc003808b00ba05440c38da515be517405280a7011202be00a8007011605440c38c37146e02bc54f869f0c364dfc7d540af894242a2053c073000e017400a808b02a2061c6d28adf28ba000c03780a5123211c461b8a9f146e1a9450a82270c3615642928a0a814b0054003808b02a2061c332897917e6336460c8003229e1fe436c83e30d4615bcaa9861480bb005400180070c5e02bc052805d00de009c05791ad00e602c405380e70b51029e05880070f0e022c00a800303123e440538c372a9a2a7c94786a10c3502c600387870116005435292b303e60ca43fe8ad70cca) (ReplayFast.packedGroup 6 0x157c1c9801f108904e601387c717a62b545f98cd915c230ac56b8e230fce143c29786e50aa623dc98484ab094222843d9858702b6185208bc0270f8e045c5e94031804e1f1c5e98ae11856278456b8beb0f0e1f9c28784b5011a38942a983630cda12c417485290a460b3c1669062802f009c28787c7029a005c0bc80f5020e196c09c819502a2067c071813f023a06b40a281690dca004401880331e5651b41198231093e132c2aa8a3314622dac5f58857191609dc7f581e9032e450209cc01702f203e44928ca081f31a0c00340f5831200d200bc0270a1e1f9c4078ae115aa30ac5f98017032a02c4354865b019214bc372855311ee23e412d8071094a536a064c151032a058c0be81f51bae338431040b18fce009c4078ad517e62b846158ad717d6001c28787c7119e234c450802d01ce08dc0b181ad0dca154c47c887d00e1005e3f38027101e2b5c71180070192005c0c686830d42196c01a80b102e23f440a740b1823a053428787c700061b240be802907920cc4171837d06e202c420a4017800e032408e87e7004e203c56b8beb0a1e1f1c46788d3114220c43418017031200d401680e70006024c0a7824301ea147454a40f59a32361c16084c109361bfc44a40c9804e1f9c2978a94805b1f1c287880f15ae2fac4698b811c4622ec4d5802901d2158c230802c806b05340d280f902fa053c0b480e2802f009c3e3850f0fce203c56b8beb119e22845708c2b1c462dac08389ab04ee00a409c904c800f009c28780170d4a028416880ab023a05ac003813102ea038a003c0170db2001a00bc17b006a005c09882d7016a0654055819f01c604740a281690062416a05ac65b004e041c28787c7016a28cc5b58e2317d609cc13b83c911a6139c064864d22f20e4c4f28aa312d619bc3da4017804e00d40bd850f0fce203c56b8ae115aa30ac5f980f5032a02ac17680170d421aa432d85910622154c47b84a1114206f2188c50f0a52148c0de40178fce009c4078ad717d62e04711850f0f8e233c46988a1002d0bb6013850f020e1e740d681450aa6075457e401791aa17f44d580e90c92005a07ac035004e143c3f390e3101d02264bb80f4806b053406d82ed061a0b5c01a8089081500d6056814d02f606540cf82dd0b7200d40a242d783120b5a186c14d031a047416e40db815a053424f80db03250c0e0a6817b06dd0bb63f38027101e2b84615850f0ab50bae2b082e90f7d047e07983810791043604a810d031e084408f80c085c30be484d857085bb05ec05680e285b3055430942d782f6004c04a811f02890b562878a331c4d0b4e03680790f3a0f242f483810cb10b4636e852f185d03361e485e7019a4c82016c2f913922792013c02d0122028401342cb85fa04849bb4027804e05e4016892500b304bc64c4027804e14b401680910fd2203c57089e118560b2c25a855300b21e1c0468eb3017319b433c943880b3009c3f4880f15c230ac296802d01220b2c25a855300b2271456a8cd901720624092817b05a20524108824325310b46285852d0fd2203c57089551d2a2b545f98cd9065204fc0c78ca50ade004418d90ef0b125612165c0270a5a1fa44078ad500b22b844e28c2b19b202e44aa8189024a02fc0a7824303124a6205fc18501d604fc0c7907905fe224205cc02d01221b946a2958724da28542df82da80c305ec05680c080b30184013c02d004e05e405f4027830601640c6811d00de02e409280eb004e0b2a167c8cf119603942308cd6804f00b404884b50fce009a166c31f0cf22a42165c11d029e029c67082fd0179000e0018b508593000c19a42c7800621e2162c0032751064e00181928573000cab442b380064242156c00306190a6e001952e8533000caa24297800655aa148c00311250a2e00190248513000caab428780063c7a136c00319b509a600188e48443000c1104267800640da12cc0031df50246001809084af000ca48424d80061a2210cc003043108ee0019294846f000ca324227800651fa111c00306b5086e0019330842b000c98f409580060252108c00319f1082e00190f28403000c6e941fb80063de20f9c00324e507ae00190e683bf000c8fe41db80063d220ebc0031e9d074e00183ee839b000c84441c3800648120e0c0031c3906d60018fb08367000c94d41b180064a5a0d7c0031d0906b6001927a8357000c8f941a780063f920d2c003034d068e0018fee833f000c7fe4177800605da0cec0031dfd05a60018168832b000c16c418b8006062a0b3c00302cd063e0018bfe831b000c168418980060b5a08fc003023d061e0018be2824b000c0924185800610b20c1c003084506060018bbc8127000c04940ab800602aa056c003015905f60018de082f7000c3134179800618aa0bac003104505ce001819482e3000c0cf416d80062eda0b5c00305990596001893282c7000c5c94161800631e20a8c00311c5053e0018c16829b000c213414b800610ca0a4c003035905160018b9c8287000c314413780060b4a09ac003059104ce0018bb88263000c215412f800610c2094c003104904860018a2e823b000c0b5411b80062f8208cc003197d04560018b488227000c0b2410d8006058a085c003031d03fe001811481fb000c0c640f98006044a07ac00302c103b60018b9a813b000c04e409f8006)) (q (ReplayFast.packedGroup 6 0x2e046158003004e485408386ab079a156c229802f0aee3142013c65d242a041c1e680e90bd2179c4f4904d0b7e3244a614003800e053428e852f061a1e0c007890515b2243456b8b811c461974012818d0a4606b43358067079a0f24013837d0d42106c20a8f7d0f4a0cc43c6809d019205f45a088df000600ac59c409d8d56454c038c02f0c71019e0738683046d009e07485e906122792012c51d0a5e06b4007850d2429003e28e814d035a14bc0c680a70516000a003c0270a1e001c296800f0d4a4a1200bc0ab093e08b411581d503ea063c0be814901d610dc0ba400f802e003c32d86a9004e001c29687f90a1e1f1c01280b1146628c451b8e231832336460288d5023e3a546578c5902f229fc36f85830cd618540af82f4804b005c007865b03121aa43508027000e14b43fc850f0f8e009471188d5023e019c5188a3718322fcc6028e95195e316453f86df11f221740d9406782f6005c007865b0312009c003852d0a1e154c033849f096a10dc055809508da030200bc00f0cb61aa401380070ff2143c3e38017016228cc5188a35146e388c5f58cd917e624346028caf02f2099c3358a7f00e2027441b88cb113e02d401480e70bae351410d40b585e2454c3b8893e813b03945f986a9000e14b43fc80270a1e1f1c5488cd7119623cc1bf80bb1b6901c632d86a1000e14b43fc885f0b2223e200bc17b001e196c0c486a9004e001c29687f90a1e1f1c0128e23016228c451b8cd917e63014657814b04ce018408680e702fa1b946a28279079a00fc7f082f310e9003e01380070a5a1fe428787c7002e003c03880251c462fac46a811f119e234c44f88a1016228c451a8a371832277c74a87b3128a44ec12d883f01ae36cc1af4071801e005c01380070a5a1fe428787c7087e1284a1983170ae628cc5188a35146e05e47118b8117d630644ef88d5023e233c4698e950a6a227c62c8b77128a04fc57380d721160d7c04682d305d218dc3358844801f001c29680270a1e1f1c0128beb013a02c45188a3717e63014038800e8163009c2878e27000d027601387c70a1e00945f588d31702388c00b80070a5a1fe421f809d01ce041c0588a31146e2fcc6028caf02f2099c10d8a99106a4f02058c027000e14b43fc850f0f8e154c4f7849f094611e41338151194a06040af94ba813b009c3e3850f000e047c29687f9079a1e442f485630abe0be44e389cb184624c4573815d23722112033c17b004e001c296850f0aa6127c25b84b5124a02ac0ef81810dea019c2c740719b461d7c36f9028802f05ec01380070a5a1fe428787c7002e00947118b8117d6047c46788d3114201c403480e7020e062404e8553093e12d425580ab030208b43d9844503c207540ae8e95134e07ac4ff823f0dca270c153409d804e1f1c2878007004a388c08f88d50a5a1fe45188a371832301474a8caf0f6620dc41f92af03b101a63e388d50e1e3e5c0344071804e1f1c2878017004a2fac46980071c46047c46a8b8102f614b43fc84a128660c5c5188a351832277c74a853507ea24c409f815f147e063403480e707620524036835c80d317a45bc84f2802f05ec01380070a5a1fe428787c7015a005c0128e2317022fac46788d3113e228400f80e7020e04140c4814900c204fc0a58ca5102e2b8456a89551856336483c85530762096c2818cd7291a0c9c38d8615107a1b7c548401f8b5a007a012c02705aa001a00bc0ad02f6009c003852d0ff2143c3e3843f002e388c5c08beb11a6007c0738107031201840a4814b027e205c6528ae108f240e200fc3cd0bd21cdc324802505c1005e01380070a1e1f1c5198ad713de003e6578266800f009c28780170d4a4a1400b86a5000e009c28782d1023a028428e8529003e003c073806902361e74316813080d305ac0c3809d0486086416082170d160452007c5230a52009c00780170d4a143c0348a9d120d01a63e38e2317021c3c9df80e8806309ec1b1401f802e1a94013850f001e0b4436c87c7020e144c3a1912d1539003e013814d003e054401884cb001e058c1bc837b19060ccc0198e751016225a007c00f0062007c00b86d90d4a001c013850f0f8e1d0c54e8aa515362e045f589c518562fcc46785551142096c0388c510fe611ec152813f02b61bcc0738107026e08da007c01f02a2053400b86a5004e14740d6852f058a05ac05880e30062132c78e837906f6320c1998033001e39d406a880b0836207444a4031802e19f4003401f8142005e00f8179026200c40ca819f00d205f432d8017124a48ac0d9406982d2068a00bc007002e1e2425b801f02f204c4018819f01ce0654013850f0f8e0bac034811d0346038c0be806d030e27b406980d505ce02d428e8553146628d45c08beb13be179c7f583630cd609ea05ac11d083610546c384971c7901a6013850f0f8e14bc3728553146628c45c08bf30bce40a433b866b0d7500c600f8179002e001c05a818901f20bd401886a1036500c6013850f0f8e14bc7ed8a331c4623545188c8b17d62e0451b866d0dca233c450803101ce03cc5ef8c3080631c14360815b06420982017c52900d1007e00b8007022e007c09c8031004e1f9c54a811d005d007e00380270f8e2f4c56b8beb1702388c3c387e70a1e041c32d8c770e4e1ef445d89ab0792215446985bf1142) (q (ReplayFast.packedGroup 6 0x3ec9a08003014214dc2ac8a37180a28d44cf8005000e1d240768779195e22bc207893f15e602bc5bb81b9042619b40f2886681f7054c7fc40ed815a06140bd892102da16e490983f6800b000c00287e90a6e4cdc51b8c05022628c45f982791466388c5b580070cba041c286881307921dac1c18b7f127e2c3407d90530d562a02033c78326810016372806680030fe4076879f09d2000400293cc80cf000c3f48537266e28dc6028a3117e6306464584b91a9601148a488f710be019a089c699149103b61fd83f906561e7ca43406780061fa429b9341115e1ddc38d894713d60cac1fd83f502a613a41c8404982f23262022c15927a1000e003814d00920aac022811d19c2019c0b58003003b08ec15d400380920534022811d00ce05440b580e302ea001c00182ab003a1b2467086d90d3e143437b8a9d16d609cc11782c10d161a5433e891f24fa2cac454401d99c204740a691250226093c0a7841520de0072022c04500ce068c26580ec8347000c024804500ce04dc01a819f8cfa05d208cc49f01db04dc0a682011e3a05f413640458232001c0a68003009214bc36c869f020e143437b8a9d154a2a6c5b58e23170227146158bf30a0209dc3e6855508aa03b40228c5108fa34240c0c7d91d150116286810704ee115442a9029094a335c695871b13ce1a6c1c98045079503b6286810704ee115481884a301da3daa08cc0070092046409282ee8227053407f8113072e0f6c779899d1a8d046600380490232000c34f868109da127c0b8ce2101fe0a5a08cc14d1d160464595814f23810126001814d000e05c4024811d026a00d431680a1015a046c11d817d1bae4ec41408dfe8093012432e9467000505c602480030fce1b644ac40a7820e528204ec14d06ea027406340498006012404fc0a101210126024814d024a39a45a687230666019c0928151026e09b417f822680cf028400140498006019c04f869f0db21bdc54d8bf3153e30145528c2b138a1f9c29786811a1240a413c855510be220425788110d3219a420782b7133208cc65882a3009207c2033c067013f0b2c05340678a1213f4001869f000e1b742978f67153a2a7c54d8b8114e62fcc3f380b71a1240a413c88f710be4dfc66b8a4d162251ac30687f50b0e2ddc2b181030bc5000e003809f00ce000c4828ae11856155c0c0800702e22484033850d0d96238408e884b19c248520c0c067120a2b8461580030aae1f9c0018067000e241456a8bf30dca23dc44e81711242143473d417180ce24145708c2b000605c42ab417f87920f1408282f882e3019c4828ad517e6336456b8b810fce1974001814d0a1a0b5c33580d70dca055634180c881af13ec283800711f223dc42f91f7017616f43068a810b0e157c4b785e48177217c72340b78b7e0b6205ac18d0a81019e0038067013f05e44f14067816e02ec05a80070fce019c490809100061b942ab8a3117e60b2c47c809f10b2035c09cc49f1849019e18686e50596019a076c15b19d9035e37287e70aaa28cc5188a3716d633645f98c0511f223dc37287e701ae03b4408866d01c2161430686150bb217540ad8ba504ed0386070840e81db1b943f387790eda19e406ac6530b3254943064067800605340bd80ad01b6064c2dc85550b02254c518839519b2481c30a8067027e031a05ac2cb016a035405380bb00061a0c0768555093e0b2407f8e2081f3282c2228a811616157c355946b0bc103b637287e701ae1a0c3c18007146628c451b8b6b19162fcc3358c051a9623e447b881110be1a643348943127e2c2c4528a7f088208cc35581c519ea09c206ac007014e1b943f380bb00060534037817b015a0b5c06d81950aaa00ac5198a31146e2dac6458bf3180a09e46a588f911ee204442f86990cd2250c49f8b0b114a110411980ed075a039c06340bb817602de0c680a7016e0bf405ec0bd029d02ee09c80f9000e000c0a680bb024a027c5a684c72b0102ee04886e50fce001c27e85090176128c4c08b1115ee035440c8ad517e623e447b866d10ce1c6445240d59a561f9c3bc876d1eca0c2c2de8ad50cf233645f9860d11f2160c7b640bb89fa1b943f380072822035405d8669249a23da09cc0f90fce000c18680db03261b942c094110ab228c451b8cd917e6301430688f9102e16f43a48699201904ae0ea826c81f303e43f380030f0632e456a8bf315c230aca089337022e1b948ac41179eb609640b140f98fce000c0a6830d05ae036c37284fd0a121564a088a31146e1dac3bb8bf3180a490c18540d78b7e3fec0aa832e813f024409281890d96006c5f8809f03b9035637287e709fa142406a881115ae2b8456a8b81138a33645f988f90ca619e407c8715262a035c15240f98a1213f437280f90e322c4a07cd3150d72035e150815b04c6097c38240d58a1213f437287e70ef21db405d88f9262a194c2cf85990cf21aec3068a6f14ee2e044e285e504be0a8205dc76d0ef22c9453986790b3219b409540b5829a04940c48e611cce051404980ea814f047467080a702fd02c60ca8286813b0bfc0a2406781b215fa015c0ad029a009c0a2811305fe3614113848d09a1009e056814d018e0964145919b0901000e003852f000600960c6800f82f22bea001c51d0a5e009418685230a5206b4007865d120a2b5c5708b6b1c46) (ReplayFast.packedGroup 6 0x2b5428384fb19b22fcc13c902911f223dc42f80f8805f1a6c1748b790ac2284a012c007005e0094003802f02f2248c03f80010a5e47fc5198a311c4630645f98059020e14343fc86e502be352c89588f707f23c243cf88a50d361b3a03fc131193100be00084b700fe054c08781070a1a19743908ad715c2388c5c08c2b18ee154c335802f0a52148c69589e701d21aac31c415380fe000425b8066821f00043c280f719722b8461589e115ae2e043f3815300fe12dc2fd810f0ab6501c0b7831506c605b40368079010a1a642b081b116ee039c2df85e482df060c08e818d082a0e5c91e8187038606aa0b6c36306be02145da41538d0601fa061c669018504e608385010f9a4c82086c785268101fe0008785096e0434286807f0ab5043607b818d00021e1425b934100dd03de000878523fe01fe51b8c051971018e22088a4800b000429780038f0a12dca084001800e0014000800301ee04d4031891f029601fc0a884cb04762eb41bd81d51cea4b7a001c0070002018c00280b50db2000c34f810d0a1a4692086c00700020014031809f0169035e09c8554816b05e405a4063800a00040a5806301ae19f407ec13502ea043207bc13502960aac0928e61031e0b14075814f04863c9206bc063000614b434f80d701b3143494240d780020014031807f017705ac33e824c80ff0284031c00700fe00060028003000e018c00080bb026a02840a884cb047608aa05dc6d90a5a1fa4003869f0dee4a146328959153e2a6c27e8091180a2fcc4c088af15a235a2000c005000e000407e800700021b2c00280631b110006001800101762412000c007000a0004092819a8003018c0488005031a001c2a0817b000614b43f480010dbe036406b855681b31fa406c80d7946e301406b867914fd036627e852d0ab226049cb40018006018c29687e901ee155c8658a31146e1db43bc8c1917e630146b488af01ae1c6c586894702a6110c27480d90001054e6b48007114903de04887e909fa142407b8b29164a30ac602913101ae34aa07bc0910a5a1fa40038d6911f203dc5188a37183233646028caf115e206406b86990eda2c34695894328d6121c4f286e30c2503de3f4852d11f235a40038559226226046958b1115ee51ac06b8ad519b215f430640d7915e5202031c0030fd2018c32e881715c22b546158cd917e6035c33e83470db214b40a9864081af001406b800701ee03f636582470dd6073207bc00701ae1b2c001852d000a04d43f480630cba205c56a8bf319b22b8461584b90aa61a0c07681530da2091c07b8eb901fa1124223944282a713ec283852d000e352c6b488f910be217407cd1f719ae2934588946b0fe903b609a817b021903661fa815d0655035e00187e900c6197440b80bb95c230ac296931c80c700140c280bb01ae049403182c481af000c29680d70db21a7c63286f7250a2b6c25784a5153e13f43bb876b180a0c2a06bc003017614b4002818502ee05ac0a8800b0f0632e45708955017e096406c810b03ea1bac0b582c320a2124c2a540bb8006061400280bb0142063400540639cc2063a028c091020e0a7a002c0030a6e00140a5805100c61fe4372815f01ae054426580ed06f204dc18a91612539018e0018051000a052c00380d702a2018c076867d026e05e449186cb0e2503b6003900502f203e2031c0d702a2000c02880050296001c0ba80f9026e03b404a80c102fa018c0e040f9800e40140ca826881db05d40a58d9c80a30014003805101ae024433e807e81af0284003800500ff052c0bc8d9c80a3001c002814b00060acc0568175193220a449187d90db601fc02880a5824a04dc060405182be14dc003869f0dee2a9454f8a9b138a29cc5f981ff0342351430a8279229223dc244805103e2400ca35407f800e00140a581751932248c34082b2800b1b9405280030fd2197403f80ed000a205c5708c2b1c4e13ecab2845115aa2fcc66c8ad7170214dc9e2847d18a209e406b40ed8cba088ca5288832ac90016052865d000a01fc09b80030fd214dc00386cb02f604cc38586d102be24149e28ca515ae2b8456a885b10be21744aa8cd92a1202dc9b0948d1b5e36e4822877705e620e42b4873a814b001403f813702a2000c3f48537030a049404880eb027e03b43c1881915c225541fc837d014903b60c2800500fe05440928091000e000c29b8061125a1e9c98687a107c20e8424f84d716a60de203fc0030fd214dc03f865d2aca205c57086e502be271410482a480ff0014001807f01421fa429b800703121b2c0f9822f0dca057c93689c11916270c5398c0513fa28c459387c3195e41e42ac88f70d3213a42ba40bb8972019a03fc00501420186092818503120182002c0030fd2011437280050122000c3f48537000e054c076807f0f06019c27e85091032129456b8ad517022fcc13c914911ee02ec33480f882a71a7c7b384ed17ce2a6c4408b1e81db06140ca817b00c20b7412c8063215d001600187e9000a011632e8100800b1b9402280a1000901160018045093e03b425190cb26fe03ee33c9382800b001c00289210006011424f80ed0eda1de477087e90a6e23e49e28b290cd230ac38d816f0aad03b60c280ad05320de41bd831505fe52cc0bd857f0b71011600187e90a6e15645188c8b17e601148a488f7113a))))) (q (q (q (ReplayFast.packedGroup 6 0x160c362860d23d229bc53b80e71c4625541e3834d07e903de02580a1000e018c11d8ce101ed02de03d80050002012c050809100f2021405b867101ab168443a887e816f012c36c80070d4629fc8da8c5902ae1f0a05ac67101a902ce4f08955013f0d741d783f481131dd43c0831700f202142ce808914ee25542b783f502ae3f12044c6150c1a055c2de8aae810f05ac91a407b800a001c038891f00c6012c050816b02ea02ac0da807b093e43a401c822c80f7012c36c801d014200142ac8c6514621a8c5f9902b0ca63422038c0050002012c00e80a1012224145708c2b00e21e1ca08855700021284043804a80e3007402586d9000a00040508091120a2b545f988f71a1233645708c2b15ae2e04003806312b208ec32e816b01564534115818f093e130c2a984d7048a141c6c3853b086e1b240388cd7162251ac30685e70cbe1a8caa940718096001400086d9003a0284048890500c6001c4ac823b015645340c7816b0456130c1228d870a76135c5708c2b093e154c56a8bf311ee34244aa89e1090e21841fa8383075e22941af8b0b0ef6250a00ec04b0db2001400080070a3a14b40d680710fb21fb43f387f30262106c1be807b0142007434f850d020e1bdc54e8aa51c4630ac3e591070e3501c6291852900961b64031800100e2022404f801d0d3e143408386f7153a2a945b58c2b04ee0c142ad8c91095602ca00ec06302d606b428e80070039027e050804a811301c40d6852d0a3a012c36c8063000a001c15680a102d602ac4ac823b1b0e203411540718096001404f404b80961b44031818d000a001c951404b8002001c0318005016a1f9c0c6854102f61e1c40c8ad914aa2b545f98cd915c230ac4f08ad71702248402588f911ee2164038865d1fb602dc0448b0f15ea04140cd946a820b18342c288670942121c2a9835f06c60eec18e40b7800e018c00280b50fce00040c6854102f61e1c40c8ad517e6012c32988f880e3001c0318005016a1f9c000818d0a8205ec3c3881900962b846158fdb0121012e000800700c6001405a87e7031a15040bd878710322b6452a8ad519b22b8461589e115ae2e04711852d0a52148c038865d016e012c1828089816a06342a0817b0f0e2a2c04480790b0e169c2af8686811302d432e818d0a8205ec490896f0e0a1a84679404b94aa160c30a860d0b7e012c04480850245012e2de858314aa01e402585a70ca60d8c2b085cf0ba62a0c2a780cc816f1e1c40c8ad519b22b844f084b51c4a023433c836305ce0ba4172866d04f634ac309860d13ae012c2c2832c80e300040038063000a02d43f3818d0a8205ec3c3881915c230ac04893390002001c0318005016a06342a0817b01221f9c25a866d0cf2389422c807080c7001400080070a5e1b9408281330122088c05b87f90fda1fcc156866502a628cc5188bf3061e19c45408b0f15d22bd45bf869b2312210c21f806282a7000408280050266024405b8223000e1fe41568665034902de0a981050dca14bc0b781a3035e28c466c8bf3016e23dc338863904723e940b78105035e068c3388639133614bc5188bf31a12322c09986e50c8e0a840ad9456835f068c0b78001000a04cc0488105034b478c18241a382de04cc08280050002024411186e50a5e001c156817502be077c2c0861514ee27144aa8c2b03fe15bc74a90b3060905be0998105000a088c37280070cca0ab40ba815f03be160430a8a77138a19540ff4153800a04cc04881050a5e036634f80d882670284082c005000e054c0ca81050d7a06ca082c00502a6024400389210dca14bc3f3865d120a2b5c5708ad5170230ac66c8bf3016e23e447b8859263a04cc329816f150e04140cdc4d7098630920b7c58702b64d82082c0070e0a04144b78b0f28d617842af8b7282a7001c00289210dca14bc000815302f201fc0af8fdb1462322c60c8bf324da1fe40ff83f907f623e447b84eb03ce1e7ca2888a5147a2bb20a9c001096a001c00289210dca14bc3f38fdb282228cc5188a370f0e1dbc3bd8b6b19b22fcc602813302f623e447b881710b219a49b589430df22c2c2c0860d0baa1764012946a826b041c13b82731b7e0f0c1bf83810481018e0318bdc822b15744d5410d8eea2a82033c3830d1a0f22012c4fd1dad0016002867d00ce001c0128001000a028411d8135021a03f40ba80ab035e08ac112814908d2133c13e848b1b0d019e0338005000212dc34f94cc821b000425b810d00cd03e611d80f702d60c1a07bc16b023a0aea033c0670cfa0012033c025023a019c098817501ee02ac0b580e280cf009408e800700ce03dc11d80ab238503de050800480cf001400087850d3e2b6a012c001000a00947dc8a3117e63064645852f0dba19cc05086670c72266c1f187f903fe217c8634025800a000407b828d0cfa003e0ba807e800b001c0128189000a003c00084b701f2019c07c8005000e009408e868304764f6a087c225022a061a07cc025000e1b2c002817b1fe1001600380250d96062400280f880b3049409788e117e218d41f0400580b21fa40024059800e0094365818900b203e60bc892321ad016602c80010a5e197449e4059800201643c4852f000e00943658189096e04945f88291290605e202cc52f004a062400084b7000e0b5c03781310f0a1f9c3728cb907d6) (ReplayFast.packedGroup 6 0x1c2017c0010092245c48e8329005e1e0c4088ae11856356406c402f8002012448b8511123a02240178063032a021c25c8366811300040248089122d068e0008a2c8337063c0858bc482df1af40ac416d80021af40eb4159800205ec5d040038a56000a0aac001096e156c286878501d6096401f81550732056420e8b8f0e4a05b419687570cee09fa0acc315067e1f540b641558002105420d8315171e1c940b640c38d7a074a02ec65d0a1a457a024c0490d7a0172027c52b0f0620645708c2b266e25544e28ad717023e7c13790990aae13f46958cd713ce057c33583f9009e18e414e86ab0462097c061839082a700045d380eb04b20cc4a0f40f7851603aa05fc17b264902767348b4d013a0ccc391405d800234d2024c00100920634376805d017e00040a9807b15c230ac07b815882a700043c2807b096e2b8461581590cee055456a8cd913c22b5c5f583290dda0634288865b0aa614740a982c3027e063c01880110cd64d24078947706c505660bd8d591ead0556000807b15ae2fac19486ed031a151c08e82c10586091c0a9c0010a22196c467889d10f5045e00086ed031a05ec5aa405d80020124376818d00ba02fe0bc871080bb012402e850f013202fc3908ad715c22dac7118beb185627bc014800101ef1a0c83540298a1e0ca432d81071356234c79f83c90052413441b8ceb04e902fe00086ed031a05ec388409980020c344078ad711d2055202ec049031a002c02e868300021bb40a8809880bb0004024818d00161e0c194881115b2012c5708c2b12aa2b5c5f58b810a22196c46988cf113a156c24f84b910fa054407b851d214e02fc1e0805d062a161454140f780021bb40c6887b04ad012e34181168093012407b8133009500c63c48329102219dc57089e115ae2e044d587910bce158c33585a1006104ce194878910222b84615867704ba5382096c32910222b844f08ad7170226ac3c885e70ac616fc17d8b77024701e41b240f781ee0122010c0010a1e1f1c32d8f9f020e28cc5c48b6b1c462fac13b87bb00521ef454c819700420be44538b03138d03de07b852b0652205c5708c2b266e057c194881715c225541fc83fb062a0544615805f020b0df40fd40f781ee05e465040f7809603dc07cc50f06521e0c4088ae118562b5c5f5948f04ba4264290866b01ca3bd2043c0010a1e021a07bc04b01b203d634180ef824a0624095808a81b30ca43c1881115aa33645708c2b138a2b5c5f58b8116d6144432d8feb11a6233c41b8683032a03642aa84a501de08cc0128271020603c462a86e119e903be41b865b19ae2c4404f80e7046e04fc49d8d9e81b314842938e9719ae2c4404f80e7020603c411b914118b204fc1388587052a185204fc0010186229a025c17b0096022404f8c98816f000428784b70a56154c5198e23023e23545188c1917d6196c08387bd15322e243dd8e1f114e056449c409f8a5605ec03d8ae1185651f47ed84f68113000416b85111aae28cc51b8c0500f61a9c043c1070c0101ee1948c9e809705ec02580711e263262039c0010a1e1f1c295865b1f3e041c4b9948f14662e243bb876b1c461eec50d40718002187c030947d146e3014407404b800205ec07a8511009600bc0ca84b900c6041c2ad86011465018e017819509720ca40bd80f50cb61444056802b10222b5c5708ad516d62fac6158cd911a6233c2aa80ef106e149c03186e11b3d018e0008cd71622018c063813f0c2616f445340638cde01ca015c0ad00560bf423381210812031a017c17b01ea00bc037404b800220b2017c0011f2a00764748ad6800f0004345920e800b06e433a4001800e018c02580010ff2028406c80f880030004002804b0db200740038071123e01ec06c80630142021c07b802f012202247718d08811307e425084ab16462ca45938e2313c225545fd8e950112027ca0e8349018a0c6c05b40c586fe0e0c1c08f0d0d361eca05bc3c507861a3405ac69b12de2dfa04fc7810eea0d447cc83f4811313ec66b8665051e1bda017c0d9000e0014031800100961b6400e80a1010e03dc03d8091026628cc5188a351856388c60c8cd917e6277c68488f71d2a027c04480b50cca00bc3ab83f507f60d7c1bf80c5227500be4338aed15ea25bc033802f141d02d63c087750169022600e8001026628c460c80d9000e0014031804b0db2028404380f71d2a2fcc6848a3513be01ec048856f090e21840ab83f50706022483e835e81131e040448b7f22720d7204fc01d000204cc5188c1901b2001c00280630096028404380f71d2a2fcc6848a3513be024428384fb013e47dc66b812d02462bdc08282e728a20d7a04fc01d00961b640998a3117e623dc6848a3513be336460c8a3317020364003800500c60004050808701ee02442438863016e027a06cc0050096007405080d9012104ce00e8558825b47dc0968b7702ae0fe2091c007000a018c000804b0db20074050808701ee335c58881cb1a5601ec04886370b061b140e791e901ce05f401f81230c1a29bc53b8a711702255433a87c520e6055c5bb412380f60014000804b0db2028404880070b7e51ac5bb913b1ad202142b18948820b001c00280630002012c36c801d0142021c07b8af700f602443c087750e360e0c34685bd020a219c6848b2514e6166430641058122)) (q (ReplayFast.packedGroup 6 0x81432c8fe280db049c04840578abe17842de9448809700b40af80030122128c295805714062b8456a8ad9138a255466c8a5507f624ec33c804b0c7208cc5cc8947053a078c1028659073d015e000802d00060244295803100ae135cabc4065937a27e414e83f92a82078c1c4914280af1de43b6815f094612b429589811a561c6c4eb85bd00ae2e0403286ab009501963bc876d13021c6c2de85e10abe012a02bc9f914de0feca8d861080630ca49f6402d800600b4018804f800201aa018c04f000600b402b803080bf143408383c909c20f3438b82f10f8a3a5c97992d280bb388c5c088550199015e32e881717ee379a027c001000600b40a3404b930215da024c4a3095a041c286865d0eda1de402489cf130208cc2809391136a0be453380968093041c38d885514d626e43369052806300040178b630a7a0e5445684f90d22392a016c0310a1e203c5708c2b0ab60004024814d05ae00c4001891b04b62b144078ae11856143c740882f152a2c442908a0b005a011e33680e4805b00044078ad519b22b5c5f5850f0652233c016804712dd01260188329010e2b5c40b401b817a006a023c15b0b0e16ec453403180260484001814d006204f2022c7790eda19b433c86bb0b3e1782018c013017900be009814d017a0dea009c00105fe0c0417e8145171e42ea005c14d0139001e000814d1236064c056800700ca2e9a003c0010dd20004056817b029a1c24347805713760dd440283408007001c00180130d06068a001c001000e004c48b800302f21a0c0b64003805e000c0058007005e1e2440c8ae1185612dc00981831bce00a2017c001005e063400986bd043900be005814b030a19740038783102a2b84615814d00263e7c014c0010525004e0148013000e1a0c000804b0dda091c35f81a7050900a600080130dda06340038029123a05e47984029800e002c00980290f1212dc32d8511065201ec56b8ae117d6278461586b1119e234c2a984e5106e00bc21b89ef1a56282c4e5812d020603c462c82fb1c2100be00088e9030500a6288814b029a0614194878310262b5c5708b6b1c462fac61589ef0051004e003800b006212dc009812f02621f1c287852b0aa628cc5188e231222306446a92ae802700c4005807b15c230ac02440078002001c48b816f031a00040058007122e05bc0c480c30972004c017800f025e14ac2868551146628c45b58e231832057c74a856f16fa0fe41fd8381018a44ec0dd80a712be20c40cc402f8002004c00389170186002c3c2800300ba060a009c00b029605340228184800f00040bd800b005e001c0ca80470dda1c44385891d0a6201ec5708c2b13c22b5c5f58b810f0a0ca435080ab096e14447f58553119e234c358851d09ca20dc009843713de335c6958a451396013c0c780110ae20bec2f485e106be03c42de8db2809f052416181f504b1004e055811d03061e7400940478002001c0ca804e800f001c0238001000e0624027c02f001601245198a31146e388c5f58c19180a01ec48e812f026205643e3850f11aa14ac0af86a128dd01267dc8d610305001e000802f09a6002c288865b1aae28cc51b8b6b17d6301403d891d025e04c43e38107014e1ef405b88d3225a22740c6883108ea056423990a7000d00be018802f008f00040bd84108063002c0c2814b1e260532017c00b02f6061408380ad0296004e2dc865b06520452005c0010092245c48e8329005e002c3c1881115c230ac00980310d063584025818d008e05dc381810e809700042f881d5031d00c6000804b0092247400984b700161e0c48b832910222b8461589e115ae2fac71185110cb627bc2a988d30a3e20dc50580311fda163403c933a806300040248917123a0ca4005878310222b5c5f585110cb6234c41b804b15c230ac00989ef096e154c28f8d2b13961ac44f08031020603c417d812318b1012e0008049123a004c0058783122e0ca44088ad7005e1bb40c68547023a0b0c160804b04861a0c0fa818702fa046a025c0010dda063408e854705860b0434181f5177e037c0c388e90385004e005802f031a012400986830096059c0c7817d03aa059438182a8809700040a886ed058a092c0d340138002012448e801300161e0c48b832910222b846158ad717d6388c5b5802f0dda063428889ef00520674621819b058a012c12c90a7098a4182025c151058a0b0c160801f81fe070a009c001009224740058917005e0264025400b800200bc0c68049122e247419480ed0016144432d81070026007c03d8ad715c2388c5c08beb18563cfc46989ef00d1007e076818d0016041c32d85110652203c56b8e2317022fac00f88d2802700040bd86ed031a151c08e80130582038c0698210805f00040248917123a0ca4027852b005e1e0c4088ae115aa2b644aa8c2b19b2243402f84b70aa613fc285815f127632942b78fbb2729017e0008049123a013c295802f0f06245c194881115c230ac99b815112aa057c83c8ca5020a0c5402f402f8002012448e804f0a5600bc0c4891702f602544078ae118564cdc05580a50182143c236849f0aa5013e0008049123a013c01782d70266245a031c12501d601b40c38365072e3a4a027c001005e0b5c024891d122e03e401780f505ad00be0008049123a245c017807328fa28dc602807b009e) (ReplayFast.packedGroup 6 0x6e083865d0fc61f743f584b90a1a379c5198a3716d6388c60283c927f6117409c800b8d564e8a003c0030fd60014003801b0002245c0b780ad02f605340058259017e062c19886fd004e23fc6ee88da801702b4005401b8d060012003c001000a12e400187eb029a1f8c32d85110d0605ec015800710661ac458e8b170cde19ec615890d0aaa222c29393ae800f1a0c05685110cb60ca425c87eb029a1f8c3ee954d2b22281c5218b0d138e001c74b8555146628c45b58b8117d6322c7f588cf0036009404f401b81ce040c0638571027e17843018f6a800f144432d84b9089e20dc0dd802711a6051458e801105ee1192002c005009605ec003801b009e143c871804280370004003800500061fac025817b031204940c1801b0d9607cc34e8bba803712d4046878706522f4c57089e1216d001e00280030fd6012c0bd87e30fba062400d804f0a1e001c354802d0c322b846158e81008d00b67b2939c800f000432e850f000e2fac467802d0c322b846158e810aae2c4429088a6805b143c32e800717d6233c5c08e230ef251a44a18a070e3627944e38e81146a28dc4cf8c05005a0cf401883c909d203a2018c0f312de02bc655402d895a2604274817e8037004c00d4005800a016a003ca3315ae3a0440d87790e350016001800500021f7432d83290a224ce45198a3716d62fac60288d3119e260cac88b0d15ce3ad43f28270800b000c3f5865b06521444002808714662b5c2ad881b0092036a002c0010dd2000400187eb000e1f8c3ee891b0fb20004288865b0652001440d87790e363a045198beb11a6233c418889d1a8626ec29e8b62800b0004288865b06522b5c5708beb1856233c2e48bcc800700040018005031a00b40bc8b32805b0004002800300624bdc35f8001005a000c01880910cba0014084817b0f0e20545708c2b15ae2e0497b86a10dda063408385e90abe4a8c0008e230cba041c63b850d17d623a4a1988d31e7e317c57187b48063000400180050082087a002c001000600c40bc891b000a06542e340058002000c018817900ae012c2868107005a246c25a8065040601fc046852b02be15445198a31146a388c60c89df000a019c0308b7d0f022bfa025c0010095019602b850f0f8e12d432d810728ea0194295815f0aa228cc5188b6b1832029c1398e950ade3602032c001026238ca02bc001025e38ca018c03100ae1afc000800300c9015e00180310122015c35e8001000600c4032c91b032a4a0a02bc0010cba205c080801c806300b4001804100ae00c402740618a564aba018c65d0a1e00c202bc00100820624001891b00ae1b2c9414057808200b425a832900ae205c293852b15c2060c16b8c2b01724ce2020c02d0082000c02dc0011dc9010619485110063438c40b402d8006099c000802d031a000c018809109964bdc0a8822d008a197435086bd036e041c286881715ae2dac7118beb11d209d479f806719261ef2018c003005a00c4000821e80630004001802d00620184000850d020e197454a865b102e2b5c5b588e9014e14948964031800200b4376818d0006246c0c2805b00ca00c4092806b09822d8c29f824505820a24020818f17ca0bfc735406b800204940c6819d0dda0b1c049814f02e6090c16082bd0a8a07f2032c00100c31bb40c692a280630004001891b005a063437683290a22196c01888170a3a2b5c5708b6b17d630ac467855b113a2f94020822f041e09c202dc001030a1bb40c68547023a0b0407b8251029d00b60008003005a05e40a58e32809706247aa40458002062455c402d8002012c022802d0a56000c48d8a95011d012e022806100b60ca402540618002000c022802d0a5601ac02bd40f101d012e016815f008a018400180910a5612b4251805b101e012c56b8ae115aa13fc8778b8112aa336469583f91276279c31c80e500ad016e000800300d5012e5fc880e808b011432e810100590116000802d0a56000c48d8185006201140bd8193015a0ae43b38e010afd0116001802d00960244295815f008a1a64334805b09fa15445198a3116d601ec66c80892191016e02286690d32057c048852b00b614240328a77138a25541fc83fb01020c9466b80dc80cb19a434c815f012224ec039876d0b0a18442e8806513f629542d38679010601dc43a406587f201c41fd405b82be14ac2a88a3314622dac60c8cd907f624ec0708585064e18442ea85d9295101160af80910a56011427e8551146228dc60c8cd9180a0192022c15f012214ac0368b81008a280c5708ad5138a25546158cd907f20fec2a8893b0a12016c038830f012a17a42f286ab2796512204ac10301e2097c124829c80e30c942c28d2b0c22279ca24405b8b7a16ec1c585870cb201c2022c09100da2e040af852b0eda1de402d85510a12025453b89c512aa0fe41fd8081071616f4022826304d60a742f28563049102563bc876d170201cc2de85bb0b2a01c62f0826b0bc9016e0af8a31183233641fc893b00b501b60af852b13f229bc56b806587f224ec02d88148097000c048802d00961a64334806d02be128c295823300ca2dac03d85850112184453b8a71138a255452a81a1053a0fec5cc86e100e102262ea85d9004901ee07d8b7e80e72dfc33c886e80cb057c4de89f914a629bc032829d07f62e6449d807183c6))) (q (q (ReplayFast.packedGroup 6 0x3014014800b003500a600284b7295642644c183a90ab5006e00380ab000e004c0908f808033001c00080150156006409b81250036011411282b105060abc985401b800a06a40244019800e000c00a80ab000a144400d80290dee4fc4368801f0032412a00fc001000e05ac2a3811d0362060c0d5801f058500a61948015000a2a9454f8c2b180a35649c58007000206140b580ab0a8e047407b401b8a220ca40028049153a2a7c5f58c0511a6006c44288108037000c00285110652012454e8beb11a620dc3588aa518562dac49787e30fba006c38d8555094a02a466b4015800619f4002400b8056376a002c003000e024432e803b007e0014352804b0db6002c3f5815f0ec1002e0038001212e001c00090bf122614f4a9b950a800b001c001803f0156011c01d8137012219740058049002a143c01487eb086e005c40b8ad715c22b547118b8117d630ac66c88d32866154c28f80690d9204fc01e86d3000900f600386150c7e19448154029800e00040144015800e04dc11d8045044900160038001026e005c055850f119e234ca1985530a3e01a4364818f03aa00142de83830bc2157401e400b800e0004023803b0122197454e8aa5153e388c6158c05102e4894a5587d90fd61f7401480070002024400a800b212d005638d8015289d00fe0038003008e00ec048804315c230ac01f86a3009608343328a8123ee156c2ab84ab0a42282a025c0030002001c35281da807f000c0038091008e010c56f8bfb15ae2e04316803b0cba1994024804b086e0584073817d007e1c12025c001000e0244023804315be2fec024803b005101267778002808f001c001803b026e024432e8151099608b402286db008e1fac0af852b0f51011e0038137029a04ac78e817c808b001c00081d50dde063c86a403b800e000c048865d0d3e041c022804701a2012430c885315ae180c01d4049800e000400180910f9e041c022804701a21fac2a387dd0fc61f64286869f0cba1decaa18049122642fc84b89bb09ae1b4402e8c088093000c00081070a26143434f88e91466513c2ad84a106ae335c2719390808f000c00381070a1a1a7c32e87870086214c56b86d30ce22dac711863904ee0f344c78dbe808b000c00380910f9e05ac0a884cb008a0534020862d045a00dc7164045800e000c048865d0fd6205c56b8ae116d630ac0284041800e05440b5811d029a038a018c001122a0162016c131222100ae3f58113103242ac3b583a8804f18543e1925e803b15445198e23023e235462c401196062b8a005c53d2209001e0508002800b229c5858fb30889000e000800502f2000c48e91a6800b000c3f58001000e000c3ec8547175e002c0028011004e000432e801d2a9100160008005000e00a62a3811d2615009e0008011000a002c00380c9061a007439040118002001c3768547000a065408e82c10d224bda005c001000e1bb400281950a8e047416182c10006060c63581870385001e00187eb000e00a4008800b0cba000c2878027096e00acaa48ad715c22fac61585530a42149c00d834b153217743fd402b8022009c25b800b0a1e1974001872115ae2b845f589111856154c00dc7dd2b22006a013c001001600142878011000e1974001814d0fba0b5c3908ad715c22fac61581190cee154c290801b2b2219ac9978f2c802b1484287893f1d2e0b9438783c501e64c82008c045000f001400581950022005400380871466379c6ac849f06050056008800b0a1a1974001872115ae2b847118b8118564c7484a805f2b2100460008005032a246c008817b0b8d00460008011000a002c00a80270992130c5d388ad17623852013c001009900560438ad7008500460008005001606542658151060608b40db804d0a1a041c32e865b010e09dc5198ad7136a379c98e89f1100d002e000800b052600140488183001603bc25b819500de1e0c4108ae113c2018c0a281d50115002e00180050fc602440ca806f001600449eb840e80231f74048878317a624f45708ad515b21474290852713c230ac52a890d04de3a5c4eb89e72b220e3c2b08027027e0514008801500f24f9a00ac5210a4e282c00a8376804f0244013818318d6061c0aa40279ab22fdc410400b800a05440098183032a02c40b88c85098a0e540a9810b07ad001600187eb0009001e000891702dd001600080050dda06342a3811d0582091c0008005000e12e4376811d031a151c160822f00161974083850d1886156c08b8a33122e2dac32d82728017000400286ed031a151c08e82c300061f640c1841d092e48a2003c0010dda06342a3811d0582000c3ec891b0d3a285a002c001001600143c284b9000e062400187eb0fba1f8c01593391fb620bc29080270a1e141c30c8623122e05bc66b8ae115b2275c04689e114aa24da013c00500061fac0038189004d00ae00187eb001600143c28007031228dc6028619004f1a0c037400b80061fac005401b800214845868e97106e5252005c007000a053434182d6800f000c002800709761fac3ee87e3003600ac27e8509004e149c74b937f13ce56441c7869913062b5c5708ad5170226844f0802d0016179c2f486071d3e15ac03a8376805b099400a80751955009e49e8027081d00ae99c8a37180a009c22e401582060052013c67b2745001e0028003000e) (ReplayFast.packedGroup 6 0xc005800f00121434519801e801f000400680090016143400280111aae28cc4748915001d004600180070002001400681750012002c083850d0d3e04a402087c7047a1b6c54e8aa516d62e045f589c504ee1f34012885512ce1ef40cb88570046229c0ad917d16150036001867d0013001c0008005123200340188003000e002c083850d0d3e00ac5b5827704e62e04711800900520014008800d0032006c016802f0886110428f837f046a15445ba8db3146230646e7866526ba178a017c0030016041c286869f00562dac7118009000a00440068019005e10fc17283c307021994a16402f8006001c00581070a1a1a7c0158b6b04ee0024008802f0a4a032c505402f80060024014802d006624fc3fb80050022003400c87751e1a006c005850d0aa228c451a8c1913be1994017835f0ade3a5417392a88067000c003800b020e143434f802b16d609dc008898b135201f42af802303a100ae0038001001a001448c802b006305d485f82548057000c004801b0016143451985510a3e0014008800d003250cc4ee8029020e1994016802b135e26d44f8802f05ca0f0c1c083e506be0d743ba8079010a2aba017c0011a562814786893f15da1dd43fb858510ca29f2015c003005a1a7c332800900520014008800d0032002c083850d04ee00ac0e3802f06362a82017c0030016041c286869f04ee00ac0e3800500220024006801905ca00b433289dd0052006c086835e805700b4004801b0016143451985510a3e00a40028011001a0064786802a805b000c00280110012003400c800b020e143434f869b05d500ae00180070012006c005850d1466154428f80050022003400c94331416072c083869f04ee277433891411b7e02141ae40298006002c083850d0d3e215476d80668033001c26580188037001c001800b002205ac083850d0d3e127c00d802916d64a4a014c003000e0014008816b001a127c00d802d0012006400581070a1a1a7c4fc802b0a3e0dfc0148277136626d433a8a6713e221541e187cb06920fcc1fa81571a2d00b60008007123205d4874822d007216e2015c003000a0044004800d093e006425584a114162a7434f861a8053001c008849f003605ac94640278ce2000a00dc001000e006c26b800d212d006e0018007015600140088009001a127c00c84ab0942002c083850d0d3e282c648801b16d601f405182768037001c001869f000a0044004800d093e006425584a1141602ac54e861a80330004003816b123205440a582ab06f2095c85386ef093a07d40fb8344801b0004001800700160024008816b000a2464286869f135a28cc54e8a150ab6155c37b849f04b6147429286d11416186c0558175057e16dc37a9182801300040038011000a246400581311006151c08e841d0032006c0a0886d10d63a441a1811b0012003409d401b8002002c286801b06d9006600384cb0031006e001800100161f1c0088547000a200c098811d08360df4083850d0d3e127c12d8019094223a41e48a3313e6155c4db916b2b55006600080070a8e200c098811d083605440b1905906f600cc68240118006001c005850d000a004400a815f0a5607240a884cb02960de418a80190aa228c460c818107f5006600180070016041c286869f002a07242658005029605441bd8011006e006413b852b0db6057c795823308aa060412940198006001c005850d0392054436d89af191607fc0f08228802b0004002802c8023000c000800b020e143434f87c7047a2a745b58b8117d609dc012896710aa1ef446981970c9a1b1c45380111089002e0038003000a024400586a10d4a1a7c00381370061002e0038003000a002c05d80908017001c0488005025e01245528c2b001600547dc8151014a05d433e8002802b000c003800b024a04dc0488005033e0882005c007000600040488005025e002c48a867d0285004e3e19137004d002e00380030db602440248aa5138a002c2958ffb153e29cc0af87c3034230ac4aa8a9d17d614443588555095e129469589e7127e0e443fb83fd0eb21852005c00100922a946158005019e001c0488d59000e0004401812f002600bc642853d072a0f848b68258800b001c000800300161a9434f81db000600149f88015000a11745708c2b2132064450591f71be90056003800300161a7c09b86a1002a02ac002812503e62fc411781d5008a1b6c00c926d037e270200cc183028a03aa005c001000e006401481db00361fac005865d102e2b84615895513c22b5c5f58b811c460054002850f11a6047c4f78837005612dc3c285530a3e1ecc034831902ba17cc1af402b8006001c002800b0a1e006c3f5865d102e2b5c5f58ae1185627bc0148019002a02ac33383b709ae3bd2014c00300361fac005865d102e2b8461580050a1a007e9f8904a8037000400380190a8e0474985800100060064005865d000a041c1038a228033002c32e800500922a9454f8c2b180a42640c8881702224fec66b959109f64252005c001000e006400581db0006001c00d80050092057c2958339154a2a7c24f84b712aa30140c2917e8037001c0058125026e0054055818301d605140b481d51ba23bc2005c003002a0014005801b003e2b8461582de803f000c3eb80048037001c00080ab0dde007a005c015000a01245528a9f1856)) (q (ReplayFast.packedGroup 5 0x1ffc2bc82148027001c00081da8023000c00587c700221b4c0098e231702047c00c815d0c0a19642f040198006002c00886d30026388c5f587c711a6006c4678b810032147c1bf88a30c761fdc301830f0bc1006e00087c70a2a210499740198006000400587c700262fac46780190ab628c451c8c1917f6186c5878a0b28f614947a040198006001c00587c70026388c08f80110da607e425087b31416161c18c89990c3607bc02a8aa48027000c5198a9d286628542ad861b04b6282a008c0030002002c3e387b90dee096c2508a9d154a2a7c7118beb185629cc08f88cf142a1ecc66b815d16221f0c453400f8002001c0048045235a00540028919026e0544265814b175a0de437781f5068a12740be82b5058900360008007002a001448c8009026e002c006850f25d60064001800100160034287800f0a0e13ec00a852b02be1b6c00886a10d46006c04d80150016335c6958aeb108600740098a7712aa41cc3f891368037000c005850709f614ac0af86db001226f44fc8a6f03fe49b400f85830035007e00186a3141a4b947a0401180061994008401b8c1e07b42df82db23ed004600a800d0016143c00784fb0a0e004400d8b81004e007c03c808501a9007e0018015001a002c287800f09f6141c008801b004e14ac0af86db14fe308c5408ae323ee210c18b801d002629dc05987f10fee2a8200ec69b0f020ba44ae401b8006057c36d800b001226f44ee8a6f24da1f0c332867118da183c2cc859b14b10046005850f001e141c27d84a100922a7400d8a9e801b000c00080070db600540028919001204dc00692eb00220066055817526d606d414d857e8023000c00a800b0db60034007815f00221a8c00f8e23003228c46458c1919b207fc9368021003a160c49d81ed0c1e1fdc2ea85d71b1d0076001852b02be1b6c005800914fe4b940098c7b0d360072010c0070006003c00a852b02be002c25084ab0cca3cf200fca331bb5006e0018a73001e00540af86db001634ac66b801315d61a6c3c082e914f6210c4ae40118006001c00a800b0db600340078011170214ac0af80090cca19c400c8a311916306466c81ff24da1f0c00d8c6d0886110479e401b8016183c2c985870b0a178c05a85e08033000c00086db002a0034002800925d614ac48c80d68023000c003852b02be1b6c00589bd13f228cc0ff94330cc61994029400f8002001c002800925d62464265814b17563a3a006c0030d4a331437b40098006001c005869f0a1a0024007801116d6388c00681c90ce6199c31c898f047204d2006c001000e0044005800f000a00340ba80090a1a04a401089ac8023) (q (ReplayFast.packedGroup 3 0x14004800d002205d400586a50d462454094801300fe1b6c7dc815f0a5628c43338c8b183207fc93692e51f79002e0008005002205d4006800b002e2a94615800f0a1e245409480131f7201fa007c017154a30ac0078ddb0029003e0038005002205d40048137026200d400780fc802f012400ac007000a00440ba80ab0012011409b822503ea05f4999820a80270004003800903b50046001867d0019003e001930f001b0054004800b001a012c0078013002e143c00840178002000c0038009000a24640068013001e01140058015026e02ac0ba8017044a08b40ef87b903ea132426186d102fa163c853824503d6) (ReplayFast.packedGroup 0 0x8003000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697827 : (runProg 6 (evenMask 217) (s697827,get4 s697827 0) p697827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h32 h39 h40 h44 h64 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s697827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z565,Z3543,Z565,Z565⟩,Z1176,(R u39 Z1990 39)⟩,⟨⟨Z155,Z3061,Z155,Z155⟩,⟨Z706,Z3704,Z706,Z706⟩,(R u25 Z1353 25),(R u44 Z2242 44)⟩,⟨⟨Z264,Z3253,Z264,Z264⟩,⟨Z922,Z3864,Z922,Z922⟩,Z1508,Z2471⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3397,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1045,Z1765,Z2644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z608,Z3602,Z608,Z608⟩,Z1228,Z2071⟩,⟨⟨Z180,Z3109,Z180,Z180⟩,⟨(R Z747 u16 16),Z3762,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u32 Z1399 32),Z2329⟩,⟨⟨Z285,Z3302,Z285,Z285⟩,⟨Z946,Z3881,Z946,Z946⟩,(R u32 Z1556 32),(R u113 Z2511 113)⟩,⟨⟨Z393,Z3439,Z393,Z393⟩,Z1082,(R u44 Z1833 44),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2965,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3637,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u25 Z1257 25),(R u44 (R u41 Z2121 41) 44)⟩,⟨⟨(R u1 Z201 1),Z3167,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z774,Z3792,Z774,Z774⟩,Z1429,(R u109 Z2363 109)⟩,⟨⟨Z302,Z3325,Z302,Z302⟩,⟨(R Z984 u81 81),Z3914,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1596,(R u113 Z2558 113)⟩,⟨⟨Z474,Z3464,Z474,Z474⟩,Z1115,Z1881,Z2746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3017,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z680,Z3670,Z680,Z680⟩,(R u25 Z1297 25),(R u41 Z2185 41)⟩,⟨⟨(R u65 Z238 65),(R (R Z3210 u94 94) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z828 u96 96),Z3832,(R Z828 u96 96),(R Z828 u96 96)⟩,(R u25 Z1458 25),(R u39 Z2400 39)⟩,⟨⟨Z321,Z3351,Z321,Z321⟩,(R Z1012 u24 24),Z1724,(R u113 Z2614 113)⟩,⟨⟨Z512,Z3515,Z512,Z512⟩,(R (R Z1147 u94 94) u118 118),(R Z1945 u40 40),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2834 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u44 Z575 44),Z3559,(R u44 Z575 44),(R u44 Z575 44)⟩,Z1186,(R u39 Z1996 39)⟩,⟨⟨Z159,(R u44 Z3072 44),Z159,Z159⟩,⟨(R Z721 u94 94),Z3729,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u25 Z1357 25),(R u44 Z2247 44)⟩,⟨⟨Z268,Z3259,Z268,Z268⟩,⟨Z926,Z3868,Z926,Z926⟩,(R u32 Z1512 32),(R Z2482 u108 108)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3415,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1057,(R Z1789 u33 33),Z2648⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2889 u116 116) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z615 u108 108),Z3610,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1234,Z2075⟩,⟨⟨Z184,Z3133,Z184,Z184⟩,⟨Z752,Z3767,Z752,Z752⟩,Z1403,Z2343⟩,⟨⟨Z289,(R Z3313 u96 96),Z289,Z289⟩,⟨(R Z957 u17 17),Z3886,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u32 Z1560 32),(R u49 Z2524 49)⟩,⟨⟨Z398,Z3446,Z398,Z398⟩,(R Z1093 u81 81),Z1845,(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2983,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z652,Z3645,Z652,Z652⟩,(R u89 Z1273 89),(R u41 Z2125 41)⟩,⟨⟨(R u1 Z211 1),(R Z3179 u64 64),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z805,Z3801,Z805,Z805⟩,Z1436,Z2370⟩,⟨⟨Z306,Z3329,Z306,Z306⟩,Z991,(R Z1600 u96 96),(R u49 Z2577 49)⟩,⟨⟨Z479,Z3491,Z479,Z479⟩,(R Z1119 u24 24),Z1907,Z2750⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3025 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z690,Z3677,Z690,Z690⟩,(R u89 Z1317 89),(R u44 Z2230 44)⟩,⟨⟨Z249,Z3226,Z249,Z249⟩,⟨Z896,Z3848,Z896,Z896⟩,(R u25 Z1465 25),(R u109 Z2411 109)⟩,⟨⟨Z332,Z3361,Z332,Z332⟩,Z1018,Z1730,(R Z2626 u116 116)⟩,⟨⟨Z529,Z3524,Z529,Z529⟩,Z1161,(R Z1950 u40 40),Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2861 u40 40) u64 64),Z35,Z35⟩,⟨(R u44 Z585 44),Z3566,(R u44 Z585 44),(R u44 Z585 44)⟩,Z1192,(R (R u39 Z2000 39) u40 40)⟩,⟨⟨Z172,Z3091,Z172,Z172⟩,⟨Z736,Z3745,Z736,Z736⟩,(R u89 Z1371 89),(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z273,Z3263,Z273,Z273⟩,⟨(R Z933 u81 81),Z3872,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u32 Z1516 32),(R Z2486 u108 108)⟩,⟨⟨Z384,Z3422,Z384,Z384⟩,(R Z1067 u17 17),Z1818,(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2946,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z620,Z3614,Z620,Z620⟩,Z1243,(R Z2079 u103 103)⟩,⟨⟨Z188,(R u109 Z3141 109),Z188,Z188⟩,⟨Z762,Z3774,Z762,Z762⟩,Z1408,Z2347⟩,⟨⟨Z293,Z3317,Z293,Z293⟩,⟨Z968,Z3898,Z968,Z968⟩,Z1567,(R u49 Z2528 49)⟩,⟨⟨Z403,Z3452,Z403,Z403⟩,Z1101,(R (R Z1865 u108 108) u116 116),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2993 u106 106) u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u109 Z659 109),Z3652,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u25 Z1289 25),(R u44 (R u41 Z2172 41) 44)⟩,⟨⟨(R u65 Z221 65),Z3183,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z812,Z3814,Z812,Z812⟩,(R Z1443 u96 96),Z2382⟩,⟨⟨(R u39 Z310 39),Z3335,(R u39 Z310 39),(R u39 Z310 39)⟩,Z998,(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u49 Z2587 49)⟩,⟨⟨(R Z483 u9 9),Z3498,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1124,Z1930,Z2754⟩⟩,⟨⟨⟨Z147,Z3043,Z147,Z147⟩,⟨(R Z694 u16 16),Z3683,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u89 Z1324 89),(R u44 Z2234 44)⟩,⟨⟨Z256,(R Z3232 u64 64),Z256,Z256⟩,⟨Z901,Z3854,Z901,Z901⟩,(R u89 Z1486 89),(R (R Z2433 u103 103) u107 107)⟩,⟨⟨(R Z348 u103 103),Z3376,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1036,(R Z1736 u33 33),Z2636⟩,⟨⟨(R Z536 u9 9),Z3531,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1167,Z1968,(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z594,Z3585,Z594,Z594⟩,Z1197,Z2067⟩,⟨⟨Z176,(R (R Z3103 u108 108) u116 116),Z176,Z176⟩,⟨Z743,Z3756,Z743,Z743⟩,(R u89 Z1382 89),(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z281,Z3295,Z281,Z281⟩,⟨Z942,Z3877,Z942,Z942⟩,Z1520,(R u49 Z2495 49)⟩,⟨⟨Z389,Z3428,Z389,Z389⟩,Z1072,(R u44 Z1826 44),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2960,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z639 u9 9),Z3618,(R Z639 u9 9),(R Z639 u9 9)⟩,(R Z1251 u96 96),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z194,Z3158,Z194,Z194⟩,⟨Z769,Z3783,Z769,Z769⟩,(R u32 Z1413 32),(R Z2354 u45 45)⟩,⟨⟨Z297,Z3321,Z297,Z297⟩,⟨Z972,Z3907,Z972,Z972⟩,Z1579,(R u49 Z2532 49)⟩,⟨⟨Z470,Z3458,Z470,Z470⟩,Z1105,(R (R Z1870 u108 108) u116 116),Z2742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2999,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z676,Z3660,Z676,Z676⟩,(R u25 Z1293 25),(R u41 Z2181 41)⟩,⟨⟨(R u65 Z231 65),(R (R Z3206 u94 94) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z821,Z3828,Z821,Z821⟩,(R u25 Z1448 25),(R u39 Z2390 39)⟩,⟨⟨Z317,Z3341,Z317,Z317⟩,Z1005,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u49 Z2591 49)⟩,⟨⟨Z499,Z3505,Z499,Z499⟩,(R (R Z1143 u94 94) u118 118),Z1934,Z2787⟩⟩,⟨⟨⟨Z151,(R (R Z3051 u107 107) u121 121),Z151,Z151⟩,⟨Z698,Z3697,Z698,Z698⟩,(R u25 Z1343 25),(R u44 Z2238 44)⟩,⟨⟨Z260,(R Z3236 u64 64),Z260,Z260⟩,⟨(R Z907 u17 17),Z3858,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1497 u94 94),Z2463⟩,⟨⟨(R Z352 u103 103),Z3392,(R Z352 u103 103),(R Z352 u103 103)⟩,(R Z1040 u116 116),Z1757,Z2640⟩,⟨⟨Z546,Z3538,Z546,Z546⟩,(R Z1172 u24 24),(R Z1974 u118 118),(R u39 Z2807 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2822,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z567,Z3553,Z567,Z567⟩,Z1178,(R u39 Z1991 39)⟩,⟨⟨Z156,(R u44 Z3062 44),Z156,Z156⟩,⟨(R Z718 u94 94),Z3706,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u25 Z1354 25),(R u44 Z2243 44)⟩,⟨⟨Z265,Z3254,Z265,Z265⟩,⟨Z923,Z3865,Z923,Z923⟩,Z1509,Z2475⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3399,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1046,(R u39 Z1770 39),Z2645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z612,Z3603,Z612,Z612⟩,Z1230,Z2072⟩,⟨⟨Z181,Z3114,Z181,Z181⟩,⟨(R Z748 u16 16),Z3763,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u32 Z1400 32),Z2340⟩,⟨⟨Z286,Z3304,Z286,Z286⟩,⟨Z953,Z3882,Z953,Z953⟩,(R u32 Z1557 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z394,Z3441,Z394,Z394⟩,Z1083,Z1834,Z2705⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2969 u57 57),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z646,Z3639,Z646,Z646⟩,(R u25 Z1261 25),(R u41 Z2122 41)⟩,⟨⟨(R u1 Z205 1),Z3168,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z775,Z3793,Z775,Z775⟩,Z1430,(R u109 Z2364 109)⟩,⟨⟨Z303,Z3326,Z303,Z303⟩,⟨(R Z986 u81 81),Z3915,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1597,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z476,Z3465,Z476,Z476⟩,(R Z1116 u24 24),(R (R Z1896 u33 33) u45 45),Z2747⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3018,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z681,Z3671,Z681,Z681⟩,(R u25 Z1298 25),(R u41 Z2186 41)⟩,⟨⟨(R u65 Z239 65),Z3211,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z883,Z3842,Z883,Z883⟩,(R u25 Z1459 25),Z2401⟩,⟨⟨Z328,Z3352,Z328,Z328⟩,(R Z1014 u24 24),Z1725,(R u113 Z2615 113)⟩,⟨⟨Z517,Z3519,Z517,Z517⟩,Z1148,(R Z1946 u40 40),(R u39 Z2793 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2836 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z579,Z3560,Z579,Z579⟩,Z1187,(R u39 Z1997 39)⟩,⟨⟨Z160,(R Z3074 u64 64),Z160,Z160⟩,⟨(R Z722 u94 94),Z3730,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1368 89),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z269,Z3260,Z269,Z269⟩,⟨Z927,Z3869,Z927,Z927⟩,(R u32 Z1513 32),(R Z2483 u108 108)⟩,⟨⟨Z381,Z3417,Z381,Z381⟩,Z1058,Z1801,Z2652⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2890 u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z616 u108 108),Z3611,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1237,Z2076⟩,⟨⟨Z185,(R u109 Z3134 109),Z185,Z185⟩,⟨Z755,Z3769,Z755,Z755⟩,(R u32 Z1405 32),Z2344⟩,⟨⟨Z290,(R Z3314 u96 96),Z290,Z290⟩,⟨(R Z960 u17 17),Z3893,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u32 Z1561 32),(R u49 Z2525 49)⟩,⟨⟨Z400,Z3447,Z400,Z400⟩,(R Z1094 u81 81),Z1848,(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2985,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u109 Z653 109),Z3647,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u89 Z1277 89),(R u41 Z2126 41)⟩,⟨⟨(R u1 Z212 1),(R Z3180 u64 64),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z807,Z3803,Z807,Z807⟩,Z1440,Z2371⟩,⟨⟨(R u39 Z307 39),Z3330,(R u39 Z307 39),(R u39 Z307 39)⟩,Z992,(R Z1601 u96 96),(R u49 Z2578 49)⟩,⟨⟨(R Z480 u9 9),Z3493,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1120,(R (R Z1920 u97 97) u103 103),Z2751⟩⟩,⟨⟨⟨Z139,Z3030,Z139,Z139⟩,⟨Z691,Z3679,Z691,Z691⟩,(R u89 Z1318 89),(R u44 Z2231 44)⟩,⟨⟨Z250,Z3227,Z250,Z250⟩,⟨Z897,Z3849,Z897,Z897⟩,(R u25 Z1466 25),(R u109 Z2412 109)⟩,⟨⟨Z334,Z3363,Z334,Z334⟩,Z1026,Z1731,Z2633⟩,⟨⟨Z530,Z3525,Z530,Z530⟩,Z1162,Z1952,(R u39 Z2797 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z2862 u24 24) u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z586 u16 16),Z3570,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1193,(R (R u39 Z2001 39) u40 40)⟩,⟨⟨Z173,(R (R Z3099 u108 108) u116 116),Z173,Z173⟩,⟨Z738,Z3746,Z738,Z738⟩,(R u89 Z1379 89),(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z275,Z3291,Z275,Z275⟩,⟨(R Z934 u81 81),Z3874,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1517,(R Z2487 u108 108)⟩,⟨⟨Z385,Z3424,Z385,Z385⟩,(R Z1068 u17 17),(R u44 Z1820 44),(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2957,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z621,Z3615,Z621,Z621⟩,Z1246,(R Z2080 u103 103)⟩,⟨⟨Z189,(R u109 Z3145 109),Z189,Z189⟩,⟨Z765,Z3776,Z765,Z765⟩,Z1409,Z2348⟩,⟨⟨Z294,Z3318,Z294,Z294⟩,⟨Z969,Z3901,Z969,Z969⟩,Z1568,(R u49 Z2529 49)⟩,⟨⟨Z404,Z3454,Z404,Z404⟩,Z1102,(R Z1867 u116 116),Z2736⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2995 u106 106) u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u109 Z660 109),Z3653,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1290 25),(R u44 (R u41 Z2173 41) 44)⟩,⟨⟨(R u65 Z225 65),(R Z3184 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z814,Z3823,Z814,Z814⟩,(R Z1445 u96 96),(R u39 Z2387 39)⟩,⟨⟨Z314,Z3337,Z314,Z314⟩,Z999,(R (R u32 (R Z1628 u24 24) 32) u64 64),(R u49 Z2588 49)⟩,⟨⟨(R Z484 u9 9),Z3500,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1127,Z1931,Z2756⟩⟩,⟨⟨⟨Z148,(R (R Z3046 u107 107) u121 121),Z148,Z148⟩,⟨(R Z695 u16 16),Z3684,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1340 u94 94),(R u44 Z2235 44)⟩,⟨⟨Z257,(R Z3233 u64 64),Z257,Z257⟩,⟨Z902,Z3855,Z902,Z902⟩,(R u89 Z1490 89),Z2435⟩,⟨⟨(R Z349 u103 103),Z3378,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1037 u116 116),(R Z1737 u33 33),Z2637⟩,⟨⟨(R Z538 u9 9),Z3533,(R Z538 u9 9),(R Z538 u9 9)⟩,(R Z1169 u24 24),(R Z1971 u118 118),(R u39 Z2804 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z599,Z3587,Z599,Z599⟩,Z1198,Z2068⟩,⟨⟨Z177,(R (R Z3104 u108 108) u116 116),Z177,Z177⟩,⟨Z744,Z3758,Z744,Z744⟩,(R u89 Z1383 89),(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z282,Z3296,Z282,Z282⟩,⟨Z943,Z3878,Z943,Z943⟩,Z1525,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z390,Z3430,Z390,Z390⟩,Z1076,(R u44 Z1827 44),(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2962,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z640 u9 9) u45 45),Z3619,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R Z1252 u96 96),(R u44 (R u41 Z2118 41) 44)⟩,⟨⟨(R u1 Z195 1),Z3164,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z771,Z3784,Z771,Z771⟩,Z1414,(R u109 Z2357 109)⟩,⟨⟨Z298,Z3322,Z298,Z298⟩,⟨Z979,Z3908,Z979,Z979⟩,Z1593,Z2548⟩,⟨⟨Z471,Z3460,Z471,Z471⟩,Z1112,Z1871,Z2743⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z677,Z3665,Z677,Z677⟩,(R u25 Z1294 25),(R u41 Z2182 41)⟩,⟨⟨(R u65 Z232 65),(R Z3207 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z824 u96 96),Z3829,(R Z824 u96 96),(R Z824 u96 96)⟩,(R u25 Z1452 25),(R u39 Z2391 39)⟩,⟨⟨(R u39 Z318 39),Z3343,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1009,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z2600⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3506,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,(R Z1144 u118 118),Z1941,Z2789⟩⟩,⟨⟨⟨Z152,Z3052,Z152,Z152⟩,⟨Z701,Z3699,Z701,Z701⟩,(R u25 Z1344 25),(R u44 Z2239 44)⟩,⟨⟨Z261,Z3245,Z261,Z261⟩,⟨(R Z908 u17 17),Z3860,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u32 Z1502 32),Z2464⟩,⟨⟨Z353,Z3393,Z353,Z353⟩,(R Z1041 u116 116),(R (R Z1760 u97 97) u106 106),Z2641⟩,⟨⟨Z555,Z3539,Z555,Z555⟩,(R Z1173 u24 24),(R Z1975 u118 118),Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z573,Z3555,Z573,Z573⟩,Z1180,(R u39 Z1992 39)⟩,⟨⟨Z157,(R u44 Z3066 44),Z157,Z157⟩,⟨Z719,Z3725,Z719,Z719⟩,(R u25 Z1355 25),(R u44 Z2245 44)⟩,⟨⟨Z266,Z3255,Z266,Z266⟩,⟨Z924,Z3866,Z924,Z924⟩,Z1510,Z2477⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3412,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1052,(R u39 Z1771 39),Z2646⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2887 u116 116) u118 118),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z613 u108 108),Z3608,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1231,Z2073⟩,⟨⟨Z182,(R (R Z3130 u45 45) u57 57),Z182,Z182⟩,⟨(R Z749 u16 16),Z3764,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u32 Z1401 32),Z2341⟩,⟨⟨Z287,Z3307,Z287,Z287⟩,⟨Z954,Z3884,Z954,Z954⟩,(R u32 Z1558 32),Z2522⟩,⟨⟨Z396,Z3443,Z396,Z396⟩,Z1084,(R u44 Z1838 44),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2970 u57 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z647,Z3641,Z647,Z647⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u41 Z2123 41)⟩,⟨⟨(R u1 Z206 1),Z3177,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z776,Z3794,Z776,Z776⟩,Z1434,(R u109 Z2365 109)⟩,⟨⟨(R u39 Z304 39),Z3327,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z988 u81 81),Z3916,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1598,Z2575⟩,⟨⟨Z477,Z3467,Z477,Z477⟩,(R Z1117 u24 24),(R u109 Z1905 109),Z2748⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3022 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z688,Z3672,Z688,Z688⟩,Z1314,(R u44 Z2228 44)⟩,⟨⟨Z244,Z3224,Z244,Z244⟩,⟨Z894,Z3845,Z894,Z894⟩,(R u25 Z1460 25),(R u39 Z2402 39)⟩,⟨⟨Z329,Z3355,Z329,Z329⟩,(R Z1015 u24 24),Z1727,(R u113 Z2616 113)⟩,⟨⟨Z518,Z3521,Z518,Z518⟩,Z1159,(R Z1947 u40 40),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2839 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u44 Z580 44),Z3561,(R u44 Z580 44),(R u44 Z580 44)⟩,Z1189,(R (R u39 Z1998 39) u40 40)⟩,⟨⟨Z161,Z3079,Z161,Z161⟩,⟨(R Z723 u94 94),Z3732,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u89 Z1369 89),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z270,Z3261,Z270,Z270⟩,⟨Z928,Z3870,Z928,Z928⟩,(R u32 Z1514 32),(R Z2484 u108 108)⟩,⟨⟨Z382,Z3418,Z382,Z382⟩,(R Z1063 u17 17),(R (R (R Z1812 u97 97) u103 103) u107 107),Z2681⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2891 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z617 u108 108),Z3612,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1239,(R Z2077 u103 103)⟩,⟨⟨Z186,Z3135,Z186,Z186⟩,⟨Z756,Z3771,Z756,Z756⟩,(R u32 Z1406 32),Z2345⟩,⟨⟨Z291,(R Z3315 u96 96),Z291,Z291⟩,⟨(R Z962 u17 17),Z3896,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u32 Z1562 32),(R u49 Z2526 49)⟩,⟨⟨Z401,Z3449,Z401,Z401⟩,Z1095,Z1851,(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2987,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u109 Z654 109),Z3649,(R u109 Z654 109),(R u109 Z654 109)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u41 Z2127 41)⟩,⟨⟨(R u1 Z213 1),(R Z3181 u64 64),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z808,Z3806,Z808,Z808⟩,(R Z1441 u96 96),Z2375⟩,⟨⟨Z308,Z3331,Z308,Z308⟩,Z993,(R Z1602 u96 96),(R u49 Z2579 49)⟩,⟨⟨(R Z481 u9 9),Z3495,(R Z481 u9 9),(R Z481 u9 9)⟩,(R Z1121 u24 24),Z1924,Z2752⟩⟩,⟨⟨⟨Z141,Z3032,Z141,Z141⟩,⟨(R Z692 u16 16),Z3680,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1322 89),(R u44 Z2232 44)⟩,⟨⟨Z251,Z3229,Z251,Z251⟩,⟨Z898,Z3852,Z898,Z898⟩,(R u89 Z1484 89),Z2418⟩,⟨⟨Z340,Z3372,Z340,Z340⟩,Z1027,Z1732,Z2634⟩,⟨⟨Z531,Z3528,Z531,Z531⟩,Z1163,Z1963,(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z2863 u24 24) u40 40),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z592,Z3581,Z592,Z592⟩,Z1195,(R (R u39 Z2002 39) u40 40)⟩,⟨⟨Z174,(R Z3100 u116 116),Z174,Z174⟩,⟨Z740,Z3749,Z740,Z740⟩,(R u89 Z1380 89),(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z276,Z3292,Z276,Z276⟩,⟨Z936,Z3875,Z936,Z936⟩,Z1518,(R u49 Z2490 49)⟩,⟨⟨Z386,Z3425,Z386,Z386⟩,Z1070,Z1821,(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2958,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z626,Z3616,Z626,Z626⟩,(R Z1248 u96 96),(R Z2081 u103 103)⟩,⟨⟨Z190,Z3146,Z190,Z190⟩,⟨Z767,Z3778,Z767,Z767⟩,(R u32 Z1411 32),Z2349⟩,⟨⟨Z295,Z3319,Z295,Z295⟩,⟨Z970,Z3902,Z970,Z970⟩,Z1571,(R u49 Z2530 49)⟩,⟨⟨Z405,Z3455,Z405,Z405⟩,Z1103,(R (R Z1868 u108 108) u116 116),Z2737⟩⟩,⟨⟨⟨Z113,(R (R Z2996 u106 106) u121 121),Z113,Z113⟩,⟨(R u109 Z664 109),Z3654,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u25 Z1291 25),(R u44 (R u41 Z2174 41) 44)⟩,⟨⟨(R u65 Z226 65),Z3185,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z816,Z3826,Z816,Z816⟩,(R Z1446 u96 96),Z2388⟩,⟨⟨(R u39 Z315 39),Z3339,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1003,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R u49 Z2589 49)⟩,⟨⟨Z496,Z3501,Z496,Z496⟩,Z1133,Z1932,Z2757⟩⟩,⟨⟨⟨Z149,(R (R Z3048 u107 107) u121 121),Z149,Z149⟩,⟨Z696,Z3686,Z696,Z696⟩,Z1341,(R u44 Z2236 44)⟩,⟨⟨Z258,(R Z3234 u64 64),Z258,Z258⟩,⟨Z903,Z3856,Z903,Z903⟩,(R u89 Z1491 89),(R u44 Z2436 44)⟩,⟨⟨(R Z350 u103 103),Z3380,(R Z350 u103 103),(R Z350 u103 103)⟩,(R Z1038 u116 116),Z1750,Z2638⟩,⟨⟨Z543,Z3534,Z543,Z543⟩,(R Z1170 u24 24),Z1972,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z602,Z3598,Z602,Z602⟩,Z1199,Z2069⟩,⟨⟨Z178,Z3105,Z178,Z178⟩,⟨(R Z745 u16 16),Z3759,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1392,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z283,Z3298,Z283,Z283⟩,⟨Z944,Z3879,Z944,Z944⟩,Z1553,(R u113 Z2506 113)⟩,⟨⟨Z391,Z3433,Z391,Z391⟩,Z1077,Z1828,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z87,Z2963,Z87,Z87⟩,⟨(R (R Z641 u9 9) u45 45),Z3620,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,(R Z1253 u96 96),(R u44 (R u41 Z2119 41) 44)⟩,⟨⟨(R u1 Z199 1),Z3165,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z772,Z3787,Z772,Z772⟩,Z1418,(R u109 Z2358 109)⟩,⟨⟨Z299,Z3323,Z299,Z299⟩,⟨Z980,Z3910,Z980,Z980⟩,Z1594,(R u113 Z2556 113)⟩,⟨⟨Z472,Z3462,Z472,Z472⟩,Z1113,(R u39 Z1874 39),Z2744⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3005,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z678,Z3666,Z678,Z678⟩,(R u25 Z1295 25),(R u41 Z2183 41)⟩,⟨⟨(R u65 Z233 65),(R (R Z3208 u94 94) u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z826 u96 96),Z3830,(R Z826 u96 96),(R Z826 u96 96)⟩,(R u25 Z1453 25),Z2392⟩,⟨⟨(R u39 Z319 39),Z3345,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1010 u24 24),Z1712,(R u113 Z2612 113)⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3509,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,(R (R Z1145 u94 94) u118 118),Z1942,(R u39 Z2790 39)⟩⟩,⟨⟨⟨Z153,Z3056,Z153,Z153⟩,⟨Z702,Z3701,Z702,Z702⟩,(R u25 Z1345 25),(R u44 Z2240 44)⟩,⟨⟨Z262,Z3248,Z262,Z262⟩,⟨Z920,Z3861,Z920,Z920⟩,(R u32 Z1503 32),Z2465⟩,⟨⟨Z354,Z3394,Z354,Z354⟩,Z1042,(R (R Z1762 u97 97) u106 106),Z2642⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3540,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1174,(R Z1976 u118 118),Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2831,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u44 Z574 44),Z3557,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1185,(R u39 Z1993 39)⟩,⟨⟨Z158,(R u44 Z3068 44),Z158,Z158⟩,⟨(R Z720 u94 94),Z3726,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u25 Z1356 25),(R u44 Z2246 44)⟩,⟨⟨Z267,Z3258,Z267,Z267⟩,⟨Z925,Z3867,Z925,Z925⟩,(R u32 Z1511 32),Z2481⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3413,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1056,(R u39 Z1772 39),Z2647⟩⟩,⟨⟨⟨Z61,(R (R Z2888 u116 116) u118 118),Z61,Z61⟩,⟨(R Z614 u108 108),Z3609,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1233,Z2074⟩,⟨⟨Z183,(R (R Z3131 u45 45) u57 57),Z183,Z183⟩,⟨Z750,Z3765,Z750,Z750⟩,Z1402,Z2342⟩,⟨⟨Z288,(R Z3312 u96 96),Z288,Z288⟩,⟨Z955,Z3885,Z955,Z955⟩,(R u32 Z1559 32),(R u49 Z2523 49)⟩,⟨⟨Z397,Z3445,Z397,Z397⟩,(R Z1091 u81 81),(R Z1841 u40 40),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2971 u57 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u109 Z648 109),Z3644,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u89 Z1272 89),(R u41 Z2124 41)⟩,⟨⟨(R u1 Z207 1),Z3178,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z804,Z3799,Z804,Z804⟩,Z1435,Z2369⟩,⟨⟨Z305,Z3328,Z305,Z305⟩,Z989,Z1599,(R u49 Z2576 49)⟩,⟨⟨Z478,Z3488,Z478,Z478⟩,(R Z1118 u24 24),(R u109 Z1906 109),Z2749⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3023 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z689,Z3675,Z689,Z689⟩,(R u89 Z1316 89),(R u44 Z2229 44)⟩,⟨⟨Z247,Z3225,Z247,Z247⟩,⟨Z895,Z3847,Z895,Z895⟩,(R u25 Z1464 25),(R Z2405 u45 45)⟩,⟨⟨Z331,Z3359,Z331,Z331⟩,Z1017,Z1728,(R u113 Z2617 113)⟩,⟨⟨Z519,Z3522,Z519,Z519⟩,Z1160,(R Z1948 u40 40),(R u39 Z2795 39)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2840,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u44 Z581 44),Z3564,(R u44 Z581 44),(R u44 Z581 44)⟩,Z1190,(R (R u39 Z1999 39) u40 40)⟩,⟨⟨Z165,Z3082,Z165,Z165⟩,⟨Z724,Z3742,Z724,Z724⟩,(R u89 Z1370 89),(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z272,Z3262,Z272,Z272⟩,⟨(R Z932 u81 81),Z3871,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u32 Z1515 32),Z2485⟩,⟨⟨Z383,Z3420,Z383,Z383⟩,(R Z1064 u17 17),(R (R (R Z1817 u97 97) u103 103) u107 107),(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2892 u116 116) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z618,Z3613,Z618,Z618⟩,Z1240,(R Z2078 u103 103)⟩,⟨⟨Z187,(R u109 Z3139 109),Z187,Z187⟩,⟨Z761,Z3773,Z761,Z761⟩,(R u32 Z1407 32),Z2346⟩,⟨⟨Z292,(R Z3316 u96 96),Z292,Z292⟩,⟨Z967,Z3897,Z967,Z967⟩,(R u32 Z1563 32),(R u49 Z2527 49)⟩,⟨⟨Z402,Z3451,Z402,Z402⟩,Z1100,Z1857,(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2990,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z658,Z3651,Z658,Z658⟩,Z1288,(R u44 (R u41 Z2171 41) 44)⟩,⟨⟨Z218,(R Z3182 u64 64),Z218,Z218⟩,⟨Z810,Z3813,Z810,Z810⟩,(R Z1442 u96 96),(R Z2381 u106 106)⟩,⟨⟨(R u39 Z309 39),Z3332,(R u39 Z309 39),(R u39 Z309 39)⟩,Z997,(R u32 Z1607 32),(R u49 Z2586 49)⟩,⟨⟨(R Z482 u9 9),Z3496,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1122,Z1929,Z2753⟩⟩,⟨⟨⟨Z146,Z3034,Z146,Z146⟩,⟨(R Z693 u16 16),Z3682,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1323 89),(R u44 Z2233 44)⟩,⟨⟨Z255,Z3231,Z255,Z255⟩,⟨Z899,Z3853,Z899,Z899⟩,(R u89 Z1485 89),(R u109 Z2424 109)⟩,⟨⟨Z343,Z3375,Z343,Z343⟩,Z1029,(R Z1734 u33 33),Z2635⟩,⟨⟨(R Z535 u9 9),Z3530,(R Z535 u9 9),(R Z535 u9 9)⟩,Z1165,Z1965,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z593,Z3582,Z593,Z593⟩,Z1196,(R u39 Z2003 39)⟩,⟨⟨Z175,(R (R Z3102 u108 108) u116 116),Z175,Z175⟩,⟨Z742,Z3752,Z742,Z742⟩,(R u89 Z1381 89),(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z277,Z3293,Z277,Z277⟩,⟨Z941,Z3876,Z941,Z941⟩,Z1519,(R u49 Z2491 49)⟩,⟨⟨Z388,Z3427,Z388,Z388⟩,Z1071,Z1822,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2959,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z632,Z3617,Z632,Z632⟩,(R Z1249 u96 96),(R u41 Z2085 41)⟩,⟨⟨Z191,(R u109 Z3147 109),Z191,Z191⟩,⟨Z768,Z3780,Z768,Z768⟩,(R u32 Z1412 32),(R Z2351 u45 45)⟩,⟨⟨Z296,Z3320,Z296,Z296⟩,⟨Z971,Z3903,Z971,Z971⟩,Z1573,(R u49 Z2531 49)⟩,⟨⟨Z459,Z3456,Z459,Z459⟩,Z1104,(R (R Z1869 u108 108) u116 116),Z2738⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2997 u106 106) u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z671,Z3656,Z671,Z671⟩,(R u25 Z1292 25),(R u44 Z2177 44)⟩,⟨⟨(R u65 Z227 65),Z3190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z818,Z3827,Z818,Z818⟩,Z1447,Z2389⟩,⟨⟨(R u39 Z316 39),Z3340,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1004,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R u49 Z2590 49)⟩,⟨⟨Z497,Z3503,Z497,Z497⟩,(R Z1142 u94 94),Z1933,Z2759⟩⟩,⟨⟨⟨Z150,(R (R Z3049 u107 107) u121 121),Z150,Z150⟩,⟨(R Z697 u16 16),Z3688,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u25 Z1342 25),(R u44 Z2237 44)⟩,⟨⟨Z259,(R Z3235 u64 64),Z259,Z259⟩,⟨(R Z906 u17 17),Z3857,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u89 Z1492 89),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z351 u103 103),Z3385,(R Z351 u103 103),(R Z351 u103 103)⟩,(R Z1039 u116 116),Z1751,Z2639⟩,⟨⟨Z544,Z3536,Z544,Z544⟩,(R Z1171 u24 24),(R Z1973 u118 118),(R u39 Z2806 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z603,Z3601,Z603,Z603⟩,Z1200,Z2070⟩,⟨⟨Z179,Z3107,Z179,Z179⟩,⟨(R Z746 u16 16),Z3761,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1394,(R u109 Z2326 109)⟩,⟨⟨Z284,Z3301,Z284,Z284⟩,⟨Z945,Z3880,Z945,Z945⟩,(R u32 Z1555 32),(R u113 Z2507 113)⟩,⟨⟨Z392,Z3434,Z392,Z392⟩,Z1078,(R u44 Z1832 44),(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z88,Z2964,Z88,Z88⟩,⟨(R (R Z643 u9 9) u45 45),Z3632,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u25 Z1256 25),(R u44 (R u41 Z2120 41) 44)⟩,⟨⟨(R u1 Z200 1),Z3166,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z773,Z3791,Z773,Z773⟩,Z1428,(R u109 Z2359 109)⟩,⟨⟨Z300,Z3324,Z300,Z300⟩,⟨Z981,Z3911,Z981,Z981⟩,Z1595,(R u113 Z2557 113)⟩,⟨⟨Z473,Z3463,Z473,Z473⟩,Z1114,(R u39 Z1875 39),Z2745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3006,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z679,Z3668,Z679,Z679⟩,(R u25 Z1296 25),(R u41 Z2184 41)⟩,⟨⟨(R u65 Z237 65),(R (R Z3209 u94 94) u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z827 u96 96),Z3831,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u25 Z1454 25),(R u39 Z2399 39)⟩,⟨⟨(R u39 Z320 39),Z3349,(R u39 Z320 39),(R u39 Z320 39)⟩,(R Z1011 u24 24),Z1723,(R u113 Z2613 113)⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3510,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,(R (R Z1146 u94 94) u118 118),Z1944,Z2791⟩⟩,⟨⟨⟨Z154,(R u44 Z3060 44),Z154,Z154⟩,⟨Z704,Z3703,Z704,Z704⟩,(R u25 Z1352 25),(R u44 Z2241 44)⟩,⟨⟨Z263,Z3251,Z263,Z263⟩,⟨Z921,Z3862,Z921,Z921⟩,(R u32 Z1504 32),Z2469⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3395,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1044,(R (R Z1763 u97 97) u106 106),Z2643⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3542,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1175,(R u39 Z1989 39),Z2818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697827 ok697827)
