import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298167940976811344028) (lf 57349) (lf 57349)) (node (lf 10330573028832560988180) (lf 66528306077753) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16443154581) (lf 3309885) (lf 16443154581) (lf 16443154581)) (lf 58829040082955)) (node (node (lf 40134926016521) (lf 194620672491620) (lf 40134926016521) (lf 40134926016521)) (node (lf 52231030431759) (lf 69827243729007) (lf 52231030431759) (lf 52231030431759)) (node (lf 8254906427) (lf 3473755) (lf 8254906427) (lf 8254906427)) (lf 131405532717199)) (node (node (lf 81000834017453136398098436) (lf 16040943819) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 96218610196615) (lf 141303956119745) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216705583) (lf 3162491) (lf 69823216705583) (lf 69823216705583)) (lf 6241820741)) (node (node (lf 1140973577) (lf 1974385) (lf 1140973577) (lf 1140973577)) (node (lf 91277957943849737030778894) (lf 3522841) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 125908377247941) (lf 136903762026649))) (node (node (node (lf 2483200005) (lf 69825364451359) (lf 2483200005) (lf 2483200005)) (node (lf 50029859659787) (lf 1121531563521802424) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819292327) (lf 3260741) (lf 12819292327) (lf 12819292327)) (lf 1053962173398221003)) (node (node (lf 110511187435657) (lf 15369543845) (lf 110511187435657) (lf 110511187435657)) (node (lf 15100797085) (lf 140204310388927) (lf 15100797085) (lf 15100797085)) (node (lf 35738222026781) (lf 3228003) (lf 35738222026781) (lf 35738222026781)) (lf 44535523123217)) (node (node (lf 112711552966797) (lf 16980418765) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168335525) (lf 3318163) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911243935) (lf 3383707) (lf 105015911243935) (lf 105015911243935)) (lf 9003002018649834291348)) (node (node (lf 46731190542357) (lf 68727329300565) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154485265) (lf 3490079) (lf 3154485265) (lf 3154485265)) (lf 12027736546106405347334) (lf 8255135771))) (node (node (node (lf 1543577607) (lf 140202699612319) (lf 1543577607) (lf 1543577607)) (node (lf 1286173) (lf 140204713140459) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 3260747) (lf 66524279119913) (lf 66524279119913)) (lf 121509793849541)) (node (node (lf 5033517067) (lf 15503777959) (lf 5033517067) (lf 5033517067)) (node (lf 15101075601) (lf 70927023743073) (lf 15101075601) (lf 15101075601)) (node (lf 95509714830349899919687724) (lf 3244399) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 114912858316945)) (node (node (lf 43432789794827) (lf 62129856897071) (lf 43432789794827) (lf 43432789794827)) (node (lf 10994736881380184383498) (lf 3440907) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 70922862583865) (lf 1671244) (lf 70922862583865) (lf 70922862583865)) (lf 16577716439)) (node (node (lf 954862087519248516) (lf 69827109511255) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7583637521) (lf 3326251) (lf 7583637521) (lf 7583637521)) (lf 48933166964805) (lf 68725718605901))) (node (node (node (lf 13356032135) (lf 12987084341976450662480) (lf 13356032135) (lf 13356032135)) (node (lf 12684861595) (lf 14020102025499227619388) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 3195219) (lf 136902151184565) (lf 136902151184565)) (lf 52232104534031)) (node (node (lf 24740957888523) (lf 62129453998121) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517145063557) (lf 141304359002337) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100905971869) (lf 3309941) (lf 139100905971869) (lf 139100905971869)) (lf 8855446076609906966728)) (node (node (lf 113811198713999) (lf 132507192090799) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915460059301) (lf 3522833) (lf 103915460059301) (lf 103915460059301)) (lf 42336097181701) (lf 48933972287513)) (node (node (lf 963857191877664902) (lf 136905775308983) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825639445) (lf 3391797) (lf 3825639445) (lf 3825639445)) (lf 119311039013063) (lf 139103322218715)))) (node (node (node (node (lf 1106053) (lf 1826911) (lf 1106053) (lf 1106053)) (node (lf 14563877015) (lf 113643749955258445950943288) (lf 14563877015) (lf 14563877015)) (node (lf 3825655847) (lf 3326271) (lf 3825655847) (lf 3825655847)) (lf 58829979607051)) (node (node (lf 92918464454791) (lf 15705358564) (lf 92918464454791) (lf 92918464454791)) (node (lf 10551960982613777399822) (lf 69826975227999) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819341499) (lf 3244381) (lf 12819341499) (lf 12819341499)) (lf 8191291231262545068174)) (node (node (lf 95118293049483) (lf 16980517099) (lf 95118293049483) (lf 95118293049483)) (node (lf 127004935774343) (lf 9482770506747171569856) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216607263) (lf 3244411) (lf 69823216607263) (lf 69823216607263)) (lf 5704818709)) (node (node (lf 9731956877) (lf 17248952559) (lf 9731956877) (lf 9731956877)) (node (lf 131404458746027) (lf 3293467) (lf 131404458746027) (lf 131404458746027)) (lf 1026937276696404100) (lf 136903761928345))) (node (node (node (lf 10000343173) (lf 69825364353055) (lf 10000343173) (lf 10000343173)) (node (lf 10404368998033204142090) (lf 69827377979499) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16577388695) (lf 3211591) (lf 16577388695) (lf 16577388695)) (lf 51132458688581)) (node (node (lf 7379382255801213173892) (lf 7047274567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953313425) (lf 9445881521099733975230) (lf 12953313425) (lf 12953313425)) (node (lf 68723570860061) (lf 3391845) (lf 68723570860061) (lf 68723570860061)) (lf 53331750395977)) (node (node (lf 7527046286980775231620) (lf 1135039063198040268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101166412513444) (lf 3449251) (lf 101166412513444) (lf 101166412513444)) (node (lf 140200551833775) (lf 3506559) (lf 140200551833775) (lf 140200551833775)) (lf 7986683991)) (node (node (lf 46732801187861) (lf 139104933028069) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583686697) (lf 3260709) (lf 7583686697) (lf 7583686697)) (lf 127007486189767) (lf 16846135515))) (node (node (node (lf 2617434119) (lf 140202699514015) (lf 2617434119) (lf 2617434119)) (node (lf 33537051025421) (lf 140204578791611) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524816023577) (lf 3391821) (lf 66524816023577) (lf 66524816023577)) (lf 13758980237)) (node (node (lf 11476770955) (lf 62129454243881) (lf 11476770955) (lf 11476770955)) (node (lf 1008911880251736208) (lf 70926889590881) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 139101174472891) (lf 3342703) (lf 139101174472891) (lf 139101174472891)) (lf 132506252353743)) (node (node (lf 43433863536647) (lf 69826438324303) (lf 43433863536647) (lf 43433863536647)) (node (lf 129204361732267) (lf 3195149) (lf 129204361732267) (lf 129204361732267)) (node (lf 11806492703664705601592) (lf 2031736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577650839)) (node (node (lf 47830836387863) (lf 66528440148023) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124835161132302352) (lf 3178801) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 57730333745221) (lf 68725987057749))) (node (node (node (lf 22541129293831) (lf 15101321433) (lf 22541129293831) (lf 22541129293831)) (node (lf 14832607389) (lf 14020102025498824769596) (lf 14832607389) (lf 14832607389)) (node (lf 106115288604825) (lf 3342675) (lf 106115288604825) (lf 106115288604825)) (lf 61029271330831)) (node (node (lf 42332338626565) (lf 108807751456828358694338600) (lf 42332338626565) (lf 42332338626565)) (node (lf 125905692565637) (lf 141304358969537) (lf 125905692565637) (lf 125905692565637)) (node (lf 9298023808193998979228) (lf 3228023) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8855446076609772716176)) (node (node (lf 96217938911367) (lf 140203907735759) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611234445) (lf 3277077) (lf 11611234445) (lf 11611234445)) (lf 46734412128261) (lf 66526963769369)) (node (node (lf 1253401) (lf 135805189939383) (lf 1253401) (lf 1253401)) (node (lf 7852236853) (lf 3408183) (lf 7852236853) (lf 7852236853)) (lf 972891882211819716) (lf 123709890928845)))) (node (node (node (node (lf 1089541) (lf 53332690001999) (lf 1089541) (lf 1089541)) (node (lf 14563877001) (lf 136905775554777) (lf 14563877001) (lf 14563877001)) (node (lf 4228309015) (lf 3440961) (lf 4228309015) (lf 4228309015)) (lf 120410416455883)) (node (node (lf 110512261111943) (lf 7852564549) (lf 110512261111943) (lf 110512261111943)) (node (lf 10671546511) (lf 115457138711704186634747966) (lf 10671546511) (lf 10671546511)) (node (lf 12819325099) (lf 3408225) (lf 12819325099) (lf 12819325099)) (lf 8781650092016033906830)) (node (node (lf 95117487743109) (lf 16980467885) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035927981128999046) (lf 3187075) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115691405471) (lf 3375485) (lf 106115691405471) (lf 106115691405471)) (lf 14564368581)) (node (node (lf 14026940559) (lf 140753663541456) (lf 14026940559) (lf 14026940559)) (node (lf 855780147877691534) (lf 3440925) (lf 855780147877691534) (lf 855780147877691534)) (lf 56630151028807) (lf 1794139))) (node (node (node (lf 11074117765) (lf 123710025162959) (lf 11074117765) (lf 11074117765)) (node (lf 102815008792731) (lf 68727732002875) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558553) (lf 3342663) (lf 35737953558553) (lf 35737953558553)) (lf 51132458639373)) (node (node (lf 1138699) (lf 7986798663) (lf 1138699) (lf 1138699)) (node (lf 12953297049) (lf 2105473) (lf 12953297049) (lf 12953297049)) (node (lf 35738221912093) (lf 3178857) (lf 35738221912093) (lf 35738221912093)) (lf 53331750395921)) (node (node (lf 43431850270731) (lf 1135035764260307116) (lf 43431850270731) (lf 43431850270731)) (node (lf 101166412497032) (lf 3547567) (lf 101166412497032) (lf 101166412497032)) (node (lf 9371810785588751548590) (lf 1245208) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 5839052823)) (node (node (lf 10182981059645284720644) (lf 136905641205941) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362444841) (lf 3260711) (lf 4362444841) (lf 4362444841)) (lf 127007083520135) (lf 14967070875))) (node (node (node (lf 9597689991) (lf 9371954918370892693662) (lf 9597689991) (lf 9597689991)) (node (lf 51129237020685) (lf 1135045110511911098) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115288719529) (lf 3539277) (lf 106115288719529) (lf 106115288719529)) (lf 13758931085)) (node (node (lf 13624270987) (lf 66528037642341) (lf 13624270987) (lf 13624270987)) (node (lf 10773132750418941878276) (lf 70926889394241) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 106115557138605) (lf 3457393) (lf 106115557138605) (lf 106115557138605)) (lf 132505178579145)) (node (node (lf 87420906365067) (lf 69826438291503) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816082649227) (lf 3211535) (lf 102816082649227) (lf 102816082649227)) (lf 17248559295) (lf 53332287348761)) (node (node (lf 30238650327047) (lf 13798732086666477748278) (lf 30238650327047) (lf 30238650327047)) (node (lf 483383) (lf 3309873) (lf 483383) (lf 483383)) (lf 99135754527527676485877828) (lf 68725987057693))) (node (node (node (lf 40134925950983) (lf 15101305041) (lf 40134925950983) (lf 40134925950983)) (node (lf 34636696870935) (lf 16980599005) (lf 34636696870935) (lf 34636696870935)) (node (lf 7084382990303170461848) (lf 3359063) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 100949364644900102929465358)) (node (node (lf 24740957888517) (lf 8255266891) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368103) (lf 141304224751857) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 3342711) (lf 69823350956091) (lf 69823350956091)) (lf 185823505596500)) (node (node (lf 6420178585566483398790) (lf 140203773485231) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 3227927) (lf 1433647) (lf 1433647)) (lf 11953940565910847266820) (lf 136903762043081)) (node (node (lf 31337759301641) (lf 2039929) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685090997) (lf 3178809) (lf 12685090997) (lf 12685090997)) (lf 972891882211819656) (lf 123709890863261)))) (node (node (node (node (lf 4630585349) (lf 53332689936415) (lf 4630585349) (lf 4630585349)) (node (lf 17044376608779) (lf 141303956054201) (lf 17044376608779) (lf 17044376608779)) (node (lf 93696104730989123407757334) (lf 3547567) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 129207314800843)) (node (node (lf 92919001325701) (lf 1876165) (lf 92919001325701) (lf 92919001325701)) (node (lf 8191210140077751713934) (lf 141304358953151) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845856939) (lf 3514795) (lf 16845856939) (lf 16845856939)) (lf 62127843434573)) (node (node (lf 112711552868493) (lf 16175112365) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541129) (lf 3252619) (lf 3825541129) (lf 3825541129)) (node (lf 140200686117047) (lf 3473789) (lf 140200686117047) (lf 140200686117047)) (lf 16443482325)) (node (node (lf 936828446616682632) (lf 68727597867061) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664227982) (lf 3359007) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 56629748359175) (lf 6376087627))) (node (node (node (lf 13221798021) (lf 123710025097375) (lf 13221798021) (lf 13221798021)) (node (lf 102815008776331) (lf 69827243499579) (lf 102815008776331) (lf 102815008776331)) (node (lf 35737953542185) (lf 3457353) (lf 35737953542185) (lf 35737953542185)) (lf 12249052440094493458444)) (node (node (lf 5033271307) (lf 16040911047) (lf 5033271307) (lf 5033271307)) (node (lf 15101075613) (lf 70927023841345) (lf 15101075613) (lf 15101075613)) (node (lf 68723570810925) (lf 3457387) (lf 68723570810925) (lf 68723570810925)) (lf 62128917192721)) (node (node (lf 25840603766799) (lf 62129856929871) (lf 25840603766799) (lf 25840603766799)) (node (lf 58827026554891) (lf 3424519) (lf 58827026554891) (lf 58827026554891)) (node (lf 9371806279240076607646) (lf 1409068) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14564384967)) (node (node (lf 117110136348821) (lf 1117027413064843444) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583834157) (lf 3195179) (lf 7583834157) (lf 7583834157)) (lf 963883583378350214) (lf 1810525))) (node (node (node (lf 10134610055) (lf 106390194929471084095537232) (lf 10134610055) (lf 10134610055)) (node (lf 10478164998020038606868) (lf 68727732084797) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 136901614297257) (lf 3457359) (lf 136901614297257) (lf 136901614297257)) (lf 52232104534087)) (node (node (lf 7453250302387237781643) (lf 66527500738601) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10773348927599370608644) (lf 70926084087873) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 139101174472877) (lf 3178869) (lf 139101174472877) (lf 139101174472877)) (lf 132506252353737)) (node (node (lf 96216999387271) (lf 110620845065368920025317422) (lf 96216999387271) (lf 96216999387271)) (node (lf 1053944579064422538) (lf 3408145) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1153027620231151800) (lf 53332287332425)) (node (node (lf 10256777044238889312262) (lf 140204444672215) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1532087) (lf 3227955) (lf 1532087) (lf 1532087)) (lf 99135754527527676485877768) (lf 68725718491165))) (node (node (node (lf 40133852209157) (lf 9445746397716005191888) (lf 40133852209157) (lf 40133852209157)) (node (lf 52231030431771) (lf 16980549853) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124075) (lf 3490135) (lf 4094124075) (lf 4094124075)) (lf 131405532717255)) (node (node (lf 80999653353768227677749252) (lf 2056427) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794660253702) (lf 141304224686273) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35738356146207) (lf 3449251) (lf 35738356146207) (lf 35738356146207)) (lf 14631485652)) (node (node (lf 1187857) (lf 131407143362735) (lf 1187857) (lf 1187857)) (node (lf 4228243471) (lf 3408153) (lf 4228243471) (lf 4228243471)) (lf 112713432342661) (lf 136904298930389)) (node (node (lf 48929945329673) (lf 66528440295513) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058213) (lf 3506491) (lf 12685058213) (lf 12685058213)) (lf 58829174317131) (lf 139103053717661))))) (node (node (node (node (node (lf 90117) (lf 9298167940976811278492) (lf 90117) (lf 90117)) (node (lf 10330573028832560988168) (lf 66528305946681) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9002857885867424645268) (lf 3211583) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 58829979639883)) (node (node (lf 40134926082057) (lf 1892581) (lf 40134926082057) (lf 40134926082057)) (node (lf 10551816850382935736334) (lf 69827243728959) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3959775259) (lf 3490139) (lf 3959775259) (lf 3959775259)) (lf 122609439662223)) (node (node (lf 86321394720907) (lf 16040943787) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005338443943) (lf 141303419248833) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 3187075) (lf 69823216705567) (lf 69823216705567)) (lf 7852499029)) (node (node (lf 1140957193) (lf 7584211049) (lf 1140957193) (lf 1140957193)) (node (lf 105015105904807) (lf 3162395) (lf 105015105904807) (lf 105015105904807)) (lf 117111747289221) (lf 136904298930377))) (node (node (node (lf 4630683653) (lf 69825364418639) (lf 4630683653) (lf 4630683653)) (node (lf 50031738740763) (lf 1153058410315055288) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454263) (lf 3293509) (lf 16577454263) (lf 16577454263)) (lf 1053962173263995018)) (node (node (lf 110512261177481) (lf 1892455) (lf 110512261177481) (lf 110512261177481)) (node (lf 10671562897) (lf 140204310257855) (lf 10671562897) (lf 10671562897)) (node (lf 68723839311931) (lf 3260771) (lf 68723839311931) (lf 68723839311931)) (lf 62128917192783)) (node (node (lf 7526974222789667537028) (lf 16980418733) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919941079177) (lf 3326211) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866543) (lf 3408255) (lf 140200551866543) (lf 140200551866543)) (lf 1761367)) (node (node (lf 46730922074117) (lf 68727329169461) (lf 46730922074117) (lf 46730922074117)) (node (lf 7583686701) (lf 3522847) (lf 7583686701) (lf 7583686701)) (lf 12027736550504451858438) (lf 104576584825608357357895706))) (node (node (node (lf 4764803079) (lf 140202699579599) (lf 4764803079) (lf 4764803079)) (node (lf 15944730714125) (lf 140204713140443) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279119897) (lf 3293515) (lf 66524279119897) (lf 66524279119897)) (lf 13758980293)) (node (node (lf 80396297311661228071944203) (lf 1108016365720617126) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 864778000343957648) (lf 70927023743041) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 95509714816837451367415836) (lf 3260783) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 123709085573321)) (node (node (lf 43433863536651) (lf 69826572574799) (lf 43433863536651) (lf 43433863536651)) (node (lf 10994736881380318601226) (lf 3457291) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8657575999) (lf 1687630) (lf 8657575999) (lf 8657575999)) (lf 14967038103)) (node (node (lf 1237015) (lf 69827109511223) (lf 1237015) (lf 1237015)) (node (lf 7583834129) (lf 3391789) (lf 7583834129) (lf 7583834129)) (lf 57729259987013) (lf 51133398229021))) (node (node (node (lf 7305658333200028598407) (lf 12987084341976316444752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 14832345243) (lf 114852675792889672658288700) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 3227987) (lf 101716973658265) (lf 101716973658265)) (lf 61028197556239)) (node (node (lf 42333143932939) (lf 66527500509225) (lf 42333143932939) (lf 42333143932939)) (node (lf 125906229469349) (lf 141304359002305) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905906333) (lf 3342709) (lf 139100905906333) (lf 139100905906333)) (lf 8265082710607389065360)) (node (node (lf 96217938911371) (lf 140203907735783) (lf 96217938911371) (lf 96217938911371)) (node (lf 95119232770189) (lf 3178773) (lf 95119232770189) (lf 95119232770189)) (lf 55531042054213) (lf 66526426865689)) (node (node (lf 963870386419859607) (lf 140204310323415) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7852204085) (lf 3424565) (lf 7852204085) (lf 7852204085)) (lf 114912455614601) (lf 139103053766861)))) (node (node (node (node (lf 1138821) (lf 53332690034767) (lf 1138821) (lf 1138821)) (node (lf 10268876937) (lf 113643749955258445950812216) (lf 10268876937) (lf 10268876937)) (node (lf 3825655831) (lf 3350935) (lf 3825655831) (lf 3825655831)) (lf 12175328513094859710474)) (node (node (lf 110510650499207) (lf 1876069) (lf 110510650499207) (lf 110510650499207)) (node (lf 10551960982613777367054) (lf 69826975227967) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685107371) (lf 3277149) (lf 12685107371) (lf 12685107371)) (lf 8781587041621250719886)) (node (node (lf 112710479093899) (lf 16175161549) (lf 112710479093899) (lf 112710479093899)) (node (lf 127005875364007) (lf 9482770506746634698944) (lf 127005875364007) (lf 127005875364007)) (node (lf 96114251527134608856891438) (lf 3277179) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 7852433429)) (node (node (lf 114908697059469) (lf 16175194321) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015105872015) (lf 3326235) (lf 105015105872015) (lf 105015105872015)) (lf 1026937276964839556) (lf 8265118743802991411352))) (node (node (node (lf 11074084997) (lf 123710025195727) (lf 11074084997) (lf 11074084997)) (node (lf 10404369013426366930954) (lf 69827377979483) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9076653869361651826838) (lf 3227975) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 42336231399437)) (node (node (lf 7379454317793297612932) (lf 7047274535) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15100797073) (lf 9445881521099197104318) (lf 15100797073) (lf 15100797073)) (node (lf 35738221977645) (lf 3506533) (lf 35738221977645) (lf 35738221977645)) (lf 62127843418185)) (node (node (lf 7527046286980976582788) (lf 1135039063198040236) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 92919873962120) (lf 3457285) (lf 92919873962120) (lf 92919873962120)) (node (lf 140200551833759) (lf 3539327) (lf 140200551833759) (lf 140200551833759)) (lf 5973401623)) (node (node (lf 10182836931263069331460) (lf 139104933028053) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4362461201) (lf 3309861) (lf 4362461201) (lf 4362461201)) (lf 113812943986823) (lf 14832853147))) (node (node (node (lf 4764917767) (lf 8265145767599913156766) (lf 4764917767) (lf 4764917767)) (node (lf 51129237069837) (lf 140204578660539) (lf 51129237069837) (lf 51129237069837)) (node (lf 66524279021593) (lf 3440973) (lf 66524279021593) (lf 66524279021593)) (lf 14832771277)) (node (node (lf 13624254603) (lf 66527500755017) (lf 13624254603) (lf 13624254603)) (node (lf 1008911880251703440) (lf 70926889590849) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 103916399599773) (lf 3375473) (lf 103916399599773) (lf 103916399599773)) (lf 123709085573265)) (node (node (lf 43433863667727) (lf 69826438324271) (lf 43433863667727) (lf 43433863667727)) (node (lf 102815948431499) (lf 3244301) (lf 102815948431499) (lf 102815948431499)) (node (lf 12953575613) (lf 2064508) (lf 12953575613) (lf 12953575613)) (lf 1777753)) (node (node (lf 30238247673863) (lf 69826975162455) (lf 30238247673863) (lf 30238247673863)) (node (lf 11216124835160998084624) (lf 3211569) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 48933166948361) (lf 53332555767837))) (node (node (node (lf 40133315338247) (lf 15101321425) (lf 40133315338247) (lf 40133315338247)) (node (lf 8117414155484147122316) (lf 16980599029) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136902151184553) (lf 3391829) (lf 136902151184553) (lf 136902151184553)) (lf 100949364644900102929465414)) (node (node (lf 24740957921293) (lf 1925227) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284316102788) (lf 141304358904033) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564735) (lf 3252619) (lf 1564735) (lf 1564735)) (lf 712789)) (node (node (lf 113810124955783) (lf 140203907735727) (lf 113810124955783) (lf 113810124955783)) (node (lf 12684992677) (lf 3293461) (lf 12684992677) (lf 12684992677)) (lf 55530505150469) (lf 66526426767385)) (node (node (lf 13745439023113) (lf 1144050661371592886) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557072917) (lf 3424567) (lf 3557072917) (lf 3557072917)) (lf 7969930299079227113608) (lf 139103322218709)))) (node (node (node (node (lf 872488965) (lf 69825498701911) (lf 872488965) (lf 872488965)) (node (lf 14564139161) (lf 136905775554745) (lf 14564139161) (lf 14564139161)) (node (lf 7986470967) (lf 3473729) (lf 7986470967) (lf 7986470967)) (lf 129206509478091)) (node (node (lf 84122371432581) (lf 6778560549) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819095695) (lf 115457138711704186634616894) (lf 12819095695) (lf 12819095695)) (node (lf 12819325083) (lf 3440993) (lf 12819325083) (lf 12819325083)) (lf 1712209)) (node (node (lf 112709673787525) (lf 15772262573) (lf 112709673787525) (lf 112709673787525)) (node (lf 1035927981531652230) (lf 3195139) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 140200686117051) (lf 3391869) (lf 140200686117051) (lf 140200686117051)) (lf 16443449557)) (node (node (lf 9731940489) (lf 2007157) (lf 9731940489) (lf 9731940489)) (node (lf 1071961176664260774) (lf 3473693) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 43435608825863) (lf 6241869899))) (node (node (node (lf 13221601413) (lf 140202833862871) (lf 13221601413) (lf 13221601413)) (node (lf 102814874558603) (lf 68727731871803) (lf 102814874558603) (lf 102814874558603)) (node (lf 66524816023607) (lf 3375433) (lf 66524816023607) (lf 66524816023607)) (lf 12249052440094493458500)) (node (node (lf 1006739467) (lf 6912794663) (lf 1006739467) (lf 1006739467)) (node (lf 15100780697) (lf 70927023841401) (lf 15100780697) (lf 15100780697)) (node (lf 68723839311917) (lf 3211625) (lf 68723839311917) (lf 68723839311917)) (lf 62127843418129)) (node (node (lf 17043571204103) (lf 1135039062795190444) (lf 17043571204103) (lf 17043571204103)) (node (lf 1400875) (lf 3358983) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548574) (lf 1277980) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7986667543)) (node (node (lf 10182981059645553156100) (lf 136905641074869) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3020234769) (lf 3309863) (lf 3020234769) (lf 3020234769)) (lf 127008023109831) (lf 16846119115))) (node (node (node (lf 10134560903) (lf 9371950412022486253726) (lf 10134560903) (lf 10134560903)) (node (lf 51131384569877) (lf 1144052309766652090) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115288719513) (lf 3359055) (lf 106115288719513) (lf 106115288719513)) (lf 14832738445)) (node (node (lf 11476885643) (lf 62129454227529) (lf 11476885643) (lf 11476885643)) (node (lf 10773348927599370633253) (lf 70926621089889) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115557138589) (lf 3482023) (lf 106115557138589) (lf 106115557138589)) (lf 114912724066449)) (node (node (lf 96216999387275) (lf 61029808201775) (lf 96216999387275) (lf 96216999387275)) (node (lf 129205167055019) (lf 3244303) (lf 129205167055019) (lf 129205167055019)) (lf 12953559225) (lf 66526426882121)) (node (node (lf 47830836371463) (lf 13798705064517816729654) (lf 47830836371463) (lf 47830836371463)) (node (lf 168229171806260) (lf 3326257) (lf 168229171806260) (lf 168229171806260)) (lf 99135164195684672269221896) (lf 68725718556749))) (node (node (node (lf 13745036271621) (lf 17248821469) (lf 13745036271621) (lf 13745036271621)) (node (lf 52228882915351) (lf 16980598973) (lf 52228882915351) (lf 52228882915351)) (node (lf 9150449853405433594008) (lf 3408215) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 100949364644900102929432590)) (node (node (lf 42333143932933) (lf 7181262891) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628540137479) (lf 141304224751841) (lf 56628540137479) (lf 56628540137479)) (node (lf 35738356211759) (lf 3375481) (lf 35738356211759) (lf 35738356211759)) (lf 1761493)) (node (node (lf 7600770206283894702214) (lf 131407411798191) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3154468879) (lf 3277079) (lf 3154468879) (lf 3154468879)) (lf 11953940565911115702276) (lf 119311441666201)) (node (node (lf 48929945346057) (lf 66528440393833) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622757) (lf 3211577) (lf 12416622757) (lf 12416622757)) (lf 972891882211803272) (lf 139103322218653)))) (node (node (node (node (lf 1409392645) (lf 69825498701855) (lf 1409392645) (lf 1409392645)) (node (lf 32437673631771) (lf 1153058410315284696) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308727) (lf 3178821) (lf 12819308727) (lf 12819308727)) (lf 120410416439435)) (node (node (lf 110511187370117) (lf 1876133) (lf 110511187370117) (lf 110511187370117)) (node (lf 10671595673) (lf 141304358756543) (lf 10671595673) (lf 10671595673)) (node (lf 9224227824150619963546) (lf 3539297) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 44535523155985)) (node (node (lf 95118293049477) (lf 16980517069) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046897705) (lf 3260675) (lf 7046897705) (lf 7046897705)) (node (lf 106115691307167) (lf 3506557) (lf 106115691307167) (lf 106115691307167)) (lf 16443416773)) (node (node (lf 1220629) (lf 66528306045013) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 3408159) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 56630687948871) (lf 6376087579))) (node (node (node (lf 7231862348606289805445) (lf 140202833862815) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 981871590655615114) (lf 67627146502203) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35737953542169) (lf 3539273) (lf 35737953542169) (lf 35737953542169)) (lf 12249052438445024641036)) (node (node (lf 1812062219) (lf 16040911015) (lf 1812062219) (lf 1812062219)) (node (lf 12953264273) (lf 70927023808625) (lf 12953264273) (lf 12953264273)) (node (lf 68723570810909) (lf 3506539) (lf 68723570810909) (lf 68723570810909)) (lf 114912858317001)) (node (node (lf 43432789811215) (lf 62129856929839) (lf 43432789811215) (lf 43432789811215)) (node (lf 10994520702001000833034) (lf 3457287) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1581121) (lf 1425454) (lf 1581121) (lf 1581121)) (lf 16577667287)) (node (node (lf 954848893111279748) (lf 1135041811574325428) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 7583670289) (lf 3244331) (lf 7583670289) (lf 7583670289)) (lf 1035945575462789254) (lf 53332555817037))) (node (node (node (lf 11208351879) (lf 12986944728738600517712) (lf 11208351879) (lf 11208351879)) (node (lf 10478164998020038606860) (lf 68727731888189) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 136901614297241) (lf 3490127) (lf 136901614297241) (lf 136901614297241)) (lf 61028197556295)) (node (node (lf 1155085) (lf 57731139051561) (lf 1155085) (lf 1155085)) (node (lf 99517413531813) (lf 116061638501487749844697152) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 3195253) (lf 139101174472861) (lf 139101174472861)) (lf 123709085524113)) (node (node (lf 113809185431687) (lf 110621361574202983892762670) (lf 113809185431687) (lf 113809185431687)) (node (lf 1417261) (lf 3440913) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 66526963769429)) (node (node (lf 10256777044239291965446) (lf 140204444672183) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12483739828) (lf 3277107) (lf 12483739828) (lf 12483739828)) (lf 99135754527527676485861384) (lf 105180088500219139439820828))) (node (node (node (lf 40134925950981) (lf 843877) (lf 40134925950981) (lf 40134925950981)) (node (lf 34636696838159) (lf 16980549821) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124059) (lf 3539287) (lf 4094124059) (lf 4094124059)) (lf 113813078204559)) (node (node (lf 81000833945388945089052676) (lf 1925323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912192706764806) (lf 141304224555201) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 69823350956079) (lf 3473785) (lf 69823350956079) (lf 69823350956079)) (lf 1744981)) (node (node (lf 9346855575561) (lf 140203773255855) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449600047) (lf 3424537) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 123709622493337)) (node (node (lf 48932092846101) (lf 66528440295481) (lf 48932092846101) (lf 48932092846101)) (node (lf 16443220149) (lf 3178813) (lf 16443220149) (lf 16443220149)) (lf 43435877294091) (lf 139103053652125))))) (node (node (node (node (node (lf 90119) (lf 9298154428528259072156) (lf 90119) (lf 90119)) (node (lf 10330573028832560971784) (lf 66527500640313) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1499191) (lf 3244351) (lf 1499191) (lf 1499191)) (lf 50033081278475)) (node (node (lf 79791760605869319544422404) (lf 1925349) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10551960965571011592206) (lf 69827243663423) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8254873627) (lf 3539291) (lf 8254873627) (lf 8254873627)) (lf 131405532684431)) (node (node (lf 95117487743115) (lf 16846250155) (lf 95117487743115) (lf 95117487743115)) (node (lf 100616656707719) (lf 9482770506747171700960) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638307647519) (lf 3195259) (lf 34638307647519) (lf 34638307647519)) (lf 6241820693)) (node (node (lf 5435957261) (lf 8657969257) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 3244315) (lf 96218744414351) (lf 96218744414351)) (lf 125907840311429) (lf 123709622395033))) (node (node (node (lf 78582687194285503361908741) (lf 52232641437727) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 50031738707979) (lf 1153058410180837560) (lf 50031738707979) (lf 50031738707979)) (node (lf 12282290327) (lf 3342661) (lf 12282290327) (lf 12282290327)) (lf 1053962173398212746)) (node (node (lf 110512261243017) (lf 7449944167) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953313433) (lf 9445881521099734106334) (lf 12953313433) (lf 12953313433)) (node (lf 33539064438813) (lf 3309923) (lf 33539064438813) (lf 33539064438813)) (lf 53331750412305)) (node (node (lf 7527046280383705464964) (lf 15369609389) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716168335497) (lf 3350935) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551866527) (lf 3441023) (lf 140200551866527) (lf 140200551866527)) (lf 6376071255)) (node (node (lf 46732801155093) (lf 13724918087123332661300) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362461225) (lf 3178789) (lf 4362461225) (lf 4362461225)) (lf 12027736550504854511622) (lf 14967087323))) (node (node (node (lf 1543626759) (lf 122609976598687) (lf 1543626759) (lf 1543626759)) (node (lf 33537051025429) (lf 140204713140411) (lf 33537051025429) (lf 33537051025429)) (node (lf 35737953443865) (lf 3342667) (lf 35737953443865) (lf 35737953443865)) (lf 112713566560397)) (node (node (lf 9597722763) (lf 66528037642343) (lf 9597722763) (lf 9597722763)) (node (lf 1008893188419813520) (lf 70927023611969) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 106115557187757) (lf 3285391) (lf 106115557187757) (lf 106115557187757)) (lf 132505178595529)) (node (node (lf 25840603750407) (lf 69826572574767) (lf 25840603750407) (lf 25840603750407)) (node (lf 102816082665643) (lf 3522827) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362575929) (lf 1835104) (lf 4362575929) (lf 4362575929)) (lf 16577650887)) (node (node (lf 17044108140551) (lf 66528440279127) (lf 17044108140551) (lf 17044108140551)) (node (lf 11215908652483279650832) (lf 3522861) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 57730333745223) (lf 68725718605853))) (node (node (node (lf 1122313) (lf 15101321437) (lf 1122313) (lf 1122313)) (node (lf 103914386186389) (lf 14020102025499227422780) (lf 103914386186389) (lf 103914386186389)) (node (lf 136901614280873) (lf 3277139) (lf 136901614280873) (lf 136901614280873)) (lf 61029271330887)) (node (node (lf 42334217674763) (lf 108807751488355205487820840) (lf 42334217674763) (lf 42334217674763)) (node (lf 125905424130181) (lf 141304358969585) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298023808194401632412) (lf 3162487) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8855446076609906966672)) (node (node (lf 113810124955787) (lf 132507192058063) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611234469) (lf 3195157) (lf 11611234469) (lf 11611234469)) (lf 46734143692805) (lf 66526963769417)) (node (node (lf 963870386017198214) (lf 140204310323383) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074917) (lf 3522869) (lf 4094074917) (lf 4094074917)) (lf 119310502109321) (lf 121510733389981)))) (node (node (node (node (lf 1138823) (lf 69825498701915) (lf 1138823) (lf 1138823)) (node (lf 119309428007061) (lf 113643749955258445145505848) (lf 119309428007061) (lf 119309428007061)) (node (lf 7986421815) (lf 3375425) (lf 7986421815) (lf 7986421815)) (lf 12175328519691929477130)) (node (node (lf 92919001325703) (lf 7852597349) (lf 92919001325703) (lf 92919001325703)) (node (lf 10671579279) (lf 69826438225983) (lf 10671579279) (lf 10671579279)) (node (lf 12685107355) (lf 3318163) (lf 12685107355) (lf 12685107355)) (lf 8781650092566125297806)) (node (node (lf 112711552835723) (lf 16175161517) (lf 112711552835723) (lf 112711552835723)) (node (lf 127005338427527) (lf 9482761497348356702400) (lf 127005338427527) (lf 127005338427527)) (node (lf 96114251522628260181950494) (lf 3309947) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 102762974726248130400518164)) (node (node (lf 9731956873) (lf 141303419363537) (lf 9731956873) (lf 9731956873)) (node (lf 131404458746023) (lf 3375389) (lf 131404458746023) (lf 131404458746023)) (lf 1630279) (lf 9150593986187843240088))) (node (node (node (lf 13221568645) (lf 140202833862875) (lf 13221568645) (lf 13221568645)) (node (lf 10404369013426501148682) (lf 69827377979451) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515577) (lf 3260743) (lf 1515577) (lf 1515577)) (lf 51132458688525)) (node (node (lf 7379454317793767399558) (lf 7986864231) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15101075615) (lf 9445881518900173848766) (lf 15101075615) (lf 15101075615)) (node (lf 35738221977629) (lf 3359079) (lf 35738221977629) (lf 35738221977629)) (lf 44535388905489)) (node (node (lf 1171471) (lf 1080992568731861164) (lf 1171471) (lf 1171471)) (node (lf 828755251310133384) (lf 3482023) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 140200551768223) (lf 3211649) (lf 140200551768223) (lf 140200551768223)) (lf 6376054807)) (node (node (lf 10182981046451145187332) (lf 139104933028021) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7583834159) (lf 3326245) (lf 7583834159) (lf 7583834159)) (lf 127008023060679) (lf 14967070923))) (node (node (node (lf 4765048839) (lf 9371954918371161194654) (lf 4765048839) (lf 4765048839)) (node (lf 51131384569883) (lf 1144052860663447770) (lf 51131384569883) (lf 51131384569883)) (node (lf 94300641436780481776877608) (lf 3457357) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 14027432077)) (node (node (lf 10403045515) (lf 66527500754985) (lf 10403045515) (lf 10403045515)) (node (lf 1008911880117485712) (lf 70926889525345) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 139100906021037) (lf 3408241) (lf 139100906021037) (lf 139100906021037)) (lf 132505178595473)) (node (node (lf 81605370723237347941498886) (lf 61030076637231) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 129205167038635) (lf 3260685) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953575609) (lf 2080894) (lf 12953575609) (lf 12953575609)) (lf 53332287348809)) (node (node (lf 47830433718279) (lf 69826975162423) (lf 47830433718279) (lf 47830433718279)) (node (lf 450613) (lf 3244337) (lf 450613) (lf 450613)) (lf 57729259970569) (lf 68725987057741))) (node (node (node (lf 22541666164743) (lf 17248821471) (lf 22541666164743) (lf 22541666164743)) (node (lf 1302559) (lf 139105067245789) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 3424597) (lf 136902151184537) (lf 136902151184537)) (lf 100948774286038799349235726)) (node (node (lf 42333143965709) (lf 8255299691) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026919682362613892) (lf 141304358904001) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 35738356244527) (lf 3277175) (lf 35738356244527) (lf 35738356244527)) (lf 745557)) (node (node (lf 113811198697607) (lf 132507191861423) (lf 113811198697607) (lf 113811198697607)) (node (lf 11611185293) (lf 3162391) (lf 11611185293) (lf 11611185293)) (lf 11953868503918762827780) (lf 123709622509769)) (node (node (lf 31337759301653) (lf 1117028512710705334) (lf 31337759301653) (lf 31337759301653)) (node (lf 7852171285) (lf 3506487) (lf 7852171285) (lf 7852171285)) (lf 936859236700815496) (lf 123709890928797)))) (node (node (node (node (lf 1409359877) (lf 53332690001951) (lf 1409359877) (lf 1409359877)) (node (lf 7969822186296669536392) (lf 136905775325369) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691307031) (lf 3506497) (lf 3691307031) (lf 3691307031)) (lf 113813212455051)) (node (node (lf 92918464454789) (lf 13134604255219358924836) (lf 92918464454789) (lf 92918464454789)) (node (lf 14966579343) (lf 115457138711704186097745982) (lf 14966579343) (lf 14966579343)) (node (lf 16845889723) (lf 3473761) (lf 16845889723) (lf 16845889723)) (lf 44535523156041)) (node (node (lf 95118293082253) (lf 16980517093) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (node (lf 106115691372719) (lf 3416479) (lf 106115691372719) (lf 106115691372719)) (lf 14564368533)) (node (node (lf 14026940557) (lf 68727597867109) (lf 14026940557) (lf 14026940557)) (node (lf 1071952929991475342) (lf 3490077) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 56630687899719) (lf 8255152219))) (node (node (node (lf 11074183301) (lf 123710025162911) (lf 11074183301) (lf 11074183301)) (node (lf 120407060603019) (lf 69827243630683) (lf 120407060603019) (lf 120407060603019)) (node (lf 31339772715033) (lf 3408201) (lf 31339772715033) (lf 31339772715033)) (lf 100344237589254090412032012)) (node (node (lf 1812045835) (lf 108203214782563847118569510) (lf 1812045835) (lf 1812045835)) (node (lf 12953297041) (lf 70927023841393) (lf 12953297041) (lf 12953297041)) (node (lf 68723839311901) (lf 3359083) (lf 68723839311901) (lf 68723839311901)) (lf 62128917192777)) (node (node (lf 25839664226311) (lf 1957999) (lf 25839664226311) (lf 25839664226311)) (node (lf 58827026571307) (lf 3383707) (lf 58827026571307) (lf 58827026571307)) (node (lf 9371810785588751483038) (lf 1294366) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 103367511432038939215052822)) (node (node (lf 117108525703317) (lf 139104664461493) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583670313) (lf 3326247) (lf 7583670313) (lf 7583670313)) (lf 118211393151111) (lf 14698504347))) (node (node (node (lf 11208302727) (lf 1843297) (lf 11208302727) (lf 11208302727)) (node (lf 10478020865789331144716) (lf 2072701) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 136902151184567) (lf 3408207) (lf 136902151184567) (lf 136902151184567)) (lf 8117504253868195217548)) (node (node (lf 13624369291) (lf 62129454227497) (lf 13624369291) (lf 13624369291)) (node (lf 10773348923201055662084) (lf 70926621089857) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 139101174472885) (lf 3506545) (lf 139101174472885) (lf 139101174472885)) (lf 132506252353741)) (node (node (lf 113809185431691) (lf 69826438094895) (lf 113809185431691) (lf 113809185431691)) (node (lf 1053937981860438154) (lf 3293455) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 17248559293) (lf 48934106505241)) (node (node (lf 47832446984199) (lf 13798732086115580952630) (lf 47832446984199) (lf 47832446984199)) (node (lf 1499317) (lf 3162419) (lf 1499317) (lf 1499317)) (lf 99135754491495030974873608) (lf 51132995575837))) (node (node (node (lf 40133315338245) (lf 15101272273) (lf 40133315338245) (lf 40133315338245)) (node (lf 34636696870927) (lf 17249050845) (lf 34636696870927) (lf 34636696870927)) (node (lf 1531963) (lf 3424599) (lf 1531963) (lf 1531963)) (lf 114912858267791)) (node (node (lf 42334217674757) (lf 13355992209000575352874) (lf 42334217674757) (lf 42334217674757)) (node (lf 10846928735012546469894) (lf 141304224751809) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 35738356211743) (lf 3408249) (lf 35738356211743) (lf 35738356211743)) (lf 1794261)) (node (node (lf 7600842271574581174406) (lf 140203773452495) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7449468971) (lf 3293463) (lf 7449468971) (lf 7449468971)) (lf 117111747322053) (lf 136903762043033)) (node (node (lf 48932092846103) (lf 66528440393817) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622741) (lf 3359035) (lf 12416622741) (lf 12416622741)) (lf 1663051) (lf 139103053717709)))) (node (node (node (node (lf 2483134469) (lf 69825364451407) (lf 2483134469) (lf 2483134469)) (node (lf 50029859676187) (lf 1153058410315284664) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639143) (lf 3195205) (lf 12416639143) (lf 12416639143)) (lf 129206509461643)) (node (node (lf 110512261111941) (lf 16443547845) (lf 110512261111941) (lf 110512261111941)) (node (lf 10671595665) (lf 140204578889919) (lf 10671595665) (lf 10671595665)) (node (lf 1548349) (lf 3162467) (lf 1548349) (lf 1548349)) (lf 53331750412361)) (node (node (lf 112710479093893) (lf 16980517037) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046766601) (lf 3285391) (lf 7046766601) (lf 7046766601)) (node (lf 140200686117039) (lf 3539325) (lf 140200686117039) (lf 140200686117039)) (lf 14295802005)) (node (node (lf 15944596496389) (lf 66528306044981) (lf 15944596496389) (lf 15944596496389)) (node (lf 3154485289) (lf 3440927) (lf 3154485289) (lf 3154485289)) (lf 47834057990151) (lf 8255135819))) (node (node (node (lf 1105927) (lf 140202699612367) (lf 1105927) (lf 1105927)) (node (lf 981886983952629915) (lf 13946297033705294348346) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023605) (lf 3162443) (lf 66524816023605) (lf 66524816023605)) (lf 12249052440094493409292)) (node (node (lf 5033287691) (lf 16577781959) (lf 5033287691) (lf 5033287691)) (node (lf 15100747921) (lf 70927023808609) (lf 15100747921) (lf 15100747921)) (node (lf 68723570745373) (lf 3162479) (lf 68723570745373) (lf 68723570745373)) (lf 123709085573325)) (node (node (lf 43433863553039) (lf 69826572574823) (lf 43433863553039) (lf 43433863553039)) (node (lf 10994736881380318609451) (lf 3522823) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 4362592317) (lf 1572928) (lf 4362592317) (lf 4362592317)) (lf 14564384919)) (node (node (lf 954862087519273109) (lf 2023543) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362412049) (lf 3260715) (lf 4362412049) (lf 4362412049)) (lf 1035945575865442438) (lf 68725987057755))) (node (node (node (lf 13355835527) (lf 12987084341976450695256) (lf 13355835527) (lf 13355835527)) (node (lf 10478164998020038557708) (lf 68727329235005) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115288703145) (lf 3539279) (lf 106115288703145) (lf 106115288703145)) (lf 43435743043599)) (node (node (lf 15944059559947) (lf 66528037642313) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119098552453) (lf 141304359002361) (lf 95119098552453) (lf 95119098552453)) (node (lf 103915996946589) (lf 3228021) (lf 103915996946589) (lf 103915996946589)) (lf 132505178546321)) (node (node (lf 96217938927759) (lf 140203907735787) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009357) (lf 3457297) (lf 4094009357) (lf 4094009357)) (lf 46734412161093) (lf 53332287332377)) (node (node (lf 100615985488007) (lf 136905775440087) (lf 100615985488007) (lf 100615985488007)) (node (lf 1482805) (lf 3309875) (lf 1482805) (lf 1482805)) (lf 119310502125765) (lf 105181121517887267174711324))) (node (node (node (lf 22541666230281) (lf 876645) (lf 22541666230281) (lf 22541666230281)) (node (lf 52228882882575) (lf 9445872513900345000124) (lf 52228882882575) (lf 52228882882575)) (node (lf 8254890043) (lf 3359067) (lf 8254890043) (lf 8254890043)) (lf 131406606491851)) (node (node (lf 81000834017446539126980612) (lf 1925291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912193109417990) (lf 141303956250849) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 69823350956063) (lf 3506553) (lf 69823350956063) (lf 69823350956063)) (lf 5973385285)) (node (node (lf 1140973581) (lf 9372026984762366017742) (lf 1140973581) (lf 1140973581)) (node (lf 7449468943) (lf 3473689) (lf 7449468943) (lf 7449468943)) (lf 117111478853765) (lf 136903762026697)) (node (node (lf 10330428896601853558792) (lf 66528440164409) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12148056213) (lf 3244349) (lf 12148056213) (lf 12148056213)) (lf 58829979623499) (lf 9298167940976811344076))))) (node (node (node (node (node (lf 141837671120900) (lf 9298167940976408625308) (lf 141837671120900) (lf 141837671120900)) (node (lf 10268893321) (lf 113643749955258445950943320) (lf 10268893321) (lf 10268893321)) (node (lf 4228325431) (lf 3277119) (lf 4228325431) (lf 4228325431)) (lf 58829174300683)) (node (node (lf 84122371432583) (lf 1925351) (lf 84122371432583) (lf 84122371432583)) (node (lf 10551960982613777399830) (lf 69827243532351) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550600218) (lf 3178845) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8781650092566125297862)) (node (node (lf 112709673787531) (lf 15772246187) (lf 112709673787531) (lf 112709673787531)) (node (lf 127005875314855) (lf 9482770506747171700928) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 3219847) (lf 69823216672799) (lf 69823216672799)) (lf 7852433477)) (node (node (lf 10035389073414974177288) (lf 13577380161132323209296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 3277083) (lf 131403384971431) (lf 131403384971431)) (lf 1026932878649892996) (lf 136904298930329))) (node (node (node (lf 9463472261) (lf 69825364418591) (lf 9463472261) (lf 9463472261)) (node (lf 10404224882845128286218) (lf 2056315) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16577388711) (lf 3162439) (lf 16577388711) (lf 16577388711)) (lf 1679437)) (node (node (lf 6198790635083801870468) (lf 7986815079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15100797081) (lf 9445881521099734106302) (lf 15100797081) (lf 15100797081)) (node (lf 68723570860077) (lf 3342691) (lf 68723570860077) (lf 68723570860077)) (lf 62127843434513)) (node (node (lf 7527046286980976582794) (lf 16980222125) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716168319113) (lf 3416479) (lf 101716168319113) (lf 101716168319113)) (node (lf 105015642808479) (lf 3473791) (lf 105015642808479) (lf 105015642808479)) (lf 5973401671)) (node (node (lf 29139004465157) (lf 13724936101521842143284) (lf 29139004465157) (lf 29139004465157)) (node (lf 3154452497) (lf 3227941) (lf 3154452497) (lf 3154452497)) (lf 118211393167559) (lf 14832853195))) (node (node (node (lf 4764852231) (lf 140202699579551) (lf 4764852231) (lf 4764852231)) (node (lf 51129237069845) (lf 140204578791643) (lf 51129237069845) (lf 51129237069845)) (node (lf 66524816023593) (lf 3375437) (lf 66524816023593) (lf 66524816023593)) (lf 14832738507)) (node (node (lf 10403029131) (lf 62129454243913) (lf 10403029131) (lf 10403029131)) (node (lf 1008911880251736216) (lf 70926889590897) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 106115557187741) (lf 3309935) (lf 106115557187741) (lf 106115557187741)) (lf 114912858284177)) (node (node (lf 43432789794823) (lf 62129856700463) (lf 43432789794823) (lf 43432789794823)) (node (lf 96218878664843) (lf 3178765) (lf 96218878664843) (lf 96218878664843)) (node (lf 8657575993) (lf 1966192) (lf 8657575993) (lf 8657575993)) (lf 14430036119)) (node (node (lf 30238650343447) (lf 66528440279095) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124825265393434640) (lf 3522863) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 57729259986953) (lf 53332555767885))) (node (node (node (lf 13745036271623) (lf 141302345490649) (lf 13745036271623) (lf 13745036271623)) (node (lf 10537312397) (lf 14020088513050675216444) (lf 10537312397) (lf 10537312397)) (node (lf 136901614280857) (lf 3293523) (lf 136901614280857) (lf 136901614280857)) (lf 61028197523471)) (node (node (lf 15944059559941) (lf 108807456308923179341512744) (lf 15944059559941) (lf 15944059559941)) (node (lf 125906229502117) (lf 141304358969569) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 3211639) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8855446076609906933904)) (node (node (lf 113811198697611) (lf 132507192058031) (lf 113811198697611) (lf 113811198697611)) (node (lf 12684992683) (lf 3227925) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 53332287234073)) (node (node (lf 963870386419851398) (lf 140204310192311) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074901) (lf 3359031) (lf 4094074901) (lf 4094074901)) (lf 119311039013001) (lf 139103053766813)))) (node (node (node (node (lf 9262121092) (lf 53332690034719) (lf 9262121092) (lf 9262121092)) (node (lf 12416393353) (lf 113643749955257345633878072) (lf 12416393353) (lf 12416393353)) (node (lf 4228309031) (lf 3408193) (lf 4228309031) (lf 4228309031)) (lf 12175328519692063694858)) (node (node (lf 110511187370119) (lf 7047258181) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819095707) (lf 115457138711704186634747998) (lf 12819095707) (lf 12819095707)) (node (lf 16845873339) (lf 3375457) (lf 16845873339) (lf 16845873339)) (lf 8781650092566125265038)) (node (node (lf 86321394720901) (lf 16980467917) (lf 86321394720901) (lf 86321394720901)) (node (lf 819750800968704134) (lf 3162371) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106115691405487) (lf 3342715) (lf 106115691405487) (lf 106115691405487)) (lf 14832836821)) (node (node (lf 114908697059465) (lf 17248952529) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384938639) (lf 3391773) (lf 131403384938639) (lf 131403384938639)) (lf 47834058006599) (lf 9150593986187843141784))) (node (node (node (lf 10000375941) (lf 123710025195679) (lf 10000375941) (lf 10000375941)) (node (lf 87421711769739) (lf 68727732002907) (lf 87421711769739) (lf 87421711769739)) (node (lf 35737953558569) (lf 3293511) (lf 35737953558569) (lf 35737953558569)) (lf 51132727140365)) (node (node (lf 7379454317793767399556) (lf 7449927751) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10537345169) (lf 9408965512754617893054) (lf 10537345169) (lf 10537345169)) (node (lf 68723839311925) (lf 3539303) (lf 68723839311925) (lf 68723839311925)) (lf 62128917192781)) (node (node (lf 17043571204107) (lf 1135039063197843628) (lf 17043571204107) (lf 17043571204107)) (node (lf 101166412513416) (lf 3514795) (lf 101166412513416) (lf 101166412513416)) (node (lf 7084410014100092207262) (lf 1179664) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7986667591)) (node (node (lf 10182981059645553180693) (lf 136905641205973) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 7583686673) (lf 3211559) (lf 7583686673) (lf 7583686673)) (lf 118210990497927) (lf 16846151899))) (node (node (node (lf 79187223900077411688054791) (lf 9371954918371161129118) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33537050976269) (lf 1144052860663447738) (lf 33537050976269) (lf 33537050976269)) (node (lf 94300641405253634983526424) (lf 3490125) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14832738501)) (node (node (lf 11476787339) (lf 57731273269289) (lf 11476787339) (lf 11476787339)) (node (lf 1351717) (lf 70926889525313) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 3441009) (lf 139100906021021) (lf 139100906021021)) (lf 123709085556937)) (node (node (lf 81605370723245044522893318) (lf 69826438291535) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 129204227498123) (lf 3293453) (lf 129204227498123) (lf 129204227498123)) (lf 141300197744825) (lf 66526963769431)) (node (node (lf 47832447000599) (lf 69826975031351) (lf 47832447000599) (lf 47832447000599)) (node (lf 483381) (lf 3260721) (lf 483381) (lf 483381)) (lf 57730333745161) (lf 53332555702301))) (node (node (node (lf 40133852209159) (lf 15101305049) (lf 40133852209159) (lf 40133852209159)) (node (lf 17044242358287) (lf 139105067245757) (lf 17044242358287) (lf 17044242358287)) (node (lf 136901614182553) (lf 3490133) (lf 136901614182553) (lf 136901614182553)) (lf 100949364581849158054887438)) (node (node (lf 42334217707533) (lf 7449960523) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026919682631049348) (lf 141304358772929) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 35738356244511) (lf 3309943) (lf 35738356244511) (lf 35738356244511)) (lf 745559)) (node (node (lf 113811198828687) (lf 140203773485263) (lf 113811198828687) (lf 113811198828687)) (node (lf 846771849111306380) (lf 3211543) (lf 846771849111306380) (lf 846771849111306380)) (lf 11953940561512800755716) (lf 136904298930391)) (node (node (lf 48929945346069) (lf 1144050110474928310) (lf 48929945346069) (lf 48929945346069)) (node (lf 93091568025198314593222676) (lf 3522871) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 972888033719779464) (lf 139103322218701)))) (node (node (node (node (lf 2483101701) (lf 69825498701903) (lf 2483101701) (lf 2483101701)) (node (lf 1269787) (lf 141303956283577) (lf 1269787) (lf 1269787)) (node (lf 7986405399) (lf 3522881) (lf 7986405399) (lf 7986405399)) (lf 129206375243915)) (node (node (lf 110510650499205) (lf 2007269) (lf 110510650499205) (lf 110510650499205)) (node (lf 14966841503) (lf 115457138711701987074490430) (lf 14966841503) (lf 14966841503)) (node (lf 12550758555) (lf 3490145) (lf 12550758555) (lf 12550758555)) (lf 53331750412365)) (node (node (lf 112710479126669) (lf 16175112397) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241161) (lf 3227907) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 3441021) (lf 106115691372703) (lf 106115691372703)) (lf 14832804037)) (node (node (lf 14026940553) (lf 68727597867093) (lf 14026940553) (lf 14026940553)) (node (lf 1071961176664260750) (lf 3522845) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 47833655336967) (lf 6241869851))) (node (node (node (lf 13221666949) (lf 140202833862863) (lf 13221666949) (lf 13221666949)) (node (lf 120409073885339) (lf 69827243630651) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136281) (lf 3424585) (lf 66524279136281) (lf 66524279136281)) (lf 12248998395249496195084)) (node (node (lf 2885787659) (lf 16577847527) (lf 2885787659) (lf 2885787659)) (node (lf 15100780689) (lf 70927023841377) (lf 15100780689) (lf 15100780689)) (node (lf 33538661785629) (lf 3391851) (lf 33538661785629) (lf 33538661785629)) (lf 62127843385361)) (node (node (lf 43431850270727) (lf 69826572574827) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438613270539) (lf 3408135) (lf 32438613270539) (lf 32438613270539)) (node (lf 9371810785588483047582) (lf 1376296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14967054551)) (node (node (lf 117108525670533) (lf 1135043461982748852) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362444817) (lf 3522857) (lf 4362444817) (lf 4362444817)) (lf 127007486173319) (lf 9224371956933029609626))) (node (node (node (lf 13355786375) (lf 70925010329693) (lf 13355786375) (lf 13355786375)) (node (lf 10478164980977407000588) (lf 68727732084829) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107875993) (lf 3440975) (lf 101717107875993) (lf 101717107875993)) (lf 1695823)) (node (node (lf 13624500363) (lf 66527500738633) (lf 13624500363) (lf 13624500363)) (node (lf 10773348927599102173188) (lf 70926620958785) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557073053) (lf 3539313) (lf 106115557073053) (lf 106115557073053)) (lf 132505178579089)) (node (node (lf 87420906365063) (lf 110621361578709332567834670) (lf 87420906365063) (lf 87420906365063)) (node (lf 1053944578930204810) (lf 3375377) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 17248559289) (lf 66526426882073)) (node (node (lf 10256632915856673923078) (lf 140204444672231) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1532085) (lf 3195187) (lf 1532085) (lf 1532085)) (lf 99135754527523827993837576) (lf 68725718556701))) (node (node (node (lf 22541666164741) (lf 17248821465) (lf 22541666164741) (lf 22541666164741)) (node (lf 52228882915343) (lf 17249050813) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228358203) (lf 3473751) (lf 4228358203) (lf 4228358203)) (lf 122609573945487)) (node (node (lf 42334217805837) (lf 1958123) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912193109426215) (lf 141304224686305) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 69823350956087) (lf 3424633) (lf 69823350956087) (lf 69823350956087)) (lf 1794263)) (node (node (lf 7600842271574514024582) (lf 140203773452463) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228243495) (lf 3375385) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 123709622493385)) (node (node (lf 31337759285257) (lf 66528440393785) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443187381) (lf 3391803) (lf 16443187381) (lf 16443187381)) (lf 50033081294923) (lf 121510330736797)))) (node (node (node (node (lf 4630618117) (lf 52232909873183) (lf 4630618117) (lf 4630618117)) (node (lf 50029725442059) (lf 9445854497302812229816) (lf 50029725442059) (lf 50029725442059)) (node (lf 16577405111) (lf 3227973) (lf 16577405111) (lf 16577405111)) (lf 129207314768011)) (node (node (lf 92919001391241) (lf 16443547813) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953313437) (lf 140204578824383) (lf 12953313437) (lf 12953313437)) (node (lf 35738222026797) (lf 3195235) (lf 35738222026797) (lf 35738222026797)) (lf 62127843434569)) (node (node (lf 112711552835717) (lf 16174915757) (lf 112711552835717) (lf 112711552835717)) (node (lf 89464347826474012186542088) (lf 3293443) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200686117023) (lf 3359103) (lf 140200686117023) (lf 140200686117023)) (lf 16443416725)) (node (node (lf 29139004497941) (lf 66528305913909) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362461229) (lf 3473695) (lf 4362461229) (lf 4362461229)) (lf 56630151012359) (lf 6107521051))) (node (node (node (lf 1006706695) (lf 122610245034143) (lf 1006706695) (lf 1006706695)) (node (lf 981886983952621706) (lf 13946306040904549089338) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 31339638497305) (lf 3244363) (lf 31339638497305) (lf 31339638497305)) (lf 14027432139)) (node (node (lf 5033385995) (lf 16577781927) (lf 5033385995) (lf 5033385995)) (node (lf 15101075609) (lf 70927023808577) (lf 15101075609) (lf 15101075609)) (node (lf 95507501207548606221221916) (lf 3211631) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 132505178595533)) (node (node (lf 25840603750411) (lf 62129856897103) (lf 25840603750411) (lf 25840603750411)) (node (lf 10994736874783114616842) (lf 3178761) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 4362592313) (lf 1638472) (lf 4362592313) (lf 4362592313)) (lf 14967038151)) (node (node (lf 954862087250813060) (lf 69827109511271) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7583834153) (lf 3309867) (lf 7583834153) (lf 7583834153)) (lf 1646665) (lf 53332555816989))) (node (node (node (lf 11208417415) (lf 12987084341976450695248) (lf 11208417415) (lf 11208417415)) (node (lf 10537361557) (lf 14020102025499227619420) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 3162451) (lf 106115288703129) (lf 106115288703129)) (lf 61029271330891)) (node (node (lf 42332338626571) (lf 66528037642281) (lf 42332338626571) (lf 42332338626571)) (node (lf 125905692598437) (lf 141304359002353) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 3277173) (lf 139100905971885) (lf 139100905971885)) (lf 132506252353681)) (node (node (lf 113810124972175) (lf 132507192090831) (lf 113810124972175) (lf 113810124972175)) (node (lf 11068316684945203691532) (lf 3490065) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 55530505183301) (lf 66526426865737)) (node (node (lf 118209782145159) (lf 136905775440055) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094107701) (lf 3326259) (lf 4094107701) (lf 4094107701)) (lf 110514274869385) (lf 123709890977997))) (node (node (node (lf 40133852274697) (lf 876647) (lf 40133852274697) (lf 40133852274697)) (node (lf 52231030431767) (lf 2089087) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341787) (lf 3391835) (lf 4228341787) (lf 4228341787)) (lf 122609439694991)) (node (node (lf 81000834017453136196747268) (lf 16846282987) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617059377319) (lf 141303956250817) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576082975) (lf 3539321) (lf 34638576082975) (lf 34638576082975)) (lf 5973385237)) (node (node (lf 44531361898509) (lf 9372022478413690945710) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585063) (lf 3490073) (lf 61027123585063) (lf 61027123585063)) (lf 125907571875973) (lf 119311307448473)) (node (node (lf 10330573011789929414664) (lf 66528306077785) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443154597) (lf 3277117) (lf 16443154597) (lf 16443154597)) (lf 50032947060747) (lf 8265136760400524181660))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30545328549090a09e47064ed9848602d400d84af0966128c07c8b47169639de5888b1917062d9c7084e35968e2d2c5888b1917062f545b38e77079a0f44708ce350365368e12180b5003638441e783e11b45384676b89f103662d8c5b58b111642317c6808ce11db2218c6488b271a2629a45328e11134a12143d0887d147d3b660fd8ea70446368a76bc75d0e163b564318ed39b1229a2768c3ed0e1606cc5b18b1117aa317c1e982230de13b3e2428a629d9b2da4765cd93000d3b263b885e89d8f30541458ba1965e2e82762c84312d21a1a761c2ff1aee28844b0c3290846277c16f8361111225841c94ec189ea074414541ad90c6217c37f880f035a3afe3788ebd96c6340c62f4ebb92ce258475cc91911113ade2c986729d6b0f4c5b18eb39a062f52758c36b06513abe4b3896111113ab66818b829d57029469b4ea983662d8c5888b831cc6089a753c7510eba1bc2752cc9b1d473a3c2a44ea18de206cc74fc7a107da298a74eca1d0e76289274dc1b31d3312143858a629d2f325474accd316b93a4e1de8d369c9f393c5ae4e91875634ea747cb31182d3a1e534881b1d0d3a365118d489d172c4462f86f09d132994534848513320f4a743cd8910bd36d664b8db514c93a161dc8d469d0738c442f4e8192ba222273fca1b1a9139f65128d489ccb39946a34e7b8d2e350a721ce430a9139e604a800e9cef2b4473b847f04f208ac1e9885f0f420fb464b8db514c539de5688e7507a606cc242875d0e16298c6c488629ceb0f3c1f0822b0a92203c739cc1710be2cc464d4e43982e390c5314da395a2383c27e84f504f213e46a68d3b1b462c9c6898a6514d21e841f68e7184560f4c737cb851c4333ac5ec4da395a232441dc885f1a8e1a4c5728da29c1f15247108c0f164e344c5328e0f14d139b637986f70ff939ae5a58b1916ce2d1c5888b83044e08a41e786ed036538363b4885d19222c9c6898a6514d21e844cc8e0c9cd3334c6684e679c96324a724cad11c22206c7244e65903620646a68d4312d22aaa731c48514c939866a189691a8d397e26e84cb07b539760d58e5b87da29a2710c3e107da15247108a689cb32b946a44e0f8f42383a72bc27303da07bc72ac54910ba394e60a8e519932325a727ccd3182539366088e4b99f22dea724cd13164e303c648854903f62172723c83315522ab447f8a509c8b2cc45db4e4396623472720ca65152a344471fcd211a3d38f651687a104562e1458c8bd918c60f4c0d286f09c77333471ccd151a2538de5a38b4b16222c645c18b67035606b41e78e358dda08aa719c0971a7d38c66688cd3192938be5548d4c9b1336246894e2d8f4a1c3c715c7370df1024e049800e9c53283c50588a713a9389e1978d369c4b2a4c54a88ad13a5388e5938d1314d138866898d15181d387e5938d1314c9387620d83da9c37027c69b4e1993b2288a70bcb1d169938561dc83c301f1384e54a8a93127a274a708ca6514d228b451583ed1c1f1c2c706c22b0366382e5c18d0316c538262bc85f29c0f107c20d8aa888e30f5c1ec84709bc7002c16e82e106ae0f6c6f589db1bc5381641b897b02c21b2c3474e03893a12c4700c36f1a71379649a89431bca0e5a6ffc349068a22246bb89d7143937ae2918dea8fc31fac3f086f89bfb20cc4ec8aa89be726a46f98dd713b22a9a6fdc6db0f0617c26fcc83712f62aaa6fbc9231a7137d62918a45155137ce4d589a90df2375c4168aaa9be3138426783da9bdf26a450e4de392e22904553476f8ede378a6f6caa5155a29146f5c52907b537a60ce81a11b29379e2b0855d1b2b001c6ca86f09bcb05846a14de38ef21be26f0c15902a6003a6efc12d02c20a244148d429bbb37242f687110b15376e032807d00fe34dc69f8991121a246448f8dc9111222e445d85ed06561c4401c858a9bb3245448488889baf25c44bb88889bab05843474dd395622ae46d18d4c9ba326545074dcf8be617c42bb8579111216c40074dcb94d2283c6e58d129b9b095c3ea87c30de1372e68a8cf49b9323dc2f985f11132371e45c88889b8b147469d4dc38c7a37066488dbf9a2a31226dec161033136ee4bd8aac9b73283c50588c513a936de5ca8db59932346a6d9c6930d9a216c6d8c8191a8536be5168a649b5b217442d8ab70d2e36ae6a58da9923635026d3c6a31b4b351c6d1c96b1321368665288809b3f1f7c37c4d9d9b1e26426cdc00716422c7a6ccc69310c2218c40c87cf1a861b046a04d97800e36566328d93998a2c6a6c8caa51a99243e6a0890f1a95363e47b8331065e226c6c6c8bb1111362e228845d07b5362668a8c909b0f242448a88891b0b258c4c84d839922360668a8b8e9aff21846becb991a42323a6bdc96b1a9935e65128a23135a277c1ed4d7788ca11641ed4d7591ba2b545074d738eda1ddc37c4d71855634ba6b7c9171a8135b63e888629ad71b443628d410bf6350a6b4c86310c21f2c6ac4d6789e22b142a447038e06269a6b2c4ef101e088c1438289008a07624dcc71f080226e26b1c8dd0eca281a6b0c30705b60f6a6afc3bf075a357669b83031a75356e35d85790d0e18540074d5990162044378432d865a34da6abc6b511ba1d942e84d558b4e15ec37c462581a218926a9c6870d1e03443114d51941e281c20689d49a9f176c2e880430b49) (q (ReplayFast.packedGroup 6 0x353427e8da29caf3ad40d94e538f2e1c14724cc5f18c627865888b1916c62e144f04e299a7234cc14e8d35056a34f41578d3107720e7c1d88d471a7634dc17f8ae510c6323c64b8b35165e2e6460a8da7032e06447068d4d09fa1524216832e9c1b37ac4b583989b4f34e41d88d370772351c6728d4d103613f472b8da38a920a2c216812d03320254194889b05dd339656f8d8695cb1d9c3b48d3f1a921b740518af11aee367213cc49d048602d400d8da704f2353427e8e4884f3006c05a82431a5e12746d38da301b63b646a38ecf0d2634cc53f895d1ca63524572881904e609e440a8d430a9230445948b7b19ee080c032819902c234ec1cf8d3901f2397c5a3840516223b446728e2895cb369c6d1801b016a090c69780db1db2351c767895d1ca6352442e8e7b079e0694706495d9db2351c34984491a922b946c289911dda25746a08edb922e2222767c6930ea207ec7718ecf079a0fb47218d4c9db30efc3518d371dea350a721c4fd1c7a390a767c7691a922b9476d89911a6e25ac764c3a51a75369e12180b500361f243e6879701f62d1c5a58b1116322e0c5b389e184560f3c0d94543848634cc697829d1a6a0ad469e82af1a62351405a801b13c22ac45688ad7158a352c6a48d4d0ff21f9c37c8da715622b646a38ad11a962b5c6a48ac51a9a34cc3fc87e70df229b43dc8d2f0a86361c36686dd1a8634fc7678db3103203e46478c93168e2cd45948b1117322dec5878ec9038a001a767c9d9073e34ec4b58a7914e2286c39b8aa49d93276414582030296020c69d8d3712d637645388303154a3b1639f88c29d03020c1014a6d93b210b46f78a23143a1cdc5368aa51bab258c7404da793b21d2c53c8a1a93c3090c69982690f7234bc14e8d35056a34f41578d311a8a02d400d80db13c21a4c6d3847b07ce3b647088d4b07a61fe43fd87e709ea071c2188d410df21abc34b86a91d92351c6a18d3f0b4e3b1442e8c8f19262cd45948b9916f60a2c101812d1ded369e6a282431a6634bc1578d31056a34f414e8d3504d2278434987b90036369c6a587f90ff61f9c6a086f90d5e1a5c3548ec91a8e350c69f8edf0b4e3bac42e8c97165e30542a484fd09f2353469d884312d237526d3c9e10d261ee46978243016a006c6d38ecf1dd621746488ef91cf53bae69780b501b62064139880f04f2350c2a48c1116522dec1018065033205840aa815b1a76003c1cf83a5075a34e407c8d371a8e2d1c16e8b1106de2e0c486822b08ea0d6273dc6931a5e02d406d8c93192e2ca45978b7b182a152423f827109ea13e41e982031a762f540328b1103322d1c0b08e7b01f5394e69782430036036c775885d1ca6324477cc3ed1c453bae349881904e609e47758d430a9234dc60883a5165234ec5bd816104063bde03281989ca702d442e8c97165e30542a4847f09fa13d41e98d4d17aa3bb47294ecf803602d41218d2f1b4e1a4c3dc8d3301b61124218843b03da111429f8d491a6e3bac42e8c8f19222cd45938b991a260a2c0968199014634fc3548d4101f61fdc3f28b470df22c443918bd51da23b3c1e94eeb8d26206c40c8d4d1a863bd47758d469deb1a4c1d686b51a7634fc0b080a30331369e3dc8d330e961d9c3b481fb1a7e352477183cf07da369c779cea704563bc66318eef99d62e126d3c6930f721e443d08a631a262c9c607854909d613f427c8d4d1a763bb46a087f70df227646d38ae51a8e0efc3518d371a86028c2d385f09b4f1a4c6d38d431b77210c6dd4eed8d261abc34b8d471a863bae5728ee792d22642771c1fb0eba2ffc0d98d1316c62c9c5888c0f17aa152423f84f507a53b16404881b1a9a25a476288fb1aa53b7e2168449088a352469b8af101463672764cd410d5234fc34b8d430b4e1abc6a386930e961da46a48ec90be200b448a858a9a03340c6804e5396222d1c07d4bff8eba06cc5b18b1118be3a9c3d08a6493c31ee412180b50036368c4f0847b07ce0d7407c84c3169a33145ff4e159ca6218a708c3e708f638424f0c2431a661ee46d18d4b0ff21f9c37c87231a5e02d400d89e11a9211243b488631926325c5948b2f16f633dc60a854909fa09c427a8d4d04063b445078a0b114e27546728ce716222c545a38b131c2a001c6a3806f15be361c73ac6dd1a7d278600d80b504861ee46998da31a961fe43f386f90e4634bc4f88ee31a7203e45a38b4b16222c645878b8317aa33945b380071dce0f6420289e11dbe218c6478c97166a2cbc68f8c151cea0f4c242847f0a9210b47708add1a9a206c7124ee9923a34e273ac86319262ca45bd81c507c239d410184fd00da01bc6a68d371a7e2b746bb877114453b7e3dc8d330ff21f9c37c874b0eba06cc73a84fd09f2353469d8add1dbe288c6a38d77077e34da773c19b1dce06cc376875d0456218c23a847f192e0f6c59789ad182a1524216844508060b6c69b4ee7842e0f7473a83db09d613f427c8d4d1a763b96522834509353b8e3dc83b9073e0ec46a38d3b1a6e2bc476d8863192e2cbc60a8edf0a9210b4770ca791d393b7e57884eb09fa35344ec896b14e22a9a76ecbd507a53b6e3a587671a7e028c36e8dc9132138d61e98e1197aa2f645888b1916c62e147084da3848602d400d8ed91c6a03e476b8da31a9211243b488631922325c5938b2f1a26) (ReplayFast.packedGroup 6 0x36ec1588d31053e34d4705848508f60f3c13c80b5026605fc13b8007161e18bc588885b16c632440d98b270e16384e6898a669b77089c13c8d451a7a2b6456884e19a8e13846a54db9962e001a536c7e714da1be25ffc62f000d13861db8ee8844f09e41218d33016a085c00d819b01b6089c69e82b1053e34c469a8bff09b609ac3fd8d4101de36ec74d8e9f030634cc0cd82171a7a136c13587b91a8a13844318c9316522dec69c8db9103609cc7538d4c9b73066c10b8d331a8a138469e84db04d61ee44318c93165233dc5bd8c8f166a347c5cc87f90fce1be43918e5d1da238d41f0820304e207140038b13162e2c5458c8ce7170a08ac3d08ee91a8e0f041d78e131b7234dc69d8d4d1a922b8c75ec51d1d6b11ac2ac4ea98a2614641ed4e9b848634cc0cd80db042e089c69e8bff09b609ac3dc8d4504f213846dd886319262ca45bd87fb1a8203bc69c829f1a6a0ac46988e9b103609cc6a681831d4f2b8c101842d0ab2147469d83af1ced3a6e00d82431a662ffc0cd80db042e089c69e84db04d61fe43f386f90e460a7c69a83d11da211fc24284750f72351413c84e11b76218c6498b2919ee323c59a8d1f17321fec6a080ef1a720ac469880b51d3e0a2c0f681c5000e2c4c58a8ce7123a351c1e083af1a6e34ec6c58e9b1c272a547098983141d3a7e0be82789d373534571851d0ab138462ed85d3115216926ddc27917fe090c699819b01b6085c1138d3d09b609ac3fd8d4101de34e43fc87e70df21ee46a284e1053e34d41588d31016a006c3b481ef1c1638441e68dbb101e3bca6ddcd4915ea34cc26d885f191e2cd45cc8d1f1b760a2c275855908d634dc1e08e77923a351a6ddcd4915ea1c8c0998139027609d40038d3b1a862c4c58b8b151632339c5c2822b0f4224746a38e131a9a276428e8dba9c23006c1218d451a66089c69e82b11a620a7c69a8e0b17fe1da46a48af503de1d7413c819b01b6085c26d826b0ff635040778d390f72138405a81b302fa2d8c5888b8317aa08ac1e9880f080a217c6478b3517320a2c27585050a0e156469d8d4d08c23b941ed4e0b8eba0f3c11181b31d7a3a9a5ffc2431a66089c69e829f1a6a0ac469882791a8a02d400d80db1a9606140be81831c162ffc23d83e706ba12fc5fd8e7717f9382e699821703361ee43e487971ca609ac75386f11cd6072440a840510c2323c6498b3516522e645bd828b040611fc1f0822b1c1638425ffcbff10c6323c6488c93166a2c9c5948b991a262dec6458273101e205410183e1169a08ac5c18e3796222d8c71b4b4d87a22d32645ce5d19162c445b18da31c220f841f6820314c607143d08e7b800e08ac724ceef162d2ffe3ae8bff101e39247534bff83de217c6478c91166a2c9c5cc8d1305162ffc23f83ed14c61e84779495f92be25944444e6b898e134c1ed4b8b964a2e2a72ec1c70516101c1014e1187a606cc5ec86ed16322e141154da3879e3a6a645cb0f1b46001c23f81c502660a2a261cbfb0985089e13c8227165f352c1e183b71dd2351a270c6b10d7208a66a0891b1a8d089e29d827902f2351412180b5003613840f482cb04da39ac1db8185030603fc3e6822919262cbc594847b07ce38442a28b7b044e0f4c5c18b8516222c645b18b170366001c3ae8c8a8453217c431879b04523bc47534e2999d6318a597c7cd1922324c64b8b2716522cbc6898b7b182a38a45888b631cba152423f8227170a2c6458b8bd918c6001c73d81a51d421d4474cc1cd040539ee23f8bff07a610441014e5d8f9a38a45888b63087638de76b81b29c532e0c71483d1044d38a66488b271a262e0c6d18229079e1bb47544da788921522645c1cb0405138613c8d45048634cc05a801b1a6238dc14d8d3509c20edc0c2817d01fe1f340d68c8f1922325c59a8b27165e2e646898c151b4e152464583e1101e20540d58b6316222e0c62f822b1d321bc26d3c47f09ea368c5888b631cb9368e5c18bd504563a7c1e94c8b8a920a2c1f0840b03562d8c5888b0f17aa001c1e981d3169b12147688a6293c325ac6f583928a870d8419444e1848634cc698829b1a6a006c05a8e3704f2351410b819b01b6127423d83e71c2212cc13581ab07a603fc3dc8b6309ea1ac458881ad161e2e0c647800704562cd409981d1101e2e6414541ad835a205442f42799a8a090c69982170336036c69782b51a7a150c135827915622b645688ac51a8e352c6a684e31be2138469c839f0762361c69d8d3703220bfc70647dd98a63484619462f8f2e1c1458789e1162d09e61218d330336036c10b854304d634bc14e8d35056a34f41578d311a8a02d400d82791b46369c31787050f2e03ec3ee8b4d198a322a6d3cda30d26090c699819b01b6085c2a1826b1a8a34bc1578d31056a34f414e8d3504f2352c2718d3909c2133c6f8849d1db20e7c1d88d471a7634dc67282ff15ca353440d885d191e325c59a8b2f173230546d34da3848634cc0cd80db042e150c1358d451a5e0abc69882b51a7a0a7469a82791a9637c42718d3909c2133c24e80b5003638a438287971ca63a9c37881c9102a21846478c93192e2cd45948b2f173230dc60a83b9073e0ec46a38d3b1a6e0bfc6d181910dae1b3436e8e0d1a82350c69f8d4d0c62163c27e85d303ee15226d1cd39076234dc1dc8d4719ca))) (q (q (ReplayFast.packedGroup 6 0x321e72f8d388fe318bc75a8d3d02fe2bf477a462f9d6a34f40bf82431a66085c0cd80db0fe2090c6998d3d0c5e3ad46438d4915962b546a58d4709c634e40778da8990f090c6998d3d1d6a321c1218d3302fe34f43178eb514aa2ae45678d4d1a8e0edc1d58d391a7613746f584cb1cbe276c77e4ea1891e12245534e199c323532729c90b1db518be75a8d3d02fe090c69982170336036c31787f184d621c43f88d4101de390e69c8da387860eac6a38b839a76258675d89908fb72434444462f9d6a34f41218d33190e3ad47638ee51a6a090c699826912c2352469e84490fb6353427e849d0a92303c5938d1318222ca45bd8da3093a05fc1218d33016a006c0cd813304de04ec0bd80070406350c5878b1b0c5e1d2c3ab87630ed62c4458e8d3f16c631943618ea10de221e46a587911062138c37c8d3901de35042ba8a7b0e41258669e82431a663ad46438eb51d8e3b9469a87db1a9a34f427e89f112c212742a48c0d166a347c6088b2916f62e0c1218d331b4702d400d8bff1c1e0edc69c8e5f080a3b446458e4297ff303c5938d13181a2cd45cc8243016a006c0338bff1b45322e382879719152e0e12180b5003604cc137817b04ee001c1018b0f16262c5c37f8b11162a2c645b18ce7170a06cc1e683cf04561bbc3d08e2492c334f41218d331d6a2e0c69e8ec7088a34dc2168eb502fe090c69983c3076e0eac6a38d391a76137472f8eed05fe2582645ce530de132260be8eb48fb7090c6998eb51a7a1f6c643cd4b1707138c1db8d388fb73b9469a8ec71d6a34f40bf8855048634cc05a801b14aa322c38287971ca618bc37880070392019c64484eb08fe13d427c8e35045634ec1f083ed17062c4464387db01de34e42658e5f0786351c77e89bd13b635243ab8a0b04063bc667e8b7f99322dfa644cee51a6a3ad405a801b0486322c317800702663b1c03387050f2e394c3788a55093a34f4707844919123522707c1c90a9230346088b3516522e645bd828b0e4a080a644c7970e0a3b1c75a8d3d02fe21541218d33003610ec0d98b67163232243ed80ef1a72137472f89db1dd9322e7638d3d191611247788d48991729547728d351d6a34f40bf82431a6602d400d8c8b09d611fc27a84f91c6a34ec1ee83c3076e0ef46a38d391a6e132c77f8e5e9917090c24e8d3d016a006c7074273840609cc6454da3848602d400d806702f607ac003828b161e2c5c3cd8b1116322d8c5c28da304553bfe77e82ff083e150c4f04b89991a2e2277ec96b155a2a9c41688f914a13bc675a8d3d1de23bee6a08ef99dea0edc77bc91f1a713bc675a8d3d1de23bd61e18d469de3090c6998eb501de34e472f84cb09ba34f41d583bd1a7634dc17f89e11aee150a777ca2714c93bb62168a23143a1de4775c89713753b960bf8243054234ca76fc6d91a7d3b1e0bf82431a663af61598d309d6b05fc1218e479a660adc6974e1d87e2122470e4e1f90662aa42478e469c1f15247078c0f090a387a6ddc4fd1b7630346088b3516522e645bd828b1cba07b47688e429b7707ec0f789699d8e152213ccd21173105fe1218d4504f2089c5588dbb02fe25a46a38ad3158235246a68d471a66136c74fc3c1075e34dc75e8d3a92d309e40bf82431a66066c06d82171b76136c13588578ff635040778ee88447339c4e9417f848634cc6dd829f1a6a0ac46988227156209e46a280b50036036c6a58acd15922adc6a38d491a9a088c42b817f1d3e25a41ee83e107ce0fb40d28ea91dbe3ad440788151dc708ac77886f09dbf34cc14f82b1042e066c3dc87971ca618bc13586f1000e135c2a98e6b0e4600f469c89db03c20ecc1d08ecf88563ae669b82ff1a753ad642d8c9119262c9c5948d1316f6080c0e28007162e2c645c2822b0f42299a4b4c27902fa3a7c1218d33044e2ac46dd82b11a6235146a58acd1a8e2b246a48ab71a9a088c06d819b042e215c0bf829f1a6a02d400d8e35080a39ac13587b91d4e202440c880f1a8608ac5c18b1116c606cc37d89691d3726443258d410ffa03bc3d48d391d362a92753c85b191e324c59a8b2917322dec72e4e9f848634cc13c8227156236ec1588d311a8a352c5668d471592352455b8d4d0446066c10b885702fe0a7c05a874b0ece34fc77987911d3e15347548a23144a27644d986f89d3f3a7c4b58d3b07420e9c69c8d3709ae3ad274fc0db13221b143688d4101de34e426b890d123209ac4448e6d13ae212c5564e9b93ae384e4868eb89c1704e409d8d3b1a8625ac362899090af1a4c352851d9dce350a111c06500fa01fc69b8d3f08d6367436883311a8203bc69c84d705b63aa42ac417f9a96006c1218d451a6636ec1588d31053e34d4705848508f60f4405a817f038a09cc0e480071da218bc42d8e13192105fe00d82431a8a09e41138dbb1a660ac4698829f1a6a352c1e783d108f6121423f8e0b02fe088c55b8d4d15922b346a38ab1042e066c06d8e9b1012206442b88151a863b4428e820316f2384e5938e128a3b25a46a4853b085a147469d83a1074e34e422684d71dce2fc413586bf0d8a2c4448689191cda317c44486f113ae1bec3c58a229d3714ec699819b05162e6459a8b77191e080c42d87b90f9209ac0d984d716ca34e458a83b317e6113228ec51d155a15644ed8e6a82ff006c1218d451a66) (ReplayFast.packedGroup 6 0x23042de48078dae264448b8e53116e22ec5118a1d06521c3c1ff89ba816f0404697842d1a8a34f469889e714ee34dc04f80b715b22b446a38d4b1e1638c205bcd2f1a6229dc69b809f1a6a1ee421680b7100e1bdc3c887a50f4e1ea43f18d41154a13ac27e8d4d1b1e2aaa552cd3701ee34e40718d31013e34d41f08d4504e6006c48e8d470d5e36c44f884331692218c1d68c8f1a762cd45cc8e19103620646a68d4302c225ec5528aab0d2214a445e89ec9c330a1c1448045000e2c3c5898b11162a2d8c5b781b10dd607626d8cd371a6a0f842168d6910c6323c59a8b99075a34ec6d8881b103235346a1897b155637ac16d83309b630a1c144840b008a113c0038f1117e135a6698842d03361d2c6b48e770429201e05b8d2f1a6229dc69b809f1a6a1ee42168d4504e6066c06d8e85100e1fd478586f91a8e38646a4853f0c4e34bc69c8d31013e10b4139801b0336036c1d68d3b1cf236c46478b3517323b1c78b82891032350c3608dbc9cf31d2c3b282151a7e1d1c36985eb033215e46f04e198f721dd47878e19042a3b640e18e78900f34dc698809f04820f84216801b033635043ff80e31e0502de6978d3114ee34dc04f8d35049e09043dc842d1a8a09cc0cd80db1a963a1469c88031e16351c05b88010dee1e443d287a9100e101427a840b1ad236c46478b3517323b1e1438283103204b46a186c1033135a6698842d03361d2c10a81e700be0cba403cd45085a34bc69b8d31013e3c2c6a386271a72093c1f0801b0336036c6b48807089e2d246d88c8f19222cd45938b991a263b1c139801b03622d8c5b38b111632317c5a586f101fa3c7e40a80b3051136c66cc885d10c6066440c86b51a8634fc0ad8155001e15e416e803a96931bfc3a78f1a900f34bc139801b01b62fc45f98b11162a2db45a48b6501fa06c400280b30dd61bfc0ec828317322cd46478ed910c502de3138d2f1a6e34c404f8d350f720f8421682730036066c06d86f30df61c3c0d8821516c62d945b381c316222c5458c8bd518be2fcc5a580fd016602dc403840509ea079c14180591732066459a86930d82323c6d8885e900f0f4c22784ef05062e645cd8b35164e323c5fb84871db228cc431874f0de1200e40386f510053a16698809f085a03dc6a08e851e171b5c6ce4f038de61bec38781b1042a2d8c5888b0f000e00f40f38e77884a0cba53bcd45088e29dc6a48ad915a2351c6a58f03048210b448d87f10ffd29de69a8a771e161f8c6a080f71a720efc73b4f1d8dfe1d3478dcebf03613c2e53b86f504823c2c4034d69803613ac27784fd09f20f4c6a68d3b17aa2f745558b11164224d44b5897b168e2d8c6338d471a8603f40d886a3103202e405986ff1ad23c663388f0d991e35966908c5294ef111c6a4842f1a62093c12087b907c210b46a2827300363c3453b86f90ffe1c8c3ba86271e1e38641d88d650dfe21746478b3517320a1c1448f178166011478ac0fd1e27001c5a38f119a062c3a6b2c273003606c45b18b6716222c645b68bd518be2d2c1e986f101fa359405b8b9917362cd45938c8f17ee217c24383bf0d2628e46a38d871a99386627e8e189e1f206c70c4a77888e29da783c4ef1e0e35966b286f09e1b09044018f0b876234e41df8f09923e351a783c81503a60a1a782c81b09fa39e673c885e9e071f8c718cd4114db03dc77449e79a620a8c69744e99c62218a272c4eb155509a61d88d3884c713a41eb84e48203351469e8d33191636ec2248d4913ce09a4131810115b22b445628d471a9629b46a64101889235244f38d33085a0404780c7e71dc33b8437c495d869234ea080c2731a8a1ee40f681fb1d6a353421884491a92111469b89e703ee07a46998d2f07c210b400d80db1a96040437b87910fca1ea46a0895d0f16028c77f8863191e2cd45cc8f011a720cc416d82df137628744ed89d707b6222423a834d07a6126c5ea84eb16220a0c5a380b301f13c062598eea9dff1a4c3578efd9b3a351a775cc8f19222cd45938b991a2629a438581b316c62c445ea8c5f07a61bc42778815050d25766a584451a6e11246a4842d12ba34e45128a2313ae3bac776c2db13620dbc76dc8fd1111309e6818c9c92bb11246a481fb085a12cc512899314d2344c5938c9112ba218a080cd4b04e635143dc8eb51a9a279c1f0842d00361be43fe872313b2189c51187711a7e3b6c4318c8f1922324c59a8b2716522e646898c371dda04045a38b4b16222c645ea8c2716ce0f4c0d984ef0e120a1c14185d31032011c7084eed89663a74772c99314d13b6e349869d0d6a350c7738d469d8f1c2c5344ebd90c6323c6498b3516522e6461b8283008e174a75dc6891a853ad640d84fd10ba39e66be82869c3f02cc1414dbb9a5e024e69982af1a61021e0438092991734bc699829d1a6932260ab800e97ff022473c4b4d952e38fc6474a779a92279e21687f18e1e1c645124273848634cc0bf82b904e518be75489e71c3d09ce0bf82431a66085c0cd80db0c5e21cc135827314ee352a139c2431a66066c06d82170c5e05fc439826b093a0a8469a8ec71a7a3ad43f88d491d762ac405a801b1d7a353427e854917fe30346078c11166a2c9c5948b991a262dec6448e0f191636ec5a682730f361d8c7714ebd8c5e05fc69e8eb515d63bd275dc4491d79)) (q (ReplayFast.packedGroup 6 0x34bc1f0842d04e6006c04480a317fe34fc05882a31a6a3ad46a68c27049e068453482691326350c50e8e9d02aa275c2dd853f075a0a1c69d8809102a203c4bd86f10d22317c2fa8b110c6633642af89a4984f09cc00d854515a207ec4318c8f166a2e640f6843107c23bac407853f050d0a8e5ff80b1014634fc0448d4503f6351c35787cd10c6324c5948c3719222c9c6898c491a9207dc0f483e1085a006c0a8829d1a66093c0d08a6914ca264c50e8e9d03ca09a40cb8d7c84d32994534826907a60a8c51888d3118e26944408c2719b135f60588d491a8635f46a689d7109216ec344868f01aa2a8414c4d7d945a28ac51483d317aa2f645888b1919b230fc4d2860f112218ca48bcd3d0126111469b84491a9234bc2168d45122e35046be8ef99dfe1aa4773c0a31a7d245e36b8d9d1322025448f89171ca622ec45b8329143a0ffc1774d7d9a7a024c6978d451a962b440fd81ed07c209cc00d87cd10c6323c59a8b991afa34d475a8d4d1dce1b346a18819050a0a1c0a387fd0166364e0038d9317b53b9e4c88ee71af6350c40c82869d430e5c69d4d7d9a8a34f46a58ad1012607ec3e6886319262ca461b8c91164e344c2228d371a5e11246a481f708620f84216801b1afa0cbc1988d9d0dba1b3469f8d43053a34cc12781a101c603dc1348d3907a60b6c16f847507b6109c5118a1d0e2626ea6becd4515a207ec3e6886319222c9c68984491a9210b414e81971a66264412780f711ee34e453489191326222445b8a1c997b2434157c3031111079621481e48547176c2ec85930b1e29945198de684d32f545ed8b11163a336458d80070b26174c2af89a514d1024e6978d451a7a036c13480931db234bc6988d45077e34dc04f83e11afa0a8c69a82af1a66094429f8cbc9afb34c404f842d055e34cc07b8d39065e0cc416f8d5f1222222265ec01b15b21c946478b35173234bc13980db07720eb465e8d3b1afa0662553caa71a9936a658f8c8d1949024e6a38269012636a2536cea11a99024e6a38d2f14da024a6bdc4fd09f235ea77bc3b11c4d3b865cf8ecd99a6316273cc7090ba50a8e1518d3096db29b469942699a5e351469e80db1a9609a476c8d451b76093c1288ad11a6234bc1f082730036036c1df853f07720eb469b8d3b013e0a8c69a8d7d03321c946478c91166a2c9c5cc8d13197a2db4534870b140222340d88e19934a2dac6468ce0997b34bc139801b01b6350476386c11e2e350c40c828896db006c1f08ad104a21c9464a8b2d19a232445938d13191e2cd45cc824f04e6038c5348a65130e1c2c47681b116c62dac5888b21161e2db45ea8c5f197a33840038ee1081610cc1418287134a051c40d8e788e4b217c4318725101e1bfc78d4d7d825a05846a1881910be35f414442699a9634c4697842d1a7a351c6dd82690d263be469c80f70762350477b8d3684d3351c5688d311a5e10b44f38d351c32350436b8ef71df209a469b4e198a7e094469883e1085a09cc00d80e301ee34e477c86cd1a86206442f8c8f1a422e647668e189df325844c88d3b11ee24641d288891a6e22ec04f832e9def027c7854ee19e0e0f4a766c40b050d3a6e6498e8599f230da71bc27300361f243e687bd01f63c7c37847fd880e13bc1e9410187320e5c17f834507b502de69e80b702020f0c3fe49d9800e3c4460d485787a6183c5ec8ceb187d1ff66a387fd10ae34cc0758ee890af10b42248d490fe23c023fecd470ffa09040758ef710051ff66a28d4b15a211246a48d4708620edc1d581850a7e151469c8d3b1b46247c6a281fb0f72218c6488b271a26323c59a8d1f1a9610b43f881e907c2006c73687fd0f4a215c3628d4313b20f4c71b8bd493b3352c3dc8d4513b23a6c6d78d4c93b324d44b58d4d145a205c54a48578f163b9451241019a7a02dc76681011dea276442b4d7b9af634ea35fc6bf1a85215e42b8d3293b303ac0768e84889f27646a64101820203ac2278d389d67205c54b4b658bb6176438485930691113e1208ef5123e200a0d6c44f07a63acc5f841019df23bd41f0801b03562d8c5888b0f1a82037c003803d01de34e46a286b11cda317c5ea8b6d1a66352c5688d310f7210b4139819b035a352421983d316ca218c6478c9119262cd45938b291732344c61b810102fa060c6d1829b1a6a0a0c70c8f07009620643848d430ba63b4e3628d3e8203128c0804b658e961d9469f80a5042a0cbc14d842503cd06b66a28d410d620f840d58b65162a2fcc69983151a621ee44f8844f0816101c14d8d35026606b46be82829d9b02dc7498d3c9d0b3504493c9271a7139e643d895a9cef38fc6064e319d2e217a6d8cd411e1234e21a4cecd0361055e7888b628203120453240b7885a34f469781010482093c05b81e9089211140fd8d491a6e0d240ab82c68693351456c8ad11a8e352c48d8e3082af34f40ab83490fea1f8c7704a7787b6149c1c843498482350407b8d39123a351c3f887ff0dee1ea43d58348900f057417f830114ed0d263f883ad1a76201c3c580a306620cbc16d82df1abe0bfc44483db06921334290849a900f29e4512415784821ee46a280db1a96200c4038d470fe2200437b81571a7e1e2c35a8a2510c6264c7694aa587a62c945ef4a7783ca0a620abc6d301460cbc0cc815102be055c00785790bda) (ReplayFast.packedGroup 6 0x23e047809b001d1c965908b6a8e0b001c6148d0716251bfe48f8d408dbb2f7c3788b2518d103ee1db8e42816f024c05b80fa84732c74114cbdb07a506ae003814f1626341c5a840fb9df634f205bcd451a7a024c0bc80b7085a09cc00d819b01b603b406f80ef1a6634e411480fb03d2111469b81ab1de908c65568d4c83570cbc19882db05be08c40d582ca84630c1c3ed41ab9cbe0f6c118826a81f734e41f081ab16c62c4458780071dea34cc698829b1a6a04cc1f081ab16c62c445ea87fd18be0ef469b80fb047234d41f086ff0db903ee0998c8f166a2e641448283103201046a180fb1da6368a37fcd351a620f84216819b0e961bfc10a81c305062e6459a8c8f0e4a1eec78d87231ad108a60498d3d1dea024c0778d3901da34cc06f8179016e10b46a28d3d04e6006c0cd80db045207a4224844503f6352469b82cb1a8a24746a58ad10c4e35140bc87cd10c632445938d13075634ec4b087050dc6179c04e8091144a003c4c9822f04d61274534470592da05bc486891911121506181832906ca0e5217fcd9307a508a60328d3307c234c40d58b6316222c3c5ea8c5f000e0ef469b80a51a7e0a6c69a87fd026603ec114823995a224746a542298dba1c943dd8f1c81f7323c6498b3516522e6461b828905062054407804b0de23c7473c40939a8a34f406d8d2f0126111469b80fb045208e46a0891b1db2351a11cc42d1df108a611480fb1a7a024c69785411a8e08e448b429d8d82057c0cc426984d2185430987711b9d08e669e8d45016e34bc04980fb045215046a38ad9088a34dc2248d4903ee07ec0f681e9047234d44918d4307720a7412082c6853b34bc69c8ad907c210b400d819b01b634cc271826b075a34ec0b081990d8e34fc36e8c8f166a2e6417f84fd1a9a0cbc198897b06020a7217fc2731c3e0bfa36ec86310c21c143dd88151d7e06ca17fc273003603e45a38b4b16222c645878b6705fd055e003815703650bfe0d980070e0a1c2475e429d89d613f41cb8d4d01a6125c6f1800e8473351c216829d1a6603dc69c832f06620b7416d82df16da0eb469d830106060bfc36e800f11120f6c47f8387071a133411c849a96db054464446dd85fe040429083da8a83111469b81f703f607b41f0842d1a8a09cc00d891b1a82367436e86cd1a7e350c5b68d351032248c2a08287123a2e6469c8b3501ee30cc6478d591b65248e40c81fb03da0f84139801b124621840598c9b050a330e5988ba2846b001c5928b22845303ec69e8093088a34dc6978d45014634fc11a86b50d5208a211acd2f1a7a024c07d8cc31a8e08d448bcd410772249a11acd3d1a8a02dc697809301f6330c6a38ad9088a34dc5ff80b1089235240fd81ed07c209cc00d80db122e34d44918d4302aa08d412880f71d6a34e46a683ad1a7625ec1a38395072e0c8c6be8dea924720644308c8f166a2e6414382850ffa051c6c942359a662b646978bff016209cc00d819b01b60ee469c80f909c62d2c1358923163208cc11a80d316ce0dbc0d9891106460b6c37d870511120f6c37c8eb50b66277c461897592ea353253bcb151851245e56c84451a6e07dc0fd843107c210b400d80db053a34cc12881a101ee218c69c89171bfe350a48bcbff02a202c40518d3f01b60eb469d83471afe24d448b83d308ea29dc19489111246363253bc32305b629da76bc52707b537fe5ff81511bfe0eb469d897312f2248c4444ec787a622045ed8e37998a328a6ffc3ad1a760d1c6bfc397072a1484293832307b635f626f836e9987111469b80950892352421681971985356638287bb0c6206cc2e98b630b1e3a2a661c991123a24546ec88bb116e0ca450e89ad05dd2db648d8d41053a2db248bcc93165230dc6478b3518a62f6c5ee8b1d16422c6c63380071ab2164c335862b0ba503ee69e8d2f1a8a036c48b8d471db203ea30bc15f107e1a32134c6150c2618446e7877d0df103ee13489171a8e351469e8093088a34dc0fd844903d203ec30b8241058e34f46a58ad104a2218c6488b271a26093c697842d14d235244c98e9d143a0cbc1988427117e27bc1dc83ad1a7234ec16f815d0a5a37fc6eb83968c2f34f46a58ad103f60f8400d8d7d1a6a185c3e487bd03662d8c5b38b1116322f5462f8b4b0ffa1bc46618e368c2f2b440fd81ed10c6323c59a8b991a8234bc13980db0c2d35f6699829d1a5d330e40a8d7e8c2f14fc76340fb84d2245c6a38d451a7a352c04984451a6e11240fd843103d234bc05b83e1085a2ffc05880fb0482094412782c71a5e2ffc0a88d4515a2218c6488b271a26028c6a08d4901b629a44c98a25143a3a743c58711032e195430b80d707720eb469c8d3b124a222418188b7072903ee568801b01f62d1c5a58b1116322f545b383d30366128c3828ed6984f2cb461c4269922e351c6a28d3d1a962b4404984451a6e07ec21884491a5e1f34357886319222c9c6248d1304d235f46618c271a6935f66a483e1085a093c0d080f714d2299469c8993143a3a741978331084e22fc16d82df13de0f6c4448a7f08ea23ac1e98bd517b22c4458c8cd91a12269451f88910f3a18ca661c29d1a650a8e58e8cc284d3351469e8d4b15a2024c0fd89171a8e1abc3e6886319262ca461b8c91164e344c6248c8f166a2e642228d37089235240fb81ed0862)))) (q (q (q (ReplayFast.packedGroup 6 0x1a860ba81b51c3e1bd43798d730db221e415082670e4215ec78388531baa26422a0c5491c9e061a119cb3116c105d61198175036a009c0078055056e34bc7818d3b06d208fe4c48394836b1a8436a86d91c3e08fc698877b036a1c840168eb0847f3c0437a8233056e1a8436c81e9015a1bcc36485b902ea150419283271e4e397c1b7890d1232262c1a288891e560e646bb88c307b627ac0dc852d047e09aa72fc2330d421b640f482b7015a3c9c72f84dd0836262c0804f299866174a793c2b71d2234ba2a0c6a10db208cc15b81e9015a34bc4c5890d123222241d585411a751a8615b8d2f0d42368c780c2b91a791a860ba8f011b2634c47918d3f1e221a82791c09d0122003a350c233056e34bc5818d3d13122bac57e8f231e0205d470f86f30b7e1a8479485b91e5a0154007802d00523c9a796c329121a2464795888913d6230a2dcc0570b713cae1ea83d9083604041ac4f29921a2464444836f1cbe0eac1838f25872a34ea350c1751e023c8c4c4891f1a82350c1198e1f00ca00ac191800f007a2bf46a4876b056e34bc35085bf160634f457b8d4b1562189c7588f27033606e41d582051a762dec1ca839916520d142758b5b18220f6c2a484050a4e12bc2518d3507a604ec5ed8187163a03a458d8f249e4f21dc3904f2581be001a791c23302ea1bd4783886d13121f6e346891f0fb53c8621684491cf93c465818afd1a7a11246a449018d121a3c48086229e0f264448c895e9e030adc69b8d2f057238da3edc90d0c45098637a8d730ef602b2119c2a11c3e05d4028800f005a00a439082b710ee05c443a896082eb0adc0848233056634c4058800d0016387c37d86f500ca34bc05480a704c235cc36c812d01a2247c6a082b9054234f43ed826b0e4215ec2ef817512be264443686869d870a2c14481c51cf5392672480069c1f33ac58b417589c6352c2658e5f093a34d40968d2f1a8605d434d8ec31ba625846a48aeb0892353427e8f110a92383c6068c0f1822304c59a8b2716522cb45cc8d1f1a262dec5ae828b0512061c0e2827301d2001c1028b1b163a31943788a2b1e1e27d454947db854234d415c8d3d0db21bd46b982410df6066c38e85e90b1a243448e89191a9622246e388a30b522ac457e8aeb1a8635246a6869b1e22112427e839b095e128c3ed8b3516ae2ddc0c381fd01d2071c0e282fe8fb72e64629828b051219b40e385f71ce10e6e224869b0a92383c6068c0f18262cd45938b2d18a6344c5ae866d030e36343168265932a29a2130c00b001a02a413083471a7634bc15c8f0084c31b6437a8d730466042406c82610aea15ec2ef890d0c4222244b2899110da354a130c91f0bd2097e48689190c4216a444442338212003400580d304660adc12f8e5f07b60acc05382db06dd097e06a891f019a0adc69780d30dea098412f8d730db2109c211890d1232222445e88b70d160e6c7838f031a75097e08480cd056e0354069800d0016387c37a82611ae61b6412f82b3014e3c8439085e904ca16a41b782df0fb53c862bd85df12be1a2a130c00d00160acc054425f81a60424006800b1c3e3c1c12f8721056e0acc13080a9014e15ec2ef836f064624344c488c311113c1e70f8f0704be1c82783c22f001a002c37a86f31e0e21e415b82b310a602a42bd8d850fb53c1e00586d91d6324642c34e1f8566387a721c949129e220248dcb1d1235387e721871f0e261c6c37a8e1f15fa26bc7908e5f09963ac415b8f07015a17a46e3c991121a371a783cd7713223c1c5114eb195fa1b6436f80ad1aee288c2138eb09e4309ac15b82a11e4608fc005800d01521b647904f23857234f415b8d2f04d6124c24b8f210db202b41b7832313160e4c7484f21857234f415b8d2f15fa368a783c90d116e2222057c0570bd102b605780090159387e721871f0dea3c1c1fd8e1e9e3f076c78ec6f116de3c5e6838c609b5322046d480069e0f09ac78380d306de0ffc70f4e77957e152473b8eea9e2320a41508d349e1f1f045158a629e17207441186f09e1304ec4148ed29e0f09ac150823f07ae387a781cb031e030eac69e4e798ed6235c2ed4e438566009c084800f00ae0454389871b1cf2390a77fc3ff05d939e673c80270212003c02a836d065139e615980270212003c02b805100aa0454389871b1cf2390a5dacb210ba62c7c2b08006964b2c945da4ef987a6076c77acbd71a0e2dba775ca95152e28a45158ed9938226fc6bf4ed38d5a061c5ab8b3518a619cc33885911d7b163c6c64e79857239e408a8d2f07ee3af46bb8e1e9d7b34f47488eb5868a0e4273cc3f7083611cc4d78a130542243444488c312ce258c29b4e43815e1b642f44e37877a34f270fc91d123226da6ffcc2719f533ce6298d2119e5378e51587c10f450bf617e83d3175e341c5eb4d9d804e003a6c9c08d0132003a6c6c5f70bf235fe37888811c6e31926becafd143535a62ad86291ab33b943904c8990762aaa62fcaab1a9922ae45988ab0bb12f7e69a82ad1a792d9e5938c490c712d2e26284d107b52c662fb85fb1bce18f2556c63d1b7e2d62491c7e11482278c444491b9946220248bcca1110123fe4f788b713211ff62f985e91436015c45e85bc8feb20e46a147e38b1e19ca22fc45f07b502de3fa87e30df1026e40d84fd0511024e0498185016d) (ReplayFast.packedGroup 6 0x220c44388c11aa61a2c41c80cb0a660f5c24482ed06dd027e0ba8d330a422c0c69e81b51a861b2404f8d2f04be34c40528d93011a0eac69d816712da0d1c37986ff0b0e0e5430e8919055d1bfe2dd88c112ca0e522c3c68b12da3a4212fc25f0dfd0b0e3e2821d04b5097e29081751a662c0c69e81b51a86027c69785871a7e3c8c12f81671d21097e581862703d2097c13682c284bf1b2437a8d3510722624347825f0d19161e0ba8d330a422c0c69e81b51a86027c6978f1103d21b2457b8d4b096a2bac6a68ab10dea16fc36c8f031a7625b43bd854909fa34d40b785868ef705d46998521160634f40da8d4300ca027c69780ed15fa35243568f031a7625b40f485bf0db21dac57b8d4b0fb23c4436484b50dea303c6088c13164e2ca45968b8f16f62d7412d8203030e04b41378d350b0f20e43ed409f960634f457b8d4b096a2bac6a68afd1a922ac4032809f17fe028c69880b1123e34fc7888d410ed61f641558d3509fa15246078c11164e2ca46898b7b040a080c0cf819d038e07140038b1b163a2f6c6d783d2836b247c6a081b50d361a547738d2e836b14843bd8d311e2205d46998af71a96247c6a087d9160634f425a8aeb1a9a2bf46a48ab10df601942c38d3f0ed62c8469d8919036932f65408a0a9643255427d854918222ca461b8f3d162315246078b271a26299453489951cee208c6bd41b59d5e06d46978bff02a60d1c65e8394836b3abc2908afd1a921dec69885871a7e1dac37986570b723c440ba8d3315ee352c48f8d410fb22c0c69e84b515d601940bc80ed162202a402a8051036a0e62588c5871d5e148457e86f30cae16e4575802b121a222418188c30652107c4f541b59d5e2ac42758549181e30446098b2716522cb45c78b7b16ba096c101818704de34d448681b511111b660058f388b0f161c290877b1a62247c6a0865702ea34cc57b8d4b160634f425a8aeb1a9a2bf46a48ab10df61bd437980651ae61b6405180911e4634bc2f483ab0b1a16f44608d3b114622e41a3839b872a0e4c096816309d634d4414839a8b0f14843bd8d311e22247c18a81751a662bdc6a58b031a7a2bac6a68afd1a922ac41ad89810df61bcc032802d0b0e028c791857b0bbe34bc1d58d3b068e3abc48688890606230c1c9842313d5161e2ad8d410fb212d469f85870ed61a544458eb1186a30dc61c8b2716522cb45c78c4918222df42a4820509e213dc27e84fb033e0f4c5ea8bdb17ba2c4458e8b211792328c63383c71c863c2c0768ed30c6a096c09885f714453ac634a876b0fb23cf42e9858f1b1a35ec7584f3581e6038c0034eb18c662994737cc4d19a634626bdca29145635fa6acca011406176a511c3d31cde08b23bdc0650a422ac45818d3d02ea34cc57b8d4b096a027c697891f1a82029469f869501da02643bd87d91d62288c0c38b59164e2e3c689825d03363562511c09f1a5e04ec1538d348a430adc6a1891f1a82288c3bd8d310dea1dbc6a481751a66019432b8d7b1a5e1b7c4c8891d1232352c16082ab1a7a112425a85209af71bd40ba8d331af63cd46a08d3f14461dec698876f1a921bec43a8f3697bf2b2c5ef4f378d5a03b403289911e0e24d46a18961121a247448c8d3b1112352c6ea813d11461f646a681871e4e2d647698b27104631246c686388a4f13ec54a41b5825a04f469d830311860e641ca85271e7e06d2511cf370daa35040ba8d330dbe34bc07686f30dea35ec79a86c90b72350c3498d3f062a1bec032890d123a24644c588891a96228c3ec837f1a6a0ab469e8a23164e2d640c383ab025a34ec18188c307320e5429381b50a5a3cfe1b289eb08ca0ca2511c91d1a9612d43ec8919121a22245c78c491a26097431c863d033635a45118acb15720c946a48d4d13ae230a1bfc13b030e2d5c5ac8b35164e2ccc5cc8c490c7218f42fd85f90abe15844408d8d193e3294412858f162a2c847698baf163e001c0e9804f0516103c1bf82f689cb13946a64f3d8b22232c2ec49af88d626ba79dc55f0c793cde43c8f071e6e264279cc00d01513cde37a86f31232375442982ad055634f46d18d2e9e6b01946b986d9014626447838d2f12c2350c48f890d123a246469d8d411a96222409e80ed0d361f6472781870ab62ab2799c6f118ca33140e28b1b000d1f7633987dd0bb13cc634a85910b1e3a4c6c68b6718a93cbe10e82191bcd3cb66198c35166a2c9c5cc8c49051618e40e48d8c9e4f157c73c863d1d7b36fc61a4e938d2a19c475e86729c6f29f46a54d7b9a6e35ec6978e930db238da511c90d123a24644448d4b096a1f6431c863d1ad22ae45658a231a993c0602881729d273a4c4c84e37815a0afc71b4a239a92275c5114e939af6098415b86f50de63a4c69e82bf055a02b436c887910a63b5e48c8dd49d2735ec72fce931a5d393e45c85e89c3f032c00749af935e2892709c3991a7535ee69b82bd1a620b0469e844505561b7c15b81751a66019448f891d123235046a584b50a422642350cb0f000d148669a8d430df61bd437989351af637546a6885310522ae443c85490ede35cc6088d491a7e2ca473b8695186e157c73c44678b52384a15bc6c91e0d099e69d81b58a423b5a0bac1b504ce0adc69784671c3e05d439082b910ea368c69e44678d4206d409080271d61116e22d846707b5)) (q (ReplayFast.packedGroup 6 0x351c69f86d11a811b566a08d470daa351236bcd471a5e1b5c6a0476f9a921dbc6a246538ca635023fdc7fb1a65191e3238d408c9f193c6a047eb9a8a1fac6a547f99a961fe469947f39a66352c3f98d448fbf35043ef8d448fef35043fb8d328fd335043f48d4494eb29d46a547ef9a8235143f78d4a8fff090431388550ffd200642a8a55048220023f3cd4b0fce34ca3f2cd410fca34ca401ca5504822154313880290e721cc6a248439a9a210c6a148319a8620c46a248339a9a20cc6a248479a9a211c69a482d9a9a20b46a2486b90d63512432c8651a8921a64348d4490972154136865710951fc632b885514fe09b43f8484d90aa29fc136884c907f34d441f8d42908b34d44228d429093350c6a688491a6921066a688411a692a6e54d8d4c852f0a5c69a4295852a34d2436c86d1a8920ee6a28d4d107634d23facd450fea34d241acd35106a3512417cd35105e351243cc8791a89201652a82410c4e2012585ca5510aa14ec4c08a7f16152c1e52a89f10a7629fc4c08b069613295453f853b10aa27c458442ad9a7a34d41568d4495d335246a68ae91a792c0669e8d4916023512052cd2f014a351275ac68b10d61a426e6cb1f18ce001c0ce81ff039209bc6e6497392e625e44444eb1877a0ec408acd2f022a34e2512cadd135a2892755ca6914ca2664748ca2d07a539de3b4844910c6397e5068e4f992633de67c8cf68ff7352c3fd8d4095570a7c15c8d351a8a2aa640d886094fb2aa45558a7d13ae26a447b88888f0b1e146984e49948225bc5554e438f061e1c69f807f1a613836230845507b5365e55989c11b3a283c37e8ed90de215ac6cb4da3938226fc6cfc5a3163b1bc478b8c28962b26544bf83d310462f5c5ed8b15163a2ebc65188810b361cd433988b5008a04f417a4d9d932e265476c4c65932e06843b18b5e978f09640fe8b99971e34545bc4b5f840a3bc450746898c2a1a22598cb31178d244e4898d38966b13f4596c13b10520a2a594c5a70d112c9e64c8b5e9643096c12c80e701ba2c460cf82fe943725fc5048a0708861d8c36e49b794ca29a44d7ca2d145625fe4cb89990db925860628d9c923f1fa46cf491d84b6095c25d81a10dbb1b741e948ff8ed22182428c91d123e352c6a0884f8f9a2adc42f4839868a143c1c9417f991e324c59a8b2917322dec142817f03fd1ff602880cf001d0cbe032832e80570cbc194802b05dd1fc642786f710a10e66443830b07260e6406783568fdb1d04461445f88a6117a3f0c0270245161e3f88d488a430b6c201409f9a322cb4626863c812f025c438809e88cf34ec7068d4c85833ad469d409f8b0e0e6c04f42af96622e0204fc587013e2642155c4551695027e6a6809f0b0e119c69780970e1e1c647838961121a25fc45b8a1b1a920aac052c2c11a79027e15785211a62119c69780a51a7e025c3f68d330fd2350437987e11a961c3c38c86fb0ffa353404f8d4915fa116447f8d7c855f0abc3fecaeb07350abe04b87190e1e0abc6a484671a5e148469880a51a7e1fb469987e91a821bcc3f08d4b0df6027c6a642af95fa289204fc2af1a861ee404f876b15661a54032898912c234ec1608d3d096a3c8459047db8436086417f477b83923cca155c6f3012e1f846a58d370a4234c422287ed1a6612d42338d2f014a34fc3dc86fb00ca238c3b5877b055634d23bdcab909fa15246078c11164e2ca46898b7b19ee09941ca8a0d137e098237fcc650de1161e43980968a43119c15ec2bd1a5d0dbe1b7891907e60bb2233c0a5012e1fb43f4870f0e321bec2338b03057e05e469f8d331a8234c40568f371a9211ac5124467812e34f44398da287373b5c4c84397935e3522057cab31dd5029604b87170e1e02bc0524175877a0eac69b8d3b02ce3c8a052c0970e1e1c5c05281751a85097e511822d034e39220bac4670bd1029604b86f30e2e1c3c32b825f02ea34bc04b87e91a821fb469986f30fc2352c38b870f15622c0c57e8aeb1a7a35246a683ab1a760ef469b8f23068e0292181ceab1a61029603284b5075634ec32b86fb0de60ef469b80a51a6217a42c685bd114622e4181839a82eb025c051808b014234dc69882af1a860e5c5818f1102e90e5e15786f30e1e1c5c6a187190ffa3524160844b02eb05d469e42af90e63c1a0bac7ed1a661bcc3f08d4b096a1c5c38787190df6195c1578d4d02ea352457e87fc855f2bac12fc9911c9e16f42f4417595960aac69a87b902ea20a427e8e7710f62c420bac935013f21cc4c840978df601940ba8d330a422ac45818afd15ee2bac69e8d491a96353425a809f1a6e111c04b8d4304be0aac15e8d351a6220a427e8549181e30445938b291a262dec1ca82af123e35043ec8264855f34dc22384b51cee390c6518b1d18ca1bc43e282ae872b07243ab8202855f15246078b271a2639dc4a782619af6299212fc521160634f404f8e5e836b034400740978a422c0c69e8afd013e34dc57b81b5012e0144007802d0056009c0148919121a098439089b707f6097c1b742619a6e09840b08ec884bf0f5c1ac816104bd025e48f81b50a422c0c69e809f1a6e025c12fc3bd1a5d025e36486f50de621b44808057001e025c2dd89650fb506d62908b031a7a027c69b8aeb0dea247c764800d00161b244b68167068e0e5c1ca84210622) (ReplayFast.packedGroup 6 0x34d243ac8751a89082e1058d308327064c6974189831234ba107c20f1a610ace6998d310566351215ecd45057a34c2723ce471a8906460c88d2e832b0654697487190e235120cbc1971a5d2a6654c8d4c90cf219c6a249899312351a4c7c98f1a8d26364c68d469bfb351c72c8d4c95cf35246a28ae71a992bce6a48d4b15e63512570cd4d1a8a2b846a54aff9a92351c57f8d3c95fb351c6a48afd1a892bc66a38d4915e2352a56ecd4d1a922b746a54af59a92352c57a8d3c95c734f46a68ae31a952b7e6a38d4d15be352a50bca171a912be66a38d4b15f234f2576cd471a9a2bb469e4aeb9a8e35345758d4495ef351c6a28af71a9521de43b8d4495f734f46a58afb1a89155e2ab8d3c8aab155469e4b039a7a35145818d4695df34f46a28aef1a9926e64f889b8961b27c452a89810a76215458642ef86b60bba095c35b048205e4313812a8247090431381790245378669d8de11a5d049e120835b0c4e05e409342c98482215413681790a760b22165c1e910aa14ec0bc826d05950b16120885503d209b40bc82c4859b090442a817903d214ec166497d8cae260453f897c93df29fc4f745bb8b7e16ea2dec6570b7937666a38dd91a95375e6a68dd71a7524ce1ad8a551302189c499492994aa26043138928926329541ad8627126124ae52a835b130224aa4ddca5513751a2e3458d4287270e4c69d4dcf9a7e373c6a04d538c4e354c6a1492d86b6189c4c0892c94a329545284a4d94aa29fc52646258cae1892527ca5514fe293a529ca7f14a524be52a862706b626044974aaf955e35326fccd491a9a37f46a24ded9a9a34ec6a18df91a8908f6120826d047908ee136824104750b1e42a824103d214ec13682c692bb352c6a68ded1a7509ae1358d3286a70d4c69d435786b60d5a1a6c34d1a710e264ae8d3886e30e2469d434f869e34e21a3cd39068e34ea1a8c3511a750d2e1a58d3886ab0dc41ad835486b30dc41ac438f871e34ea1c6c38d1a750e161c28d3a870f0e1c69d4383870634ea190c3211a6d0c8e1918d36864b0c9469b43019a760c0469b4311862a0c42186c30d1a75358669b8d611a710c261848d3686270dc4189430b861634ea183c3071a6d0c161828d368a730dc41368a7f0a710c3e1b88315061d27b64f889ec83cf09b40f341e383d209b40f141bd83d209040de44e7848229541ad84e69bd735346f58d3a84c7295429d824106b6098a239c9f103d214ec23944cd9a96133469c44c59a72131469e43459a760d1469c44c99a96132469e4df59a9a352c6fa8d3a9497292c6a64237846e34ca28ccd3d0a323532291cd4d0a4634ea299c53b14fe09b429945139a7a144c6a6438b871634ea287cd3b0a1e34f228acd3d0a2a34ea29ac37104da29fc29d853485270a4c69a428f851e34d22a8c5511a79153e2a78d3c8a9b153469e454b8a9634f229bc37104da29fc29d85368a630dc429d8a7f0a6114be1b8853b04da14ba296cd4d1a6a14b469d45259a9a149469a451f9a7a34d428f8d4c9b8b34f46e28d4c8a3734f469a851b1a75145e69e85171a69144669e85111a691a1e3438d429bbb34fc3138ddc8d1f1a3c6a146918d22350a702cd451a9a34bc69d8e051a8536b66d68d468b0b16146a045779a8215dc69f46518ca235026adcd411a86356c69f45818b0235022bacd410aea34fa2c1c5831a8115f62be8d3e8af335042bc8d3e8af715ec69f457f8afe34fa582ca5513e2215453f89811609377e6978ddf1a7537966978de51a75374e6a38dd31a750cc61988d36943f287c6a44215842a34c2764cefd1a6d28865108d48943b28746a445ef8bde34fa6bccd491af2352a2f6c5ed1a7d17ce2f98d3e8be317c469f4dfb9a9234fc6978dfb1a8917a62f48d3e932326446a34df79bee352a2acc5591a7902ae0f485bf062a02aa370c8550cae189c4c085bf0dc11b9e42a81790cae26042df86e68dc721540bc86270b7e195c37146e990aa26042df862702f21ba22efc5df1a7d024669f80911a6d028e69f8d2f014634da0c7c18f1a5d0c9e1938d368423084469840a19a7e34bc0508d309c6738cc697409d9a7e027469b40999a6e0264698418d831a34ba181c3031a7d025669b80951a5d022669780891a6d029e18a81e902f2029a056c31503d205e42df80ac815305e40f485bf01510bb618a82ec85d70c541ad82ea8c8319046a046458c8a350230ec61d1a85188e31386228c87190c6a0461b8c36350a324c6491a81188632b86270c4118566a086151a8518fe31f8d4083c307a413681e082530d6c1208627025104961ad862702f204920b9c65702f209b40b9417186e209b40bc817085330a6469a468d8d1a350a2c5c6270b15070612081c0837f07a40df41bb848207a40dd45898b7e16223b8cd3f0ee23522493cd41124e352a1b3c3671a71135e69e8d3909ae34ca26ecd3309ba34e2271cd331a72138c6a544d99a9634f426c8d38823734e408d8d32822b045469941199a8234bc08c8d38823f34e408f8d40822334bc0888d3890a7195c53f826d10a505de1b8865704da05da0ccc1991a5d192e3258d40823b350408e8d328d83350469786c11a851af66a08d450d7a350a326c64d1a8104366a0810d1a71041e6a081071a5d044e6a081131a5d35be6b78d468da734fc69786d31a8136ae6d58d468da3))) (q (q (ReplayFast.packedGroup 6 0x34c46c98d36923f350448f8d449247352c6a289231a9909b60bc826d0cae3c0252acd491a723bb469b462f9a9a295469e862f1a89040669c8d3b020234da29dcd2f17fe34da043cd2f010e34c2049c8550a76024a14ecd431a6a350414e8d2e8c2f34bc69a86171a8509a66a48d411a7e09a46a141e583d207926decd431a5e36f469d48079a5e34ec69a8d3703d2201a05bcd41016e352a5b6cd2f16da34d2729cd471ca63502672cd471a9a33946a545439a72150c69b4e9d9a7a353474f8d489c1335047048d3e9cdb34f47548d4c9cd734cc7358d3c9b4b35346d28d3a9707351c5c18d3895cb351c69b8d4b15ca34ba28ecd470a3a3532643cc871a65386e74e8d489c1735346a38e0b1a7d381e7038d4c88e30c540f4853b08e1089e42a822693c3351c69d89e11a9937ce42a862714aa39b2233c4671a8d376e6a38ddb1a7125d64ba8d4292f3350c4bc8d3a92ef35344bb8d3a92c7351c4b18d4c92cf351c4b38d3a92df350c4b78d4c92e334ec4b88d4c949329246a64a47948e353254fca9f1a9929066a58a411a9906e60dc8d32836f06dc69949dd93ba35224f1c9e31a992a865508d4c953b2a746a649e593ca35324efc9df1a91275e6a689d71a9128465088d489427284c6a449b1936235224dac9b51a9526a66a489a91a9529be5378d4a87230e4469d49db9a92276c6a641dd83ba34d24d6cd49135a352a4d9c9b31a91134e69e84d31a65081e1038d3088af34dc22b8d308413082469846858d0a350a2d6c5ad1a7d16a669f85a91a8516ce2d98d42889f113c6a44df19a9a352c6a48d451be634ea521cd4d1486352a4bdcd431a7625ec6a64aa395463532522cd4d148a352a295cd4d0a5634d2294cd4d0a5234ea50aca151a91114e69e84531a6111a66988d3d08d234da22ccd4908b234da232cd4908ca34da231cd3108c634da237cd491a6e11bc69844619a92118469e44559a92115469e446d9a9234c42368d3c89bf352c26f8d3889a334e42688d3c89ab352c26a8d3c9bdf34cc6f88d4a89b7352c69984db1a79132e69984cb1a71133e6a584cf1a65131e69984c71a79154e2a98d3c9ad734fc6b58d468f1334fc6a487891a610ba61748d3885bf34e416f8d3685cb0b9469b42e785ce34e2171c2e31a6d0d861b08d388bd717ac69f4d8b9a9637bc6a44329865234da195c32b1a6d0b6e69b82db1a710b7669c82dd1a6d0b861708d3688bb34dc22e8d3c88a334f42288d369b0f34dc6c58d3c9aef35246bb8d369b0b34c470d8d2e88d7352469b846b1a7929fe6a38d851a9927c66a38d4d1b0e352a2d7c5af1a7d16c62d88d3e8b6f16dc6a1408b9a7e022c697408d9a62023469b422f9a6608bc69a467b8cf6350a341c6831a85054e69d81531a5d056669d81591a5d056e6a1815b1a5d05566a181551a5d05b66a1816d1a75059e69d81671a85054669781511a69058e69d81631a6905a669d81691a6905ae6a1816b1a690a361468d3482cb34d40b28d4285230a4469a415d9a6a34ec0ae8d2e935735244d58d4a8eff34fc3bf8d308f0335243c08d3093d727c453f89ea906f35146a688371a85169e6a185a71a7d186630c8d428c27350c3098d408cf319e46a1467d8cfa350a33fc67f1a851a063408d429aab350c6aa8d3e8b5734fc2d58d428b6b16d46a141619a8634ec0b08d2e92cb350c4b28d469cc339846a6496d9a86351c4b68d3a82df350c69d816f1a69057e6a18d2f02be34d24b5cd4d1a7625ac6a346119a8218446a1483d9a9a20f46a1482b9a8620ac6a246558caa3502106c20d1a611e1669f87851a89084e1098d308bc3178469f47739a621dcc69f47759a621dd46a4476d9a8a1db469f4d739a7e35cc6a245e78bce34fa2f2c5e51a7d1e1e6a48d450f0e34c23becd490efa34fa3bccd450ef235222eec5dd1a7d1dde6a287771a7d1e0e69f8d450f0635223c5c85503d216fc3c5478f90aa16fc4f881e90f1d1e360f4885513e21e3250cca191a9124866a089211a95249669c89251a81244e4898d409b93372469f4a7994f2352a538ca711a9529ee53d8d4a94e729cc6a54a6b94d6352a488cd391222352a6c7cd8f1a6d0d961b28d3886d70dac69c490b9a8e242c6a049099a8e24246a549159a8e24546a5498b9316351a48ccd47123234e2486cd47121a34e2090cd331a82048469c41179a66350408b8d2e8317062c697436986d234e21b1c3631a710db61b68d38821334e40848d32820b34e40828d2e821f34cc0878d2e820734cc0818d2e821735040858d329ceb351c7748d4a8ceb19d46a146c79a7e34bc3638d428d8735146a186c31a7d178e2f18d3e8cef19dc6a146bb9a8234fc35d8d429b67351c6d98d2e8d9f35046a286cf1a7d1b6e6a28d3f0db634ba72ccd451dbe351a6cccd991a5d1b166a38d3f0d8a350a35fcd470d7e3502364cd471a8a1b246a146df9a8e351436f8d2e8d9735146a186cb1a5d26066a38e751a5d1b366a38d2f0d9a350a372c85502f2189c32b89810dc90a7e69e8d35053e34ca154cd351a5e0aa469e42a59a7a34d41528d30854f34d469882a71a89279e4f38d34854334d469982a11a890a6e6998d35053634c2437c86f1a890ae66998d3d05723512158cd331a620ac469e42b59a6634bc15a8d3c857734bc69882bb1a790afe6988d3d057e35126b8cd451ae2) (ReplayFast.packedGroup 6 0x96c31a85490bf61e7c76f4f699ece3da46fe83b107353dae6e489909ed312d43e88ad1088a2db43b483b1020a003c7b48c9b1832305c2a483a509d625ac1b48ea09ed3218c42e86a90d2e20242d58f629ecf0ec408c4f659bfa3d766b78d7d13210bae6b8819505520bac241cab1158a2b6456889f085d70aa41758c9b1832305c24184b513b914c62f685f10e22162a175c3d7032635c44f382eb1ec22db40ca8f6510c6217440485310d5e1a8c35a8107001e16ac7ae453183260aa40ca8d7107ae279c1758f611eca218c42e8f0710122db44ee84b50906303c68a8b8f0a620c04007810701961a5c4b6868c9ecb064c6b889e705d6065415487cf0232041c258800f0906303c68a8b8f0a620c047834f618ed23d7a298cb6d01b60f541eb8f07075a27743e8825b042e3d7c3b4886310ba20247b0806100be0a642988f630d2e0e7c08c4f639cc21a3a7b0c00f0626041c065869711823aea7afcd7706613d7675d8e438c8a17b2241c2eb13ce35c40c9819505522db424189dd0fa2036c1ee8f07066210b423285490ed213ac721839f0602003c058810701923a844b6896b0d2e218c6488d15171e344c76f8f5394562992721c4eb16da036c0828e430232003c1bd837909e613ec276803d00c2017c1e98bdb198a2c6c7a986971cc23d66424868e9ea7218c6488c951a2a334c5c78c5904ba096c0ce8217000e0a6405f88090ce22122241c3b9075a0fce0828e4285d7279c6b88193032a0aa47aa82eb05b60ee41548195032635c44f38f5505d60b8c16d84b50fa22b441ff83f316da036c1ee8f531eb23c1c4318c911a2a2e3c12d8c9b1832305c6248bc3059e3b247ae839f060235740078e53016218e41af879f1dbe120c2a4843114453d764318c911a2a2f0c6be8dfd1a8613ac1af839f06663a827acc195032635c44f382a91eaa0bac17182db07aa3c1c1cf8f589eb721243464f598fc22db46b881951eb20c046ae800f1ca6032c34b868a9eb32db46b8819500c223040078313020e032406587e10d2e3a8414b868c9ea70f543a587690ece3b247838a210be237f44608f529eaf032c34642eb896a1f4456883ff07e62db41ea8445077e0bac7ab8c151932325c431885d10120e941d8810505ce046400787e10d521a5c7734f578a920e941d884eb05ce0d8c3f08ea085d71d2c3b487671cfa28841758dfd0e8a22f44f74f5593ba0aa2175c5f10bda228438882eb0b1604627a9c74513dd3d462db88889e9f34545e14f4d95e226427a5c74b0eca17ca7a4c7871cf93d1e16d83289e8b16e44614a75935a0f5c6bb8a7514393d0e3b2876906053d066ae8f2a9e7f01541894f398ff23cde3f386f89e570fc41fc83289e470fdc1ff83289e4324543f04f1789d613ec27e815d1c253c464c888bb1bb13c2e0cd84029e031bdc39b8d52821f040c087800e8a4f25542934d459aba3762572c3d7135a2bc46bb8a1d1e0e22fc6ec4a7593ae37624eec3d507ae3504780839f076e0ee46d58dd9122a35744b38f031e0e028c29d8d8502a63c9470980d309d629d42588d4513221a4c36f87cf15ca350c4d68d77143a27744eb4d4388922b5c6a14d4595622bc457b84490eca351253acdef020609ac0cb8a7513213c1e19583f31c4d3c0e1fa83fd06513c066a084df1bee39d448882db11120f0c1d68d5d1dfe14ec1954eff868e04147004efd868e3c9277cc3bd13023bd61d28b829ddb1b641984ee99012205c4b68ee78b561a3a76fc53d09e213dc511825a9daf2afc4df8a969d6b163c3354eb19922325468a8cd3189233447574d3b8c7a157469d4eaf930e23bc31c4ea997263a7e6698c4c9c933a5c0c34e43822214ec70ac00f06020caa706c8cb1419375607b8c8a9b8f001c4408d4d80de3cf26a5c4f109ee13f477c4d499a0e2f5c1e94d4783b23bd41e94d458f9e1aa46a1ce150a9134f617183309a7718f431c855f1b1927761eb8d411aee34ec69e83b7077223e46ec87e114a635746bc89dd13221bd471389810dbe1e2c6c24d41877e34fe1d88e749a7b0f5c69d83b707720ec46ec87e11aba35e44ee89911c4e0ca44c086df1b0a0fe43c5870f1c6d34ee73a8911077e34e64448d3785b634ce6ae83289a631dc43be86f883771e243be80a3013a06ec1d085208803100438f81be97bf351475a8d4292e7350c4b98d3a96533ac46994a259a92352c5128d4c955734cc5558d3c94fb35246a68a7d1a95257e6a18d4b1c923532480cd491c86351242acd491c1a34f2344cd410d12350a18ac3151dfd0aae69e8d390556352204bcd471a72025c6a2417f90aa05fa3f0cd471d5e34ea22dcd3108b635221cbcd37072e34f236ccd3f1e4634da313cd43165234fa0bacd3f02ea350a120cd4312be351a0bcc24102f2189c3f0465797be35122dfcd430c4e24022dcc6570b7e16e20f4c1e902f216fc36c4d7d9a9a37546a34d359a8a351c6be8d4884cf099c69a45219a6e148469c48399a7634f441c8d3885830b0469c423f9a8e08fc69d4b4b9a7a2d2c69c4d939a8e371c69c432f865e34da697cd471a723c1c6a142b79a8e34e46a182b71a8921466a388511a710e6e6a68d47073634e2644cd391e5634da1cccd351a8a32246a6435b9a760d6c1cc436f9a8e34e418a836e811f34fc0478d3080570d6c0158d3688bf34c422f8d3c97ff)) (q (ReplayFast.packedGroup 6 0x29d47364e218a223ee25fec3d31c422ff27d3cfa715fe37645398a7b0ab213ac1548fad056929ee53d84c909aa28744ef83da9f5b36ac3e78e7501ee37644518a790d2626043668767010620646d98c911936345460c8b8f18922e8c5c08dad8c7218f469d85fb0bf2157c0e48881051632940a38c8d1b9929e66ec8dab122a3eb44c889350fc209044b188b71d1a052c34b88190fe2287442d8dad14d629e46488c9b1a62345460c8c49174618e414485f5042e1eda7ddc98101063eca79bca1d1d1a26ac3c545879c6e386c2c38f369f73145c1ed4fad8e961d9c73e8e8d135622f47d4c5e91f5a17c2539cdd9122a39d457f846b10aa15347db8fa914e53ede6be89d7148a2a9a7d4c46b1f4e2bfc216846b08da3ea47db8e75122a26044c8839d0fc13ede6d587cf1cea03dc6ec88a3122a020c1d982a910363ecc4c889350fc209047dac14b1b593ece3b386a91b661b346488c9b1a2a30646248b811a7607241014fb1829625546d647ff8e1e1e2c37b87fe9f5f09044c84fad805a162a6d6cdab0d2e376445187671b5a324464a8d1519a6312462c87e31a753eae40d850902720a227d4c46b014a3e9e1d98e7494e329c473a846b14e70ecc15a4a7194e229cc7d38a6b1bb224246d58e751c36287473e88b713be1d2c15c82b1053e206c15a8f4d0ab203bc35884951f52294c1ed885b0dea326c3c58c190bce1b145b08ae5027601f40c34fa98572125c15a4fa79bb224546be89d71f4e38dc55389ad1cd93e9e5358fa5948a3e8e42a8a1c9f4310b47134f9f8be217cc45c88a111113e766fe8a1c9f371c741354f959c4e109410a4f9180ca01fc22b8e269f0b39d43e68db09bbb1f343e88120892f02a43e6849707423e1224bc49701521f3c3e687b91bba3e441e083c3077637dc48888891aba3e641c8850f0a2a153c7ca4f9986ca0d147c747ad8f5a1a2a1b8c301068a0dc46c3832905b60b7c1ed820711113e463dc80a90f9a1f3c24b8ddd09c22be2314c6290ba537766ee8f9109c237747c88e75076624246ec8d5d12ce034c0648f249f2f0ffc44f82ee9f230f041e183bb09b604241a38e011bee244416d88891aba0e447c3c50f1f2137766ee83c107860eec26d8df7122222246ae864d1f0e0e4428785150a9a3e567a383da9f271a3c34587ad0c453e4628a83da9f0f0d141b88d870ab13dd636c832a9bbb377473a4f739b8a384a6eec3b3121237646ae896713733c94709849106ad125e05487cf0f9a1ee46ee83bb076e0ecc1d081259ee6136c57c8dd9122a35744b38f750ab20e4c6c3846b0932125c71b89b904d604944b0803106553dce26d80c51bb224546ae89671ee5377605487cd1bba3e161d78e74920b241424c83589bbb02a43e68ddd078239d26eec0a90f9a1f3c3dc8f85078624447c38f8b09c61ac47c882db05ba0b7c007888902ce058c0668d5d0dca2064135811d056222e40df8ddd0e3a1c540f485e89f233e2c2718e01068a0e147c7cd8706513e3601485209f17042408d800e9f0f1ac4004830100a205a402e816d10321b946fb8ddd023a20e47c34ddd926a363c6eb846b08d22b046ee88ff11ba3ba664b8ee9130d3e261a283631f0f361c1964f8581521f3473a4f8393821b724b0c05112c13e06015889f06513dfe06283909813302c6044f7d9b0e14542ac4315913e0c5278ecf1d03b13dee03f81869ef3326c06d8f7798322d840c347fd87261ff47094cd180a2003a103c8b71c4e014e029842a81531ee47b887bd0fa21f240858db10242249448986b907820f0c1d78acd1112135c6ae8f77126a25cc4bb8817015210b46c3846b08d211d428782c10ed204b447f829f193632546478c971832334c6908c9917462e046688c591a3e33f44c3867311a223747758507040e0804142819b042e09aa103c1c9038a25fc6d18a0a8153222445b89771aba135c6c7832905ba0b6c1b280a907b6143c16080510562003c066826b093606fc37a8a4c8153145421585590722014c103829103c22c1405486f30ee226ec5104f77911219366ae88391b0e134e194811d90720b6c1b283db0a2a0e4a085c3bb076e0ecc1d08e531ade242c4b38d5d098e3ddc326810b023a264400784d30056389c1eb805106ae3c92269c54f08ba384c17780510655131e26984c71b0e00aa7bbc0d31ee63dd41c9835707ae00ac14f855713221afc1368173065600241774f758a1e14546c383db1c4e0ca417086d917fe01440544f73819a033c13583930a9a3c0c01540d39c263c94287851506ae361c73583db01a60ca41fe826a9ee336ac7b7c3bb124d3da609d86709ecf1e242f84f5591760c42774cc9919a9305e23089ad15ea39f2175c2a905d60efc60b4de5928a379276fc5ab0be1305e15489e705d635c40c9819507ba3d547b38f6916da036c76f8c17001e0ec40824ead845a3ab466c4c17874a00f425a87d115a23ba46488c9b1a2a30645c78c491a26305c12e825b033a06847b74ee990c621743548ee89edf2b442228d670a9213dc1e98bd517b62f746818cc5191a306c6518b1b18ce29940038a2914562a1c05f86f110ba32546698c390c763db444085710b2a233c04186a90bb13db64488a689dbf12d43e88ad1088a036c3a587670be617c42ad83b1020a003c2d58697102e217c6488c9b1a2a30645c78c49182e) (ReplayFast.packedGroup 6 0x1ac33b8c5f1cca2adc42f8c911a2a2e3c6248d1304ba096c31e8a690e1208641f683489e57225c44d8e7d1d5b08441984c4d9f9a23e447e8ea1025a19dc0c38c5f1cca2d7455b8cd3192a217a5dcc3d907aa14547d3448b9f8e0fe47298d6f0766122a59ecd8116b1122e2368aff1aba00ac7138f23042239f21fcc37f1f8e2bfc1fc8fc909ce122c15444e78d261a5c7ea448b95fe3f1c1fc8fc906fe0ad40dd84bd0fa23f0c2458aff056a26444c086cd0ece36cc6488d15171e2f0c624825b0c72086c10c85f909ce020c76e88cf06363eea273c46b032e0f2619882cf06be0d0c1e48bb91a0e2f2a245c7d10fc225ac4b6888b156e206c42f8c911936345460c8b8f1892344c59e825d04b618e431e8a69033e06740d0821b043217e44d28cd919c2340c6468c9d161e2f546118881000e0f4c2b8859105e607140378147009d0fe61d981bb06fe31347ec88031f8e3f0c57f8fcd097a3f4475689910a3611ac2ac8f2b09ce1b8c0b78e131d423ae424588fd07b60d5c1fc81e91ebd139e69885e70662226c1fc893109ce23e447d88fd091a1edc14a8ea09e57146c23585591d1a39f444b83fb12623cac2738f1111f223f41ec86f31d4227bc7edc29518bd3f667e38aff1fa2146c7298d6f07663cae2358d5d0ab23cac0154ead8fa21f844b5896d111635bc55b881710be324468a8b8f1892344c12e825b0c722994534819f03421e7c05f8a2d1d5a26927e8cc4d058a0dfa7e7c6d10d7e1d9c03f88190276061c74b885a989b2bfc1bf8fcd189a0a7a7e6c6930d621a947e5ce5312ca2642626c3b3189936be601850a989b0dfc0dd8c4d0f9a3f2c7e18fc715fe11ac263855909d6143c28a8dc507b62adc40d83dd1f9a217c3628c91193604ec68a8c191892344c5d18b610c72061c6b585f700e63b0c2538dae9f9b1d9c03f88611922326c68a8c1918922e045b0863d030e15842ae8133025e001c5878d0316c62fc40d9820503fe102c22644c79cd63ae41fb84c6989b31347e5c37f1f863f1c0dd8aff13221f844b5896d1ade2adc40d813b0f9a217c64d8c1916c20ecc0c3846b00ca3b227e1cfc31f8e2bfc15a80f71f93394c36b8fc592ce26427e1cfc715fe03ac0778e5312ce2644626c64b02150dfe7e381bb15fe3f2472982b9055a03dc15f8aff1f8e0ae40dd8fcf08d63f341bf80a487ef226c194437f86fe019403f8e591d910dfe25e8fc91ca61f647eb813b07ee096c10c821b04ba06840ce819f030e2d645ab8d151a422f0c6248b330c7218f42fc8c4d132239642af837f1f8a16446758bbb1f960d7c16782d706522e941788d03161e3f0c0034c4d96b23454624863d0ab62d5c6908c530fc225ac44588291fa10fde5c78b931a2a334c5ac8c4d030e18f42ad83f69faf1b247eac96d13213f4e2ae863c978b30645e24fd1926a25b44c586731e6216343c185e89f9f0ecc0524fcd95fe3f1c0dd8fc91ca61a4c4c8896d0d3602927e5c7d904b6086c10c83429f93221c441896712621b544c84fc7866a0e840524fc599422c5c5ec8881000e0f4c17985911f8707140274835906a1be27e0c5f70bf63b8a480c7830be50fde032890100fe39642f94335866a0fda7dfc709004606ca3ccc79f0f320a127decbdd07a53ee62f485f300ae16f27d8c23518893eb61198d1c9e23225c4dd4a7b94f629a2696c6f70e6e12566c88231092a294256dc6d1132129d629c855887ef0e8415a433583762bfc3e883a11a5a0cd4443888312621b5c7b28991156e259445b88b9102e29d442e874b1cfe3a341fb89bb0ece29e253acaff037612f46488d151a2629a44c98adb073a11aa1b9c19f0342269219ac3a103762bfc19a8981132223dc444889b073a3eb219ace5301ee34b41d081bb097a1f4457f86a90ece3c446488c951a2a334c5c78bc31892316412d825d0c7218f40d0879f0abe02fc1ce8fad059e226c1af893106e60dd419a88f911ee26443668f311012205c53a8e289e633cc43394fad88d62bfc19483311e7e0f641ea84211f4f139c2ac4f1195fe3c444c88db305513c46431885b156e398440c82a89dbb324464a8d1519a6312461c85d90b22163c69d4e298a3e317a6bccd031db934b61d082ba8d43340c3504ae58bea1eda56dc887110624c450e86d7116e264253dc993143929e62ba85e894eb206440a8a738c1e1bc47148c3e837706ec57f8dd914e629ec73a8559057629d410883a10a1e14541ed83b315c929d657f8dd914e629ec73a85591cfa3a3460b8d79117e143c1ce8f808b0f059434641bb8376161c15c4a7190561be22c3cdab1cea06ec57f8dd914e629ec45189150ab20ab40528587076604ec34d84eb01ee29d44148a7100fe294c0c387c30faa2d645ae8d1519a631246938b9f165a0a240e481c7038a086c3788f2f18c2318c31b8d0719d617e46738d2d1a1228f44e98adb152529c657f87831cb239f460b8f111f01294e09d869b00fe061c1bf8b590dd634546248d3a8b0f09043648f4c83772bfc6ec8a7314f636ac73a8fa70ab213ac53a81bb05520ad440d80f70f9e29e44c086cd032e389c7d88d5c83773e9c57f8dd9121229cc53d855914ea36ac2c382c50a22145c28d8d7907b626b45728e1b03761e2c3ff86f514a638da2c3ce751f4e2bfc6ec8a7314f629c42c389ad1f020e846ae4a7595fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134a121c58d0b5208e647185d8844f0c3479241bb95fe06ec1bf890d12322224121822708da27442ac82bb054a0afc27585111f9a264411c87890d8a3a3440c89bd13ae2adc4aa8b4d061d08e611382bb04860e9c57f837f044e06ec48c890d111211b415d82bf1f9a090c15281391b620ac407689d10ab21784187823919360f5c60c8b61030e019471388bf1d1a28743c089ba8bc311b473689d705b614e67568e8c847304e41878539193610847c88f76844f089c154822704720292149c6390c7a17e42fd855f0ac236a211cc22704860dfc6d881bb15fe0a4c216846b10aa11d415a82390a2f1a4c34b8d2e84733e1448689191112228c6d88239073634bc55b850910360c3c4aa814b1922326c64a8c8f1a2a30646698d2118922e8c62c8d1f051619c43398a97038e07140e485f913a6339c6778d07191a327c5898c2f11023cd479d85a2847326043668fbb0ece020c0a588191b663a9c64d817f183207145c08f35040a2c6c0cf823885270dfc7c282270486243448c88891b6206ec57f89d10ab20ad4275851113221a4c1494511911222dc6be8e8d143a1c4c78883d707aa14e2149c8a3132226043668767189a052c40c89551b662adc6488c9b191e345460c8d211892344c5d18d1f05120a2c54b81c9137a34ec50e82491dc9089e11382ad0486178457f837f1f9a3e14113829f0486243448c88891b6206ec4e8855905260a5c28f85110a2e2adc1ed88511a5e090453a4851844e144428b83db0a3e2bfc1bf8fcd1b620a7c0768243027a205c4288c9b18322d840c383a700ca0b6c7af4a7581da1b143b388631922345462486390bea0e9c34882db11820ca24e8cb4b09a2277c7468a1d0e2626ea113c243044e17861d3846a861f206c428422784860dfc48689191112228c6d881bb15fe089c15c87d901da0c3c1cd8991116e3a3450e87791e220f5c1ea84d114e90c3e09c86931cb21b2403f818716b22d7468a8cd318922df45cf8c770c7218f469d85f90abe15740e488250eaa163c4408ed31cba1cd4651895513a23314676422784860dfc4868919111206ec57f8227116e22ec7468a1d0e260e9c7918f10844f0b141bf890d15fe26447e682430272246444481bb09ae15642758227061e122c73689d71d1a28742f383ff074e0cc2245c6c510323e1409c8db1156e25544288c911936323c68a8c191a4231245d18b611a3e18e47d58187152a1e7c6b58073145a3b0a187c90d1232222403f8c4d030e206c74b8850844f2bfc1bf84d70ab213ac48689911f9a090c48c88891b6206ec06d80e901be089c362848b0a3239b44eb85131d1a28742f085e707fe230c700833106b20034187448b903204e455b895510a2326c64a8c8f1832334c6908ba318b2347c7d5828b1ed20fe43cf83cf1d85089e06f80e902722bfc3b3807f189a2adc40d8aab1922326c6478d15183234846898ba31702347c7d5848b044e0f3c1028ec307be0f8c7874c4d93ae3a3450e8d2d0e261e2a121c37f121a24644448db103762bfc5c187e10d26090c15882bb054a11b415f87d101da378c28785151b8a0f6c55b881b07ba34dc4288c911936345460c8b8f1892344c5b086390c7a156c626813b0dc6061c3c480651d1a22f42f74c4d81da1a4c36280810abe15742b08187026604bc0038349161e2c5c12b8d0319d6087466c8c3f134a183c5148a5e84872bfc1bf890d17061a4c48c87e1111236c40dd8c4d014a0ad44c086cd055206447c287671b66324464d8c8f1a2a30646908b8f18922e8c5c08d1f048621542a68dad868a3a82121c8190ece228c6f184eb0a1e14546e283db156e0f7469b80831b5a038c07983f9050e090c0ff4de39bc61562626caff06fe24345c1869312321f844448db1189a0ab414f851b01da378c2ac846b10aa01f441c8345117e3a84096816f052a061c1188b5d102e334c64a88509bc70d9c5a5830b0725313657f837f121a2e0c34989191112228c6d881bb189a0ae47eb8e5910ea1f64076813b00fe061c5ac8b5d1a2a334c6248b7d18ee34ec0e488250eaa163c1018735085a26f47464c4d86fe24643f0890d111236c40dd8f85058a2bfc5c1869309ae3134216846b10aa01f42878839068a3a8418688bf025a3e2c1b7800b002205cc36286770ece08c455b881b10be324464d8c951a2a30646698c7f17022d8461c82050406061c13981c50392037c0038b131a0e30a4708862b1bc6379a626c4d715fe2e0c349855909d6143c28a8dc507b62adc40d83dd10be324464d8c8f1a2a30646908c4917462e045b08d1f1a6e01f424581870c7a04ec099812f0d8a1d9c2b0855d000e0fe458781ff1a062d8c0d9448b90362adc07480df07f22cb414386c5044e1d9c0ff43f9838e07140e4800716262c6c6838cc519ce2f6c7488e2486ff0fe415d8aff03763f1c1fc846d05622ee41bf87e112d6259c44b8a1d1c3627ba1bfcaff1f8e0fe423682a509160dfc15881bb1772264462686e30f1239f444b893111fa0ecc18183311c4e0ffc7cb830107b6002c28781731d4131367e38aff13220fe423682a509160dfc1588fcd03762ee425e8fc30d8a3864626893107663caa70cc7d10a1e37141ed8ab710360f7442f8c911a2a2e3c6248d1304ba18f45348709004606c42af8e18989b23f447c86c51f9a1f446268ea100ea) (ReplayFast.packedGroup 6 0x255414f813d0ce203b43398d6b0bf218f40038b13163e341c6468c29194a168c44089c1132a223c5034135891606ec73a8ab30ed236c43588f8510c6323c6908d1f193630645b08c911a2a31240ab829f01da18e431e8187017a02b41bc837d027a04d469786c51e4e1574775880d1026379a056c1bb0ed236c43588f8510c6324468a8c4901da18e464d8c1916c2061c05e812d0c7a156c64b8c9919fa2e040ab890d1232222473a87e10a3619347508e130896090c1b28369068e0c341018205001e01140cd819d034200ec00380ad164615c46058c24891706ec73a8ab30ed236c43588f8510c632546698c59192234546248157121a24644448989131e122c032807f00fa193414f80ed0c7a156c2f6858d0b52205c09e89550ce5122e55987690d62218c6478d211a3e326c60c8b6119223454624848b10a203b414f48519566228c31c863d030e17d41bc837d025a04f4346868b101216a454a8a971e4e15744e08d7a89172acc3b486b110c6325c64c8cfd193630645b08c911a2a3124451851b053e03b431c81870bea04b405e8ea11c260d1c6ae830d1182112c121800f0d1600442fc81371b51090e46c8dd082af243448c8889114636c473a81bb0486055c24587d901da214453a4d2d9b8a378a53acd2d17f60e6c72c86c914a604ec2258e1890a306ec73a8ab30486055c6968db1091603b43ec890d123222244518bfb10a210b473281390a1229d40c38d2f1b262d645ae8b571052255468a8cd31a4231246938b7d173e314c31c863d152e0e5459686730bee156c69d81c50bd2368c3a58709040939965fd8d2d17063f5c72c813b1c33061c5ac8b5d1a2a334c6248b7d072a34ea696cddb00fe39625fdc6930d3634ba428c8510a1204e40dd8e75156636c424580ed0fb2055c121890d12322224451818716b22d7468a8cd31892349c5cf86390c7a17d42ad8a751a5e364c4148955165a0a2454a81c5042e289c14985e91ae621bc43487b694eb04e40c38b591a2a312431e8e590d923c9c2ae89551e112566096813b1e4a1a3c34583471056188a428c243121a246444487e11bc613ac0dd8e75156636c424580ed0fb2055c4518b8306fe3f5c3498e5900fa112c09d88290ed6238c793818718ca3cb47698b590bb2196c5b3448b8572055e1628157085a06ec73a8ac91f0a090c7e6876910c6325c64c8cfd193630645b08b811746324468a8d131892243448c8889114636c4245839b12c6214431c863d12b201fc03e807300ce1b147058d6b1b0e2d3400388190bf217dc23a8b1716363b0c6758cc50a0a34245ed8a3f07a6266452f4959840a061c011812f0a21214648689191112122c4b182430736055c21681bb1cea2b247c28fcd0ed2218c64b8c9919fa326c60c8b811746324468a8d13114636c407480df0a2201fc03e806702f61b146c38b4d000e206423a851316362144662850517b60f4c4cc8a5f1416178651389bd154d14461018395040a071c0e28007161e2c4c6818d0716c6339c4ea8a0b1332265c0d9448b82ae06ec73a8ac91f0a090c7e6876910c6323c6908d1f193630645b08b811746324468a8d131892243448c88891b62206c2f0898b0a2218e431e8959027214242454959885a228c5a6807d04060e541028187038a008c384813b025e09ec00386c51626157c6f38d071dd617f465f89588a2310b453a8511169a05ec28488508bc3055c21681bb1cea2b247c282431f9a1da44318c9b18322d845c08c911a2a344c6d88b831bb604e4288818682af0b140ab432f80fa0cba0abc1bb1cea36c448689191112090c7c28fcd0bc22b243b48863193630645b084d70ab213ac0ab8dc51cda144c09c8bfb030e019403e8c4d85b60cc25fdc13915921da44318c9b18322e8c6488d151a26036c42888190d8a0e9c16d83311c0207a41ac485190a20a220abc24309ae156427581bb1cea36c4486891911123e147e685e113162b243b48863193630645b08b811746324468a8d1318922fec31e81570272122e7bd848a82af0dfc287851500fa112c1ed8187040a0f74099812f00461c240ab4bfb90361da45648a7506fe04e44288faa94eb01f422585108bc32b243b48863193630645b08ba3192234546898c4917060e6c09c85091f56206c53a4243921a24644448db11cea06ec5588b0315da26244c78f850d621da440d830f1922326c64a8c971a2a30646698c991892344c5d18b8116c2316461c8cfd048610b42a78bfb01da18e431e85f50ab6178409c85091f56061c145821b043a019403f81c7039225fc2f68a5f141616342d48a810ce517865a6807d0bc2061a5fdc81b0ed21ac45fd81390a123eac4288639030e02fc3cf807d00e63b0c23a8d8697f710b45a6807d0a2218e40c385f50bc304b409d85e0969b361c6ae88388a23080c10281c7038a1442121c81b0d622ac412181390a123eac53aca7501da214253ac63d030e156c032807f00fa0cbc46085ec90a30a2c0e281c701d2037c0038b1b198a2f6c744847b07a63b0c4cc87a114bd090e3b486b106fe01f442880ed0c72061c2fa812d0276090c345485186fe112c3b4807d040607140e382050d622ac42888639030e17d4096813b0aa2178670988c10d15144607480df000e2c3c58d8d03198a2d8c5fd8bdb1d560f9c0d984bf132e11f452f437f9aba)) (q (ReplayFast.packedGroup 6 0x27de4fb8a92976f221c441893096d716a42f685f10c8615d43438b238e6e1e32588ca6914ca26544cb8d7a906b1cdc426482f9aba384c792850f06ad0f2e03483cb055119364178834879701a41e582ba8a3f0444007448b98ce1bc21e5c069121a246444488a31b6239d40dd851f0d26262c36f89810d9a3e14564876910c6326c64a8c971832334c64c8bb7170230e467e83cb0896238c04182431f7617642ed8a0d141e081400d858d0b2626f44cc88c305e20c7c16c8ba51756340c6468b0f16d63cd47df43cb837639d4034851f0dbe2b243b486931f0a218c64d8c1917022e8c6488d151a26312436688191302262c1e5890d123222244518db10c9a052c24582b5032e2c8c2168d8708ea2c4403782931e6a2c6c6628bdb17aa14141e984bb17af26645344bd585160a240e382491d112c4636f86cd103226043498fb30406081475380e301e607145884b2386620dac16d8e6d0ab1122e0a58ac90ed2218c6478d211a3e32546698c59193630645d18c911a2a31ac40c89550a1219c43398a97152a122c14582890bf617dc2fc858f0b26105c5168e3d1bce36743868fc08c7707146f4451f879601a448689191112228c6d88e75037629fc6978b830296255428482b5014a122e3ec882915661da434b88591922326c64a8c8f1a2a30646698d211892344c5d18c591a3e0a2414586710ce62a5c10e81c7038a07242fc8d9d061a29a45eb82491a0e0a4c61485a2879701a415d8557037639d46d8890d123222240348b0315da26244c78f8509162ac440d876910ba325c64c8cfd193630645c08c911a2a344c63f8c4911460ad41e5844b0486147c032808300da01dc58f85a90bda17c42ad87110c761e342fa87370d0d2c7e34b86390bf617e46d4451f872a081410181a1038e35ec1868a5f14ca2f6c2548245198a25fc65187a30bfa22021e5c1bb121a246444480691606263c7c28aed10362ac43b4885d13120ad46478d211a3e193428483cb00ca0cc4713836b06da0d9416e83091ac20664007855102aa033424d8955144e2a521e5c90d123222244c4864d037639d46d8806916062bb44c78f8509162ac440d876910ba326c60c8b81192234546898b8f0796051409f8dcd191a2f7459143cb95da2ac45818f85103606ec3b4885d193630645c08ba31922345468980691cea39741868bd51a062f241e5448b9562155c40d876910ba325c64c8cfd191e348468f8c9b18322e046488d151a26228c15a848b0896090c28f806d1e6a2c6c58f8cc5191a2f6c652830d1102270c2838a291525147e1ca82050342093c130448b90361da442e8c9b18322e8c15a80db19223454689864d0a12147c03281990662389c0968d6105160a2423a81c70392122a28fc50910361da442e8c9b18322e046488d151a26147c0a28f35163633145ed8b23861a29d621b88d9838e080a28fc76910ba326c60c8b811746324468a8d1302fe0a2472e81c90436122e10e824908bf25fc534407d85b63802034c06900fa0a92034c07d121a24644448db11cea06ec0348aed12c62fec15882bf0fb203b456489910472324464d8d15183231245b0863d0ab6122c0c380650a3e02041d38d2d08be084c41c88c10bdd147e2348e2706620dac6b085130ab1122e09681391b8a34b4750834508bd08e642f886310321d94362406980fa0afc0dd8e75156601f46d88f850d62206c1878c911936323c68a8c191a4231245d18b611a3e08e415880ed0c7218f403481390a123eac0c3828b043208741d380650032010400384691d922c3c58b8d0319d62cfc61f80850dc6147a034cf851b621ac41878c911a2a312403e8239056203b431e8639192e326467e81bb1cea2acc486891911121f8424580191322193403480810d8a35ac2fb85f9000e0c6418e8b0f1b2e340c5048c1b132a21464cb8570891724643f08db10d620c3c6488d1518923e1403e8c9b18322d8411c82b101da18e431e8c8f1a42347c64a8cd31872206c0dd8e751566243444488a3030e04ec099812f13221b1432687650ac2157c47180070bb22c4c58f8d07191a30a465285a51102270451488ef151d08e66d886b1061e325c64c8cfd191e348468f8c9519a630e464d8c1916c22e8c6488d151892206c7c281bb1cea2acc03e890d123222244518989131e122c07686390c7a156c11c84690c9a04e42848fab030e0a2c10c821d00ca006402080071c4e2c5c4608ceb0bda30fc149851f8aba157c307894b1dd508e62ad85f501da1ac4559823900ca01a40408f4b0bda16a42fd85f70bf20c6418e8d97141908e60c3812d02761a2c2c685a90eca08e2245c07d0561055e2348e26826b16c42f6407d82ae01f415640ad93ca2d2a03ecdb102ae04d4576851f053e03b448689191112258c4518e7503763e143588ac90ed2218c6488c9b1a2a30646248d1316c201f431c85f5015a061c6ed807f00e6019c6b586c5000e17e42fb8b17163e33ac6468d09194a22041328995095228fc52f40ad825a04f44248231117a1a4203ec1bb1cea2b244868919111204d44b1815715da34b45a6807d015a0a7a09ac157026a0ab2186ceab095212ec1e94135837639d455987691b621ac47c28863192e326467e8c9519a631646488d151892055c48689191112228c24581351bb601fc03e807300ce262c362864d102e) (ReplayFast.packedGroup 6 0x18e40c38561026604bc0038b0f1636340c6628b6317b6325c5328a2b145234b264bc4a709723efc1e984370409310655986930da239644c086c5058a206c3e680ef02763b4c6488c9b1a2a30646248d1317462d8431e8639030e17dc2fd807300ce001c5878b1b1a06331460d8bdb188209944288a689883129c25c8ec30a0e0f4a054c6930daa1b5c32580a9021603ac7e743c987922bb44f883c915da1db41e582e1056a03dc05287cf057606ec3b48ac9097a325c354809f1f56324464a8d1519a62e3c6248d131872097412d863914ca067410d8219043a23c451f8d091a1633ac6628ca1162e310444080071a9a183a64bc4bd159203dc3e787690a3a206434b885d192234545c78c491a26097412d86390c7a099453281a1033a086c10e85f90ae228fc6808c1a98a728fc0038e0f1a11233610c8e8887931db41e582e1056a03dc05287cf057606ec3b4881b157a21746488d1518920f244668dd918a6325c7f289910ab6259434b863c98a723346ec87cf01ee314c64bc9911bb2206c49a89651f6a259a629cca3014523363e78abd0ed2206c42e8c97193233f46488d15171e03dc25e88cd061a314c12e8fe9137e3c246cb88cb03ee2832784c9911b921f844b688991e122f0e39c85ec87930b84052876d056a1f3c0dd8abd05761da440d885d192234545e18b8f079603dc57c8557097a23341868c5304b621fc10d821907923fa63e788cd00ca365c0514fe789aa13241ed4fe5932222e42f64fe384ba0a2c0f58e889fc3096c14482791719027e2af809f04c9314e2848ab310ba0c3464789bf12a234846294b198d2a2c627efc19d04b93f761028395034236327e6c42d1b0e11d47444fc78b261762775c63d1d7b3af42ed4ed39592206447f4eab8e2a06fa744c203040a071c0e2819f033a0bfa6cbc7d915661dac40d830d10ba1aa44df88cb1922325464b8d1519a632645c78d13187233f412d8c770bb2086c10e84370b2a286a58ccb190c7132966ec8ca393220e744b34c77956629945348a2b145236745068cff18322e041ca8203038e26da466cab308961da440d830d10ba26fc4668e5e936f2acc4db476d85c21db415d4c6793862832629cd1f152d1db6729876d1f8d2fee6d58ac90ed6394c4b18f630d162024421883d0c86191c42e878f0df2324464d8d151832344c5c08a69040a264c0cd872097bb247c32a476d85c206ec6d58e5311461db41e584bd061a0292429c6510bd917960458e330bca003c08386548edb0b8415a43178dea214a186cab30ed2206c3e8885d1922326c6478c971a2a30646908c991a262e045f78c7119fa29a45328995132e28ac5148d7b1db222040e48c9d19461cd46818cc519622f6c18684370a0e0e545068419062e171c47342e187960e841708aed1b490b8617082bf0562365c1e581bb155a1db258ac9150fc22642556c0ef0f9e1ac440d8abd10be324468a8c490c7218f46478d2118e2326c60c8b611a262e3c25e826504b609745348a65043208743848023133228a46968ed91e362d241a4818703a6010c39a42e190ae0b843b6cdd915f23f12170c2e10eda215c6d2476d8eda215e1d083ca8edb365c17081bb10ae0ae41e587d901de26447eb89350fc204ec414869b11161db403f8ed3030e1574556476d897a03bc1d987e11132222c34d813b126a2c540c380651b921db47844b158d3620a409d87d915662d645ae8b571a2a334c6908b8f1892344c6938c7718a632b412d825d0c7229a4339821b043a067c0d085f91b3a16347728eeb0bd2141c3a58b1490af0f2c6cb80ef03763f34744899085c30f2c6cb8bb701de06ec5588b0315da26241d085550aae15443e686b10ed20b146f18c911936345460c8c4916c218e42fa82e100fe061c096813b1c261a34345806119490b863b486b11bc6324468a80ef193630641d987cd189218f42ad86391746344c40d8bb710ae0194039806703020cc471385ed0be6226c0308eb90e721e3449885bd0df61c3c38a88fd1d42059c007803105c209ac1ed821708ea0a24142850703922f741e984b91d552f765ed8bdd198a323458d8c6717f5215e07787cd0d621da46f18c911a2a312431c85f5193630645b083b3191e348468f8b811a26206c0c3812d027604bc709868d1d421a2c75c88fd0b4e24c4426889b0f221ec43d28eed01920d4413583db03360f7410281ff086e09ec42b4fd59b8a37345538e13019e12641ab4d979faa365a7ecc3a112cd3f561e583a10796394c6b789890aae15441d98fd19aba0ca4713802b05c21ff25bdc28516f633e45ce4fc795da29fa5b8cceb16e13f0e1d98fb29f7723042d88e130726033c0b94fb388d20c0c7d8cd5d1c4d30f66818c3c9f571d944314fa782ce003a046c08d1ef70c047134f358b4e27b2796c5ed0c2a023a795c5790bd929de44085a314ee327a784c7e112ce226444d85ed06560c042de4ee591523ab644088e7193a340c6584e97801205ca748c49d14c93a2649a87691036378c64d8c951832334c5b08c5907421f844b688990276061c339806500fe39962c685ec9c332b243e688629bc72af45544ddb825a16343454dcd9b8a0e4a610ccc51841365e6b783cb13220e843f04d6193b215c2696c13b02663ec43074ca58e7e16ea5fdc0070bfe1bc242bcbd5145a28a442b4bd594be))) (q (q (ReplayFast.packedGroup 6 0x32b445a489599522252638ccab11292206653888098df327c4404c6d993a22023d1cc830f4531ae63f87a298d332043d14c63990a1e8a630cc7d0f451cd663c873497f331ec39a4bf798ea1cd25facc710e692fbe63987348e1b31ac3864bed98de1c325f5cc6d0e191bc663486f097d3318c3784be798c21bc2243cbf7090d2f965fc848697c72fd4243441997de10625f0cbed08312f665f58418968b2f9c20c4b4397d210621f7cbe507dd2d065f083ee96772f8c1f743d397b20f4a061cb4501852ce65a180c2966f2d04061404f9676013a599cb39009d2cae599804e96272cdc027402596560092003cb13000d256609c89589ad31a547984bd595662f526b1c6951db9350e4418fd093a33eec2d442938d2a0a4a481c9d109b10dc648183709a771da46a14d2d8d2a34ea317c3d50c5d131e37b84c69a3f2b7c7db4d1387863a7253ecadd14f9081e183820694ab0fec52a4ca395ae39da650cadd1be1325e6d986de9893377c0ae45e58bce179261cc0bd1a59139e35784e6986f02047c842698d7609a25edcdfd0a392e8e0778dd4971f3c8c7c04b8187b23df21adc3d906b52d263b48b4896c32b4c6b14b5d959e374a58dcdfd07352c5e3628d2e8fcf0efc77c46bf95ce37e20f2c74903c919de28d8ea08c971a2c34688450b75042e05482a9037636ac5648e5301520f2c3f386931316192c36886bf021603ac3e88fab0766326c33b8f768fcf394c1e58fd90fcd2c3e4f588c28fcf0f2c1d987e68fef05a400747e78fce1a940dd8dab1592394c05483cb13222bb440b8677053e03ac3e88e31030d19de096813d0a3619da3f2c7f70fca1be2529c5b70d15278e28d816f1c250f262d483c90d1619540b2816b0af2003a435c165001d20be30a868a8fcf0f2c729896501520ecc1d0851b02de19de6ae8e12898f20cc4f1849488a730fc30643c98c863cb211cca451c6d04964f28aa681a70e54799820281530f2c05482bb0742034c6ec80a9057e36ac48483cb057604941e4898f1316371426382390dc63f0a11cc6771c260ecc6ae40d3879602a415d82b1057e04941e4898f13161a4c0dd84bd0fa22b2411c8c911a2a344c53283a1144e37145538c5f0e82034c5db89ed08a62ee2069c125079602a415d83c9074237144c58e531ade0ecc2348fd081530f2434983cb037602a46d58dd91146034c36f89810d9a0ad43b487cf103203dc6d98c91193632546478d151832334c6908c49170230e463882931a7607142c9806f072a17644fd873481a702a46ec8909024a0f244c7898b0796034c43583a1098f371462f8231148a22fc6e68e13019e0d5a069c3cb074202a416283cb024a0f244c7898b0766376448483cb01a635743fc87e71faa278c37c430d8392205414540a9824a0f2434983cb037602a426386df13021b3415a87690fa22b2418684bd01ee027c6488c951a2a334c5c78c491a2630e412d825d0c72299410d8219043a06742fc8a52898f06ec1e583c901521a4c07784c70572396436487d9105d131e0dd83cb079202a40778125131e262c3498769058a2b243e6830d1922326c68a8c191892344c5d18b8116c218f431c83a10766371458786c51c1635ac40c85f7030e01cc033800716262c5c6838ceb18062e1458d84751b0e131c2ac4b1b9d8608ac28581c705092c3e07783b3074201fc2b08187025a04cc0978e13000e3ae45878b1b1cd6340c662855916c62f6c2168c97040a29a44cc8fbe955b074c1454a53947e34246758ca1162e371a417c76b00fe04ec793818716b22d745ad8d1519a633e46248b7d186e18e479e8a5308963f723f6c3b307950c363498ac90f9a08e2092c3c913161a4c1e581bb061a24546d58dd9024a0aec15882bf01de1f3c40d8abd0742217c6488c9b191e345460c8d21171e31245b08d1f0c7a18e47e183b30aba15842348d5d1fa200ac71384eb07ba01945ff8187016204cc1a48257043a3cbc69689c111de2a5a092c30d1bb2228c6d583c90d260f2c0dd81250dbe260436682b50ed2206c55e80f70f9e21846488c8f1a2a34846248c71194504961868dd9121236ac48a83c913161a4c1e581bb01de04941628e590d921dac03f813b030e2d746698b7d07660e8403f8d5d0fda389c783832b0a9a3f341778e1301623a5a3f6c1e904da20ba092c30d1b560f2c0778dd90792262c34981bb05722ab46488c9b1a2a30646248b6107420ecc6ae80d30f721fe43f3863d0c721be42ad85f5024a01fc37181870b6604b43f68690824b1a4c36285ad0276230c0c3873b00ca17ba069cdd91aba24246d583cb024a3c9441780c901a53536177832a994734ec4e081c90b1e1cd2556c7691bc50c361e48693079606ec559830d05760ac415f80eb155a1f4472986bf047204ec64d83b3074230642348d5d16c231667138c4180ca061a186c1bb15661a4c1e58c410152328c36f86cd056a206c3e68ed301ee12f46488c95191e0c3468a8cd31a4226fc2c8894f171e316468f8673152e09d412d4ca383760f2c62080a90ed62acc349807f01de328c16287d9097a1b24435887510e204ec414818716b22d7468a8cd3171e31246898b7d173e097412d863d0c72299472e819b042e35a42fa8a27136e1edc39186f8994703bc03f876b15660ae455587cd1922326c68a8c191892344c5c08b610c7a) (ReplayFast.packedGroup 6 0x1ee4791800b0b113c8e7c181989dcf0e7c6d8420f8e961d9c043820f1b7618543e8868b14d222f44c98a208b131854345868d0caa16cc2c48da78dea21326a6ceb90659258e004800b02ed1db61ab881b0dae36ac6d88e530eda2ae427e8f7d12c60e7c6f049638d3a002400581771f0612cc4b18bfb982a3944430885f0ece1f446dd49638a920ec42168fb0921739844248ee68c4b2b6c4b18e5286af0d5c36b8625026b35ac0458e530ca204d2312cdb10dae3c8c1ab8fc31e460ec4312478f9e0e3532312c18d06ae394c791890b0dae3d94312839f02a635746e782131c4d18964b1839f1aba389c78384731bd60d6a1abc6251ae23c8c3128e5312c636c448583570226041c6b58b6d07620c241cf89b886af1b5c7b287651e4618947c88e5312c636c46d584b315960d5c4f38da70332019464587d11f6a1a747db8bfb0c86185430880570b66003c29d86f90f1e00a447187211326372a6d3c4b302be1a747da87d11915189672989630dae3f3c7e68e5312c636c47918dab0dae3d94485835707620e7c6ae86250226041c6f089b88c4b2b2c25987650d3a20644308c9b1d1e0e7c1d88d5d0c4a06647098d8509d6369a312cacb09661d9434e881910c2326c747839f0762357464a8ecd192238e4096818d1bc2389c783832b085a37ac01c854906b6195427784f508e617d43128dbb0cda1e443e8858f08bd3f3672989630dae294c7e64fcf95d62642529c649022635ac68f8a529f9b36c47918f7d0dae3c8c72989631b6206647c186150d1a1a2c460839f13222a6c7094f83876214ea7a5cc2f19dd0d5e1ab8db08ff70b1c05046538b1e191e27784f5154a33c44ea43578f723c8c36b8f6506ae1fec729864f0c8e194c7c1896313ce3edc7da869d1f862db47198e090bda1c3c7a54fc383323eee1d880a29f6b0ec41cf815d1aba3ed27dbc15f1eb53e4622489e68ff712cc25887fa86af3c8c36b8f6506ae394c3278f8307620e7c0518d5d0be617b4713870f04263d2e2d6878c9d6f1da40508f4a94ff087410d8be91a1228fc53243578ca61ee479186d71eca36ac729890b0c8e2b2c25988a312c63e0c3b283b114fe3e4434e881910c6324464d8c951e9e38e47478ecd14d229941cf8995133235747da812d02a637840c680111e0e0cac7138deb13c20b3c216835b06660d5c1af854908e611d427a8dbb154a3ef407088811b3623b475b4fb58332384c6c284eb1a753e461cf81611b7a3574346809515361ff27c1ce5312c636ac57584c7123d3e063468f7d873e05827aec8ed14c93cce4ca8d509e6302240ac81989e5b30841144f2395da1b5c7ae4f0990663be641686f89dbb310c5df4e9d8a1e0b0274bc235188a18322cfc9170b3e320a73bcdc51bae3a82735c8550ab138c64ed8e8c9c1f37146eb8e129c1701fc3b58dd480b3016c02c842a9bf33f9c4ed8ae31d19014e02a80529be322246efcd5d0655375646e85da99b7014466d462787223a8445d897c8bd7169c31387370bd5374e4a0893b1b41371e5718dc51b733ae46d9cfe70ab1365e5078a07086e3e0a6b5c113020e003a6adc16d0602384a4b7c97512de2222690c48b19de274a17fc2890516086410d81c705fd307660e8c289a3f056c0aa800e9a2b366c11a8da1146a1bc2660c95b122e3302683cac11036217a682c7070ae519fe35d86870d1e185436c867e9a07234c463891a99f311ac57a8e8d182e39f467589a9084e22fc1898f3f00120bbc1984ceb971e39f2674c82b0c223aea66ec70f10021bdc3c54cdb805a003a669ce33001d13a635a876709d2261a631c21d104228ac12b8b9718c533163c18b0110f132ee0d08763132e1c345bc81fe9973003c444873d1176018a65bc8dd11c232d62358330995f140c5f2c21b17c932b64ca8a5e97cb12a45168be499571d5c654c9c114191dfe3b985ea821b043408f800e8cff19ec33f8ca91ab617b23b9c77f0ee61be2654c05b0b5632a42bb85ec9953184430988890be217b446185750e761be2653c53b001e23847194c9f88da2ba4118855913b62d2a64ec16d1c2601843474c9985c626c42014c8d8efa29e2642cd5d0ffa389a4e8c8b913a1240e44189028c5f2bbc31744c7910e131a605c8831a3d1f9e1d887e697a7302c5e94bad98162eb25e0cc0b1781122e646848a988732346214c2f991a30ba611cc8d18452d566468b54969f32345a74b75991a2dd2616ccc518592f3e6628bce975333145d44bbd998a2ef25d8ccc51761245e675891697d333ac5f443d399d60f4a641cceb1b7132066758ce898ff33ac66e4c2b99d630aa60fcceb183d2e9e6758ba698df341c6374be79a0e2f9a003cd07000d31f66838d0498db341c66d4c1d9a0e307260ccd0318d9106660c841887df30641f740c39832030a5cbcc19172d1e8e64c87a28e6b326439a4bed99322fb2627cc99189d316e64c8c5a972b32645ca4c7999a631e259cccd31671013e669804e804b334c0124bf799f22fda5f5ccf917d52f6667c8bd8967733e459d4b3399f22cca47acd1511e9225668a889498d73454635470d9a2a1c32243cd15090d2d0668a8b4098eb348463a4c739a4231ca630cd2118c12fd66908bf497c734845f14b459a422d12595cd21165523d665b88f498f732ec47a4c79997223d263accb511e922d665788b498e7)) (q (ReplayFast.packedGroup 6 0x1e0437c49b3889e276c37c89b307b540c652587af07b640be4ed823085ff0a2c0e282fea05b168c7a589d2a057080c0ff83e1033a2a947de86f10b3a366a60ecc1d0b49211e42386f8a05328a44a48a9499531d4c6545027932e1d7c5075025937a282a7ecc58f138219cc54b8c5b1a5136c62168214810302046d84fa78f0a0c0c2f84f5b883611ca7acc3331e49072e11a81cb1549374646b8dd09def164c7654e5394c236ae4f98a8e9693003c5ff82e5066104d61958331083a0c4a040c135076e0202576c19b00751b565148a648103020458186d5026a26447ec8e5294e30194195479794561e5c5324a5399063b041e9470594522a52312c5750c861a1c085c83114e102066d8810b0102189477b8aec8da305bc7ac46a582de3d6a0e6ce8b039a1a82146c28d04d5042e0858daa87931c142d1410b821636c219bcea100b60e4a170c16d1f4d042e04083c914a604d408583b715fd042e04086d10792294c584813502160b8414f410b866e205c09a86a501020f245298b09156203ac3e884bd10be32446478c931b0238e467b825d04ca394c0858fc314ca3e0c53488a3002a28b451489991b3a35ec60c891b16922d8c11481b1086e073c1d98cab1dca2fd2811cb8d04f20a121e4c3c91b61408661885a2a01716744e0900b1d2d055e1818156a03f142454b501d923635ec114901b93862a4a80ccba11a513b1e48d8da10dfe08846cd4b6b93323b1a327cd7916c606c21e4c3a102690cde72980810da204d419b89650b52042c170806516d617b4328864f0791405e63c8d18a02b185436c501388d61562808c2670201403e096813b04ce384a806c12d027619da805ca29151d40264de8a1ca00f38fc712476d885a287221fc43f0ed9401613381631d41400e2c98b2aa00335dc50e4fff8e263c427fec2111c4d3fee1b1832a9ff30d1c5ff4ff785820f6a789c36304ce0e42295c0071b362dbc7de81d9145a270454945258a4a14ac1ed40ff9e2603fa0acca0d02b217627faca2d14c53fce0078bff1fe30b741984fef959235b2220c99908813d960968186888311045074081826a3d947f78081021516162c2800e908b20fc42286f89fdf36c47b281350742394c0858d5d00ca01fc0ab4fed93323fae5168a291d8d3fa623f822c9fcb22446824fe3984e17627eec5731fab308437f4fc9860205a47094f659dee36c2798c22917520b5a77bc3b702693b9e1eb8472990b090c50786d79b42308c682469d8b1e35fa19ac08d001d083e30a868c82b31cbc4ea41358dae083c09a820f02b21b5c154833502ba3bdc0cc45878de616f219ac1591dce0aa2107c1591ae2083c0dd8db107620cd21abc81710c10cd62c38d6b022e12c408380db0dae0d5c5628159066a05744f387671b560c0429d87d11e0e0cac34e8267059e32441c88f4f06660d7a2c3c3b10b0d1a76431885d0d3a20244b6868f0d1a184c4dc88c11ca5161e0ac86d7066a057464584b1033201941ab8ac513ce1d9c7988dab1eca14ec04a87d11922326c64a80b11c723a3c1578c271f9210b4218843b0b0e1a746424fcb8342288c12c40f181e23f7a642ce5314d229944518a29145a2a94440864b912222342ed458782b2057436b896d0c2a161c325829719093f263e88ac50ece15246b3820504063e4427b819f1f8b06847de8d9b039a2994515848a866b36c4107839f06693d966d586d706ae2b140ac89e70ece322c3e8885d1012205c14e8fcb0a7618544c48586841f083c0ac82a89ea706843e5825c841f1b5c77383571b56394c5848fc482b31b5c1078135015205641078ef781460ec46d847718f7a3d4a2c4ca2d152505662c486d7041e3b9c52981991f9237840ac81610ee228642bc85ed1b6216f44608ef68b1302a41078f650b113eee4a78ed68b13162436b820f1dce294c43b8db11f763f260cc8fb19c1237827b2c6d7026916262c480a89adf28b454a4589841e16245298357161236aa56dc2f11e49294e56d8d6f0fc10cde6d58e531612259456d420f841e162419b8afd1f910cde054820f06ae0cdc08b811909620af47b28a53066f36c410782bd06ae0cdc72384b11ecb36ac4148abf09fa11243b58549181e30346088e3904f2392c7b28f831f861bc47d88fd18282086414443379b621b5c2c481610332019410782bd0ed611247238357157e13f425885491822392c7c88449157e13f425885491822392c10281a10406071c5fd8395181e38e46068dab1f8626dc24580d3048e3ef4516833717c53f3e7f0821b0432303c6068c111b0209e47258fe29f9b0e542e38bf89f871f147a94e0d89163b647068da094a7394c4b28a529f6b283c6ce8a0c9f6311247c8823500de034a7c8c19d00f208127c1c9970fae29a2107c20f01513dee10c8de89ecb07242c789c117ed083e6d5820f022e04642588357158a13f46b5810710361f441cf8f650d3a217c64d8e8f0a920ec4216853b1ef53d964b68a538dae294c729420f841e02a25fdc4430edb067c102420f86ae2b142c4820f0d3a1b5c3b68199103636ac6d88e531ade12cc4b38bfb1ec9162677380a8841f02a41ab8ac50dae1db40cc8dab1b62394c6b784b312ca3b9c4c88b091eca303c60a8e391ca2083c562881b0b1221727b2c4fd0a920ec421680951aba32140158f2509223c8e1ea85328b13) (ReplayFast.packedGroup 6 0xbb475083d71e452b7e05483b112191d6e3ac874d208e29921e8cc6d19cd01ee05483b1121a2b7c40c80810d2e02a41d890e115623e146a0898f1232217c4448c91114636fc71c807b07a21da43ad874f1d6e156c3198d8d21c609921e8c07b15be206405480810d2e2ac41d88f8510be324c67b8c9b1d1e330c1578c911c7236fc48c888911463504584898f088e438472783d121d612d425784a30a7a43ec08a8d4900ca0c746738199141a04b46dd830d13a943ae2a48a6909de265c4cc8d79154a306c44085f921d543ee25a84af094635e45528b63110217e43198fbf21f90f4622383b109ea152425a811507a20c7421a8dba87a30f440408a0d141e105c4e4899705160a1c7e0812d028218cc31c81991b76007c032851080f72b7c40c80a901021a5c55883b11f0a217c6498cf7192a309c7668c9b1d1e330c1578c911b7e246444488a31a822c2422390e111c61d9450690f708820a4c03d8549096a128c87d8417050e09cc2da90fd840a36ea87dc8e31562352467385b521f1194e05a863880f7238c87b8447141a13d42778d491f7a339c87c807b1b3617ec0a086710cda22b432950f99e7a056287bc0711f8d43b63358671008e168a56fc0a915be2c246a04adf81520ec448680a921c243e456f84b501020e940b0896d0d9a111c1d88ab121ee43b42d488c10d521d947098e1909d63a9287cc3a502c21b341d88081022a06646dd80650ed23504584890d1232222487b858d0b521aa44718fe31c3143de4b680811ec61a2c54d883d1d420d1c31150f586163a841a283daa1e716ac2dfc5ed0be21c443c686f70e6e16fa878c5a921df2434876c919111143ae3198639003e15c2874c21b0916343451f50e79eda15c2872c0f71b75438e25a8dbaa1c30ef405450df895e3ef286ec0df1b35436e4cc8a0e9adf3cec09781330c7a18e42ae8561015e366c4778da1187226fc6b750d99d72389a86bc1c502fd10d621a88d8836306c439290b316d2427414582890432086c1a481d321ad42ce28390b2a13b04cc84e50d783623c6c5b18b69043a35e428382870512074484e50d58dd6157470850d384b6095c1f38348a1a315842ed50cf826601ac0c343fd87fa0702866c0391142162a865c5f30bde1b14864c8c100c216f2863c34d093543160328330868703041a150c39032217a252c21b094943060d0848aa17f0e2475050bd80de3a2285dc25903da0a1a572c12d1a3e378434b87f10a1225541448a950ce2085c57250b9910231e651485f9129231e27f6c26514ca3fb45344feb93863faa85bc443086e07dc8544e5f8ed2397c47f4ae5944e2b92252c4a504b542be12d90af04b942d609780df030d42ce2818fbc8287255428082291d96050c2fd8670a1630f8c1ef8a68a15f0f843ed50ad8ea6163c855c9c117e942a63ed8258a14f13f427d815ca14b02ec511451f820a147a851cd811b7e097431a855d03611aa635486b5010142866cd848b016a02fc3ac855d213f218c6e086349dbb13e40a58288868723cc3078edd068542760978ecaa13737847095099954e414c4f650979226249444448ab9b8a15623a0c945128605ba1abcac106ad10560b1800e85fb109c45f874113dd012610188ab082a012417e506d93ae2a9a423c74120d921064208846804f009c1dd82a8a12b1df4849c9ab1cfd423e0d08570a11716ac0074f8980ce01cc6cd4a718406392c5ad4027804e00be1e082a8804f29c428d8027005e0d1c00783711f9100be28d83910cee35747c4402785ba423c0138ddf005e19dc7c4c8f7136b37dc444402f8a360b7484780271f123ae46ef802f09b20d141c4838707b622244da908a9f133e241c8508f89b238046fb8911068a22246c38d3294e304b40b7816902c60574353800f211e0b746fb8927122222244518d5d1bbe1b6414f82a5055a03b43e78a71030e2d6474a8dbf192a34b43b3881110b5424646e8eeca11f0f040ae508d90aa2bd42ac508ba022361c2905089838a36a2843c763036542160e381c505f91e9e3d386229bb7061c6ed85d8a1072034409848aa1033cfc194507f89d63a823fbc1630fed393e42c8e4f048541f66d08c230ae141ee2d59079812217c283bc70f0f1941d60738fdea0e71b544404b8b97162202070c0e120e3086412d506f8b4a30b45b4506d8e920a62835cebb10d705ac435506981520ab2833c7c5209320848244f4b8b4a3d2c4ea45658fb63ef42b2848aa0cb008c1a45063833a3b2a830c9d71111417e4c9876c89cb289c272505d95923eaa82dc759091540ee3ba903aa0b3289c530505781421e242f94bc3978617ca82acd311cfd414e62f8741154d41460cf8de91d9628e4114504f833e06745528fbd0de218146cd4cd38116334a826c1db1e3e2dbc0d180068b0b310c6d045818b0a1be42c185811ea2003a7f1cfe31929412e2d7808b0be14126515821d18d520be0b3882e8b6b020c6dd4307860e27a446145858b6616d42c28888a08f28b451586dc9adf28ac54945018a0235ba822c9ab0df1410e37d8f1ca083163c3aa85d8a07f086c27f8288a07b27bc50e503b889e3a3281cc91b19d940de03a8d9a9daf2acc0578a95152e3b5c3eb8a2d1386220412e81a915493b164eb8a1c936726ac4d689a913661be41ed888912ba0c2c7625035941e282c46589d4a067)))) (q (q (q (ReplayFast.packedGroup 6 0x5d60ba86c5011e16a42d38e330be615fc2be88890df226444868b030c3220ac7c041758d8a16d20b8caed04b9023e362802d02e2023c6b9882b074e1d6c3438619111241a42bf85ed02ea38ca1d3c6c500160e9a3a6c7b504d5023e362800b011e0e9e4b682410afe17b436c83a71c65194e3e68ab710c50a6e05484f90155023e362802d011e38cc14d85ed0d1e1d6c2be8e2a811f1b140058081011e1a2c3ad82cb91f6188a01bc037005217b214dc1710d8a38cc14d85ed0ca61a1a047c6c500160b2c362808f0d0e05c4329c57f085f23ec444429b8d8a00b439b8171001638cc0af85ed015200e42be86f9107a26441a4874c811f05c4362802d00160a6c0478f670ee620fc41e80a913220d265848dd885371b14016800b05360b2e2f686d921c20e9c0b7429b8e6e002c36280390afa21143c6874c82e31b140168081110e25941a485ed0afa194c78086f90eb21d6c0b8878912ca264457f82cb085d05c63ac86c5069217b42be8081005a221c4b28f010df2194c2ad874b0f1a05c442286870bea1ecc14d87ad15622b5c55e8e288f5b1ac43e780ed213d05c63628965069217b42be8081005a221c78086f90eb61d6401c800b001202a40b883bd1bbd1d6e3d6868e8eb30204362802d110e25947808653069217b42be80390eb21e344f38991042601c419847598d8a0d242f6857d005a2594329803900161d643a688448eb31b141a485ed005a2594329803900161a3c0af874d932201c450c8eec8ca71b144b2802d0b6b21dc4c8442f875605ba1a4c00b0db238cc1de87ec805b17c401685e8863316a434741d3896a39d203dc0a9077a0ec403d81d319363a3c6488e39015601c47c28d411232243444490e30a9229a4216844713263b1203dc1d3192a309c64d8e8f19860abc6488dbf002201c40548081088a15241d283bd0fce0ec43548767010610d410282030392071418c8f851a822c6403d827305110c663668b8286171b145c141d3815201c40e983bd0fce0c646dd40ab80e202a4562881b015609e4647830b0fce0c66354876710c10c2e0548071158a206c0558279191e074c1de8dba83a702043e785b510bd02ae05480710b6a02a41d88f85010202a40088ac5103602ac04d828b077a01c43f3885f19360abc74781d31b76111418681c7038a1d9c0418549040a11ec1f38fbd069238d20e9cc8f1c7e326c74780a9103602ac145809b158a004410c821d0436074c7658d0b06161f6c21784170a922a4c54b84b511da28f2185c439095a15220e9c0a90156026c10d821d192a309c64d8e8f158a206c14580710fce01040258ec103a60c2c2a484b51a810c2e18d84390bb2416c7de40ab8156194c09680a9158a0044005807101020c2c6488c9b192a36047478c27077a1f9c1d88087022206643668dbb028e05043e782350e9a1d6425a854906360c64217843916ca42a23accd4101511d3604087cf015201c43f387590e9a1bc42fb90491a810c2e40d80a9158a0204427886110be1f1c3dd87cf1b761d2c008800b213a04ec37f874d011e1b141854653815201c42dac6a90fcd02ae054807101561f9a185c5f1044f16a46ec40ab8152111440d8ac500221aa4041876710c2326c64a82af1d1e309c21a8203040a152402281c91a8201ee1f384b5094635246bc8fbd18522d8c6cd8fbf02823842038c0a901022ac4870807b15e237f427e881b044e1aa44278c9b192a323c1578e8f184e38fc03880ab00220c2c2a484af0946194c2da8dbb0ece10d410182051a9235e402283f918522d8c0a090d50365194e0088dbb015213f440d80810d52213c64d8cc30516026c6478e3f0f9a0c340e381c507f23ef41a4c22121410c2e2228dba815701c4185822701520e948708653001a02aa038c08100f637f440d80a915e2089c354884f192a309c64d8e8f1986324471c84fd0f9a2ac425a83490a9201c418d842f08721d6c2ec804700960a2a055cde1131e06640558dba8ca7438405483a5010201ec6fe881b15e2089c354884f191e38fc64a8c2719363a3c15784fd07622ac4007803d069216d46dd84450ece152421a8203040a12bc25181c91a920f4c6bc8aa51852339c5dd8b631c4a3efc51485db1c220cf446d88cf21710d26040807b1bfa206c0548af1044e1aa44278c95184e326c7478c911c72360427e87cd156212d42a4831b063210bc21c84450eb6176c2ae8561215e42a407183488617020403d8dfd103602a457882270d52213c64a8c2719363a3c6488e391b0213f43e683b121c22ac406d8b29020a044425a800f0a9200f418d8319085e10e4857875b21a1089e56f80a907620e94870898912322224185810502220da46f08227001d0c2e32990e1130201ec6fe881b015213f457883a51562020418587fb025a05846f086971c66213c64d82c719863a3c3c490570516152401b81c31b611fee3fd81988617194c56f80a907622ac487083a500f62bc46fe84fd1036246444489891302020475b8153068e31b4792830b190d3ade6dd8cd3088a06642a48161182a1a5c728884e8ca702a41d88ab121c20e9403d8af11bfa13f440d89191312260404087cd093a12d4257811518da04b46f080111b76058434b884f191e324413c8e3f1b7e312414583f90bf6194a111c1c7039235241114c6d833238cc6698eff068e) (ReplayFast.packedGroup 6 0x326c15780dd01b6249484b8973117622dc0be81830ce217d42cf8d8f1a6e0ca47c3836b0ab20b141088b051f6628843738f110e321c6c32a459f885a361c234846b08ea1da474444538b3e114a7bec0eb01da3df47c0c9251bad3df671580eb01da3df20e8ce2b01d603b449a81d11df63df684b8d5d023a37346ef8347058a2ffa791ce131e37357484b4f0b851210441424ec59146425a0e8c0ed01021ae460a8acd0fa2217c72880e701d6037449b893d1102246c5e08235067e32bc1e18133007a03b40408943126a1ae460a8acd0fa2217c64d8cc3192238e471580eb03a23b040e2828b050a2a141248a649d8311a471a810102ce2ffc0078eb785ba399e6ef90969c6b34dc84b41d189d63e1c14583dd03a208a2715c0ed1c530f040404db195d237142ac849d1696276c5538a1f144e264c5314cd193b62a9a64fc4cd07b530f609d813912f5307e4d48e7e982b03b40758819103630544ba9096982b03b40758c15183e1d9404083af1879307e0c18c1e987b02041e18691903637143484c1f81da03ac07380dd187a305440d8815101e202404086b907860ebc24b8dc5183e218c6488c95192638e46138cf70d2223746ea8c9f0e0e281c4de8231155e2b8c5138a5e993f020446e86ff091630847658cef0ae616644488d508d23206c4048690987b03b40758c151036202404083c3075e125c6e28c1f187a1a461628c9e8c7f04b4348863f0d1d31b625a8926987b020435c8fab0eca237464a8c270306176260fc081159a249a60ac8191012020460a83c10cfd305640c8b2896cb1aec3438b298b52425a3bfc6bb1226249444485a90d0e1844321877e9607250c41486728d4f1c240118f1a8d371a9c34d80808d3b164434e4aff825a19c2576c76701061aa42258ad3040a399c43047cb8f96008c00f825d04aa1efc51dc21b0ac91f2e3ed8a3b0f961efc7ee4a3b84b609640d08573183635e43508e8b183202e451d8c609217206c40c897a8eb31a34347861d21150e762d386f8852f0e7414b40d581aa0a6214bc96d0d8a0a5c047807110d602043ac88fd12162b7e00685ab1f25242e047807112da0a5c3ac800f07660d1a3acc86b077a19da14bc96d011e01c443586c501021d64669808b0552242c80283d5052d242e1d88346852f3c947508311052e0c623acc19919160bac1338ea106d203243ac48ed8f9a18f23acccd3033204a464547118be21c442f6439d873a06d604786c51a5e1d6473088ed00e243bc424883f0b523d8c0da86868eb30f2c48586c51a5e26243628d2f1cea2c243ac490b8d8a34bc1d28afe91db39843ac483f82d6242a3dacf8510c51dce3b980808e5b27043968a968eb3023c362808121de24642d487591ae61dce2f880971f511d6637a882b0eb6162c34380d119a217b21a4cad11ce90ba616e813482eb15fc174803a811f023c2d490ef011e16a414d8349191637641d9817485cb1da40dd41b78dfe30842b84175811e16a400580090db205d44b6824105ca04d20bac00b0db21b143b985f30e9605d43fd80810f9a0d2414d808f0b5200243ac8809036e036c08780310d6204d40b7868d0bea18e46df8c9110c506de00586d90d8a1dcc2f9874b02ea1fec04087cd06920a6c64586b1036e218a3b9c3490536023c2d485a711da322c1d0816e8eb3002c36c81750ff602043e683490536023c2d480090d8a17cc3a5875901b6043c01886b110b232446df86390bea264409a83310d4a2864584829e8eb3002c36c86c50be61d2c0ba87fb01021f341a4829b19161ac442c81b78d8a02040ba87cd05360d2464586b101de32446df86390bea06dc1d086a4836f1b144c8808102ea1f3414d834919161ac40778c911b7e18e42fa800b0db217cc04785a90742002c36c816f0d1a21140db877d00762c241728edb0ced0d2614d81750016002436280a906922b1440d84fd00f61b643ac8772869305d4054829b00160024362834900e21b641db8773821e0e7c6de43499cc20b2e3628990853705d414d82cb058e02a2165c6c50692398416589908c333c2c12e43498d8a1dcc15483490f6a26421a4c6c50ee638cc0af82a9011e169c2d488ed0be60a6c0ba8619069234c230ccab10e961bd43c68af115fe286430c87b5873e25b230cc081097a20fc0af8e3301ee1f3c00586c50d1a18643da888911162b7c1cf89b903322bb401884451dd92bb625e839f0a920ec4275880695bf303c60a8d811c7239447a9825d14d221748418ce106e523b6362857f0afa090444486f9108a186434642cb82ea0a6c3b98e33011e16a42d3800b0d8a39846fe8fb705961e3437c85f30c3215fc44442cb81021bd4165429b82ea1b143b98e330576002c4f38f7d033200cc01885f304263bb403889911cc20a6c4b64773811e16a46ec817501021ac407b87cf002212f43ac87fb0ee62024422884910be1bec6488d811b7e38e412d863d0c7229943b88f6d017e23c42b8860f187a306a3fdcac90f5b2b440dd477387421b140ba875901021ac407b87cf011e16a42d3800b12da05bc34685f50c7236fc64883b30db2264455888fb10c622244dc874b0afe432a3acc3b7015105d60ba896d0eb20e84878808e8eb305d4120857f0d8a38cc2f9896d10ee02941cf8b1682eb41a404785a921de0edc0ba45b5845a15c41d3cc1f1709)) (q (ReplayFast.packedGroup 6 0x249c502808101ce03743bd848b0dfe427476580670e7a0bcc68e8b97055e09640fe821b0ad90bce37f8ecb09162efc3bd8ac70daa0cfc7ea856d03fa0bcc28389b68e7b09cc0cf90b3050515b621b84431f790bce5bf8ac7136e29a453289c3086e2f844ca82f31af5077e0c281d1015a2bbc076808101d6249c8838ac7140a039c06e87c5049609443bd848b0dfe42747659101050a019c2838a870a0642cc4bf844303fa2de471c8a60830b07440568aef01da02040758927220e2b1c8818e2b140a039c06e8b9b173a38e4725856d0ade0614410877b0dfe077c7658a290daa019c530825103fe280c0fe456f9c7204ec099909d21521bfc3e286d4830b03b406e80e7140a03ac0e88927220e15b45d08d29173a392c5cd8e39015a2bbc0408ac7220638ac0c2877b0dfe077c765893714521b540338a8f14c209444fa81fe8adb2e6c71c8081158e3e0a197c07f00ce27642b7430783fe2fec0e287da83bf2e74725877b09163a2c37f8bbf18363b2c19f80671faa077c7de844321d5077e5d58b9d1c962e8404083cd0a0e270c21b8be105e60b447448da10ed62654468856d18e106165cd8e3915de02044938ac71f8502b607680eb122602b2092c8c51b41016602c81e0815b036c07680dd01d6039c0e88a05124e38ac8819107015a0afc0408ac71e3604942168d870aa6153423a8839068a416c160893505be0c9c09689730d3620a40c281df1a3a34641578e69130e23740c186cf1f3e1d2c74441df9f063f0c3bd8285042e092c777849a830b036c07680dd01d6039c0e88a05124e38ac8819107015a06142838f1b1b0e20e42a9905b05be25cc414869b0a9a0b04096893508ea10b415f8081158e2e6c5cf8b9d1742360471c8ecd1c9634a47c18fc316063da4590900b030607f412889b6830b036c07680eb03a228144938e2b2206441c0568f1b1b0e20e42a9905b05be25cc414869b126a0204563818517362e7c5d08e391cd234a47c1898711a202ba0c2c0db01da037407580e703a228144938e2b2206441c0568f1b1b0e20e42a9905b05be25cc414854d058204b4167842d057e440459682ff0392071c4cc819f07de34744db4125a20603ac0768e2b1e3604945a585591e8e3e1a0b9c1c50515049607580ed03a2249c71591031e360afc19780dd140a441c0568081158e101428a8b811fba222445181250e4627a421581c303be1d0c3a3873d030a0c1c1998391072604b449a89730d3620a40b98e2703d21b3c43c87b90c7e1b544798d191d9a19c231fc88117820cfa0c2c0ed01ba03ac07381d1124e38ac8819107015a0afc04088d1030a1ee43e287d710f21bfc34986bd0d9e4274765882912861dac2c987dc830b441c076808111a203ac0e88927132a28147159103015a0afc56389b71a2e33dc0c28935128619fc31f876b213e281a0c2c9b71a3239a44688ac7030a261a183cf1b057e14545c08889024a27a4215873d0e8e1d0c0ef81c30e46228c202832f015a02044938ac7202e1b3c43c85e9060e1ee42ad893512e632ec09d869b105235ec7ea91090daa341471d8d1d1a32344430182af1d9a38fc5818a8f13f240aa884c8811b422a942458443033e08745e34e3b8daa38ec4c35017857e3c6c1b38391072625cc0b981e91c4d3f7607580ed12493f56281821b1fba32ba682ca29202e1b521b0c9971faa3412092cb4b06520d841c988b7040e078421540ad9e36249c6e289251bae049441c8393105a361c1c48231115602b444441259b8a375c41c83931b0e0e24455888914a204945a55107a20603ac0e880ed1c56441a590c271038a1dec3e28b20a20f2c042358f1b06520b6c7c3836b202544163b7887519d1440e0768f92998b1fa466251018f8a092c3eb877b050543fe3bd820284c33e0c13050fd886e07f287dc2dd065943ae0cf81fca1c3072437f50a1951e2a4441390a0a153320c11a8c3f21521bc2865cd23152942a63059066a143122c859509f95162a045448a610516422e6618d1ca0b70d1470050578ab238c45a54a0581da02041e08a049efb24944b94a0581d63df406d80ed03a2092415f81c500ce04cc127849d01020ebc0c28f71124a425c6ae8a051f323802502c2db023a3e1c49a8dd712e62ad44148285173e2e747348e4b130e07f40ff842d140a2c042ac5049937e22d27eecba105053df60e88f7d057d3e4e1d780809efb03b404083af01ba039c6cd80db01da03ac24e8f7d124e3b040e384bb190630fc0408e01124a425c7158d5d023a24d46eb8973156a42cc34d8829165a2e7c5d08ecd1a523da454a879d145218327bec0ed01d603740738d9b1efa020484b83af068a0f6c1e08d871a6d3df620289271d8312a425d8fbc83a303ac07681d1124d305625084ad1f7908467c387fc83a338ac60a80ed01021ae407580dd159a1f4442f8c911936325471c82af1cd207440c183c3075e167c7608a69111a261c49a82109d83037471580ed01021ae460a8acd0fa2217c64d80eb03a20f0c0be83af111632547668cc301ce092425484bb05120a147858d4909d608a46018ecb0a160b1401e804b160625cc76041d181da02041d781d08dcf22a40218da883a303b404083c301da38ac07581d106ff08445a6909684230dfc84b41d19efa074471580eb01da020435c8c15159a1f4442f8c951d9a) (ReplayFast.packedGroup 6 0x222416f8b4917720cc419483470f661ebc03283031e3638040c385bb0dd203147ea442984163e1c4d884690aaa13144818a4f177222220d8cd0513620afc40d80a908d206c424e8b4b08523ae47fe41b19a0a0e5c37b85391f0e0afc15880a90d72206c4d8909f1936330c1198c911b7e36043e88d050712221c84b88f711f218f40808393025a3ae40c383db0032431c10b825704b61c2425d81b08a7334141c4888708d20f5426882db13de380447b90a908d2154429c49b188d22bd426c85591f0e2444105439788d23f74682839715ea33ac26c8559122226c2675c3971a0a3f74234869195ea305c6758f871b710e5e05483bb072e1a4452682bf056202a435c881b213e326c1198d051fba11a44d8820b1772316644481398272357462c4bb988d2023416f8b4906520d1c75c8b4b07b63804063849a841711a426882db1a6e0cc4444820b193126c62a88f871cfa26c469c4691857e0ac405486b9072e206c84f8c8f1c7e326c1198c911c7236fc3e88d0515823f7423488870d2212f45dc84eb0a2a15447c382db212e18f473e8e8d0662264c4de89ef00ca0c0c52f8a970e4642d48678f3b0ac2157449e8d14977334141588691097a0e2424e846917720b6c47b8e0121533a844b0833097730ac415f80a9072e3414348849d097a1ae440d909f08d22ee481dc8f702012ee61c48c9b046604b40c380651c4e3ae418083db17720b7400780cd1ecb23e48634bb99c0223e4062823b218d1a4615f82b101521ae41cb881b213e326c6618233192238e46c087d11a0a2b047ee846904b6097410b842917723e1c1dd8d05071229945348a270e160fb486381b107b6005475c86909773066c534899307761482214c2bf05621ae484f8c9b046632446c084690aaa152c74687d104ba066c35c842907762d2a214c4691d7210a45dc821507120194348cf6507210e5e7ee82bf01520ac42348ae9206622ac6fc839712e240ec1dd8690a0771ae484f8c911c7242a21cbcae91fba11a481d8e8d0df2275c1cb8888a1531f445668971077636c284fcacd0fa2217a819c3af01513f763ba90328e3b1c742f74d6f830e28165938cd5130d1cae3ec88dd0d6e36046df8f3b0c7a18e42b0855d0e5604cc869821d04ee30e46b78a051d5d1cae35b818716ae2d6c59382791d0a335439589871d5e3f7280bc3bb0151402e75c83289ff30c0c1984fdd927a36827eac13b1d7538ee3ce8a5e8e4f001c6cd8c291b42168c4ca89c10e4e281a5dacd051f0d1c0631b86390e0215c2556ca2915211cc62c98ec68b0b1614307472b955e2ab471d882705120a2c10c872b0e622ed2556caaf1c76209c5564fd3834207fa7a3c5a50ba93c8e05680e91d853be66ec88bf171d3bbe3ea81a104ad32ce6178cb29c77122c3ea8fd29c6b157c31b4cb389161d8486a48e598de32cc4724e3195fa0ada715cde91c47005404247078fb2299237ec7070dfa281a682c3af075602a265dc08101de39d2638c9c1104e2a5a5f6c9c308122832487c90f124222225e3c69b16052d7e3b181fe967f1d8c2454b2991aa3682474cc6f196623a2590c9ab02150c5e3798316955f08744108288940b38fc6654a03937a2aba4fcce3107b527d635f8ef91c5d27a61a283928fbb119471a432f8d36250c19746258f061b3c492909712e616a431285e8827304b409d813912f235747928ff91c4d02b60768081078602b239ec5850c1902163508b3f0109182e6f583928b132ca42f8456f838a07f2269c4ef09ea08a2197c8291ed107460f38214815b074405682be860f3bdc2ea42f3926a261a0efcf1b0651061646e8156824b1f143eb848a81d723744c340ad83a202b4577910701da03ac71591031e36039c06e81851382209c3ab81c9024a366c099806703be2e7414582850a0e09cc1838b7717ea1674492909712e609465a684d283bf3c6c7258bf704061674216817b924a25cc2694125830a0724883875703a202b45778827138203b404080eb124e2b1c50280e701ba04945cd8b9d174238e47258cf717ee34a40bd8201072a282c5068251132a1b54373417b888615b48598588824b06140e491070eae07440568aef104e03b404080eb124e2b1c71591031e3604941258251050a0a1c096813b02f613ac28190b31d3a3c8c1c8856d1332361c4b9834716be0b7c8484125830a0724883875703a202b4577882713821bbc076808101d6249c5638a050e7a09cc10d856d04022de45bf8e3919fa1b545058fb5132a04920c2c0ed010203ac4939107158e281407380dd030a1f5c4cb82f303be07140e38a690ec6068468e8d1b172e0abc5f6825904361f6c183856d07de224c19741df8ec606843eb808103be019c2b78d1d172e0abc85b82008adf265c0408ac714d1077e3b181a1132e1f5c56381de85e71d8c0d089970fae02045638d9b00ce07140efc1ff1c462de20c2c18503a202b457780e701ba0bcc410821d03be366c09981c50509077e07680eb03a2249c0568aef05e628ac10e882103be06140409107158e281407380dd0e7a07140e38c83187e15bc144850321662c844cc8b951a36298a2b7ca2b043a2084040813b0ade09ec6918a95126e182c6308d111f851cf60e880ad15de441c5028287050a140c859817b0ada067c5e342f383be06140e880ad15de441c88180ed01d6))) (q (q (ReplayFast.packedGroup 6 0x237449a83a312163cae774886099bb39a44c34cb98ca20144360808119720ed41d481191b7932e6028846b1b1d2ee65dc8ca7875a36f25dcc67901012c8e385825c921f08743ca825a8cf30ee408c464387720202234c081121e0294561896f01022b0c591438d81020efc052405180a20204891808880a3020402886150a760efc1c6890f00a218540408ca7010e184c444893504d2248415a83f78fa213a21c6c0a50102014430a83bf0a7501460288d8501020efc15d40518d8235ac2f287b9126a09a40408685121e13a4342890f04d21d9c04086b50d8235ac2f287b900ca190c4318c9b055e014446e88e1194e02c432882b50552167c33c85e512f625cc1fb838d070e3ae406c823d091a404c57a880119ba1bcc38c8468921f02045698acd15822b6448789a912dd1a16052865181020ee484b46439a3e0584321809480a3194430886c101021a14044805100ae3aec3d285e516cb0ed408c46858ca2184437b82690d8202046b58bb90bca1e9475d8d1f02c20ea404a46518ca21a1408c808107720aea591c081159e2b54429c9a91db51a16328811901021a141dc80a48e1f226c19546858ca2045c08c8d6b007a24d4134808107460ee44bd89730552222c4908ac10d6a1d9c40d8861192238e46c087d1097a13a407080f10daa231c6d44651810219440b086798746425a328c6c10331179632a88f711322222134c5e50d8209a42d58d6b0ca21a140cc46518bca16a404091230145190667089a48bcb190436086791a3e19443888a790e1e179233cce331e5519463608679014617b432881988cf31b0433c8d6b0116214a3bfccc3050d1a0e1578d2a8cf31b0413486411d761a0c37c87a50caa15dc33c468384d21b043208ebb0e6e17a42bb8973010217c433dc3a9014519e64b9864387520202320c2690d82184430986810c2a19e466985ed1b9e1c442bc857719721be2134c77f0d82190c33d86410c261854134868319a61a3c6e7871116451906320867b0d821a2c2d585a71ad619542bc85770aea1ec437c46838b5635ac2d485a70d82184430986150df222242c08cd3001e226c2f98715007509a630a8cd304d11906360867b0d061e94320877f0c862d942f980a3010217a42d49123876a425a5eecae914392d963d2873720ee34c2341c67b0d821a3c34685a70c22184c30a86f919a61c3c6e7467b8d82020468f81611c6615e42f686830cf60e8c5b246438d82448c32191251a3e044c2bc8bc317b9449636091230c861a2c2d585a71ad6247c89246438c22190c6b985f2a24b1a3432a85750215448e3608e330116334c68f8d6b0c2a1a2c2d385df17b944861008e4b166d447e143911d848a0802874c21d21d1446e2d386868f931f24534911994be445e23e8a3ea22b067c1005113954a338a888caa51a1d1efe10e87bf04b541460ce90508f631d6c34685ab0b521ec4007888911fa03623bfc6c122221dfc0508198a22302843608d6b0b56214a320c5750c821be42d3868aa21f35ac0cc477f81421b0468f85790bda058434180a10d0a1dfc1cf82baa21b121412c4a6f94de2a9a885c8c71b4144264888888866b04140888334a20f264c73f4fd59faa2872881ca270f6d44061d480a8a1a7052c33850c7934e122c6704f3195b213a2512c449144127e651289f891272b1456b8ad118150fae01183eb11263cc285bce8f18a1302e4b589dd1bd637646058d771a8537e62358df9115542a634b87bb0bee18e24a6c5f9129a19c280bc8cf110140064c0802d16d93ff612e825b045a288c5c281a917d13f564eb88891bb237dc1dc8fb3874637127b2c8e120013b6e4878df581020ee44934d6d905a1dba487c90f15ba35b42648fa29adb35b44878add1f4629142898e371c5e1cdc05b4db9948a144c5534d6d921e2b7473f490f93ae243a69cc44f15ba0eb46fa46b78dee1bd43c546ad8d6e1ab40404ceb8d7a195262cc8bb06592ee645c85ba96d7226401d4b49941a282c4688b6a8f271e4c3cf825691f323dc49447b3951e26fc4e085a28e573b2c303891a8a7304cc033818688d327bc51042bf866e0e4c0078d5d1d7203344448b4b07b623e424d415785b60b7c7c387b28273371c71340c581520ebc1dd846902ae3e1c69b813908d203145ff8330818b0afc05482b10a721f4435c81571b8a341c64884eb0272031456984690162425c19880650e560c0a0abc13905620afc29c87d10152031456986b908d20ca475c8f1b16961564582833100ca0c0c5ff8f4311ba3eac1a38d6312f6059c750413985620afc29c87d10152031456986b908d2055c7d98fab193608cc09c415785be0ac415f85390fa20314054888907120b6c7c382dd15a61ae4234808d001e2d245a58eb90722055c0968fab186e39225a4c38905b63e1c16f8559160a375c73b8dcd019a3ae47b283da8a730afc05484970d7211a480b84d9075e14e46838c9b046637dc4888c58949f3e1c4d8cdf7122234e23d9c973020114e657188aa885322041cbc9c31549082e5218c5f154e1e943d889d713b638dc1ed89a91db6126a062c0a9077603120d8cacd1ad9031605480c5075e06c2104c009001a048a0d8cae908d237144558b4b1d72276c21582091d1903161cb86f7057e02a435c82b108d2341440d89b1213e326c11981b1041602347c384290272) (ReplayFast.packedGroup 6 0xefc1544051810200341df800d00a219f2134c5b3118502ce4d68eda80a3083c02880558fa20ad2028c20f01022b3402a801104d21ad400688e1056a0aec3b3808310c6324464d8c951c720abc7348c27087e10d42ed85d900a2165c0e2859903fe06842b2887d1122261c52f83a914d211f4823895b054608a2028c00d04d2020447080550022083c56682b505761d9c04186b510c6326c1578c9319ee325461385db0bb20e342c68435087e330c6488e391b02014436087db0b6e1c8c40a81c904060a14143842d025a13ac3ad868f109a2ba42ac849d215e02cc0038ecb16a208a427f814c8b6f020456685b70aca21ec44885a514d230bc76045b78342096425e8ec1185e3b142d245658ae6306c6118d791d163b045198a64871b112c1218c6504060e5450681c50ae622c460e4055871a0aa42db820f0d121f440408acd071a347c13486b5001a238402886c105761d9c0418863192a309c2ec858d0d161854007803d03320154360805104d2020410786b5001a23840418767159a1f444318c95184e17642c6868f10121a2c2fa875b0bb6326c1578435087e330c6488d811ca21fa41d4884d20ce384c792872309d60ccc5f285651a920a2448e8b51016605323f4c08107523dca3cac3a9004d1a26006867d81020ed44934679908620f48228eda8c930efc04046458ece020c2ebcfe310c116de15a838d81020efc00642638ec20684102420f871a00360068263041e0292131c00d0569083e02886c1041e098c3f480810746098a210c421084e08c22c0c3a31b79098e134800d041e0aec3b382a901021ad402886c1023236f4485812d1a3e055400882dd196e098c65a8081196e1d9c35a85810662206c2ab854d0aa6317c4828e008b07221c09a426385ba0044096880904c616060408ad311fe324c67b8c951cd2326c6618927130e0cc41bd842d21b60bfa131c2dd1969083e006805104d21b0404080651b0a14ec04481550c2a083c34588090b1a1cfc15485bb1106230445e846908d6098c194883505b62ba473689030ab111a63b386b511ba2b4c7f188fe84c711ac1318b8f0fde2f721aaca610f2a28fa14ec1c50405078e0af84f902c1003604084690019041e3b58fb4801b078c04080510d82003433e8bde801b00340f186c1020e16dc2d98d6b123e06644008cea820f0034360805103c609a4083888906aa0a74346864903310d5641885bb00ae0184387410780a209a436088850c261a3441888650b7633ac004805700c21e3c08c400d83c600342c18580801b156c1aa842d03c635c434484fd01022b0c72382bd00a209a4360800d01621854083820f0d16042c418886d10d2163438d85bb117a39fc46e876b033201942eb45818d82014433c853b0b022f7c32281988cf31844415868c8b07078c02882690d82221444386130d1a1a2c08588310b0616ec02b80610f1e242a1aac0810d8219e41aa867903c635c434484fd01022b0c72382bd00a209a43608065032614ec044829d01621854085883110ca21b4434868b19d616342dd855b0e3622f473e8a2511ba1dac2ebc5d718760abc7478e8909421522437c8d322151f961d680808f4b2304195468983c620dc14e86430d11083e02886c102aa083a14ec0510d820634107853a83c709a4360808115b2078c3d287670c86046414e82c7194e09a404086b500a21b04032818d0a761854346868b1012210c2c688610fca325432a8c270ab6174a14ec0510d823edc14e88018c2a14ea3d2c08107721e923f4cdbd02c235ac0838301137223f479247a59b0a1a2604086c10d11078e04086c103c636145dc46898232329a0f1c0510d8202040f186790d1a19f630a853b06a919e6234808083c702040f18469875a05820f1c2690ece1b0404081e306ab0ee448541e384d2020435a8ad91012218464a8c2700a21b0403281930a76022430a868b0b1a1cfc2e985d90b76156c46e88bd0caa1e9471687e5016e200458587191cfd014613486c101020144441897912ea22ec45b88b908d219e446e88e103c60d543f48d850a761a2433e83ad106b11ac154832905b61fbc5108e8d15ea26ec3798da68fdf1adc41a47e986aa1b0433e890a8d0311ac713467d810201441d1897886ab09a404084690cf2238446e8051117625e40c68e27075a11aa131c46b171e28820f1c7ef04d20204234867911c2237402888b71106078c3f4887310de3a3473f84651375078e7238d71014a1fbc134808108d219e447088dd00a222e445b88bb12ea25e444188870d821a046749105149a19f443686890a7608ec0f1890b06aa098c4958a2118b20ffc4dd492b88b235dc29b849a921704640cc41e38a760af46b886f31216288422c81e300c6443a485ca171c4d19f63f78269010211a433c88dd00a222dc44188870d8221e473f867d02161c6c675892b02311fbe134808108d219e446e8051117222dc36087ef15e61a048828879164239fa340c269010211a433c88e100a222ec3608d1f0d0206240c6865500720caa33cc05112f219e40408685875a0aea33cc05112ea25e449a826901020eb405282a90d6a1d9c40d8f2a8ca3007c7ef40518102194433c80508ca30aa448580518ca20aec65c82690d0a020446e846900a224d436081990d0217943dc84e8921732e4134868508d204643b280810d6a)) (q (ReplayFast.packedGroup 6 0x3fb2495cac91c9d247656e89b2920b208c7ec40ab87b202aa2ebc6a90bad1916354864487ef2b341fb49038342413a45ecab31f691f163e28c6284172b74105436191220d8218ac00b06290d264a3834891272b8c6fc48658b66427a421cadd13f11c1e25e8706907f04ec5e347398e723c0241ec6ad219d20d607790e490032b9c4fa47ff956a1b520c2c8df03091fee41190ac8ff31aa482e43578b660d5a3f8c8df21211fbe09e900e8fd304f48064771956e1dc23dbc6ad1c15191e27e86468f03083c6ea47758b66341a3a4c2ab12051cce3548faa8e431a6c7b4462f8dee18ba38fcae31b711c5656c88928da3131482d46a592f61a9235ac97b0da11abe2328c988d571b1441f42eb85d6322a32bcac90cad145e2d985168d472b343fd420f8d5a083a2d9c6b90b651a2640c881702ba25ac80841a38a5e020402f8b830d26260436f80830ece06ec73a90ef1f0a262c2228ad11146218c6488c9b192a36fc71c82af1d1e309c10282030d0a1a7c34486eb0aba068c3858d2d0c6629a405c85f90946072c440469f895e396a344c8a30d1226945348a5f096a128c34f8b631f7e06cc00d863c8d3f289c4518c191af228a40e3852d20d91a2666c8ce119c6306439285f90c7218cc00d8fbf096a038c2a48a650902072a342c55f11b6176a30fc0a9055111b645f8a1c862b0c541fd8efe88b724d44a38421868e3a821b7c94508410d3e71c834f14d10d2649a89431bd63a82107c6a90d561a7c10740ab85823d54750405f80be279a03dc393066e275c188405f8156116c2368309057a017c1a4861f1032020434b836f09fa01ec73a436f8156116c2368309057a017c03883490c3e206404086971cea1f3442f8c911c720dbc03d84eb21de275c5538a271496297c7ee910680f702043e6885f19363a3c216807b0a9212d408a436f874a25aa03dc85f19363a3c216807b0a920e9424e834506dd187e02f852f13ce16de0388afc861302ac184846c85db380444d82ec8157017c15d83bf015516ce35186af001912464eb840281570af44f382bb00be01c4297881906920af44f38dbb00be0aec038851701021f3c42f8c9b1986323c71f8ef5192a3b346488e39131639d48778803096a29a44c98e7d143a3f744eb89df117e13f40558ae5074a426c79284910a6514be3668d2e8a2f145c040452592d6259c4f7442586d23c921fec4f902960a2a184c3bf00bd085625a825c83cf2b7471b41d184ba096405a822c838326f4510405f9b76361423783350322017c4f3419195fa1b7c764405f9b0a11bc19a8e2700be1bcc3c081910a4a288438f8f9503a1064623783091c4d017e6c2846f066a389c19882dd05b60ff40c88513103214bc04087cf05760b7c0e0805f042a06543a58fdd10b6326c64a8c8f19863b3471f81e706130c2487741e790320b6c16f82dd0102003c0f385250b662ac45788803084916ce16d82df143a26ec73a4525917e43ba212c819131a37f43f884251d7204041a3852507b5109676e8527042e440a0f3c5f50c3e222445f8d5d029639d433889bb12aa3e7202fc05f084a079c3a4877514423a344dd8af087fb361423783350a26206429780810f9e0aec19882dd16363b2427e8ac515e2217c25a88031922326c64a8c8f1c72330c7478ecd1c7e15245328a2b06da06640968de115ca0a2c4aa8fdd0386102c7598673042a1ccc025904307f9144e19882dd1a3e1b34289452f86620b7404086930d2e347c289c36d03310d3e4c98e7c866b11bc342833508de361471386850576357c75c83010a260b7416f82db1bc2003c44483db069e23dc47d8ea10a4b124c06c451388de361419844cf84ba096c05f8de888471aac79d4421926a250c1708f24880737dc884423795ea287470d842313de221c441892c8373133c1dc81b9135a26a4736823883730ee40dc84cf046e276c2018a43148a34c460b83da88070ee42678add08063ecc62f4403874625ea11bcadd046e25bc60f8a1d1a62215452185131c5d09a679c85b6846f2b746c88a4320a906e626781b9135a26a411b823992de2b74118895f20c106e61dc81b915ba39f41da846a837306e42678add001a08e4134844f13ae276c50a83b91fce10844af888905761ffc3c58e37148a226c1ed8715080510864ed8fe715ba2a742108e3684d30ee426781b904722b7413485251f4a38ba292c00d153e16cc210c7ff057509a656e8db91f4508e656e89ad135228444b78231046f0ee473641b9899e2b740dc89ad135226ac4b78237046236444ae8e6d0a4a29045218a450a5e222437c842104d108de4d589a9135a113c4eb89db0df23ce444488fb14d60f6c11b87b6837306e41dc84da8373133c0dc82390d6a2b7452286888d833af431946b595ba38bc6c88e37126a1ee479c8a1d1cfe1dd435a8d390a251ad67b28f3110a908e656e844f13b61be479c8def148638da0dccadd0ff208e435a89d713b637bc1ed8e3703722904444889911361c8450a84028d6b2b743fc82390d1328741da8d768b672b747178e371c3a2872267c3b90b6508e626782388b6f37bc71b45b3876a20f442186f913562b742358a1d15ba2a8c4ed8db28b33071c5a14597896e15960cf825c80a32a9411486f10f2617fc831400d810200345b28050871b1634404868e80a3020400680510547) (ReplayFast.packedGroup 6 0xc5656985b310fa222c4688891111225cc4c383150eb1160625280c50ed209743c984bd0ef60804216856d1c4e371c245881b2155155e07b84a5000206740788019096e08140ff843703920142236c14d1b2a0aa2189c19d0f250b9e21388bf062500b6051814d0d8e0a6c01680310b0100b60a6829b014a03140518cb5001a0534363802d02c236f4154803305cd0c563b48a0f140e10dc4568aa5199222044ad8567109a1e446cb42e78b6603dc3e780c5196a1da45698863192236fc31c85f50bd618f46498cf7192a39a4008800b0b7e0cc42f9858d085a154c2ab8d870f1a41dc37d871305ce3ac44c38a0f141a22b4448907c85cf16cc07b87cf0ed22b4c4318c911b7e18e431e8e39191e23444628571183630642fe88f10c023a2c0e68707102a38dc5fa89c1148900b6004802c829b1b1c00680c50552029405482e7029a0c5433d81991a3e056c23682dd0059154647e8e00805b0cac09a88870b5222ec01687110e721e32236c2a901520ea40a64315814a003436382e7018a06240c98314829b029400682b50f9e1b1c15480a905ce2b4c2d980c50ed2218c64d8cc3055e323c0b0814d1b7a0c5608290f30a3d05360b08769001a1f3c03281930146334c22580b1068e0e5410182051d1207140ce8475043637a40038791101e2d4411e814d01b20a242fa848118c10b9e6fc81611b86064c6698e3301160d1c05182e712e63c9475085510a9a3e1c28a831508da0c42173c34705ce0bb42aa8e5a85cf13441738efe9cb70d1c0b08f8705da0e445a58553084e396c44f8a1c9cb70d1c0b08eff0aaa2d2c2a583911d42109c4b988971439370e6fc81610d8e0aa405480a50b66003415a87cf1b7a036c28f85ab0be217b4698855b0eb625ec6e187749bf31b1c0068df91ce6028c727833105ba347c2988e5b033139ce88082a89cb716ac28f4e4f81460b7c1984e0b95d2415a6fcc2a901520ea42354ddb86e609626eac9d303920a1a6dcc8c911aa22026d9c1c919360abc6488dbf0ed20e540bf81ff08863efc31e47c9932e1f226d3c5f7103e19c26cac3a30151280e5638a5f16c2289c5014d39927217e433844ff8a0a13fc4bf47e3904a1f8a697c8f10f3a35fa683c9c9141903065348a651332265448d822904361204144404d964a2f040608381009a0bea060c0c1068133ae56388d1130d33a6143828b0432053215dc5b3124e261c3e78e82856326fc4e18fbd185e34b42d142a5876a02a2062c2bb054a02a415880ad07820312537c8531db6276c6eb8a6e99733e1c2ac4ca78436095264cc133025e366a631c9bd0e3d31664bc9096983b04b461e8e12816702cc7364be5850a140c11540cf9c26033c1c94bdd84ae12a41164bd782c60d1c1c84bc79b0236fc71c825d0c7a3e0c53483ed20c916166df8e390c723cec52f88f10b092ee64788a3c971f0ebc0134b658fb218e42fd8ecb1b3608a47608bd6969315f42f940ab868a02aa08fc11f006a38025a1c3bb01012c866df8e390c7a297c4ca8570961705bc4b6867695cb35946234ab38bee17ec6ca46758be619d42f74aa385ae2e9c61f43a7874e08b254ec62711ee3a824bccd0512f1293610082050082076a4d4c9a91cf91ed62fc86388c3f3a4c412881f09150c3e7908f4c83472a741878d71153a0c3c3da81a30a5e1b7c58d8a171c8e06ec21d85091052052c4aa83cd095a15246068c1104f2359471f8e4b07fa0a245578a97038a072410c861e8f6b1b7c3c189191b261dca30fc6950ce616444e98d2119ce1d847c88006861f2a742978a170346187c52687b5153a187c0d18a4d09f2285c21d80810a5e1a5c4c08b1b1cea0c3c2578ea48f6b13e421d87670f69293650b8a9d0c3e14bc0d18aa319151ed63da8c9b1d1e29342a44aa38876020434b87cf095a2a8c4c08b1b09f6205c73985488f6b020434b87b4893312647004aa38ece10ec1e783cd033e1f3c25688631922326c6c082af04ba096410282011f22038c037800719062dbc5c281db153f1bbc1164a9d83760eac0d14a4d895e39d250bc05f034634141d582a48f2f0ca419884271e7d1a268778e7513ae3a347ff8a1c83470f7434481a3056e2e0c3498e590dbe293450b81bb21de39d46ae89df0f2e1e1c2378e7d1c4e025c788479780fe10ec257813b079e0f74040839313c213ac4148549181e30346098e3904f23a5414490b5030e1e5c7914a4d83460f7450b8932944b3ae41ed493384ce40447e490ef02c63574007839305ba0d144994a1793162e0a0d1ca11034527d687a8e128d1327d43448a11877a06ea4facb83131627d24fcc46f1ff127d604084e703763e148778e751aba1b741c989df868a0d94499cd7706511b7625783dd09d637ac133881b0db924be0dd8e75095e43bc6ae8f8507ba020437186b907262784275826710521b764278c91193638e474790b10a911ae61a2834706ca35dc77646898102139c1ee852f00be068c30f868908762e0c4c0876710c2324464d8e391d1e262c73a84af0f9a43bc2a48a651aba13ac5138f1720d91ac612b81a104b60f9c36e4695841e1a54040412b8d721ac40404127824e002c09545379266221449745358a6a0f6429b49b9896a3b5a4d9c6ad1bb514ae559852a931b2acc80e472795661c9a4bacac71691098655982608f931bb43e4495f9566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b143b4874b0bd2156c4238227162e2bc43e68b1b011e0ba4095806119721d7443e8a2912ca18cc2fa85fd037233844ec885f192238e452f833714c92766404881b20d52596514887d0f9a36fc74f8c911a32213c52f8a6521060fa43204961844e1d9c3a585ab12c21b1414b907892c30ba41e18060921305b41808e27065635dc16f8345108725cc79246179aee210a177c0e904690ba63a587670d8e0bbc11387670e960ba430b8297852e2c5a30bc0610ece089c28f851c85d3147c36382e88a3b1b1c1df83ad17690ba60518dbd0be206642d482e91a3d089e03083b9044d0bbe0458ede844f1d2c3b38847178a089c28e874b0ece01844238bc5011e089c2d5800f0192032c2d486c5052e24242f989d9021e0b1c17589610c2e40146aa82ef02692586120896d114204d2484c767052e01841db80a2844f089c36285f10bd225845db88991112090447d868a844f023c36282270be225843628dd91212259456f8e1f0d1532e65588ad1158a2b6411386c51bb224544eb90951f512f1603083b9178931ee05185f2978b01843b383b10d8a0edc1cf8bb5814636f228ec7670d8a3ebc3a58769112e39f473f87670b52169c362841f13de147257fc3b900c127661db8060908f018438cc081078600322c3c00d01020ebc4b9434d90d6211475d434b8d7616a42f8800d12f21a2c2c38d0502cd0cde1f489a480c31da4030846b108e0aea189cc2309160c4c2b842bb8e321da4030885508aa118423582e50b661d9c3ae87510e960aa45da881905762b343e88865192232546df8ecd1cd22f1415583a9066e3e1c1764337930e232446a8d8d0c7218cc33880f301c615c40a389d885db0d1449a8839066e0c44443888312510aae369885508c211ac155811906960bb40058e331226373a1a5c6d306950aee5e282bb124d0d2e1a6834b19a6373a15dcbc50ed2018422a8fe7176a0aa438c885508c211ac17287cf057635946478775075231ea15dcbc50ed2018422a8fe705522ed440c871910aa118423582e50b661d743a883a91f0e0d1463d8ac112860aec48888c911aa189c6c68afe98f73e1c57a8c5b948a082c60bcdf71bad2f163b4806108d60ed4172420b98be082c829884a976b1da4030846b05ca1d9c1da814c96cf2b340134719856a1da403082e5078211aa306c66b0ce602f4306406180c20b941da8718913b24fc49c8da08deb220c44e86f513dd1c6603082e507521c62594c8c916511c663a587690fd20b943b38719029a1004030875d0ea20aa45da80551d8a250c40b8acd0b661d743a887690e961dd46488c95191e38e47348e3f16ce261a5dac943102e2b342d987cd0d12324464a8c8f1c7239a471f898711922d9e46a8d7b14be070654789930381211e1e082e48fd33714705471985ca0f0403046e592e6278a2c3c26d19b61aec2f4440195ea305c26c8cb880c30b943b387690e96161c3cb884700c222fc200888305be0ca478d86e5112e22645108fb90deb1d142f4440180c2161c3b3874b05ca1da43cb884716ce1b641a3809d117e1fa419482db1f0e1bd41c887fd019a25840b18bb5058a23e484b88b7144210044dd871904d52ed616284d68fd30d1c03285b306463c6c6ae8eb91696100c47c8e010d121fa47bc4b67917e0cc471382dd05be3c6c6ae83010dca17c42f985bd0de6162a45fce4f01460cc471382db05ba35747c38de120762222030c74b0ed21d9c2c38797176a0b7416f8b67178a028c71388bf084e0b9c4f780610de6412c2f7858b0da52f161d782e496cf161c5da82df05b61d2c3b487670f2e211c1728e8d14422bd44dd86f30e362d9c71390c90bdd2ed63b4876705ca32d45b3c3af01451e5e5748e0b1d1a371473689d705b61e5a423c5870ece211c198814d05ca389c1d789e88b131aec2c449e985be0b7416d8f8712e6055c1c282be8deb161c3b4874b15ea13642ac8bb50de9211e2c38767029a1da4172874b0db227a44238af5058a1bd2423c74b0ed20b943b38587029a1b641d7834702ce055c1948f1b1aba3ae45a58e01018e2d9c28d867711f2225c510884713dd2d9e2c382e50ece053436c82c513d30ebc39cc10909ae0d1c0b381571c01161e3b3876905ca1d2c39c89e90776161a5a8cae91155161e051802d0662389c6ae8eb906022d447cb83ff113e00e44dd85870bdd2d465108e7d15d227bc37987450be217bc86686d293d30e8c17247398ed21d2c67c86908deb305c26c8e210ab11a2640b884e836f42a40db863c8cf717e45148c7918f6346462d895f14be19c4251881d12fd17ae13389e907b516fe03590368b031d4c3fd8f288aaf066c0fe446d85b61a22152c14d054a00b218ac0f501ca366a0dcc75d0ea2122a01fc47d152900b615a80a30d8e00b468f8199001a053409480c9019602c415480a9014a11b401f846b0d0232d46ae8eb9059e3e5c0dc88a10b1622244b98e770de61bd44268758837300340a685b30f9e03dc36385eb0be61d2c6988791037212f40d88c9119362f146c0835f094a0d0c5b341b983722bd481e403f815216cc3e780f7018a1da456988631922326c64a8c8f192636046df82af198639a467b84a50c7a18e42ad85eb0be617b43c6858d0b521bec2ab8581033e0c542b88c1b184a308c6bc86a1039615b4744803f0f323a2c40a89c917e9) (q (ReplayFast.packedGroup 6 0x9745c98b951d2a3a7c68d81bb0d6642c453385390c7a18e455a8a2711e21e746f68a3f027617ec685818700323b2a3b3c6f92066029237cc0c50c1201ec05485b3159a218c30bcd89216118263e687d9057117a62af8894899b275c2668833105a35b484986f8899b275c6c88a4314d61dbc73f44919b0236fc12d86350f3e08b2238ca95115a2a4a1b6c0810f9a2adc3998b09162d089603c90d083171bb44d38cd918321a846bc8a350c120894635407b80c201ec1e1818a841713ec75941b99df239d20c5c06100f6062c270407b80c201ec1cf87690ece062c35c8aff00f71da40c5836d00c21d2c49781b915ba01ec1058a431482124460f8e7f1bae2472105cadd1bee375c1058deb19a20f6a105cadd135a124473f407b95ba0f6423883450a4626a47468dd700f506e6497876903160db456e81b90ece1d2c05185e90c2e37ac2668a45068a37dc6eb8ea104160572497c18b1cea0eb4030400980120b743d2813486db062c1b6892706da2bfc040436d831601843b3876906da1ae4481c39f1ce90db60c5806107720efc3b489dd075a1d9c0518751099a0d146fb81b90e96100c4888d5f06560db416e8de10c4e3c94133849311720b1c2f7858b0e2e3e6a47dcda1139a30523a8c3db1aee436235ccaf113022c5210ac0e921b9062e0c580810f9a06e434b87690ece018456887510e96085422283b1077a0e943f389811bfa16dc344815d1922326c6458d811b7e3a3c25a8d670a9213ac27b86b919a61d761a389891d411ae62f981990ab6036c28f863504ba00f448142158ed21d9c0c58081037201843ae87510e9608541db839f014626042f9855b0d7237f46d246b989661f3434b8ad10d12324464d8dbf1c72330c476863314ca036c07b8a2d03323f048538c48842b062c04087cd03721a5c3b4876700c21d743a8874b0d720eac05189810be22c6c2c688170d1225546488c951b023b34339866b025a052c0a481991566322c06d819d04291ae60c580810f9a06e434b87690ece0184568875d0ea21d2c47d8d39192225944978b831c161d2c3b487670316370c03081b915a234e464d8e8f192238e404087cd0eba1d4487786b913121dc45328d5d07261bc451684eb0e8e1522705c7690ece062c3a587510eba01840dc8ad101021a5c3e688fb1a72324464d8cc31b8625944978b83094612bc7de840521de26247058d5d0bd6071c59a49659b860204611848b145617dc4b2492f99de06e43a587690ece062c6e1881700c22b4469c8c8f1c7e326c66188fb01021a5c3ae87511c16262c4978933166a13f40e390471c49388618080911c4d382e3b4818b199137e669b90ee9b8737f487786b913ae3574746846513c134e604087cd0d2e217c344881912d624cc664d0ef1807119469b48fb8ece2604664418b80c21d9c0c587cd07860efc1d683b90da633223a3c43b08622a9239fc7dd20210d2675c8c8684833524601850c83170d240308ad103721d9c3b4874b07860efc1d683b9014617a465c818b0482099c8088cdb11f60e441808d5f1d720f6c6ca848d11f222642f785bd0e7e1d1a47dc345070e35dc713424180c22b441a4818b0e961d9c1e183bf075a0ee43b48cb9014617a42d981b91032217c6488e391a72090425a84a3095e14f408a88fb1bd604046cac8f91b1e0b7c82d8d7691f7018456885b30372206442f8c8f1c7e326c66183490eba1d444a18eb31456411c20b8f05051602ec779424180c20f0c1df83ad07721d2c3b3876919722b441a4818b0b6606e440c885f192238e469c80a30bd229a44c98241068a365408a8e0105ba0b7c47c892902023c9447d8493060203640074d95858e018269cc767014617a43b4806115a21d2c24e8a691326090416384ca83171d2c3b3806107860efc1d683b91972332405185b303721d743a8812d02ba37840a9818b10320b743a6885f0656324464d8c951d720e146c08cc31d1e3b34700849d190e152427e8cf91a7243a267cc25903de0a121a4c5b300c22b440dc87670ed21d2c1e183bf075a0ee405185e919920d240ae8de10316206416e885f065632441c28e391d2238021a4c3c3077e0eb41dc8cb9014616cc5688cf91032217c6488c8f1c7238fc52f8a651326127425a853d048204541a28e0106920b7c54a88f91aab37ac0804cf99972028c56882672022336c64584b514ca346c728868910be375c4bb88091c9e0b7c6bb832b068a0c0444c8e010bde12342de87478e8e0a6266dc51f07e60c041b1839099931d9c05185e900c233240cc81150a3e0fcc16383011e2533263b380a300c205746f0811105ba0cac7b082c7070a132c7004cb981461b4c7d8890a978b128c2578aa4976b0b7c6eb441585ba1052174c93f1272246a0dcc06105d20f0c0dc49659b7e18e4319896513b336fc71c86331122297a4b2c0e90ae12586447888d1c7618ca426c4a321bd211e6ae84028f4f37dc4b944c39af2130a3a6c42d088a1b647f845e987ae0b6c7b044278c461e9c3a642419aee0f6c71384271441089e87885f083731d9c11390f112c21d9c3b4808f001e02c44238227162e2bc43e686c516360ba4095874b0eba1d442f4855b03720904426884f1012206c43589890d1d21366488dbf0c65090604786c50bea29cc3c889190482162c34586870de6213443541b98ece) (ReplayFast.packedGroup 6 0x1ef42e285c711b1077e33e8efb01020eb41078295001a017c5678eb71e2e210c84b8d5d13be228c7238829128613f42a481df085a10c421d82dd0dca378429d8f25016222dc2438a29152a348c71c8a6113261db443b8a20890f234c681863f0452086c516848721953c5e77d800d052a20a4040894309fa2b3c64d8c95191e3a3c7668f119c7e152454a8431087628b47de8d491886339c3de4eb781020eb477d805f0cfa003414a84b50a7a1f747238f111f023ada789c2dd06553c464148943095e128c25a8acf041e210c64d8c95191e330c7348e3f152e2a545148a2b14b6261c4638d0304462e1c782828b028208aa780cf810fba3ade6aa8de1012a3ada421c81900f621823decefb001a0a54040820f09fa250c4148a97152a28a451587bd0c190236180816d011a396c1a28df71085329e37f82290342329a171c4651e0e0cc46ae82e311113be616e8d329de725ec2328d771aaa132c1a2816d02ce1d9c7004ed79aba3c9219ac3470a750a5619a8295055137d666f8ed68ae73c6c76a43359bea0a5419a8d7086e302041078d9b0ae6164c2e8433581020cd446e8acf052a00341b8820f161a1d947798c8b0fa206c469d8ca31922325427589bd1c7239a44c38a65126a250c5138aa69deb01bc7e34ef3852a279a39fc999087a35d219ac081075a020456783b90cfa0a546b8800d01020cd403d873f06ae32547348c911c7236044a1837119161f443ff8ef3041e261a39fc15d1f021cfa14acefb052a0ab276ac543072139de6c182288dcb3c6c713429581020ebc77d80c500fe018473b83710cfa0204107802704721f440d883bb1922325478d8d811c7239a46139075052a23743db86e51e7a261c36bc081127229a44ca86d68dcb020410780c500c2009c0d88c9511ba39a411c82f313c50a5633e8efb1cee0204062802707763c6c11c851b00c20dc449286e51daa383c57481db1bae0a548178b4a9dab083c0d88c911c7236043e887ff1daa3bce469886f1a061dc45348a651712337c5168ed786e6074276ac943041e3ba40d84ec592f605bc6aa4ebf8776135a636c74711010dc61b88c6d05513a1e46e83f698db31b464583719df60ab477d8081171e02041b88efb1cee12f43e883af1d0d3af65698e9191ba13a2743c67d01022b4c46e80c51d0e24d42744e879e36146c7cc83929d072ba4689437181020ebc77d867d08d6031473b8081004e146c25e8f1b1c4e0ca40f482dd001e1ff40b48371072139de77d829e9ce7099c1604e6387d2283a72dc45708c60f6a636c4b118d919f604083bf0cf932165348a650f3a25fa3dec58f0b22274a33ec7bd0cf929be6e28af514de3f9a576cb6903651ef63de8e2901491f2e10e8c688f7b03140408061005e1ef41d487ca8f7b0204566808311c2083c2258e29001a3b4c40c8c95192619145768c2719ee163c2c885db141e008c642836112721ef427447cb818a00bc0408acd00c2020c470820f1c52003440c88610c8a324464d8c95191e163c2c885931b0238e41578e45184e10d42ed8e5b15d2371415a843f0f960ed424e81191cc615623e5c7d101022b347b687ca9cc703142168855040611d43689085059e0c7a72dcacd10c232547348e1d9286261a44fca2d045100be017808087ff0ffc44f89ba83bf020456784b50a920efc1dc842d03bd382e66985791bc206626dac25b04ba0b0c7bd497990422a3a1a6c6bb001a19542f285750af222e44bc834c9b1300341dd83af1ef9360e49b893d1235113e4eb844f0b75357e16d83d71ebd334626e855098930c8c7924b67954e38740f347ad84ba096405a847f0f36288a2a3caf52025076e574901281cf36d443140dd8fa204ac07380dd018a2b4425a8863192236040be825c81cf1f440958e4b192606c44318fef0f5903763e8812b03fe037413e86791b06216a06ec1ff008a081420587d10256151c07380ed01ba366c6418081000e3b045c28acd03622dbc64881db1b0238e437782591cc607422a3c1ff040a102c3e8812b16ce360464881b110c63fbc2a381ba96cf011412b825d017612a425d8ec114462dd437781da8cf302b4137825684732b645b340b395b22b045668ad3016619e442982388e133efc3848ebe95ff10fc21a8aa4956f16a44f64a17895224be10d825a906b0a0c1438147104a37a23b4c8250d3619c230bc6951f7a288c39285fb21451826840833087c711b419841918c1206443b483b715a210f421d83e3125e263c50b43e38c120f7c1f181910ed20edc095861715a21f3421e892f1069299e0468ff2939b3fc400748359d0e2c6a3b4c60903222b443e6843d08760f7c1f0805f216234745cb883504ba36ea21cc81910361b345ed41918c1210f421d819108721da24d4c82921a510e630483c3032310b4304843b087a10e40c846178c1210e421e843b085a185c497819195fa06441db8547142d25963ec825c832336140c8492f8c1210f421d87690786182230bc609087a10ec30b891d87861da2416c01901091da61dc805e8c2f182421d89e70c120eac304843d15a210ec1db8a171bfa10e409587cd07ba1be430b86888ecf0b7400746f982de25b4808460987c60f7c06284430c120ab40dd80c500f61f342d98acd1da91826062844307c60f7c1f083cf07ba182437c8b010ece3e1c15c80a501da))) (q (q (ReplayFast.packedGroup 6 0xa54040820f00ae02cc09d817b08ee02b40c38b5916b636047258e8519ee0b0c1b08b4b080a1af4317805911ba2b1c3b58f3d0f6e410477a8bfb147636d46538255024a30840ce8cef1fca354202cc67d03be114428a8f1b018a0a5449289db1c1e016476746bd815a083c09d807f030e2d646c082c3164e33545ab8e3f1aca2ad44a1882916061f8c35e85910b2636d43eb81251a422a3c514886f130d0d8614a80ad0102083c09d81df018a01fc0c38b591b020b0c5ad8cf71d0a392c33e86d71b8a2bbc0ed88ab11ba2b1c3b587b7085a41047c88361141d1b5e107813b018a01fc056818716ae38fc6b28279156a250c58185910d7a20a409d80c51602404c2758f87165a0a2454b83dd0436088a23bc17b03be0ae20bdc295016604ec0ef80c500fe02041078acd1086326c1198187015a135c23b40b38cfa077c78d80b302f625ec1b38dcc8d7b2b1c46e80ad00fe083c6b740b3816619f40ef8f1b0d7a05ee04082950dae02b433e81df1e36031403f820f02f6061c09681571d3a3e3a0bdcbd5010205ec56388dd041e28125eac08102f60a5436b80570cfa077c78d80c5126a20e46c38bd5183b24dc3b58ac711ba02b403f820f030e2d645ab8b5b1b0209e47258cf705862fec08385630a06086c14181ed04a91b5e0ef82b9016702040bd8ac711ba015c05990971146125c36b8733192238e47ae8a69132a3302059c1df018a1dac0408ac711ba01fc14a820f1552324471c84970dae31dc5348a65088610dc4ca8a2d1ced015e33e81df1e36031403f82950102083c24e80b3015a12ec2548b6100ae04ec0c38b57164e09e46b28e3f19aa307446e8ac71b2e2bbc4558d8705e620e26cbc9431b2d307609d80c5041e11ac5a88b01156a250c4148b03202616442758b2d0f8b088c54b40578cfa0a540ef80b316c2127478d80570d7b2bbc4bd88ab1072361a02bc1df018a0204107867d052a01fc0598b6102f61dac56388dd0d7a12a425d80ad1e3630746cb8187025a04bc0ab8e9d1b0e0cb40f48eb7086e15b45528c99033a3ad40088daf001e362402b87c49d6b09ec75a81fe9d6f2b1c2548e891d6b33745be47c58d1e1a2c08585f50df61f143784daf839231c434181fe9b2f2b1c5024c1d810219f414a81df018a02cc0bd84a909763c6c49a88391b0e158c5eac12d02ae0ca22b1c76b158e2374056807f041e061c2b18b5b0a0e2a2c67b8229140e26546c14563926e1dac56388dd015a01fc107818716ae2d6c13c8e8519ee2abc3db8107086e08a46c189950ac6365a5b0c2c5018902ce24e81df01660ae423bc295027619f40ef8f1b018a01fc040820f00c2206456688611936325484b8233184e061c0bf81c508ee23743db86d7003e24d44a180ff023a3dcc058826d1bbd11de489867d03be3c6c0628295010211ac3ee86e516a23e1c0f4826d13be189a059c1df057202040bd88dd016611dc36bc1df018a020424b84e888ef020405981df018a018424e817b11ba19f439c8f1b126a20e46c386d709d611dc6ad8559001e2c1400884970e6632546498c2719ee1edc5018a0d141e104c4cc8f2d1fc9280e0628437088635246d746d7926a0204059817b03be19f439c8f1b018a01fc14a820f0dae37146ad8c1d001e004424b87331922326c64a8c931c7208cc6618c2719ee061c18687b716c22024407836114052d860ef80c5052a0a2c14481c5016a03fa36bc67d03be3c6c49a88391b0e03140308081093a01fc14a820f10362c1455485591922326c6478c931f0e38e41578e3f19ee125c36b8a5f17aa264c102819b0a411b5e5408a5916c105ee33e81df1e3611ac0bd41df81020ee40ef892686e3019474441df81020ee404083ad0dae12d414a8efb06e202040ef88dd15aa003410782bd0ed6112484b88a31d6e261c66b8ccb199e0abc7478d651d0a33dc7c885491dea1cfc5068dd109ea13bc11486470e56209475a4eb78cfa3bec1b890971aba249448982bd0dae24d475b84eb1c260e4c0c683651be13ade0ef84490ed612d414a808111ba2b5477d800d041e15246068c1104f2392c7428cf71f223bd439f8d751ba222746118d9b1fca05042e8866505fd1b5e77d8e4706e33bec0ef8eb7082e077c04087651df6003414a881915aa083c4308c951cd223741b889868127086c50b809304b10dc63e881df1d6e10cc04082951df600341b8881915aa083c3b28861192a309c64d8cc3192238e446e8939127e03043338d570bae006436b4eb786e202040ef87651df6003414a881915aa083c4308c9319ee1cfc64a8e6919363a3c46e85491ba213d4277822905d2261a20bc4491b750dc604081df0eca3bec006829510322b541078861192633dc39f8c95184e39a464d8cc311ba128c2a2853d141a409c6e88987127224fc44e891b184608a420b828b0282199c1b88d570032175a46ccad509fa250c54b8a951f7633ac7f541df81020ee40ef404f838a01bc2c9804e83bf077c49347bd9fa640aa0efc081075a3bec33e81df1e0118fe6f080950dc9077e75b8081159e0a5477d805f001a083c27e89431052077c4c38cd719963a3c6b28f1083bf3bec040820f052a003402f8acf1d6e3c5c42190971146391c414894309fa234c0ef8c0f181a304471c8d651c7e392c7e18a95145228b4681886f110233b462187470c1a) (ReplayFast.packedGroup 6 0x1aec30986150db2373a055c08101560c5c08b83af0149045e04080ab0746249c05580810746045c00680ab062e02044a385e50552052c06280610b6606c464a8ecd103219cc2c683a902320c5c15480570da600342858ae90156020423580a3066a32347278681169613444dd830505ce28722f2c117062e0ad201ac07300ce3a5a018cf97006a00c41354587814637ea285c1170a160c5c052450b822e00340558081128a015c2d98ac1102e0c5c062850b0a12052c4218c9b192a323c6618ecd1c7e0a2c1868b03203e071c0e288b12059142e18b811705510c5e04083ad0155045e7c980aa81ff41ec08640ab862e02041dd80ab01fe045c02b83170f060204265c3c108c311ac3cb4117862e020408b8f6e86c31cac0ef82fe862f03fc05580a4822f02041dd8116855738fc13c8ced0452086c5168287039238920efc5070451045e71480ff01562c0402b87830d9e077c2358f1b0c4a39f419483ff062e331207fc6431df6192402b80ab0f0632e2055c081022e02ac5588acd15820aaa055c11701562bd407f82ab9b8a29bc4298edb0ab242346eb8a130e3d03fe08b80ff0156249c04085b303be03140068843192a3b341da811701fe02042d981df00ae0aaa055c0810b66077c08b80c501fe00344218c911c720ad43e880ab097a29a44c9836115d20ed408b80ff00ae1b4c006846b014638847138e1b1ad635742de81990bda15e46f04361815602042d981df022e031407f800d108632547668057076a0aae23580a31c4235ac14a40ab81563e0408b80ab15d2371407f82b50fa202042d981df018a00344218c911c72015c155823d8ab236c45a584d11a62276c11e42ab95d2015c1558461142a34c411ed031154d02ae02b811701fe047c15a87d1010216cc0ef80c5001a210c64a8e6919360abc030894306c202ac0a0823d130e039c18d8a2d1d1108f62548e890636261a055c0ff001a02044a18057022e047c08c8c951d9a326c66182b503be206436985b30ce217d42658e3319a6022c6f0834701b2085c14484eb0156189c750823d110e1eac2f244cb81fe046404085b3052a077a1b0c08106130c744c342f39812326c6618c911b020314032806d00ee066411a812d04320a241428f0b0a1607ac2548258852b015c369800d0102066409681531606382c732411f88d622fa07fc1df022e03141628081077603fa08ec9db1d9d03fe04083c10102045c4938acd09ae077c06280610b66015c2358f1b0fba0a545a8868106523e1c40c813b1086019436c811d1922326c64a9097016238e411982af19863b3445188b7092e061c72e883f02fe070c0e281c91d9e03fc2d183db003630a423a82052162352208bc0810772045c77d81df01020b1c184411781020ee477d8081077e045c02b86d30146242c3ee875102a637841a284cb1c160b7408f803a852b015c35d89250b0e425c37285a9105e1b620efc1df055202041dd81df01020f0428d80571e361a045eb86d883bf02041dc808103be0f0c0ae41df8102015c77d86d3023206641df80a280b30eec00640578102015c1d181df00b2029402c800d0cfa077c1b080c5052a020410780610d7a23745698843192a324c7348cf70dae0bcc09ccdc511ba11dc6e38139019e14ea23bc42d08ee361a36bc081041e0a540ef80c500b2003435e8ad31086325473488dd1c391af61b081df0cfa11ac35e8a6f16a11af60ef836115ea19f42358059001a0a5440c80c500c20204560894306ae323c71f86bd09d63e1c54b89ad20111af60ef83610cfa11ac02b85471fce135475c8921005511de6318a0c86c3015c04083a303be016405281df018a11dc3b58081158e237402c800d00ae0a541078843192232546c08e391cd2309c4c38ef506c212f43e880f101c20994306cd9b113911de0ef8059014a077c33e846b00b2003402b80c5052a02041078061159a210c40c8c91193632546c08e39055e3b3473484771b8a2ba45a882b5093a1f4407880e114d229944c9860d130e234c4638e7d1c361e2c37d863f028e366c670886f06e6269451790b10ef6080231fc6710fc634ba306ca27132624d462f905310961adc73e44778102083c14a8059001a077c0628acd108632547348ecd192238e46c0881900ae250c4c38361097a1f447e180f101c21ffc4378c431b36164c306436183be0ad2059ce13110a220c4be40599686015e02b8926809b40fc2848ac1155e2a541458bb911e2071c0268d0e80af015c006808100b2251c0ef82b5018a0d8405981df08ee2ba43a4909688ef015c006808100b2251c14a81df0cfa0ad408c80c501660cd41b0ce8701490cd64a382b5029611ac05281db103221942758e6d19360b6c5988e0106660ca417883808167015c006808100b20a540ef867d016602940ef80c50102237402b800d00b20ad44a383f6816720a455a8509018a0ad44a3814b041e02944328c9b192a323c6618b311d9a38fc145903f061a26a45818a95152e071c2c88a2913a601346784059924e19f40ef8f1b00ae046402c80b31b0e05ec4928e0e82f737840c690fa816720e45da86d080b305ec02b800d03be0a54040820f00b22374059417b80ae077c05240b392862ad40628ee91085016633e81df1e36015c23587dd0c7e3e1c74e8391066a1d4202bc081075e249c0ef80c500fe)) (q (ReplayFast.packedGroup 6 0x1b3c489909712ee35742858dce80b73ae487d402f810200bc1da802f01020e8c090805701460944059805b022635ac6f083010e1e383a02dc0b3027a0484006881900b6015c051820d010202ac56985b31086325476686d3033204b40a98de11c16004414a828f00ae028c36980b6852b2064128808101562b4c2d98843192a3b3464d8cc3192238e46c0807b005e12f43e880e701c229a4132899905fe120450182950ce219cc3ce88f108a50a563e8802f097a02040558ad30b66210c64d8cc3192238e440c8939127e260c06084131cbd0a3e2fa8e650cd902de32a8bc3016d02ce09e8121001a016c128808101562b4c2d98843192a3b34017828f022635ac02b80a31bc20c0400680811c421e3c2a680b2851f020409e8057014616cc14a42518c8600ba106c081005e0ee415a41859dc219c20bbc0570d760cd432a85750af215dc170868b0f620e7209ec121005e02041dc82a882432d0c017409180ae1aec19a868c81170a3c135405d860235742de405b805e02041dc80c480ab13c4552402f810200bc08c83c1005e0464090805b018a0b14017811901020ebc02a405b805e3bec08c4055821a015c048830102d23c1c1338ffb072100be040802f075200bc04580c500c2016c49a8317010202ac56985b300ae017440c814b10c2324464d8c951c720abc6618ecd1cd219c4339858d1f261b4c05182b5207e249c84b8d8f00aa33ac45188bb1b0e15342a985f10e220614195878d042e087410c83650e46126c2cf8a270086297c2d18997163901760458081005e0ebc154402f81160314030805b126a0c5c04080ab15a616cc02e88df005e2064795402f811600ba02ec08b018a018402d8935062e02040558ad30b6601744928dd7102e0d5c6488c9b192a323c71c8cc31d9a39a471f813d02761c8441f849702ee11746c38f8708ea13141a28927212e261c67588a3030a085c24d8a271b56297a0c2c0ab00ae3c2c14281c5039229dc478860312fe297a0bbc05b00ba0c5c09e813b011603140308081124a375c1ab8c9b046616cc05586e500ca061c056892709ae2c1484b85591a6e3e1a09ec05b124a375c0458f1b015602040138b05027a361c74e86d102d2105209ec51b1e36015c2ac857302c61b64713408b81020efc77d805b01020eb402ec0570da6028c485838f1e26378202dc317010202ac56985b3027a08340628843192a39a402d88df130e0834045808100b60ea402b86d300ba0c5c4a18dc502ee054c669818482ef015c36980810332116c669405b924e0c5c09e820d018a018404080ab15a616cc4218c9b055e022c02b86d301460ad46618819121604b4128903f192a3b344a386730ce20bcc46288d100ba1c442f8878d0e460c4439d8b31192238e402a909711860bc402d817701623a240218a7711e623c4301838109fe297a188c0ab00ae110c21b856d154a30bc44085a30c06181c0e280430f790bce04080ab15a616cc18b813d041a03144218c95011609444a38cdc841b022c02e8081077e0eb410642a3886a16b2128c0570da6028c4858f1b1072361c0bd420d80ae1b4c051890b02a6061670585ec827b022c04082a9077e015c36980a312161f940ae408b81020f040408efb075e0dfa02ec317010202ac56985b300ae163409e85f500ba083436982511032061447f8c951d9a19ac3368947128604b40cc8cd30116035c22d8f250a522304188425180ba08341518080841b02041e0805c82a3035c0b18f2480bb04f402b81510da6028c485805d01a2003c16e87a5212d0546040909711820ebc84b8efb04a104f609e8151041a16244939097124a228c46080ab089601ec04088df062e2b4c2d983bf07520aa402a82b510323b4c72f892b193632541578e69130e24e44a182e91102383c67682f3025a3a9c2d6c39513a9162604083c10279083609e818581020efc0624151810204f402b83c10da504f605580570b12244c84b85ad118216c409e86d9001e373c713857905ba00ec32a9077041904f684b88c100ae162409e858d062e02040558ad30b66178c051890b0a1604b40a88947103219cc6b28ccb191e261c42183ad0309178e84b88c1027a02041d78081068e0f0c6e64589827a015c36985e3212e23042d885891e26003a2c4c081075e142e1a38f070c1504f62c68317010202ac56985b300ae205c4a185890a1604f4051890b025a19cc78688fe827b142c18b80811286205c2c680ab15a616cc02b88ff192a3b3441f8673025a04f480882db0bca1b6473345e5862e16340408943102e16cc0558ad30a1623fc64a8ecd0ce604f40968347212e2304792450b8b120c5c0408943102e16340558ad30b66015c06283030a16242c4f3812d214e36ec5818c5d1aca3b346618e8f191e349c04d835710be3acc12689fd0a91162618b80811286205c2c680ab15a616cc02b86d30bc6162447f8c951d9a20fc339812d027a404478d8f068b13015c369850b8696020218bc081001a0f0402b86bb001a0c5c08680910b5605ac285868b1d76162462c88448b13015c388450b80ae1aec721416b82da34140b54317862e0cd66c48080862f003405580570102425c2d4867f062e38b439b83350f1a0d2e1e180c4866b015c35d85750e22405432a431780ae425c2d486bb022e29e41a58844860b015c2c4411780ae) (ReplayFast.packedGroup 6 0x2c3a056c00d0fb20a82055d0ef1aba228c48c87e101162d7413389f50fde17ac06783930fee101461b833306ce0d946ef832917fe00a4216841f0ed6230c2c685b90e4602ac05984af015902ae00687b90fb20a32045c00d0d5a02ac03283cb21de262c4518d5d01161ee408c86e315a2200c6f9816f0df2384c79283d507ba34dc275852d13be10b42318d3b06da27ac3b282f30946326c64a8c8f11860abc6138e3f0b1a080c10285d31f7e2d8c60c8d791452270c0e78a93101a1c2208cc8710115044e059812d026204dc70984eb022615240be84a31a5a311c6258e3f1d0a33dc08c82ef05c2282c52c8a9085df00342fc8a2918e9046600689490cd2199c4c6855d0ba5044e0068c0f182636fc85c82ef1a5902ce00686ad05e61dac08984a3016613dc4e1830501d2046463c89491452349c54843058d5a04940c34119801a368435680df042a164c08c42f3801a1dac2af8dd11bfe39e208cc00d0ed622040e5820316fa2dfc7668c2719fa174c315855d0cda207470640b3801a044c251876b0d5a2f141148ba901fa220479380b301d20b4207ec0fd0019044e08984f70a92303c71c8b1082271dac4af80ad1a3a164c1578e8f0406352c2a440fd929219ea059c00d0abe235c6e88995112a33d2056c00d0d5a257c08980b31a3202b42a488d701fa42e2045c00d21de35744c583cb0d5a04643e686e302de1be47098f251e8234dc78184eb13be118c69d84b50115046600690ef1aba228c4c5898f079602ac03286ad0d92025c32681191a6e10b423284630cae1dac15080ed0fb212d40928187025a04dc709829309d60a567518c50824b00345ac8b5b1b7e392c6968e990525046600690ef1aba228c1e5806504ce27d449985eb0fde1ff41c9840505ba00a41b38329051a107c07687d9096a08c40c38fad12bd044e00686ad0226061c5ac8b5716b636fc6b28e851a5a18a43374113801a044c2e98c35186638e46b2895f0c5a19ba089c00d0c5618c433789b71c723152059c6ad182602cc74a818681fb13c45458a85154a26645058cf71a2e2982059c00d181e304471c8e8512be18c42e940ad8bb230ec6138e8f19f615245458a0c8157015c13390ef131602066ef8d5d06ca0e4a02bc2db005f377c877400d810200341d781250fca003200ec76311790036017801d014a02041df800c806b0ba4269400d81020ee400e80570146003401780b3212e24946b9886910ee357478380b6803b02041dd8081001a3bec1e08f8106fd0036017801d014a190c0068926803b3dc4006c02f001a007432180a4803b2d0c006c00d0102250c0558abb0226015c0178035057a02b4414812509fa12d42248549181e30346088d8104f238fc7258cf718e22a5c54a89c3145628a400e89b911a222f4324874b1971007605589af145628b4089800d015a20a47e881191d121d8c37f90471c2e067c5a0801d01f90466089800d015a3f4408c8057005e1b3c032801303323c540968172824b00bc05240ad805e35c201ac00d010202ac55d811300ae00bc367869b052a04ec05688291df603141e08f1b006a333466b8ccb199e360471c82331986359471f8cf70a72061c41f832f00ca01cc2c6812505860bcc18288c511a2389c2f88f831b0e1d2c23a816513320d82182c113058600344148081128602ac55d8057195636d43eb8da3151e295c5044125801a20a408984bb09520c143ed8ec1050a366c0e48605024900d677d80c5001a20a408980ad02761a6c040894301562aec6758311118a00d40c38b5916ae2d6c6c08e3904f2359471f8e4b107e0cbc18b8f83015e140c2838e53022602ac5148d7b12361d5c5fd8228862f003408980ab097612a418b8001000a07142ce83050f321ef459f8ec0862f044c25484bb001a20a4040894301562aec02b8361000606743c9873d14521ecc54a8c2f216500d604080ab001a044c0568abb1df603141e0806500e6019c713832b085a361c1678475062e266425d819f16820fbc07f8b3b18aa34745c8832f14c20954478821900690c5e05580810622231400689430d3633ac77d80c51052044c056813b060a3ef411487db0e561c8462a8c5d1b02419c66182850392049609286b08623020400689430d3602ac55d8986860b00344148081128602ac55d81130a0e270c17f9019152d0bce08980ab088610dc0fb81f10fb6408c12a42e1937e10a214acefb005e0ab2108c8391b0e389c194809d05b608420bbc1ef050d01661ca8ef119550036040800d07820162086ca011d1102464e1859880b3024401780571ae620ac3ef8177052a043402c8080852b00bc38c82ac8123015c0178091123e20c42d383350cfd0a3e0fe81ff04a315b43ab848a812300345a18090841b27cc850413d84ea09dc057412183f207dc45e4117850a2a3414140ff858636dc7e1409181fe02440908116821b1844017800d00ae1b3c08685ab18b21a1a07fc057005e1b3c07f4121805e20c409e891f0241045e08b8057005e1b3c1a68655060a177c33f4165941629845148ed88123045c01787f500ae1b3c048816510d61b64704417780ae00bc3678d730c220d3432a85dd0d0d044e089802f057104f6682800c824300bc02b882b1ae6045c0bb4113805e02041e18e46816f37ac6eb823118be291c525888913ca0f6a059c057005e)))) (q (q (q (ReplayFast.packedGroup 6 0x27e04f800c8c47188c006462197460032091c123001904a6094800c8c2f3abc00646159d6200320bcc1790019184e374800c8c231b8400646078dc60032302c6210019180e402800c8c0334b400645ff925200322fec92d001917ee498800c8bf33cbc00645f79b1a00322f5ce9300191796787800c8bc73c9c00645df8c560032076c0ed001903be077800c8bbb18b400645cf8c6200322e5c7d5001916b63e9800c8abb1574006459d8f8e00322c5c5f7001916263e1800c8b031f0400645798f760032072c0e50019038e071800c8aef17fc00645758bf6003206fc0df0019159e2b3800c8abf157c00645738bfa00322b5c601001915a62fc800c81eb03d400640f381e600322b0c56b001903a6074800c8aa7158400645298ad2003207bc0f70019142e34c800c884f1acc00643d58d2e00321ccc7cd00190e5e3e7800c86cf18cc00643618c6a00321abc63700190d4e3ec800c8533354c006421f8c720032104cde7001907962c5800c81fb00340598353024e03f473a41d7903a1e8454a40fd875600341a984b50fb202cc10480db0d5a075c07e8aeb107625ac29683990462289c153807f0ed611241cb81e5043e2e5468d8a64843f003429684b50fb2259412d819f042e11fc14c8241025a1044538818683af00341a980b3024e05bc4b686f90fea1b2416d868d019605e401740fd801a0d4c25a87d90166049c06d83d50a7e13c427b82f500fe01ac03a818101fa3ef45ba81d7043e193c4b28b8d0ff60d5a10fc6eb06ad03f600684b50fb2266407e8b91172a33dc68d8a631506282c2e78a0881fb00344cc84f709e212d43ec86ad04b6087c07e88cb0b2226fc5048cf519f638e47668a63150e19ca07ec00d00d612d435687d9013e03f42fd83570ea627042c78a0b19e619ba07ec07500d61ab42df8ecb177e36845c3833b153e03f210fc00d00d601fc35687d9013e253c4a48a8518de36845318b6f0b7e346468881d70bf6087c1b042f5801a13dc27884b50166036c35687d9013e049c2858137026214a47de8aa51a920f4c5d78bbb05ea0cec1b38b93172e109c85c4367801a1f643568d9b20ea0d9c1ab4529801a12d405980db0d5a1f6404f89990a522e445ca8cf71a36298c5418a0b14121d7c3a988cb1af514a600680b3026204dc27b84f1096a1f6406d896504b6069c7658b87045a1bbc1ab450b801a13dc27884b50166036c356818716b22d5c6c08e3912ca142c2a985291f7a2dd40eb87fb0829154e00687d9096a360412d8e39000214a430b86ed0c9d14a600687d90d3d142e0068b5b1d0a1f643b58f3d024913fe21684c59c4e12066ae90ee86c30d8474f863488a7003403a806b096a1ab43ec809f0a92303c6088d811b7e33dc12d8453120a2c62229c00d0fb2253c4a48881046a17ec10f86350b96173445e44299c7e1cb43fd44279196253c2c89048882b00343ec89b687ab02cc06d8353072e0a9a1ced0111d42118c1a38a66872f003425a87d90d5a01fc3b584490a92303c6088c131b7e3a1474a8f3d030e04dc149435387560d4a1bfc75f132e374452f8a0b14520b821b6c00d0f821f4c52d86f1072e2a421b3c00d0b1e2dd46cd81d70ac216021b0c94f12921fec1824353876e0d4a1abc00d136e39bc58c43538166046c7c587f706020da479289190fc10d3626c81da866b0b5c5d38b84816702cc1d7832710ae02ca193c3ab01650c5e03f807b04090c4631e800c860b00342af855d1afd081e006862d136d073616d8cd0816702cc0e683bb029f003428d80ef03760c14103800d053e2be415687cf018a06ec3b5851b0d5a361c0a7885b0e66202455e896b148a317a0a7c00d085a0ab43e780c503761dac03f86ad1922326c64a8dbf04660abc613818704063e44022800d0ed63c9c0a74305801a031403f80ef0d5a1dac32b82ad0f9a38647938c91193632546df8e3904660abc61388ed0c72061c2b080bd029e04dc02380450bb2080c4658a011c7616120a7c00d0c7202f46418b53029e3cf458f428d9d42384c1a98a24840f3c840eecd431bb107361db80b280c70b6c16e806304ce1fdc7fb40b3839a00a4059802680c73ae413382df05ba1fdc80883911bae25cc1a3838900c625f20e6c029016600340ee88f905be1b446c383291d720e1c0e641dd8a363f2408c867707261fdc75c82dd039b2d2c7004119801a0d1c1c4834506ce3e641b2800f1252361c75c889706623e341ed411396963ae42288ed481670f0c0144063801e22e40ee8207064e018a014c0291ce902ae4658f3d1bfe283a014c0290795022e3688d868053022c0148b8321de26246ae89df0726300c1334029801a02ac3e6808b16ba1ab43b287f91922326c6498e39055e33dc48c90ef0fc2228c6ae8991161214b47e480cf0726384c007836706ca04b40b780111bbe0ca4032802917fe10b418282f30406081406f80ed04e61a7c1468df30b72230c4de8a0b132e06cc5b18c19039a17e44058a2f18d502ae04580ab015b2bf45c140ab801a022c5ae86ad1232243487787e11aba02ac3fa816f0df21a347098f411a6e3c0c2fa8151084e13ac21680ad01da12d42a490b70c7102ae006808b12321f844c88aeb21de35744518b5d0d5a02ac1ea83dd05b6015c7a08d3700ca3804216846306661dac17980ad01661c8c08940b38b72) (ReplayFast.packedGroup 6 0xc0c3a947d7874e048c58483ab0616205c0958689191e38fc29e8fbb0a8a12bc25183bd1706324c67b8c951d9a326c1198c911b7e0e640c380650ea601ec03980670fae252435d83110c56223c45e47d7902e0e64759867313820ac23a9c0571316099c3eb43a7900641a43a98803018a048c1a980ed025601840548649192236046df8e39079612f407887010cf6099412d8f530f6615c424287a1017e0e9a401c803100920ae72c8aeb0735200e1db875302460d4c41583ab12d60ef441d8803061520ee076812b075604ec40c883b10bd20ae1d5896b0a5a0ef4415812d108b1204709482b82461d4c1d583bd025603b4415807b0c9220ee64d82331063061c417c0650fd920ae1d5852d12d60ef43eb47538e921d4c402caeb1cb203ea3a9c3b7075625ac3a9830b0fde01c4401c08f21de1fb46ae85a90ffa2a6446147ef8d8a43c435a47538756048c1cc812b0ea604ec40c885f1936324c11982af19ee0ef487788a30fda019418186d91e86061c22480b101d214423f6d0ef1aba25ac7838ddf06ca182a3a9c3ab12d614b41de8fc921de35743a947d7873a0c0c3fb82dd005d0c6618c90ee82471f5c27081228fcb351470947df8ad219aa3eec47303b91f6603d82028f8f338c37889c1141a1f1c50547d78786048a3d9c8631b82087a2a7c3451cb5048e091854f075e1d222a7c54f02460f043a4454f82460ae43a4802715a60314030812b092e0eec4318c9b192a323c1198cc31d9a38fc2a7881902761c343eb80e90306435c3d947d7827614e40c380730f6704ec4a1883f065e1b942b485751d9608d46858c310f6628f4281848505111d26054829e8e1b2b8c3a4454f8f4e1ce436c870d0a9e356c00784030fab0b746ef470d89b61ec438685588fa706843b1820485cb0ba4114412382460ef409183c10fd9048e17283ab02451f46362808f1bb224543e7c5a90a61048e172812310ad0b9609184e105c9119e57b8b1485cb048c0548af90a360ab41728abd12d61d240ee8dd91b0e11746ae8a451fb6119a3e6c3971b0241d4076825d1ea6205c09584b7030e19cc338806703ee3b942c58cab099d12de07683971b02096c09581370262366c64186a11b422e1460d89bf0ae23acc23f849085cb031409180a915f20ab4172812b072e218c6498cf7192236fc165851b01da0c4410f8569096e25ac3a481dd1bb211dc451888f1d5912de0918af9059602a41568397025603b406282e510c632446df821f0aea1aec1888c9319ee323c71f8c9b0466360425b8f5304ba41d43e6818700ce07dc71586a11956306c44785708f9b0e5c83a80ed04b615d409b8663099e320c4e08b851fd23aca25bc0c515f20ab4172851b093a15642168d8708ea1f3425b83ca8f9b205c1cb812b01da218c6488dbf043e15d435d8c9319ee360464d87c300e6019c7c48c8319c23ef45c289c3045a397c50586b30f8f22344d347c3855e08cc0768187040a080c09b819d1bd2366c0e78fbc859725b41654123875e048c56a8abb15620eec3a44123875e048a3e0c8c511a23682091c3c30245018e423806306551d4e067800f05ba1d4a3dec0190621048e09180c5058a009a2a7cf870a9e26c2091c3c302451eee26f8c9e8f6b0b6c3c74123855a0eec0914753819e3dd2091c3af15f61ec43d283af09b22bec3d885591b0e37dc23a842d0e92031421380ed1286048c3a986d100ca01cc03382dd0806228c4e8853110e221d42f7855b03ca1bec38d8e37144e1ed46658c47130e0d5c46885690aea36a23dac8290276250c2138d651c7e20fc3728da3151d1ec67c3854d13611e9626c85591bee25cc386cb4d0805048e3a480c5084e03b409d812309d63e1c2a683dd05b61c3486281868e1b20a409d894316b22d5c13c8d651c7e0bfc5578289107e0cbc54b8001033a086c2b48da305c2172c294876313361c32091c74909b203142ac842d1b0e11d41a2875300ca048c3c7cddf0805048e16e83211efe048a3a9c8290276250c21380ed030e2d5c5ad8d651c7e392c41f832f0dca0e542ba8e890ec6122c37f8d0d185a2ee43d98a95038a43ac859474989b22e046e288ab1b0e29146fb8dd7169a426239ece6d0a9a3132395c0fd15fa02cc395812707562e0c153817913161cee499890d05c505e60f481788e5703f405983ab076e1c7e08d8f8b0fee0c0421287e105be0ca42328e731aed00364b0800c83230644006471992ca0032387c9d90019085610a800c862b0c5400642ed85da0032383cd9500191246248800c8e0323b400642b1856200322f4c5e900191ba66d9800c8d131a2400641b7836e0032372cda700190896112800c8d831b0400646858d0a0032211c42300191b7636e800c8dc72c8400646e19566003230fc61f00190146028800c8daf2f1c00646d38f6a0032367cb65001916162c2800c824f049c0064237846e003229bc53700191af647c800c8d7742a400646b39dde003234cccb300191a5e71a800c8cff253400645318a62003233ec701001919ee383800c8cd32b7c006465598f20032329d0b90019193686a800c8c93386400646438ca6003231ecf3b001918e6427800c8287050c00646379ac60032273c4e7001918d658c800c8c673f04006463192b20032316cbb7001918ae58f800c8c5335a4006429385260032312ceeb0019)) (q (ReplayFast.packedGroup 6 0x359471f82ef1a320ccc52f8627132e27cc0968a8f0616061c411881d0086367a2fdc4150bf61866076829e8bf7048c00584270262105415683a7192a39a464d8233192238e46df807b07321ecc2c585690aea0c442fd8987127e198c0c3807300ce3e243158d0d132a44647b645fb8016109c0918415055a0e6409883a7192236fc188807b0f6615d42b48c9b046638e446288d10f82245c6118f891a12061c3e485710046037414f45a9945a286c2838a968aab300423c87c0897f3b0421b8caa896f36842b889bf0df911e64a18427145215a43ff82ef14be087c23c899901de03b425f44158786002a1d3c07b0c910c6651f8cac861724e42b4866e83af0e64861416d8b16207451581d718d104c61a5800a81a30f0400540cd984a2142005c00b01520ab400580a902da034404780c5024604ac03083990c9232446c080cd01de04c4585896d0a36278c1658fc91d72003c47e83510bf6361c1ed889711360a7c2aa84bd0c31081e5148a2b0c1d05b600580a9055a048c06680ef0d3603441d3800b0152031403083990d121ecc6488c9b192a323c64985691c7208cc7668e3f19ee081c25e826502da1f32103c00b0e9105b62ba85690d36253c3318da11f12061a098c00b10ad03461d980cd8796002e1db800a814f1b6470a400b8262396400580a7019a34144b684b6819b002c3a740a7801604c41038d05014d002e09180cd096a0d4c07681311cb20e9c34d83bd01a213f4414813b001611242a48c0f18263f3c6c08e950eae14e46da400b89fa0eac3c283031f4e17cc0b68549085a299c71383310016017416f81cb8de607920b6c0ed105204ec27e8fe104321a6c6078c0d1826360413c8e9504ba2cd40c380411c45034606680ed024612d41d58131077a1a6c1a982a7089205b42a48c0f182636046df8e391d2a097483a82650342034403286d9030e02c409b8235184a15c418840d181a2015c133416d9cb22e0c27580d1013a1b643fb875c81a339640e58b828103020487740cd82623964066869b06323414185896d01a2033434d83191a0a04c4053c7d512da0c2c72c90ef011e1dcc20a85a910ce029c0b6868e8633033434d874e819b04c472c80cd0fea0c6225bd0ef0ee610542d48d730db2059c3ad4415a1de023c44187ce863303343a74207836a0c62066c0cd02620e9c091841509fa20a409d83bd056611242a48c0f181a304c71c82791aca38fc74a8b351f7607140e481c7096e019436c8187016203a41038235204219b225bcd05056604ec4148e590fae048c2f885f30b1a19b4103818700e612dc37d86e08ea7015c13381ca819b04c472c80cd0ea61fd6682830b12da0ef4068d0ef011e1dcc44185a91ae6219c29886870eb6034436c47d58f0a1dce72c90ef110616a43b94753819a1d3e09883ab06331fd472c896d02de0c62066c49d026239641d384151a0a0ef45c182b30e9e027436c8097068e0424700898905b60c8c79281bf019a21cc135474f9a0a0acc2248123095e128c72c80570faa1f5c2f887530b1a037c07481830e9e2ddc0d347d79cb221dc5c14753824612bc25185f10be616342ad874f188e2d5c3a947d5889213f420281c7138611cc59a8e27173a0bc45ec41a7845235e47658b63038a069a3a9c449027620a427e8d05095e128c29c818700e60d5c2c585751d863b2c6cd8b9d174208a45d98d29038e270c7dd82f917b11d3e09d882909fa09e46b28b35051219b40e3858b0aea39c2396c2151f7912de48c90ef0faa079220ac1310541072e87789890101069e0fe9087040504c61db83a702462c241cc812b07560c2c3448c911936323c71c8e8f1c7e0ef40e584b504ca1d4c20a84f109ee201439686d502460e640958689192238e41328d8101da09746478e3f1b7e04c4376858b096e008c1b041318262048c1cc812b0d12324471c826501da360412d825d191e38fc7fe8a230dd6069c25b472d81da04ac3968122882b0e6425a85490866105440289c11d651cb625a8689192633dc64a8ecd192238e46c08817073214fc27884f7100a200c338874f0b1615d47fe41cb8256048c1d38b0907560c2c3448c9b198632446df8399039604ec59a809b0ea6128c257872d038a071c1e98fbd170a085435d821f0aea08aa3a9c3a702462c241d5830b102e04ac3448c8f1c7e13f47dd8c9b1d1e324471c83990a9210cc4af472d874e048c58483ab0616205c0958689191e38fc0e584fd1f7604ec64d8cc301362cd41de8c9519220e6425184af0e5a037c0748a53170a2eec115833b0dde1bb4515858b0caa1c3c4c6472d8256048c1d38689193608cc6488dbf0732061c020821f062215d441641cb874e048c58483ab06160ef45c1812b0d12324c67b8c951d9a324471c875310761f5c0be80e901be048c25784a300f611241d38b0907560c2c0958689192633dc6478e3f192a3b3464d82af192238e41cc90ef114614f40c187d9040a072c39689491102265465e8a5e8e5b205c339804b0e5920ee03d844916122e0c18588170732099469d84eb09ee2014401812d13162112402c94f12bd200e33886730b1615a477288bc8faf0e9c0918b0907560c2c1de8b8302561a246478e3f19360abc1cc85450a7a1f5c0c08131026e1d4c03d87d9040a1cb433187b28e5b205c7598a950e5a270c515904c8ea7) (ReplayFast.packedGroup 6 0x17ee091800b01a204341e183bb075e16a415f813112f6371447582111d7235745a582c505331b0c577883718be15641188d8713da292c2d382988bc338e433045a992f6103a25fc97b1b8a2d6474a8dbf1c7232541d386c315de0ae441b8c5f06a608c4513821f14ca17d424e86871702169c55b44b781da11e639c86d9081e25cc16f808b06611056376858114561b8a1f2c1311f120f92207c4d704220c044f48f8b02310f966178c430016234472582bf021a04c4091842707ca04cc64c85a1082a087c188860f004628ac52f89ff140208121f2c881185e310c1f280010b42103c20ac5810b5a3b6437f81c90eae209c5fb440f843e183c4108a2b0f321e7c52f81c7051226642818aa482d7059c0b5800e87cb308c6218d9b0cfa07143cc860e8233046470043198c1e1bbc376831285df3ae41c282d1990e380215fc00b05a203b415f42d1821a04c406881230016109c16883c307760ebc0b7851b05de1a3c18c8187065e24d4156813102460d4c068800b084e01ec1d38b0501ba1ecc64881a1033a02f46df83e506210cbe28d8e130cee35741a386d9065d0f961d38c951cd2326c1578ceb0ae2044c60d85590d4210b402287d886330344086800b07860eec1d782ef02de055c16880651bbe0cbc49a831905590cbe28d867702020e2422e8d3d11110c66005842702460d4c09883a7192236fc1888c951cd238e46c0807b0f66019c039898719d603343e08c231f1215c405f86b2819b28a42b58a5f046a0332177c16f02ae3b144bd845d0cee0d1c77642d180160afe1e1829e821b04c4068800b02461054177810d01da12fc0fcc18301da04ec1dd842703f20afc10a81c5057201ec769881902fd0afe07680e90276109c5d58c01057e250c4c38ccd1996333c6df8e391aca38fc67b8479107e0cbc37285df063236844ca889504ca0f941684319905226fc2cd85a9151d0afe67782b900f63b4c40c8c95192605fc7348cf70392261c49f8f33113907e61dd80ed09ae036c1d7898303f2085401e81191c020b6c16e82df1f0e1af415f8ea083f304ec21387c10ad20ae476988191e310436177813b0262048c0058427096e0d4c08689430c3215d40fc840f130e3e247bb8cd683f3002c09182ef096e0d4c08686190aea04c4328813b084e231446887c118463e240c38b5916ae2d6c6df8d651c960c4441f85fb000207142b887631fa50436005812302620bbc25b83530ca204ec1d783bb084e043418c85e1030e3e2410c8575043e31446258b971986030c67b8a1704ae0cf40cf81eb03f207dc5de82290506104c50645e18632308c086800b024604c417784b706a619441d78415084e2d645ad8e95164e36fc71c8e4b192a3354188821f1da6261c2c5857515de3e242f082e904ca159c24e848b115610b41ca45e186a636fc1888d81142e342c37e819d0a5243841474319821a105400583af1b8a048c09882ef096e0d4c328813b084e0c6429c818700e61c9c10f8c51189636fc74f8b9719ee32446668d19142e3b4c4c3856d15de24d444e899514be1784504472799de34342c58575046a309437e8ccd19ea261c49f865b0cbe22744ca87270dd61d8c6a8472799ea2e6c11a86f10ef61d5c5f78285141e27240c887da8dfb0d4c6c08e39142e28fc330ca5f132e1b8a328c87f1272194218ccd0d06a62d645938d811b7e38e466a8a17043e261c30b858b06322272086c123096e0d4c177813b00160ebc1dd8131084e260c46288d10ca21f04440891b1782342c08681871f1208642ba821f18a22e5c0618a17067904361a9813b16b22d5c5ad8d811b7e38e46b28e4b142e087c3728a3f0aea297c7c489ff0219194609d84270ad2087c6288c4704662e5c6b28539030e1b94185876900e6168c614800717ce155610c86b2896f105425b84bf892e0ae225bc2ef027604c4091800b084e12fc4a186190ad215d42aa8987199a335c6658ccf1b7e08cc6b28cf7062214e40c3883f00e63e24393823510f6309425b455580160bbc25f86190aea15a409d8131084e15540c38f890f811866213832f15ca087a2aac00b11a2231417784bf1052250c09d84150262048c2138b5916ae2d6c6df8e3904f235947258311043e155441f86e50ad215d45c48f890bf607145f28b2c8bf7366c53b802303921d5c0ff44bf85de04ec20a81310246002c21382b900f63b4c3d98c911936162c2b485751b7e38e411983110a72061c0398f89046a343461287c90ae21b8c88b8f6c85df105409184bf0c320bba25fc353053d0bbe00585fb128610540988123084e0bbc4c38ccd19ae36046df82330622087c2c58575053e103c5c48f890ca2061c09b8d9a881f002c21381231286261c6668dbf043e15d42b4858b0622333c67b8cd7046638e4098840f030e01cc03384be881f15d42b4858b0016250c2138123130e333c67b8ccb1c7e333471c8d81026204dc32e8661097e158483a85291b423b0476c80af081e31ca25fc2351d96309425b85671eda12fc37f42ef801617ec20a81310246109c46288d105de1f0437e829f055a2e2403d86890f6632442c585751b0236fc7c48311030e194409b862a8dfb002c20a81310246109c347ce95192a0e9c156465180462f7432842ef801623142fd8943082a0ebc28d8123084e23ac5148569043e31446238e9f0466))) (q (q (ReplayFast.packedGroup 6 0x36fc1a98311043e0afc6c08a17021a04c4039860f187e310c48b856d0ac2159c20a8a7300ce0162039c353142e04bc10c807316ae09e408b81c9038e1ac2039c3530432095c09780c3030e33fc0f58cc3022d000e0058427024600cc6df83530622087c15f8d81142e38e402d8131000621f451487ff0ae6297c25d89970b5214e40668073033a061c2f082568007002c2138123006636fc1a98311043e360402d82bf021a04c4001898719ae333c11982af19ee14e408585770f26067420a410b857e002c21381310a7204340198d81024636fc1a9821f0622000c50b805b0186183c20a8c3f00e606742948be903920a3a061c353025e08640c3812104ad000e46887c11886308c18c80030aa900ce09e800b075e0eec1e1810d01a2048c019840e8123003c180836e8067348c666805b057e048c005842706a600cc49b8a29130e133c0058ccd084e048c02d8033126e261c43e810d02620afc64883a70d862d6429c8d23027a0ebc06885f50ae602440088073033a05ac0c3868d041a1bec085403382460d4c02d800b075e0eec15f8131084e00cc10f8c511d3e2e5c68c80c3127a260c0f9882114561f2a0f9c353142e33d40f9828d132a297c5408a0714121d8c128428d86a6285c5ac853916f236844408d9b1f12067483a8187097619e487e8aa481870d4c213821f18a22e5c50b8b590a72348c6668b7919d6261c46287c111022f04061403382460d4c15f800b084e04c45ac85391a46016c01986ef0dda208451580ff095212ec14681df132a297c68e8b9700a2141c80d41df927a360c0ef898c851b348c6668ceb0b3100ce2fa812306a60434005842702620afc64883a70d862d6429c8b79027a016c1d783bb07860344019893d130607cc3078c3f188a245c6418bc10ac20044039819d067e0c440b5818718a2313c3468b97195e042c33c86fb051d07ce67a8b9b16b204bc10c8187022e07cc0f888bc80670d4c64883a70d8633d46668ceb130e23143e08211188630bc75c8d5d13d2183c2d08b4b016208642bf86d9014e1fc4444842d1b0e11742a884750a1e0a34019856b0ce904f602d800b075e0eec1e182bf021a04c40688123084e24d44b9888b05be0a641a982c50d860f945ac8b79199a348c29c8987118a12fc3e08881185e2f042d085990be6087c6288b97142e030e19e80c300e606740c382570cf22d7c09e40c39b36326410c80c28be71f04621857f0c1d16664108a2b01fe2a3c25484bb05c115fe3e088c519ea0d4c44580b1043215dc36c80a70fe215fc2168d870be611d42b5c74b0ad6265c3598a0b172a270c1708d1b0976257a2b5ced9091607244138bee897f002c49a842702460f9466689871a46034408683c307760ebc4b9829906a6016c15f8a29097e133e10f8e9f1a321b5452f84bb132e27cc4bc90a0897f048c02d8a29001624d421383e5199a261c15f813116b214e469180d1021a0f0c1dd83af12e60a641a9888b0ae60244039819d030e08344cb87630a52297c5f58d16841b28a41a9813d04ae2e5468d87ff14be12ec10640918ad623cc51488c506a6366c5d982f901220c4474f8c4f1a3232bc3ff8a5f0ada12ec76089f321661662048c56b046a30946cd857306a603342b88d1d0dd62e5c2678a1709763b042b690b301210f96091800b01a204341e183bb075e25cc14c8353126a016c15f8131084e36046df821f062212fc1f2800300e6067483a85290f2612ec539860f0eae36bc62190b287cb12fc0058427024636fc068810d07860eec1d7897305320d4c188855b043e0afc6c08a170262016c16286c305be222c49a83e50a721054058812f043215dc36c818704ae1acc19585ed033e07ac0fb8ed90ae20bc42c68c1b184630646bc87c12166106445a4415846a309462284150c1d0f9625f800b084e048c6df80d1021a0f0c1dd83af12e60a641a983111c723604445893500b60afc0988b5716b62c9c13c8cd5130e23143e0891b18460f942aac5550ae112fe0058427024636fc068810d07860eec1d7897305320d4c10f82bf1b02285c71c888b126a016c0988a290ffe15cc52f84bb132e12fc039819d04ae16a40c385e18cf204f4341828e8b532d5c5938e3f19aa42844f98616897f048c00580d1021a0f0c1dd83af05320d4c71c805b1452297c4cb84271b7e087c2b98311057e360450b888b026203342f080670a72306c6118b5b1d1615b4725839485330b7c39c84790236029a02dc00b075e0eec1e1810d0262034409184271b8a25ec6ad85a906a6169c36c800f05ba377c2288b4b053201ec1d387b300b6324214ccaef106e0a6462f85591492361a228c4511a99016e091800b084e0344098810d057e0f0c1dd83af097e14e44bd8dc51ab6169c00780110bf6016c2fa85a904321b6416e8ddf06a6360412d849d0c321b0c57788370d0e2e0479a82308c330afc091800b01a204341e183bb075e16a416281308b4f059c210405b8b520d4c4bd8dc51b3608d466387c1184a311402d821f18a2312c6df8e9f172e33dc6488ccd1a32285c1d389870ada1b0c577883712b6317c11888a3115a289c5068a650e96127443c8b810f52180c37989ec80b716a41a9897b1b8a356c2fa860f0f3a17846488ccd074e261c3618aef106e256c34382310d1a228c2d3816713da1b64007845100b5) (ReplayFast.packedGroup 6 0xf0c0628353019a2b1c00188dd07860f041dd83af1b0e0d1415684e9126a1d0433b40cd8786033408dc3af024624d44a183c10776361c39c8345107215340488ea113d2046c17741238006031456388dd0d5a261c66a8e51074e0ae2066c42d158e000c46e80cd00161dac1a540cd80060ebc56388dd0d5a261c49a83c307820eec0628d87068a11d42878ea1025a016e2b184bb1839002e1a980ed00061ab46668cd7199e36046df823319ee285c10f8311107a32a48138a0f141a154c2fc89991386095c028864e8007000c597805a8007000c005805b15a20332063c08f1cc221ac34640859b7e12442ba836080b7048c001c00b1562000c02d8085018e04c426d84e31bde2b644ed813d148204aa09ec0c7010a04c426d800300b6002c56c8ab10f0637bc4ed8c1f0fe6138c09e89ab1e12381c746413d943e2d9c47b85fc8263016c0058ab10006344a095c783183e17f2063c3af018d04760f38a7d13563c22063c3c10016031c56c8b610471031e001808500b61e0c1e18892810b0eec001800b00b62b3c56687830995016e0058ac11586016c68282ac80b7002c5618003156a2b043c180848017002c077805b1cea0f0402d800b01de39d41d7800b01de016c73a800b01de016c07684e30006031c56e8d1281a31e9c0b7840318064042063c00300b6002c07683c30279030e0b3809d868e3b5a02dc09d0016030c04e800b01de000c02d8a1101a102761d783c100b6002c07680ef00060f0c26b8ae91b8a404a02dc09d00b6002c061c0ed07561d2204ec05b001603b43a483bd00b6002c0778003013a11bc18184c4813b000c02d800b01de047409580c70d12323c71f8c9b1d1e330c40b80ed0e9203a406f80c301de03b4098809d0db243bc4b38d5d02a1030e27e8b3507f20644257854880b70f0c1d783c1084e002c07680ef0572031403d8643192a39a476680e901be036c23c829f1286205c09d883f130e060c454817f038a07241e4400b801608441e1800b000605ac56e805b09b6344a02dc0c302d62d8402d41b983723a320b5c00b02d60846270812282d70f0c0b5420d921227320f9c267108e0b020b5c16b00162e3a0b5c3c30186000c1d7800b16c20f0409ec4db08d6151c7c387b1021b26b411b40c38786000c3c183af001602161e0846b0d221002005c0850186002c1de8748810b030c005874907560214001800b01861d241db80d19bfa25ac4c88dc30bce1fb2042c00b01861d241d58085021a034434d8689192236fc00580c30732087c2fa809d8e920edc098809d0db21fdc1178109068e0362098c0030e920edc3a9873b131603ea042c0c3021a034434d86891936330c1198c911b7e205c001800b0e920e6409d84fd166a061c1db804100ca015c3a884750d760c4410f80190aea3b0c042410d8186002c15080a901860332068c003018606ec1d580c3000604340dd40c387860f04005800301860ebc2358ebf16a1030e00582b901a2250c06284270016000c1cc80610d121ecc6488c95053e15a46df8ecd1cd220fc061831081a30ebc001846b001638841dd8f8b08f1002e068800b077a048e00181ba81a3002c00180d102562bf434980fb037504863628226823b3964056411799be0dca086c3b7018d042e57e8fd681a3000c00580d1018a11bc4fc83b70756033416f82db14ce1f841a382c920090346005835301a2042c25a80cd00f61ecc43180e719221e746c08dbf1c7241d412d8f5306223db405f84850b69042e001800b037503460058353015212d4066807b10c6324464d8d811b7e38e4119907504b63d4c1888f6d0a7208646b040cd8006396457e80fa818f000c047896d21de05ac019cd5d13be3c92005c00b0066016a039c49d03b5016e00183c307820eec1d78ae908d63714689811316960a4408e40338696002c00183c307820eec23082c50f05002e1a5800b0786250c019842706a6000c1e082ad00f61a2440b87b31922326c64a8c8f0b1615a42ba8dbf1d9a39a471f8311130e019c45388a9151e19cc5168137030203740cf8de90f8607b45fa400b8066109c1a9800307860f041dd83af001611ac0b7851b00f606c419781570226324464d8973196a0ca46df8e390466222c03286d91d720e1c18881871c020374063819b033e06840ce86af0ae20f6c610849b19be289c4d28a5e80670d2c2138353000600cc6df8e390622016c09d8651128620a41e183c1077601cc4218c951d9a39a441f80c3930e22a40334073800611ac1d784270f062c0473e8e8d132626f4534849d202613ac7c38a9705b634ac65a82331881019e44788e880b70ebc162800a8067016c001835319221dd43c18c5516b2109c09d883f07860f040c3858d08d62c0403285ef1cfa00cc65a405b86a632443ba83af001500ce38d83fe80171b0c001878300660f0c1e083bb08d62c0473e8e8d001625cc1088d5d085d00ce36180030f060f0c1e083bb08d62c047468e7d001625cc1088eb91aba0bf488d89ee80170b7c80586f48007048c0018acb0cae2b1c05440038246002c068810d07860eec1d7800301b612da001c00b075e0eec1e1810d01a2048c09e840f006638e46df8d8100b604c4091800b084e0d4c10f8311000624f449b80670dde1bb45158a5f132a0c4c6d040678016016c0018937130624f421381230066)) (q (ReplayFast.packedGroup 6 0x33606284fd06a612d456580030d5a15246078c131b023a5412d883d0157086436b40598016016407780ab1cea002c054844915ae03b407480df00061dac03f86ad074e04c464d8c93055e3a3c67b812b0a22232c06640ab8246016407680ef01d2037c001876b00fe002c35680a9089239d4565813115d60adc0558b7d16ee392c613827918223cf409581510a9212bc09e81c70276000c356828305161e6c73d88250456164c5c285d30aba2fa20a8c449001601640778e75159602ac7258c110256000c356807f0ed62df46138f3d16fe33f45bc8e39026225ac27584f50a7a04f44cc8a0b137a4164553413d8276000c7de8229042a2ec417b804e815704ec09880030d5a01fc2248acb05e603b407480df0ed6081410181c5042a054462b8c111a2e04ac09e84af1332069405580d31b4216047ae86e482a3000c3b5807f0d5a3a1467b8f3d0a2104c627e8abf089203a406f80030ed601fc35682f302a2392c7428131040a080c09d8f3d105209cc0e28289042a08d45cf8da11d9a194c47989490e41054627e8abf089203b407480df00061dac03f8c11173a1524095817d095e04f45bf8cfd02a20f4c7de8b85042a0714141828b0f3608aa0a8c1c713860a0c1458a0b0f36209c4cb8ee2827b080c0e381a682632afc22480ed01d2037c001876b00fe1ab47258e85040a0e541018273038a3b2c0038b69185238442e785df04123efc4108a2b0d3e049e3d18d1a80b30164091c3bd02450166005805901521384098800b0152112456b80030d5a0e9c1cc8c9119360abc747812b024d04c600580a908922b5c001876b00fe1ab41cb87331922326c6c08233055e061c3ec8f9104de32640e38c1504b504964ee8dd906b61f7202cc00b00b21384091c00b01510166001807f00161ab40548acb0892016457581230276061c74a8c1302560edc092412b89de128c2a44125801602a422480030ed601fc356805915d6048c09d818716b6392c10181c71d0a3cf41ca8cf712d62b2c87787ed024a131c6ae85b90b02230c4bf90248247002c36480fa80b3000c356807f001602a4565844905e61dac27e8059027620a40c38b5916ae2d6c74a8dbf04f238fc7258c1305123eec1ca8e5d0a9211ec5e284af1102046c4a4836c80b3002c09180a900062b2c1db84490ed601fc356896d056e04ac02c81311c963a1467b80cd040a080c2ed85d9141a0f3c0e28fbf137e41ba098c90d21de357409840cd80061dac03f8e4b19ee080c50781c7133235e45b180cc8257002c09180a900062b2c27e83b7056e1b244b684490ed601fc35690ef110e35740988e4b0256080c2518a2d0a92303c6068c131c7238fc74a8a61030e27cc13e8a928263000c3568b5b030e04b411f8e13068e0d141b2853319120ca2095c4fd00061ab403f8acb08920bcc3b58e4b19ee0e5410181c7025638e409385810b5a25fc3788bc502c904ae22480030ed601fc7258203038e3a1456583b70d5a2d6460781870a9204bc31884af034e16342a985d2824f1124001876b00fe080c0e38395040a2b2c3568dbf1c72087c188869f0aa61c242bb81a68247000c3b5807f00160d4c09180a91596112425a83b7056e2bac27e8549181e30446c08e4b142e233412d412386a6000c3b5807f0d5a04ec0c38b5916b636046df8e4b1d0a285c31e8bfb1e7a29d408dc2290da6246a005c3c3075e0f040058027000603143b5807f023603b407780e901be237435682b90e1a2b4c6f1881b192a39a461387810abe261c0be893d126e42240bf403f807e130a08dc3c300162e3c00583c1075e0eec3868abb000603143b588dd02360406001807f02021ab43098aa9092e1ecc64d8c95024613a208dc00311ba031403f800b07820ebc1dd870d1576046c080c0030d5a040208dc00b15f60f041d783bb0f621e9208cc8470651002e1e181190006002c06d83c10165002e00180c50ed601fc08c800b158e237435683c107760ebc05982ad1bba184c1d387b30c6e17d435241198696000c1e1811b024e03bc26b80db00162b1c46e83c1075e0ae46e2839909d207e449a87391ab6003c16e8118824f000c3b5807f158e237435682b90c260e9c1cc84e90f66326c64a8637024724d42fa8233184e26ca08dc00307861dac03f800b158e237435680ed06a6178c1e083bb075e016c0c38b5916b62c9c6df8e8519aa087c30b85d9130e196c4578cc080b704b461e8d5508ba13441628aef1155002e02d8b0700162c14156400b80b62c1c58280c500160ae2080c943027635ba066c0030ed601fc3568e4b1d0a33dc1028225204e06ca02dc34b0786033402d829e819b0f04001805b0166033456388dd06a60f0c09383af055a146c2748559126a1d04268810080b7002c00183c30ed601fc0668ac711ba1ab415c8aab07760e64274881b1936325426b8943126e24f42348cc3184e15643db822509d6157c6c18c6f1b422da46148c990dd205cc2d2400b80061dac03f8ac711ba1ab407683530c4a154c005805b130e333466b8d811b7e08cc50b821f107a061c2b680bd1b35016e00584370322000c46e86ad00fe1dac07683530c4a154c2f18937127a360c6d08229193212a460e400b80062374356807f0ed603b41a986250aa6178c56380590016261c49b893d1b420c1464c80ff0952016a066c3c30236) (ReplayFast.packedGroup 6 0x14844c98a6914be09145148a2b18720a0a014c00b160211ac15c8081004a0d4c15680ed0006031403f86ad0a72061c096812f00b203fc03e84eb1f0e152c04c80ed01fe00a46918b9b16f206441a9800300fe209c0e481ff050e066c0ce85210fb632644c9840d14d22fbc5498d190b2a28a474f84231b4101f6089901280b3002c15680030d5a2c0423582b9018a01fc0768187025e14e4040802503220d4c24e84a9202613ac7c380fb038e1034055805900fa07fa07dcd7917e21132055c1c9104e04ec096835301da000c03f86ad015607fc5bc8b771b7e38fc5fa821f152e16342fa893517bd02ae377849d025e04ec1a980ed00061ab40cd82450a420a1c4c98b9b173a16142ca8bf68103002c23584d9149e404a012c00b055a2c0415c81bb001611ac012874b0fd2031400180250eaa1d841a980ed00161ab40408b59164e36046df8e3919aa108c10f83110b92185c4c3893d1b0635ec1828cdf14be0dcc3c94081818a000c012875506a603b403f86ad0a72061c097808101fe02666da820917263a7c188408180061ab4062807f01da061c01287550ec20d4c005846b093a12a425d901309d63e1c04081c703de09f455290470cf233c48038b8c8103000c356807f01da061c097853906a601640fe807d96f201ae6c08dbf04ae17e41884059893a0d4c0cd8de9048a14844108a2b13260a1c8458a5e804b03b400180c500fe1ab40288187004a016a028c35301da000c03f86ad16b22d6c6c08dbf1c96285c10f820504c6080c0cf81c7038a0724028402581da000c03f812f004a03fc0148b791f22098c87f402986a603b400186ad1b0236fc71c9075043e1ffc61c4025825e0d4c076800300fe002c35684a909763a245bc8dbf1c72108c10f83110aa6157484e8cdf134a297c5148a2b1871002e00583a100160eac035400b80fa0edc03e8003004a002c02c80db077a00a202cc07d077a002c02c8e74807f14f41f3803e80b3009400180b30016016403e80811f160c040b48099161225ac2968fc8813301f402c800b000603ec212860712d9020602c80030d5a1d943248c9b046601f4012800b0102061c09680ab013210b407e8b0912d614b41ce40fd801601f40018059004a03ec30380ef9bf21be204cc07d096a016400186ad0eca192464d8e8f00162b5c012854909d602641ce82f512d502ae16680588103002c032807d096a13fc001807f00ca016435687650c92326c747807d15ae0094005854909d6026430380fb161225ac040409992da05bc1ce407d80060094005806b0766053a03ac80d0315016602c83b300b20ef4035c00b0795016602c83b7004a0164001800b00d603f202cc2ad004b341402c80c5077a0092035cacb1ce90096005802501de03b402c806b00ea321c26e84571d72150c4f0407592d603bc06d90ef1aba1fb404c8bff0ffa0d1c03e8dea80d70164062800b004a03bc0768e751596037c00186ad09fa01ac3b283991552206c6488c9b191e38e46618e8f1c7e01d42a4817d032210cc066809b145628b47384075804a05f402c80c5095e128c56580030eca1ab45548c8f1c7e32546138c9b1986324471c881b073213f401280ed01d2037c04d828b14a62e141158a2b1526270c7de852b14be16fc02589f30bb101ae02c802501da0aca012c059018a0ef402c80c5004a002c270402580b2031400580030d5a2b2c05587650c92326c1198e8f004a25ac035813d0a920edc2168075025a37e46aa413d92d603142598075025a35542318df880eb000c356883080d7002c012896b00061ab405587650c92326c1198059018a13ac1db806b00ca2ffc0c3813b0b4d01ae02c80c5076e002c3f6402580061ab405587650c92326c119883d073232446df863d192633dc6478e3f1d1e330c71c8c9500b20314565806b09fa206c584813d0a920edc07d8191086601d40c080cd0c0e28b401240cd93ee298a012cc2700061ab41148d79175230b484e8b6305a619342a981af004901d602c80c509fa2b2c00186ad01561d943248c9b1d1e0e646488dbf0466330c6478e3f192633dc40d813d0a9210cc0c8842d076e20f40c3828b00ea0334295413d818a13f400186ad1596128c257813d0a8a04c44e18229013e427209ec0c5095e128c27e8003107a2b2c1458545026227044e18d4682632a4c52c8a0a82470c142ed40cd8162299a055c059056601ae0058059018a01ac270409f8aa60c42035c00300d601640628ad7072e1ccc64d8233107a32446c086ad096a02ac12d406b80b203141de800b00d6016427080c480d70164062800b159601ac04f813b019a048c1db813082470314219819106a612d456580030d5a061c5ac8b5b1b0238e47428a17024635645344131801620ba066c0c5076e04ec4b580c5096a000c356882f030e3a54609854909d61fb404c84810ff9027e5758fd680d70164062806b076e0332035c0c509fa000c1a98acb0d5a12d404f813b10523f8410d8131032210cc035818716b22d5c6df8e3f1f76046a098c4b51596000c35684530a81033602c800b019a10b40614123800615742a980c5096a1ab47de864f19321c6459e8186818725b487780c314cd01ae0628433032213f41a984b51596000c0358075215e1f6c5c68b9504f2346c0c08fe1155e0a0c41381d91e3a2dbc4cb8ff51a91))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec24e8559085a04c44e1800a804b000c06284a909760d4c28382290152009401982bb0eea16cc6488c9b192a36fc1578e69184e01a41528943130e0c6c46a88c9063a3a24071811a80d316cc04188e10d0a360c1fb403380060292012c0030a0e002e6bc8bc90789000e01283b7004a0ef401283ab004a000c019832701b6002c05e846f00d21ab41e18497019e2b4406e86071a722c6c2628c911936323c40b80651b7e08cc71f8187026e037c29f807f129e0a4a06fc0250786037400186ad00660c9c06d800b017a11bc0348607098a01940678ad11a72326c1198187026e299c0848497096a32446c0825b0e32323c71f8e8f1c722c6c40b8163016215246b384eb09ee0e7449a825f0f221e842f28fdd0381037601980bd001611bc07740bd804a0eac05e40cf804a0f0c73a40bd804a0edc06783bd0179033e01282cd00d101fe0c88a95152e28b420681ac80d301fc01283bd00d1030e2ba8d9a8167233c46d9072813317dc335406980660a9c012806901320eac059409980d200940018033064e05e41d5800b15fa0adc019802500061cec04c87e11bee2ae439540bd80d202ce012800300660c9c005871e806700941db80328157362c50e8e8d1e6e35f439b8a6b1b21025e4ee80819bb224546ae802a80ff0edc012406b8da628fa019c025077a01a4012800b00061ab4019807f0c0e2c6c2418d0517062bc41cc8689192238e40358a2d09462992035c06900fe009401980030c0e120c356800b163634145c18af10d12326c119813b00d611bc2628065030e036c1cc8a67131203b41a380510646033c36e90ef114603a427e881919860a2464a8ecd192202c45298b85177608ac19d86ef0dda28ac3cf86550e1e1cc4336407f80d2002c57e806b08de1e1c7a48d05037243bc48c8d5d1a6e389c04b89ba80d700cc09d8069004a002c00186ad00fe020440c860700f62c6c241886100d63922040c03300d2009404083ab0133002c57e80031cea25ac87787ed13ae131c6ae8f448103002c0348afd006600946828b83010232ec55c81a3131643bc6ae89df07263c940558ddf1c4e0dac04c40ab800607a4136409981da036c001807f004a002c2168d7708ea124c04c8b35173a02ac7258556815721c41354099838e0714396408180d239d401284fd006620a409d80030d5a01fc0c38b5704f20a2c0e481c5038e38fc5ac8dbf00d2002c55c81a30102253c31a85ad0b02411c6908a928103009455c84fd105204ec13c828b1c7e359400580030d5a2a543398a97145a1644111407d86a612d46da4033801600cc23780691a0a030a019c00b00d238c4012803301b603b403583ab1bfa43bc7798d5d08da0ca2035c0691cea05f40128ac500f6000c3568aa9191e38fc64d8cc3055e206c27e80e901be01fc005809b02fe09cc1fc8191062d00ce00580691c6201ec001807f004a1ab40358e751cc20e6456890ef10c6326c1198187075604b4019406b80d239d400186ad00fe002c0348e31004a2b1403d8aa9193608cc0c3812f0a72324471c8dbf092e000c356863d004a2b1400587b30622154c2ae8235188a338c1038a5f066e039a034c3c3004901665738df7080625bc266405186520d247004025801606ec1dd8024805304347c3402580d200940148b8e804b00a4028829f018a009403d80030d5a06c41e0800b0376000c0628029016605e4012807b00fe1ab464d823301da061c06e819d025a32546138c911b7e0e641d7821f017a016409b804702ae32dc2ec4059992236fc0d58293118e18da014c0590052135c054800b075e0f0402dc46b149e151a02cc029004a01ac02c817d01d2037c02d8191103602a400180c500fe0f041cc807b0d5a2b344318c8f1c7e002c0bf8ea707f2140c07d405980b606441cc80c500f6000c35680a9159a218c64d82af046632446df807f0622061c02c85530aba427457681fe80d702a401484d700163a0a02dc0c5000601fc1cc807b0d5a02a4566886319360abc10181c9038a0c5c6478e3f192238e4005881b00b2037c07482151d96016c85983f880b706941f387710dfd016640d80c5039207141cc807b00061ab40548acd10c6323c71f8c9b046632446df807f08460c440c381010aa61574097827b118e260c68a8a9480532d84012c00b03760f0401283af079500960058b0105720ab4040802500a22ad402c802880a3002c0dd4029804a002c580846b057202041a982ad01da000c062807f0d5a2ad402d88ab1b8a01cc0c38b4b16b2014475c89db0c5e36043aa842b1b6a00f40f0402580162c0415c8081055a009402c802903750166040819106a603b4005846b0006031403f86ad00b622ac0c38b4b16b210146c08a1701f500a60058b01057202040128353055a03b400180c500fe00a43b0875503ea07ec03e840d0812101c04c813300d6016204cc0ed00061ab40c38b5916b636fc03583110b822cca03ec191089a03ec5f984a901fe2f9a035c0ed00061ab40354059825e03b400186ad1736016412b82871726208474f8209062101666918c350276000c356821d04ee17e45f38a971852260c49e8f468053002c580846b05720204012819106a60ab40768003018a01fc356802916b22d5c5ad8d811b7e38e413c8e4b142e087c18880fb0aa610140e38407169607fc809819b1f0e) (ReplayFast.packedGroup 6 0x250c0898fa10a91044e001882906a6000425a84fd003a017c6078c0d1b0236fc71f80e90016272c54b41098006147c082853b121101a60018001003a01a4285851d00061e0c36d851f03263b7a034c003003a1b6c00084b500be13f403480cd077e028c2c381990b1a04b46f0815316061d347518c5c819b000c28e4069800600743c186db06a6000425a84fd01b6147c1df8c7b1c42156c216829506210076001801d1916000c06680010732007458484b50a2e0424001801d00d2279a083c00313cd01a606680011612041c09084f7096a0e6400e81130e66324471c8265192633dc647844900d232ac4db4069919601a2090c0030a5d044e00185171302279c69d84fb1705041e00180cd0b66000425a8399003a041c084cd3b13cd041e001801d019a00044f384f109ee16cc25a8399089201ec7f780e7192628a45158a8319ee22f44628974819b000c6b8801d8006000427e801d0732206c0668107020236ea083c00109fa007440d8399019a041c3998c8f1c7e04240868c9319ee1d9425784a30a8a37441708130821b252c3824109800604240668dba8213000c084801d0732000406681070e66324c67b8c8f1c7e32546138c9b1d1e0abc6488e390eca1aa440d84fd089234ec0958dd1095e04c417089c1138628a4426822914be2a541bf848b179e27cc47783c7044a31840418221034d0426001801d0732000406681070e66324c67b8c8f1c7e32547348c9b1d1e1d94354881b11ba1cfc20b90271952261c0958dd1126e077a083c003022a2c2408387e700062c5c4c080a303322e0c48c89631b2614c2083c003022a36ec00183990eea323c71f8c951cd216cc40d84fd1a7612bc46c851c819b000c00e881b00022c241cc84fd096a041c3998c911936323c71c8e8f1c7e09942a480cd086610f45148a2d04520b8448d8a971f76360c29741078006000427e801d0732206c25a81011612028408383ad13022c5c28b868919361f9c7478549085a3b22083c003000212d400e881b16120e6427e851710be324464d8c8f1c723a3c71f82650a9203343f38433087a28a451682e104522a5c5e78d83078d0406224807b1ca900760018e4700060af400084b509fa11242a48c0f18223a3c71c8e4b19ee0074076c0ed11961dac1a9826514d2257c13089f3038e209c7e640ed8ed638e41a98cab01be26da00ec001003a03bc0768b1681fb000c051812081df12d41a984fd089215246078e3904ca304467b8c0d1c7e20a47dd80ef19560982077c4fd096a11242a48c0d1c7e20a47dd82791fa20d4c6078e3904ca30447258e8f14ca28a45158c191962239c1a9826514d2257c1308d9d13fe071c21a8bf900ee1b9a076c8770ee5007600e80af8006391a00ec003000213f400e82bd11ba0d4c25a84490a92303c6088e3919ee1ffc7e18106803b000c15e800106a612d427e84490a92303c6068c111d1e38e413c8e3f1c96099400e88c5015e09844a28c70803b000c00084b506a613f42248549181e38e45348999182233dc6c08cab003a03a428e40af80060d4c3ff8fc304ca3e0c76c8a69118a1f044ff826116aa209c63881c917f20e544a1804319d10006012800300020aa2052c86f1a062e246fa406984c2257c0e787fa8003000c01980c505760e6400080a90eea16cc6488c9b01ce360471c82af145229a405780ed00d2251427488d310de340c66f837304b2097410c80f31b3601bc0e281fe80d3000c07680af018a00cc15d8399000202a42d980e714521dd464d82af01de0fdc4a18a85014a01a4041843e81df000c05488e111a6231c4408bd30789029600180a502c22d2c28a811281db000c0578033015200041cc80c50eea324471c8a69057616cc0738a2d1452323c71f8c951cd2326c157881b054a250c4c3888d01da047c47488a7203d03b66dc831d15fd02be0018033015200041cc80c50eea324471c8a69057616cc0738a2d145628a46498cf7191e38fc64a8e691ca2206c7c18265133236740578943127a077c542814d12be072446e843717da2f82057c987015e2314500850712e903a6001835301b6147c01e8db48003000c15a80010795002e00180db0a3e00f4149400180060aa4001800b128a00cc2d980c5057606c464a8e69130e323c71f8ecd1936330c1578c911b7e12a425d83990a12206c80f8a95114e28a4000814d11ba340c11182ab050e103488e4001903614242d9814b061a2c0c17f828b000203cc158822281bf10dc63340dd81c6366a05ec00301460cac16f85308017000c00582b4804b000c15a400b80060aa400184a909760d4c0628025001602f401980a905761dd440d85b3193632541578cc31cd201a415289431fa2261c067c31b063a3a22034c3530eea32546138c9b055e323c40d808300d210d415540bd800603141a9844b006602a415d8775103616cc46f8c951cbe007461389c3029a01a4114401d9052142c4a189871996333c7348e3f19ee05b454b8a9518e2270c514801d208d002e001802506a6127401980a90eea206c2d98c95191e39a471f800b023e02944a183c5130e2a545e588d3118e28a463740a5800611ac0b081571dfe14ec106400b800612740058f870a9a0b6c77f853b065a0c041c1851f1c01002e001803301522c141a980c50eea324c67b8c8f1c7e206c15d80250952)) (q (ReplayFast.packedGroup 6 0x2ec00084b5022a02944a884fd00d20e6402f807b103621746478e3f021a128c2578c9b198632446df823302ca02b450c812d041a2a4c07e830d002228ac35483051d860c4405cc0b906cd02ee020801d024216dc00084b5022a029425184af035601a41cc805f00f6206c42e8c8f1c7e32546138c9b19860abc27e8a97152a28ac05680650326028c05886a901761f64782843104562e2442640bb838e07140e48699109902b602f8165025a056c106828b05ba088c4518134814b06ac0b0896d034a43bc04e8192808301040be80690b66007402f807b0002190c64a8e690176250c4c38817191e38fc6488e39073213f454a80a514d2223405640a5803a017c034807b000216cc3218c8f1c7e02ec4a1881709fa2a545168c951cd2261c54b88a720520efc64d82af192236fc1cc84af014a151411180671e0a08041398310817701040be8001077e010408a801d00be01a403d80010b66190c64a8c2719363a3c6488e391b7e0e6427e80bb01ce1ffc2a48a2d086210ec0668fbd04522d3c68184e9044a360c2af842306ce02e407c40bb80020eb40b08041022a04bc0d281c1014a24f400084a3095e127403483ad09fa010408a801d00be01ec2d98643192a309c64d82af191e32442a28983044a02ec52c8a810422222c2f485ff059e1542108c93d126e360c4408229164a071c5a287d900de0be205dc0691036000427e801d00be01ec2d98643191e38fc64d8cc3055e324471c8dbf0732297c54982230fb23c14100828b00de09cc05d870b1b36108c32040a58002128c2578069103613f400e805f00f616cc3218c8f1c7e32547348c9b19860abc1cc8987152e2a542a288c711a6088c5148da10fb23c1414580bb029d010600e805f00d201ec00085b30c8632547348ecd19360abc6488e391b020e6425a83ad1f86039c53487ff145a0efc05288171286261c44680ad09d6084427e84f70a7e04ec13081650c2223a4454866b0aea04dc0cf81d1040a09741008b85008203cc6414137954a288c6718dda815b323c71f8c9b1d1e007402f80010a922a5c4538130814b007402f800100d216cc1cc807b096a039c5168643192238e43ff8a691f860eb464a8e6919363a3c6df8d81021202b40528a85127a152406681370262038c21140a5930e033446980a4815b00740008069058e017a034c0af00d200041d281df015a06e400e8afd132243bc45b88a30002017c1a984b500d204844aa81a309f620a429a8e41144e28b41468065032602c41478a69132634d43b6874b0a923934744428f9052255427d8d1d1a22330c71f87c507f90a364c890ef11760484764832b085a35dc1b583650a92126c606821704f23b72056c001075a01a600e8069037202b2034c06903bd000e001841682f7000c0bd411f8006047a09cc00302710a0e001858684fb000c152414d8006053213bc00318f500b6001802c84df000c35c426d8006393a130c00319b5097e00188be84a3000c6f2423f800610e211bc0030a3d017e001805e8467000c289422f800640020f1c00303c5089e0018cd2842b000c87142118006429a106c0031a3d07e60018fb682b7000c0ad41ef8006201a0f4c00305790626001818882bf000c0af41e780062db20efc0031ae1021e0018086822b000c08a408980060222050c0030141028e00180a2831b000c0c6410f8006043a0ecc0030d95073e00186da8383000c36341b980061b7a0d7c003130106ae00186cc831f000c0c74195800606520cbc003032d069e0018e04834b000c6de4199800636120c9c0030a75061e00182a88307000c6f0418180060baa0aac00302a905fe0018dba82fb000c64541798006325a0b7c0031dfd05b600183f282c3000c0b0415d8006057207cc00301f105ae00183c682a7000c0a9410580060412081c003020505a60018d98812b000c04a416780060f12088c00302210596001819882c728b47e590468277000c29d8347153901a600180691c8d04c65148a2d18d904be001853b068e1274700889b06461af4792411385de0caa034c003003a017c00084fd096a01a41df8113128604bc218843b02c604c409d80b10a75058e4a18829041e0d4c4c38ccd19ae333c71c8cc31d0a29947e88a2d1f7a053c820904702a315743b085da829f01e409ec06f1b3504ee2168001077e04c4713833101620c043b3412f8006250c414820f06a6000425a801d00be13f42a48c0f181a30446098d811c7209e47258e690ffe29a47e889871a06231c4698cdf11020dcc12e80f3046a01bc2b74113800601a40898001077e1b2c6de80650a7602540588347025e04dc666813b06de379475c83230a66122477f413b841e04c44c341378006007402f80010876083c1a984b51b7e38e47e187ff14ca29a45168747188a338c30783670abe04ce2ae89a48263000c00e805f000210ec2188353096a04c46918e390ffe2994681889e8263000c46988c7003a017c000843b08620d4c25a84fd0262208441381330e8e28b410d8a9114ca348468e81a1172e0962099ccf11102274c5564131918e000425a84fd0e0a121a097c003041e0d4c00084b5003a017c27e8549181e30446098dbf1c72392c7348fc30ffe29941318a2d1d121d5453986ff06ce340c2af8d83130d044e0018001003a13f425a83bf020a147c29d83010212) (ReplayFast.packedGroup 6 0x72a00ec057007a00cc40b8399018a01841ea8859192a39a40008943130e00746488e39192636fc05987ff1a06337c53488dd11a6360401280bf81ee0dcc12e40b3918e234c062806107aa205c1cc84a709720d740c3811b0e0218040e389cf0b862fda00ec03d0066205c1cc80c500c20f5442c8c951cd200044a18987192238e46df8d81003a29a43ff8025111a0e6407b80f104ba3d4c38085711842308c66f87c106e5007600e800080d3050433840578152061a024c5531b3500f601e80010762061c0248001007a0ec40544049807a0ed4000403d80020124349803d004a02bc35485b30146023c10681650206043c2d585310bda22841cf80a6807b01243498001007a057c02b86a90b66028c047802d02ca04a40648181073e25b4802405783be00f600080490d2600f435485b30152028c047820d02ca0b1c09480cb01920e7c047820d059625b45848f250d1a11bc3c489f905fa3e5c510403d8002012401e839f00d100f6024803d0002015c034c02d041e02a2024c0b302fa02cc0348399009200f400084fd10360e7c31c8c91193638e4747877114ca1524516842d03220ee40d5817f00f61d1c2188c451f7a2e2405f81930162081c11587b31e0a071418a40bf834a389c180810e81670124000839f016601a4024800101ee0e6401e810700f6218c3d980e7192228ac5168d811e9e36fc71c834304ba096c07887011eda0d7c34f80bf066a08b2059c0690092000407b8399007a206c07f839f0c7232446c08f4f1b7e38e412e80e1094a1c0410f867b0d3e008c7b68343040e2a8c1af406983be02bc0248001073e012401e800100af015c034810b03d2029627e84490a92303c6088e8f1c72392c67b80ec80d325b40b081d901460b2c04781a5025221b47ab405787720002024c025005a031401e800101ee0d4c019806101ce218c3d98a29145628b46488c931b0236fc71c8cf71ea6096c12e863d14d202fc0cf860f187e31fc1e98917134a232c06f40418a6e000201ec0010966007625e80248003015c0be8001003a017c01e844500d202941ea868919363a3c086854909ee359c64a8c271c8a0abc6488e3907320e9403d804101063e44342843f154a08a402480b317520b6418f40418002007402f803d088a01a405283d50d12326c747810d0a9213dc6b382af192238e402b8399074a0574020807b035e02ec06d80e301e605940328203040a10fc7e240bb9c7236041ea83991ea609740ce819f154a3ef46128b8921ce0212052c001003a017c01e844500ae0104034807b07320a5c35480830c86324464d8c951c720abc7228e8f184e1a140be84b5087e3e446b3854909ee2a941148ba914ca0b6451483a50092405c18f403d80ae010400e805f00d201ec000810d014a205c1ea8689193632546478e8f184e38fc0b184fb12aa149c10585490a021d1c678803d00ca028c09888a7017504c6218813113a6157c39785d2807b00f4000801d00be01a405283d50d12326c747810d0082015c0b184fb0a9210c421d8817191e38fc4aa85011f7a2e242168527145632547668c911b020e64713833105e20b740f3816502fa06bc0e8819d03da07dc0a18149200500f600e805f000201a405283d50d12326c747810d0082015c0b184fb0a9210ec2188c8f1c7e32547668c911b02205c1cc80db022a08dc12e803d033a050a0b1c1631992099a0b1c15d04c2058c0c9834709020e420b1c15d1abe05944c59010814b010400e80690242029435480a301fa286411940a58002007402080a509f6043402f806900f60e643218c911936325471c8e8f184e1524216823300ca028c0b1895101ce29a4325813082c7010400e8001014a13ec02f8069021a01ec3218c9b1d1e15242168233032602c421d84311922360402b817d073205ac409880d02c6007402f8069021a01ec1cc80e682d7010400e8001014a13ec02f8069021a01ec3218c9b1d1e15242168233032602c40518065087610c46478e3f192a309c6488e391b02015c0be839914ca140454b8a2b144609640d0904713961cbc098855f0ba5029608480a4821b015c00080ad896a05f202bc041003a017c034807b00020e6427e881b10ba326c64a8c8f055e3a3c6138e3f015a0f548148057088a16dc2a487e7010610d43428bc51102233c05dc5910bad015e03480ad07aa0e6400e805f00f6000440d885d191e38fc64a8ecd19363a3c66184fd0082015c2a4843b021a05ac0a583fd0a4e25541058a2d0175043600e805f000201a41cc807b1036217464d8e8f09fa152421d8431015a0f545e58d49145a039a02bc069015a0f541cc801d00be01ec000881b10ba323c71f8c951d9a326c6618041095e128c02b814b07fa255410580bb8ce622c4111405781760d1c1a2819300ae1d4205dc4b5022a127470090ef05ba259c6ae81831e4902b60348399003a017c03d80011036217464a8c2719363a3c6488e3909fa010409085b7015a29942a48a2b145a10b4218843b04663ef4032819301462e2405886a9058e08ac78281c503921a62056c041003a04842db8069000212d408a80a5017602b40328193014602c435489510002128c25784b500d20e6400e805f00f6206c42e8c8f1c7e326c66182af09fa15141be8203040a026c1868ea7044638f454940ad808206ac00e81210b6e))) (q (q (ReplayFast.packedGroup 6 0x3cc3bd413184522ef448d833b0ad223d2081c58f0eaa07245fb40bf9052250c2a48c0d1822304c6b28e3f1c9639a454b8a951052250c08589871052250c46988c70206098c31f8147017e3e4410181c91a2902fe39485c51a5e19aa059c00101222bcc019801d039e028c0598283120215242c68751181a0f646b28df70ce602fc0968164812307640848090817b000405e810d89be0b6c0b781930f6902f601980bd003a01fc098810d03d104ce7de83d3091634242ae85cb17720d9a086c8dd128611240868548826302f44a1807f006600740e780b303d21524052810d99ba304a076c0db02c900e60518039034902f60008033003a01fc0ec81e9089215246098e69182233dc7428e4b181e30340ef80af02c2277402088dd0ed632ac5068d7501be3e444df8987126a24dc5408a89017a026423a821b07b62f8c75c8f58817b24dc3b5899d17f6267c6c18da100de053c37f8ec70b1215dc6354099937e3ef41708c2f0abe353a03fc07f000200cc00e854513ba02f403180ed00be0264057410b8aea3f440a08184820b053c7448b7d184e3bd41128d9a813320a44a184a1095a02644c38ccd19ae332c6678dbf055e330c6b28e3f1d0a3f4454b81050e521d84086887b0446042c145410d895a1284414810d10fe164447d866b0b16122a086c2230bd6042e1438147049a092431a410590523bd47c88d9b182a071c4e7810c813312b425088291286000446988c701322a5c54a822302160414086c10d17362e746df8e4b040608040378253049e18d2086c28b050e051c1268245049218d410082af18a1042e39485c90b8a1d842fb866b18aa31746df8cc306ae09241434105895a128441486ef0b1e273c60a83d31a122ee43358c5d055e330c7c882031fa204f204cc8c711a634ac69382af19863b347e881031d12098c2e287550131040e2e3814f0cd603be2b4886e80c70574133813b00c503b605e80330a8a01fc00e81e9015e23744a1898701da10a466540ed928623744c38ccf19ee3a1466b82af199a36fc25684a100021dac7c88d75141a037c77a89bf182a2a946cd8ce301c615d430083570abe1c0a05ec0010066277424e81cf014602f41418af312021d441ec83451bee02fc0b28e01019b0b740c140bf846e04442d785b103ca27bc84a40bd800200cc03f81e9039e27744a180a5130e00cc05784ad03be20a40f481cf003a335c661809d025a060c00882fe814b028c04e818302a60b743f8832b083a11ca04ec0a302ca08dc1308f5b1c4101fe00081d9012201fc084409182c21e9c0d28df71222064c04e888880ff000401981d9008215140f481df015e12b4250801d11ba1dac03f89871996333c71f8e8519ee31c46ba8a0d01be26fc60a8aa5185e338c6a7855d0abe269a03fc1e9000200cc0ec80410ed623744ee854503be02bc25684a102c2007449a893d00fe30541148c2f1b06222c2af80a51b7e02f406d8105046e04441ab80910bea0e247a8868a817b06944888193012a22241a38d5d06dd029661a8cf51952353a03fc405038e270c06f83db19fe0d1456d84188083033401cc23702220c042d580bc803b00cc27e81de8003000400e839f007100f6465891a8073000400e83b1014a041c05f80ed014a00f40208817073200e434a8001003a12cc31c8c911936323c6df8e3919863a3c71f8a650a9228b40c8807f035a253c205828b028e0a4c07b817e81db00f40208817073200e434a8001003a12cc3b288591922323c6df8e391c7e2994534826520523eec4cb895f1b4235ec3fd81d5062a0a4a05fc0a5003a13f408340a5807a010440b839900721a54000801d096601ec31c80e71922326c64a8c93145228ac5168dbf1c723a3c6138cf714d20294076854903221d1c2188fbd19c602fc0728315029e164c77a85d3111e04ca076c0ed000200742598039007a1a54020839900f6039c51588170c72324464a8ecd1b7e360451684f7150a05f41cc869501ee3d4c12e825b0c7a18a40cf90a481db000400e84b3007200f434a8041073201ec0738a291456205c31c8c911c72324c67b80a514d2326c7478cc31b7e360451684fd0a9206443a3843119c63ef407f80bf01ca03d418a81471d8502fe1cc87010c7a04ca052c07b073234ec22484f7117a232c4af405589ee0152020c01d00020ec40f48041037202bc0528afd13221f844458897113603b40ef801d06a60004259803d09fa20a42a48c0f1b0238e407080be81db10b43b68e1b06523ae429240bf89660d4c53480f7181e30346c0827904ba03c405f869f05fe33640a386a0814b00740578001007212cc05281de8073000400e83b1007a03b41ea88170732000400e84b3014601040d78639192238e45348993007203bc3c4846f1ece2884713874500b903be01c801d01da01040d780a31612264476482131b9100e6000801d096603b41cc803d07aa205c02081af0c72324471c8a65145a326c7478dbf1b02028c0778d3b0a9210b43a383311c4e388467180ff021e05940c18039178601742f640ff873229a407b80bf1eda1c02077c001003a12cc1cc803d07aa205c31c8c911c72299451684fd09ee188405d817c81db007400083b1039e007401e80a30082077c05781e901de2bf43c18f6a8167028c0e7842d03d2112414189011c4e0cc4450805d0072) (ReplayFast.packedGroup 6 0x206c0008e75035625b47a68397096204040cc803f0d521f4201fc01d000602a41cb8001035625b47a6881b09fa39d425881010332217c64d8e8f0a9210b4014cd451c4d009e0e282008007000c1dc802500060004013803f128600741cb800301ee16cc00083b90eea03140308c911936325464787b31b0236fc1578e691c7e15d42b484a500260c444c3888f008211ac57a802920263f9c26484d5080a1d4407d83708083250c17088c51d6622042838aa4807f000c000803f004f0ee4013403f803a0e5c00180f70b6600041dc8775018a01840168c91192a324c3d98d811e9e36fc7348cf7094a0c442118013007e11ac57a80410ab212747f387bf04ba10141a183eb06bd01062d983b9018a01841cb8775192a39a46498cf701ee32446c084a51b7e108c009803f000200a201fc8dd130e037c73b401381ee165a001c0010006016c271810d0082018c000800300b6138c02089431bee24444448d5d1146007402f803900f616cc40d84fd10c2326c64a8c8f19863a3c7668e691c7e012454b8a950026152421684311c4e028c4c388d3007e121451b8d0319da375201fc43b086213f43a38fbd044622045c48287146a08aa009c01d0b66000c02f8001007201ec40d8861191e38fc64d82af00b604542718041128637dc48888891aba004c308809100ca15141028203038e00fa048c32b00cf03340b24013803a206c0008003007213f42d9805f00f621846478e3f00b60454271804112862a5c64a8ecd009239a464d8cc3055e37dc48888891aba228c08680a30ea2389c1958345085a0b740c189870c4e3c9424988b90026019c3dc826b037e3aac38e401389fa2a5c02f8001011a071c0e481c5007e274c1028ce70026001a046c20104e60a1a020cdf7122222246ae810d02c21e9c0208f25068a1d4202dc0010122023400e800300b5019e2d98863192236fc45387b3062215a4033409180060004068801d00b7017c00082c7007101060c9834702c21e9c624816e8073136402d4003807205f400e803900020244020817f0b6613f400188431d4a00e4048800309fa00740008041102e250c4888df7111235742d9807b1086277464d8c8f055e38fc75989c3007e08140328e27065611cc16e841b03060d943134041922237dc4448d5d02c21e9c7098f25068a05f4299841b06ca34ca01cc091003a000401c8041011a0e5c2d9881710be323c71f8c951cd2326c747894309fa3acc2a489fb130d0106048800102c201044ee87a7202102662d989868083058401c801d072e024400084fd0eea326c7478549085a1e9c2018d5d1a660d947924039800200e4020808d821a018a020c03902ba00040208935021a4042020c01d072e02442d9804111ba3ba439940418382010201cc091095a128400e83970b66000440d84fd0eea324464a8c8f1b7e3b3471f8039128601247598fbb18e22a544e18c15154a30bc687808d0cd643b42c98d9b0aa603cc1b0408d8b162ee201ccc951cd2024400e85b30002058401c88dd01d624d449b8099011a37dc48888891aba3c941a38345001e396c77c40998eca324c67b8c95184e112406f8ca31956026201cc1c1007102460128091000202cc00e8027103603142d988ff191e38fc64a8ecd1936330c6488d81072e02fc6388a9500fe01240988133843628e4143863b04b104c600e85b30002009c40d80b3018a23fc64a8ecd192236040488c8f1c7e02fc54b807f0092270c1cb8c9b055e01840988bcb02cd04c66a48443033e080412e81c501e6001a03fc39700fd02fe00e839701220004013881b018a16cc47f8c9b055e32446c080610a06141c05e8229179e059a05ec443033e08041388258812300040598091004902ce26c8943016605847c3815708ba05bc42381930659024600e839701220004013881b018a16cc47f8c9319ee323c71f8c951d9a326c157806118e22a5c54a89bf138611f403f816700922f2c5e68bd11a9230ac22183e707d22fec1008a0f029e071446885a30fbe31ba048c00109d602cc0488024816724d44a182510b4e05841c4819302ae37dc6f84091803a0e5c0008027103603142d988ff192633dc64a8ecd19360abc030807f0092059c283850317962f345e88d491856110c1f383e917f60804507814f039209ec0e288c50b462c0a03fc0c51d2200b200ec001003a06e4233401d803a01a61dc8032809315d4034401d800239d400e86930a16083c01c401d800202f4048894315e6017c03f8033003a27740318829016602bc05f84310876250c00080631052042c02f8049130e333466b8ccb199e36046df8cc31aca38fc7428a97152a04c42c889cb0cd619cc2c581470266414410d82590bba0952098c8290262086c51c8a37050e07240fa81f1024504c65528fbd19e2053c82089d2809310b44a1800100c620a4085805f11a6231c09e89bd1d1a1d2c0248a951a4604ec10d81308093231c469804913a6339c6a48a3718dd012646388d3128620a4085858f0392052423a821b146e1d44143886f00ca2e7c7668c270fc6174c0a38048829307242c7810b04523ef448d814f0ad219ac62a8c5d1b020abc66181ff05160a1c0ce824704e6050e0a390ae827b20a40858001152e348c6928dbf020604ec10e821b026604c209dcd2b1986348c6c0828703da096412a85890b96)) (q (ReplayFast.packedGroup 6 0xca05fc00100660eb441540b3839e00cc02680a5877200cc0f48449039e02bc1a984b501462b2c014850b00c2261c6668cd7199633546c08dbf1c723a3c6b28a6904ca29942a4812b133213d40528825103e25fa052c001154a343c0528165025a1b943388569147d02961a980db01d2046c4e287570392166c39a40618146029416d8f0702da0cc40b283f1070a3802014c0010146073c0d38029034901360008da480972854400400180960134000803315862ae40dc8903061d01360008abf0065012e0008ac500022af456081ba808f1b841b34001809a00040c340038b12162c10f40018152000c1da8033004a0e5c02380a9128620a41ea80c500c2218464a8ecd0092323c71f8e691936330c1578c911b02000c0008a95130e0c7418d80cf0fb211f40e48132800300040258af509b2009402380330152250c41483d5018a01844308c951d9a01247348c9b055e000c27585030ab210b41848e8881371aa44308e9b0d09011e00180470762011c0018001077e39d202dc4ad0ac90156250892e808f012c00181bb076a016c02581bb018a00cc030800311c2031400084d900962bd40c3881b0c8a020c1078055004a324464d8c95072e36041578cc3184e10d421f82250bb6157404d842d0ab213ac17f80470fb60a1c0f6825904ae001c07185df08fa31ac3bd409b841e000c062808311c200040c38055192a309c2ed855d0d0a08940128c9b055e10fc21a8c8f1c7e39a46618c911b7e36041cb881b0fb208140e481c50bf2026c059825b01c6177c744877b026631aa059c04b0002001c127847d0c2e11c481c8e24813703143ec81c90a0642cc74480070916038c3df405b809606ec02d814c810308dc0b2407f99360abc6488d81033e2fec12e806501d9013600180011a81012e025800307620132031c75f0b962c8c507404d80c6013203ac6950942041460a406380060efc02540578a161b4a025c0630e9200cc03180a9018a018402b8003089600041cb80810d52238c041873300fe324464d8c9519260abc6138cf71f221f643e985d90d0a32a450780df141a012c78f88b100e9020602b806300022be400181af194901fe21f8b990025018e02b805b876a000a02bc0011cea009400180010f2a000c46f80c5089600cc03085b3072e218c6498cf7141a26fc06f8a0f195632546138c9b055e3244000881b00ae020c7c88685087e1f643e990c7038a062a02bc0330006237c06280610b660e5c4318c951cd238740a6402b820a3ef2003cbfd0981000e0018007030e0e7c0008e7500060eb40c380078006001c1cf802a80ab206c3548860805700ac026c0011ce901060518233042603f2015c007075a000a014c5ab046d001e00380a8803b309c5be4007804a000c1d180331036000c4a280c50b6601844308c8f1c7e407c64a8ecd19362cc46618001000e05340a589a9160622c402640078002007457a846b000614240628033103616cc03088611936330c01f8945191e38fc80f8c951cd22cc46488d81072e00a40158007043642ea003c40d15ea11ac1cb85b3018a03ec1f0825d01e6001a01fc14502e500ae0018509103625142d98861191e38fc54a901f192a39a464d8b3119860abc6488d81072e00047c8802b007e086c81f828704b204fc0a281c920a100fe7c885b30062001e4c389bd000e1c8c79b4031800a42f2015c81b0a120f340e389cf05fe0234100813f028a1efc6f44029803a000c28480331036251406285b300c221846478e3f152a407c23e802907be103407d40298006142440d89450b6621846478e3f203e32547348c9b1662330c1578f91223e071c0e481c5130e001e46388d313a6339c6768c6f000e2ec419c813f05f60e0200ec0331036000c4a280c50b6601844308c8f1c7e407c64a8ecd19362cc46618001137e00740a589a9009a2c0a00ec0330006251403f40038052041c014817d003a00040018057007e205c1ea807b10c2323c71f8c9b1d1e27740148e7504ce0e5c258802b0a9234ec2168af100620772015c81707aa01ec4308c911b7e0e5c07b86d30962360412d8013192a3b3400084f709e201547de8b89010a00ac137855f1102253c2c8866b0aea162c511402b902e0f5403d8861192236041cb801300aa36fc07b84b11ea6324c67b800108921aec3e34029805205fc0208001003a000c02b84fd13ba00fc1ea884319363a3c0158549085a0202018c9350fc22a5c4de8d8a8057000c000802b04de2bc401f801d07aa210c6478e3f1936330c6488dbf192600a4020805709fa205c24e84ab093e376402d88a312ce1ee42ce85791e9a0d740318a97152a088c5138197050e38dc6ef82170061018e1ea88171292018c34b835711020c1455289cf0205018e27e8663061a18cc04d405b80060004015826f007e00741ea88431936330c6488dbf0082015c27e8dd911460d743008293028e0c32015c0410002000c02b89dd1bb224544b38d5d005611cc20d835a80530104000801d0006015c27e803f07aa205c1cb84b110be324464d8d8119863a3c2a4842d00b60664014405b896203dc12e83e101e210c40a182fe808300040018e74807f000c000816112da00fc0c389dd04ce1f9201fc001000602a401f817f13ba39d40d5896d1e9a05846ec89151aba00ac7ad8e12807f007400180a909fa) (ReplayFast.packedGroup 6 0x4d403a805d041e017c5678ae7118e234c19880650326045c058816f1bd60fec048413580020b7416f82db0306375c6aa4117800201d402e88d3118e064421681d906a600cc25a820f00be2b3c57380650326063c05883471d42375c44b80919cfa1d2c3b78791029236046df8e39028a29a4532821b14620964681811680cf00041a98033096a01d402e820f00be2b3c573816b0122303c6068c11182638e46b28e4b1cd229a453289871326223446381351bd60b6c232816d1cfa019c0c4c74b0ede01940c982031f221e4413180b10ef504d6000807515ce03440858189026a05944048f09025a1bec31f41898002017c5738065032606340b9c26301620d1c1c883251cfa1d2c3b782031f221e443bd416b80020d4c01984b500ea01741078acf15ce10b429f816b130e33346678e391d0a29a45328993144e05cc0c58089031220dc0d3897b089e36420c5c0011bd60b6c1968301071602020c4c001030b017c5738065032602c473e90410e961dbc77a85db0f2208220b9c0011d0a10b403a8ae702e604d46b68e7c82e7000403a80d1085a01745738065032606341a38ea11bae39f4445874b02e616442ec416b800206442168353006612d403a805d041e017c5678ae7118e234c0b98deb05b634dc0b6833114aa01940448193143a39f4058844f0e961dbc0b581a682e700040c8842d06a600cc25a807500ba017c57380d10216019c0328193031a02c41a38ea11bae225c73e874b0ede05ae3c881491b0236fc71c8a6914ca051410d8a3104b2246c08b414588621d1c0a288810de215a42ae8366829310c45bc8b9b186a052410d815703fe050c0e481c51726082474f85d306ce197432c828882af07b441a414988621d1c4408569028a1bc42ae81a106ce3aa40a14145904a05220a1c1ff04ba09640e280f30fb5019e0338330812300041a98033096a01d402e820f00be2b3c573812b0a9213ac27a8091130e333466b8ccb1b0238e41578d6514d2264c0a180650326063405883471d120e443a583251cf9050e000807501a2017402f8ae7006604d44048f0900921bec0a18165025a060c3f186730ce200442c986e082870d4c25a80db01d2016c3aa802a8123000403a84eb01a20d4c02e820f00be00cc5678ae7118e234c085814302ca024409a812d03060e141c788091e120b7437d83311c0217ac6bb8c5518ba315c5368dbf055e26f408185f70c020d9c07185cd0b923a220a1c00109d60d4c01984b500ea017402f8ae700ca064c0c680b1068e0e4475082f1064a375c44b8e7d0e961dbc744879116f22df46c08dbf1c723b3409fca69027a051c027413d86a612d414980f30d4208d47658cd909a60dcc4d182590de209d43f141358002042c0b2809103060e141c782dd18be0cc4700848f1aed042e0c4826081a300040b0897b0b4e04240c9816480bb00045738783039e0a0c051827700ba357c6f5405d800200a405780a3039e03444198f0900ba15f42bd832b0122060c6eb83631d41034600080a3039e21e438b86030dee1ea402e8c5f065625c47cf40218ae20d9a00bc01700420812052c2dd0b0617fc441813480eb077c057800100ea2bac01983ad000201d4570835315d62ac4052820f11ba261c6668ccf1b7e3a14068883703b205840d3897b0d1a07a42c685f50ed6176410f806501b60692052c001006601d45708aeb014a000403a80d315d502de1e889a680eb01d40ef40b3888e1dac7404075800202cc03a81b913e101d601983bf000202cc03a81b919c901d601983ad000202dc46e820f00662b5405989dd077202bc0f484490ed60514096818902c2060c0c6813100220b74196814308e6101420f895d10123c2437d813d182604fc08580750a9104fe10784ef027d05160008033016627741dc8c171aa904ee1078b7d0402261c13d827f0275050e0008c16827f04ec4c3413d9d9a309c3f186711dea1b8209dccd719960abc6b280310fc61b84338413183060b7475c83850f76380207ecb9316fa096c02d8f910fb502de01983ad006602cc057800103d2028c0e789dd077202740c48183016e3c244348b48816f00046f581cf016e21e43f581bd02ea375c4ae892318bd02de00087771ae606f40ba80b681a70efc01940b38166077a066c76b159612d41a98c650a92037c6078c1101e6038c71c8e4b14ca3a2451980d2816702cc07e81b9019a02fa07ec033075a02ce00080b30372369206fc4490ed615246078c111b0236fc7258cf700aa00c40988a0c816700cc56580b3041e23744c38ccf19ee3a1466b8e8f055e333471c8dbf01bd03ee565820f11ba261c66b8e8f0256333c67b90271d0a332c6b28cc3055e33346df876b1dea1cfc1128a0d141e374407e80fb0a92272452e81330c6903ee1148ecb028203ea099c1c71392271c04682010bee207c384836682630a4c4e2863481fb13d42698fbd1d961c9402481b304fe0802068c0331596083c46e8987199e3a1466b8e8f055e333471c8dbf01a207a207dc7e301db1b944bf40eb8002243c02b8a3e81a32b2c25a835314d2266446e820f08921dac2a4812b0062089427a80d081bf000446e820f159602bc0f484b506a611243b58a650a9204ac018873f044a289c27584f51bda034601580e30d9d02ce01987e7016502fe000839a816702cc05f80cd873e)))) (q (q (q (ReplayFast.packedGroup 6 0x23606d80f302ca15c409683670cbe0bfa03cc4b506a611241ee8999033e027453481831a3a004416a83ee80cf12d41a9844915aa23743b58dcb132a266444e82e909a6033406f80e3029d016602c80ae80bb08742c480031d52096a02cc0d300b10076131801d02a1016602e806700d2016203ac1930661019e02e804b128e019c019405d80660efc03a8033075a00cc1dc8001106e0764025893502c21a340d38ae700ba04240d280890326113c30d861d092901d6069803307720004025894700ba048c4048f090df601d40378079096a2b3c285893f12720d4c4c18127023a00040378079096a0d4c04684ef09ea03bc6df8e39052629940718c5281df01bc03c8b79173604ec11a80ef022d04ee10c8141027e07ac14241178ef64454015408d8a92303c6068c111b7e09e472582931fa21dec11a808d01df1d543784075896a2b3c285893f1272251c1a98935130604ec03a821d0b16061407980e3028613bc27a811716f203bc7444117896a0d4c6c08dbf1c7209641b3855f028903be0008b7918aa045c1ee819f1aaa03bc0968b930cda3a7c2e083668287142c25a8939127e2b3c03a818501c603cc2c5821d06a615240bb8c111d0a062203ac001096a0d4c03a8c351876360471c82af1d1e29942a4812b09ea03bc51f819f222104ee4c184b5159e142c49f893906a610ec218853f02d610c421d84b506a601d40a48c35187636041578cc302863f440ce815705fe051c3ed41238002012c4a3805d096a2b3c285893f12720d4c5738983024601e403781270276047610e858b030a038c0a78ecb1b42157c1b38c51172e3a3c12c811d0a9104ee000893506a612d409d806f00f2062c2a484eb18be08c451389bd14ca346468b8e9f02060c141b3865b0dc21d842e8418b800201bc03c8353181e30446df8e39052629a453280e3144e053c7658d911b4226f44d081030dfd049e0378079087610c429f81f703e21f6c09f8259029e2e345c98da104f23a7c2af82870cbe0d9a091c0010246012c4a3805d096a2b3c285893f12720d4c5738983024e10b429f834f173630d403a881f043a162c0c28fd1050e03cc0fa8188824f000425a8acf0a1624fc49c8353126a04ec03a881f043a162c0c280f301c606240bb84eb18be289c0938a6482ef15246078c0d1b0209e40bb82588313142c3608ef50abe18320c2c0031d520b0a03ac001208205441a98075060a175432d86650cce0d9c6288e9f172e330c68c8a7f19f105ae10e858b02d6157c360836703ea1dfc628416b8b161bb41748cdf04522694519812714d105263b0875503f60c14378813f0e8e086c0a4816a82e7065c198416b84b217545c9865b1d3e0d9a0a4cc3518763604661815704b1048e000804b128e04d402e8ae7126a1dbc6b6879102920cc4032893f127224d44c18122829300046bb8a150a46292c55341238e9612d4567850b06a601d461a8c3b027636046df8e39055e330c216843b086214fc0a18123066104ee0008c35187638e47478a6509ca1522091c1930162055c10d82730846051203ad0410245012e03a813b037204f401983b1009504f60008b1a8277034c025411d833e134a025c04b03bd04660008971217d012e000807515ce00cc02581b9163626441cf896a809700cc1d6804a80b3000402c41179f7a08a40a78d9b1762051c0e2859305ee2c4a048c1470c3d012e01980750096019e1dc800115ce04d403384591aee1eec2918345148a126c08e816f0d7e32843d5823b04d1019e09a8118809700cc1dc80af06a600cc25a807500ba083c02f8acf00ce0764048804b130e33346c0811701c641c208bc4b5159e083c4c38cd71d1e152427a812b06a6333471c8a69199e3a141578d811cd2045c03c806f029e3b2c7de89a3033e096409d821d0eaa1bfa08bc4f506a612d4077869f033a0514269855f060d03be12c827103f9012e0008091006612d409a807500ba017c5678ae702da012c2758deb0a92119469b8a5518220cc473e8e4b0311012e000813502da01d402e88d3118e024403381d906a600cc25a820f00be2b3c57381490256152408b8331065635dc17883451c02123c025813d1a3a34641578e9f01de0014071829281df234c463820f02d617340a780ef06cd05ae74487550c02038c1318e890bee17241b3413d89ea234c4638353096a083c5678a6914ca264c73f89bd028a04fc09e807900de17340a78ecb10de3ef42b48a2f13460d9c37f8c4b02072094081413f800a038c12e8ea9052504f61a984b5027e2de45be8b771b0236fc7668259043a09c413a9003027905161a984b514d21a7c8898372827f098c74487550b8a05146978c471aca19ac140866e822f00040ec8353006612d403a805d00be2b9c0c9818f01620d1c1c88ea105e20c946eb8897022e39f45bc8b7d0ede36046df8e391d9a1e4409f414980ba234c46381d906a604d4107805f181e30446c08dbf1c72392c5348a651326045c1988d7708ea052403785cd05260d9c07188f1029e21ba0a4c35304c6051474482030062038c0e48db4828b1d542e48d2f06cd012e00087790095045e000805f15ce01940c9818f02e502460338353006612d403a805d041e2b3c216853f0122261c6668ccf1c7229a44c98e85026a0cc4000818503b102460008191085a07641a98033096a) (ReplayFast.packedGroup 6 0x33dc64d82af192236fc3548ac900f601940c982050162144400d809e80b300140008ac9089201ec1cc87f9192633dc6e88c951d9a326c66184f90d5234ec25784a30296206433f830d07fa071c6a48aa519ce220481a895301d9013e0028011001a01ec02580a90b6606c464d8c9519260abc6618c2719ee013c02c8947128224ec0e088dd044a0dd41be837b061a01840378073185e366c0148d4f04322ce42bb830480e700140008941159233bc7998dd280c3001418685b300f623741128bfb00e61e0202cc001000a02a42d9807b036232547348ecd1936330c6488e3915920e64675898711ba231413e814b103219fc372903f1236368468587c9147e122c073830d09761414114404f800a0034008804b015216cc03d81b1192a309c7348ecd1936330c1578c911c7236fc6c0804f126a251c4a0893b04fa2374112837d06f601640308005061a0e6406d80e9062212ec039c305101e0bfa030c165041a056c0524059800a01ec112806503262fec2ec8155071a0bfa027c001000a02a42d98ac919d6261c46e88c504fa028c0a588190cfe1b94339891b1b42163468585f10e221f243c68723091500460278025002200ca028c193031e1082019c00112d643bc3f68d5d0326063477e4011800200140278115026a0034564839900f616cc58680110066016402881c102c223746aa8ca309ba26f40b78e0100ce064c1c1832a80a30014027800d002200cc02c8115026a1844051832b06623ae46ae8c8708e622240b783f516d6029a019c001000a045409a897b0c22028c1958eb9070e0b42008c0050b66013c08a800d07320144030803302c200440d284eb025e34ea030c115026a028c0898164806700142248ac9073201ec2d9886319363a3c0958c9319ee32546138cc3055e32446df88dd0e7e03ec11280331dea3744651902705d224fc3158133045101460028001001a2b241cc807b0b66218c64a8e690892013c49a897b130e03ec030404f800a003403d804b015216cc0d88c91192a324c71c8e6919ee013c0288001000a371409a816d0da2361c198825f032618442d340518002001409a897b1bae1844136816d0115013e00280010b6637145648399009e261c49a816700222f2c5e68939127e31f46408917132a099452f8d5108fa1bbc51f404f8002371409a88dd0216022c12f400d800a00041cc807b009e01440128ad109f20eb458d8dfd024208fc34981af02f2052c6488c9b192a36fc71c8cc31d1e3b346138edd07fa00fc186867f038e43bc31a88a313ae02d403984a3178a21344408b891b3608ac006822480e70014568839914d2417c2a44067800200141cc8aa70462289c3d780e714a2127424c4051800a013c03d80670d2601cc0548acd0362324471c805080e7001403d8ad1096a13e40b48c91193636046618e8f075a15240d5823f087610c40a5803f207e3ef41868069805201f2033c005009e01ec09e85b3159a06c46488e39075a01460288001000a11ac57483990f2e019c50e89930e26297c1ff8a270662364405187370f15019e000846b15d2276c4eb8b4b0c12404c16d8e6c80a30014000846b15d22b341cc879700a228744c9871314d20ffc03983310652146445d8f3e80a300044ed8aa11696076a027c135009e0454029805106620d1c0c940598002045409a83890aa207341a4860a80a7045409a84591aee321c82d404f800a000409a839900f6012c08f8dc501522ba4039846b0d52076c5668b4b01ce276c22880531d9e289c717874303c1012e1638005800200140dc8aeb009624d44c8403595aa24e41748034800b07a40ef8005015d005e00b82d6804f1c9407a83150366009a01ac00109de342c269899906aa29a2019cad51ba21cfc01a400580660efc002402b82c21a342d38c9d0232384c11b86231182069437b85bb044d00a607980dc800b00cc1d68059000a0ee4000883703b2012c49a81610d1a17d40d3858d0052355400884eb005612d4086402b8ed62374107844915aa15246078c111b7e3a142ec8065034a036c10f835313b900466ad85a7046e064c0d2400580d200cc0258947026a019c00280a30f1d0016033804b128e24d400289dd000204d424e816f032635540c1811102620caa002c00100b21dac46e806715c2112456a804b128e04d4285893513ba37ac6aa812d0306004404a81110262182c196833308e6101420f823110123c2437d804f000a15246068c1104f233dc17f899d1ae900162af876b089213bc002858900f200ac0cf899d141e33d467f8d81055e095410c811680572a9401586f1043215d459b858f1d0a174203cc58901c6092c08b877b16f50016277876b089201e4015800501c608642ba8b3901f901e64ce8a0f19ea33fc6c082af0179013e3b588dd08922b54285893f1272251c44e82e918de2ebc17b804f0b12122c0e4896909de134c082819f01c608642ba9120809f1dac224807901be15240718c13009e366a03cc4ef09a604140cf813e80cf000402c844915aa012c4a3893f06a612d403381cf00c201e44ca82651b96347468b87570ec62e5c7478cf70a92282427a864713aa067c6738259043a2f9a03cc067014612d41a9844915aa251c285893f127222741748c191846342c5d2807909a615246078c0d1b0236fc71c82791f062994046805501d5)) (q (ReplayFast.packedGroup 6 0xe5c23585b300f6206442d8c91193636046df8cc300260c442a9803f0a8e2d442758042807f00141cb80070b6603dc03d881910b632446df821f0aea0c442a9855d0d7636042528c95184e326c1578acd001a12747f38985080a3bd48578116803b00040028007001a009407b839708d616cc03d8863192236046df8e39094a007401680a30d020e8c6e384bd0cf603fc07580399a02336200ec007003a0e8c0028001000e003401280f7072e16cc03d8863192236042528e391b7e1ecc2358b5102c225ec24e8f730f7e371c33d80ff11e233646808a3e803b0014003800d004a03dc1cb85b300f6218c6488dbf0622157421187b31032015c35d85750d3a0074002807b0bae13a40a7889c803b00146488dbf00ae16cc18885530aba108c64a8ecd118e21bc4c180910c5500361dc8007807e39d40008039000e01646e24007800200140038ad300f6003446f844b0b6600fc01c8025072e218c6498cf7141e00740a688191cbe26f464d82af00d232547348c911b7e2b8c025807700c224d41188aa71486212c391806d1122266c023406d800a24fc1cb889d005218aa030c00515a60262025c005000216cc006800708962b4c46f8039007e009400e814d1032397c4de807b072e218c64d82af00d232547348c9115c610fc21a8205072a1f4c0ce86e10fb6012c49a893f154e27545138ce718d62f9a025c09900090076002800d0106001c46f8ad30b66112c01f807b072e00744318c9b192a324c1578c2719ee10fc2ec8685141a283c45880b700c1001e01f8e75007e003401c8007029a0ea4025405987520032025c0050002136456e8dc5211a0f5c62d4007807200fc00680070752000426c8dc502c225ec6d6908c800f0014000800d0106238401c8025072e16cc03d881910b6324464d8c951b020abc6618c27087e10d411290f70fb6001c2758dc50087052c17f400780020014006807b086a009421f8397007e136456e908d0ab211d421680071d12038c12d403f800a003403d8399007e02a42d98acd10c6324464d8c95192636fc1578e6919ee016422588df048628345078069130e22b44cb8043009609f444e82e9184633b403080770c56366c2b880b880c30014000844b00f60a8a025c001000a01ec1cc8863192633dc220844b141e32546138c9b055e323c041804b044a176c1ca8435040a14443848ed1101e15dc5198c60808700140548399159a01ec2d98863192a39a446f8987192633dc2258a0d115a326c1578069048632446df8d81008609f444e89390052220450b83110c56006457f4043800a00044568c9b055e112c03488df192a309c2d9807b01060e5421a80431e96176202cc03f015200341d48005000200fc00680a907322b3403d85b310c6016413e8c951cd2324471c8dc500c2261c49a806d08aa0bb442a406d800a00046e28ae9073208f2030c005103200941cc80a9159a01ec2d98863192a3b3464d82af192238e446a831b00d20184594889d0092033c2548a3114c901a6002807b00da0a72030c005159a16cc1cc807b00c200a42ba87b280c300141cc8acd00f616cc4318c9b055e32446df8d810052366c02b8a1700ee2bfc6dc4059800a00040128ae9192a309c6488e39159a16cc1cc807b11c2020c1fb85d90d0a0ea449a88af1b8a010c0b08cc11d423d741a2849d1cd5010e00285b3192a309c34288e121ee18dc014889c807f00140068ad1088a00e401f80710a2e0e9c64d8e8f0256010c025804f835e02fa025c005074e324c67b8c95184e326c157807b0106238c21a8205204e08942208e56808700142228ad1074e326c747812b055e32446c0839900f612d469d80bd0fce13d405980311f7a0724034403f8002001401c800d088a2b441cc807b0b6e2c6c09081af0346145c0bc88190106324464d8c95013636046df82af1d1e309c21a8205040604ac7de81c9038a08a439280691f7e176c467891b0ad20d9a01cc3bf0019007e4e289a70dda001446e8ad3141a283c45890c70aba355a008c005192633dc1cb807b0886398c03f400d800a00040068011007202a401f802d11ba00941cb85b300f62b4c4318c9319ee32546138e691936330c157801f09b22b8c4c38935128224ec1be837b08ee01842ac80650e7900fe0028001002200340128397015216cc03d803915a6218c64a8e691d9a326c1578c911b7e007c26c8ae3029620644a386730cfe012401f84eb0ab2167c002804315a60e5c2d9898711a21f0437380290f7900fe00280110152003401283970072007c4a385b3103201ec5698863192a3b340a58673009619fc64d8cc31cd20c3401f898711a2231453b404b9d7a001201cc00115c60d342358e6d135a24447ea401f80021c3401c4011801a004400dc3ad1ce9004600681350096138c4888df702de22240c98dde801b013c012804f022a004400683ad003606bc0518165025a007c047820c803f001427c8ac907320f5440c81d71a76326c64a84a3095e330c766830d1dba0ff433f81c71af20f4c4268b471a12000400283d51592075c6488e391b7e0e643e4848b0c661aec1108367003e03e200dc011075a003402c81ab000a00441d6800d00b20e6427c86a91a761274224804f022a243487788a3003608cc0b2820d02aa0b741958e01083a3b9c1ac401b800a00041cc87f91926) (ReplayFast.packedGroup 6 0x39d456881a30732001c00c804502f900660028e7507320062022c00d000e10b46bb854908ea13cc552803f807e1eb200ec007002e39d4056801c8087275c033401d800a005c73a8ad1003a0096003817c803b001400083d500f60e5c42d8c911c72005c6fe80bf035e00340d18019000a0f5403d839710b632547668c9b1d1e0abc006842d1aee15247c8847506f213cc1bd82290ce219cc2ba8ef6803300046fe80bf035e11b41f1832901120b9c53d8024802f0eb4006c007003200140008007001a05f41cb807b07aa202c40880170e2a03dc2588863192236046df8e391ea6122c67080ff0772302a00bc00702fa0004002801d000e14b40ae811904c2058c11c8017026a0034408880b07aa01ec1cb88631922326c64a8e39055e3a3c7668c270a920114051833106560b8c6bb8d5d202207cc1a2888914d21c1c44c848d0085011600283d5000e01ec308816500ca080c13184111e3e1bfc2c980451dea0c2c681401d80020014003852d02ba04640b18239002e04d4006881110160f5403d842d087610c400e8d3306520cc44448eb90326028c4458c870f7602c422d83970362039c2748c911b0238e453481371462121443790c104b10036003800d00330064023c3b9005b00040164019800225ec0ae852d01a20464762805105c50036000800702ba14b40068031002f127409a801d1aee014c13083451c050036000800507aa001c0ae852d00f6003438a8861192236041dc8dfd12d6302c00b8fc91d42384c4c883990c5a35dc19088fd064a22241a8817d0c422264007819502e10036002800100320f54003815d0a5a01ec0b18135023208e443082611922326c71c82af1d1e1524006861101460cc419582e31aee014c1808d5d202207cc1a28397111229a43838899091a010c39185bd03de17bc3be884080870014051832b1aba222444583311aee11d4003815d00f6010c2088201033606841b9803b19b2029c74580d90f221812021c0050002001c03d850d028a30145b88a4c801b000400283d500f6001c0b1823910c2326c157852d02ba09840be816500ca064c1018205068e10440cf8391064a003200cc007085a006424e801d006312c40be401d826a05bc03a4019886210ec216800d0772005e000800702ba14b46fe896b1a863a844c888fd1112226c0b9400d800200141ea800702ba14b403d8163026a046411c8d3310c22224194833119223254445826d1d72064c6c08dbf1c723b340be845b02de0e5c3dd8a6514d213a446380191832340c66c822906e64432003c007001a02a41d88001000a003405480310356398400b8809003a028c047820d0eb2059433482c7021d00760008005002e20544078007001a02a401881ab19ca12cc1cc801d15ae1aa43998d3b192213bc27a8e3908bd009e0d580a3011e16ac70f81a4802f00040028007001a02a401881ab19ca12cc1cc8e61003a2b5c224807b10ba04046488c9b09d613bc27a84f903c63d3c71c82af1d42099453483331332265c2698fbd1752009c00b835e80630034054800700860e7c0184043800a00041ea800d0152007456b884319363a3c1578c911c7236fc224800700f60e6425980e714d204ac69d8999132e13d41e98fbd1a12009c35d806a804f001400680a9003a1124003807b01ee009a018c001001a25ac054801d000e27746f58124805b06ac5ed401d803a0034054839f000d009600280011bfa02aa00ec01d001a02a41d88006803b0004002800d1bfa139c4b580a9000e01ec11f8c0b0e2a264443083990966039c0d581af192232546498a271b7e38e46138a691326007477a80250c6a1c8c08189bd1cfe364435b884a804b0014003800d015212cc1cc807b01ce21846488dbf1c7232547668c271dea00941128a6919363a3c157831519c200b42ef855d0abe36844d2859103220fb4336854904f60802016c005073217441b3858f0b221b844d08da0804b00141cc85690da63d74517866b06ce03942c78208803b00140008007001a02a4259839900f621846488e3914d232546138ecd19363a3c6618dbf1926039c446801911ca229445388a90092040c339866b028e162c31a820901ea0c542e986e11d9634344d184d3147e152424281f1050d006600283990ad23d7433585c306cd003600383a3001a009400383b50002001400380f7072e16cc00e8ad300f6218c6488dbf062236042528013192633dc64a8e691936330c3d9800d006200b440c80570aea010c4c38663008e006417f8a031cbe283c209889105c9011e0028001001a00c4016807b000e16cc00e8ad3072e03dc3d98863192a39a46488dbf00ae15d402189870cc624fc40c83111b0212940098c9b19860abc7448e5d14062a9417f85611101010e002800701ee0e5c2d9801d15a601ec4318c911b7e0c446c084a50026326c15788d1118a1f0448d8c23045210dc0e38e89040200648474031800a000400380f7072e16cc00e8ad300f6218c6488dbf062236042528013192633dc64a8e6919360abc71c800d11ba154c2748617126a04e425e867b0f7e038451f8d0907a6320c21b8030807f0684378401d800e0ed40008005001a001c235801d159a00fc05186810746371a01fc005003a2b34003800d08d600fc1d1800102c225ec6e38f72807f0014000801d159a001c006802501ee))) (q (q (ReplayFast.packedGroup 6 0x36fc36984b11b02097412d8c9319ee32547668c9b1d1e1d940058003079a10f40d483ed0a92283c46b88cb003231bc6d08c07197e14344ab82750c3d000e0028009000e0e5c0108ad70e6632440018107000a0024003802115ae0e5c3998c9b1d1e003c258854901ee0f546488dbf0da6360412e8c9319ee13d42698d490032339c031801d002a193a001c0050012000400780f7072e0f546df86d31c72008456b8433154a343c012867b000628fa012c009085a002c04b800e80430034004800f073e00040048021001e002c1d88c0a804300140048001001e03dc258839707aa2b440eb805d192236046df8e3904ba015438086d30cf629a434f870b1eda28fc01c89a4801f00140058f85000e003c083401f874a0022007c00f00350076004800500021d946498cf7192a309c56b83d521f1006e003817e801f002c0078e748033235c01e400f800e0014004881900be2b5c0078c9b1986006427c8fd107aa3254766814b0cfe40fc7478b31192238e425a82650a9210f42198229177a246c1a08953070222cc3394019801639d40038001000a0024005896b00be2b5c0078c9b1d1e12d4008801300e21f9c0048005096a2b5c0078c9b1d1e111c2a484f50256324471c8265192633dc64a8c271b7e36041ea876511c643dc2209027141a3ef401487bf023627142454013826a00ba008c005000e002402f8ad70332021c2238153068e41fc2a4400b800e0014005839702fd002e00483b9001200440058017075a004a00bc3bf0011004e00380a1026a1e3a008c00702fe00340028009096a004456c83d5001e324464a8e391cd229a400b898713fe004a00bc009000a004456c84b5001e324471c8a691332099464d8e8f1b022c3449f8939006a22042a4843301262a92009c0050012004456c84b5001e324471c8a69133209947c18c9319ee326c7478dbf00160f544628a0113e6152409584f509a6046c4ba8c2101e615a4010400b800e05fc003810700120eb4009800500120004003801107aa2b643b2839710c6325473483b9192236fc46e8987077e277449a893f1aaa002c098860b0a9e05ea009c005000e002440c801107aa2b643b2839710c6325473483b919363a3c6618c911c7236fc46e8611077e12d40cc8265130e24fc49c8035001615240b28433025a0302008c009000e2472007c00507aa430a006c007020d002606280078012001c0c34009804a002425a84b1001a39d2004c005001e002400680110d520ec40008007001206d43f7401180020014003800f02be0e5c006884903563d8c7308011001234ec1d883a509d600aa008c00f001200341d881ab0279003e00483b1001a074c0028001001a0e5c1ea807b001e2b5c4318c9319ee32546138c9b1c8a0abc0048445000e34ec1d284eb02ba25ac7508e13068e0bc400888e3010602cc7c8831f1e7a10fc34282d9175a10446788158802306bc113836902c9003e002800f15a2003469f8008801f00241d2800507aa00340028001000e14b40ae896b1d4237f4004807b076234fc08c90ef06d20d94021400d877e00260038187004a002400784b1096a006a004c00700120044006817c80230014000815f10921a4c35485b30d56028c04781651c3e031a006c00500020e5c003800902be003c0068ad700f634ec43184eb09da13cc6488c8f1b7e0e7c1d6837906ee06ac03f8fbd00221aac0518080802300140008007035639840fc85f502be21247b1858d072e087c000800702be212406d80e3005205940a78b2b0326070c06a4009801e0e7c003817d00020014006800f075a0f5456b800700f60e5c69d886309da13cc6488dbf1c720de41bd8011035e028c67280bb01b605940f382dd001200dc01d822f0e22156c3c683670e463212008c00507aa2b5c03d839710c632547668c9b055e32446c08d3b0892001c7c88011033e2fec02d806f01c63b2c5b98b87149a1bbc0e84011800a0e5c0038aa51f7a00444058811007d004600283d50ce619c42c980c2801f001c00780310002003c003815d0a5a00444bd8fc91d42384c6ae83b903561a9435a890701ae188c01386f70b750046003817d000200141ea8011001e001c0068ad7089201ec1cb80f71a76218c6488c9b192636046df82af19ee004c0788f5304b61b4c23f82410822104c3ec8ca31416223400b8ee5036e20445fb4017800a0e5c1ea85cd11962e2c04240118772003e0028001000e05742968119001e00cc00880170c2225ec0be8e13096a35744da4017800a000409a8011093a05bc0c9800d001e001c01988dd0d5205742968ad7089201ec0be8165072e12d425084ad01b608dc088818110c6328c30a8fc903e632546498dd707b6309c67b888b080a35d41148d791236336400f401180020014006800f000e00cc46e86a90a5a0044424897b1d8a05f41cb8ca3137a08c458689dc8023001c008817c801f0004003852d02ba046409a800d01460cc41958261083a0c046ae847311120fc41fa817502de003a008c00500020f5456b807b072e218c6498cf7192a309c6488d811a76001c0ae844911ba184477a8ca30022104c120847f04b6036c014816519de019487c400d801a005c1d6802c802f00341cf800507aa001c03d801d1016204400b8e7507322b444318c911936360471c8e8f015a00040028dfd001a) (ReplayFast.packedGroup 4 0x23c40054003800e010c024800f1cea000c029805119363a3c008801300aa02fa003c033000e326c747801f003200ec0158e75003600bc016842d00b5001e0078051003200cc001c00300aa013a001c0070006010202ec003053500163808004800300046aa40098d3e002202dc003046501663df800480af001c353405580e20012029c007042a0022028c7330009012e00180011cc10126000800312f5011e0038462808b001c0504043800606aa01fc001153500f600181a48077001c0cc40398002339201bc00302c100d6258800880670eb40044031872e0012017c4b5001100b62a48008805713e4004402980122b5c00240278d460012012c00515b20022011c3b9001100863548004803b000c3464019873e0022007c0030012001c023805e8017001400080090dde1d9456b8a6914ca266451f8d091a160f4c00c84331a0d000e003817f000a001c00080090016000c0d7802115ae003c07b84b1072e0f54672800d03ae206402e8c91193636046df8e391986097407080550da61c0433d869f0dae008c51f814714a63422001c009001e00541cf8002802b0ec40044003800a002400780f709620e5c0108ad70e6632446c0825b19363a3c71c800308fe12142a4867b0049000e002800900020e5c00780f707aa008456b87331922)) (q (ReplayFast.packedGroup 2 0x8c00b8049006e00ec09a8001008e0cc2001c007001e000c00d800500a2010c01b804502ca006c024800a800b324471c8d810006001c0218049006e003c01a80f7094a005402c825d007600f401c867b00120014005c05d009a04a406580c9003a00fc7504005992633dc6488e391b7e0084002821f00ae) (ReplayFast.packedGroup 0 0x3600c40008029004a012c02180271e99000600680070006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  intro h24 h80 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z3067,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u89 Z1324 89),Z3603,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1881⟩,⟨⟨Z160,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z160,Z160⟩,⟨Z744,Z3222,Z744,Z744⟩,⟨(R u25 Z1460 25),Z3738,(R u25 Z1460 25),(R u25 Z1460 25)⟩,Z2019⟩,⟨⟨Z273,(R u113 Z2719 113),Z273,Z273⟩,⟨Z968,Z3309,Z968,Z968⟩,⟨Z1568,Z3865,Z1568,Z1568⟩,(R u41 Z2122 41)⟩,⟨⟨(R u24 Z359 24),Z2840,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1174,Z3439,Z1174,Z1174⟩,Z1755,Z2265⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2398,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z633,(R Z3102 u116 116),Z633,Z633⟩,⟨(R u89 Z1378 89),Z3637,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R Z1918 u97 97)⟩,⟨⟨Z185,(R u113 Z2558 113),Z185,Z185⟩,⟨(R u80 Z807 80),Z3255,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1503,Z3769,Z1503,Z1503⟩,Z2037⟩,⟨⟨Z293,(R u118 Z2777 118),Z293,Z293⟩,⟨Z1017,Z3326,Z1017,Z1017⟩,⟨Z1593,Z3881,Z1593,Z1593⟩,Z2169⟩,⟨⟨Z472,Z2963,Z472,Z472⟩,⟨(R u24 Z1204 24),Z3465,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R Z1788 u33 33),(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2424,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z671,Z3133,Z671,Z671⟩,⟨Z1409,Z3666,Z1409,Z1409⟩,Z1955⟩,⟨⟨(R u1 Z213 1),(R u113 Z2617 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z823 80),Z3272,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1522,Z3821,Z1522,Z1522⟩,Z2060⟩,⟨⟨Z315,Z2794,Z315,Z315⟩,⟨(R Z1067 u17 17),Z3365,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1613,Z3908,Z1613,Z1613⟩,(R u105 Z2208 105)⟩,⟨⟨(R Z510 u73 73),Z3005,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u24 Z1220 24),Z3525,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z1820,Z2337⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2460 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z700 80),(R Z3180 u54 54),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1433,Z3699,Z1433,Z1433⟩,Z1992⟩,⟨⟨Z255,Z2647,Z255,Z255⟩,⟨Z923,Z3293,Z923,Z923⟩,⟨Z1545,Z3848,Z1545,Z1545⟩,Z2077⟩,⟨⟨Z336,Z2817,Z336,Z336⟩,⟨Z1126,Z3399,Z1126,Z1126⟩,Z1725,Z2238⟩,⟨⟨(R Z560 u73 73),Z3035,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u25 Z1291 25),Z3564,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1849,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z598 80),Z3074,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u25 Z1343 25),Z3612,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1891⟩,⟨⟨Z173,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z173,Z173⟩,⟨(R Z748 u16 16),Z3228,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u89 Z1474 89),Z3745,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2025⟩,⟨⟨Z281,(R u118 Z2762 118),Z281,Z281⟩,⟨Z972,Z3313,Z972,Z972⟩,⟨Z1573,Z3869,Z1573,Z1573⟩,(R u41 Z2126 41)⟩,⟨⟨(R u80 Z381 80),(R u118 Z2868 118),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1189,Z3447,Z1189,Z1189⟩,(R Z1762 u97 97),Z2269⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2402,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z640 u9 9),Z3107,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1383 89),Z3644,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1929⟩,⟨⟨Z189,(R u49 Z2578 49),Z189,Z189⟩,⟨(R u80 Z811 80),Z3260,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1510,Z3776,Z1510,Z1510⟩,Z2041⟩,⟨⟨Z298,(R u118 Z2781 118),Z298,Z298⟩,⟨(R (R Z1037 u88 88) u116 116),Z3333,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1597,Z3885,Z1597,Z1597⟩,(R u41 Z2173 41)⟩,⟨⟨Z478,Z2983,Z478,Z478⟩,⟨(R u24 Z1208 24),Z3493,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1797,(R u105 Z2308 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2428,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z679,Z3146,Z679,Z679⟩,⟨Z1413,Z3672,Z1413,Z1413⟩,(R u118 Z1960 118)⟩,⟨⟨(R u65 Z226 65),Z2635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u80 Z827 80),Z3276,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1530,Z3825,Z1530,Z1530⟩,Z2064⟩,⟨⟨Z319,Z2801,Z319,Z319⟩,⟨Z1072,Z3373,Z1072,Z1072⟩,⟨(R Z1629 u16 16),Z3914,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u105 Z2212 105)⟩,⟨⟨Z519,Z3009,Z519,Z519⟩,⟨(R u24 Z1226 24),Z3545,(R u24 Z1226 24),(R u24 Z1226 24)⟩,Z1832,Z2341⟩⟩,⟨⟨⟨Z147,(R u80 Z2468 80),Z147,Z147⟩,⟨(R u80 Z713 80),(R Z3184 u54 54),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1437,Z3706,Z1437,Z1437⟩,Z1997⟩,⟨⟨Z260,Z2652,Z260,Z260⟩,⟨Z928,Z3297,Z928,Z928⟩,⟨Z1552,Z3853,Z1552,Z1552⟩,Z2082⟩,⟨⟨Z343,Z2821,Z343,Z343⟩,⟨(R u118 Z1131 118),Z3417,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1730,Z2242⟩,⟨⟨Z565,Z3045,Z565,Z565⟩,⟨(R u25 Z1295 25),Z3574,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R Z1865 u116 116),Z2366⟩⟩⟩,⟨⟨⟨⟨Z35,Z2387,Z35,Z35⟩,⟨(R u80 Z609 80),Z3081,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u25 Z1353 25),Z3616,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1899⟩,⟨⟨Z177,(R u49 Z2530 49),Z177,Z177⟩,⟨(R u80 Z755 80),Z3233,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u89 Z1484 89),Z3759,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2029⟩,⟨⟨Z285,(R u118 Z2769 118),Z285,Z285⟩,⟨(R Z986 u81 81),Z3318,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1582,Z3873,Z1582,Z1582⟩,(R u105 Z2145 105)⟩,⟨⟨(R u80 Z388 80),(R (R Z2891 u88 88) u116 116),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1195 u88 88),Z3454,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1771,Z2276⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2413,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z647,Z3114,Z647,Z647⟩,⟨Z1400,Z3651,Z1400,Z1400⟩,Z1942⟩,⟨⟨Z194,(R u49 Z2589 49),Z194,Z194⟩,⟨(R u80 Z815 80),Z3264,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1514,Z3793,Z1514,Z1514⟩,Z2045⟩,⟨⟨Z304,(R u118 Z2785 118),Z304,Z304⟩,⟨(R (R Z1041 u88 88) u116 116),Z3339,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1601,Z3896,Z1601,Z1601⟩,(R u41 Z2185 41)⟩,⟨⟨(R Z483 u9 9),Z2987,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u24 Z1212 24),Z3503,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z1801,(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2433,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z689,(R Z3156 u121 121),Z689,Z689⟩,⟨Z1425,Z3679,Z1425,Z1425⟩,(R u118 Z1969 118)⟩,⟨⟨(R u65 Z233 65),Z2639,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z904 u17 17),Z3280,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1537,Z3829,Z1537,Z1537⟩,Z2068⟩,⟨⟨Z328,Z2805,Z328,Z328⟩,⟨Z1082,Z3384,Z1082,Z1082⟩,(R u80 Z1642 80),Z2230⟩,⟨⟨Z529,(R Z3021 u57 57),Z529,Z529⟩,⟨(R u25 Z1261 25),Z3550,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1839,Z2345⟩⟩,⟨⟨⟨Z151,(R u80 Z2476 80),Z151,Z151⟩,⟨Z736,(R u118 Z3192 118),Z736,Z736⟩,⟨Z1441,Z3716,Z1441,Z1441⟩,Z2001⟩,⟨⟨Z264,(R u49 Z2698 49),Z264,Z264⟩,⟨Z936,Z3301,Z936,Z936⟩,⟨Z1557,Z3857,Z1557,Z1557⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z347,Z2828,Z347,Z347⟩,⟨Z1148,Z3425,Z1148,Z1148⟩,(R Z1736 u33 33),Z2257⟩,⟨⟨Z573,Z3052,Z573,Z573⟩,⟨(R u89 Z1315 89),Z3581,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1869 u116 116),Z2370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2391,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z620,Z3097,Z620,Z620⟩,⟨Z1366,Z3620,Z1366,Z1366⟩,Z1911⟩,⟨⟨Z181,(R u118 (R u113 Z2554 113) 118),Z181,Z181⟩,⟨Z776,Z3244,Z776,Z776⟩,⟨(R u89 Z1491 89),Z3763,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2033⟩,⟨⟨Z289,(R u118 Z2773 118),Z289,Z289⟩,⟨(R u24 Z1006 24),Z3322,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1586,Z3877,Z1586,Z1586⟩,(R u105 Z2149 105)⟩,⟨⟨(R Z402 u88 88),Z2959,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1199 u88 88),Z3460,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1775,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2417,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z658,Z3121,Z658,Z658⟩,⟨Z1405,Z3656,Z1405,Z1405⟩,(R Z1948 u54 54)⟩,⟨⟨(R u1 Z201 1),(R u113 Z2613 113),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z819 80),Z3268,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1518,Z3806,Z1518,Z1518⟩,Z2050⟩,⟨⟨Z308,Z2790,Z308,Z308⟩,⟨Z1058,Z3343,Z1058,Z1058⟩,⟨Z1605,Z3902,Z1605,Z1605⟩,(R u105 Z2198 105)⟩,⟨⟨Z504,(R Z2996 u121 121),Z504,Z504⟩,⟨(R u24 Z1216 24),Z3519,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R Z1813 u97 97),Z2329⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2456,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z694 u16 16),Z3165,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1429,Z3684,Z1429,Z1429⟩,Z1988⟩,⟨⟨Z244,Z2643,Z244,Z244⟩,⟨(R Z908 u17 17),Z3284,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1541,Z3842,Z1541,Z1541⟩,Z2073⟩,⟨⟨Z332,Z2810,Z332,Z332⟩,⟨(R Z1094 u81 81),Z3393,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1654 u88 88),Z2234⟩,⟨⟨(R Z536 u9 9),Z3031,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1277 89),Z3557,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1843,Z2349⟩⟩,⟨⟨⟨Z156,Z2482,Z156,Z156⟩,⟨Z740,(R u118 Z3201 118),Z740,Z740⟩,⟨(R u25 Z1452 25),Z3722,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2015⟩,⟨⟨Z268,(R u118 (R u113 Z2712 113) 118),Z268,Z268⟩,⟨(R Z959 u17 17),Z3305,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1561,Z3861,Z1561,Z1561⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z353,Z2832,Z353,Z353⟩,⟨(R u24 Z1156 24),Z3433,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1751,Z2261⟩,⟨⟨Z580,Z3060,Z580,Z580⟩,⟨(R u89 Z1319 89),Z3595,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1874,Z2374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2379,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z590 u16 16),Z3068,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1340,Z3608,Z1340,Z1340⟩,Z1885⟩,⟨⟨Z161,(R u113 Z2506 113),Z161,Z161⟩,⟨(R Z745 u16 16),Z3224,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u25 Z1464 25),Z3739,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2021⟩,⟨⟨Z275,(R u113 Z2720 113),Z275,Z275⟩,⟨Z969,Z3310,Z969,Z969⟩,⟨Z1569,Z3866,Z1569,Z1569⟩,(R u41 Z2123 41)⟩,⟨⟨(R u24 Z365 24),(R u24 Z2847 24),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1185,Z3441,Z1185,Z1185⟩,Z1756,Z2266⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z634,(R Z3103 u116 116),Z634,Z634⟩,⟨(R u89 Z1380 89),Z3639,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1922 u97 97)⟩,⟨⟨Z186,Z2575,Z186,Z186⟩,⟨(R u80 Z808 80),Z3256,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1504,Z3771,Z1504,Z1504⟩,Z2038⟩,⟨⟨Z295,(R u118 Z2778 118),Z295,Z295⟩,⟨Z1018,Z3327,Z1018,Z1018⟩,⟨Z1594,Z3882,Z1594,Z1594⟩,Z2170⟩,⟨⟨Z474,Z2965,Z474,Z474⟩,⟨(R u24 Z1205 24),Z3467,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z1789 u33 33),Z2300⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2425,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z676,Z3134,Z676,Z676⟩,⟨Z1410,Z3668,Z1410,Z1410⟩,(R u118 Z1956 118)⟩,⟨⟨Z218,(R Z2626 u116 116),Z218,Z218⟩,⟨(R u80 Z824 80),Z3273,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1525,Z3822,Z1525,Z1525⟩,Z2061⟩,⟨⟨Z316,Z2795,Z316,Z316⟩,⟨(R Z1068 u17 17),Z3366,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u24 Z1615 24),Z3909,(R u24 Z1615 24),(R u24 Z1615 24)⟩,(R u105 Z2209 105)⟩,⟨⟨Z512,Z3006,Z512,Z512⟩,⟨(R u24 Z1221 24),Z3528,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z1821,Z2338⟩⟩,⟨⟨⟨Z139,(R Z2461 u16 16),Z139,Z139⟩,⟨(R u80 Z701 80),Z3181,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1434,Z3701,Z1434,Z1434⟩,Z1993⟩,⟨⟨Z256,Z2648,Z256,Z256⟩,⟨Z924,Z3294,Z924,Z924⟩,⟨Z1546,Z3849,Z1546,Z1546⟩,Z2078⟩,⟨⟨Z340,Z2818,Z340,Z340⟩,⟨Z1127,Z3412,Z1127,Z1127⟩,Z1726,Z2239⟩,⟨⟨(R Z561 u73 73),Z3042,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u25 Z1292 25),Z3566,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1851,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z602 80),Z3075,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u25 Z1344 25),Z3613,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1894 u33 33)⟩,⟨⟨Z174,Z2522,Z174,Z174⟩,⟨(R Z749 u16 16),Z3229,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u89 Z1478 89),Z3746,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2026⟩,⟨⟨Z282,(R u118 Z2763 118),Z282,Z282⟩,⟨Z980,Z3314,Z980,Z980⟩,⟨Z1575,Z3870,Z1575,Z1575⟩,(R u41 Z2127 41)⟩,⟨⟨Z383,(R u118 Z2869 118),Z383,Z383⟩,⟨Z1191,Z3449,Z1191,Z1191⟩,(R Z1763 u97 97),Z2271⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2410,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z643 u9 9),Z3108,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1392,Z3645,Z1392,Z1392⟩,Z1931⟩,⟨⟨Z191,(R u49 Z2579 49),Z191,Z191⟩,⟨(R u80 Z812 80),Z3261,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1511,Z3782,Z1511,Z1511⟩,Z2042⟩,⟨⟨Z299,(R u118 Z2782 118),Z299,Z299⟩,⟨(R (R Z1038 u88 88) u116 116),Z3334,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1598,Z3886,Z1598,Z1598⟩,(R u41 Z2174 41)⟩,⟨⟨(R Z480 u9 9),Z2984,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u24 Z1209 24),Z3495,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1798,(R u105 Z2309 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z680,Z3147,Z680,Z680⟩,⟨Z1414,Z3674,Z1414,Z1414⟩,(R u118 Z1964 118)⟩,⟨⟨(R u65 Z227 65),Z2636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u80 Z828 80),Z3277,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1534,Z3826,Z1534,Z1534⟩,Z2065⟩,⟨⟨Z320,Z2802,Z320,Z320⟩,⟨Z1076,Z3375,Z1076,Z1076⟩,⟨(R u80 Z1635 80),Z3915,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2223⟩,⟨⟨Z520,Z3016,Z520,Z520⟩,⟨(R u24 Z1227 24),Z3546,(R u24 Z1227 24),(R u24 Z1227 24)⟩,Z1833,Z2342⟩⟩,⟨⟨⟨Z148,(R u80 Z2470 80),Z148,Z148⟩,⟨Z722,(R u118 Z3189 118),Z722,Z722⟩,⟨Z1438,Z3708,Z1438,Z1438⟩,Z1998⟩,⟨⟨Z261,Z2681,Z261,Z261⟩,⟨(R Z932 u81 81),Z3298,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1553,Z3854,Z1553,Z1553⟩,(R u41 Z2085 41)⟩,⟨⟨Z344,Z2822,Z344,Z344⟩,⟨(R u118 Z1139 118),Z3418,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1731,Z2243⟩,⟨⟨Z567,(R Z3048 u121 121),Z567,Z567⟩,⟨(R u25 Z1296 25),Z3575,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1866,Z2367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z610 80),Z3082,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u25 Z1354 25),Z3617,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1900⟩,⟨⟨Z178,(R u49 Z2532 49),Z178,Z178⟩,⟨(R u80 Z758 80),Z3234,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u89 Z1485 89),Z3760,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2030⟩,⟨⟨Z286,(R u118 Z2770 118),Z286,Z286⟩,⟨(R Z988 u81 81),Z3319,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1583,Z3874,Z1583,Z1583⟩,(R u105 Z2146 105)⟩,⟨⟨(R u80 Z390 80),Z2946,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1196 u88 88),Z3455,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1772,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2414,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z652,Z3115,Z652,Z652⟩,⟨Z1401,Z3652,Z1401,Z1401⟩,(R Z1945 u54 54)⟩,⟨⟨(R u1 Z195 1),(R u49 Z2591 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z816 80),Z3265,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1515,Z3794,Z1515,Z1515⟩,Z2046⟩,⟨⟨Z305,(R u118 Z2786 118),Z305,Z305⟩,⟨Z1042,Z3340,Z1042,Z1042⟩,⟨Z1602,Z3897,Z1602,Z1602⟩,(R u41 Z2186 41)⟩,⟨⟨(R Z484 u9 9),Z2988,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u24 Z1213 24),Z3505,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1808,(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2434,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z690,(R Z3157 u121 121),Z690,Z690⟩,⟨Z1426,Z3680,Z1426,Z1426⟩,(R u118 Z1970 118)⟩,⟨⟨(R u65 Z237 65),Z2640,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z905 u17 17),Z3281,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1538,Z3830,Z1538,Z1538⟩,Z2069⟩,⟨⟨Z329,Z2806,Z329,Z329⟩,⟨Z1083,Z3385,Z1083,Z1083⟩,(R u80 Z1644 80),Z2231⟩,⟨⟨Z530,(R Z3023 u57 57),Z530,Z530⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3551,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1840,Z2346⟩⟩,⟨⟨⟨Z152,(R u80 Z2477 80),Z152,Z152⟩,⟨Z737,(R u118 Z3193 118),Z737,Z737⟩,⟨Z1443,Z3718,Z1443,Z1443⟩,Z2002⟩,⟨⟨Z265,(R u49 Z2700 49),Z265,Z265⟩,⟨Z956,Z3302,Z956,Z956⟩,⟨Z1558,Z3858,Z1558,Z1558⟩,(R u105 Z2101 105)⟩,⟨⟨Z348,Z2829,Z348,Z348⟩,⟨(R u24 Z1151 24),Z3427,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R Z1737 u33 33),Z2258⟩,⟨⟨Z574,Z3054,Z574,Z574⟩,⟨(R u89 Z1316 89),Z3582,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1870 u116 116),Z2371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z621,(R Z3099 u116 116),Z621,Z621⟩,⟨(R u89 Z1368 89),Z3632,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1912⟩,⟨⟨Z182,(R u118 (R u113 Z2555 113) 118),Z182,Z182⟩,⟨(R u80 Z804 80),Z3247,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1497,Z3764,Z1497,Z1497⟩,Z2034⟩,⟨⟨Z290,(R u118 Z2774 118),Z290,Z290⟩,⟨(R u24 Z1007 24),Z3323,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1587,Z3878,Z1587,Z1587⟩,(R u105 Z2151 105)⟩,⟨⟨Z459,Z2960,Z459,Z459⟩,⟨Z1200,Z3462,Z1200,Z1200⟩,Z1782,(R u41 Z2289 41)⟩⟩,⟨⟨⟨Z87,Z2418,Z87,Z87⟩,⟨(R Z666 u73 73),Z3125,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1406,Z3660,Z1406,Z1406⟩,(R Z1949 u54 54)⟩,⟨⟨(R u1 Z205 1),(R u113 Z2614 113),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u80 Z820 80),Z3269,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1519,Z3808,Z1519,Z1519⟩,Z2057⟩,⟨⟨Z309,Z2791,Z309,Z309⟩,⟨(R Z1063 u17 17),Z3345,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1606,Z3903,Z1606,Z1606⟩,(R u105 Z2199 105)⟩,⟨⟨(R Z507 u73 73),(R Z2997 u121 121),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u24 Z1217 24),Z3521,(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R Z1815 u97 97),Z2331⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2457 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z695 u16 16),Z3168,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1430,Z3686,Z1430,Z1430⟩,Z1989⟩,⟨⟨Z247,Z2644,Z247,Z247⟩,⟨Z920,Z3290,Z920,Z920⟩,⟨Z1542,Z3843,Z1542,Z1542⟩,Z2074⟩,⟨⟨Z333,Z2813,Z333,Z333⟩,⟨Z1095,Z3394,Z1095,Z1095⟩,Z1712,Z2235⟩,⟨⟨(R Z538 u9 9),Z3032,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3559,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1844,Z2351⟩⟩,⟨⟨⟨Z157,(R u49 Z2490 49),Z157,Z157⟩,⟨Z741,(R u118 Z3202 118),Z741,Z741⟩,⟨(R u25 Z1453 25),Z3724,(R u25 Z1453 25),(R u25 Z1453 25)⟩,Z2016⟩,⟨⟨Z269,(R u118 (R u113 Z2713 113) 118),Z269,Z269⟩,⟨(R Z960 u17 17),Z3306,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1562,Z3862,Z1562,Z1562⟩,Z2117⟩,⟨⟨Z354,Z2833,Z354,Z354⟩,⟨(R u24 Z1157 24),Z3434,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1752,Z2262⟩,⟨⟨Z581,Z3061,Z581,Z581⟩,⟨(R u89 Z1321 89),Z3598,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1875,Z2375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2380,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z591 u16 16),Z3072,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1341,Z3609,Z1341,Z1341⟩,Z1886⟩,⟨⟨Z165,(R u113 Z2507 113),Z165,Z165⟩,⟨(R Z746 u16 16),Z3226,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u25 Z1466 25),Z3741,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2022⟩,⟨⟨Z276,(R u113 Z2725 113),Z276,Z276⟩,⟨Z970,Z3311,Z970,Z970⟩,⟨Z1570,Z3867,Z1570,Z1570⟩,(R u41 Z2124 41)⟩,⟨⟨(R u24 Z369 24),(R u24 Z2858 24),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1186,Z3445,Z1186,Z1186⟩,Z1757,Z2267⟩⟩,⟨⟨⟨Z61,Z2400,Z61,Z61⟩,⟨Z638,(R Z3104 u116 116),Z638,Z638⟩,⟨(R u89 Z1381 89),Z3641,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z1923 u97 97)⟩,⟨⟨Z187,(R u49 Z2576 49),Z187,Z187⟩,⟨(R u80 Z809 80),Z3258,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1508,Z3773,Z1508,Z1508⟩,Z2039⟩,⟨⟨Z296,(R u118 Z2779 118),Z296,Z296⟩,⟨Z1023,Z3328,Z1023,Z1023⟩,⟨Z1595,Z3883,Z1595,Z1595⟩,(R u41 Z2171 41)⟩,⟨⟨Z475,(R Z2970 u57 57),Z475,Z475⟩,⟨(R u24 Z1206 24),Z3488,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z1791 u33 33),(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2426,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z677,Z3135,Z677,Z677⟩,⟨Z1411,Z3670,Z1411,Z1411⟩,Z1957⟩,⟨⟨(R u65 Z221 65),Z2633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z825 80),Z3274,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1528,Z3823,Z1528,Z1528⟩,Z2062⟩,⟨⟨Z317,Z2796,Z317,Z317⟩,⟨Z1070,Z3370,Z1070,Z1070⟩,⟨(R u24 Z1617 24),Z3910,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u105 Z2210 105)⟩,⟨⟨Z517,Z3007,Z517,Z517⟩,⟨(R u24 Z1222 24),Z3534,(R u24 Z1222 24),(R u24 Z1222 24)⟩,Z1826,Z2339⟩⟩,⟨⟨⟨Z141,(R u80 Z2465 80),Z141,Z141⟩,⟨Z703,(R Z3182 u54 54),Z703,Z703⟩,⟨Z1435,Z3703,Z1435,Z1435⟩,Z1994⟩,⟨⟨Z257,Z2650,Z257,Z257⟩,⟨Z925,Z3295,Z925,Z925⟩,⟨Z1550,Z3850,Z1550,Z1550⟩,Z2080⟩,⟨⟨Z341,Z2819,Z341,Z341⟩,⟨(R u118 Z1128 118),Z3413,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1727,Z2240⟩,⟨⟨(R Z562 u73 73),Z3043,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u25 Z1293 25),Z3570,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1859,Z2364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z607,Z3077,Z607,Z607⟩,⟨(R u25 Z1345 25),Z3614,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z175,(R u49 Z2524 49),Z175,Z175⟩,⟨(R u80 Z752 80),Z3231,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u89 Z1479 89),Z3756,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2027⟩,⟨⟨Z283,(R u118 Z2764 118),Z283,Z283⟩,⟨Z981,Z3316,Z981,Z981⟩,⟨Z1579,Z3871,Z1579,Z1579⟩,Z2143⟩,⟨⟨(R u80 Z384 80),Z2874,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1192,Z3451,Z1192,Z1192⟩,Z1765,Z2272⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2411,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z644 u9 9),Z3109,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1394,Z3647,Z1394,Z1394⟩,Z1933⟩,⟨⟨Z192,(R u49 Z2586 49),Z192,Z192⟩,⟨(R u80 Z813 80),Z3262,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1512,Z3784,Z1512,Z1512⟩,Z2043⟩,⟨⟨Z300,(R u118 Z2783 118),Z300,Z300⟩,⟨(R Z1039 u116 116),Z3335,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1599,Z3888,Z1599,Z1599⟩,(R u41 Z2183 41)⟩,⟨⟨(R Z481 u9 9),Z2985,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u24 Z1210 24),Z3496,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1799,(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2431,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z681,(R Z3152 u121 121),Z681,Z681⟩,⟨Z1416,Z3675,Z1416,Z1416⟩,(R u118 Z1966 118)⟩,⟨⟨(R u65 Z231 65),Z2637,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u80 Z829 80),Z3278,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1535,Z3827,Z1535,Z1535⟩,Z2066⟩,⟨⟨Z323,Z2803,Z323,Z323⟩,⟨Z1077,Z3376,Z1077,Z1077⟩,⟨(R u80 Z1638 80),Z3916,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2228⟩,⟨⟨Z521,Z3017,Z521,Z521⟩,⟨(R u25 Z1256 25),Z3547,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1834,Z2343⟩⟩,⟨⟨⟨Z149,(R u80 Z2471 80),Z149,Z149⟩,⟨Z724,Z3190,Z724,Z724⟩,⟨Z1439,Z3710,Z1439,Z1439⟩,Z1999⟩,⟨⟨Z262,(R u49 Z2692 49),Z262,Z262⟩,⟨(R Z933 u81 81),Z3299,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1555,Z3855,Z1555,Z1555⟩,(R u41 Z2086 41)⟩,⟨⟨Z345,Z2823,Z345,Z345⟩,⟨(R u118 Z1140 118),Z3422,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1734 u33 33),Z2254⟩,⟨⟨Z568,(R Z3049 u121 121),Z568,Z568⟩,⟨(R u25 Z1298 25),Z3578,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1867 u116 116),Z2368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2389,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z615,Z3088,Z615,Z615⟩,⟨(R u25 Z1355 25),Z3618,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1901⟩,⟨⟨Z179,(R Z2548 u54 54),Z179,Z179⟩,⟨(R u80 Z759 80),Z3235,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u89 Z1486 89),Z3761,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2031⟩,⟨⟨Z287,(R u118 Z2771 118),Z287,Z287⟩,⟨Z989,Z3320,Z989,Z989⟩,⟨Z1584,Z3875,Z1584,Z1584⟩,(R u105 Z2147 105)⟩,⟨⟨(R u80 Z394 80),Z2957,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1197 u88 88),Z3456,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1773,(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2415,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z653,Z3119,Z653,Z653⟩,⟨Z1402,Z3653,Z1402,Z1402⟩,Z1946⟩,⟨⟨(R u1 Z199 1),Z2600,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z817 80),Z3266,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1516,Z3801,Z1516,Z1516⟩,Z2047⟩,⟨⟨Z306,Z2787,Z306,Z306⟩,⟨Z1046,Z3341,Z1046,Z1046⟩,⟨Z1603,Z3898,Z1603,Z1603⟩,Z2195⟩,⟨⟨Z498,Z2990,Z498,Z498⟩,⟨(R u24 Z1214 24),Z3506,(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z1809,(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2435,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z692 u16 16),Z3158,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1427,Z3682,Z1427,Z1427⟩,Z1972⟩,⟨⟨(R u65 Z238 65),Z2641,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z906 u17 17),Z3282,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1539,Z3831,Z1539,Z1539⟩,Z2070⟩,⟨⟨Z330,Z2807,Z330,Z330⟩,⟨(R Z1091 u81 81),Z3388,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u80 Z1648 80),Z2232⟩,⟨⟨Z532,(R Z3025 u57 57),Z532,Z532⟩,⟨(R u89 Z1272 89),Z3553,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1841,Z2347⟩⟩,⟨⟨⟨Z154,(R u80 Z2479 80),Z154,Z154⟩,⟨Z738,(R u118 Z3198 118),Z738,Z738⟩,⟨Z1447,Z3719,Z1447,Z1447⟩,Z2010⟩,⟨⟨Z266,(R Z2705 u54 54),Z266,Z266⟩,⟨(R Z957 u17 17),Z3303,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1559,Z3859,Z1559,Z1559⟩,(R u105 Z2102 105)⟩,⟨⟨Z351,Z2830,Z351,Z351⟩,⟨(R u24 Z1152 24),Z3428,(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z1749,Z2259⟩,⟨⟨Z575,Z3055,Z575,Z575⟩,⟨(R u89 Z1317 89),Z3589,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1871,Z2372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2396,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z622,(R Z3100 u116 116),Z622,Z622⟩,⟨(R u89 Z1369 89),Z3633,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1913⟩,⟨⟨Z183,(R u113 Z2556 113),Z183,Z183⟩,⟨(R u80 Z805 80),Z3250,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1500,Z3765,Z1500,Z1500⟩,Z2035⟩,⟨⟨Z291,(R u118 Z2775 118),Z291,Z291⟩,⟨(R u24 Z1008 24),Z3324,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1588,Z3879,Z1588,Z1588⟩,(R u105 Z2152 105)⟩,⟨⟨Z470,Z2961,Z470,Z470⟩,⟨(R u24 Z1202 24),Z3463,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1783,(R u41 Z2293 41)⟩⟩,⟨⟨⟨Z88,Z2422,Z88,Z88⟩,⟨(R Z667 u73 73),(R Z3130 u57 57),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1407,Z3661,Z1407,Z1407⟩,(R Z1950 u54 54)⟩,⟨⟨(R u1 Z207 1),(R u113 Z2615 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z821 80),Z3270,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1520,Z3818,Z1520,Z1520⟩,Z2058⟩,⟨⟨Z310,Z2792,Z310,Z310⟩,⟨(R Z1064 u17 17),Z3349,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u24 Z1608 24),Z3904,(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R u105 Z2200 105)⟩,⟨⟨(R Z508 u73 73),Z2999,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u24 Z1218 24),Z3522,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R Z1817 u97 97),Z2332⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2458 u16 16),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z697 u16 16),Z3177,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1431,Z3688,Z1431,Z1431⟩,Z1990⟩,⟨⟨Z249,Z2645,Z249,Z249⟩,⟨Z921,Z3291,Z921,Z921⟩,⟨Z1543,Z3845,Z1543,Z1543⟩,Z2075⟩,⟨⟨Z334,Z2815,Z334,Z334⟩,⟨(R u24 Z1109 24),Z3395,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z1723,Z2236⟩,⟨⟨Z555,Z3033,Z555,Z555⟩,⟨Z1288,Z3560,Z1288,Z1288⟩,Z1846,Z2354⟩⟩,⟨⟨⟨Z158,(R u49 Z2491 49),Z158,Z158⟩,⟨Z742,Z3207,Z742,Z742⟩,⟨(R u25 Z1454 25),Z3733,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2017⟩,⟨⟨Z270,(R u118 (R u113 Z2714 113) 118),Z270,Z270⟩,⟨(R Z962 u17 17),Z3307,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1563,Z3863,Z1563,Z1563⟩,(R u41 Z2119 41)⟩,⟨⟨(R u24 Z356 24),Z2834,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1158 24),Z3436,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1753,Z2263⟩,⟨⟨(R Z586 u16 16),Z3062,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u89 Z1322 89),Z3601,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1879,Z2376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2381,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u80 Z596 80),Z3073,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u25 Z1342 25),Z3610,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1887⟩,⟨⟨Z172,(R u113 Z2511 113),Z172,Z172⟩,⟨(R Z747 u16 16),Z3227,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1471,Z3742,Z1471,Z1471⟩,Z2024⟩,⟨⟨Z277,(R u113 Z2726 113),Z277,Z277⟩,⟨Z971,Z3312,Z971,Z971⟩,⟨Z1572,Z3868,Z1572,Z1572⟩,(R u41 Z2125 41)⟩,⟨⟨(R Z375 u16 16),(R Z2861 u54 54),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1187,Z3446,Z1187,Z1187⟩,(R Z1761 u97 97),Z2268⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2401,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z639 u9 9),Z3105,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1382 89),Z3642,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1924⟩,⟨⟨Z188,(R u49 Z2577 49),Z188,Z188⟩,⟨(R u80 Z810 80),Z3259,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1509,Z3774,Z1509,Z1509⟩,Z2040⟩,⟨⟨Z297,(R u118 Z2780 118),Z297,Z297⟩,⟨Z1029,Z3331,Z1029,Z1029⟩,⟨Z1596,Z3884,Z1596,Z1596⟩,(R u41 Z2172 41)⟩,⟨⟨Z476,(R Z2971 u57 57),Z476,Z476⟩,⟨(R u24 Z1207 24),Z3491,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1796,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2427,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z678,Z3145,Z678,Z678⟩,⟨Z1412,Z3671,Z1412,Z1412⟩,(R u118 Z1958 118)⟩,⟨⟨(R u65 Z225 65),Z2634,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u80 Z826 80),Z3275,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1529,Z3824,Z1529,Z1529⟩,Z2063⟩,⟨⟨Z318,Z2797,Z318,Z318⟩,⟨Z1071,Z3372,Z1071,Z1071⟩,⟨(R u24 Z1624 24),Z3911,(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u105 Z2211 105)⟩,⟨⟨Z518,Z3008,Z518,Z518⟩,⟨(R u24 Z1224 24),Z3543,(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z1828,Z2340⟩⟩,⟨⟨⟨Z146,Z2467,Z146,Z146⟩,⟨(R u80 Z708 80),(R Z3183 u54 54),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1436,Z3704,Z1436,Z1436⟩,Z1996⟩,⟨⟨Z258,Z2651,Z258,Z258⟩,⟨Z927,Z3296,Z927,Z927⟩,⟨Z1551,Z3852,Z1551,Z1551⟩,Z2081⟩,⟨⟨Z342,Z2820,Z342,Z342⟩,⟨(R u118 Z1130 118),Z3415,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1729,Z2241⟩,⟨⟨(R Z564 u73 73),Z3044,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1294 25),Z3572,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1862,Z2365⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2386,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u80 Z608 80),Z3078,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u25 Z1352 25),Z3615,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z176,(R u49 Z2525 49),Z176,Z176⟩,⟨(R u80 Z753 80),Z3232,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u89 Z1480 89),Z3758,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2028⟩,⟨⟨Z284,(R u118 Z2768 118),Z284,Z284⟩,⟨(R Z983 u81 81),Z3317,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1581,Z3872,Z1581,Z1581⟩,(R u105 Z2144 105)⟩,⟨⟨Z386,(R u118 Z2880 118),Z386,Z386⟩,⟨Z1193,Z3452,Z1193,Z1193⟩,Z1770,Z2274⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z646,Z3113,Z646,Z646⟩,⟨Z1399,Z3649,Z1399,Z1399⟩,Z1939⟩,⟨⟨Z193,(R u49 Z2587 49),Z193,Z193⟩,⟨(R u80 Z814 80),Z3263,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1513,Z3792,Z1513,Z1513⟩,Z2044⟩,⟨⟨Z302,(R u118 Z2784 118),Z302,Z302⟩,⟨(R (R Z1040 u88 88) u116 116),Z3337,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1600,Z3893,Z1600,Z1600⟩,(R u41 Z2184 41)⟩,⟨⟨(R Z482 u9 9),Z2986,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u24 Z1211 24),Z3500,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1800,(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z113,Z2432,Z113,Z113⟩,⟨Z688,(R Z3153 u121 121),Z688,Z688⟩,⟨Z1418,Z3677,Z1418,Z1418⟩,(R u118 Z1967 118)⟩,⟨⟨(R u65 Z232 65),Z2638,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z883,Z3279,Z883,Z883⟩,⟨Z1536,Z3828,Z1536,Z1536⟩,Z2067⟩,⟨⟨Z326,Z2804,Z326,Z326⟩,⟨Z1078,Z3378,Z1078,Z1078⟩,Z1639,Z2229⟩,⟨⟨Z522,Z3018,Z522,Z522⟩,⟨(R u25 Z1257 25),Z3548,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1838,Z2344⟩⟩,⟨⟨⟨Z150,(R u80 Z2474 80),Z150,Z150⟩,⟨Z735,Z3191,Z735,Z735⟩,⟨Z1440,Z3713,Z1440,Z1440⟩,Z2000⟩,⟨⟨Z263,(R u49 Z2693 49),Z263,Z263⟩,⟨(R Z934 u81 81),Z3300,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1556,Z3856,Z1556,Z1556⟩,(R u41 Z2090 41)⟩,⟨⟨Z346,Z2827,Z346,Z346⟩,⟨(R Z1142 u88 88),Z3424,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z1735 u33 33),Z2255⟩,⟨⟨Z569,(R Z3051 u121 121),Z569,Z569⟩,⟨Z1314,Z3579,Z1314,Z1314⟩,(R Z1868 u116 116),Z2369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z618,Z3091,Z618,Z618⟩,⟨(R u25 Z1357 25),Z3619,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1907⟩,⟨⟨Z180,(R u118 (R u113 Z2553 113) 118),Z180,Z180⟩,⟨(R u80 Z760 80),Z3236,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u89 Z1490 89),Z3762,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2032⟩,⟨⟨Z288,(R u118 Z2772 118),Z288,Z288⟩,⟨Z999,Z3321,Z999,Z999⟩,⟨Z1585,Z3876,Z1585,Z1585⟩,(R u105 Z2148 105)⟩,⟨⟨(R u80 Z397 80),Z2958,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1198 u88 88),Z3458,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1774,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2416,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z654,Z3120,Z654,Z654⟩,⟨Z1404,Z3654,Z1404,Z1404⟩,(R Z1947 u54 54)⟩,⟨⟨(R u1 Z200 1),(R u113 Z2612 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z818 80),Z3267,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1517,Z3803,Z1517,Z1517⟩,Z2049⟩,⟨⟨Z307,Z2789,Z307,Z307⟩,⟨Z1050,Z3342,Z1050,Z1050⟩,⟨Z1604,Z3901,Z1604,Z1604⟩,(R u105 Z2197 105)⟩,⟨⟨Z503,(R Z2994 u121 121),Z503,Z503⟩,⟨(R u24 Z1215 24),Z3515,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z1810,Z2326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2438,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z693 u16 16),Z3164,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1428,Z3683,Z1428,Z1428⟩,Z1977⟩,⟨⟨(R u65 Z239 65),Z2642,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z907 u17 17),Z3283,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1540,Z3832,Z1540,Z1540⟩,Z2072⟩,⟨⟨Z331,Z2809,Z331,Z331⟩,⟨(R Z1093 u81 81),Z3392,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u80 Z1651 80),Z2233⟩,⟨⟨(R Z533 u9 9),Z3030,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u89 Z1273 89),Z3555,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1842,Z2348⟩⟩,⟨⟨⟨Z155,(R u80 Z2480 80),Z155,Z155⟩,⟨Z739,(R u118 Z3199 118),Z739,Z739⟩,⟨(R u25 Z1448 25),Z3721,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2012⟩,⟨⟨Z267,(R u118 (R u113 Z2708 113) 118),Z267,Z267⟩,⟨(R Z958 u17 17),Z3304,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1560,Z3860,Z1560,Z1560⟩,(R u105 Z2106 105)⟩,⟨⟨Z352,Z2831,Z352,Z352⟩,⟨(R u24 Z1153 24),Z3432,(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z1750,Z2260⟩,⟨⟨Z579,Z3056,Z579,Z579⟩,⟨(R u89 Z1318 89),Z3591,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1873,Z2373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2397,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z627,Z3101,Z627,Z627⟩,⟨(R u89 Z1371 89),Z3635,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1917⟩,⟨⟨Z184,(R u113 Z2557 113),Z184,Z184⟩,⟨(R u80 Z806 80),Z3252,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1502,Z3767,Z1502,Z1502⟩,Z2036⟩,⟨⟨Z292,(R u118 Z2776 118),Z292,Z292⟩,⟨Z1013,Z3325,Z1013,Z1013⟩,⟨Z1589,Z3880,Z1589,Z1589⟩,(R u105 Z2153 105)⟩,⟨⟨Z471,Z2962,Z471,Z471⟩,⟨(R u24 Z1203 24),Z3464,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z1784,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2423,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z670 u73 73),(R Z3131 u57 57),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1408,Z3665,Z1408,Z1408⟩,(R u118 Z1953 118)⟩,⟨⟨(R u1 Z212 1),(R u113 Z2616 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z822 80),Z3271,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1521,Z3820,Z1521,Z1521⟩,Z2059⟩,⟨⟨Z314,Z2793,Z314,Z314⟩,⟨(R Z1065 u17 17),Z3351,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u24 Z1611 24),Z3907,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u105 Z2207 105)⟩,⟨⟨(R Z509 u73 73),Z3004,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u24 Z1219 24),Z3524,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z1818,Z2333⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2459 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z698 80),(R Z3179 u54 54),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1432,Z3697,Z1432,Z1432⟩,Z1991⟩,⟨⟨Z251,Z2646,Z251,Z251⟩,⟨Z922,Z3292,Z922,Z922⟩,⟨Z1544,Z3847,Z1544,Z1544⟩,Z2076⟩,⟨⟨Z335,Z2816,Z335,Z335⟩,⟨(R Z1120 u54 54),Z3397,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1724,Z2237⟩,⟨⟨Z558,Z3034,Z558,Z558⟩,⟨(R u25 Z1289 25),Z3561,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1848,Z2357⟩⟩,⟨⟨⟨Z159,(R u49 Z2495 49),Z159,Z159⟩,⟨Z743,Z3211,Z743,Z743⟩,⟨(R u25 Z1459 25),Z3735,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2018⟩,⟨⟨Z272,(R u113 Z2718 113),Z272,Z272⟩,⟨Z967,Z3308,Z967,Z967⟩,⟨Z1567,Z3864,Z1567,Z1567⟩,(R u41 Z2121 41)⟩,⟨⟨Z357,Z2839,Z357,Z357⟩,⟨Z1166,Z3437,Z1166,Z1166⟩,Z1754,Z2264⟩,⟨⟨(R Z587 u16 16),Z3066,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u89 Z1323 89),Z3602,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1880,Z2377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
