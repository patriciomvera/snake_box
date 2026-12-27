import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16980476092) (lf 286739) (lf 286739)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 12913153249393756454942)) (node (node (lf 117659959279767) (lf 3424553) (lf 117659959279767) (lf 117659959279767)) (lf 12550824099) (lf 129206509478091) (lf 13134568226422340206628)) (node (node (lf 53330676293663) (lf 3359063) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559979) (lf 132505178579145) (lf 15638012073)) (node (node (lf 127005875314855) (lf 1490998) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 1794139) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 131954818023496) (lf 7449600047) (lf 7449600047)) (lf 12027736546106405347394) (lf 53332690051153)) (node (node (lf 102815008776339) (lf 3522869) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 6241755205) (lf 1062975421309026468)) (node (node (lf 87650737709102135901454371) (lf 3473761) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738222026797) (lf 102157552558725185994768402) (lf 131407411962059)) (node (node (lf 89464347826477860678565896) (lf 105564391079976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568160) (lf 120960977551514) (lf 16040943847))) (node (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 138552827412566) (lf 62126769446957) (lf 62126769446957)) (lf 1646665) (lf 123709890961569)) (node (node (lf 6241624093) (lf 3408193) (lf 6241624093) (lf 6241624093)) (lf 105015777091763) (lf 6376005711) (lf 1044962122311188646)) (node (node (lf 29140078370853) (lf 3359083) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 1761367) (lf 59930565189677)) (node (node (lf 58827026571307) (lf 117659824472116) (lf 58827026571307) (lf 58827026571307)) (lf 5033730115) (lf 68725718556749) (lf 13577312604388730732592))) (node (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 128658296356966) (lf 3959857203) (lf 3959857203)) (lf 119310502109321) (lf 7181459491)) (node (node (lf 6375612447) (lf 3457353) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 16040714439) (lf 128108608659657)) (node (node (lf 1026915284316102818) (lf 3506547) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401697948) (lf 122060220711062) (lf 139104127639757)) (node (node (lf 129205167022243) (lf 126456051843126) (lf 129205167022243) (lf 129205167022243)) (lf 46734412128323) (lf 139103322218653) (lf 1851570)))) (node (node (node (node (lf 1597587) (lf 16040845503) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 125357211287616) (lf 15906250925) (lf 15906250925)) (lf 1026937276696404162) (lf 15101321431)) (node (node (lf 50029725442067) (lf 3195179) (lf 50029725442067) (lf 50029725442067)) (lf 33538661834789) (lf 120410416439491) (lf 130307766132963)) (node (node (lf 123708011454621) (lf 3490135) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 1080987069898670284) (lf 59930565173323)) (node (node (lf 127005875364007) (lf 1736788) (lf 127005875364007) (lf 127005875364007)) (lf 12953575583) (lf 50033349713947) (lf 62129856897071))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3473719) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 14832738507) (lf 13208364209916567371846)) (node (node (lf 15235063971) (lf 3375461) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 12544200349672429731908) (lf 1071986469458690250)) (node (node (lf 101716168335497) (lf 119858042454056) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 53332555817037) (lf 16040911055))) (node (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783081) (lf 128657491050586) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877828) (lf 1013431976714698912)) (node (node (lf 12684861595) (lf 3522881) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 6375989319) (lf 62129454243941)) (node (node (lf 10773132750418941878306) (lf 3342701) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021045) (lf 52232641372183) (lf 68727060930637)) (node (node (lf 58827026554915) (lf 126455917625396) (lf 58827026554915) (lf 58827026554915)) (lf 6644359235) (lf 123709890977997) (lf 132507192074449))) (node (node (node (lf 116560313417877) (lf 3440927) (lf 116560313417877) (lf 116560313417877)) (node (lf 3691405347) (lf 138554169589866) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 15369789603)) (node (node (lf 6375858207) (lf 3260747) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 53331750412361) (lf 132506789404841)) (node (node (lf 56627600613411) (lf 3187075) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 53332287348809) (lf 132507057823917)) (node (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 8265136760400524181660) (lf 1769656)))) (node (node (node (node (lf 17717067785) (lf 15973728446) (lf 17717067785) (lf 17717067785)) (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 50031738707987) (lf 3457325) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 981897982156300482) (lf 125909316706469)) (node (node (lf 123158188531868) (lf 3440987) (lf 123158188531868) (lf 123158188531868)) (lf 102816351084699) (lf 6107603027) (lf 13355938164705535475786)) (node (node (lf 1035927981531660455) (lf 1867876) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 12819325103) (lf 12765561280206010400794) (lf 16175194347))) (node (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 12986944728738600517664)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 12013887651) (lf 3506533) (lf 12013887651) (lf 12013887651)) (lf 35738221977629) (lf 121510599237781) (lf 1071985919098699946)) (node (node (lf 128105521160357) (lf 128654135607336) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 68725718605909) (lf 62129856946257))) (node (node (node (lf 46731190509587) (lf 3522835) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607917) (lf 126458870415456) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 14027448523) (lf 62129454243881)) (node (node (lf 99517413499043) (lf 3441009) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 12617996333166656798742) (lf 110016382146554406048989228)) (node (node (lf 10994736874783114616866) (lf 102266795671606) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 139103053766869) (lf 1085498367919390896))) (node (node (node (lf 1252030385236402194) (lf 3178789) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 92484965266054652776169490) (lf 1663051) (lf 15772442819)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (lf 864792845495992488) (lf 62128917192777) (lf 16175145189)) (node (node (lf 56628003266595) (lf 3416479) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211759) (lf 123709622509769) (lf 139104127590573)) (node (node (lf 4094042157) (lf 119859250413626) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 1826911) (lf 208915598770268)))) (node (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (lf 47834057990211) (lf 14967038159)) (node (node (lf 120407194837147) (lf 3391797) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447603) (lf 5436448843) (lf 130307497435301)) (node (node (lf 2886000675) (lf 3342687) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 5839151171) (lf 131407546245347)) (node (node (lf 22542605918217) (lf 2064508) (lf 22542605918217) (lf 22542605918217)) (lf 7084410014100092207262) (lf 122610245001371) (lf 132507192058063))) (node (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035941177416278210) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3178813) (lf 4093911069) (lf 4093911069)) (lf 30239992635415) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 29139809902627) (lf 3424615) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 120960776315028) (lf 62129722712141)) (node (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194036617376) (lf 68725987057749) (lf 13577312605488510992464))) (node (node (node (lf 1243039678521843730) (lf 3326229) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1080969475564880040) (lf 126459138850916) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 119310502125705) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 3342663) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813353) (lf 13893198023) (lf 57731139051561)) (node (node (lf 125905692598437) (lf 3359091) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 122060287959238) (lf 132507057873069)) (node (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (lf 1017924579749298371) (lf 123709890928845) (lf 811059))) (node (node (node (lf 118209782210711) (lf 3211559) (lf 118209782210711) (lf 118209782210711)) (lf 12148170899) (lf 58829979607107) (lf 59930162520133)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 123709085573321) (lf 15638241449)) (node (node (lf 100616656707747) (lf 3539325) (lf 100616656707747) (lf 100616656707747)) (lf 11732417495893935505438) (lf 15101272277) (lf 9298240007368015970476)) (node (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 53332690001999) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548883) (lf 16980345020) (lf 548883) (lf 548883)) (node (lf 15906218155) (lf 117660629778496) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 53330676293661) (lf 3408215) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559963) (lf 132506252353737) (lf 8855486620552901755048)) (node (node (lf 100617059360931) (lf 1523770) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 52233044189259) (lf 62129856929871))) (node (node (node (lf 13691617436) (lf 3326211) (lf 13691617436) (lf 13691617436)) (node (lf 91277957943850287122169894) (lf 138551887888456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 113812943986883) (lf 53332690018385)) (node (node (lf 120407194820755) (lf 3359031) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 11208532131) (lf 3490145) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 1744981) (lf 131407411962027)) (node (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779502624) (lf 122060489179290) (lf 131407411994799))) (node (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 123159932829786) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 1013431976714764496)) (node (node (lf 85837127663781805736280084) (lf 3440961) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107957911) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 55528357437477) (lf 3391851) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 48934106587207) (lf 68727060930661)) (node (node (lf 58826892337187) (lf 119858847760436) (lf 58826892337187) (lf 58826892337187)) (lf 5570601027) (lf 68725718556701) (lf 132507192107241))) (node (node (node (lf 98966516703378) (lf 3244315) (lf 98966516703378) (lf 98966516703378)) (node (lf 3557187619) (lf 131956831289446) (lf 3557187619) (lf 3557187619)) (lf 128107668971721) (lf 15504023779)) (node (node (lf 2080595991) (lf 3490121) (lf 2080595991) (lf 2080595991)) (lf 12416639157) (lf 16040845519) (lf 128108608659625)) (node (node (lf 1026919682362613922) (lf 3539315) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401632412) (lf 1777753) (lf 139104127639725)) (node (node (lf 837765199746654370) (lf 128655075131446) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 139103053717709) (lf 15638143161)))) (node (node (node (node (lf 1597603) (lf 1949918) (lf 1597603) (lf 1597603)) (node (lf 12684992677) (lf 126456722931776) (lf 12684992677) (lf 12684992677)) (lf 1026937276964839618) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 129206509461699) (lf 128108474425541)) (node (node (lf 105563922088092) (lf 3539287) (lf 105563922088092) (lf 105563922088092)) (lf 105015911276715) (lf 1080987069898670280) (lf 59930565173291)) (node (node (lf 819750800968704162) (lf 1753174) (lf 819750800968704162) (lf 819750800968704162)) (lf 105015911309487) (lf 12765570287955625001034) (lf 61030076833871))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 127007486189767) (lf 53332287299617)) (node (node (lf 981871590655615122) (lf 3506487) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 15906480331) (lf 13208364209916567371814)) (node (node (lf 11476983971) (lf 3391845) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 12544200349672429731860) (lf 1071986469458690218)) (node (node (lf 101716705222821) (lf 123156577386536) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 68725987057755) (lf 16040911023))) (node (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 131956025983066) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527523827993837576) (lf 1013431976446263456)) (node (node (lf 14832345243) (lf 3547567) (lf 14832345243) (lf 14832345243)) (lf 855785096552530086) (lf 7449731143) (lf 57731273498697)) (node (node (lf 10773348923201055662114) (lf 3285391) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021037) (lf 12617996333166656897094) (lf 68727060930605)) (node (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 139103322218715) (lf 132507057856721))) (node (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 138554572243056) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 15772475619)) (node (node (lf 86441664369572614550798358) (lf 3342667) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953526453) (lf 62128917192783) (lf 15638257865)) (node (node (lf 30239724216359) (lf 3219847) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 53332287332425) (lf 139104396091597)) (node (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 9298167940976811344028) (lf 15571026104)))) (node (node (node (node (lf 17717329929) (lf 15973728446) (lf 17717329929) (lf 17717329929)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 14967070935)) (node (node (lf 10404224882845128286226) (lf 3457327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363446580124630417428) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 1335331) (lf 3490139) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 5704933443) (lf 13355938164705535475754)) (node (node (lf 1035927981531652258) (lf 1884262) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12819325087) (lf 12765570287405265141786) (lf 132507192090831))) (node (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 127008023044291) (lf 12986944728738332016672)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (lf 1499191) (lf 14832738501) (lf 131407277777123)) (node (node (lf 15235113123) (lf 3539301) (lf 15235113123) (lf 15235113123)) (lf 68723839311925) (lf 119311307415701) (lf 1941613)) (node (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305118384) (lf 68725718605901) (lf 62129856946225))) (node (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544936) (lf 128657893703776) (lf 864788446912544936) (lf 864788446912544936)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 12684861589) (lf 3162439) (lf 12684861589) (lf 12684861589)) (lf 855784546461073558) (lf 14027448519) (lf 57731273269289)) (node (node (lf 125905692565667) (lf 3457393) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 122610110881991) (lf 132507057873125)) (node (node (lf 102816082665643) (lf 105565330604086) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 121510733455517) (lf 1085498367650955440))) (node (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (lf 12282405043) (lf 50033081294923) (lf 15772442787)) (node (node (lf 10671579287) (lf 3342675) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 12396644407632502292552) (lf 132506789388489)) (node (node (lf 56628540137507) (lf 3441021) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 15101272279) (lf 9298240007368016167116)) (node (node (lf 7315267629) (lf 123157785346106) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 53332690034775) (lf 208915598770236)))) (node (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 14967038111)) (node (node (lf 102814874558611) (lf 3424565) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 5167996997) (lf 1062977070778040516)) (node (node (lf 3422871587) (lf 3375457) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 5839151123) (lf 131407546245323)) (node (node (lf 57727649128485) (lf 98967321215016) (lf 57727649128485) (lf 57727649128485)) (lf 1581121) (lf 122060556427466) (lf 132507192058031))) (node (node (node (lf 3422773267) (lf 3244301) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 1035945575462789314) (lf 123710025179345)) (node (node (lf 6241394717) (lf 3277119) (lf 6241394717) (lf 6241394717)) (lf 11437260579666835947558) (lf 1695823) (lf 131407143297191)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919622172) (lf 118761551593620) (lf 62129722712109)) (node (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869298094524989600) (lf 53332555767837) (lf 13577312605488510992432))) (node (node (node (lf 99516339626131) (lf 3211543) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564863656) (lf 128658162139236) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 119311039013061) (lf 6913024067)) (node (node (lf 1302559) (lf 3375433) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 14966972619) (lf 62129453998121)) (node (node (lf 125906229469349) (lf 3391859) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 122060287959190) (lf 139104127639781)) (node (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 139103322218709) (lf 679987))) (node (node (node (lf 100066162565266) (lf 3309863) (lf 100066162565266) (lf 100066162565266)) (lf 12550856883) (lf 12175256455500821782594) (lf 57731139018789)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 132505178595529) (lf 128108474212521)) (node (node (lf 127004935774371) (lf 3383707) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 14564368585) (lf 9298226494919463764140)) (node (node (lf 90673421238059478307651620) (lf 131953878499386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377182403) (lf 53332690001951) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446674) (lf 139104060407996) (lf 141841429446674) (lf 141841429446674)) (node (lf 11879686309) (lf 119859653066816) (lf 11879686309) (lf 11879686309)) (lf 954875284611965122) (lf 15101321435)) (node (node (lf 50029859676187) (lf 3522857) (lf 50029859676187) (lf 50029859676187)) (lf 6863008549520194945170) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 1297071879269629980) (lf 3424599) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 103916399648939) (lf 1008921229322191048) (lf 1925227)) (node (node (lf 127005338427555) (lf 1572928) (lf 127005338427555) (lf 127005338427555)) (lf 12953575607) (lf 51133398212635) (lf 62129856929839))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 53332690018337)) (node (node (lf 120409073901723) (lf 3408183) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 14027432139) (lf 1892455)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 46734814781461) (lf 131407411765419)) (node (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238511067168) (lf 1810525) (lf 16040943823))) (node (node (node (lf 12013707411) (lf 3211535) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526761) (lf 125358956118106) (lf 97318524526761) (lf 97318524526761)) (lf 48933166964805) (lf 8302034753247350751392)) (node (node (lf 10805813403) (lf 3473729) (lf 10805813403) (lf 10805813403)) (lf 105015777091751) (lf 6375989323) (lf 1071983720075411622)) (node (node (lf 55528894308389) (lf 3441003) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 52232641470535) (lf 62129722662989)) (node (node (lf 58827831877675) (lf 123157382692916) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 105181121531399715726917660) (lf 132507192107217))) (node (node (node (lf 116558702747794) (lf 3277083) (lf 116558702747794) (lf 116558702747794)) (node (lf 3557187603) (lf 138553901154406) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 15772459235)) (node (node (lf 4228112407) (lf 3162443) (lf 4228112407) (lf 4228112407)) (lf 12953526455) (lf 8781650092566125297862) (lf 16175145191)) (node (node (lf 1026919682631049378) (lf 3252619) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298010295745849426076) (lf 53332287348821) (lf 139104396091621)) (node (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412161093) (lf 139103053717661) (lf 1900760)))) (node (node (node (node (lf 13020446866) (lf 1949886) (lf 13020446866) (lf 13020446866)) (node (lf 15906218149) (lf 128655746220096) (lf 15906218149) (lf 15906218149)) (lf 1026937276964864197) (lf 15101321423)) (node (node (lf 32437673615379) (lf 3309867) (lf 32437673615379) (lf 32437673615379)) (lf 29140480991253) (lf 129207314800843) (lf 128108474425509)) (node (node (lf 123156108132508) (lf 3359067) (lf 123156108132508) (lf 123156108132508)) (lf 105015911276699) (lf 1080987069898653896) (lf 61030076801099)) (node (node (lf 1035923583082487970) (lf 1785946) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 105015911309471) (lf 12765570287955625000986) (lf 61030076833839))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 127008023060679) (lf 12986944728738600517712)) (node (node (lf 981886983818403986) (lf 3522871) (lf 981886983818403986) (lf 981886983818403986)) (lf 828761849185206420) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 12013854883) (lf 3424613) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 12544182333624451366932) (lf 1071986469458493610)) (node (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 53332555816989) (lf 8855513644349823500462))) (node (node (node (lf 801725406134829203) (lf 3326223) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 132504104607919) (lf 138553095848026) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877768) (lf 1013430876934635680)) (node (node (lf 10805813397) (lf 3178821) (lf 10805813397) (lf 10805813397)) (lf 855785096552530070) (lf 7449862223) (lf 57731273498665)) (node (node (lf 99517145063587) (lf 3375473) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 12617996333166656897046) (lf 68726792429645)) (node (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 123709890977949) (lf 1085498367919587536))) (node (node (node (lf 47832446984211) (lf 3293473) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 8560262142083443769480) (lf 15504007363)) (node (node (lf 10805829787) (lf 3440975) (lf 10805829787) (lf 10805829787)) (lf 12416622761) (lf 62127843418185) (lf 15638257833)) (node (node (lf 56628003282983) (lf 3375485) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244527) (lf 119311441764553) (lf 139104396091565)) (node (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 11953868503918762827842) (lf 9298167940976811278492) (lf 15571026104)))) (node (node (node (node (lf 1376393) (lf 3162371) (lf 1376393) (lf 1376393)) (node (lf 3288719403) (lf 117661166649416) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 14967070927)) (node (node (lf 10404368998033204142098) (lf 3277107) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 1053962173398221003) (lf 130307766132901)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (lf 855787295844221082) (lf 5704933395) (lf 109411845445267746617638954)) (node (node (lf 1384489) (lf 1917034) (lf 1384489) (lf 1384489)) (lf 12819292335) (lf 122610379350219) (lf 132507192090799))) (node (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 127008023109831) (lf 12986944727638820388896)) (node (node (lf 4093878299) (lf 3473723) (lf 4093878299) (lf 4093878299)) (lf 31339772796967) (lf 15906480325) (lf 128108608643271)) (node (node (lf 8338730055520019054755) (lf 3359079) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311917) (lf 121510330671253) (lf 62129722712165)) (node (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194305118368) (lf 68725718605853) (lf 62129856716849))) (node (node (node (lf 46732801187861) (lf 3195157) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328744) (lf 131956428636256) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128107132035271) (lf 6778806339)) (node (node (lf 14832345237) (lf 3211591) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 14966989007) (lf 62129454227529)) (node (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 122610110881943) (lf 139104396091627)) (node (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (lf 15235342531) (lf 139103053766861) (lf 1085497268139327664))) (node (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (lf 12550840499) (lf 58829979623499) (lf 8634112179769926238370)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 12396716465226540220488) (lf 132506789388457)) (node (node (lf 56628540203047) (lf 3473789) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 14564384969) (lf 9298240007368016167084)) (node (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 53332690034767) (lf 208915598639164)))) (node (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 120407060603027) (lf 3473717) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740181) (lf 5436448837) (lf 1062977070778040484)) (node (node (lf 3422904355) (lf 3408225) (lf 3422904355) (lf 3422904355)) (lf 1548349) (lf 6107586627) (lf 131407546245291)) (node (node (lf 89464347826477860678582308) (lf 100066832859176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260913) (lf 122060556427418) (lf 16175194319))) (node (node (node (lf 5570256915) (lf 3260685) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446959) (lf 128657222615126) (lf 62126769446959) (lf 62126769446959)) (lf 1035945575865450695) (lf 123710025179297)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835947542) (lf 5436465227) (lf 1071984270166999238)) (node (node (lf 55528357404707) (lf 3506535) (lf 55528357404707) (lf 55528357404707)) (lf 106115557187765) (lf 120960574849172) (lf 68726792478821)) (node (node (lf 8560118009301034107016) (lf 109963242962996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 68725987057741) (lf 13577312605488510795824))) (node (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (lf 128107132035269) (lf 6913024035)) (node (node (lf 2214846491) (lf 3408201) (lf 2214846491) (lf 2214846491)) (lf 35737953542185) (lf 16040714443) (lf 132506789404901)) (node (node (lf 125906229502117) (lf 3424627) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 118761685827734) (lf 130307900350669)) (node (node (lf 129204361715875) (lf 123157516910646) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 123709890928797) (lf 203416228479026))) (node (node (node (lf 117658348609682) (lf 3375401) (lf 117658348609682) (lf 117658348609682)) (lf 12282388643) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 132506252353743) (lf 16175145161)) (node (node (lf 100617059377319) (lf 1376296) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 15101272265) (lf 9298240007367613317292)) (node (node (lf 11879686315) (lf 138550948364346) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 52232909938767) (lf 139104127525053))))) (node (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 12685025453) (lf 123158187999296) (lf 12685025453) (lf 12685025453)) (lf 1026932878649893058) (lf 123710025195679)) (node (node (lf 32437539397651) (lf 3162411) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 129207314784459) (lf 13134568226422339960868)) (node (node (lf 1297089471455674396) (lf 3473751) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 103916399648923) (lf 1080978823360118984) (lf 61030211084331)) (node (node (lf 127005875298467) (lf 1638472) (lf 127005875298467) (lf 127005875298467)) (lf 12953575599) (lf 52232909840411) (lf 62129856897103))) (node (node (node (lf 148439304618014) (lf 3416479) (lf 148439304618014) (lf 148439304618014)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 53332689952801)) (node (node (lf 120409073868947) (lf 3424567) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 13758980293) (lf 61029942616163)) (node (node (lf 12013838499) (lf 3539297) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 51132995510293) (lf 129207851638955)) (node (node (lf 101716705222823) (lf 117659019165736) (lf 101716705222823) (lf 101716705222823)) (lf 11806208974138999439392) (lf 53332555817045) (lf 16040943791))) (node (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (lf 48933166964745) (lf 1013431976714764448)) (node (node (lf 10537361557) (lf 3506497) (lf 10537361557) (lf 10537361557)) (lf 105015642841239) (lf 7449731147) (lf 1908841)) (node (node (lf 55528894341157) (lf 3457387) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 52232641470487) (lf 62129722662957)) (node (node (lf 32438747488291) (lf 125356405981236) (lf 32438747488291) (lf 32438747488291)) (lf 5033746499) (lf 123709890978005) (lf 132507192107185))) (node (node (node (lf 954862087519248530) (lf 3490077) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959873587) (lf 131957099724906) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 15369789635)) (node (node (lf 6375596055) (lf 3195211) (lf 6375596055) (lf 6375596055)) (lf 12416639145) (lf 1712209) (lf 132506789404873)) (node (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 48934106603593) (lf 132507057823949)) (node (node (lf 1053944578930204834) (lf 138550679928886) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505183301) (lf 9298167940976811344076) (lf 1900728)))) (node (node (node (node (lf 1122313) (lf 1818814) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 131954281152576) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 15101321375)) (node (node (lf 50031738740763) (lf 3440941) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782372) (lf 129207314768067) (lf 130307497681093)) (node (node (lf 123158188531870) (lf 3391835) (lf 123158188531870) (lf 123158188531870)) (lf 105015911211163) (lf 5839167571) (lf 61030076801067)) (node (node (lf 1035927981128999074) (lf 1835104) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 12819325111) (lf 12765570287955624935450) (lf 132507192090855))) (node (node (node (lf 13825851550) (lf 3547567) (lf 13825851550) (lf 13825851550)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 118211393151171) (lf 106389051217826615441096736)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 15235080355) (lf 3457381) (lf 15235080355) (lf 15235080355)) (lf 35738221977645) (lf 121510599237829) (lf 1062978719843958954)) (node (node (lf 101716168319113) (lf 126455112319016) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171377) (lf 51133398294605) (lf 1974385))) (node (node (node (lf 1220629) (lf 3490067) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 125359358771296) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 1859683)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (lf 828762948696850582) (lf 100949364644900102929465414) (lf 62129454243913)) (node (node (lf 125905424130211) (lf 3408241) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 12617969311018801217558) (lf 68726792429613)) (node (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 121510733455565) (lf 1085498367919587504))) (node (node (node (lf 47832447049751) (lf 3522851) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 8560262142083443753096) (lf 15504007331)) (node (node (lf 12819112095) (lf 3293521) (lf 12819112095) (lf 12819112095)) (lf 12953526441) (lf 62128917192781) (lf 128108608430249)) (node (node (lf 56628540153895) (lf 3391869) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 14564384981) (lf 139104127590605)) (node (node (lf 3288703013) (lf 117660227125306) (lf 3288703013) (lf 3288703013)) (lf 11953940561512800755778) (lf 9298167940976408625308) (lf 2072701)))) (node (node (node (node (lf 1638537) (lf 3187075) (lf 1638537) (lf 1638537)) (node (lf 3288719399) (lf 119860189937736) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 14967070879)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608667668) (lf 1679437) (lf 128108474179749)) (node (node (lf 3422855203) (lf 3318163) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 6107619411) (lf 13355929156955920744490)) (node (node (lf 26940786663461) (lf 1966192) (lf 26940786663461) (lf 26940786663461)) (lf 12819292319) (lf 122610379350171) (lf 16175194343))) (node (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 963883583378350274) (lf 123710025212121)) (node (node (lf 2214830101) (lf 3522875) (lf 2214830101) (lf 2214830101)) (lf 34638307680295) (lf 15906611405) (lf 131407277777095)) (node (node (lf 1351717) (lf 3408231) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 120960776315076) (lf 68727060930667)) (node (node (lf 8560081976655523119240) (lf 100067638165556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869299194305052832) (lf 53332555767885) (lf 62129722695761))) (node (node (node (lf 1243022086335799314) (lf 3277077) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1080969475564880044) (lf 138553498501216) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128107668906183) (lf 6778806307)) (node (node (lf 14832607389) (lf 3293511) (lf 14832607389) (lf 14832607389)) (lf 35737953558581) (lf 16040730831) (lf 62129454227497)) (node (node (lf 99517413531813) (lf 3506545) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 122609976533143) (lf 132507057873101)) (node (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (lf 15235375299) (lf 139103053766813) (lf 811091))) (node (node (node (lf 118209782145171) (lf 3326245) (lf 118209782145171) (lf 118209782145171)) (lf 12148170915) (lf 58829979639883) (lf 1876069)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 12396716473473078771788) (lf 15638241481)) (node (node (lf 10846928735012546469922) (lf 3506557) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 34638576148511) (lf 123709622493385) (lf 8855504637150434525356)) (node (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 53332690034719) (lf 1711436585126035516)))) (node (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 128656283091016) (lf 7449468967) (lf 7449468967)) (lf 12027664488512367419458) (lf 1843297)) (node (node (lf 120409073885339) (lf 3506485) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995749) (lf 6241787981) (lf 1044961022799544484)) (node (node (lf 6644129827) (lf 3440993) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 6107586579) (lf 130307900334251)) (node (node (lf 89464347826477860678582280) (lf 102265856147496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568176) (lf 999920078253801626) (lf 16175194287))) (node (node (node (lf 82814444134824463330082835) (lf 3293453) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605737) (lf 131955757547606) (lf 35737416605737) (lf 35737416605737)) (lf 1035945575865442498) (lf 123709890961617)) (node (node (lf 6241361941) (lf 3375425) (lf 6241361941) (lf 6241361941)) (lf 11437233557518980268054) (lf 5436465223) (lf 1071984270166999206)) (node (node (lf 55528894275619) (lf 3539303) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 990910679573102740) (lf 59930565189709)) (node (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 68725987057693) (lf 13577312605488242360368))) (node (node (node (lf 117110136283283) (lf 3326231) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 128107668906181) (lf 7181459523)) (node (node (lf 2214846487) (lf 3424585) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 14966972615) (lf 15638257893)) (node (node (lf 810742502202319010) (lf 3473779) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808194401697964) (lf 999917878962077846) (lf 130307900350637)) (node (node (lf 129205167055019) (lf 125356540198966) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 139103322218701) (lf 1859763))) (node (node (node (lf 117659959222418) (lf 3408169) (lf 117659959222418) (lf 117659959222418)) (lf 12282388627) (lf 120410416455883) (lf 13134568226422340206660)) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 123709085556937) (lf 16175145129)) (node (node (lf 127005338443943) (lf 1474612) (lf 127005338443943) (lf 127005338443943)) (lf 12953575611) (lf 1008925627905638600) (lf 1957999)) (node (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 52232909938719) (lf 16980476124))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ee0b786aa987315ac61bc4f10c5930d60b787dd0d56209e413895a914f259c453493992ce24e2619c145051e2c8457f4c318cd61ca2617c909124a22aa616c2bb12b625c44524c2b800e002433a4c29920625c44ad4aaf8a1e105c1f4854b155e14a2613c2430f7530961f48528984718143244c218a1e14a260fc2e717ad3076207846898371dfc4054c1985ce0b3a60bc2ed0fcd3056287852a9827061c3624c118b96200a607c4930b45232633a87e0905f20bc4644c0d8a1e16e42958b7d0ff1302e13382bc98131fe4414c8291259301e17182730551301627887b8980713c43e04c0187ce19fa5ffc519102d2ff61b582bc97f71cf43f9473f8ca61cfc1f5867e97f31b943f34bf784ce1f7240cc96b103120e641c802697eb07d40f783a69513105c27887b9129a25ec5444bf384be0af25f8c10106e60e925f7c31f07412fb60b386aa906f20dc00d4beb87d219fa5f4cb310cfd2a5e1ed8468902f205c54b4be7882e152a5f2c3e917c719fc597852897c307140e6858d0b16022c048847908ea2a3a5efcb210d0123964b488e486c30f3c253840a86bf0d8400e835e97bb2f6c599876b16912f6e40188010bca2d925ecc04900f52f5e0c081ba96670d5c5994bd5896212b434d4bd397a6177c3b787fe97a72d443ff88010bc22cca5e8cad909212f3e405880f07122bba3bdc4b7004617843bd4bcd896610125e5c079005d2f2635e879b8d821e6c0c54bc7949e15cc51c4bc5978a28642b98a14978b15d42be8a36978712cc2054bb397662f0c4d186d714352f0e36d86d513592f063cd87d2977f28e43648a3a97532ea44d989a3005e1b3c3d489ae97532efc36d86d31752298a5dfca21005e1b443d48a1c97672ecc52e4bb9976a1dbc3b88bb8977b198c34f4bbb976a1db43b58bb99556008c5dbc35710052ed63ff880106aa2aaa5d9ca210db226ca5d8cbb1143a1b644d74bb18d961b344d14aab8bae2aaa5d7c79d09f61f4a5d6c385101d2eae21586bc97531ea40174ae58f362b925d3c20d004523864aa88e0974b1ccc34d4ba3881e1b125d0c16705752e7e1058022973b1e444054b9b92e61fc214bcb21052d24164b38904920325ec4804b99960624a245dc849129622ea5c8c35b06b22e425cbc4170d512e5633287e0972714d41574b918ed6008a426c275067a0aa2412c027104a21325c7c32905f52e3649a897b11b523de47b897112392e2e1e6843897130b8c3f54b87814e0c6a3b3c76700452e161a98802910b20bc442488192ce22025c1cb7f0fe92e06200869a96cb1dac5b24b7f9052226a5bec82911f12dee32886a896f319443564b5d86f62d725bbc27b071e0c525bac61916e71ea44054b71885a1af259bc80d166e203a5b7c233005d2db637287e496d70b8c3f448b99132230219dc8b906752da617587e8913325c444c4b678c06156a495c97112552d963b6802296c71bf43f24b61914625ec45f486192d221825afc70116492d7613d82cc96b7100c0114b5984e60b8c166488386461fd2415c82b11052d5e3ee889712f625625aac61116a712342d14b518ee2008a5a7c6ed169b0bbc3f34b4b8f2e20325a4c5e30ffd2d1e4b8896e968b15cc3f24b438ade1faa5a0c56f0fd12cee2b98b3a967f15d43f24b3d9516225a541c37f1505209e4138936967718242ad4b398b8e1672450c82f11412cde30d8b358f3e00ba599c355004520b641688fc966314b4597c92f12aa23ea596c8fd1657249444f4b2991ba2c9e4b888f6964b0bb43f54b238d062c8655d889c963f184c2b04b1d8b561fd258dc5790fc922be17287e6906320c44574b1985ca1fa258bc6df0fc9238e41688e2962b1d6c4004b138af61f92588c41d0a9613343544b0f85d61f9a586c5170bfa10742a54b0b8ada1572584c27305c60b3a583c26106520a3a582c897160725ec49a4b018966008a57fc3e90d052bf6328868095f7035c2f684a9096e1cba1a7c34f00452be628887dc95b312a456c4af78ade156a57ac215039d2bce1e0849b08f60fbc472896911992bc634f869d096a1012577c4e115b92bb63d584e1005d2bae0f0873095d3194c39a871295cf05ec37686c095cb1e640174ae38f1e1cc2570c6530e7a1c4256fc96d128325ec4a04add846e00ba56dc78114a121f60ce893512f621f256cc4ab0ffd2b5e183859c95ab074c18b4ad387262b461c8802e959f1e744054acd80de01b45624acb85761aac564c8a9158f255449d4ac582e605d453bca7700092b0e027852a95830e4c30d8812957f035c18a4abd814e167255dc82b125d2ae60b782ba955f2abc4804ab78e3a200255ac617156718540174ab18cd61f82557c83111e92ab6350869b0df2057a546c005028e2a32555c5d500452aa61a68a86954f0d341a58022954b0a04551c28300192a863958731041e2a7e2558022953b121c0114a9b8f4e21163d2802e9073211440dc01b103620e254cc7810d552a5e40a8004952b19c4247872e952719c4339800c9523014c02a8a8f800a2a3600d881512d220da545c97b11452a2649a86a8950f1d8c3b08022950b18542cd4a8384ea0cf418a4a818fbe29c253fc74314fb0ccc3f94a7b885a156253cc3e9143129de013881912d6211253ac845004d20a6414897294e70f441e7872894e306043604a6f87f614ea536c0c70045) (ReplayFast.packedGroup 6 0x162c355808f05f2131c23a832110710a666808299005d209e32c8aca853f335c39987fd0ed617a406a82af026e32e434083e9125227ac4ea897b12b22fda14cc61b10161dfc07c8af7173a0e5c1c48d0115a60da459d8d05198a32242b0840f171610e41ea87e104ba32d4400829f053233d43f386c70dfe264466b8993185a26a44d286a9104e2be2616c981130a0b6c6164cb58efe1ccc3b287c30fce0b541768cb519ae2ec46738981185a264a673cbb119cd32d64ef8a591436296c4d686590da630b60b78cb50d512cee6808613101e202c5ce879f005e03d407c859d0b4615842ea8cf0925f34146808cc5050e24bc309880f10162b4c3cf802f072e03e4644492f9a022cdc6828c2d125e34046628ad3167620043b289909a0b34043cb8c8f16da1b94406861b19db154c5b786c2985b34043aa8791100220345698cec925f3404497856f1a0a30b2497cd01198a24bc39988011a0a2cea497cd01125e341666d8d038f3e0e44406492f998a30b459d8563100616944974d018c322b3a497c989125e261c3658992925f335c4978cff87d2261a497c67f125e255447d852919fb14444c64cfb84961e7c3e94ce98c3618640174c2d998a2cec40087650eaa1ccc40185a516da1f9436386ff0f86202c40686130c12186430d8bdb005e0da41c3839519d630b466b8ce719d20514340892f12aa23ec67d831f140a28045038cf913fd33ee4f689eb13e627c467cc56b184b14446124c2d93ea282418f8261185933162ba8b62967733b43cf879d0f22331459d86130baa203c01780f501f2168c2b08cf187a6124a59dccc501ae33b43ce879f19e20084017861b101e03e459d8af70bd133c666280d719da1e7c3ce828706ba33c467bc61b005d33d637886a299e31e743cf8cd9901e0e240174cc599da1e743cf8cd9198a1ffa66fc0c9004533163b28cc499b3098412f8cde998b33144c8879719b2264a676c80b101a182430c861b19c233b43f387e50aea33c41738399045233ce3e787d30ed61412678c28719de0bc2676c80d1016186430d8ce10c12184c36386e50de21bf437f8ce319da33be1ca802e99db0da418e839904521f4439987fd0eaa33246608c2d19d7098412f89d0985b33a452c8a5b1456277c5048a45135a05bc32c8af905ae30b2674ccd719ce33a416e82d913a533a66688a2d18662872673ccd7134626a44d28ce587d22be433f8abb12bd338e3e58505095e1ffa670c387005d337e66f8cdb805e2b4c66d4cdf93a23376017839719b7186c4074cd98ffe1f0c3f382d50f8e1ccc3cb879119ae0c744c386cb07d230cc33f8929125e25ec4aa889d051e04dc4be801705ce06dc4c081671145331666289890ffe1f0c3f28cd38ade262a668c14519a63112666c0f90ac132266448560998f00240058c86998b1e5c3c88cc519ae1e7c3ce877f199a28bc516802f0ffe036c39987c316ca1f94057834d0192158c4f68261198e289c28b8cd0999b1e5c3c88ccd19af19443298a6099ab03242d04ccd8ffe3324666853c99a31f744af895b12aa25c44a389030e221c4c5868475038a3362666c77f0f2e1e443ce87ff199a1dac3e18733063a0f6c5b2834d19aa334466b87e499b3072c41c484392d2210a66bc3db050e335c4af8955125e19fc2bd840717621f9c004800b07a20b9c6434cd78af627ac13087dc99ab0f6c14389f70fca1f9c2bd826105aa101c004800b07a21f8414282e7135e2ec40a2867f19a72c841474ccd99921dac39985170a7a0f6c5b28ccf0a7203242d08ccd148e334620b86cb1995333e1e78492999b15ec50b4ccb8d522e6433f4cc981a62d92662c79f0f221e5c52c8a5b145619643ff87c316ca1f941a680c90ac615bc2bd857913ea28e450d8a4f04c2105c6628c290a2e2914663cab50b3930a63ee8c290a9533162f885f30b3a291265fcb91138d32f63ff8803197a32fc5b28cc381a633062b78538997f2e444e04cbd972226fa42ec02700e221244a5885c997709841474cb98a522cbc3414cb79916152a65acac9057532ce36483e908922ca42944cb1865225cc3fc4caf8e7a1fc2656c2430f8132ae364867e99531d0c1f48ca78fe22df429448f992ce23e2652c7a11015328e13d87e099431b543f88c9f90521a02496c9671259326e12f8c7f05ae326a64ec1290ce9237e4b388de993725cc45382bc9933017c15548ad919622b264bc7270635325602580a8992709cc3f04c918ca21d0c5f5496f92e225ba647c797101532362a586a919172b1c4834c898872002400583d5190f0a143f04c8586920e62641cc7b118930de2b48c3699031b7c35f496f92de1fc263fc3330fe931f63df8c7b92aa254a63cc41709e2112263bc2790fc12cae331815b0dc61a7a47ec8fd16560a4263ac73518e131ce18e880098e3194c3404c6f857a2b3415d4847908e009a636c7e30771248e492892298d71cdc3f84c0f8012029c6074c6995be1c4a633c2e50771319618e87f498c70ca43fa4c619202246a62fcb0312d931764bd894c98b709d418a4c598c621fd462bcb47123931563c08c538cb21aa2628c25f051d31260278c48989f0da462687ba9147228c49a82bb0d560da4626c77f1019312e02f82ae98930f6c29d4c4798561f82622c14515f9310e391831a98831ccc33f4c3f960623d261ec5750fd5)) (q (ReplayFast.packedGroup 6 0x362607b80a89b0f335c39e867e9b0b194c33f4d739ae6299c39e8a5c9b0719cc6c0c2770fc135fe33887e09afb03ec03e4d7b87e6119a6bcc66d0d792b6e56d8a529aef09dc3f08129055135d64be82db130135ce39b874314b535c605485a09adf293c2d58a449adb277c4b589b69ad7002c09884910e6135a66b285ed0a6d359e1fd800c9acb14ec06a853692cf173c4b34d6380ee0b324b8c3cf07ee25c24b2c00704f22592668cc630fe21d0c4e34aaf86521d0c4b58b7f0fe525ee00f80a892e31ca448b877c92270494489496b828a2c1a4b4c6c9135d259e2ca85d3122e008a4b2c05f12c70ab4155820b02c1258624784870b2a101c29b495f8af61bac3f5495d84c20b740a2828e92b30dac16d839e921f09f448749558cca0fec4a5c48f07b124ee2bd89258dee1faa48bc72904061cc2489c1ff02bd243e13f800c921b099c1b582db02de0aec484cb61073d23ce16d816f0026067a477c14315f923b63668cd091d3159460648bd8ace2aba00dc8bd0035001645e800490ef22f443b485f917a217a42cc8bd10b1009e48b80269043245c41048e7922e23ba46bc91711ad21b648b886c907b252c41e48239296208a40fc94b103d232e4a588e8903b259440e487392ca21ca41ac965106922de4b588e6911325ac444485592d62152443c969110d21464b38850916325c449d489592e2243a449c9711161213e4bd884e912325ec48641219196048201fc8cb007d223e46588b6818724940614841924a2102437c925122521a649289088447255411141fb92aa07ea3eec9630fb9219e4b087dc90a325743ee484f92b21f72425c95f0fb914864798520899f23b42674271912a09c2111c893044507ee44881fa9093223c0fd412190de0482075c86901d5030e43380c2807f214401f4841909e00fa013c84b004d20f642480268037210400d483b9076006a411c83d00350016411800490432084002481f903e001240ec81d00092bae3398aea9ac3194c6724c338db230ca650c7431941332e3288cca95971b2c5654c478096311a648c6cf1921357e37c8b4c99cf09f46734c458d9a3112571c66b15c52b9e3378ae695eb1bdc61e484d85d621320f5c1eb15e9333e2538cce90e31be43f548158ca2196c32e8005029620544b488709abb035c2f78d5b80420d9a6acc48d0b35355e24687289aab138c26a87d29aa71f3c26b87d49aa308241dd44e5891a13926a7c3cd0d81251e4aa89469137259c44d494392e2250a6a6c0c50769352e07b83149a931d5c3ac80229087210c0134d47840607926a2c609101d314e20b8c52867316fc19c87f4907f006c48b883e9a871f5c33f40a1814200326a0c7370fe534fe2d58a2692a7254c4aa89209a7b2d1c4814d3b81a2008a687cd0f0f71206640c8004919f25944674d398686200269bc735145d019e02180c700cd34d6096812b062534ce2d587f09a6307fc18948bb82e6197435543798f0e1e2401388bb06f134be25587789a5b1c0461e4d2b83c20c4a694c4e3005d349e212855c9a4b0ecc1dc83410219348e39b8a2e9a4310942ac4d1f8c26204a68ec23b1a37059c0d94d1981da03140864d178df21f9a62ec7b9126b317449a4d1587720ecc067810c9a27145c5134d118f76343e3f98d0d968e253a685c3ff0d352a8618d831301922a823bac027108620ca3b4c549057d1d9e3b487668ee71dcc01087749a130e4c54d48d392d2234a683c2ad00822f8a679c181059533c636b8c2699cf061c1694ce3803e00743bb4cc38ba2200c65fc59d0b36083c0648ad9004532f607c80fd15ed32d611881e4991317942f18022990b177c2f08022835f06c40d7846e985b007c010835c97ef13c43c086cf0e6e1ee25f2c56518412f8e15682a91677034c0324b3793f20c8c5064af989621412565c65117c9256e1a98c84925f0b6c133891b86d60aea14fc6ff182d0a666808b371a02331414c879f0452202c3048cf30dfe0a64114879f101618246808cc519e6338c3e887550e661b1c2f88395070e084c5698369167624bc6828acb19ae0a7c4e48a4714a228745b2835b10062f6c2d28a2d07d2228e288856b17c50a7e6628d011a0a24bc59d836915a60a64109879f04520e1c1ca880b0be218246798acb19c61f443aa8cd70e661b1c45189b713aa276c4ee8b6506b6200c5ed85a513ae14442b58ce504ba0a7a451ccc51a0234144978b3b06d22b4c14c82130f3e08a41c38395101617c43048cf31596338c3e887550d8e246c4f589f31372267c5b288a306b609743ed880317b616944f6856b053d246e6628d011a0a24bc59d836915a60a64109879f04520e1c1ca880b0be218246798acb19c61f4413388a3123524ee4ad87dc92371d543998ce716ca2f6c06b8cc291470a641c388a305b62612451c16f1a0a0a64114879f101618246808cc519e6338c3e8875519ae1ccc36385f1072a00a41b48b3b125e150415d88a3114a22a44bd897112aa24a448d895b12761ab457c8cbd0e662d9406b840f0d8e33144018bdb0b4a03544df8a1314521114343813705620abc3f18bd90ab9111622284430c592be657c867f07d2285a565c6c70de2338c5228a0913be29644fa89ad0fa22d9413382db02de1d5465f80af0576296c4018bdb114a22a432c85a5145625c44aa85111162243c49d858d17c2) (q (ReplayFast.packedGroup 6 0x3ca62548022951b04fc5464f27872e01f2718c66b1c613c9632b826311613c8e17182ca9e4324d43dd4f1f865216c4596c291165a14aa78ec0f300f53c6e336866f00193c660c082e7037136a66d4834e9533196454c4d998fbe36623c7c78f0d7d3c5e2ae84df17153c562bc8b189e270f6c29b4e9196423a42638c7330eaa31c2788c5110b19094612887d09e1f01040314f0d8e861ee2785c96d1122162a784cc631e0f223c4bc4f05905a219a781c5db0a7e193432384d5095a1f9422e85069e03143c4d24eff841e0d7277ec451079a101a77dc6d718e93be618e8cba9def0b543f44ef599aa17844014c75828a31d2779cb2d0a592f4e2be8df6976f2f4c2f08bb69de315e43f44eef9576212a776cc7b0f712d463b78b5090670f942244013908620cc0094eeb8cb222c2774c01b11e13b9e39a867e9d37198c74d4ee58ad2105c771c6a90fae152a2dfc5bf065a1fd2750c27d1d413b86195874b0fe53b7e0b78db482d319740b486aa9dbb0f3c76dc4a7080d3b667468c629daf20d441d4ebd9d7a112276ac4ef09461ee2208c4111d853b4e08180bf0c613b462b685369d9f174429c4ecd968e2292765c4f113453b2634e86a10dee10125bfcb7f18c53b1e5bf82909d8b013c29d4ec38a32152a760cc631d7f315c3164ebd9202236a75dc90f0fc13ae636f87ea9d6f143c2a54eb584fa003253dc57514f53ace754800c9beb0c7c6fa4eb19d3e3302757c57b1d0920f641e859a9d5b1a84489872e9d57193c3554ea984fe1f825d1c5ad17451ce627687390f713a9e13e8ea58ce61f825d1c08b0b1921ae0b38ba2907b03dc2d04105820a20f44354ea3891e0032750c18305953a7e063804300c53a7644988c09d371b845b84e998eb6201274bce2f14e93a5625285049a7f16e469f4e938b562632074c0e90bf229d2748c6510d9a1a0a747c89d11c21122746c977124618c2745c0330a361532744c6f1115d13a627486329d0f10043514e85880214da741ccbb064a3a0609c8a8e9cff146c01c854c9cfb0fec29b4e7b90ca025228ac51500a614aa73ccac7109539de3288c329ceb1fa4739c6f70afd0f8642183e114e938d62e887ff100638d465f4e718ca6272a737c80310021dc455543e1906e0f8440c4e6d916e29d2735c6570caa2062289c5130a2a2062734c6650d39399e3318deb08662bc2732c12b03c5398e7278a87176923f647e8c149cc3213c49486809cbf2aec34046118c2200ba72ec435005d086610c821f0339396e1e288b087c3144c1f085289cb3020c2ce4e578cd61caa343c3e90d0d39562ba8dde9ca7194c51e4e5185ca2602727c5d7176d0c9619281411975066e3dc819b0f7939362ba846e9c97144c32f88509c93143c2a64e47863e04041d04e4584c20c9c721c0550521390607883b69c7f222453a4e3d8cca1d7c3504e3b8e8a13bc3dc4e39828a1a1a71ac35716662b6425a85a11c6a14f265fc803197e1ffa638cc71145d335654388009987174440187ff041e330c66a875b0ede008c06480d30b4214f471bc4db199d33562e888030ffe083c6618cd501a6008c56c85a11c6b010c6c44cd5841e174429c853d0af612d42038023079e3352719c65d14ed38c63c786bc9c5f16ec2db881a9c5b0a4c3eb85250d0538ae50486df141538a628889889c4f147c40e4e259002200c2f28a869c4715bc3f24c49925622643418c490525388632f8e1f8a3a22c270ec16d02d229da70dc69f0d3608340af4e1984860e7a5e8c75b17a232243ff4ded9c2e13c46f689e49c2f27fc17289d49c2b299c2788a1e97a31dc4332880104160804350872b0e5e0fec26e8bd09c2711f447288369c231b7c3788df309e2298a707c8f70a5138363ff8e0b90022b647014e09916624445f082f89c0f0f6c09b8bbc9c0b19943ad87ff10021a6c2598e0381ae17a2700c57f0fc937fe0c5800b02462bc26fecc61186d37ee6fd8a290ace28626fdc5650ad2284a6fcc417191937de37b87e49beb090c16e839e9be71b7c37b8a1c9be31bc43f24def89c210da6f6c2e5141d0c8619087e69bd7198c36f86bc9bd30fec1ec4de78cc61a6a6f2c7e906430b944c241fb82860c8411f81c503f5378e0488a8e80b3016440b88529bc315ec6efc6eb0fc9377646985e50bc62a1c59988009bb70e5c0174dd98ca2194c4fb87a113f1375e5278a390be629126e5cdcb13112436121890c9bab1984210c3ef000a23421e4c3c9097e14ac2948053088612742104dd3915a0aea6e8c81710a6015a3a0c89112822f8438941fb8e8207ea6e7c6510cae370a469c7ff10060d5c543442187de233446988170cba10826e6c27d0319372e4c58565131d372656c83d9096a12cc3ff4dc78b4a371639987fe9b87130c2108dc1800a23626dfc6eb0fcd36f62db8dbb87d614a26dcc9c30be627026dbca29144e17cc512485594ea215402b495d863e25726dac267057536ce0ea872c9b6314ec1e6855c9b5f135426f846c9b5b0dac191839e954307845504dab89de13ac41c4da980c20d441554da793c61cf44ef4da581e204326d1c7670046100c3504da1846208d409a4d9f830a1b126cecd490e51366e01684db1b331cc448b81e29b2f1b9c35e4d95932e264c5fb89869b2703ec0404d91932e32b44be4d8f89be10fa6c6ca530b5629226c5c7810e21) (ReplayFast.packedGroup 6 0x3e6a85cc3231ee142de19487f2a16b04b40c550658ca24192859c323210a42c67e08f70a15f0b640a28e39164232ea856c12502c142ae1a488049a872c9c4958d4282f305e41654c0b86d6302a854c10106e60e82853c37f10194296003812317c5350e6a18528a1470fa42dc9060a1432da4031509f8012018a84ec6510d55426e1398f22a1331cf43298bfb0d020c7409b82a8a12f048c0b050958e8e20da849c3d3087142463aa87fe92e30fec4b8496f92de240a847c5c107ca14a2804c23d201142363a582410f7537361668dcd05a1422e36f87e6923301ac5ac4601904a2464300508987b61a6a843c7f1174b0f6c5d2508586461fca841c065055d133619a839e8983130426687b8a103123c2cd4a718dc629c2627cc4f073d41fe12183a687ab0f5421c507d8f660e8a83dc3d5087d41e639987b3100a0c741cf5077814e0c6283ac73d0d0141ce19982909dd302dc27acee909e941863a19060994f1cdc6534df98a1e37e2838cfc1074141be2dc8c6aa0db0f442054beb8daa2faa835c0a70b4141a65fb85b9129e2d1c635506789e20fa43dc8eef0cfd41962dc906387d2418633f8abb12ea1fc282fc3d1080d417616c88eca0b70f44802481f80921f82138c81f04e12f7e36c814517be257282cc6ff20af0b9c3f350558e6a1c4276dca731db53f261678fc905993a76004806492b30dac13389591d3a0be2829c1e10e5d412e15682a901a6412a828c2750552413e1a283470045413613b8669055a0aa434e869f01a612d4825c20f0045412607e802ea08f1bb45924ee396062404771504585da0052821c57f208300542344beb8e6a2faa81fc56f0a6d40f625b80d70045389e28e8e26a07740dc2f08c8516ca40e61a58800a06f200c3ff834d16c940d6543835b100540ce0bf86be98031d34600503197f22782817c61b205b0e24407502b8f560e1c40650298cce19a4006502784ee409613c800c923728444fe891b13cd408e02f806101553d7e7af859ca043159402a901d11ee3052465c47d119621927cac25f1f29407e12f82d70575407608185bb0c61406e0698062a03326f44e689c10d9e105c64690178f02272a80aca3f13de37d45015013901e35f41695011857605bc4c9500f933627244db89cd137624344dc4edf94763b7c4f7500d88be2f32805c7e30365402612088389d870efc761500781ae032c18b437985b20de2802c4b5080d400e2538490a003081c12b4fff819202a27fec35919113fee3a18afc9ff307fc0f14ff786a603444014ff5819a0eda7f9c0d102193fc606580aa9fdf19ac3624fed85560abc17681609fd70ccc3fd4fe787d60f8c54641f38ca23fa4477821903e523be57e88ef1fcd07ce70e8a75033a07cc40d421982da08643554fe982863f9e09d8a8e9fbf1bf47ef4fe58afa377a5bfcb7f160d3f8e3d0880c9fc303cc03e4ef38f8a1922598c6d907d22cc47794fdf8afa1f927eec5170be6152a7edc31f04c223b27ecc07905a53f5e11383b89de7051477987d915fd3f5628b85f30a993f4e2dc8c209e331bb478c4fd18b36138c3944fcf8f4a3f3630a88129f9700a403e4fc9846606327e3c23503193f1612183331a213f0e1cf87f31f832d1c4604fbf870a20327dec5b10fe93eee28885b10a553ee61218fb789e21efa7dac32f02820a3a0f7c32f051e07bc1cf4fb383da2a3a374c6e90d7d3ec60ef831a9daf3b5c0084faf91822d1c63f4dd38fba05bc6e94fad83be0e4418d4fab86660e7a7d4c1e506313e9e12f82d706e601bc15e4e8182823a02721c3311c852fbe16b836b17dd3e9637687ea9f47196443344e98bf213a27d0c7e90fca1be41784f9f8e861fea7a2c16f1e893e7637e87ec9de7051436c8ef29f373b1c3f94f9983161b127cbc22d03c93e563288c289f270af459e82909f230ab41d482ae9f1f21447044f8d898e3e2e1e0847a9f130eb43234f8780de153263ac6d718e93e165648db49f071e047c0c65918693dfe11582549c8f0dbc72340b9874a02e41cf449f893a127c61040bb9efe0e8405d80b718293dfe06080bd18293df6302880e9ef717cc61b4679968e1fc459388b10cf214a27bcc0fd01ee0c5a7bbc60d159d3dd632a8657102d3dce0dc81bd044e095a221c4430d513bce1f48aff05261f5c7794f71848625627b7c41718a93db60a286d704863cd4461839e98c3143c5f38c6118713dae1bf880e9ed330dc4b7891c9ecf1c043f54f6587d60f8c5474f63909e25b27b0c65919193d7e26d85a09ebb03d41cc4f5b8222042c31e80ef101d1d3e3a783350ff53d663af875d00453d5e64586ac9eab1bf42374f538836107453b4f5186b20d6c0114b0190021ffc1ac835b16012e7e40087ff0d3a035c5cf4f4f915a1f727a6c4b50ffd3d2e66185d110061ffc1a5834d1e9312d40114f47879a10fa7a2c9370d553d0e06583189e830c54100831a86f3097c3648651188a23b40b7892906662c0c54586ab057e0aec072837884370c8c4864119843604640e74f3f98b60c641178d469e7b056c34e4f3b86660b740a28f349e73193c789867e9e6f33c4777c92b129d31d63298eef18e93cd6496889b0d021f641474f038bb61ffc401820f1e06008c25886430c9a0ec4799c0f102153c0e06780d31e053cc61c783129e5f126c1f64f2d9dde19fa795c0d30045)))) (q (q (ReplayFast.packedGroup 6 0x473e13982e121f5473601184030a6d472e336800c97c72f8c032801d02c147261028254a38f134c21b51c583120e5416551338f5244ca825c15d20961a828e1cce90ac147061c78812a37f04b409381b6a37b09dc00651bb8a1e30a28dcc4b723720edc068802304060c5c1898d1901da0a0c2e580aaa37312dc10480230196401c18a8225050209543aa81e49a770bbc1d983b5049e34ea419c49f106546de681880d0f3a00ba8dac181059d16462d88590869f0d441a74f49998240fc0698f48953b16742cd809f153946ce45388510cb631ba45cc39f11720a3a8d8c2e7002946be2b78558a35b1c042bd82e70fd53cce3268f330c852e465ed8b9123552d8e2bd8b62a35720047fe87fe9c1f169c1f48e0f224946a677d8b2112d505360a682a8a34f200c5c887fe96af25743288b569bdf1afc6f786c0a34b005423341dd83ba00ba8d1c61d102546863d5880ca33f0d0419f8022a33b200c3ff834d16a1466e23a8838a3330d2c64451978ca62fec39e8c6886f70dec1655195882e30a28c9c0ab004603d41a5919183ae0c4a8c7c80d101e08c46944ff186320c4c07a8ff0a31b027c011518b88561b0a8c4c5d30b9e008a8c3c5170be62f9a83ac65320e946161058164a3073d444009181841a0aba8bfc5f1101d45f640c881b04c63ed2831c73d20c545ee40690db05a545e625a84b70a7945de0ad8f3d0d3e12d4825517593ba05bc52851738c8e192c25785068abf315456482bc88ab18246a2880b046e0e6488980ef0abe115432551718c123514405839315de15628b7c0d706c545b6107820d056145ae7e0908489eb18b476984f4a2d316e46574e8d820217ec74650418dd64102611c5b10b7226a461189aaa1bf0b3c36090df0d7d459e0ad82aca2cb34343dc4d4b89ba168c58f859b073b032c885433b808201ea10cc391062608c440941f181fa352a0cec2d902de1b3432881450d0624a44998b0315162214450909d0d5a0aec15f8219033a0a3c14984cb01ca07c41ce80bd10860cea6bcc7df0d8235e48b1c235031517662ec85dd004545862b48be6a2bf173c2d0515d8e5e1ca411881e2a2b71ca48ad872c9b3b1e446ce872d101a456e3399159845e078a8abc27305c60aaa8aac5d50bae3d4466a5035a06a1ffa742c7651a162e7a5d3c4011d0a1a6c34f8d65096e2e9a645c16f0da61ab22a8cc8b0aa1021e26c83d30921014637686be807f206c40c8051010e00fa8a9c07705a545460a78da0a29f002403e514d8f56204a885c0f32215452e09b8210a293033408551478e6e272a8a2c0fd01ea16728a1c4290ab105260b781730291450619a8241073d21d60a4882110e901d603a800ca27f25cc47c8c20a27b1ccc27387cc89a3134474a513b8a0e190a89cc617005d144e28785111382184c4e1432d8aea416a10ac5730ab1030e2dc8caf12ea251c5748ae112da224463d8973125a25dc39e865320c21cfc34087b90f760f8c08a81ed09d608546d58a75111222dc289881903d611ec048805117460cb431380c2a26f1834017513585ca0b2a899c7ab005d3e7624784369eab1bf4281857d1f3a190c17780151eaa11b41e68bc2a2630fa4897c4170d96332a896c50f0ace2b2a895c267223944a64dc8267136d449e2548492a24b15942f9862c97fb0b5c5fe51239416281c5078a091402280c890c6510b721d0c88fc50f223b3d8c3f8511b93f627d44cf89f706f2274288cc9f5028a267a6b6cd6d1339445e16b82dd133944564dd89b90646403a889c0f9073144462d1859b019602a2887c01d0bdd44364fd874313e9442e02380a8a213203c86f880aa20f1b2c3648a20a207194488151058ca232aa80bc9cd202e2722881c6a90d9a1b244d94d3f9a7e28a42d88a42836b04dc0b3823b036938762fd8e1ca20312942d1859b019612bc2f744a589a2129428450ff86c2168c2cd80cb096617ba87ece7918a943ee0be82caa1f3034c1b350f785ce0c6c095818ca1eb143c2b28c290fba107420d88ad18dd43ce07d90daa1e30e5487450ef87120e4c508831f13f943b630c90eb8f4a202a874c7a710193af62b2850f0d92105c1f484f11d7a2f9a873c2370f5943965ab895ca1c711ac23684ad081543861c48ce0a1bf03e45774cef872e33ba86eca39140628fc4d383330e860b7447650db846a00ba86cc0790ab5435e39e8743147a1e4451f50659a7e1fc21e4c7d707910de63a18378a0c71b2c8314f838da23e0a7fdc6cb20c93c7e2888f1e9ccf1b7c7334d878e0a361a6b1c6c91ff517ae13f8d628bcf179c00f85eaa0c7194483150678daa419a7b6c2dd1ed943563a18d10a1471b548514f1f84c23c7a733ce9b1ccd25c61e889709ad71f7c6b550558ca641527edc2dd1fb513a62b484e89f6b0b747da4dc3878e370a6e7c3cb1b9d366e2718d9aa1271b3c7b74beb8ca62faa6cfc66f1b3d414e33990529fdf1e847f74f2f87823cba798c27b1e6137a63338de89ccb08b4732505b89b2424a347c68f20b53fe60928ff89e3b011c78e50d3995227525d5cbab005d3f860238fe0a1a30d0c40150cf84ce3baa866c31d009e0aaa865c5b917c94326003815517c5431e1998c5185ae31426a7cd4f0809431614087e0a18709ec1c782caa183001c0314e978f123a5a85fc27317c6341c0038fc8a17b1bc458750bb8652) (q (ReplayFast.packedGroup 6 0xda496186151012181430987ff199e2dbc95892b70d8a1bc437c86f70fc2168412e804b010649cc6c480c9018a33bc14282b105aa26644c48983116b22d44ff8a0d1416283c8348a06916b0c8c17d88b3116a223c4538c7b12f248ec441901118454b3650189ff1416424c50752cb8056333c93b52c984c20c7c17d52c7939a27244de89c5139641a44df52c5805a0e62961c97b0d162b44950c7e10b3a166c02592c092f725ec56892a124414b061e7800c92f71ffc4bd52bf84e60ab295ed2bd0019446688c89b8a57b01047e44ccb882e332a95dc04100194ae602f800ca56f114485752b585ce1fa294dc07700194a16667859aa15f0f3421b497b92f62b4491080f5250a185440486050c262dbc958802f01ea49cc1b483db0d8e08a41ca83870fa242bc00483cd07e60f4405486c5019214e43f087e3050a266415891fd826e35cc92291fd132219fc95a8929140627fc506929b14154ad66b992450cfe24a455d8b0312ea4a448428b3713de27dc84989eaa3fb35cc53389fb14ba283c9439074a15f020c1ed86c7001a012c3f08539188e193c22f87e30dda258c4bf90af19d647f44fe8a5f14d228444da8a230e6a2f7a8fecd7323fa27d44cf89e925670ccc7b651fd9ae647f2958c45d095a1412942c97b244203d4939859b094e0f3c94252af8a1e32327ccc6ed1f314ab62b58a36a5571684954c0a700194a9e18687e0a54b05bc54c497b92f64a8e1b08ad10b424a86053830d001a0f443f0529b9606424a4bdc97b06c249dc1b09295950a00ba4bdc3610b424a54014897b0dd6311c7ff8804a52b0d8456885a10b364a5494d5273808649ca94dc02912f6117c2f883690d8e0e541c386050c261bac380929b13fa29a45198a6514d6279c4da8a41253f099c94ec50f1f054a6e92283db1ae6311c94c83d100194a663f087e904ba0b54891929713be296451c8a4f21ea28aa94bc67f1e5a2aec92d897521094a5601486fd12f54a4e023807c9dcf297c5348ee714d54a466b987f2a50f20a4842497b88121034004897aa4f31174256840ca47f007c01083629ae311441e6840895a335c491f914515a149d65048333138d35c691f9279228a00bc114822f046e2dbc00583690d8e4a1c334869708021cac09a9275199e097413b827d2442166c6b880830192031440285531b3e1bc437c87e307762664947d115132e264c945928f13f226c45068b3712194a3e3c0873723fa4a364f48fc5133d4a2e4e989d113c6267419182430f021cdc68845538aa610da944c243141149d60039275244149fe6b9927f14bd4a1e943867325014a1e01492790016001c91080a924e6007c942d26d080d49e691f8ad324f14a0e1c9802ea4ff29a439a8a6aa4f349e437b927ea50308dc117872aa4ff002c2058361003e35c293ecf2d24f7099c4c052798016101400f84a71ae335c493bc0fd01ea167a6b8c0071ae149d629c9273818e02a2938c66924df09f43f0526d88be14e2935c261171d42be53389fb14ba29ac4d989e50e7a0ca48575269a126499e49a8bf6a4cb27244e089cb212626f2931c6c5025a1f82930c6590d55497e518850f147d49765178659145945d68ba89aaa4b727bc28789eca4b3117c2288558a48349045154683a48a1a0c6c389cb028a26c292bc3ab0fa10536176814ca4ab28e452c90931435494e17682a8833b297c53289b513ce273c12f819ca4a319bc3f0524ba496152a927c98f249b36544ca524b9326492620b8986a48f298c20b8a208323064409a524599ae296c32c8a58a48704a43f050c58cd24312920c5b9149d48fe30a859b247b1374405523b93aa27944f189e117ee277291ccd73168e29f653e87f1140248de2dc8a06a46b116c2568404a46703e4079831aa463194c796522f94ca16c4523522d882e143c22488e310cd0d9600f802106c948ae3798b80a4530dd41bb8a748f1b250c49b416d82da1e343555227895a12cc32650fd8cb243f2912c10d076d488e1ac876d100148867af8ccf0b41487e81382aea43b174473787ff0eb62d4406480d324373d7c2d08ccf0a7948663e887cd044a07f437a8252a42f3084294851114694856137881ca4271e844095211a04e1f825d2cba512e9483e3ef82aca41b198c35e86c50dc6062a905c6630dc648260a78af0974b31ec47087b9174a112276bc1031dad41e62d290789bc7198c37186be8117022c6f152078466062a902c36108d1480e5938528a4031cdc7e251ff8cc61b845d351e99df61cd479b51e781ee09ec18d81f1040207920c4c61b0c3247fc0c491e90fbe09f48f351e983120b4c8f485571b3d47fe13f802f0312454a8fec329216e47ee78382faa3f31ffc401835716a147de3cf880ca28715b48a151f5821a0ee28f9c017036547c629d8d6500c52a063778427150147be377918aa3db183440551c3805e10bc8e1518b8f52462a374c7970dd147ae219800c80f301e489951e99fb2454c8998f1b23cf479c0064fd9872e3f62538c66314e1479e21986c4a3cb141c32651e380ee3c6a8f0c2290fa1477e27180fd15b947761c18381005d476e3e987cd0412094a35dc61b00f21aec2b051d9891e45728ebc3230e6e47561218d10a3a7033c08551b584e60b848da4e5d831239742b0435186a2043272cc5a51cb1095e0dd81b9040a095a8e8c7a51025) (ReplayFast.packedGroup 6 0x77439541d98ce60764397405d80ba003298ac59b262a1682894cceb22514c5e0a2899ca62b03dc93953138836152a988c9df13c6369c6c2530f9dba101c259859aa61705144e752a7849a1f4264ecd19076d29ce2cd92d10056333a4bdd1f7005d13961b58a0885ff4b8c3fa8caf166d0b0617582aa82a30b040a88a7325960f441e7930f254d0546160897b09664c440a8868b0d2e1be476482ff231105460a8897b09660b0477e840708ba0e441c984e5005d054616081510d164c22308c611235d0bfe1c8837f04b24c2a0a8c97b09664c4416082f30b4a0f6c363840b080e14d42e891890e021bac93f8151071e0bfc0ce84710fe249144b98975125a251c33f8a5b14ba362c52c415184ea49b40a888c885ff0e441bf825905fe4c1c64e87e0a60f09d498342ff85fe1f8433a81d715a6084430a83030b454c4637886fd080d3ea61178229042134a61c5827b1f5129ce1e883cf0e5e4a04539830f0b4603f4694530f87222aca953d2a70b454c360ed872ea6170bfc3f052cb81fa4b2a984caa50fc1394e7298a38a60f0a040b153018fbe19cc97744e58c2a1e9427252e58c261562936c27524d949de4f1873713c943be3c08fc485ff0c2c17f8210a01b002c93b92d2984714bc80642c18582308c34592810d2e25ec25985a526024b4c37886df0df23b242e985d123121f8412e890f204a43bc1c492e0a1df0da41cc835f04b208440df930513064bcc87792e4a5e74bc49795305a22a273a980c59510121ca2975c2a9056209e403252e1992a2d4c01750258fc2360c81252d38012123c568523d8b9a008a160cc2305820fec1fa83cd0016002491e80fd12f617c434585a507b6184c30288090c2a1f846778b6f005e4ac414286c523c22c044c48dcb133233842878c2111ea23e448089730a9626543f88737248d338650a8a37147a28ec8348a3e858325ec975852f184648f407e868b0c2a1be43f48ce10fc20b0497052c3a6024b0c3f8523d92f64b4c91e530385c642fa980cc6325ff273463589caa5fb035406b82aea5f70b8495f523d92f64bac2e98c230d164b2c3f08c950b4648f46675265a4ca273297cca6914462904532909314d54bb611b880aa5d7308c34b868b12f612cc76452b7875a192a09ac13500194a6613982ae9b53099c7c14c239b5225ec94c8595184603f4559529992f636a495b929907e6117422f84b31dfa4bb41c4838725d54bb69768701101608dc1cc87e901ea0bc42d18d830e424bde63b800ca5eb0c7c97252f398c63c1c17c52f186520c8c4dd52ef809a0032976c397072a4bae42292e989ca00ba973c65120c14a661b0929917854b8e4fa88831411478611b91e0a56f12cc76e8407253300245684da992f636a42e891890a5e171c25985a5253203f440486130c2a4adc5b792b1005e1fa496f822f04520e541c387d125c6002400583f307a21f84362828505da1c0a971c3db0d8e101c38086eb25c219d40948211063a4b8c972c9fd13ce28445328a6b121a26d2971d27f0fe235644b988c1125a19fc4fa89df1412297485c89aca5c31f849708c7705e14b86006827705e14b7e32786c524894a664bd929925a700241e78ad0a53336a4965897b0ba612cc203929925a61bac40584dd0b46311c0544d59a4fe356296ecc2b15a14b4e965802e95a32b442d152cb805603d466785a2a53325ec6d485d3005a00a466785a301521bac6234da992f612cc1b08bc320da00245688da90b46002c004861519de49e64008f51190d36a64bd84b3081a117c8368bc324f235c41b083db1b514a561338f2ca4fb00bc077864a9db7192c1d687e89b53002456883690d8e168c2f880fd1012184c30a860516de00bc67786c504520e1c92287d124fe4a644fe8a5f14662904287927c9ab324ac5a387f11dcd2b4606580f5015125ee568897b1ab236a434592811db60fec8a292df25453b6e6d486f7252a35644bd92a11db549b682782ae9b5349b48a28d59252a4b2c6d4897b15a24b4c96e52df9b52003296ecedd1db54b2e1c88d58a5472af4006529595a225ec6ac8abd21020032936d2a31ab13b6e8ef872d061e16826acd14512f63b6c345928115a249b49408d58a4ef03f4936cd9b005d35666ac802e9db74b2c568897b24ee45149689295001200bc7af84e324e649b476d529595a225ec93b9145252a4b4e1f9800ca52b3b742d080a9003e007482f915c9db73b6c94a8406a5a3166c2ce8edd24e649b2965cad112f649dc11b8c2314e63b6c243800d08be14e402f8229045e0e1c3ff92d30e02058a93bc36124ee308c017859b1b36138c83692958042456a611c2371b66456a4bdcad112f6308c94a83fb2552488294acad112f61a5c61192d125961bdc95092949e43090c3c087371e414b6e55e92c10b354b46016822f0452333c83585a1001a0c0c04f83f925a136a601784db20d5312e13c8c4a85bf09cc16f8da905514b663fa85b9145e3504518529f938227344dc89b7139626fc4cd929f13913c7678e8560a5af0ac493985a0a543129c1e784049847308c4bd8ad1070e1a2c9504edf93b23b7c4d352d594aa294452989dd254a26aa950d2cb15664a82969c05f00ba0d7c968c21100454b3e1398d07059d4b0e4fc873713f5308e4bd868b15a2308c1fd92210fc2012c0064c23a59625ec34b868b15a2))) (q (ReplayFast.packedGroup 6 0x2032591cedd080e4c3c00f915f0c2e18546c4802f21d2311a14bc09d02a235c4859901507b61b1c380829713fa297c5918a64852f1c040a88d71013a42cc80a835f07b60a5c2d291891d1e3ad44fa911913ee27ec88689b913d2358c4148fea9d6b0d7c9ad8973125a226c9738eb514ba26cc507895d13994b9e52c89af141625744e44eb58d8e4b9c75a927f0d06296c4d68a0921de271a75acdb303b209640b18211121e1f84391c72310193a3e2ca8e8f1026058c98e8721024e1f8214bc70108be42cc80a83db14e614e402793151d6a27d44cf911913ee27ec4dc89e91ac60ccc16e82969d6b3ad45318a59135e282c9b889c89d6b3ad4992ca5d1366283c4e68e91828a3a444ae4eb58d8e3ad4982937b0ca21d0c9925293905219fa75ad293008a3ad2949c7e10e422032859c80f166b203430b86151669405680a8edd080e1c0c00f84b3247e0bb49af9315055540564cc870107b61b1c94990150b4a14d49b7937f14c629644d78a0b13c21d0c859537fa5ce26cc50789e51d9b24bc7668882a5cf4b9c9bdc9ad1412086c4ef536f84e60b8c95f87e10252258a949c6c713ea267c4fb89fb221a27a4328867f1256253c6268cf0a02b117c53985391847360c95c409d9ae2054434587e1013a308c4cc90151305308e61187e326de4d7c6a685a0a02b1a5c201901502a220343bf880f0c2a184c30b85f10d161bdc37c86f11efa1b1c58c91bd0b4a165499a93592526265a9accdf314a228ec4e48e110ad23b02949c97f18c625cc4ba8905127231ec96a923b251e3b944c5528f943e4a944d151bd8a724c549568fcca02b2da4175834f0a660ac204ecd710d161f8437b86f90de21a5c0a88f7d07b61b1c8de835f013a1694611918926b23a3c80a89eb13fa27cc4fb89fb137227bc4f4841709e215a4199844911ba48965a387f4a02b40544e7890f25e9405680a8a631366283c9938973114e24bc48789e4a02b48949ac835f121e4c14631897712f2248c417928f050a012c2d185f10c2e185401781d520294a3e09881d90422096411588130be240569ba928f202a269a947cc37130d3a3e2ca8813263a1e9c3928259042102766b8868b0de21be43f081511efa46f412e86f707b61b1c747856f0fc64dbc407880d26be168441e86150106027494990db001a0b4409889970e5e2664947937593064dd49bcca0b06d627829bad28b26cb0dac4c24e8f84ba4d6429c804f1d1e27ac4cf89fd13e627dc4fd89b913de27a420b84f10ad20ccc9b24e8f808a3a3c4e7800d04fa4bd2747c045009e09749788e8f14c626cc507800d139a0b7413e829113ca225c545892e9d1f4bc4022804f04ba3a3c4d78a0b001a272416e827d0522278444c88c11ee14dbe407880d1f9a185c30a92ad8f4e00ba747d2f1009e489412e890f260a3a3c4d38a03121a2762747ce8f1346268420b84f10ad2445c9564e8f9d1e27fc4e9841709e215a416c92ac9d1f243416e89d50522105c27885691d1d4d9616e92ad9d1e0a42912ca5114aa243c9b251bd98ee46f26b8c1511efa0f6c36392ad1786102c20483611ae2007c010845f0dfa1c04972936f16d2203c40683650c2e3dfc912536f9efa4dd49b79373a6e627d488c89f313ee27b44f7865126f14dce9b98a2b146628b49738a30a6e74dcc9bd8a5f14ca26d452089cf0ca24df60a293798a1e4de29bdd35b12e623e45f28a3914764b9c51f5373a6e629529bcc56519714dd67be934f26de4dd45158a33145a28c49bbc9a5140226fc3a18fdaa6eb4cac9b193730b72297c591c9b51422273c3288145164625729b9ca57149e26ac4e28a0726e30b74557536fa47e007c9af80210fc24c5415781291fd94dae922927f26564d8c9b585b9136a28445348ee704861e04495936d929e1eea9b5ca57149e26ac5038adb06464da612190d4a55b1a2c34b86f71d922f34950801f26be1f82594cdfb13d627f44f989f713da27ec59489ee9bf737ec50a92ad14494d9e9958a2ca66f4cdc52052f5a5ea28429b2ca571356281c4ee92f112194d8e53585b914a94cae9958a64a6c3263c2dc8998a6bf168441e8c94a6bb2c9c610492f82de24ba9adc7f525e226e463f89e8a6b34b9468f84e1087131e65328a4114d6295c63c8a22a67f4bc499f89b8a6af1fd43f88b370e6e27ec4418a0ea6ab29a451e8a531fa628ba9a9c4df08714d46023800ca28f451c4e6534f93fa27cc2dc89eca69b03ec079859e9fa348643954247891a3f420eec247042104d60ee8134a69709cc17082a8826b1cac86d8134a69328045088a071fa6280a9a3d0db05a14d167238a74a6873e0c4be5341941641fc4d74b2989e2105c7e98b2908914cfe19989e89cf7208c73d4d4d819235321bac41719150bf617d82fd06ea0ddc0e68a76a67b27bc4ec8a0306d63b7a99dca2d144a28a48b08a12a673294c54c8a509feb034c7fa5337946e16e45125335a65200ba7e6cccf263a3f32999ca0f06d62792996d32d13ad4a2694489aca66305d40368f52a65f19cc95d532d86d62802995c5b914a14ca639482310e5d36ce3d38db2a64f27ec63189cc83ab1e9c0ea872a8147028c006417d82fa00ba992c67f105242da0bec17d25260b4a991c15705514c8612483b2a63f143c796531d89ba333a539ca73244214e430b9272a6374aec2ae53198ce6) (q (ReplayFast.packedGroup 6 0x264494987fa82fb04d42cb815107f6462404e817d15463d026a6c9eb134628744ea892f13fd2b56118822d0d890c4630a8617234200ba122c34b15a906464918c3682fb0a040eb831a826b04d400483cf07a206440be859a83cf02a49398fff003a3fb20c8c8050b4220f43f083071ffd05f659a8135079e0f440c8800b001205441ed86c702fa3df491086150c2e184c98a8d891ffe00bc00e80c503ce091418883f30e021bac0b08c9704b6353494c924524fe356433f893311424dcc9a7936b25ce26944df8fdb14013536922927f1ab219fc495894f126220b40c78dcb04721dfc9a48d4d055e0974918929719e226d26a6d27f23e64c1264bc3b71efe2032188d2211b12007c30986170c2a3df41ed86c7081a29cc2b187e3002e20348d08d4d21b608ac3818b8d23fa06ca122c6150c2e48840048d89018a007c7ff80831efa4ac41e7861307a2002c1ed86c70d2e0fd41fd86df0df21acc6fd8b8d048a324c18886c70dbe325a45ad2d9116a294a64bcdfb171a2ca49638329132a22d44ba8c7b1b2a263a45ad3571a82446a188c2e51a99091612e86c7050a091496b82d51312260c45a937526650916175834f25ad05f68298135079e168404f883d166a0f440c8815107b61b1c64b86150c2600bc122831125561c043768dfb171a495491c827b02f949569b892c6a47337ec5c69239129e48ec12f8dfb171a48e449b924524fe48c453e8973125a23e433f925526a94aae18883d107b649fc36387e104ea25fc8f9c99914fa25cc49692a313210c461ed86c707ea1b7c3598dfb04ba09d45c692c7131226544cb8ce10e6e143c53e931d1ec509161e883cd07b61b1c1fd83f307ee49fc65187e1004609d41838311255609143768211248a04dc0d887e90ac62e344c8867f125224cc4958b031142253c932923b218e32769668a0c992f414c09a83cf0b42027c41e8b350be20f440c8815107b61b1c30a8613101a00bc95791a10efe08ac8f99245192e4cd43808989193a37ec18e8b8d19c2143c9a68c8d082e286c4148a1ea66b47cc00581630e060fc40ee4c9787e60fdc381919f1a32325a988c9dd0b72275a957c275067a0bac112523194ce497c9188a5ca5474a8c6c289caa557074c38187e1060e4c1c108822b044e1b12951cd851c7226c2112c313044a0eca8f9c69707f207768cf81dd00452cd60a88b349a9b35346c450a19fea42828c8c567130d4636287898aa0a705447be4e378b72220a64bc249076d139627289f4979b105c2b392ae95af26fc0a289a48813413c18941dd83a607721b0c50f17cd091e26a84e30fa1064641e8247266904d604e8bcd026a325c2048abd0b36167496d918d15ae333c1849251041600b40c8930f25460d820c8c68b0df20642204c7ff013a325c09a8e370b420c1c04f883d20d62f340a8905324a2185401786b30fc204a409792451a0649fc18e82f307b61b1c8c8840b0812008422f870106ce2c648f9880ca3234644951c45f203614e28f9c19d0efe4a444b9892d127219fc9c29311187626b28c8c4070e0600841b3824905de47ca0c8cca30321325e09a809d02a2325c96d918d05024642829ce372555325e71b92ab05020c4c09987e0826b02749518c97157a166c2ce8a9d15ae0294105848d001a19cc09a4c9782a2027482992ab02a202748298c97270f2a8c3f052a3813a0544695938725454e26188872ea70f054404e8d2b255616645518314a0a7414c2cc8d30992f1f7c2cc8c969a570a046954d31850234c29c2ca650d062962953c79f254d46362cd859d094e46329c0c4df09c61b129bfc25f13ca3bec4ce536384be3e0a634c73718d235025c6cc79171a4be298ed25d0cb2298c98e8a649b4336843d6530ba61626d288dd363146141fe1998d409e73299c506907f136134c60f0831a979b02740a88275179a3ce425985352312413c698926c9e732f3404e827526fe3ce422f85330fc63b7415687e120d604a40064f39813a2f349bf81510a72446c9878edd107a14e402f82750c2a1f8400690ab04ea1b1c829813312f60c4c4cc927f063a264479c8abb12ea4a4288dc05f00c209d41fe904f004646440064bcda2362f0c37b8bcca23702740a8911b20d642ac1ed86c72702102c204801f0dfa1c043758f7d001a414c9c2831d067a4e0e922927f1ab219fc55d892b12ea253c9c189b514ca29ac5348a110f0233c29c2c27506260494841538397f61fec9b6c98f0b7228ba6acd24524fe296452f8a5d135a282452d92410f02090c6ac936c9053361c4148bfa8c0f0294303859ea70302749bfc2750d654dc613a87e0a69b298c5168a61263b4cac65351bd98be35028afc78123a9446e13a84a706c2413c34b831318b649b40538a6d03ae4b0288cd34d00f942ce98a85389d6b27944ce8df513a53a3e62f8c6a9ae3266c61d89b6964728344f18a61121a26c2359c68b0fc10a5e2878ce0813b054414b809d0dbe1bac76e8407003e12cc9af87e10d66203214bccc30ffe20042598bc31556082c3458ec8813b05441ed86c71ae202748598b2308be1c0414b87e905aa0bac172880f101a185c30a8e8f0b4a266475a9015a23626e275aceb514c629644d78aaf13913ad675a8a5d136627340a28b7e9d6b33444b9892d113624e46b692ad0d06296c95289ac9d1f203c30a8617237a) (ReplayFast.packedGroup 6 0x4b1c8ec53e988e2362a9f3c65b0cba20647a980e90a954f963ef868d0551362e32c8d8aa7c7174c8c48f591c7a07fc39553e198be42729edd3db101d4f7e40793dd846e376a9edc23708ae2bbc6a5802ea7b34b8c9ebc7f10fea44343a18323141d4f5692f871713c94f4e5318cd113ed4b46968905ca7a32d1c4a187f3166e1c443c089fb210a283a9d6c4b70b354a9e20b8fd1925e2b246454d9d872647cc00647938cca1e4a128c6650f221d4c6ce93ad0e564c647e88251254e078a9e7c5c7167214f432480ed24e54f363e4879f0c9203bc1cc51b7872e0e548db53cb8952168a22fc9ed08be36d44eb51b7a4aa00ba83ac59d0a7a03d4939505d8b3a49cc29e4f8d8cca4a043958ff90d4103064958b471286030248ac48d12292fee133832920b91c5e13388b083eb0e3c8db40c1995e361c5fd873d20ea128418e80c103ea0c4c41b81bf11ca1c4c7c68716a78b4f1450d50538b2e414a9e4c5fb20394f1e7b08db285731ab415c884ea6db4db453453c594b228ac1b08a38a787284c50a89bd2783143c9ca53bf945a28941008a12a77b184c9d39255101e1e7c22b802ea77349549dc53bb872a20329dcc80b101e1e7c6ed53b7941242144fa44578c2603e407a84570b4545a617f934f24824db439e9085140245a450353b5935a282449789de88af115c88753b38c0a17340848648a7630e44550800ca75f4bc43f953ad973a18542824d9d803e00846ce53ab960e25fa412c01d10494ea614e8d7ea74f184c4054d9d9b3a008a9d2c3890c2e20429d1d36b144536762438d9c842f2b1c63d8789213a085c3dd53a180a63f9a9cfc5d110061ffc1a48f51096a12ac98a853c9b83370420f52eb8ca24baa9ceca870bae4e6e5548802a5d72bf47f3867ea2ab082c10381b285d30ba41a985d11556175c0ab92ea953b455481a4915922e2a722e2c01b122a1712721ce4310714e6606680cf055534866909026a72f260c4c2888313314d562e484ff0c853a563e88e950e591f2e3e5935516c9390607e8e409c5b38b449b539584c2213a9c9c09d0971074e0e983129ba7099c6e953918ba22f6c84887ff16ca3324064921a900f1db41aa8806a71f467c1be83b69c5b24ac44c8e2d11614e360038064a71730ac14187e0a70b27cc13089c482f309f40bc537d868a055c13a82a8a3b3002c33891d8a6eb27cc63189c4a6e727dc4418a0aa6d727ac44189fea6ab033c32453499ea2200a550c67305022a828f9c28323e52a768c48a9ca3fb12fc3544ee98b4a2aac29586310c5a07a4774506d9ea220124a5c67112951336011810923f908fe11f84cc8aef15dc8364c418d8e0f6c620809ca15b07fc856474d87d61d3433f4f8b898a3e2a84cc92b168e4262062c0c502154cd60a29074a463250c5a38caf24622b8298ec077084a0032825c02120954b5e02f853ca59b4b3496b4e1d87ba387296bc15d15563a62966c20b0eb619940aa8f51090e457270aca6714a638543dc403984ce4b245fe80e300722b12963c5a301963d628eac32323a94af613986a1055a199c33492bca563196c3544521800a148222bc56108ae156a412c061247113de41288f109ed4aae194826105f113de225844d093a13da94ec2731926199c334868d257a483a94cc69301393bb62788eeca52746242ce526d9a7a31fa92ac615159d48f61a58aaaa0ef0a0c83b50aba15605745555239a31214f26d9c275014e36cc55e52318b4a11c42cd51f3814e2af47a083150b4646248f980d7095217ba8fed1f308c719242318646a3e7172491e510fa0b615823c9c48d0f261ca2836c5c70a6d414e7a091889ec300848874db38b4612a48278c5b98b60c6411781e49ab3082c1b34151805e02942d1409d813a05444074c97934e28ec51e89d902de498263eca2909e2284a59aca291356294c94e89dc954731ac4ca445f934a05bc4eb440da4c21abc20b8a1e8813055c1564311a4da09d40ff8408840319445cb419d84021cba04ec613013905f6564892e826b467c18b409d966a04d42f884b30b4a05441ed86c71efa05f455585d1176a2c04400880d063a0d2c100877f013a2a541e883110fc209740ce840d08be1c043f482d51b962a8c51e8a3f1472269c51d89c10e6a23b2551d24515462e34610850f1e092e364d28a2f145628048f489be954726cc5188a5d14aa4df44e6419d8dee37ec36386f9171a06745518c7d130e314c49e8923186e263a63ecdf314a228b461c88f718412e3651f8a25146e28544d38a03187213c41218c7d1241154662984170aa12a8e50f8a5314c23184517429793d627cc4f68c6113ed06765338a6324be491c7b0417d8c2e18540a88f7d166a04d42cb8595096616941ed86c702fa17bc00e80d101ae0a5c836840d0e021bac0178c9726523564922927f0cfe24c455d882d12ea06749ab8a331482372c610419d9ab249fc922867f157625d4179831504ea09ec9c1819d25fe0ccc6578a0c852f04d40a88f7d02fa185c30a8b350b2a0f6c34586df0dee00bc99486c71bf62e342d289951312265c14b8ca682fb05441888b3502fa04d48c485350a5e185c30a81510b2e16542d283db0d8e414c04e800900160f441f9802f0fc21c0c6d991f305da055c55182b0a3e74ad414250539e821f7c98683db0d8e00bc0e9831715470c7493f92451332))))) (q (q (q (ReplayFast.packedGroup 6 0x3df45b48b6b10161dfc3d3839901de118c32585a509ce3a5c4fd910d133e27a44e88c27250f24d461d4e978ca23d143a18c79a2ca1fc246dc9a523aa28020fbca5714821594287865114d6288c1f4841709e23af463c8cb30bf217ec46e88db12562c0c57f867f040207dc74b40df81be26623a7c123217d037e2e286c70e9e49fc94389fb13f227bc4f6925b13ea27cc9a78781018615943f885fb12e625dc48289230a9a037c31852878e9e17149ea8701250e286c52e8a2b14b641a45275287a7aa1c046fd82ed0b8a1d3c93f92450d8e4feca1594391a3a4a1ca1d8adb283d50ae5d6880b0efe507ea1594392876294ca0f8a18a8773feca1d911ea85728bc509941f14494fee51f8a311442446c89653d58b8a1d3c93f92450d8e4f5452e8a2b14b626b45278a390f02447c8ea826714122eb44ef53d58b8a1d3c93f92450d8e4f548b4897312ea25dc4bc892d114e24e4491882f0d0204dc9fd9123286250d4a02821706461d343c083a3192d4fee1718273257e0aa4027831d287a50fca20942b134e28f450193fb23a951064d58a0715b64752a1fca2f134a28043c091d4a87b28fc51888e914a94f5693f9245175a202c3bf943c9e8b26cc4f293d51e8950f6a1e94410b721fc44b98939287e325aa20ca53283a4b52a1fd27b223d50f651789a513ae48c47a2474f8b8a1b1c3a78701287a27b44f589f507d22ca2a1ec9911bf60bb4328942f28723474943850f1f3e448c3a1908512e624b44288c912877099c4ea5439947e28dc50a8a25286f1d0c7fd52879a3a3e7c3a1942b1432281c9438c909f3f288488d8a5507d24f5c5be8be49a3b28a45188a13140213c43a18417210a25cc4ba892d11be24e463d8d63089a2de46018137001e34723a7c5c50d8e50dc4fd89ef133e27b492d89f5221a27cc9a7942113a250bc4f4824305b61d3c4968d63027650e23a7c2db0486230c4a8897317e233c46568f9f0e9e1e2419b8daaa873159432887f120c2447c4b9897512f20f8c13589051272085c417881916222fc453a54378b8a50dc52e89ad2842277ca17821b141150de2e286c70ca25084a179431286a1d0c8918323210a503c4b9897712f224b44538923105e1d341d1933d134e0b6c4ec43a38ca224b433f83e30a1e2144133826f04da26744ee88ef1032090c2b2901d020603a41d15123a246099c4e95435936627949ea8a0f286722944975431946226944eb821b140150be407880b285b0e1c1c48844a85716e42b293d712e624b447c8d63182a50a609b804f257d509e6108b7d26e517165ce85c48b9315bc2e45425934e280c4e082dd04c230caa11c56713113c0678089a68b9317242ad542185c6360c139936f0fc23f2433892baa83f2e5ca0ed231126d0b7e16f85cf0b3e446405480f516b102fe59380bf1841506e2b9898aa79b002403d4d43873a0b4205fc0bf0a592d9e2b98b670b93156482d839c88ff172423f859a8b8b1bfc37886fd0d8e203c9de925510161dfc3cf87c3013a171483a85a5005e0e5c1c480f50b4611c4a0d93cd13de29046a18c96a83727dc52c8a6114ca282c39e8ae115be42129e6d24521ae4ee44b982fea773229c49c941ca1af27f451189b514224a9c4f34d43926e24fc4a188ad280a2b849da45c58b8a202c4079255277a1bfc37886fd0d8e43849dc8dfb0efe435c99b8d42a1af435c6fd9245283e1f6ca0d89f913da27f44f589f5269e1cf456545c590161f0c04e85c5101649549de880f21c24ee437887c90f3e1dfc92286ff0dfa1b1c9e683990b4a03bc32585631a86435ca0f89832837506c13389e713be27546d3931f87d2332a86bd24513ee298498f8a649a871dfc50a8a41144a28e464b90d707d2350c49b541fa83e143ca0d925aa83f212c3ee8ac7115a50765cb8d4ca837280450989d7254e269201fc2670ca2143c42587dd1e5a2b1c1f583e30d521aac45d841d02ea2b3401f8a74a79f174465f4d4b9016352c407476f8ede17543ff45c590161f249e740bf817e171298fca59145a28ec50e89e10e7a0fa4133931ea74b4fbc9d254199cf2322a6a5cd4b21cd0e762cd839d0b45505e13090fca82b09846fa8863905e1f7204ac0330a1e0c8c3fa896d04c20154427865d103a2064431883b10b602543a591fb00e1504e11e8175073e427458188bea74301549d05411928225327c9c06d00a63e4a88fc5b9223d47ee1338323210a0dac8fd540f847a1e2486a41538ee2054c350540d93f6267c61389e8a78326bc4d88659134a269c9e0899aa8171374249540994c6501e50789e5125e26caa02ca61141a278c49789b0a80727dc4fd89eb13f23dbc4f7540182b64bea9ffc00b0cce321a9fec80b0b96166c26e90e7101d4fee51d8781147d4b1601592c4a7f300ac00484890152168a66fc20b19bd4fde4e3865113914fd67d48398a7e7283c18f89cca7e32cdc59152c38f021cdc7e289e89cb309845a38893258639645c753ef805600a43d653ed841e0aba9f5c8991d0507667ac871b0b9a4faa051c5a303b2028a6abc7a51aad4fae04c859e9a9713846a553e98b4a446c9b3936d0b361cdc9f44c95968e137401593eb0b46166c0658c950fc14fae3ef868d0b46166c93985a50fea0c7415792c2a58f19943f0890f23b342047b091d883ff47643af8e3d03fe2a528ecc48f2102) (ReplayFast.packedGroup 6 0x4bc43a19129137e28044eb8a1314fe0b5c8fd8973252e3cd485d803501660f7c1f38a8c9a23306c6c04cb181521714363880b0efe36043a18cb113de3c8c4f64cb18d8e1714054880b0efe36043a1880f070e037c8948cd909ba166c2d281a115ba270450a8329181330246484add8ca2143c8968851196226f20d0c9bf277e0ca449b8b470ff1037e05485c50d8e16045d681a101be187c7be836910160b7c3808add13fa297c4da89cf14224f7c7ed87a524fd2b763bf86c7032e29744fa89ad141247546b990eb27bd065e56e8d1d0e86065c4cf89e9256626e20cbcd770a1e4bc43a18651275e34444b9892d127221446b186ab04c2065c4cd4d1d8ca227ec92f89b3139a283c13090e485bf1dfc16f8397072a347452e8a2b13ea286c4e38a39082e098428790fd108a296a68ec77f1a3a36043a18c4b13de3c8e89889ea9b0319444fd8a3f24be28844e6820104c239e268ed3d5146106866a5880f21e243b46ed40df8d8e037c22087011a3a27f45358a5f146626d452b8a41139e4c2c50886510aca143c130895d05ba090c18f889d112e22e44158ac712020dbc1b681a11622004a68ec7011a3a297451589f5135a271c5278a392482282497192f104c2159428782dd12e625e442888fd120a20bc0298df51c8e0db49f34d1d8e021b1c56e8d1d0e8636049a7899f13d226e479d89731fd536063a186510e021b1c9d7897312ea25dc49689231ac619fc3a683e31aee085c6a84d779382098486e4d5192721944482850f10a24e14137826104da15944cd89bb10322c447f493c914e934764fd89b322362734507814505ba2dfa56eca3126ee27b206fc6c70e060b9c06f8dfb15ba297451589f51436271c5278a3924822824971850f082e098463089730bf623e446f890510a23054419854f19c3196c04a4add9bf650e456e8f9f0e86312c4f98ffb13d5312e3a18651275e25cc4b6892d19224f0a56ecd1d13d921d61f48f2c8f1b16742cd905b1e391a3651f8a3114ba44b451044098466064a16fca6b14be28cc51180bf148104be25b877c81bf297c0fb8a328153037c0549299022a02a494c82df01be17148c4815d1c7a04bc175848287fb24e49dc8c96877b27ec51f8a671366288492389e5141e19647e8412f81be02a494c9189025e14c43f4434f8cd23602097c15d241e45b435040a981be17141fe870105da312c0548115a0ea203a054c5c501be0b7c1fe870105da312c346927f081220947788add032a0a1c36385a50b9e46240f48157069e005c097800d077a4fe421e80a90fbe09741ec8471132204545358a6925f21e346c54115a48a1fc488e93d112e625b449b894f125a20c4a018c9d24762bf4191836b23f60be401e811510e902a609787e126460f5c8aa85a3032600a4054412f84ee35dc3f0812f22a90d3e3f4834f0a620ac2346cd8305da2b74380882508121a340064c4b9dba4c3c04e859b07ee1df429a916c88134b5c13c805f08124622346c94b27f210f21fec2df01be1714381857b07fa2da4241c80f10164b1487343fd9b06120c04e83fd07e61df4107820d18960032241cd830af614dc29d805f001a4b4c4074383a6f627d216fc0df05c609cc67092990df22094344904b2312008c81f92d705be0d8c15481551f920034241911885bf09cc171904b23124b5c81f882500460e0c0aa86a109560b7a1c1c27305c63f241c1807c8d131a3434492bc99c309cc06f85c515ba1f8464a8773185602744128ce10cea04bc5848f271e45338613987e127f20f5c677839d16b13256407880b16cf43c43d28dda8c8315ec5b5438384e600a41c1818d1e4511fe2e385790a6d037e4cc80df2532171494e8b671a9610347be880b21ce135c26e92c508fe4ecc1758b69069e008c2cd93e502ba19046a886a0881b1bdc36385c50df2202c3bf942b2862203c8738ce1192a24dc4a7840d247605bc9479093136150c65178fd314252d9e06f86f725321994a218b6710161e94a18417d8d8e27ec51f89b3248e2794a17816f0d5e05f4507544381be476633291d9204951064d589dd0436281aa18c43d12964092934d43113d93b364fd89b322362794a178ecd141d387670e89950f021cdc93489eb134647544ff52698e6e3f4c834944113e53f4e5149269144938766fd89fb147e299c518925f1366288488d924714aa19649ab897311f2241449c88511fa62f9c58886ad04de3872a1fd3f113f14a7606f86f905c64a72a1ec737132950ae4fd8a670cb23d12a0fc27721914fee040804ca63f199464940df81be2b762e28457901e352c405845721da2b72231d2bb12c5037e2e286c70b02037c30f846313fa29ac52f8a3314821944405877f017e288c380857d136a2da45b58a1113ce46960be8c3a817f143c1f485670402332c49b87470e8a02fa231c0df0b8a118c3b9809d23494b762be8b6aa34b3df440593ef21ce2bbc23f84d709ba469417687e925ba4b141a793b30046166c127864107754b7613987e125ba166a8d2c7030afa4692231c99101be171436384630e023df4405877f0f4e1e946ed8cd90732036c4cb874327aa43544f7931f13d543563a193fb142a27544ff803f0646090486a53fb8e8632441f48abb199625d48428a02a7ab1d0c4f68a01277e317c8424e9787d24a52231c65101be171436387030afa)) (q (ReplayFast.packedGroup 6 0x27344e289bd24ca499c4e541778b8a003c07680a9253200fc37c86650fc205dc0ff880f130625f41b490750b4a46246318e3d12f204dc4178b7f05b23ad20ffc80f20ea0e1c1c485d325c105de4e6880f10161e941f340ed9332003c94c85c5175a1bdc37c80a90d8e03b40bb817d13f6267c96189f882fb1b1c22b8177065205f40ff89a3134e26c48de909283ff115c0ff8369101d07fe72c88c1126e37d464e417d8d8e28fc5108a67101e202c1b4877f1cb224dc6294177939a405c0bb40ed8cca07fc75d403f8b8a003c37b84570df202a436380ed1efa0da4405877f070600fc4fe8a23136a29044e789e7082e0b640b78f850d5d00fe2e2800f0dee115c05486f901da0e0c8948f7d10161dfc1b486c702fa50ac01f929f07da0a5c206cc9715923b7a14bc989052e261a0bec6f708ae202c3bf86f9253205f44c186f91efa202c3d283e70cca08dc37b8cd90732076407786a1026e244c39784870a0e19242d2897d16fe0fb616c898087cf26e44cd89b721c24bc448689ba87070e0c4fe8a6b1466288c52089cf192a098414b4383975a202c3bf8f7d06d21b1c4cb8c9502ee0e0c4cf89e9240227e219cc339134d0e0e36381bf04c20e0c01fcf011346269c01f89b08707098436383390a1e0a5c4ff8a1f0cb2505219cca03240228f214bc6c70a1e07de20b90fd132906fe69188da82ef26e44cd89cb23ae26ea076c0a90b8a003c37b84570df21b1c0769129037e29ac5198a231482273c2878417011a50bc0bb41bf8b8a003c37b845701da02a48948dfb0df21b1c2068ecd037e50bc0fb926913de267c4e889eb13e62ca49a789e9052e0b640b783e507ba090c19988fd00a60154127836906e203a4409881922fa1dfc58288ba849f242480f41f788ae37ec2c0942f288249a42dc8c6312e625dc45389231a9a30e4278863501c207dc4c2892f130107de6318973114e23e478089a7133a2684428852b211e33845fe41bfa85e44520bbd0fd14d103b64cc85c5001e1bdc37c8457175a1b1c70e92c7001d00fe32c803d9cf22e5a007c03f001e2bdc2b780a901da496401e40ed807e1724007403d8a7601048f8400f933226442e280a9001e1c0401f857b132e1d0c01e90152252194436387e9101e202c16a83690efe03b419488ed12f903b6894899b136e35c45649010807b1714054803f001e1c0401e89970e861b1c5d680ed133e26e44f48f3b12e629fa076cbad05661d0c32887010af6110429186c7275e35dc4b98975125a24e463d82171ac6310433f85370a7616940768261188a04fc42889ab0a32146c410800510f623440bb83ed0d5a12742a285431d8103b64cd89bb184e1dfc80b8813072e0f9c677403d8b8e15dc22e8649167203b4968400f933200fc0fb85c50e06065405486c70706003c4fa8a1b138e28e4527841704c215a4278803d13be06fc50484e505ae093c19c8b970fae10ec97185a50b3a4b4407a880e887725cc4b691b30bf23b8a127ca0905ae13944fa82610efe1e1c40984cd0b4a4b8c64d8ec112e6151c8d941bf93ea50bc922824e807b286c0fb8a4f09e228e420b89c70e0606543638bad05ce00f40df8339172e1abc327924502ce1f843d3827d04fe0034840848f201a350a19cca0909e215a44fa86c7126e24f449c8b4711c6248c4a892e306723b84224844d0f7e3b542d2881b1dae08f496884e901b629d20dfc9f5138e0984363881306d213342d292e318f24bcc4b987331ae606fc49c872b0c9e2e5a01ec1f70efe1e044098a5b072a0e5c26685cf25a6143421d92e8801f0e0c01f85c50e06148c05486c70b0219443a1800f2252132c4f789c113b20ca43f9824f12e6280c496885123f6358c33f83c3007a04fc29044cb8996260a266d14525a1132e89487430ca21b1c12793af12e625b4453893910a220c428c8c1b04021aa435589d5137a27fc20e803986d600e2127c1f70d8e0bbc407880b002e0e243bf92d11fe616948c48cd1049e25cc1dd893917da4552007c3830e8600fc0fb85c50e0602a43638bad001e27bc50a8a37275e13c44ba8c7b18361ee21f3d27316a5003e1738bad05661d0c0fb86c7001e27ac4f984f118363174100400f8e8619440ca93af12e625d44b6892d1272085c4188d63001e098409f814710a2146428d881d1032222c43c81770d5a1aac54c8417099607444ff884706de4aaa007c973125a358c09b897518f624e446f87430ca227144de856909e2300c20b844d04761ab40078d1a870717144cb41f78b8e11fc9688edd107900fe2e28457007d037e1c18a5c811b4bd44fe403f8152037c89485c503ee1c0401f89fd14d6297c51989b51482279c4e7850f05b205bc046942f1422246c0cbcb3d12b9023663a8a68807f1c04894803f14ba28ac4d689df1472143c7c18a5b285e0e0a01fc701202a44a436383e70e862a34407880b06d21dfc0cb87430ca21c043638cb10a1e312c7968851109e22c42be9355116625cc4948937099a358c0f48d71065249ac62287f9133a170c01f808d1fcd32c64e089a717f62762625c50f116224dc355911f22e92a364f689bf134a2fec4eb43e78ca227ec60d8f4483ef1714363858107ce29ac52f8a33144629040fb861f183602fa1f3c99101be02a42e286c7196234443a183e713de27b44f583e91836332a1f3c6511896) (q (ReplayFast.packedGroup 6 0x3eca16fc525032e11948838197001e238c054861f0b023df416f880a91c70b8c3f344658a4a11940cb80a9132e1b247be880b0efe08dc86a80db07311496054857d0a07003c3f244cd8e86265a232c1970152003c4f68a2d145628c450086c90ca21d0c191880b0fe61dfc4b9897527aa24b449c8c7b0afa19fc35487b907b60e8e20784e708c9065e054800f099a0b544c4850305ca3d5417582ef168a26448948993130619441d18a151382065c4d343a3a3220e8a281c0a9001e2d1428180a9236e3df2281c9831326264405488e3131626240078f7d10161e7c1cc80ef0c96140c8c8852491c702a44c4800f0ac615f4292c98104ce0e8a22fd25521c10e8e32889871316143c73c88e281bf0b5c4c240a99332037c4078369175a117c26682d505d60bbc80a828d0152446c9b392410b724c443a189c517f626aa054d015132e33444b9889b114e02a46b68db502de25f2146ca2b137e28c455789a481bf266422f828d0a4a0b8c176899301be0a3429282ed05c6117c1d189f30f97510452a43a38ca2117c146852505c60bb459c904505aa003c1d190ff220239343e543a3967216e44c186511672448c9eb9435064625cc4ba897712f21d0c364892d114e248c41782170e9a0e8c99e4b39a4d228b2292c991131e264c328898908be003c2928c3d0f97265c85189868a4b117c4c485b927ae25cc47c828d001e1fac2b1852504ba1f6c46d88ff0a56013c156820b22de1672292c45f131216e49eb89730ca21f2a146c45f051a003c87f91011322264c59e8989131e0b5459c857508de46c44bf85b9130644a432892f118c6265c4b987430d9221447cd852520c12cf64c789911312261432885b9167a27344dc89c119a21d0c36492f112e625dc88f940f20c224b4491912907d60f8c6b182e71aa12cf62dc898304c2222a146c993051a003c22f8c3d1312263c59cc9910b722ce44b99327286e4daa59cc92d132e32444c3428d931e264c1468ad18ca22642146c45f131216e49ad897311f224b456887db165227ec4f789f5137215946b1828d0a552ca6130897e95a316e4445445f901e49548708999101e4954405879f001e1f9458287e705aa0da43bf8b9d15a20b8c176924508be27dc5168a5926ce298451d89e10e7a143c895445fa48a45a44b9896d114e24e499e845f0a1e213c93d89d1133e30ec36689f495a3203c92a880b0f3e003c3f28b050efe2e745689168960b15d401780f501f2443c2d14ad1a48a33bc894839915a203d423885a295a325cc4ba8851128e2b442878a3915c228f2568ca2b15c228ba561d0a30fae32a2546c06b1935246e4ff9063141923fe03282ab055a48fc66f48e38a1e19444258abb07d21b2c100922d0cfe1dfc89e40658086031c03248db84ba1f6c56182aa91174d6c4b987cba31a2142346c65107d2132a22bc4b708ad133600787e688af12bc3ea4197865230ca0bec6d31359003e0078cc3001e32fc0be86f70de2115c0078e6f09d24a64405877f0d8e2aac3fe820b0d42193c4bf89931312260c4c582610a1e00f44c3417d801e05f40cb85cb18221ffc10787cb07ce0d749fe80c91211065e0be800f1016203c11b83690efe1fbc3638581032e1c0437f84570d1a222c89484830732036c07a89090b4a175c5558cd5151a264c568831d03d226446fd8989099a246c8c6865111b628544ec83e920ce13c416b85290e8a32cca0988ff082a228472148db8ca2236c4ea82d71f2623f4a09805511c6237e7a988df0d51246e4ff891b14052b4652a8a3f144228c452e83e9040230fc5f24a8d9bf627244e689bf138e27044de89c51237143c46dc41709e232ca445c00f197e003c40783970dfe202c2ea888b21ce171426e8ad0911708dc422468d832e1bfc380845705de150a2a3c9c9137e271c4e0912d137915163468a62832f05f4007880b101e08dc1b485450a8e222c8948483073203d40cb89090bae335418e900f130626146ba897d0486236c45c814514b1242640587ff0e36167a471c13f11762c1462848df991a24dc2fc8b2707c1236e486824313be051445c4197936627ec5318a5d139a283c0cb94069117003c4058545101e325487384dd0b36175443dc5c515a121e63f18466907b28e44e08a03134e47a451e45c9938e1cd44e545c5988e0ba22e1c9c7133633c44dd45478a8a1c0c007880f10162ed45e78e4f1cc60e2487384dd09ae166c55587fd0412151c3f1801508ce15de9fc8bc28a8f04341dd454582fa003c40786fd05322eec5678cef05e2150e2bf87e885d30024a0585a282fb003c407880b01da2a7487384dd0b3617542908f5102fa0ba49a5848282fb003c0768a9d1016203c87384dd0b3614840be9303090514862ea8aab1ea20834400450d81921672274ce6f0ede3d421f3cc110b960f9c59944cd943202fc51b44cb9e0a14a2243c3e9197110ee2e58c110ffe3d4425593ac85d30ba45c243e795b2166a0becbb505d6393c1a98b85155600fe106916d007e0aa20bbc735132903b69118aab234d02a652c89c9135e4b9c5578bad05b2278201fc04500c9003e4c98999015203b4894800f253200fc23f85c50dee115c37c86c702ee07fc4cb83e7287e05f439b878125190f9e9d2880f101641741b490e70b4a13742d180830707260c14bc329171e223c4bc87f483ff) (ReplayFast.packedGroup 6 0xdf6345837c83130e540c44e8581fa3aea3fec7fd1a711bce3798e8484031b2c1004f038da24a92780c6712601164628885909aef348c6bb4edf84fe454a5e8d21d17a129ce3d093a70cd63f8c5ba880b0c3629ca76bd223190a469a665c7a110161814335860d101a03f4539cb6f0d8a00bc1178731250212ac04341f38d9a07ca232c26708c902fe36a80be91e7458447942fd84ce0bf23c9c667199515c6539853688ab15c422a42518f260942707c50f1c1d07fe35281fe849f0b5c12748338ace20ca056d19301591a0e33b86829dab15e47814c618ad631825ddc56517751a26364940e86fb198c34442178d92085a112c37d0449316e13a8c5a83131eac0c44ecd8cde498a75dc02923cd1ff63fe91b89d6b00848c14e7b8b76408273cc2751e7d39a633293e29cb30df4957431180420c42726c00b241505b632c816c9af3002c6bc4e438b4e449271ec261217538165e88e0486c3159c1b04e2d8f4e4ec270ec60f205936069699080829b09dc0a64d77841e3d22609c66f182535b633491509aa715a48c34d518736312a301c603032d054e33481529a97174429b4d4389363e2a2a9c4df0aa534be1e790029a47083c81e4171903620dc53a8171102d347613085b91ec6318a64ac75b1cd12eee02a85bb11f92e3e2fd8b05820218c20b8c78902e21aaa3c9c7530f2524267b1935a91bf19943ad869b171e1a7243dc31f18a1171652c8a2d14a2298c53081ef14390cb62ad832d0ac115de93d88508a1b15d42ad931d0ab110ee5038a0d03de27fa1f3c5cb087630443ff820f07ce14341ae41ef8e6a419a0d0ce6f0eca07bc3ff86671556082c1038cf5246a1f52054c7d51aa61412051c0a9001e1f9c0d080a3153a0bac17184828147028c64a80a9101e202c051839715de003c3f391b105ce2eb43f281a1160a4ff4873857f09ae11a42bb8e6f0ede32fc3fe8b9f132e193c4c58983101e0da44c4897f0a1e2614a0a897c8aef202c26e859b0bae15da051c0a9001e1f940d08b050fce0b54405880f046e0da43bf85c51cc60e6406d80f5121216942ea85d71556172c9698cd5150e07a418e80a30e422e7c2b19129132e262c4c4898112fe143c7c988fd1326263c4c2899100aa1944364941311be04fc71688ba8b8b02a400781a10fce203c405848321ce2ee45da83a909ba4eb443d88028343203c92a8cef01522eec076880b101e08dc1cc80f5034107be3b78765173d02ee4c28981131225fc18f8991131e262c7c9939510a223d445f8897116636f405d81ef1cf64b220d0d255173a32fc2d181a10baa175c2e2849316ca002c1eb92789a3740a43f04d1195921aba66fc00f0fca337c58240a98152003c3f28d11160b202c6a5880f21da1e9c5824d11801e02a4670c7e519bf202c40792550f3e2c12665c69b1a5e0f6265cccb90da61b3c4d94cb994421b444d14cb393ba24bc4d54cb192ea326e63d924c97ff4d6c4ba8c7b249d146e28d8bfe9883055482641d98d3e0fd481340a9801e076458780a8975312cc34d40a983b2003c45780a888bf322c4be40a988be0764054800f101e202c3f38d5f06d250b416a877f225214942cfca3b147e269c368840c8a4b26242878e5112fa26544cb8f831325117e0ec845f101d07664cc80a90a4a07642cf4b67932a26044c3897d0cb24a9a0ecc00f1efa202c471823703b20b7c1cc47ed9dd626522cfcc410a4a02a40078f7d10161f9c3f282370afa07641cb82e71752167c50589e9141e280450189ff137600bc287841704c21e9487e8a0c8b3f1494054800f0fce31040ec82e70fca15f47be880b046e0e5c5d4880b16ce1dfc3f640c58c9203142cf47ed92fe265c4ca920112f9076600787e50afa3df4405823709060e6433281d90d361a7495087ec9883149462080a899232604625c0df12fd31067be8b9d101649543cf8cef073203d40d045258a4a266261fcfa714e914962928992812b0d842a780e7012930f665682411dad302614d87e097fb229c428865928092fb60aa8af0971f4a8447fd3290fdb3fe4397452593061494054800f0fda23fc4c492c725e222d44ba894727d225fc13089950cb2222a47fc2e304e6432447f931f171d2f169628812971f16742d18f61095217bc8b7877901aa0aac3ef827925821a6a59ec02b27de204c07a92cb0b3a168c7b084a90ef2124c333869a967319644ca4add930a0dac4c047ed8a4a02a400787e7101e202c2418237073203d48ec82d50cca16742d185a50e364d6c34e8973026e226c9d54525901e202c3ce8cef101e02a4405879d0f3e2e741cc80f503420b7e407800f0fce202c3ce8b9d01ea4b2c2ce85a30952124c33387e105361a7a0d0c59d0b4612a424982e927fd02a60548998832f15cc2ad9109042902a60cb80a90ae6140a0cbc1970152003c16f81a114b214944578a391436105c52e86cf1456143c4fa89df04ce43f4a178a5a834302a416f8197001e06844fb89ed221a27bc40585250efe3c8a0d0c99305be003c45780a905be065c0078b3903421fb47be880b070e4adc26b8cd88343441c30f800f132e1d0c7be880b070e1dfc66c84dd0b36169458791290a8e068456e832918122f1259cc0a905be003c292c57d0fda3df48168387256e13e401742df9322260c16f899288cb42144b6883106460dac8fd82f9006a)))) (q (q (ReplayFast.packedGroup 6 0x127c25f84f48343260c05f8019014617c430a8617034215dc39fca9d09d249122bbc0a30be2262c4c48985131e26642a1c5650cba196c32883230b721fd44b9897711f2241449190cb182a0d84724862d0066127c21041a18cb2193c4e089bf138a26ec9fb89cb005e084c2a181a1139d150e2b2865d0fae0c8c2dc87f512e625dc47c890512463054724854b171e00cc7a940bf932602fc4c145138c2a185c7a440bf803202fc4c4426f93423c0c4e940bf8a26028c2bb85f10c2a185c05f897f0a8613a454e827305c642fc29087e126de200c6158b3a817f02fc4e08a37140628fc4ec8a9d09d228f451c8781187a1cd450a8f2706de269a05fc7ef0b0209bc4e289dd14aa2a74274826715b6293c05f8b3514320dbe17687010fcd09be287897f153a13a41b7826f141e26844e98da9141909be2b2850f286a1f3c4f189df133a1b2439a87810aca143c6468c27083625444ab892d10a2248c39f868104de40747f447cf92fa00bc10987ce86df0bb43f386c70e020dbc50789ff1d7a28221b7c5650a1e30fc226836f143e099c87e88b10d4e107448189371c922b3454c45778146185c30a85130be215dc4558a4114ae273c0178a6b0a1e15941ca91cf21362d644da816700d61b442a68907158e2a644798a689157144c2bb898b0146185c30a85f11156236c503802f14aa0e5484d8167116a25cc49c91cf13561b4499c88f3a63e508245ac3231db2220c45a8743263e490246dc2e30a1e16e42b2802f072a2d64035854d12062c9c5a388b118ca236a136c5650b72143c441897312ee23e448288511246432c60a8ec304de09b480e8dd09157143c4e289bb005e4bc42dc856504261fd4484897312ee09bc13689051246152c415cb8f1ea515de2bb89988f9f1b44121892f05b622a445588a710562b1c43488c316221dd64798bf10ee915de4c589810a1e099c427898f130a25b471b45138a2603b44bf45138146185c30a85f10a260a7c7a48bfd0aee0a7c70086f1141228e44d689df254e286a2bbc0a30dfa1f9c16a89990c2a185c7a4829f12f6477c1cc82290aee1ccc3e74f49805e3cfe1ca91f697fb2ff479f8f45a1ae290279fc98f0b723cfc3c8880d073208a41178e950e663feca1d8a149e7f19dc8b48973114e50148318d4c97fb1bf43f382d517fa1e44406839904521f3c39989990aef3b644b98577114e143c99e4ed9a10a48dc3f845778aee25ca5fecbfd1482295c50889e704ce3b625fec67722d225cc453933d0a1e49ec5fe4513938a144c01789cf23ee16e4677912912113cee11a880c9e4f1b249438cf09e47415439f847a9db30dac87a4af985de3d9a00cc0a30c0a006205dc7010fc9006605180bb1326185430b8af90031311e5dc8e6324892be632c802f070e20343d389948a4b2ed401740198c2e185400c802f0cb219443278991132a06863ad87a72502203200cc1a11312185c30a85f1130616046e5802f1332084c4c5898f0cba196c32889970b723b6476089850202040c00c8daa8343185c30a86590ca2193c0d0451b8fa62be43e741a1805e26544c881a123ed02ee4c980a30176260c71786150c2e149428d4bb5870e43a2292c6170c2a14947278da5005e23b65da8e6317720e1c406822b076e2ccc69184ab0b42311c7ff45259e46262a28dc9ed005e09841c3880d0efe08ac3d3851b17722ed47278a2b0e6604341dc83b705aa0bbc18e88ed1349146e5178261145228945188a33065231a4a1887371fa64b640e6897312ea24b442889470a36362c4668f2f195628ac37b8d5f0a4a1f9a791c98f1332143c68e4e2f8c2a185c6e3c02f1b7b0e1c8fb40bb8176260a61ec78103dd18ce4ea890d134511361b08905123e241c4708c7b082e13c463085a50b6e1ffc22686330e6630f46014c3f94ba28841f48361117a371c481436f93be3af44ea40bb8146185c30a80bb131217c44c58985187e36f42a189970a1e09844c7802f12fa38bc73d82130da2090c3c09395282a253444b836f0f7e3ed46d54dbd84c20a1c7d0857f0dee1f9c16a898f15ba43d44c04c3f9316261461f85431322143c6de4e2f805e43c44ca4c3f9b96265c61f82d7130130fe4c886c90a1e263c0178add1302084c7918c8d0a961e1c481890b12562c9c4568e2f187d3c8e364850f04c2107420d8c6f114a229c4958b27118638bc9a2405985ae3144148813f00b13c163c08a2e8a870b9c2a18ee98e02415a05dc0bb1305371e4958dc70cfd36f64459395112d0a5633281a18ea64a0205dc295017606844cc40bb81460a5405d8988917f285418f9424817717c44cc8985131602ec2bf87e50dfe264444588bf112e24041b040bb8dfa110428780bb132222fe2878dcb0f5e222c44b889f120220b4491854b083a22fc4c78dbd1dd122fe14387ff21221ccc7ed93c0911725744be40bb8fce0b542c09059131e372c1308287272a22fc7238add0175068637881a10fc921ce28a92ea8f7b12c42844295930609843f7828713120a542878d1d131d1a9e28c841b18510a5699b888a812b1f0435387bc80333b844b9890511f20064287852b0a2a14a440b88cd07de105c04a414b906e20ec40b887300a60a4414a82dd02953aee02a85bb0a5538be6de8e0f103638bc02a852a9c1f1d1c0a38afc91df1b34477468b8aca383a056c0070159) (q (ReplayFast.packedGroup 6 0x28ca6b9c02513fd236e4748a64919f13a46ab483984ea36cc0538d9318b60a8c026463580ca316a2dece750fcd11ee13a8b9481d319943ad90ab0d42027434e40018002262a072c6cf1f6d00064c9898f0032000423d862901ca1f3c6ab8a0f0f022832072c019000211ec314898913322e6400c877f0cee1e0407280e9139625ec55a880a81d31e1c3c485b90aca1dfc199825f05ae2eec07488f9114e24142b28fa72196097c19985b905ae23f40298bbb108e233c2de85f110260da480f817307c21d2c8a08fc11fd516f62dc856518c23b0c1f784a30b7903a619987891186247c4b98feb0f661ec43a58749073e18b440d80e881cb1e0400c877f01ca272c4db866511b503962dc85650a1e18d447c85150c6a24143c387890efe03942a685f123822602072c33310ba04045c780e5123a249c5a3882f20fa3faa31ac7870f12247c4b98b8f1fd61ec43a587490c6a040c41c48db84f60e3c75488da987f2a945ca447b9312000400c847b12e630fc5038629142216e46ab8a0d0f9e31ac5074d578e2a350e5698cab8c2a43aa38ac97b1f9e1c5261fcc3f131d322e7a081e498cb0bc43f34c5d8de2380261fcc3f12fd311e2788c46987f2624000847b12e630fc00c4c47a0121efa61fc62913320ccc2dc87f488f711ec4c2462188364ac223dc97f00320004314899908f600044c48621131d255e399873712ae294a310c01911f2159486583db0c421b1c368897d0c5224142878c3f130209ec1c782e719460b3403590291c9217c48f94c3f8666226c12f8c51026e1a7c61ec64f10a118862b288f90b72145428790cb1d760ccc33b8c3d0c4224e461f889b12fa05a440b8421106e2e5c3ec8fb4987f106c1e286a8987b0f6c2b288f90a2a006428786f9127230f44c082e72186328c0b38eaa987b24e448288a711363e9c62881370d3e193c35486ab1622106c5624b998f9e265a59dc6170726203a2dec4ef0b7a18b462b8fea92af19944bd8d5712ad1c56052802e8c5339bc3b78aa68c431d2427785bd0f7234347f545bb95a616de0178617101d11ee42a8996889b3cdc622400180022642012c78109e2424c3678c5c800325fc012801915e64e7439988550b0226144c7898b131249141798b3b1186247c4a28951132e264c22685b7187a1b2444484eb09de143c2b286290c4216942dd8803063a2e643c087bb191a090420d801b107e23ac446847b0e2a04643558937125608f40e7800125d52e664d882dd1e71222665687b90f0226c22dbc6c9187a1694401831d1112287c2db8781116f08f43dd444d8d9215945cc844c8b6f16ec2db850f0aca1b2450f87810f761ee412084eb0c4222da444c6c90e023ba43f382d5189e090411e89812152222261ec565171e30f2444c6c9132a1e0444487b8987b1b244ca87810f761ee4120823d11112e662f88c1b22612cee922892d11f2226c4cb89930aca143c75d8cab0d920fa43408b3b0b4a149c401831d130e31144be87010fce0b5414882651fcd2cee28a8fe695e71ffc91e8800804b215400c8025138226fc4e289bb138e273c53e89c9139a1b242dc856513964bfc80b8e8d018500960128998916f323441f801b08362234475847b0e2a073c08c80010d562e64975488989d61e0436486510aca143c53a8dab111222dc02a8e7b1d762fa46a188f50e2a2c0c08c8a9892af00bc1c980a4804b215400c85811312255c51c8a09149e490452e850f0aca0ccc53e8d7314b63fac6538973004a23a253ecb3514f9009652e8a5b20fe25d44bb8c7b128e248c5c7802494fb2b4c052802f12f72cec14180a71f5900964828a59248a25ec42880250bf2098c579495790aa26244c989970e86255c4b98a7c97fb00a430b848f1b39255e4c7898b0b7223e4496850f0aca3aec28a8956814b00a430b80a523e634c4006848f891e054259dc7a703be38b4338848f0e612cd630a8fcf091a1e9454285a31ec204bc187872c95e7152c7458f5292f7297452d8d7317ee2bcc6c549578e861b2497548f384f60b3487b82d291b72a8446d48ed85ae229c4828fa7203e0af4998854a91b735fc00648b5a7420a3a455c25f2239215600c87cf9a06495489c8d032506203a39fc2eb163209cc8ee82cb0c7a3f5c017423f8ca208fa2bbc6f91e7913d62dc8b27168e421c86544bf82b631040d0c1bd0372089c0c940bf8e6a1e0455d8947042e39b479140198032028c05f81a1188e12fc17584f514a228b49958c4714ca185430b87e7005e1b1c6de838714c620343bf87a714c2491439b8e1118f113d600c80bf034212fc3288b6905d61f9c7398990897f068405189c90cb2272c30a86170a490d46874802e8343068405186150c2e0d42222c93719150d46175802f070e203411583b906a20eca11fc2672329068605189c11c5e27344df89c50a1e185430b90e1005e203486d87a7139603b40d08e4f021a23b20d0c9bf139e213c2dc896d18d503b612e9135225102fe0518019017e1f5c0d08a2d147627240768a63139217c430a8617005e084c39f8a510aca282c9958a6526e625cc4bb88f9120a248c60a8e49203a2e3c316803309d62152076ca3b145a29442b28a0b13ee028c2f887af01da4cac53288830c2a185c7a4942712e625dc4bc829f13c223e44828923105e26bc1b58c150a9618b416d823f088a) (ReplayFast.packedGroup 6 0x16942ce45ef84be0b5c06045cb98a22602052c5cb18222bcc868834d154e12c456c86490c0e042a000c0010c2602942ba92e52212156a2e2c9e713a627944ce9311119e1fea05fd27f0c6a2972052c0010c26028c7b580a5277a3382052c0bf0002184c0518aad0b8a2cd45aa938b014a184c03d8b1f09c2202a2e2c0010c26028c55680a516aa1e3405f802f072225ec68f927f248a246c3bf82310b8a401c88385ef09523c7420783d50d521f8449b893904ea2d1c4a88dd11c2a48c46598a32814b00ac5608393014a4fba5aac0010c26028c59ec38f101d246e48d8a2a955b184c40581ad101e2cec1c790e715de137478e40bf8002184c0518629218a34543c68f61167a2ff45568b55017d2ab60008613014618a43c68f6117fa1de40f28aad205238dc6ae907696ab2e547e7830d16a92ff63148613072225ec8f9877920522ab259ec0010c26028c68a86290df22cf45fe93a709ba138478e4bfd8c2600bc1c8880e967b43140158bfd1679345686286290c260e3c65191f31b65334666893268703199c649424d849a0e0468a4aada18a1f8413a815f0d3a4a645564779896e1de2659ca5f14d6288c32890668ffb1ff48684c8793e632cc50343d78012002c1eb8c869e471f543e6822b04a538de3348e372051349e006807b1a4d3c7678e85a29d4b0a047524ed98b723af64c3899520c62642755c9870ad626226fbc5751bed12b6236846b095a1422747d40913f53a3637c82ed097d39ce5278a5514322fac5294e6387ae168272cc2e71ecd32e665c8a63135e1b6c50e4e3780024f1c3c64e2f93fe41a45064dd1940e295452b8a5320fe27126d9c6670019349606a806897e70b9c68b4bb98b46449c2ce45c5a48a17125ccc46b07a2438a56dc7030fc92a7613d838b21f529f653189af12af1cd467848db85ae0b6c4cd443b941e10ec50445c98b92273242ac2d717e521364ef89e30e6a2792415c25f12fd1d3e63d88a88bab15d405d44e9845606ea137c20f06cd06b69ce8af2829b31fc4c240018002262a060cec70fe9000642a800080331bfc5a6400180020064060884d067a0bac1bf87e71cb20ecc0d691c881830304000801909d20dfc40793a5101a185486d87ad029a08ac2de8989131e49fc922826f139229942ea89e084df1d3c4cb82ef1332394413789948e9f0dfc69245d584be447a2dec37f068643442ea85279a761ff2274c0c1000200647318a7c8183000406082a785d616f2060c0190f9e03020dace510fcd03064c48993131e00045dc80c100320dfc40785f1101a1dfc4cc93a50c2a436c0a68d5f0cee26540da899704df19642dc873718d6447c4b9825f12723c0c4cd41b58cb216e42b2850f136e27944ce927720d2329c368911f18f23234131826509de106c210414d85ca430a060c0011772355c00c40bf97fa00ba000c98b10aa0a9c27492450032000413a858112ae49fc0a680bf145a28045158a31145e28cc4d286c90f023c9c67889d7129e0e3c06040bf829a13a415380190002255c3a780bf24fe491452e8a63141e2954535911b14ce27944d98565195e1b340b7897312ee447c49c892304d609a40b6882b0d5902fe3a7850f029a13a415380190002255c93f92450b02372c0da80bf14a2282c52c89e114ca4d3419a833707d60f8c41b911f04d609a440b40bfa48a149c54e88e90a1e1b2446d89950f0231ac6538c7912e625d44bb83e309d624e405f8923171e09ba474ca1114d2279c4da87811e4d236e2dc88db13cd149e52789df135a297c52d8f030b723a3a0dac99324fe18d40da92450d924e0c29383e3153a1b2428789990ff625cc4ba8977120a24e44918b11132a09bc5c780be8c6b296450489ad14be296c368915e836b49140da863511d22a765038adb13ba3c9c4d548e98a1e159471788db0a5623d447c8b0312e61fec5348f031369236e9b685b90f02284479389b48e9f053400c800105c6430c3a7800100320e3c5ac82e321860534153827512c606340208fca8c6b236c52841b5949e23a452f414d8002262431a81b5029905e61c781788c6b000417684e9003209d40da863492372a7452e41b5931e006400084e9054e255c93f831d13224d8413a8b9913260bb448d8701036a36763c08994836b1b244cc87fb12e625d4496893918f6358c84e81b50f75246e364912d0aca38dc48d8a1f21321e0448e8b8f0185326e135881c981b3f8418d4a9d94b2293c52f8a1b20d2296a4abc275069220044018ce31556148410190772105233e6868cf090731b2436a8a1c8c6b494c15581570c6913a600c87cf000200641538a9d14f90a9e00c87cf0032000427488cf1ba239cc3338669054e36cc37b8dfb1b3a40a441c8275241e0aa4027831d181a266464d895714a9326e2dc8c15193623ea6d9c6690cce006400084e9205239d46d98839907200847b0906b157a136c2494db38cd2199c00c8275055241443f583450afe36cc1ff8d8f0d4612c48214e7585da345a153ce730cd2374400c8001119e40a40ae801904ea029c6d98c5b0c2e0a9c9fd4e7380324dc40004e4f9c6e2992716c01f1c5930364c788db181a38de5358a23004a29a2717c8e913cd38b600e87789ba3006400088cf04ea0b8c1c790c316b23744333866920524aec05383111f2e0c6a6e8cca3003136765168a312862))) (q (ReplayFast.packedGroup 6 0x6cc0948157001a079c8c48e628aa3184c4c18999009a07fc9d783bd12e625d42d2893918f6327491d82d723f638f4041804f24350ce683d801520521dcc19c857b095a02742338f850a6d0ce628583388a4b17449cf88031e96406c29e433999721f7c3278297133240a4829831306361dcc0128991063a413c2cc84b907b62ff20acc80f0c2617c40268b87198605643f08c771d5201140258339243616941de84898af602ea1decbff13310ce666182f1260a1fa43f3808d0af61c0c4c18297132e4a649f8853d0cb216949ac41599986203c3098c2b0182005c19c8bf30df2345c0db8e8d1306266416a869102b2462429e804f03fe0ef44cb41ff83fe27221ded43d1c790ce661580c10fbe193c0268cc3101e184c2f88cb9052e0acc8bd909b059601ac0208fcb0772158c19c8a6514d2288c2a88a40867332e41de92f106710ef65318a2114ce154451f43b98fca4a6429d4339997225fc19c83b9135e282c9008a608773265439b85511432343c5448ded1f8a268a14bc98313320d949f8873707060c8c14b43839416281c6b98a0286cb0ef4531429793264fc465c87cb07fa25445fb863313fd0136026829705d318545b94297809a40ac124cfe9005d01362de84891b8e013430a8f6b175a203c4058cdf001e0da43d284dd161e1f9454285a30af616940418999225209244fb829713910926894838303fd013629282e90fbe16f42448dc71fd200bc1c38bb50492203c406918f185617c4309877f21b608ac5c380c1226a0132060c6f7162501360408009197226644c180c1161e1f944cb8365009a34641db83b9063a29845288a1d0e6e13c468743b9932e32e40ff83290772275450f91bd251d0ee6a1e87f31a1e25cc278893925a90d969398ff50a6204342d083b706ca124a060c98313324a64560804f1fea017c08680ed07720edc16a87e3063a14dc2d29359018207fa292cfe9152618547b5852495272a4c17485bd0912371c7f4900d005e0e1c124880f101a0054309877f045641ec655800d0cd231b42bd84ad21422b02636c70318d932ae1748fe91b8e2a4c806802f070e203c309907b101a08ac3bf8489049216f43338ffb1ffe31b658780248b7b16f471a4a9395260ba2244c5c70af218147be8f891de10ba67f487e105d2001c1408489005e1854292c80b09ba4442244cfe905d212243f082811986049c13b827d000e371c1c38f7d101e203412486130efe08ac2928ac10fca15ec012869d0d3e38b47e6852f26bd14967fa806289132ed4655802e85d31f847f484890096149463686151ebe202c2e782e898db3fa424487e1009614941418cc3008a3aa463b80091b8e00bc5dc83870c26181440682490efe08ac56087e50af6009470d852f24412b06560929916a71dcc04e4ac18a7a14ec7f98c6c8a4b2ed4017861516a512267f485250c2a00342448f6b222114967f4900d0a4a2b02806cfe9175a0e141728613101a35f49a34ac19fd240341778ef1005e092617783871582092440783b9019e3692806c7e11b8e3fa40178387001a3df4407880d0c261dfc1158ffb087a3ffc58782850b7a00941fd8e1a804b26644cb8cb9248a264493f900d135626bc4d889a3004a269a806d00d03fe40546228eef247540368068a1ca02b30ec0ff893712563112806ca6114a22724801c4f11df63bbc3dc4fff8e0637a494c85950a7a14dc7fa87e323e93fee1f9857b16d247c26e3cfe924aa371a6e6c38505ca37327f4c61720591e8e3d190329faf10dc64f440595e2386c0af802108093f4e0c082e721be33ca7e5c9e913f6267c4fc89fd240226e25f1cbe312c53e5e59d8f969f6f002c01784370f56367a7d9c73517d63eb67778cac9f2f3e5c30a8001005e3e7e1c891a083df194c0f74f9780023e2c7c9cb73005d3e2e1c8914c9f0b12bc28444318f5210c435e4f6d96e62b4a5ccc663085a15d400a8b989ecf1cd47b64f3780523cda7b1d0ad06313d56481854a9e93137c27186bc9e731fd43a192749e6f2a94645cc8b06353c7611582270d7d029e053800c9c7f0b143f3483d907a28fa607ce3f039d2af61998984814f029c6078abc9ab7007c6ad41d783ae0c62607d3cb181d3af664f8b6f15de1afa71bc28124a137e64e3825f13bd36ce9bf89949abb1bb40bf86c08877282450686530875347e4eb89dd13aa278c4ef865320cd327e36090db0d79173621b8ae7001903162bf8b16814b137426c86bc81471afc27086c08003000430280a31efa0e4c7b580a50afa2b4c27c86430c96173408540a58002181405187cf0002181405180a51a3e3df47b5860301892cd64a88973184e31ac4d847fba4fe49143fd8c9f017d0316302880b0efe0e4c56987a509ba135c93f80c5166a16944c48ebd132535666a889809a3f000430280a31efa202c56984dd1a37168c053830d1a35345620b8f94953b0b9c54e4ce18cb21c4a659c6d1184d170e2e189cc889b299452f8a6b1422273c22689b4976338b41374b8785062e1a0becbb102fa286a608c25f007905f60be8a5897fb20a44ca4b5585e21fa231dc63b0fc92cd65208a3314ca297c8988a22813f00a4016823121b60c6c18981b7013e3562579c00b1c352b061779320955b37e44c94a9f912e314248dc635153e1a6a467cfe105a51e367f082cc8c6b1a7c106869a8c0f) (q (ReplayFast.packedGroup 6 0x343a094c35f036608ec108813703fe4b8c9938743025107fe8948973113618cc4bf41b3836623044628b4718f64f4c971932727464dd43a19107180506ce7d5897e821f009430a861706a21814026808d0c2e043c66181e706be122400b802510120e640d9822f045219943f089670e561cc42de8f590b32011406c41b3998602342448999009a26140128809009a185c1cc82971b2602349628b6f045e08a400b81ff03ce02fc16f83650366075626689908367005c0f39129011a00941c187e703661b1c09b8165041a075404e864f0a7a013c4c88681126622844bf8d5905250e0e00b81e7011a009416a87e3036e05941068021152a101c29e804f04a209621b2c59712ce14c43ef867125dd0b7e66187e912c20b543968733013e14dc29d85a5009e266416f89e91c7a26ea16fc12904a344a44b9889b20e625fa0ffc67326321f844b3809f237e049c805853683cf0a5c046802506de0bb460b87e91a2e003c30a8617087a079c1a8408d804a023487881ff101e3f3c89c41ffa1e20e5c0ff8845101507fe1cb8ab2811b009404681ad1aad023604685790c0a140a046c02504a201340ff8c65001e02fc0128809011a15ec5aa408d99864c1404682f10fce1c0c94c8e690a7a3e340278733130a35d471e898283ff0a5c0128251002a07fa14bce230c264f6c4054251901e20347e78617255907fe0128d83198602fc02692c503fe15ec3f2800f0c2e20241cc822f04a214dc29c8971257109468c485cf0b2a259c284872d0fbe41ec2338d23041a2e4a0ffc04d258a00946c1843d03fe19944aa92f683ff02fc012804d0e061f940f3880b1b021e9c9878399222641d481280f50a623c020f3cd83009a185c4048399045e079c0ff824b9dba027c39641ff92964b5c00641e7a31216544b385310e5a1f7c10693ec817f009492a8b630f222e7430b8605017e1bfc28d824b005d02fe3e78025173a144c0128b9d0c0a185c5b182510f22203416f92552722013405f822f04523a543998d49013e20944c28993132207fc32881e683ff264c4c881ff04b342144c141ff92e624b44be8c4512fd04a69d78feb1371027e76e868f0e6100960268025005600b430a9255101e202c9e7836915de1dfc26b84dd0c22166c2d185a52312171c14b838f1a360c34181830f24fe1dcc3f0812904b23a7c04f857b070607fc52b8e4f148107fe0ff83331ab23fac4b9897512f2226c63d882f24760e7c628823b22950966176937c82534f3c3b98259042204dc0948675002a0d942bd8d7a86cb0d941dc8a6486cb49fc1c1924506ca29ac4748a5e86cb32e4922836507790e0e507838314190ee69228a63143a328452c436586ca2e5c1dc8937149e48c452943bd992e28e4a0e8a3c87732a244cb43659442275450d8f2713450a5e0128615279e013492a880b09ba166c2e385a301061694015802d101e2bbc308877f06d2120c00788e30fca1f9c2bd82e719723f2c14b8a6b142226d45118a5725f20ce649a8fb8852f07fc784926a804b009414b87ad2272202a14bc29705bf4ef47114297804a0a5c6ed8513101d0a5e01285bb004a013405f8297053e16dc151c399101203d42d183d717710a5e0268025017e0a5c37887e705e216dc1cc880905bd0a5e0268025017e1dfc9c88b63248a05f40f3802f0c2e203c96590750b4a0a5c17f40bf9016203430b8398804b013405f802516c6340c79f879f274e47dc114851b0dfe26144c9898b16ce260a14bc97307fa264a0f3cf4514c9055e97389f6817f171c23f8605250900960148025101620349d38b6f04520e541c8804d03ce1f8405f857b0fca1fa404f8701053a0bc205fc0bf009a330c4cc815713060d9419c41e787220e5411480bf19860134814877303ce15ec3f287e9013e1c042b882f105460a947d4918883cf193c02689991306079c14b40bf9986013405f87e118ee0114025809f243615ec2d283bc817f193c61580c11332260c05f8297852e0d961b293f102b31e044c940bf802e1be468b8e8d036e0b540ff8137160e227444d8c7b12e649346e8409f8fca3b3c29d83b916a50096118822b0052436c11b877f02b2149404f87e1004a15ec06087e50fd21dcc04e91f1053a14ea012c09f0fc20134014877f046e436c115823102b2149440786131afa10f4012827b24de2d64168800d06be0b541738cb91f96154493f8773089a058c9d781ff25e208444b98e3d017e4624496804f0d061a461ed853c8aa30fec70d87e323e1009600b87e104ba14944078613009a2664012815704ea0a040ff800d0aa21dcc4c88691013a47c41ec87e30b3206cc8c283168d23149493f9245002e1f9c0db82d5026e05948c2801d062e018c2cb853d07b61a1449489331606228464e863386660a3a2a8c6f907f618d43c941578a4a005c2de927f0ee615441768c17036602740ab82a1247116f637c8e8d237e0a12012c33904ea0a04012800d1bd20fec2cc85950a7a406c18b4339997226644c1829706ca4fc439b83830cb247544d7409f80521dfc11b90db045608c40ac8525101e184c02687df20260ce424480290efe08dc86d822b0462056429290290ee6013440786130fbe404c19c80170a16079c82983130636166404f8c172726413a04fc22b046e027c80d809d0a79079e814801724fe1f7c014855105da) (ReplayFast.packedGroup 6 0xc7c7b3417f86d6143c0bf864f0ca61afc4e3928902ce0c7c12742ff93be26dc026899c82ff0dac46d8c290fba103c4568ba10d8501462f88ee90f5605fc02891290c9e0bfc20791bb1315066e08a8483033627045018a3913de394c45f419b8a1e44a40cd89bd143631d44d1419b8a1e18c489485ef0c52194c4e38a4f135a4a244ef831f222e13c41b58f7112b222e4462870b0e1e31ec0cd4631a25226ec4d08c75141118a6894850f0bde18444e389ad13be0daca0a46118a1e1cd443a45ef93e627d44cf85d389e23eca2e7c00f1311173600780010c2e185436f86631d7a46822e3c2e304e6471208ac6ed022916f612e825f05a627822ddc31d18a10bfe37782fe8b6f31f451841ff900607fc3ff45a1944a28c45098f6f14590d865288a2914320d8451b45999ce628a22cac1812315136626c85a28ae307947984183872a060c13e82d28aa71d0c4e64551936a1d0c4d945319a464602292ca5f16f62992022c0450019136626c83d31771140e9f780f51025074e1c881d289d31c4456f9290899b1cdc4ba89471b15124e33187e0891f29ac4e6832913f511fe4c98981254a25f2218c4b9209d0f5e250849d0c590e76534865314bd0dd621383d886bf30ec4d942c7946e0804527429b8cb61a9a142c2d302ce2de2141cee11f824502128ca61147a287c1ba89b083ff338c77f4163a8221ee20a8c663014a333c34d8e2d123504a693f8b47128604a49488b3715c24eda094ca6b14d2415452f41158f5605fc35f835f0d85029e331809f87f643149c340638cda10c2025c32f1045003e025857b1bbe003a026c95d16423bea025c00f0096184c57b91af086a10cc02680631562484c0248cbd058e01ea031c39d09262ee400f910a809b003c30991af086610d471b8063014d012e007804d07ae012c33587a100c604a430a8617022a00bc8578ad51bd6027c39541298f4219ac90985251b0210dc7f786bd1d9a08cc7cc41158096018c0078ab10f4219ac30a861712ce3edc29e9315008a3a8a031c00f15623a944bd82830252003455a848e80970f5c007804d02c6045433186df0fc2018c0a883fb03fe14945dc90af1fae012c36080290b9a42d20ffc6150c2e3f5a0a8c6350d3e462414d81270a7a01141424063801e198c3f086df1c6e18a49b88283001a0fec31a869f0d36386c8c481a30a7a1ba47168062822b0f5c007804d02a209440a8811502c60f5c007853108fe07fc9878009001619b43f08d7905da0a1223fc1150a62054476e83d7001e013430a8617215e1334859802f0f5613a20a8c00f08fe2db408a8edd001e14c42818f8b261e19b421881508a070454298800f1c6e3b7430a8617215e133483585028a6302747a587728a07472c64f44cd8b9e174482f8773013a327a23fc00f022a3b740b187e30a5e0ba459d906b215e3c6c64f411587ae003c02684cd022a0946372879709d21f9208ac1150a7613340b183d7001e0134128852500be47c474f80091771017e14e805f0fc249448e54251822a14dc2d28d4b099a11fc1eb800f009a17c4281825085ff05fc3614251932e49fc5d98250822b133423f816307ae003c02687e305d2330c93f899709d21dfc3d582ff0b4a00bc30b811489d30ba4405880d0c2e0e6411984e91d790bfe17f89988a27040c1d045038dda1f920b1c00f02c6140c33186df1d720fec3f0852f2442012c006812d014642bc360450382c6003c5fc85030fce330c5a9450382c6003c3f4852f1c6e140c96d4163801e422c007848d02c50bfe17f897518f6263c4c384f10f721b544c84163801e2fe40b184cd022a13340078bf902c6144c5d9804d1de216942e8927f132e2614407880b01ea1dfc2d184710a6226d45348a5f184e504482a453197660bfc4ba8c7b128e309c70a8ae11359144e026800f07ae144c292c7a91789144e01783b98f56202a1afc66d086d058e026800f091a17c42668ef107ae2ecc0b18d4b0a6e49fc2d2899704a3266417f825112ee281c501819113fd094617f898f12ea25dc4bc8c7b124620bc1dc82431806275485c89ea82c7003c30a8617091a3edc2f884cd1de2058c41289651b122ad4006939f001e19b43d582130ac6013493f91a104661b141e985a10b4a46240f48251141e281c5018a111ed227fa128c99713320bfc4c78977124618c43168101020636aa0b1c00f0c2a185c7db83d7009a058c0178cc323420d7c3b993f5231214f40278985132e49fc6ba8999132a09449d7907f137113362668503801e3e7c55a44e98d8619b42a944cd801e3e2c17485ba891b1bb43f341e784be0ccc0f343d7801e0f5c30b8615005e120e1ca91a0889b09f492843fd8302095a1ebc00f05d24f7c40543bd8ca62f7a1dcc9ab134e30dc4d143839e8e12b21b2c39510250d467548d671c350b7e16e897c852f0ccc2f741ff879a4c3a0f3cec71fd506ce49a8cb2835b24b46b141298c2a1e9424689150b4619c4954410f8cca2e9a05fc00900160a146bf408d805e436c27440258af62d7a007c025011a043c05f90f105ce1f9c55a800e821f00940d687151a86009205fc08d091202fc012804d1986079c087880f1016003c1b4877f0f4e1f943f383990af20b5407a85a30b3a4a4c4cc871b0e4a1c842d285d30a5e246c0948a0b141e27a450389ff14121b2497884f10e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e418a407b8a7214ec259840700120f346d8807b01f61562474c55d0ab203ec474494b91e20cea49ac5a5207d075e14081d6923715bc48d49158ade122471187e90df21bb417682e7117e245448dcf1715ed24562b788e911e300ac07d8b8b235d23a619d807b0a7200242f18406917f14ec8f88041001222d657b93530ab921f63a2909490ef048c6f747cf828a1b5c3a18f348f9728ac52285a7149d1e8e69f8a4d14ae169c51947799d56263a3b7c8010ffe0d2c64247219eea197c3a846e19e4a098c3a886878cc222c230ec3e912562c9c34394290a59184e07d85ee8c0f109c1fa84688c0b008c5a88d0a8c071f7c1ec4423884a108c2f7c00f0c39175e25b85e88b47143c2d1852a8a1f14442878a348b4734fc2d38a4c8b3b198c370869a89d31ffc258864c89b3135c271864a87cf0b6c0b7887d18750ee61a9880085d320043ff82a38bbe3d420cbc609032d092619982431f5e0e7a098c00f0e6204c46cc9159005a00a48d140498ab2157430c861b0092003401787a71ad504a63328f590d4205740aa8f2922b9014643b88f0801f092402886051016003c00082e927be04a2124c0510c0a003c00082e907720922094c051001e3e5c3028001199604a47be83b91eba202c1748bb909b2002c33686c10316305c151412980a23df40078f970c0a00041dc8f5d0c2613a4405877f19960f9c64786030d8e1bb436f86eb24fe06fc0948a6724be279452e859d144104a6007805100023e5c3028f7d07723d74309812909d116763298e968253003c028800119963e5c30283e7191e202c3bf86c70dda1b7c0df927f0dd6168c2ce84710b4a04a49ab894f12e625d43dd892d128e4a242fd905523aa26c20dfc1bf146113a6028860510161dfc0078001191e3e5c66583e713da27e44fd87370bde181c0078f9700a2181440589f51bb20004647877f13da332c4fc89fb0e6e17bc4f492310b46253c23885d709d2305c199828c8bdf27ec36386ed0dbe1baca068eef0bdd184e0288605001e3e5c1f389988c0f05442d1459b82ba1a721b2c7a706c914863718f3c82970c7c722814a851b4bc44dc40998ac6377c6fd405180a2003c0008ca50131058e14689ec813301440078001191e181c309802f001e000429081630dbe054433180510b36168c7b0877901322ea40114607801e0ba4000416380a21f3c0b18721101d175e3d189f482c7003c00081630dd614843e78051101e202c3cb80f500564b2c8808bb909b211a433690410d8206a43f341638f9e014440780f50c0e003c7cb87cf00a2203c07a85210b4611c4000880b0f2e49fc1cb877f0f961dbc6fd85d704ce058a43ac6ed182d21ae121897c837f06fc5194845a5fa420a412c3d3086d1f2e68f89e48edf28cc5188a2b0b6e284c36a8c788baf496c4fd89f513fa32a44f54521801e0004028880b101e1e843e780f50bae1c8429045d78dbe198c737876f0b3a348c5cf452180a2203c3e780f5072e3fa43e5800f0002202c3d0877f16e6323c7cb8613197e4b2c1518bb90b46169455585d70a42002423884a506b2420c400825d0e66058c1b7904082c7058c4128991108a2654329871110a22512422c7d70a1e497c8338a14904b37ec51b8a53149e185428786530995058e5178a31145616dc50986d502c641523e7c00f000201445b98613005d1f2e007800100a2202c3d0880f15da03d426c47a399e2267a3c9c8690a9d1336266906e86730ce461d46dd8cc61b7435e4739990e2942390c0f901ea136458f4715964e226445a85288d071e24341470f8256062a385c64f116118d634d86350ef11bbe33789628d4f2b3c6ed45f9883a17e2347c2410e761eea24fc7bb0f72127c804468382ea4272319c1811bc517e62fc8eb689cb13944ef45fb8bf6283230bc66f02f6028a30aca2914f2293a309c051001e0ee4000461193e627741b58a068bf727fc5f58a088bdf27ac5f589f48ba72d1c4418a0d219e274a2e7c5fb1f0d173639c8c4685ff129490241fb8ca630a208ac6df0cc6327a028cab5001e014400081151fc5066e19190b082ff19ac37687a2822b003c000866b0f4e185c30a8613046608bc75e8fef0e621bac7ce4051801e0144815800080a3185400780510f3e00048fb86e5046608a45b686c30a36114c5e040b98a8609b2028c9970b9a02e4028897d0dae2642028c00f1f2e173405c86130c2a000402886c7182d01464ca81151312260c36385f100a2372c3d5817e80a3372c0284115822a2eca05cc5cd132e265400786131b96003c00086130c2a3e5c2e7819b0b8e17c417f85d31306262c4c289911aea1eac10989810e6a194c287836b04ce18a4425897d131e230c4a881fb04862fc405c85ee8ba7003c00086eb182d0bfe2e387ab0426045417f8611146e280c51c8a150ba6269a318ceef18051846287861113fe28244e983e90ca61cd494a46118c22293c50d89ad2512277c16d836b04ce18a4461891f12a242e461b8c031f7241e452f46298a1e229c482885105763adc327886a8c231cd430889d513ba26745f584f11f59184639a86530a1e099c30887dd10a2212c50c89a3105e247c4a881fb04860b6c5f8901d0bdf36ac65642ff93d217bc4f5419b9b961eac2f8819b0dd6260c028817f890644a40bf8a030a1e18c20bfc2ff06d605fc4e08a39134e) (ReplayFast.packedGroup 6 0x2e7c4c886c917862c9c439852b0e6631cc38a4bc3914a240c9898c6e90e724ac5938872956f196487a46179f2e179c3f382d5132e262c092897f0b4a143c4c98dcb101e2034271877f0bde036c9f78b9f13221b243288c8d083a106c30b831d156e3de230bc25f11fa014c38a8937158a42720bfc2b31f2e1bb424687e519ee15fc0bf8617101a203c3d485ef01ee38dc2f38f370cda109c3608dc9035217a455385090c0e2eae67188008c2f0e4c1c8802f0f52185c8f78b7309be1354031920d03522f0c234417f8dda1e84652817f0cd63f8c07e8baa99ef2dd4569880f234233da6ccc7a719d136264a9862c99fb26242f885a31f2e179c092880b167a203c3bf8237072600bc25d87a9159e1e9467e8d3b931e26342f9898a99fb175469d8cfd1b1220b44bf8d939302264c4ca825f1f4536264c0897f1b03263c12f8ebb130a26344c38997132626542fb86cf1dd6253c2e64d3b8baa1de25adcacb178d168e7cb85e71a7212dc1a1837f1a75149e8cf852680bb15e45ad85391cfa0172033c06712a90d8648288f90a1e37ec1b085a326752df65be8fba9afb09cc1718fc9005203e40c6909a9af74e640864d798b563c2c6994d738cb6387a2c2c7371b1616143fc408d84ae00a404645578aba155c2ac4b5b8bb247323bbc69d0d3605745ad44b1990a190c81a87ff09621dda6b6cbc30c72119a6b5c02f03164e026b1c20d02c11b8633587a10dc23fba6acc5b70c59333607e8ccc9aaf338c01f87769a9f16c490b478f8cd61e3a6a5c6530ca2265466589928fd71fac8d88dae9a874eec0178397101934de4f7826713b1347e30488108b2316443214595872a0e5c2ca802e8dc3399439846338c661b840c08a7115de03e41678d1b8866243a68cc00f1a321cac39491590042021a68cc00f0eba1d7c04391590e61344e18e886f12ee3ef2687c4f10b5631e2685c5170079337e70e8bb5199f00bc30690ea99870dfc3fe4cbf98122c3a65bc76f16a217841a68802995f1a7434d81a30a5e12cc6a74b9f8cca1d6c3ff869b09662e7a655c9b105ce278a63eca79109e225c63e4c9f91162642643c261130531f64c8888b130931de7828a3098db4b1440684e3101d316e25a853694db441c35543498a6e14e425a8a6c824b0d24007812486930d244008803096e30ac13a8007108a33540118e7900863ad2422c01d01aa3fb2092c3491002200c25b8c2b04ea3fc41018c890046211406a81251fd9311e278868a91ef23dc61c44ad9b5e12b247bc8f719f130ae13a83491002200c58a8b510ee2032c97e815518b530964c8898913023a5c4c14c0985d60ee41a98b69170a30245db857d0e05302660483b5101e03446d24c0987120e1c7f983bb041209525ffcbb521da2ff6817802e97d31d0c6994be386b220025e5ca1b0e6a287a5e4cd3714552f163c08cb297731d6c3328eac97531be43ad876f11bd2d5e1308b56974332dc3574b97828a31225c9c2e505a30e1416845bb84be1f7426588a107b61a8c09b85bb1001197e18f8e768a33146432f88b0971714ec2598cc0959b01b456686af0d5a1e24719451b84e645da282c51b0a0a476a2abc55701f6327a5c3cb850772252667185d68f17061c02047518dda09cc8da91e31fa51c868b58dac8e13198c6f586e3a2c61b02370ca71086606043718663014618cc76f800d04fa339c6b68bca8cf3190c325859181a2042a145c2e710e107e623b878b0e21067669180d70ce21a8425983cf033a008a01bc3fb0a7a348c3504003968e2c9c2888fbd0fe214a40fc80bd094620dc411801b10ae23444a485910006015c14586e10e4222c2001c003006e19e41f74591964e144429484a3112a0fa41ee87510dc2015c01b803511621c242c846e1964e14a425185150dc2205a262c003006a164478884c508f92d9e2f9800f13b50d3e63b834f26e200341fd81291cf92c7e6f584331d36198c36f8e670246068c2024ad5886e263c56a85f1191d1416282802104a52b565b38ad50f361b944c8898b163e003c3f28973131a3314711856311f2261c612898896cf2fe41768ad50dca2c3c00787e50f2e26342b18517163e25cc4bb89051246152c316840f09ce1b0c8ed82270fa52c7e372879b13221fbc56a8b0f195e4e5c58f899496a700742f64b3b9afe4bda59bc1cb05f12c7e33593709627048c0204b078b562662570ca37148216ac51a404192c601045f14adf85da2fe256ac5a5086e469c4cc898f001e3a4a560c66d079a2f2255ac9891567169c4c64a938b4a003c8d387a292cb09d481b834910022d9497e80cb1ec510de37288e3182e10dc005866d0dca1e5c35f818b0466259431d881094f3003c28747998ca6264221bc6e5182e2c3c5a287e50afa29e421b91c7005a1e6253cc6e5182e238c4fc8ab3152527a653c89e895671b943cb8d0303161b0a549c6e511c62c3c3cb880b101a1b0c307823307312a166d389e694f32914526873d149114b67dd852d13f7288c1f48a5e8a1f143c4c449e9946a27a45228a27135229244fd8a1693fb0fa45f449fb8ca60fa436c8be893f309dc928479b869e1e6a3ccc79923b527a62878d128f37258433186e511c6305c3f3879b079a30245de497b8a2e26324b3ca110b6228024b2cf1d17811e6e331879b0db9258633192f692b30c8c3fb49559e82)) (q (ReplayFast.packedGroup 6 0x223c4a38911131e114c2f88761101e0da44c28995131a260c38885872591114e4c189950e262f844c64315901a03f4405415786ba1f942b187e7035602a43aa876d0ef60c5414c83af08a6055c3b2c02f0bde1e7c40541578eda322453c8755248a2d9406880cb1556348c2d287330eca0bc45bb8397101e20342f8877f0f8a055c54b8845938e21144fa4a97930629ee00a8a790faa21144e5899b13861b343a08c8d1252103c54b8d84908b098463e47d59382269c7ed8a0282af49145238a6113ee055c3a088968ecb0e241db445385321f94054876d191206ac3aa877b0afd0ebe6aa8ace871b212c55d868108a62b5a18ac35d0fce02a45b280cb0eda1d5469183af062a0e3431fcc8712fd0e3605487550eda348c5b280cb0fce0ebc18a88af06ba1f9464481ab0ef60e342bf845b9e7e1e5c6478baf005e115e07e880c80e701cc006438d8eda322455581ab0eaa1dec2d2873308ad0c5613d8315071a0c6469482c515ca04cc35f44578aea115c4c3899112fa18fc22d897e8c7f194c2298a2e88b71b640a28681126224cc41688a1130a327c4f88cf913d9115e2ba854114a627144d58a19178e281c1de89f2875f0d743f387e501522d94068876d191206ac3aa877b1a460bc41db8299075d114e4be898d132a261c32986d919c90ebe2bf87970fa6114c6cb86c30cde481a1bac65313290d763f285630fce0b54054876d19122aac0d587550ef6348c2d28b650ed62c3c1718125053e0a646368a790afe0d7424a87df04ee09e400683af15820dd21d7d24504ba1f7443388ad105a21a439c933d1312485c55b83db081e180a1aed2fd24862112103c2ed055502a63ff880101ae1f941ae8023040e1f5431f80a90af6003c6f7435d8fce035c01084570bbe178c25783af1e46012c14f835c83571bc43b2845b0fce1ffc40080d7040e0ebc01184b3095e33d40d58f2288b71d9437887d50fca1ffc400863f08ae035c054802308b6082c67a45578aea1bac2168a7b09c6155a732d173003e034489d424d80520932729cf3f1ca5398e6e8880c9ca72eb470e91369c9f1974458811b0d5938f667f89888dc71b8c35e4e359ef638ce4a98de28baf200c2eb880097570d6c5d54e2d9b4e21926dcc4410afd337687690f119b91d860078db8833b1d840ce412d825a4942701c5f318c1148633182ed02b614840de82091c05387e21992109c07056c7b944ad895a15625f6c00b0cd22fb26fec37d192537be3ff8e03100137b6334815e98572b249304b159bda0d641ad8b51160332143ff412998561d6c81a8b151602035c0944ded9002200c3b88c8480b7016c006459b8ee2166a6d3c60d1b4d378e36d8fb89bb3203c40693ef1ba3138c2f74dc985c6238c17492dd217e1a543814dc78de2238a438c607084e142426b8dea897f1be425f88710d3e118400b4db1819a36be1da83bb045209520cec6650eb62c543ff80d70046082c0ce8ec89773199439788ff12262a9c0258e988ec31d843ff8ad909662ee26d6c6f70c09369e307802e8f271e4c4334d59801619bc6f7410f8af6043a579c0a71c35028e05186c11bde42bc57946438f92193407886429aaf3c2c3f847878d921e1c8fe87b88ab715d42ad4d5184ea0c6222cc2f1036e005c22c84610c0533f61338f4f1b6912ae395873109561242639c80b101a340c8244be38ef233146e54ab78a9629162f9898c87170e2c7d848f7954e178c81b48cb9bfa354a45ecd5914510a8e81a82a31de900fe01f8be290cb0ba45d6880b101e4f743d284d719c63d6c3248d230bbe355a42dc7d70a22290c5258a4d142e428c52246f3923e247447c8b470a5a43347de46179a5a005a2ddca63143a23dc52c45a3944233e452e432f93fe3184505421d971e18b404984bd1195012e4c789891f2e179c2d18cfd02fe0a6437f9059130226144c58f970bce04944bf8f970bce04946a88dcb0a1e1694179825f131a1f942bf821d132a0cbc4c8865310ce20b443485150b9e012a197c6f30eca193c2dd404b8ca6219c265884f105a21bc1f588970a563aec78893a101260a3c0258864843b1d543c888010f9a1404553417f82fe08741738980843b263c7cb821d1312175467e85a51a2e26444c3899711ee263210ec17f131233f42d2821d13ba28dc77482e717e628642468a4f117a294210ec17f065e08743768e00865f3ba44c0421d82fe262467e8f970b4a08745238a63147628744f084f10d162fcc30b421d9bf63e5c287817f131233f42d185e7024a169455b8a21142e27fc4ea89bd142a09ec1738bf30fce286c363821d123e2414197421d9cf609ec10e88f512020cbe7ea806b071e0b3210ece4309d62e3c27790090ca2145429483e31fce0cbc707892d04390cbe40d817110b624f403888691fa908764a88e0f0e8e0cbc42489290f760874480885d1fa92ade55b88bd18c2185c5f989e4956f28d44ec8ab7123e2fcc47c8cf914712ade61c8a3e8c2f28e452e8c6114b105fe0bf898919fa3e5c2f381250b4a185c2ea82b310e7263c4bf8997131a261c2888c39123e248c47c8d9319f2264437c8e048c2f05fc4c48cfd0b463e5c2f381250b4a263c4c9897f1316265c4c28e7b18c2261c3808f970bce04944bf825f132e262c2d2850f131e264c6e587e705aa185c1b48393072200bc25d8ab7132a) (q (ReplayFast.packedGroup 6 0x237c4ca8357026e2bc40db864f0476261432f80cf1392273480b89bd01ca31ec425465f82ae260c56e831f10c60e7a1abc9850ef244a41d5889713060dac4c983570cb2033c42746179d1a0bb430b4549922a2622216c9150df22d141dec04b23390e3637c8b45131d0b0e5168ce1145d023667b86631abe1be4054808d1bd635745388ae70aae005c2908ce90ac2331c40f800c811b1be45a2898f0152245437c842d0cc610cc578813702b60b0c21a8c81002e023416a82e711be39340068031071a26141d5c98112fe21ec4c1438d930a260c2168eab015226248948aed0c36203c1b4800f12fe0d5e44c88c1063e391c44f882d112e20c444d899711720e8417c898d02ae265411e8241020607342d38e090bea0f82161c42d122a198c37c843315e2068c246429984e609e48f586e2835711dc8cd41998cd63f8c3d08ca501fa17bc6368d9b09be304a06fc0a90af23b543f440a981522f741c640a981be06641ab80a916d615bc4c440a98532037c1ab81990eda02a437e86e50dfe06ac1d7856f0fd222fc48d82c310890a660cc829886af037c0cc876d075602a437e86e50dfe1b1c0d583bd2076259481b8357145237ec4df8a2b1426289c4d28a2d144a17cc6a981450ca2105c64689030efe24ac6388def004212bc3e88f3f04a50ef64c18199131202a43728993035602a437f86e50eda0ef45c8840d01be1b1c79f85490d0a1d9456785f10cbe2f9c48188990d4d201e13088668d4f26444be898512ba25fa32fc5630cbd1a1679f8549082e0c541cb877f0f22203c92285f10c7632322a4cf771bb6152232fc99112fa37945ab897e8c7715a44c7445b882e3d5c5f343bd83321db405486fd0dca1bfc0d58a1317220ef2225c56f0f89037e06f8b91071b06644c440df8332037c14cc3571311037e0cc80a90dca0a645168bdd01bd0a660cc898901521bfc4be897f0cbe1db44c18b5717ba26120ccc19901521b9437f82991b7a0e345d68fbf1ca637343ce8612871b02a437f819919860eac6de844b005e1e7440685231eee201c56784db0d0a18ec26a82990eda1bf4363857f0fd22da492b91290cbe1ccc1c6444b853202a437f81991986148c3b686fd062a38743e18dfb0c760ee43ff91290b4a197c71e84ca8333148c3b683ab01521bf437286ff03560a6422588e9033231b406f8ed715262f8c31d876508b60c541f4877f0a5223d42658b031a6e08044c941999e7e0664353880e83333cfc474844b0532148c3b680a90dfa1b9437f86c7035617c46d3857f16d606644c548e988960a6429180a90dfa1b9437f86c7035640ec4b28be30afe18ec4c587e905e22cf41c785f1101a1dfc5564755900230b46f7463b875602a437281ab0c9e491484887550f22382c394445b9bae116a2b3c36b19f9112e05486fd130d06664c989910ace2f9c4838ac711c2240c495841707d2194431d8b7908962bfc0cc8586911726a428889a4900f008400e85e9100d21165ed87e1185a417a3b6c2990ed91f162ac855d11d203ec19d853a8ef7276428b89da8edb0eac3b5c97b13151a4692288b08d0b1d548ad465f8356264206fc29901bd18ee2b386512329116e51589f51472286c52c8567276a30bc5f340df8756037a206ca3913de270450189a716ae28ea1deca1b137a27ac4d189ff16ae28721d7ca2b13da269451689bf16ae28021d5c0a90dca4e4400040df81521bfc17887e901521bf437286ff03560eac2bf903b130e26444c0912912fe26244c1897d130a264c06f865e875702a42b186fd0dca1bfc36381ab0af20d5c6368765062a1dfc3c8898d248a44a417883ab2062276468589d4875726144c883ab13de145c3bd43ab9aea0dac206851712fa25fc5ab899286af23dc5ed41579c522632067c9c30a2226fa054c0cf02ae469c3f380a916ca200c1ab87e5077a0bc47ef85750756158c81b876d0eaa1ccc0d5800f1e7e094c1d7845b0eca491418a83970efe1f1440785f1108a2614922863b13da27cc4f889f70b4e2a5a31dd2450c76270c4df89c51392169c53d463b92fa3f6c4c943bd8756033c0548b6502ae200c1ab91a7206e1d5439981ab130e26444c2897d0db218ec4df8a2f077a27b231dc3e9254624cc450897f1116260a2c3c99f04c2266a1d5c0cf02ae469c3f380a916ca200c1ab87e505e215e42bd856f05aa33243b687550e6606ac4c8858712fa469c4bf9391206e051431d89ef13e627c44f583ab1e7e1a041298929075e24042828d530f2e27da31dc14510060c7465d8b210c75161e32792451e7e1e5c2c38c8e8c77051434886848b0f3d2428243ab933e1b644f540cf8fca158c3f382d502ae469c81b905901522d9440180cf19920d5c3b587550e6606ac2c383ab16c618ea3bdc9b913de27d44fb89f313e227ac2f98d148c7714f4802905f198d161e2c38ef31015161e6d3863b19f515268fb84539b4e203a1d5c29914f2003c63681ab0eca0c543bf8797248a260c4c48add131e2acc89487dd131e219c43488ad10a22514488898b13022adc15e854908a5055e054876d0eaa06ac3bd8c8902ae1f1c14c880d10160c543f383ab045217bc129804b20b231b21aece71138d055e05487550eda2aac64481ab0ef6055c025835d0fce0b9c89480190b4a1ccc14c83af14f21d9418a877f0f2e49143ee884b10a2) (ReplayFast.packedGroup 6 0x344007875f0eba1d6c3a987330cca1bdc2ba801514f20e0c5da87e704aa1c84a17849f063a0ea440687a50f7a1fac1ed8e1b08d2002c21f47eb8f46262429488f912e61fcc4cc449f976a39040178dd1093d1c867b590a7233e39046e84383826215d437b856303c61d6c007821b0f4603443a987330cca262c4cb8721218a386c1ed8989184223e44c6898f12e634cc4cc41e381a219940f186f724e2386c1fa8eb283c733740f1827f8262086c2bf41e3843604c466e87530eb62c6400787a301a21ccc00a898b132e078c4cc8279930a25fc7f589771246263c4c68f7b130d078e66e927104f21bdc10d80d10ebe1d4c3328e1b070600b43d28d9b03c6204c3988d19094a11b213cc6f719ba086c06887530cca0e3c8628e1b07061fac8e841319eb2199413c81310fc215bc13e8a56826309e4349821b0ebe199465187e11d4e09fc00681310f4a1c6c21e8de8826304c4406848b19dd295e6b2827f1acd29166028c2713fd1ce64d58fc5140d1a4e37b810e8bbb26342f9898e84f3086c0078f590eb61d4c39980c10d2632e413c880f101a17c43bf84c1132e177431dca37146a343c50a45dd930e25ec31d85dd148e343c52845dd882e3b8c5d0894d180a45d2260ca65149a279c4da8a571482288c20b816f0a2e15a45d042799eb21a4c10d875f0cca09e41bf8bb5071200bc3d2880b093f136c09887e084f303047ac869304360344007875b0ea61ccc16f899904f2265c99f89d10fe625ec39c897284f3199456987a51016136c398830b0fc1086e0688cdf15ca09dc10d82f11de109de8788397199d086e0688ae719be3d64057875b0ea61ccc7d0857304f103463af8f590eb61d4c3998665172a09cc13a827701a22b3c66f81970436177402e421b98da02bc53c82790fca1bdc73289850be2261c10d942304b3274451f421b930e096410d897284f329e415385630afa32e44c2825912e625d447c88a7120a31ec99e89931d1e35344c4841717ce153c2f884c101ce202c3bf849e84b309644cc421b854e229c482933d17ce264a068cb9504e619945678b9504ee09e4006827504e6003c3af8f590eb61d4c399821b00c20fec29d853d0af615bc2d28d2301a227cc4cb82a7133227444bd873912e626144ac898293e70bac6d7421b8eb6003c5ca827504e61d4c399821b17fe27ba390c981130a0a9c390897c93df26044c2897d054e265c390c24313061c844cc42a79aea261210dc287054e26244cb821b13a327bc4ec421b8436263c4be89f313a2279c4e980b913c127ce4c18985133235d44f5c2430e41086e4f589ef148a27cc52b8a51140e086c4d549ef948228ec4f789a70436280a576c04f06c22e6a573cae507260e446674739914e241439c8d4d267a264c2b48417156d2b96407880d0f4e369a349c56f1c461a4c6b24acf85da056c25f4ab3a45e28b21dac3bb15660ed2560c7f113312aae02d82aa922f17cc55546e18cd6245c3704ab384524722556c2db0ad616c4288833304be31fc4228a7112e6015402988f910a2423c32d8e80888b196477584448c8f191c326860d0a0d2aae0078a4a953f3b744b890050e510b6612f865105b21b345cb4a8f8b1a162c05983c1151d2a5e12f8145109e2a7a549c25f028a398253dc66b0f423f8c6658ca503320c541c88d6b0bde136c5754a7197060a3a4fbc00b08661c22451c0fd1d79221e5cc85568db3169c1f486d91145218e431868083d7233446888871086205c00d81eb0bee147c5d149f58e6e31e24f8c7df19323c6a102c6ed05ce08124f5c9dd16ce27622abc55716e126e637682e71a5a113400b82059e322f5c1028164933f1afc0d387d2807f0d643f1803e853309dc14c496587760ecc0778ff292931b7c2cd48f785ce3e920bbc177132123a67b6880e8c631b6c12187350c623bea293d0d11a720dfc25b8526913f4674644877120710ef665b83bc808f09ec1c78b3d101a138c9f787ad22f608c4798831b069a011c055488993363e0c4e5487b9376097c4d08f83141921ce09b8af081cb1be40724863828a25f2422cd3f16fa31fa416ceab0a5238f44c8481f8cbe164626c84d70b211db632f86a781de45ca146c9cd051a266c9b489c685bf261416f897e8d0b26344bf89830b622dfa32fd1731cca042a2e5ccb31d9622222a4cdf512f910b64a481fe881326344c38ce513210fe64b9935b13310e3662b8fbc86af0ccc63f89731136172a12bc7371a1d06ee0dd898e847727744d58a5326c629520ddc987036f265c8348994833b07fc4a48754829f26549a18992825302345e880cf82520672046c9150df22d1404680cf0cce06ec00b81b7029e1d6c64a869b07f20f3c5dc41bb801600246968575084a0b9c2ac855d01f6349a0dbc91513122454046800102ae1be448a8b450ef2357c054808d0002033c3338017029e26544c981b7071a25fc4cb898d0f02169c5f98873130217d46c041b7905a02340678667002e053c4bf8bf31b25053e37c8e8d05da146a072c6692411033e0468bf3019e245437c85d50fce068c57886690326102479d40cf9abe1be45a280e5019e263a072c0a905ce34b400b81bb04ae08a47508edf0019033e072800d019e2602072c9150df219a40a785d515e1033e37c8d5f011a185c625842d0a9244a448a80a900022d1401885d5002e)))) (q (q (ReplayFast.packedGroup 6 0x1c2c481479384ba26544c689870cb2342a369c9cb0cb24062247cb1f13250f8643a8bed0dc500ce01989968757292c2d887ef1442299c4dc8a5d07d207b490b8bb311f221d44b9848f0ff107b61f4873d242e2cbc6c2403395ca26540198b4b132505b652c89b907d244fc3fc40339306506c2b9857914f215f42b1800f0cb207b415983ab07c20b5417182e5130a25fc1309395063e225c148898d00661b4c4c34033930e19644258ac702da219c4348b11082e2f9c3c985ff006621721f0c6a5283615cc2bc857d15ca07b41d581950152260c53c800f0fce1b1c37883e1111e426c1398b59162642fa447c999138626fc4de89c70ed326e42d8912c87c319649ca899912524cd44c843aba0b225f20f6c6590d4a29e42b1800f0ed22d1442788670fba2cdc47a889710d222b444782d50fc6492c2f888110f3e1e7401780db130225f405489830032305c4c489850ace0dac605817502e626644bf898d075601b49558e450b622c340f683e0968b260c8948267053e267259bc6a510ce21a492585f110221dfc3f386c70dfe00f44d147698cb21a944c18a790ed226040b7826710ce212c4348ac7249617c4408877f0fce1b1c93047698cb21a944c18a7905aa2cdc175912910ce212c3ee8869158e22b492585f110221dfc728816f0ed21ac259bc9850cb22604590c16f0acd114e6818452963f46842294b078ac626e45ad4b059a6e3e0c4ec4aff91d23e7c6d340bb8afa02ea567c66b19451c362d585171af21c3488e4acd93023c544578b19003215bc126c6e505ca09346e68bad1f7e138c309493592562d1c33f87f107b624d2001c5b100051ab630590d88d5312cc82f421f8d5a087c3544ac3a0e21fd2556cd031a02336a555c56f05c622fa544c56f16d12a066de8d0117f929b61788bf894af23a426a8c7293df15a43e64189831233a2164cc1325360b2433686c48f9b145c2d5926d0a95120e37284830f2e323c5a587cd072e1354017468784d21a1a4dcc9950e7a26424a4c797214d03ce4a480f3000d25269a880f3001121c61998fbc8ea31d444dc463385ce18ca28dca731fc60e140cc435b8dbe252413982e30a3636b46208015003e0d6c4388aaa93db15ac5614967963e3202436c2e304e60b2c58480f9229d061e1718273030e21b246fc273089a1f8433692b890db0b2c584885f81f201f240ac6db19591fee36f88de8fd71b443decab90fb230ea3c3c5a71c0509de13b8ae48ebf4a6c48d46a388021ef42848b810d4600846f6475d8a36500462087218cce4ae2370d109235d0a4e7128ffd2069000e59380031f750996132805305251a0e85b8f07255518ee33087128c57099c40e8819108e48a459b45f99de215bc2f745eb8dbe3844528406f80de2b320a5c2610295140e3f787fa8983003c4c6425987360962023c00f008d01260078048893f19443c3446381523762217c6cf15110ea63288f268743148c5f142dd81523022124c2dd04910e2e3288a6c86cb03dc28143578da243ba140d02708c509fe3d086e081cb002c07241f98cb207e213cc5650bf1096e0508f3684ab1b24707421b8d921a0a0dfc27b071502ae3d08c3081372a04487400d81360032021c043001900c6018800c80130024055407f801201fa003c007015501f6003807c836f06dc4c74107945a27b463b81be80ef01dc30d861916de086a03bc077020e086e2f590291925041e1cb8b6e80ef00b4015941f04e6041c03b8d07001a056c217818d226637aa0f3c989131a3ef44cc41d192ce2812083c02b283e09cc72e8d171f91038e2c8880a81a3265c4c2897d1bea260a057c5a71609025601680290bde0d92038c6650e661d4c3ad8f59015e003c0688131021e1c140f380710c3e143c66f8ae515ce2fcc6488369225226144cc933f0fe625cc4b6897910a220c4417898305f60be41d0839f132e047c06e823d04820744446886d020d01c64c48d3b0f462b044cc8d5f132e1e8c04a898f0a1e372c1598977124618b4275897311f214a44bb892307ae14ac4b68891120a26344c58d570b1a3f547458ec308fa038c038885f11d502563d1809483cf04c43ad899917e61d6c007810f04361e8c09880d10ea61ccc3328bff04aa02564bf8c91131e1be40ca8997130a264c12d897312ea25e447c8c7b105e055c4c0835704be079c09b911d00a61a7c40a83db17ea0904294862b012909560878988843704c437c8b44821f04c437c8e2302621be458d810e83c72c1c7bd410f931e1d4c3ad800f132e04c408787331332262c4c3898d0b5617cc7b4418f8d9e3b92087c6f9021d04c60c787e504f2063c0f1875b001e086c09887a301a21d7c3a987330cca1b1c37b8281176a1fa4a178bff04aa17c424f8a791bf6265c18e83a9101a1dfc260863b249634f43fc427983c61d6c007821b026203443a9873304fe09e45ff8280870728142888a0085031bdc363899913261e8c4c4898f130e0a044e689b313ca283c5568a4a8503261c278898512fe3fac4ba8c7b1b2109e613f813104360344007875f0eba1d6c3a987330e421bdc3d1898b133209e44cb427f831e1f9212dcfeb1a66270a11cca3b0da2269a0c7c75304fe2ffc0f1875f04b619943f0875b0e6643b44f78281031e336c1c887a703be08e213fc38304fd1c865da82550e410e0e2b181310436) (q (ReplayFast.packedGroup 6 0x240c49b894f193a265c4c983ed11c60b8c1398703283e3f24035854f082e268c50f87371789039e25d898314f2003c5f982e7248a416493f81f7120624dc07392f9193a4f141418a6317ce2882141c5a1210a25cc4b6892d107219fc1f48a17143a287c2d887810e8107de93f9245130624ac34882610fce1b1c0fb816d1466087e4fd8ee683ef28c45108a5d0c3a27320b6cb47125642142fd8a0081cf49fc0078903126e327497c832301ce28745168ab302d9039e191924514f2003c0738a211426285c50d8a1f0d921a242ff85b118aa1e048cb911d108e106c0e6921481cf29e492284170a9e039c0fb82010d9631dc10f87690c0107de52d909314b901be4c68987131226444cc89950b621b2c0f6401188ca260c01983690ae615e453c857d0ac6003c008806f114a240c92585f10506260413381f71cea357c6258999132626244c3898d0bfa16c4637865b07ba132a0fbc97d1306099c53c901105aa0a9c0c287e7285e42f44c98997130e1b1c0fb428388ca00cc2be85790152202c5db8c6d0506439a037c06f13010a0e5d480ce829716c4441406f932611944c185730af229e42be814b00de261a0a5c2670fd901be20b84651306099c008857300660da42bc8a790ac6003c038866519be4a046d38b9d0296265c2a786cf131a26146b98b0d00de24fc456892f18de25f473a8c90829700cc008866500e24a046d38b9d164e15cc2bc841714f2119466f89891306099c44c867706d215f400789071216238456388ad131a265c4c28d730d9e24bc4198e4f12fa39d45d48c91133225fc141814a802326442b98465130615e453c857d0ac6003c30f84490152264c3288011164e13dc2c289d713b6279c1f48d4e8b0b187c2b185730af215f423289830892264c008865114f2099c2c2863d0d2113de38b89d4802302a43d78a79001e23744818937249617c45ce8995130e492c32884170d96153c10f8b11131a039c42384f7106a00444eb870b13cd004620b8267088a004231ecb9d0be2492a224c9930ae615e453c8465130619444c082671162158c2b985790afa29e44cb91070892492c2f88937130e306c10044498ca215e42be85631206241c49588e1158e16144eb89d507d2105c10084490f6219fa2c2c90308ca260c2b9857914f21c5a232c03307220e4c6d3802f10161e744cb8ae715fe18f4922846500660e4c1c8802f1b4e202c3ce877f09ae0e3c1bf85730af229e42be800f0b0a264434181250ede1ccc6718f5b0c9216942a386d3145a284c4eb86cf18211b4e4c38685a262264a341ca3314ca288c93f89fb225d18f62328cb7133116162b9857d0af2187c50a8a35144a28f451d89d914821b3c092876f196e27043998bc704be3582232c03307260e440178da710161e743bf8ae7071e0dfc57f83690ae615e453c857d001e187c2328585126e2d1c4cb863d1286265439b8d8b132e26342c18c6a8c7b1fbc5308ab318d516160198393072200bc6d3880b0f3a265c2b98585131516865168a2f14261b3c2d0458595fe2b9c31e89952126264a232c5631312119450f8a151442285c39b924b0b6225ba232c5630d0a32742c2833324ca265c4c485630d0632a4232924b1322240c48589051cea2d1c4568cb91aea2cd4635927714c21fac4d84465947611945834685931224dc49e8b4710d2492c51a8a3d147e16c4635458593121a1449b893d168e22544a188692496264c51a8a3d147e16142d8858c8d0b26244cb86830fea25cc482924b13151a0e3f78ab30b621b3c51a8c53149111963678e75192d00ce2b9857914f215f42b1800f15ca506c0198aff101a114c407877f27de17c46d3860d0462079c925898912062d1c232812504ea266418d831301920024003831d0fc2193c33a8e7519721a0c5e68a631a822982341ca1f1a822882232ca79101e17c4232448f94f2119692588691326364c36941e784f630348bd4033a8362b942b9857914f215f44c18033091e2c7c23281e687db25fc130898707da07da232c98707da264c20b897f282e26521f6c7af19721b543678bf314b1079e53c9129130e079c367899283cf261c0fb8992830b0fb44bf411fa252260c53c8563001e0b543f18987030a26044be8b4f267e26144c4897f06d61fbc4ca898d03ce1a1439b85b11e3e25cc341911d194e0154725811f07ca11920c2c00f032a265439f8115814618dc0168029030a3f5c08a83cd1c351cfe4c386db131a1cfc51591a9137d1cfe2d881ed132118de6ff80a2891f18dc247470b8b6207b231ec57d130d18de019898328362b942b9857914f215f431b89950c7a24dc84989868c7b49ec7754637a8361a9431b87ef00661ebc57285730af229e42b1800f2136238c171827316b2059c363806b1a0e06940918d7d031a453c01682352576204415585f10e7e0c742a681071206241c5a38ac715323ef4524463780661ebc4c1941b15ca15cc2bc8a790afa158c58f848f0c6e4be45348a23126e24f4775841710d20984133854f139e24644f34637a836123c58f803315ca15cc2bc8a790afa158c406880f0efe17c46d3860d0c6e18f411582350ffe1ccc385924b1312240c3c98b15132244c44c34793a2521fb2385c80f0be21ebc40693ef0efe260c53c8563001e426c63381ff17e632e4369879304c245ec035854d0fc2) (ReplayFast.packedGroup 6 0x2644007897303ba05144d389a90a2e047a0eec89b125a1a04399927f0ede200477c8982823f25b44b98991017600e40198da70f4e1eac922879f272a03b4037898281db24b46d9885081c7004457c8b69007200cc6d387a70f56491411a879f1012065c3bf8991001e1f9458c86c701c61fbc29383e101da212c5638c97073a0eac399880106aa2c02071c197007200cc6d387ab00222c643f482d50fca1b1c57c8b690f4e08c411582350f3e2024307877f1322003c93f877303ba03b408f80e31381077600a924503da0974552930703ba007c084938e83bb002484f81dd062e13fc1f8831d07621934233853b0b4a103c53c884b109e2b1c4b687f90a4907b6189831b0682002400388c882db1dec28b8c3b148d038e4ec8a3d147e28ec52089a723520de2019c039002200cca1787e91fbe377c40792b709f2439a019c039101e08dc00887e91fbe377c05d816d0066038c13b82f081c7004487393ef01c505b6008880f03da2b4c1c9816c83db00443f482d50fca1b1c05d8ddf1fbe00e440781970efe2644007898303da09dc073821f9422279c53289b50ca246920f6c98321ce07445b592c483a30a341cc826103d905b627c86788073074401c801116d6260401c801116d2261401c82a3043e260c008816d13221f9400782670d8e266417480df0e6626246a5840887c3003c28780df1482145c52642a38022087c01c8b6913221fa4176800f05aa07dc4c984371996260c4dc83e10546145c52589eb13510f864d389eb147d0a8e1338d4b12fa265c45888c1217107de4c1898512fa19443b58b2082db2034008803916d6260400880390fca1bac4c889931fbe265c10f801116d22dac3f286c70fd20bb47ef86eb02da0b54073836903ee0a8c4cc42598c72117429b41f792fa260c133901111522b1c781899482db087c22a40e7801e260c073836926f24ccc572816d06d64a2a0b6c9a1140a274c5018a0d0a2e36a2073c0e71342281450589d3140605bc28b865119f9039e3f7825901ce05b452589e51366298c28b8651164105b63a1908481cf0c8c4b98979114e20bc747886b073d00e60b6899307c200443f482d50fca1b1c0f381f702da087c4c18991001e00e417787030152039c5728d1f12fe0fb44ea89db13c62a145668d6113110fb61f689a7148226e45fd43ed8ca225ec425884f158e225c1f689a312d6288a1f6c41708bd00e64bf899107c200443f281e703ee087c00783ed0dfe11242f886090ed6260c4cb8981130a261c32880110fd20b5423284150826214445885671166229401c44658ca2262c4288c2912e6508c53f80df1331112640892c50ed90fb600887e903ce0bc21f0c0110fd202ec0f3880d062a47b4017838705e1047e05d80110fca1bf43f482d50d8e260c4c8800f073a047c93f92450a2e0eae427892910c50e764e489c3136e273428b8888873349fc922839903db07b44e743998732145c08fc11f13510e664cb839914c229948d489ae8733213c494896d0d0231149858a7f13410a3651d8a3d14821cf43ea41f7843e07dc894421f901a202c1c88da683ef01bc31f41ed9376405c146416d82da079e8f68d4282db26040b680110fca1bb44be41d18c12202a0b6c1950566004440587e91b4e40ac178411f949a292c8d48a4881cf0e1c1c4802f1b4e004427e8eda80df0e3c59e880d1a8a183c6d3860d0462079a019c12500222da45b58c6d05d202a46d3880b0eda12c47f287630f5900460b6811f00de00440738437006615e41ca82e31c5905b600880e700de10dc0fb411f8af22624008803302da039c1c2806f199610dc2be84650ae6158c0078999023e0eaa0b6c01101ce10dc2be887500de2ecc66584650ae615e453c8563001e05b41718273030e258c027821f13fe28045048a0d03a207b4508421f93d22ecc4c4852d11f623e455d897307320e7410f43998296260a0b6c00f0ac615cc2bc857d00660da423280111996039c21b887500de05b2141d2c507322dbc3d586c482db0a9c4c2927f130626244cc8323075605b44be88c11c3101be00880e7086e332c23280330afa15e42b9908b0dbe198c58a82e305d60f849628ebd114601bc85780ef0c6a1922073c0110066039c1ca83971b4e3e4a073c4652252039c4c88d4b0ae615e453c857d0ac6003c4c68989132238f408f84cb132e16c4054899883ef265c08fc011199611942b9857914f215f44c389911a96265436a87351849039e0088ccb08ca00cc2b985790afa422c33180e703ee4b1417881a31332047c4cb41a38cc61b7c3cb86e91bd6068c8578bbc83ef198c36f8387169e18da073c0110cc61b7c8458465006615f40548bb7258a0bc475e88a301de01bc3248c850ee232ba037cbd50a0d00462b9898b08ca260c01985730af229e42be800f00220e1413b83951b4e01bc054880b0efe07dc5f982e70fce219436381ff01ce16944c382830b92151a141d24504c200f45308a6314b21cd434241f7806600441ca8da700de202c3bf80a904ee11944c185730af229e42be8dc91972264c4c38b39165200f2073ca2d1426289c92e89bf04c2342a037c03300220e541cb802f04ee0e1423285730af215f42b1800f0c3e039c0fb84fd0f3a476c378806f132507de4c18a79001e32e4083899903ee2d1c4c28323132e052c6a08a4883ef))) (q (ReplayFast.packedGroup 6 0x3822109c6530426283c5ef89cc84272614026897e83ef0044007857f16d606720acc00f132a26640f686ed12fa07b436f879902b2261c0fb801103da1b7c93f8997131e08464c689910b562fa436c8ca112ee05144918f7b1312334c5b4897e840315e45b441f78022265c0f686df02b21bb44c7897d24fe26644c28991131a261c5f484f11a1a20520f6c99703cf36744c941dd943a1e0450f41d18a2e116a0acc997132a1bac0ac41cf91be4dba0d8c4db0e61065e2b982150aba182c9e6416d8dbe27da0a9c6df1bcd051e3198750823f3a7c4aa4037855a00dc158410b88021bdc2bd846f08d6134c3514109954a124a01bc7df006e409a063cc8906b2031a076c6690e41031e2f28c8916a2057406382af0fbe409c073c3fb0d41031e644815d0bca2d4429a86a102a61c8205dc99d13aa378c4e94085901620341c88ce880df2b2455c405da13e430498d403d8d6a387a01cc33b279a101c29d4033818e03ca008c03900221fa40078e1d00de369c01e8391214e08c4019810907620c4c0428316806700e40378da7007a429c1158391002200cc58c8b171be21f9437c8997176e337c4cc86c7076e0c744ca873700ba1fe44b9893908fd0176008803900de369c01e90a704564e3c9138391076e0d0419f8033176e337c58b860916321f9437b8df10be226645b4800f0b4a01744c485b1146a285ca11848e80bb004401c8b6900660174860853e80df337c00880330fd22c5c6f8880b101e439c1d684d8807b0044019803916322da466f8bb70fd21f9437c86f70d8e2c5c6f886091b4e26644cb8387101a1dfc4c9912913060e6c16a800f132a25fc194806f007a28d44d38c970b6a16cc58289370a3a147c9f5403d8cb225ec01e89a31f06385a037c6590e6e1fe44b9893910a225ec64b4039806600443f286f7162e37c401c8ae715ca09dc0388665258a4a046d3876c807300cc00887e50dee2c5c6f880390c1201bc05d844927de207a05dc609006600443f286f71be21ab410a865f09a619e2037c01122e100e60088033162e264c4c2803300221f9437c897d131600cc00887e50dee261c4ca803300221f943638df10072260c65b899901ce265a01cc4170072265401980110fca1b1c6f8800f1fa202ec1f0806f12fe2c544cc406f932a105c7e8800f002200cc6f887e50d8e02eca0b8011006637c40078a4b14d6279458a806f04c2273205dc4170176039c4e68b6b13c9039e79090928177098405d8a4b01c71cdc1ab40bb8a2e43f44cb406f80221f9436381e70efe342a01cc01100662c5c59c89928067004401c803300de2da405d84370f561ea46d3876d101d02ee03780110fd20bb416a87e516d62da401981970072264400787030f3e1e743e48da7005e192c0778453130207dc4c9406f806600e4008806f0f2e1eac3d48b1f1b4e00bc01586a680df00e400887e500de203c11b80bb0f3a1f2493e40bb80221fa43f2803300721c0c177876d00561642037c0110fd21f9401981970072183c6d388090f4e1e7c11a870305ce0bbc04080bb01c625fc00887e90fca00cc38182e7248a1b1c0cb80390efe2644085806f130638f407680e6821700443f487e500661c0c17392450d8e065c01c877f1322037c93f8f1301cf19fc79689291606039a071c00f0a1e14e429b9149244e191a05dc0330072369c3cf81970c1e00443f487e50e060b9c04081b10f4e4914118822b046a202416a86c70efe26442d280bb24fe1dcc4cc80e30bb2084418e87f912e624b444d89390cfe49941ed80e71d8a0a42073c25f0b7a275410089d881c749144c4854519fe418205dc0390f4e08c43cf8033032e264400787ef01be178464283e100de260c1a58245062602160048aa480df262492282f32252265c4258abb130e2fac4ca403380de25fc042898300221fa416a87e50d8e02ec07180390066369c3d387ab248a1e7c306860f032e1dfc4c8800f16d6411407383e1043e037c1748bab0e66042c08f8803190a177c24a81471d3a14c43ef825d11623cb445283db1d1e50141ec8993081e43f208fcf511a4613a2042c0110fd2038c01c80331b4e08c43d588090c1a183c0cb800f010a047c822827506260c6c827834723a6002427f864d028f10fc6b6408580de038c01c80331b4e08c4404897f00221f9413a8313068a0d1c2ec82591e6501be00887e905aa1f9436380bb007200cc6d387a70f5649140cb877f1322003c0428145028e1f6c2878c49126e073c037816d192d073e0078197028e143c14380110fd20b543f286c70176038c01c80331b4e1e9c3d5879f1322260c0e885db03fd051e04280390066369c3d3879f1322051c4c18261132e31d44ca4147850e047e00887e90176038c03782f081db1ccc3b7927e810b03b44a28911023e264414380110fca1b1c05d80e3007200cc6d387a70f5649143cf82130be2065c3bf800f1342269c4d489b11366145c83f905515d21cd44da847708f211d40ee82f300de037c4ce825f1096219c72f825f0a2e0a1c09f8147039e2b5c446883f1042009c02a808500da21020eec98303fe16945f040ed93220a1c00887e905aa1f9436380bb007200cc6d387a70f5649143cf8197001e07740a289a71352145c076885100de161a08fc0110fd20b543f286c7017600e40198da70f4e1eac922879f032e) (q (ReplayFast.packedGroup 6 0x130c264858a86ab0d048cc8e2486834e6c3ff41eb801619cc0f5433f84163caa19dc6550122022c735847314e90c9e1e0808a85bb2d1c19341318dee04c4332869d05ba1a6a193caa3132d0ba6384812d0d810b7648983ff07ea07aa16ccab5131d0b165f2856507b618b41d18eb68547199464a875b053b23fc34d8d2f07fe0fd40168ff903d506b60d68be8851b03ec5ec423b895e119a0d6c1ad12e508e62b78b6d151222fa01cc56f235e157407d803884670b6449b41ed81ea001a0f5c72b0e5e137424841b5847629420bfc239192d04360f58f2e820b005408540ef85d60d4c1d983bb01de3fdc086403d802205844c5817f020a07b401e809b1302018c0bf81b505da003c4cb898f132a26344bf87370be60a720dac03d03da04140bf898f00c605844cb800f12be29e404d84410d4a372c146409b8b2a0b9c04d8cf282ff018c08281b502fe263a0dac7ef03da00f43bf873324fe37ac2ce844f0fc905fe01e817f0642003c031817f020a07b401e898d036a08cc4ca41b5836a274a119cde10be61104352877f0e1a099c4c190a70a2e08cc500417f82fe25f214ec25f0e1908ce2b2823282ff05fc007839b00c60a9c4c78e93132e090c031898f1302003c4ca898d0f0a1e0c39b8c6b0a2e17cc6bc89790e1a11e4417826b04d22fc453b428d9302265439b8233131906a601680290bde3e2a0bfc10503da00f46268395072e00bc71f918a80c707b401e877f04561dfc01e81ed02c204144cc828d10161f94406857b01fa1f9c2f7802d09be3d248c5806309aa19bc0c58b4f035231b4234817f1e9a102a146c10503da00f43bf86631bd610ac13b42839d6e4d7448142779016228c40642598af647fa122ca15148228946548a38820b0584082898a846717cc699870d1af225cc1358269120a370c2a54105820a08cc0b0877f007a07b41228999001e26343bf803d132e07b40b08105046609144c38259131e16ac5514259801e25dc491898d03c6263a122c00f101620341b480fd0bde137c7a48c6d0d86193c09281670ed626144c0897f04be3d3c80f42338efe00f40f6822b901620341ca80fd0fce00bc16284df0d85084639b8d32820b07b45a7803d03da058408282110cc61dfc35f8deb05d608ac85784df179d08ae34f81231c35087e26f880a842300f43f34105843e265c01e898f132a26444be800f161e22bc08286530e6a08444cc421f9766058401e800f161e22bc0fb410582c2265c082898a842b2abc4bf4213930e27b44c841d191f225cc56041918ade3304354853a82c307b401e877f0fca202c406831516ea33b20acc011001e0b741768e75170e2e140b083b8807b00f40f6404d8b4e168a01ec6eb130e05643bf880d101606446748233205602144c186eb0dbe1bb40268011001e074401e92df089626144c6821304ce21344ce89df13ba1b644eb421382b21dfc406880b032233a48158085009a0c540e8803d05061f7c6cf82330dbe4b7c00786ed0dd600444c68213009e258c3f187c5132e26444ca873512fa263c36c898884271dfc406880b032233a48158085009a0c540e8803d050619b43ef82330dbe4b7c6cf86ed0dd6003c36382130dde4ae44cb8157131200443bc8991132a1cd44fe421382b21dfc406880b032233a48158085009a0c540e8803d05061f7c6cf82330dbe4b7c37682a713061bac1b48011001e1b1c3f182130f8a3ad43bc8fed063a08544cb928904861ecc44589fd134908561cf88c311822314496889318f6166417c8995132e1c1c60142138fc60a7419d87e10d6a15720e8c1590efe202c0c88ce92056021437686df009a07440fdc56f16a90746008800f0339064637586df0dda01340ac877f101a0c544058011001e1b1c2f7819103ee07444cb41f79442285c50f89a3143628545e589d5137a077628b81dc83cf290c4d58a53149e27744e285170e6a07763298a9283a305643bf880d062a202c02686ed0dbe00442f7898b0322263c082c995132225f4008877f062a202c2f7800f020a429c4bf8631130904160c2878509e215a425d877f101617c44c18c6d22520e6c4bf81451df624a4498893311422244491828f063a0c9c40185a50c5e26340828517011e16320b0cc891a4605820c8c02d002204945d5895b18da3694401880113e60bac0b0c20912c901363bf83152776202c67485f1001e1b1c0268bf31dd21bb417392450fd2158c0b0819102ce079c0ee89930f0229240e88a3c83cf28845318a4b03a228fa0c8c273183221b403e8675192505860b0877f101a0e3c40593bb19d2260c2f8800f202e09840f38a67149628fc923851703f501360ac877f101a0e3c40593bb19d20e141b485f1002201340fb821303da260c35286df1c5629745278a391436271c0ff85490b4a0644463421390164eec674801105c62dac2bf8dfd039e1c0a0fbc6eb0dee058652c8a5b0f022972026c1590efe20341c7898310164eec674838506d20c5433b81f70dd601341718b6b175615ec01f90bf02c2425c03e8b08809b405c16f8261009a299c4d88a0d028a090c18f88b8809b265c3c089af009a282a0fbc67710164eec406838f130633a41c283690be2003c38181f7039e07fc2d28995042628844d189ff009a26f2109c99512fa19dc10987350b92292c5078a3f27e6257413085171136) (ReplayFast.packedGroup 6 0xa9c4c5898306d6099c2d3863312fa261c61c87871c6a247c4c9877f0c51055e3bc8987131226440ab898f0b4e1a32353c9890813264432884088d471c0c28d81fe82230334088469ba0120e7a348c7351df631d449485170a3a147c581894116f605a40fc8dc08d0b194461a468384e64bec60380d3271a3a7446442398ade08e430087e4850321b414042338ca208cc61d467984ea19a40aa8ad30c7e3684409467597de2d8460544ab8d9224dc4a78b7b1176127c6e0442b8d921944458884b21fa219c7968937129e251c10b83bf10de22ec24f868f0219109e007866b0f421afc35e842b084e12ac337c22d0e1d182616d893d127e21a4442882f0ee9062e304818b285d18261c280111bb112c61c78aa0805b00443cb8c8f005a14121eacb411c460bbc38141bd8ade0044007873324fe06f43d287a7005e33a430491af207e22fc82d83d50b46360c9b8915c837b49fc3998011001e12c40de856f096612a445f853b0e52360c33892b8837b06f482f8a9e8cdb1eac7118ce90d6e46ba32fc65f133647544dd465f8776253c30c87388c9b00b4409402980520e4c645464b8cce4dc2324ce370cc61b7c57945918b2229522c1c737128a25cc6c585830fe1191e06480f28c7f1994038869c8c7b28dc0d68a3e806700cc8ab4521863a0c8c8ab898300670e3c5bb803316b10526355908d029111860ad86ed164a14845de803708c206e231cca510c6628ea31bc9ab0c66269a31aca53147a18ce2f984c08c5f45944ac461d901e202c1c9879d0ad906ce5288a55135606cc96a45dd9316003c2ee4619948a30144d145e394320b1c52845d189e228720ebc0870872138439440ad8bc632242e88aa7015a075a086c7811b16338471d810d0f75117e373879708be476a2fcc80119c6175a08ed42f161e0bac5b482250af61c0c7f18389023a17e2250c1db1fd90896175801115063dac11284a1214d18563a182431f85183e6568eef1c7112c681f8cc112362a7c4b8932e844f40fc2588cc0840b113410241bd8ade40fc6b285ec8373039400b81a182b61be417681b9037a089c2909001180e06820c7c939120a063a0fac38f1e7e07d407d80f711e50ede33286df0c1e32920c5cbff176a00441c283b681471b7c4578b0f1abe40ac051818b216a4942307c3e11fc5155600880a9070a2eb458c880d1bb233a42aa8235172513f636d87352005028e33186df01461b046748bce84ff2f4427e42238c062a92016c02d005217ba08ec4db09be09fa08dc11b023a088a15cc7db1606240415c41cb8cc621dc34e41c5839607140d5460da496182e2b489868963252c48d427d84fa12c2269c90f25363f22237d2b91afa453a235c40108d611bc269907b174d1826478891a8c0312cc77e80388a0b202c28284d523b517f613a8aeb209e3fb22fdce6d08f901be0378f028bc31d044a64105922a02a45e981048b8317041fd8aaa8bbf00444c745db8022118c054856d21ce0c522e0caab24e21d7a05dc0bb13c916f63708af68b67040c08085cc8b6318648a145a380422d4a2d0ca1b14123dc46418de28413034c84f40efa35603bc5c28209191116661c788cf16ed165695c85388b2713c44c34591922e28fa2c3c9970b0b13c46c48c048afb31ec6028996840b08148d6801687fb198c60f8f1d07f915b62f7802f25da203a2a2c5451341153e2a786d712d1153e4d986cd14c5151e587897e8a8b27fc36d8a0e895f261c36d8996835f100425b84af035e3a1a170c2e11d19068e3318bf90f2e068c36e84d3133d05ee0bd8d58806f056c82382ed165614cc01b42e18dea0b843ae453f8cca23fc350452d93721fc2292c25f262d144e3c488b6827f236446a8255027e006c04488188a0f164c2c78e270b5a20ea261c8bb1ea62dea15cc2b90a9d02d644a8b470f4631ac3f887f50b1a162c3a58749016a0f1c2618e1286630cc428944ff9382145c4e144fd9c0a1be406744f98bc63224599877110010fb61f68a3a89ef2c0c54587bc89d723d4480924a89d329740548a5e89b325ec20b897d16725062264c6f10ece1dda129c7d123c2094a258c2cf10be0b2a251c80d0636128607b8dd0872f2c2484d839700f912564ed89df13ba267436c89d489231f9c3f485750e05123e0078b8688ff03cc2ae416b82d605d44d74473901a202c9408ce8844b0cf413a8f6b044a33a21f8c61705da056c1f88077259d11961348c9a88bf1b9c5e08229169506d60da89c488bb2994559937288b71d844e2445597d22642225c44b13cd114e3d1885b105a263a227c54b0506240c4828615168e247c61b8a1717d2286a225d0d313bd09de376821f8f4219ac35e821f04ed11262e08dba887f031c29e840307f63d4490f41d98df6056c15487df03b110de076869e86f709ec1bd440b8a221bca203c3f30a6d0ffe33186df0d3903a664a80e90b361d6c34d88ff0546129c9508c8920d903a607492cc87eb24a44b686810fe604dc18e925287e31be43ae43ed8ca228e21ddc00f077626321f0cf4911450eee00883bb078716ac4c743bb968e318a1dbc80d1b9a1e9430943b1957205bc68843ad850e0eae0c2897c874725ac4be439d8786396a1ccc4a309421fe21cac3f3213e14ea1acc4eb0bea18b211dc56d1da214ec6b280152572008c212823a815f17dc0574357883e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c36386f70dfa0e2485f80b7026e0fe2058c5b9071a30e2049c2e50fce3ba437e818a810714442dc8fbd18b225cc4b6897711f22244491852b0a52162c2c6835907ae30e401a83c101ba0fbc21088cd10c22394421809308fa1e140e38c68807700ec0338b1902721774007898d131e16e418e80b1016e4cfc93a8b7701063c44448899712da2fa205bc31d001e26342908c07026e0fc2058c31d16321774007898d0a22263c2dc80b7123a265c0588c3911ea22442c6808316ee260c99f832305c624944ff40b7863a003c4c68b47112a1fc42c5858d0e6611c40418b77267e4d5c5c48c070d2e14fa058c31d131e16e455e898b0aca3054027915712fd00ee09c80670bba003c4c68511131e16e47de897312da25dc47c89051122248c2c68997187202c405b884f007604fc08d82e3124a261a09fc6770bba263c131898b0aca432c76183d7084102de05886770272019c007898d1f7a25dc491898f0bba16e44cb8c3912e6241447c80b70236262c09dc5651d6e0f24721411b938226f437b82c4816f003c4c6898f0b72019c2ee851102721fbc58c8fbd12da22442c583cb12ee248c4cb8c390b1a25cc47c852305c62e244928df31bf60d844ff8a150cb2316429483d7006a02dc2a1821c8163263c2dc80670bba04e4007898d1f7a265c4b9890511f204fc05893f7248a0fb41398b890aca392460a942100d6013c97d81a5183102c6007898d00ce1774288898f0b7204e458c8fbd12da22442c6884f007604fc2c58973125a0acc291817105c62e2436380b10aca37ec51d8a391cb218f43a191050e9a269c0a1813b0782022c13840b18a2216e47de896d1122163401d858b12ee248c4b988f912ea3164295852906b20f5c05880dd009e0f0495f813707e2015c804885310c223944218817012611f43c2836d023505c67de8977124625cc48285b9138226ec4e389c90aca39245c7868904f2217209fc00f131a019c2ee8511131e16e409c8b191f7a25b4448858d0b1625dc4918973120a23e41438997187205c468e884f130609741c7837d027d05c61f685651d6e390c73f8dcf079104fe28885b91f7a25b4448858d0b1625cc49c892d059a0b2c035816702e215ac2b283ed147628e45df8b790e9a06b41e3813f06ad0a26199927514160fc43a18651051244720b8c5110b723ef462c897312da25dc49688f9120a24e444889230a52145475d8fd50b1616341ac83d707820fb451d8a39177e037412a817086fb0b9c1c44139963207d4033813883ab2d5c4c8413996d6260c2ee800f131a263c29190590fca0b7c37e8dcb02722612033c00f131a263c1c08b1900ce41643f281f50dfa0e845b5837d1305019e1c08b1900ce003c4c6898f0b72148c0ea8e5907120b8c5c490bf0d8e04dc1f8852107f3508428143f1941e28240d68a0a8713003c4c6898f0712283c5048a0b137626840a281ac87130b7c007898d131e16e41c38973132e25fc19989910f9e25f21c3cd330fea31fc2a9927483ab019c0ea43218b72283c50489ed13fd07560ea832086fb0b7c1be438180ce33744dc85750643003c4c68511131e16e429187ef03a220b2071c1d108a5019e03380e30dee0c82071c06701c606de5ff898481c7019c1c3898f036e357c0718a0a836f0e1c01e800f131a263c65c81b714c6287412b8a60836f0e1c0dd40e39c5e283a033c52300ce0b5407183f10701038e4c7852300ce0b5457a8eab07360e1c007898d0a2216e43f782df1326109c37c83f9130e23e40db852900e219948444067870e148c1c480670ac61de4145897f132e264c4be813101c50e2629183f105c60e06a0f838109a5019e1cd85230fde0e2413d838f00ce109c1c7827b001e26344c785b9218a328c28686670be233a494d92ef05a6020c1168f111a263cc2213c27b070e264c1eecb9503750e264c7839b070e16e44c1935b132625d463d899707120b9c37c8d2d130e25fc5fb8b7f076b26541d9c1370c7d0e261cd898f001e260c4c9898d12fa0df4098897f01c7038c4ca4387801e26344c790591be2371c3788e89198a1f9c2b182d503ea260c1bec97d130e14442dc935b12e623e4294908f07ba25fc5bf85151d763a0209cc97f04c204e20fac1f5167904e628885b90a4621c4199884512e625b4538897d130e014c47c8891028204e48478a8f0a51015e288897312da25dc47c8891124614ac2c6901d006a015a059c70306fa1f82049c0350166024a1bdc9d519f2277a196c455132d04c600781308583294452a89ab0da2294c01e87370365057613b842681cb429c1728b3d06f62d7427190f2817b14445938b47112a423c29487f518d60f7405e883b106e207447284c480570bac84587e7283e039416082a901c21a5c1da815d00b64aec6bd8da5004600ac196850b0d2a12e2072c2eb0566409c07082b102ba03941c38389279a470a072c80d1efe0eca070ce9d003a36c2068c2f30b4e0acc29187790a220e6c070862906d60e6c13382f312fa03444bf80e51332066c9cb40e58566148c094814f0dbe05b45f6896081a325f44c3839b0f5e09240688999118a04a463d803d1bc503861b5839b0f5e099c17985a70566148c3bc8511002e1be40728987034213c4648897f063e2cb402a8e01011a26641fc8ec107762b0c47c80e10bea2304847869a8c53) (q (ReplayFast.packedGroup 6 0xcc02683ad1bee263c2918eab17fe04b4007898d0a2216e409c8aad13060ca478f897d130e26544c0805500a619649ca8445099625b444b841307323a0a090c13b025a0424019800f131a14444c785b90a463aac4c0825f027e25cc47c889b10a204844c285291d761454863865b0df2261c1f28e8112f904fe2dc814c827704b40848033131e16e437b8981024225cc0a6412184be00d4007898d0a22226c4288985218e19641da411780662602084c121022e00cc007898d131e04b409d89910a2216e4328813f12e62fa44f28a2104be042209fc51111f2214412f837a827704ec2ea804c827704b40268117024200d4019800f131a14444c785b90276277c6fc89ad14ba3e0c52d8bff21da0a24504890d130602143d38cda827700cc007898d0a22263c2dc89970ca21d0c0d68525223904b601a89928243045c02680350066003c4c68511131e16e4096812102732ab4675412d801e2634327924517fe2e743c885f119d20214239880d045e4cfc39987310ff211c47854121801e2634288898f0b7221444b98c7f155a260c19487f9036e26e208bc04d0a8200d4019800f131a14444c785b9136e27249fb89c701c627345568cc5225226f4084c56b0d19038e28885b917d227b43a186c9035a25cc4ba8b47223a418408b893918f6085c13583e307d6001440c849f095623ac53a87810bee11f46bc404d806600d4007898d0a22263c2dc85231302264c4bf825f009a038c4c881570ca21c04428897318fe2d344c240e3809a25fc019898104be262c01a89930a46372c2ee800f131a263c2dc86771abe1be464889850f9a31fc199841714e20ecc09f404d92fe262c01a8993006626042918dcb0bba003c4c68511131e16e44be83ad009a264404d8659132a04c42bf89871be231844cb409b801e26342888981132625fc4be83ad009a26440b7825f053622c43ee8851109e30a42658903122223d420b92490b9e162c28a8ebb0262126c2108e81132a04840e481c30355013612f829b0ca23e540a288b110961f7442784cb083a21fc48189371576228447a83eb0b9e099475d81f2806b042404d80e3006605744dc80350a4601346e585dd001e2634288898f0b7241944b9897711f2241449185290c5a0f6c2739041081e2adc4c5410981c601342918e0081c7026c4c786e50dd6265c062c5b9042502ee375857e81370edc36f80bb0f3600d4291804d1b961774019800f131a14444c785b9025a198c2918dcb0d3e0554371840f0136262a05dc04d0a46031436f8035002a372c2ee8033001e26344c785b912fe02ec59388f9123a25cc3168c6309ce260c30381088177198c4bf86770a46372c28885b90a5226041ed825f1316167427a87331206247409d911e806b01342ee8033001e2634288898f0b7200d433b8d5f017626144bf8c7f1302262c4b9897704be23e448289230276214205dc79b08c100d613b86ed0a4601346e585dd001e2634288898f0b7226e405d828715be2c3c01e852d1af225cc4ba896d12ee23e44a38891124614ac29489850b1a40744cb83d70782015c01a89951322214c42b8ae9102e070c41140bb84ee148c0268dcb0066003c4c68511131e16e45a78985132214b44b988f9113614ac294898112fe4e84863404d809a263c2918e5504ee02ec4dc800f0fde16e468280e28177013437686630aae01346af866304ee1bb4007898d0a22263c2dc85230fde3aac68281510176042421983d9025b0f6c29480d191f225cc4cb906f132902ee019800f131a263c4c18985132e03444c0404d809a1b7c05d404d809a2a045ff8e551372263c007898d007a265c5d98d0f130d02ee0268bff0a46263c0198e551d562c3c4ca866302da2bc48458405025a048c4c3897d0efe1e5c3608997081e41bc27886db174901360198e551a0a003c4c6898f0b7229cc67b803d13064d5c4cb804d12ea31ec05d899501a21cdc4ff85451a1d01363f785b913722ecc29681d112ea013463d8618825b198c4b340b7825a481a04dc4f512063ada03cc5231bf61fbc227824480771bb436f803d0a5a343436386df13721862019c03b0066062401d803300cf01e4033881280f31ea43d58079005e1aec7ec8d1b0ac101de2e38ce900ee33bc3d4806680ef0b8c139814716b2426c03b878a80cf33bc21a82c90ac100ce01d800f131a263c2dc8523016e026c7de87f1063a1ccc09c80670b8e301c0198ff926ae1e8472b4067931e16e401d8523016e026c09c800f131a1fc43998fbd063a265c033935b17d20b9c798927512260ffa09cc7f10e66120a04dc5230076026c05bc2e5163236fc2bf409b931e16e42918dcb0bba25dc491862d09ce00ec04d89970dca1f9482c845f0afd026e4c785b912ee248c2918dcb0bba262c31684e712e600ec278800f131a144447c852907b6241475b8987081e1bac04d904080cf3ef49ad831d04f60e3c3c68b768077019c291803b0afe024c22085630bba003c4c6898f0b7202dc17182e7027219dc098813f029a4d6c0fa92fe827f14442dc897312da23e4448852b0a52264c4ca858b0b1a00d424d83c10cb21084428826312fd04e617382e30076019c291857f01261774007898d0a22263c1c481f51306261420689930a8634744bf411b90a203765688992816f019c291803b0afe024c4c785b91dd2) (ReplayFast.packedGroup 6 0x153c4b9897512f223e463d882f0036188c6c8401b8e8616e42958449009e20dc80482ab10861f043dd82d50c4e08841d24013806a0134001800b000a0c8c4c1831d0be215d46908219132215d45af864b0dee00542568429005e19e403a855a800b01340028275131e002c2a08003006a00cc007898d1302264c015899107ba00d4005804d0066263c007898d0a8226044c9802b1322185c4be8005044a0a9c4c282750882004c39b8b951329004e0b782430da214442dc852320ca35e44b9897512f2006c4408c7b105e067c2898bf10025015e4ce802b135d01560f68318805719440714005931e013401a80330a46260c002856316d2158c7558981132626145af8323121a25f200dc4bd098e31e2002c983131e002c001804d006a00cc007898d0a221fbc29185e70b7200145ff8b0f16d20bac01e86c70aea006c0588585063a1ccc4dc927727ca15dc015401b93aa287450f82670e6e196488e40059306263c0058003009a0a1c01a800f131a14442dc8055187218b41ac84ef00b625cc4ba896d11f2251c44885290b1616345d183c10122023c032874300ae0584382847d11d6001400d40578a2216e44b688910b1a02442c5897311f214a41e08ba300ae3d9441b865711ca1d0423e40578a2216e44b688910b1a02442c5897311f214a41e0832b000a23ac23e8be1232d001633b85b90a2225b4448858b12e623e429483c110b2001402b813d07e101961e083ef0842233446888e51086006c23e878503821d2c31d405b931e13bc27389830016000c02680350066003c4c685b90a461fbc0a5845d0fe216fc9ec8ee113a627fc3db87b11036185c13385750dee48a400a82a7134211b420783b080ab144448f891d11f22d1c44a85290fe24d5c9ec858b07b61ccc238853e8017262c4c78033006a000c00589971306016c02a804d05da148c6e58079131e003c4c68033006a000c2ee89970cee07640ad831d097e193c041405b80f201944c7800f006600d402680030bba002c4cb8983050e015402d86f700e2199414e863e80f301943f7898f001e26340198035009a000c2ee800b132e260c14385231bf601e40dc89d100fe28745058323016101fe2dc8c61017227fa03cc5110b72148c3f783210b7602e41224065809a2da4587898f001e263401980350006002c4cb89830a4615fc37b80fd00ab26044c9826722422642005c003132e002c02682250bba00d44c785b900aa0cbc5014055806a264c001800b006a015465c85231bf61fbc2ee800f131a14444c785b900ca02c461c8335123e247449c8361016a393c05e40658016261a02ac523001637ec00187ef009a089413a8033006a1774007898d0a22263c2dc82ed0372102c19085bb132e30e41ac80af048a01e42258a1b08362fa43a1912108ca25d410b88468017000c026822504ea177401a8033001e2634288898f0b72148c02a803d00ca1bdc6e5800b0a5614a402783db00fe3a3404382dd1205021e2918dcb0a2216e43f7899701a2247c48e8939016a3f740bf407f802a41148b34065800600f401a800f131a263c4cb85b90a5a25dc49185231b96264c4c28991015e1b24061899480ab0154001804d044a09d42ee800f131a14444c785b90a461c146c180651b9601fc07f852b0a52013c1ed82ab1fda0abc822802103b6083439684a5010e21e417f40ff8006003c4c6898f11f225cc196406588f6013202ac04d04ea01545ca80550f4e1e9401783930a46003c0268d830e0a089413a80330bba26344c7807f03e20c4c03284a080ff148c6e582f30a2216e418e904f0fea125c4b9896d12ee23e44828891124614ac29489850b1616344c58ed31d160f0410e40658222019407f807f257503f64ec8a3b14720fb407140558efe000c026822504ea177401a800f131a14444c785b90a46372c005852b009e01541768207055a0c7409b815b18b20fc40808995132e264c4c886c901850156007898d0a22148c6e5898f0b720134005852b009e14a41ed80030fde00d42f3801500a903462918dcb0c5a262c2738c1d1d6d01569f782751bb215b457784d709ba11a423386f70fc61dcc21882aa8017000c068898e8007013401a829f00061bf46628015161e045c13a861d1a0601540f880fd209e0d1440684a30a023c8c3c881e5096a002c6c78468822f01340018cc50bba1bf4587829f050e00d4019898f1306016c5ce8791021331b422b876480b716e402d89731106261202dc2a7114e50144c9933d130a196413640559a06187437e87651ba213ec8ed40038a46000c62e805b00aa3b644c7405b80061774026829f006a00cc007898f0b72148c3f78b9d0f22203407e876509b6042439987591a921d5c02d8d831b362bb42fe405b8fbe19cc3388d6300b63e442fe92c482132e7426a84db0f22203414f87290e5a091c33981fd22b208941294055806a148c0018dfb0bba003c4c68511131e16e451d8a59143a13ac67c4003809a0a7c01a800f155a260c0018b9d0f2243b4674880d052a08a4117817d1d2a1ccc08b899304ce1022001c04d155a260c14f80350066003c4c6898f0a46000c0be92451372125413386a714b226bc36c8a1c800700d44c9804d217a0e845568983053e1ebc007898d022e25f44c28003286501364bf8109009a04b40908bff1bee06ec08481211abe))) (q (ReplayFast.packedGroup 6 0x2b40648ea5012a0c1c6bf80a181422a6a064c1db06260c5c3ef8aa5261a2a541e9847e815b15bc04a80470e3202b438e8d7726e24c2418b80c900462a1c75880d71d3e14ea06bc56f079a00442ac85970b45032600e9007069100e61f983fb079a00e2056c4b718b50256023880c810335fc021831a80fb12dc254872c808f0d54023830f1d4a0c346bf8043172a03d454d807d001a4aa456980110bda12048bc872c80fb14e429e857b0495011e752804680e726ec4de8de31335011e0238d7f061619c40398d090e6101ce023848b15a5011e9848c3f154a0dfc023800f131a001c0088393072200bc1aa8999078626644c08073009e01a44bf4073a5de02042d8819080d30a5c4c240578ade2e2a023c2751afe3a949b8847b18464bbc07c80471536015c0ed83011fd9015e6a8872d22f2413a023c7271aa2413c25484a70a79001e007827b071e001c1738a9d02f20b340238c8b01e600740648570808f0e3c13d800705ce0b340bc8d7f00e62a6c4064007871e011c13d8057000e01a44068b3d19120d5427180290696074c0174069800e015c1c780e5002209ec2d1806901ae034484d8b5901e60c6c116818d1562322a034c38f04f63cc45bb80cb01e60b4c116818d15620792003c05700d20e3c0728011008e09ec05685a300fa38dc04a80d116ee0d94065800681a3035c1b34095871e09ec84d80d116b101f6695867303c22bea02bc38f01ca09ec09e807d012a12c46958d3103c22a6c064923316b209bc02b4095808e09ec03e813d071e039400887e115622e54a10811f00b6330429e857b012a417c0c68d5b0b3101f61c78011008e09ec03e87e101f604ac94d83d1207d04ae7f0831b1e82322c65a864c81f7011c13d87e1027a0e3c072801116b2047c660853d07a22cf4406825b1ba101f6034838f04f638dc03e82d3030634d447980c906ca001a03ec13d00d20e3c072804704f6034484d811f01f6330403e40fba7de03ec8e040d18256034469a413d871e0044023880d167a04f41aa866d0f5237443098ce71d09050e4cc80a90a9e13a452c86d1135904ee5a38d32825334cc3f989c50666281a061cd4717620c5a034c38f169607d2023c0bd0186011c0618069002209ec71b838f101a2cf40148dd0818b169c4c440c3959e0e3c1a080111f2e04ec65186730ce2049469280c304f61c8c06240c3868209ec97780cb150e33542f4830306122b64169872d01860632034c0690252050a09fc6710e3e003418c4069828604fc034414399ee011a034c125194604ec0088f9704f62ac47528671253620046f7834d15b201a4977830306120b4c7e3872c827f328c00880a91f2e09ec09f8d230bf2175c38f8f42827f33dc09e413b817a0044025813b027b0d04023413b85ce0604861412d94aa281c52789c5025a294a09cc6eb028e221a096d1e91355048649c8541031e0b1a02ac0550625011e0548046822f430484f88c8822b09cc16790a51f91044629e843f08061a64836410f8ea61994395922b0e52134490c40e78cce039a07fd02b19d103f68158b7319b1038e27c91f8815b1794056402981ee00a2041c38505a203ec04140e1880e1652068c647063501463288f0d0292127402884f2818b0c4c18d834d01e5030e13d8231046a06fc189864705a502f64c48003133102e663685da816b08e411340b1968615bc45f853b054a10da057c0110152042c2bd8401018e14da019c6e50f1e19bc718866b16da2d8c2b7803315c502966c581f908f20432043c97312da20c4448858d0b16023c048847908ee2144330862a8107398c5d6407f801e26a203cc17506e20aea03ac4750b5e162a032cb270fae4974294852b073a0f9454886610cba298202dc11f0a7214ec25985ed01962afa024c40307f61004007810f0cca1f840eb804880af07846958d5b03d501365378c3e806b000c4c44033814a2092015c2b105520384813401b91f2264471e921680270e8c4c840058cc61b7c08a40038022000c0028996801700f49f0852c800b002c00d8013000a17c44c7804d006a00cc06280710cca11ec3f09027005615845ec8ccd101d00ae82d83cd0a7d006e4ca8003007a004c4c7800b009a00d4019800f131a16e439b906f12ea31ec91d801b143a27b46878a590c2e32e200dc98f001e263483789731272004c0058541009a00d401990691e0600ac50d86171345004e00285f1131e002c2a08003009a00d4019800f131a15d45af8d2116d2004c50589d3134200ac368816f14121bdc00a84ad172a103c01e8a0d0d5e24e42c14013809a002c2ba80050be234845af898f001e26342fb85f5000600d401985b900261fd44b98975127231ec00d86f7002a12b42078b95007a26544c987370a2216e426684790cb22f144ce911d0d6209ac562401b931e16e4007898d0a22004c3fa897311f20134005857516d200142f88d2116be150400180350066015c295804f132216e43fa897312ea31ec49687430a9e006c313805b05aa0ab409b8afd13c20b6c4d7405b8b721fd44ba8c7b00361d0c4bc882f0a461fbc1d393410f6a00ac2e240578b721fd44bc882f12ea31ec31286230036277c94489ad05b60e9a00dc7430a9e32b402b4013809a00142f8800b0aea34845af898f001e26342fb85f5000600d4288831d066e0cd40098be90e86) (q (ReplayFast.packedGroup 6 0x240038981007a32e405e812512fe264c12f80bb1462299c4d985111f0102ee4bf825f197201cc288814e8157010c053409f8086027c053c08d0179027e57a80431f2e26340068009000e26041788125002226640018a2f145a26945148099155a28c204cc21118be3c0a032c6d100ca1444039c0991451019636881b50132169c03280731bc6097c7c18a1e80cb05bc368824305b625444a78881113624e40cf8c3b1e061abc94787d91396111c7da8064813328b492e89a514020ce450940438ade010c1fd853b1aca199c9b8909e80874314021404d8ade22d2021c043257615bc29d8aa50d66388a021c56f001a2bdc2ae84df018210e2006c00d0e6601343318043013e054a026c04d001a1ccc00489b910022662026c00d0e66010c004804d137226645a48aa680f31cd44d8404d801a1ccc04c80790086198c12c86df02a61a7420183fb067e082c0af919f154e072c0688cc0801b0034021809900f21922006c04d12920032026c011013201e402185230012001c4c0803d19ee02ac007898d0a4e3784026812d107a2ecc0fb80bb0ad2145c05389510b0a226c48285a50b5a10442a6880300da0c744c2897f1322097c02c40bb931a2ecc0fb80a7180a011a055c0431bc202644cc8cf7001200f40088079000e26045d9800f131a02ac0fb40ad800e07ea055c0a71a1e011a053c9cd14ce28fc52e81dd13650266008804304ea026419e82eb13e21f8204cc079024a2664007898d001a263c04c80a1801200f44cb943d132e04ec4a7897d095e186204cc98f024a0034004803d001e26344cc8079008609644dc813b129e26444be898519e2265a03cc043001201e40929047006e009456f89990ac615bc2bc89b9001e17744c7898d027616ac4cb891d0129025e50489ff140e283c36a8d0e80f32d3c37680431c4601e203dc56f00f502562c9862c80f301e400780430dda1f942bc809480f3003403c80430dda37840bd866300861f942bc8009035223a405383e11e9217bc0a980f70185025603c8009000e26044cc898d137204a44b9897f04be26344c880859316020628b807d86ea214203cc043122a037c44f8de1131e262c4bf80071302097c004800f131a02a428b8053807a26444cb8995130e194c39a86d51dda212a026c5f111d1010e4c480031332004467b80990086012c1de848d10061ffc16a831d0e66263c0018999024a3e5c0048007130226342d3851113162654026897f1322097c32987dd0996228433d828e809b26342d38511132a25fc4c8825f0ca623f442584cb15764e8434040439312000c4cc801119ee149c09280070085011e0f38a3680870bc43f380bb0fd10086178908a801b1b943cb8c8f1a0631cc52b91db17f21f4c26f81a70d850026008800d001202f2006c00d010a34246cc880e801b00247cb82d90019007650085a7140d0036004800d00960d02006c00d00123e5c00e89931c1a02aa00ec02100123e5c287800d1a720494054898d000e2604352801d137e26ec4e089c5139a1e1c2b289bd02620d044008def138e4fdc01c877f189a0c0403e403993361b441218d7107520f9c49b867d24050076400831d003900862f8880b1a12203a00ec9810a1e09fc00e8a01145600844d2401d81521a9428787ef04fe050c4cb898104be00745048a39149e26b494482d70aca05bc47e824f00a60da41b98371189a2e8420e8f530c1205a2017c25f05ae00844d589a70aca2eec47e8715114a2304481894f00f23e9c5868843201221f462740218ca22a5a00ec6510d4a372c4c7809b131500367528aa9150e00343f08a870682032c554801d0e3a342418b401d950e3a94554800d101a202c18581b115a500363ef813e80130254752800d014200740068047001e002407b880e803b02540068097153500367528095008e001c0728d7f04ea003438e871b062e083c6918aa9003a0fdc1fd8023026a1df40b280d315c61e543e387c30a72064c22c87e6803b082429e400d808e02540728d7f003a0084017853b0a7a0d542bc800c805f0fdc0648022801b15ec007800d1afe025429785ed090a088c27080388043011c04a80e501020076023809501ca35fc13a800d003e007406980d5019a0c5c007880503be1c9402183db07e60fec2998021009a00bc8f286431635013627184d70c8900864cc898d0efe02ac3c880210b5635bc5708a1914a229543a1912e8087011c04a80e51afe00341118d6509c215ec01cc7a108790076023809501ca00741e78725200e14f200ec047012a03946bf8671001a1cbc182801d0af602ac54d87a5087a180c29780d901e2203a00ec047012a0394007801d1afe09d40068d650a7201341ed83f30b4a32242ec8021933226343bf80ab0f221fa43f286c70e060bbc4cb8039004225ca01ccf390251008649689390bc600844ba897718f6248c01c8f0d0e8644142e8403994723dec50d402197d20e1c504400d812a011c0038ea5004200e400680e4807315bc6b2801f007100860568ea5012a011c010802300ae010c06b80e5954a310c98440d78042008c02b80819afe09d484f4043808635fc3388485271100860568ea50ade011c0ed80210a6e330404080c98fbe2a941e7930c8043011c2b780ad01920d2c0ed8021000e035c7a087df154a4c3454a83d3032e17b206bc0470ade) (ReplayFast.packedGroup 6 0x1a436584170dfe010c05489990bba001c4c0800f131a0a7c3f285170252158c4b682b9185101a60288065008602a44cc80110bba0024014867713720e6c006800f131a2d8c14f85170252286469e860c80cb0144008802900ca010c05489990bba002433b89b9001a003c4c68b630a2e286409d89030c1901960218051015226640088009005219dc4dc8055001a335c003898108821b2c20b800f131a145c0328069120624dc6a9917516f101a636586771372335c4958b4702763bac6c38c010a5a26ac13583df0b6a23ba032ca5304a204ec49b40518022010c4c5802900aa19dc0048065001e265c3648069131a00f4291800d19ae001c02189810a2e01fc4cc85dd00a209d401283f51606240430685e280a3145c3648677073604a44b9897512da24b449c812110a231ec4a3821711222bf488286211176097c846849f00a204344e5407f80520024007898d0a2e01544cb86c900d200f40068cd7000e2604179812500fe294c4e2825f10a222c442590fd128a25444528937042e1074670868f1f4e22ec607407f80520024032899700d200f402a800d19ae10bc03cc489130d01a64cb80290cee002493f81250b92001c4c0825f00ca003c4c6803d00aa003466b80430e6a1b2451e8d0b0912287a032c009007a0154006802919ae19dc1cd8007008626042a7801100ca49fc0078125131a20f42e4851704be30d403c89b280cb0034014854f001200f400381b3132e01542918009001a00a466b8007008626041d48637134e26c42178065133201fc28b8be9027635e42d5842b12ea25b44a7847708f241841348947042e2244846810c80cb0024006802919ae0154021800713020ea44d3842f1362148c0078125131a266c28b825f085500a6006899300ca0044007898d0086002403480a916c626640148a391372293c50d813b00af240c6a9402980d202a44cc8043073600442ee806516c6003c4c6800d000e00244c08df10ac6005c04f85172496240c5a3802905c2015c63f897e80af36342d58eeb04be2712014c6f10fce340c02180110c3a2d8c00480070a0a0bc46e8880904ea015c01481f1062219a40aa83471b45027e021898a80d30194008800f131a010c0068009000e00f403489991322027c51e8a37147e1cdc09d8937129e05fc5fb80a11429027e007898d0022019403489991322010c2ee8009001a001c4c0809f0142005c74689970a2e261c367841712fe097c4f790fd14a5028637c857b1d5e24ec20081af1ad1027e007898d07360044032806913322644021800d0012001c16080a1002a025e2bd86f708d501a644f899080cb00440078043001a002400389811326016c4c4800313320494231836900ca491451c89c71bae293c6fc82d721e901960018999024a001c021800f00220024006846306d2265c2ed84bb007a143c4c6839b13020ef446d81b500d2019437b8c6480d3000c4cc8125000e010c00489810c6e269c4cd89b10aca097c32c88b11785016e05480bc80af018407684c880872ab40214055801a264a021c05b00aa010c4cc8125015a015a021c01100aa002402d8043001a001c4c0800f131a025c0348a5b14ba26b404c8a58812f003400480070582281a034c009001a010c922805700b6153c4dc8935129e24dc007898d0fde00442b78055007a001c4c085ab1a6625cc496867f07b640fc29d85a3009e01a404b85b115a6170c00782750fc208ec09980c8812f153c4dc9245012e186470a835f14f9015e02a8009007a016c021800d000e260402b800313320494178849080af28c451689a5145628045e483a880ab002401e805b0086003402a856f0ae615d47cb817d00ae266493f87a3000628c42db8c7880af3e5c00483430bf1015602d8043001a002402b800f024a0d0c86887fd1a7200442fc8c89197a338c1ea8203013e0e5402a88c880af016c021800d000e260417989990006015c5188a2d134a28ac1128379137d015e0088056813f00340038275154a2f642ae8425079a22fa02bc043001a001c7b583d50c36015c5528bd90846157202bd0a71ed633a4118837f044a0c6c1898e9f00ae467a02dc09f0ade030c0048aad007a016c0068043013e004448a8999137215bc9228007014a29545278a51138a1b2449a8b5f126e253c1138a190f7216942219060814b027c48a8999155a010c004800f131a00f402d89b90a46003400389811a6625cc4ba896d125a24e463d89471122032c4e589c7139227344dd821b220a2fdc364908d11760292065c97518f6010c04f8915001a00445568009133200f44dc856f16be2c943638d951c29032618d83652045016e04f856f00b6030e17787e880b7010c004800f013e24544cc80071302097c14389b90ade261416b83331f36013c29d807b013e004448a856f0b620fcc5698aa500b5027e04f8988817700245188bc9007a28a4515800d145a3e5c4c68a130d9602ec4df8d0f024a266205dc0071302097c515800d145a284c3658009145e3e5c4c6924505e600f451885b717921ee44a8894f125a24e442889431c4209541c588bb0a3e0b0c410888d0231027e00689930006266400881251f2e010c00389810baa25fc4c6825f02ad010e02180a7013e02ec0018cc3133102ee0218988815728c41088a28813f0044055809f00862ab47cb898d001a)))) (q (q (ReplayFast.packedGroup 6 0xa0c48283c5123e0f5c6ea8994803702a44cb80371312006c4c8800f131a177c2d386eb0a8200dc00880a9000e260c2878633043e238c2fc8981063a099c03e899515ba382200dc541006e00446e5800f131a177c31989890b4e025400d891e80a7169c2788e350d1626b201bc00f000e177c4c1898d00a602044c08089013e00dc36f8259173e26644cb898703c6249c417808712f9027e0298293010226040298007130626342ef8999132e16ac13b93d912fa25e44178087a1722612040c0530cd6150413981871675014e4c685df00a6158c2b49047130a26544be89870112257c12c899705c62644040898080a7027c0358053236a0282029c98d0a2e177c3198007130626044c289950112265c0438999014a2644029808112f9029636f8663018e1f84088902705420fec5de408784ce0c8c39b85ab010e1fda040c0071306099c3d78735007a33c4040895080a7001c4c1898104ce177c56f802500a5027e43a809f014309cc24981ce813f26342ef8fd5121622b4003898313020a9c6058984811302a403fcad5133100b6372802c80e309cc4b1846f1f9101be5848397050101a6539819880cb2abc5274055802201344c74051801e263428b8011000e260c05489990bba0eec7aa404d9326262c007898d0be601344c38569082e265c4bf80a90f9a2662026c00f131a17cc02689990b56232c4c3404d8f5e32e4007898d130e1ebc2f98d5309e2232c48385a518f61ffc3998d90809326142a089930012260401489970087010c0078993005232e400880bd0ef2337401e804b0e66263c2e58c830091012e00880070ea9010e0148042809300e44c2802919ba00f44bf800f131a001c4c1854913120da42d3917f130e0254719897c80872d0471185c10e0500e6014802f85c6238c6fe8490805302a44cc8035005215bc6f8402981522664001898913262d04014854105c600244c0402992fe2d04178898502fa2aac1ed899113260acc0548999000e4cfc4c188291d2233746554009856600244c580278022003c0038bff0ade00640138915044e168c014807b025e035429a85ed117e12a46c18c230ce24572014c56f0df20124058400980120acc4c58029134615bc5a08e2305da089c37c8601117d00a6017803d0ade0044007898d00521fa471183d505de1b1c07189b1135626cc12b8998805300bc01e856f0022001c4c18267056600a448a87e5168226844d889ab197226cc38182d506d6089c2f28c89018e2d444cd88010416039c026806b0abe0af433a8415115231ec2d94029805e00f4008800f131a0acc0038983133226140148a5314aa00e42d2822680731cdc367832306d6099c317895909da25cc4ba896d127231ec41888bb18aa1a3c17d8413011500a64cc85ab133200f400389830052010c01c86cf132d010e003898306d626642b782b324fe185c45f9147151a246a01cc007130625642be8974805326c465c89b309e200a2017c56f0fca1bfc4be40298e6e18ba006c007017100260ca82b3000e260c004800d0032009c5018a3f121a274418e8e24804f001c2b780270cca01c402487e11aca14ec3508127069e02fc022402780321c0c5a1807b05e24ea461140198022001c5ce8791021243b4087880d0ade33a4117822904963a546b28d48801b00245ff898a8013065400882b3000e00244cc80a9007a003423185db06d24b142cf8cbf030900360ca80a9197200f40b782b3000e260c711870301c60034a038c2b14cd003605481951c461c0c071856f1dee00f400880071306099c159800d00322834a028a1f0e9e378a00cc0a9032a388c38180e30ade3bdc003898304ce4d94037400d8566294c308806e801300444c7898b0ade06541598009001a2b6c05a8984801b003c4c68df10016253c926400b932e50f409d4009800e260c007898d125e0c8c452890d0276265c6f889b8800f010c4c5800d132600644cc80031312009c01c800b000e260412f800916c6261c00784d8804f004401440198a4e00ba005c0110016261400c8026807300bc112897e805f002c4c2402980162614013c043001a00241bf8dd880170144017800b00062664008804b00aa371401380091329009e004800b00062664054803d00a23e5c0088997024a2634021850f001a00a466b8677000e260417984630bb60da425d85f9154e125c41586c91ac243f44288f2d1162212c1df894512a224dc10b8ae90f721a3c54c88bb0232223446b88e71042009c41f841f09e601b404485ff020203aa005c0511f2e2634021850f005219dc0068009000e26045178a2d144a002c0548125002200f451889bf14522f2412f80650855002e0218051144a00345168009145e3e5c4c6850f0052335c33b8007130226644dc8039007a28c43648011145236dc3d180ab00ca04ec6bc842b20c2002c4ba896d1182253c23b847904d20adc15a8175128e22448a0810c807300240148677133226e4028800d005e335c4cc80431f2e143c003898100220a7c3d188ab137d00be0288989002201447cb898d0086143c004800d0052335c33b839b000e26040018999028602a4092803d132e04b42fc883d0b4e159418e8aa71326125c017803880cb11040288f97131a00a433b8997188e02ea028c09f00220024014867700a202a44cc89b900aa003466b839b00ca) (q (ReplayFast.packedGroup 6 0x8ac22687a919de45fc01181ff0b4a009600d803d0bbe00ec4cb40238cc60d42005c01b001e26342ef80111332265c2ee85ab012a002c48e401b815202f400d86e516c6388c01190590059008e054899900361b947118b63043e177c007898d0b560064003933f14da44a40d1899113721fe40428972803b00644bf401b80b600645b1801d0ac615bc00d90591302261c4c98009082e01444bf401d80b62d8c3f286ff0052006e00c85df009a261200cc0190036177c0038983004a009c0178039006e003c4c6801d122a26640de89850b5632c44ac401d803200e401b800f131a006c922803d004a177c008800713063aac00e80230bea17dc01f85a70f9616b45168a13145e28c436587350b9a5044018403f9312177c0138019007200dc007898d0022006c0128eab003a008c2f89245007a000c2888999101645fc60b85f927de08dc363895b0d0604dc01f8a21090e297201fc511007e01bc2438990807f261c8338990803b263450589ff14020e0c00e8a0d1412283c39a8aca8047003c2ef898d018a177c00c8025007200f401b8eab004e006c176800f0082305c363805f0fd22eac01f8023092e263400389830b76018403789970a2213c461c891f123a248447c889518f633e4788858b17461efc52d808f08ee4022037cbcb1441018628889871596161452e405f942628bc5158a310e6a1612020c98d0bbe00444cc927f0f46000c09d891d117900e614f8026806f009c1768025002e1be462081a0805f0064013829f007a006c0088025001e263417685df1a2e305c3f486c70ac615fc6698993248a18cc28b92491919009e00d89930022177c00d8019004a009c4cc802f005200dc00389831302003c4c685ab006a1774004897b0c1a174c48140378032009c4cc802f1b8e26e400d802502fa177c007898d0b5600440148b6b0ac600d4171807100de048c603831d0ff225b44489225123a001c95f806106c607a408985dd1306262c4c8862d0a2e2654414849d0b160c9c2c6402f8036264c0138999001e263400d8007000600640128cb9020e00bc012801b006e00e44c54037804e2664012854100ed00be4cc85df001e26342d58981001218cc02f8986804f009400c801b0bbe001c4c180a9001e32e40138981054e099c0068541132600240178383141a26847c18a0e805f001c4c18267015200f41b5897d02de13dc413894d143e378c533402784e60b8c012801b015202cc4714025804a1bdc1b788e3004e02a45b180bc804f009c0128019003600bc6fb800c805f26042ef8999001e26344cb897d00fa026450640278036264a012c01b1326006c007898d004a148c00189990152009c17182731dd2045402090a5005e09f2013c36f001e263401285110032260400d9245000e260c133884b158e000c4cc802712f9009601286411311009601b8025131100de4be898102de001c4c182670032006c01b836b09ca4cb45068b630a9e00f4999909d014a1cd449b851d0a3e224c4a1905515d207e42c482f505f900de153800713062604133801900362ae44548ac7004e00dc05e4027a48a1fbc054803d028630ea00cc0191312027c00d80190002027401380bd003e26040038983131a1444050856316be264c4c88add12fa19446e940a180360064000809d004e02f400f870506de000405e87ef0286263428880a9000e260c4c08267014217c460d899301572644342897c814b282434289a08143264c043c5110bbe169c00389831302099c0438911123e162c2c6862d132e0d6424c808f1322194442584cb158e0f8c10d85fa813f0274013836f054d02760038983004e2604133801b003200040088089002e006400d8027017a3a340674089931a055c4c94087914e214432893b4804f009c1718019002202063f48cdd0afd009e00d8019000202f400f8ee92841007e00386f705450066013801b0032009400a801f012e0a4c01bc5df000e2664007898d16c616ac01b897327b100de4c080071306229c4c9897d125e261200fc0190d26007c013c0190d26009400d9420803f00642bd801f204e3484212828d1615007e00c857b1b0603840088d7f184614ec149801f0b4614c404e8036803f001c8b78fec80330a4c013801b003e020400c8dc7284102064cc85df001e26342d580110bba006c4c9808116d626044c3899711960022040ccd300ef00442ee89870bbe16ac02fc8cb132d007e4cc85df001e26342d580110bba001c00d82ed1cea0a7c3f48563003d009e00d856f16d6009a00fd3d912e625dc4828923012a262c5318a210a2e458200dc01b003e02a403b803c803f007c00d805f011a1b7c3318299092501fe28385a90b1d017e00d80a9132e017c00f85df1caa01dc4c48987132207bc4ca403b8076254c04a407794e6007a01dcbb30075017e00f8e550ade2d045b5805f00f500ee0bb861880631c4c0e287108037006c4c580370dda1b7c01881cf00ed00c64cc85df001e26342d580370dda01fc018807d141e29cc01d407d9332177c2d58981000e260c4cb897d0336220a01bc9990006388c4c440319caa007e4c5801b806e02f42a080370022372c05480071306003c28785df0c66006c33b86df0cc6166c07487e50afe11041ad86051302007c1338c6d10ea4d244fc8509002a1b8c2d28607081e00c42a589891852) (ReplayFast.packedGroup 6 0x1dfc4c0836b1186005c28b82d7073e08f445992c90122391c89480251322264c32886c9116224dc26140178002262a006c00b00320034010800d000e003c4c6801b0032000400589972252005c4dd8a031342282428b8c7514f6283200bc00d0036006400080071306002c008800f132e26344c088db002e116c4e384ff133600c44cc8a7b007a07fc1ae85a50059005e00d80190002001c4c1800b0022003c4cb85df1302236c1b5898d22520c7c00b8e471ee20e7c4d38637135a090411e8517005226642a885ab121247ec6ab8657067500a6007898d0002269c28b800b135a00640088637001a001c894801b130629ec0ff89b10b4a194c7c74017801a001c4c1800f00360064000800b132e005c2ef88c1118e0eec491899914f6378401e883d03fe2ecc31985a5186e07da006c9930036002c007898d001a01f44c2400d8016260435280071306003c4c6801b003200040088997002e148c89485df0fde00940068c6d1c4a050c2b6831d01b60c54807877f0052236c48689a7135a145c328802f1162159c036893702e605ac7a991028053280c4d08a090a2e1a1200bc0170052264a00bc0171332002c00c8021006d005e0078017131900de00780010016006c00c8011000e012c53d842c8053001c007898d000229e400c800b0036177c3528029001a0094382840d075e18cc2b280868053003c4c680171331009600780010016004413f800c8003000401c8029014d000601c8029006e1a94000898d004a0064003800b2252260400d85df0022260c65c8035133209fc025803d0e66265c35280730a2221ec44485cb063e2c8c775894e8073004400c8007001644a401480370d4a00040128088806f00dc4c940178006005c5004037803200dc005897f0052009400389810036260c4c2836b063e265c2a488c31136327c62886df0cc605b44394037805209dc05e800f0052006c00c8011000e02340ce4029930a002c4c08029004a150435280088053264c014856f162d00a6014801c8063002c4c0800713060dac00c933f0c2900a60128019000e002c89489810036260c18f82d7006200a401c8993176626b401d8037052100ee2ef80250036227463d8a73007a26c439a86188073177c0058981004a24544cc800f131a16ac14b8037809e01ea018c01b1326265c0058981000e260c18f836b004a006c2ef8df51186226c4ae85a114e600f2017c651063e0dac42a8675114a040c44c88b11ae6147c02c40258baa15d4005801916a9005e0058981000e260c1b5801b0032177c00185ab146226fc12489a4801700bc0128523002e000400189990016006c00c8011000e37dc66e819c805f005c0058019005e00a40218984805f00940018999001602341738523002e000400d80190022001c0174017803225fc00389830032006c012800b028e148c09c8017132e2ecc16f85df1d5609844c2899112fa261c71e831f09e230cc30787d70caa195c3a2874715222cc200bc00b028e009429181390036003c4c689970036000c4cc80070a461fec01e86df003225fc2ef85a70a22006416f8007130626142918eab002e25444c38de312f9009600580250312019a012c025132500be02580810859009601282e700162d044c440298036265a012c02508821a9400580190036261402180491461009600580250ade4ad400c80290d4a00bc0038999267e006c005856f0bbe003c4c685ab163a25cc49c80310b6233bc4c889970ca21b2483083db1aca14ec1ca805d1e1e243c20782848063002c00d801913fe010c510402f8036002c2b7801900220a2c00a810b009100a6352800b003224540148105009100a600589150ade1a9400d87e50e061fbc00589150d4a050c2b7801b0032001c007898d19ba16f40ff85f10b4a17941ca890f022e14ec1ed8029003600640039325130500a600d803d0032001c4c1897d0d4a4914014802d04c226445ab8c75141900b64dd89c7139617242f08956805300a44dd89c7139617244ab8eef1b0900a63ed802914121a4450640299d222642012c00b003600645188a130aea39643f286f719ba00f45c6400b801600a400e802517e6002c00e8029004a001c4c18001131a098400889931dd2055a012c00713060004287802d130a00944be402d9312000c4cc80071306000428780110036265c4c9827f08c60da44c282610a92265477588c08053002c4c4802d001600442bf88f7002215fc00d80190bbe001c007898d00d2265c58b803d0052261c029843a805b130400585df018a002c4c4800b0dd60074774898b0022372c00d89970b02143c4c285df0c66001c4c1801905be0c7c73d897d0486005c4618911123e1524723858d1c860db417b821f1b56265439d81411091005e18f826111f2226c2948c9f1c0e0a3a005c01d000e260c00b800b235a177c007898d17e6262c4c385171aa621a44c88651100d005e00591ad002e264c173801b00321bb41fe8204804f022c03f400b930a00644bf897d1316006400a800b000e260c007898d00aa145c04b802583aa264a005cde100161b7c00880070a36177c01186c7003600640088007004e1a8c2d280290c660092014c9c1142a280c4d38a3d147e18c451c4027803600f40038983003200444cc899724fe197a011c60b1315002e00c801b000e087c3f285630016))) (q (ReplayFast.packedGroup 6 0x1400480010dbe2c3a004c009132500360018001000a2a240008005000608042ee400b8006005c0024009802a001c4cb86a500020014001820105d6003c4c68b6900122d044c78cd3133217742d588ca801300140008b0f000e00340014007801e26340008005217a002428b8007132100260008003002a11040028a8904022c3c14f824d13020bac5fc800a800f000400282eb17f2264c0008003002a11040028a8904022c3c14f824d13022da42b185dd05d62fe40038983047e0022001c001000a0bac4c48003133202a458783530022357c0158695077100460088015088200040028989000626645b4857f01522ffc24740058022001c00f9129003200045a7800f0036004c00a8441003a143c0028997004200944bf40218002006407e801d003e2d3c33587a11fc60c5405b93810ad9007e000801905ca0074013401b80b6004e00c8001169e25fc00f80a91332006c00c80010dca22bc01989b917f20b540038983216e25cc44d8012803f265c01082d51de2008416a801f003225f40c2802780520002010c01f0036005400389830042158c2bc897d004e26642ee800f131a00b427885ab1d7e3342016c0651389009e0008ddd007a00844be8579003600542208bb3005a009c4bf402d80023774007801f0036006402382e5005322bc1c280fd101a1ae40414027803626440008ddd00520052010c97d003600542208bb3003e00040108027001e37740088b19007a011c4bf802989fa2652013c021000e260c10a89988043006c4c8401f8032000400ec0ff01f9006e00a84410032028c0004019801e00644c4898d002a11040008007003602a46ee80e30aaa00f492289812252265c4c980090d9e342a00dc98d0bbe26642d5801b0c3e177400a84410046001c4c180270052007400f84f111960082014c001115e416412640278036005422089810016006c4c685df1332187c2ee80150882001c4c185170c1a240c1dd897e80433b044e0401f802a001c4c189cd147e0eec02b401d931a177c2d58015000e260c4e48a3b14c60eec48e8f7a8037177c30f856f0a820054220800117fe2c6471188bf1302089c36386010012169407185eb1be229844cc8a63007a27d200cc011131e000c4cc80a9132e0064000801b003a2ffc2918001018600446dc8014803b00542b5898d0b4e000400189990022148c2888441000e1554922912909960fa40ab8a58803700640008003133202a40088523002a11040038703115e44a404440198006266429180011abe033c4c68511000e1554894814f130100564c380151302000417287e716321bac2ba8092802b00640008015003a1c0437586fd003632fc05e401b802a009c00c801d0dfa1bac3808029004200446e58a7900362624007898d131e262c2d3801e8037001c4c18267000217c4a17801a80530acc1d54027802a006400e86fd00022ffc01e86eb0aea2da438086c7000e260c133800f131a264c01385110155009e51589a5137e28c43488a2e8043001c0108998803b2cfc00e40218006058a00ec001000e260c1338a79006a00744cc85f10fce50bc177801a803b007453c8001000e260c1338035133202a43f382ef0042265c012c995132231d44be402180020044587803513321f9c1778dcb043e234c4c485a5131e262c00fc2b301ba026a00ec54700010066000800f002a001c6af86f71bee22bc5878a79130244a401a8999003e006c00c897e803702a400880010be2164431b863501fa3e0c31c4019931600440008b0f14f222bc4c08035133247e42d287e705aa001c8948dcb131202a46af800f131a265c4be8995029e198c00c89030a96103c1744019800e260c5938899112a1464343852b064a01d45484015802a261c4c5857b00021f943638de101822be45b48b1913022d8c5ff803d132600644d98a5d0466273200cc57b00022c644c08b63001e26345b4800722522be40608de10fd20b545ff8993248a00f43f286c71306006c4d689b10e6a00641ed8451220a3cb42ae89290a3e14740358b0312822a2c15e926103f20ddc56240198af600045b480c11bc22ffc6b2853b072a006200dc57b00022c644c08b6316d2001c89480c11bc21fa416a8bff1326491401e87e50d8e30ec0b7893f115a0afc0358b0b084a11446b2853b0033430402288c8802f15bc5b48000802b177c00a8987000215ec58c40158c3e000403c8015130e2d8c2bd80170fde003c6ee80af16d2018c6f08143131a2604003898304ce265c4bf899512fa26443488992802f15ec0008b63002a2604003898304ce15044cc8de1012e003c4c68b690a2e16ac668811b12e500366ee8158800300044c2400b801228ea000c0170016260400e82d7000e260c0008905114e177c00c800f131a0dac00691290c66145c6da801b132618340b9870111da158c3f2401b801a1bb40038983001626041b5801d05ae00044538db502ce003c4c685170bbe241400c91290fca158c55b840f187a1b02000c5df0036006400080071306002c008800f132e26344c0801d05ae0c7c1b5800d225222cc461891105f2391c198839f048208f463680170ada18cc28b83150efe008413b899517c206ac0e68dab0b52009c8048419099d008600385df003a260c18f800f131a006c00c8001001600444cb8973163a2664636856d062a) (q (ReplayFast.packedGroup 1 0x2c5a780a30239002e004800510ea004400580150882177c0118007007a003c4c6800d1766004c4cc927f0b56161a009c0050006000410080ee8023) (ReplayFast.packedGroup 0 0x80150882001400180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h58 h59 h60 h61 h63 h64 h76 h105 h122 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have u127 := (R (R (R Z4031 u12 12) u63 63) u76 76)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1091 70),Z4091,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,(R Z2406 u63 63)⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z3510,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,(R u121 Z1260 121),Z1881,(R Z2563 u58 58)⟩,⟨⟨Z749,Z3716,Z749,Z749⟩,Z1456,Z2049,(R u124 Z2693 124)⟩,⟨⟨Z933,(R (R Z4017 u12 12) u76 76),Z933,Z933⟩,Z1565,Z2276,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),Z4109,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1769 u3 3),Z2437⟩,⟨⟨Z618,Z3570,Z618,Z618⟩,Z1303,(R u6 Z1923 6),(R Z2592 u122 122)⟩,⟨⟨Z814,Z3761,Z814,Z814⟩,Z1483,Z2086,Z2738⟩,⟨⟨Z977,Z4035,Z977,Z977⟩,(R Z1610 u64 64),(R (R Z2327 u105 105) u125 125),(R u127 Z2843 127)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z4130,Z1178,Z1178⟩,Z1799,Z2474⟩,⟨⟨(R u6 Z653 6),Z3615,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1349,(R u7 Z1967 7),(R Z2644 u123 123)⟩,⟨⟨Z856,Z3801,Z856,Z856⟩,Z1510,Z2170,Z2760⟩,⟨⟨Z1008,Z4053,Z1008,Z1008⟩,(R u1 Z1647 1),Z2346,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4153,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1840,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3656,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R u71 Z2003 71),Z2676⟩,⟨⟨(R Z894 u66 66),Z3840,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1530,(R (R Z2222 u105 105) u123 123),Z2787⟩,⟨⟨Z1048,Z4071,Z1048,Z1048⟩,Z1698,Z2371,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 Z3257 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1099 70),Z4095,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1743 u66 66),(R u127 Z2414 127)⟩,⟨⟨Z587,Z3519,Z587,Z587⟩,Z1274,Z1889,Z2568⟩,⟨⟨Z781,Z3722,Z781,Z781⟩,Z1462,(R Z2061 u72 72),Z2706⟩,⟨⟨Z942,(R (R Z4021 u12 12) u76 76),Z942,Z942⟩,(R u127 Z1570 127),Z2294,Z2813⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2450⟩,⟨⟨(R Z627 u69 69),Z3577,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),(R u70 Z1940 70),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z828 65),Z3775,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,(R Z2138 u58 58),(R Z2747 u125 125)⟩,⟨⟨Z985,Z4039,Z985,Z985⟩,Z1614,Z2331,(R u127 Z2849 127)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1194,Z4135,Z1194,Z1194⟩,Z1820,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z667 70),Z3619,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,(R u7 Z1976 7),Z2648⟩,⟨⟨(R Z866 u2 2),Z3817,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1514,Z2188,Z2767⟩,⟨⟨Z1017,Z4057,Z1017,Z1017⟩,(R u1 Z1656 1),Z2357,Z2891⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3463,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨(R u57 Z1231 57),Z4160,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z706 7),Z3666,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,Z2016,Z2680⟩,⟨⟨Z902,Z3866,Z902,Z902⟩,Z1534,Z2228,Z2792⟩,⟨⟨Z1057,Z4077,Z1057,Z1057⟩,Z1707,Z2377,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1105,Z4100,Z1105,Z1105⟩,Z1748,Z2419⟩,⟨⟨Z599,Z3531,Z599,Z599⟩,(R Z1292 u58 58),(R Z1900 u69 69),Z2577⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3737,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1471,(R u57 Z2070 57),(R Z2721 u61 61)⟩,⟨⟨(R Z949 u67 67),(R (R Z4025 u12 12) u76 76),(R Z949 u67 67),(R Z949 u67 67)⟩,(R u127 Z1575 127),(R Z2301 u61 61),(R u127 Z2834 127)⟩⟩,⟨⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4119,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z835 65),Z3782,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1493,Z2156,(R Z2752 u125 125)⟩,⟨⟨Z992,Z4043,Z992,Z992⟩,Z1625,Z2335,Z2862⟩⟩,⟨⟨⟨Z428,Z3410,Z428,Z428⟩,⟨Z1204,Z4141,Z1204,Z1204⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),(R u71 Z1988 71),Z2654⟩,⟨⟨Z876,Z3828,Z876,Z876⟩,Z1519,(R Z2195 u59 59),Z2776⟩,⟨⟨(R Z1027 u5 5),Z4063,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),Z2361,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3488,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1237,Z1852,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u76 76),Z2028,(R u124 Z2684 124)⟩,⟨⟨Z911,Z3875,Z911,Z911⟩,Z1539,Z2254,Z2797⟩,⟨⟨(R u6 Z1071 6),Z4081,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1120 7),Z4105,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1757,(R u127 Z2425 127)⟩,⟨⟨Z610,Z3564,Z610,Z610⟩,Z1296,(R u6 Z1909 6),Z2586⟩,⟨⟨(R u1 Z804 1),Z3757,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R u57 Z2078 57),Z2727⟩,⟨⟨Z954,(R (R Z4030 u12 12) u76 76),Z954,Z954⟩,Z1581,Z2317,Z2838⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,(R Z1795 u67 67),Z2463⟩,⟨⟨(R u6 Z647 6),Z3598,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1336,Z1952,Z2627⟩,⟨⟨Z847,Z3787,Z847,Z847⟩,Z1500,(R (R Z2166 u105 105) u122 122),Z2756⟩,⟨⟨Z1001,Z4049,Z1001,Z1001⟩,(R Z1638 u128 128),Z2341,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3420,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨(R Z1214 u72 72),Z4147,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1834,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3651,Z682,Z682⟩,Z1377,(R u71 Z1997 71),Z2663⟩,⟨⟨Z884,Z3833,Z884,Z884⟩,Z1525,(R (R Z2217 u105 105) u123 123),Z2783⟩,⟨⟨Z1037,Z4067,Z1037,Z1037⟩,(R Z1687 u105 105),Z2366,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z519,Z3500,Z519,Z519⟩,(R u121 Z1252 121),Z1869,Z2547⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),Z2042,(R u124 Z2688 124)⟩,⟨⟨Z926,Z3879,Z926,Z926⟩,(R Z1558 u63 63),(R u124 Z2261 124),Z2803⟩,⟨⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,Z2387,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1093 70),Z4092,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2409⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,(R u121 Z1261 121),Z1883,(R Z2565 u58 58)⟩,⟨⟨Z755,Z3718,Z755,Z755⟩,Z1457,Z2054,Z2696⟩,⟨⟨Z935,(R (R Z4018 u12 12) u76 76),Z935,Z935⟩,Z1566,Z2278,Z2809⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3327,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1132,Z4111,Z1132,Z1132⟩,Z1773,Z2440⟩,⟨⟨Z619,Z3572,Z619,Z619⟩,Z1307,(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3762,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,Z2117,Z2739⟩,⟨⟨Z979,Z4036,Z979,Z979⟩,(R Z1611 u64 64),(R (R Z2328 u105 105) u125 125),Z2845⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z4132,Z1181,Z1181⟩,Z1800,(R Z2482 u128 128)⟩,⟨⟨Z656,Z3616,Z656,Z656⟩,Z1351,(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨Z858,Z3803,Z858,Z858⟩,Z1511,Z2172,Z2764⟩,⟨⟨Z1011,Z4054,Z1011,Z1011⟩,(R u1 Z1649 1),Z2348,Z2886⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3445,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨(R u57 Z1225 57),Z4154,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1842,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z697 7),Z3658,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u124 Z1405 124),(R u71 Z2004 71),Z2677⟩,⟨⟨(R Z895 u66 66),Z3841,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1531,Z2223,Z2788⟩,⟨⟨(R Z1051 u69 69),Z4072,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,Z2372,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1100 70),Z4096,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u66 66),Z2415⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,Z1275,Z1890,Z2570⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3724,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1465,(R Z2062 u72 72),Z2707⟩,⟨⟨(R Z945 u67 67),(R (R Z4022 u12 12) u76 76),(R Z945 u67 67),(R Z945 u67 67)⟩,Z1571,(R Z2297 u61 61),Z2818⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1778,Z2453⟩,⟨⟨(R Z628 u69 69),Z3578,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),(R u70 Z1941 70),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3776,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R Z2140 u58 58),(R Z2748 u125 125)⟩,⟨⟨Z988,Z4040,Z988,Z988⟩,Z1618,Z2332,(R u127 Z2850 127)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1196,Z4136,Z1196,Z1196⟩,Z1823,(R Z2486 u128 128)⟩,⟨⟨(R u70 Z668 70),Z3620,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1370 u123 123),(R u7 Z1977 7),Z2650⟩,⟨⟨(R Z868 u2 2),Z3823,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1516,(R Z2191 u59 59),Z2768⟩,⟨⟨Z1019,Z4058,Z1019,Z1019⟩,(R u1 Z1659 1),Z2358,Z2897⟩⟩,⟨⟨⟨Z474,Z3472,Z474,Z474⟩,⟨(R u57 Z1232 57),Z4163,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,(R u121 Z2525 121)⟩,⟨⟨Z709,Z3670,Z709,Z709⟩,(R u124 Z1414 124),Z2019,(R u124 Z2681 124)⟩,⟨⟨Z903,Z3868,Z903,Z903⟩,Z1535,Z2234,Z2793⟩,⟨⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2378,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1110,Z4102,Z1110,Z1110⟩,Z1749,(R u127 Z2420 127)⟩,⟨⟨(R Z601 u5 5),Z3540,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1293 u58 58),(R Z1901 u69 69),Z2579⟩,⟨⟨Z792,Z3739,Z792,Z792⟩,(R Z1476 u125 125),(R u57 Z2072 57),(R Z2722 u61 61)⟩,⟨⟨(R Z950 u67 67),(R (R Z4026 u12 12) u76 76),(R Z950 u67 67),(R Z950 u67 67)⟩,(R u127 Z1576 127),(R Z2302 u61 61),Z2835⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1786,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1322,(R u70 Z1949 70),Z2621⟩,⟨⟨(R u65 Z837 65),Z3783,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1494,Z2158,Z2753⟩,⟨⟨Z998,Z4044,Z998,Z998⟩,(R Z1635 u128 128),Z2337,Z2863⟩⟩,⟨⟨⟨Z431,Z3412,Z431,Z431⟩,⟨(R Z1210 u72 72),Z4142,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z676 70),Z3642,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1374 u123 123),(R u71 Z1991 71),Z2657⟩,⟨⟨Z878,Z3829,Z878,Z878⟩,Z1520,Z2201,Z2780⟩,⟨⟨Z1032,Z4064,Z1032,Z1032⟩,(R u65 Z1679 65),Z2362,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z512,Z3491,Z512,Z512⟩,(R u121 Z1246 121),Z1854,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z723 71),Z3706,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R Z2033 u8 8),Z2685⟩,⟨⟨Z913,Z3876,Z913,Z913⟩,Z1540,(R u124 Z2255 124),Z2800⟩,⟨⟨(R u6 Z1073 6),Z4082,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2383,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3320,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R u127 Z2427 127)⟩,⟨⟨Z612,Z3566,Z612,Z612⟩,Z1297,(R u6 Z1912 6),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3758,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),(R u57 Z2080 57),Z2729⟩,⟨⟨Z964,Z4032,Z964,Z964⟩,Z1587,(R (R Z2323 u105 105) u125 125),Z2839⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3375,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,(R Z1796 u67 67),Z2466⟩,⟨⟨(R u6 Z648 6),Z3610,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1344 u59 59),Z1958,Z2639⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,Z1505,(R (R Z2167 u105 105) u122 122),Z2757⟩,⟨⟨Z1002,Z4050,Z1002,Z1002⟩,(R Z1639 u128 128),Z2342,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z453,Z3424,Z453,Z453⟩,⟨(R Z1215 u72 72),Z4148,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1836,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3652,Z686,Z686⟩,Z1380,(R u71 Z1999 71),Z2666⟩,⟨⟨Z886,Z3835,Z886,Z886⟩,Z1526,(R (R Z2219 u105 105) u123 123),Z2784⟩,⟨⟨Z1039,Z4068,Z1039,Z1039⟩,Z1693,Z2367,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z3505,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R u121 Z1255 121),(R Z1874 u5 5),Z2557⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),Z2043,Z2689⟩,⟨⟨Z928,Z3881,Z928,Z928⟩,Z1561,(R u124 Z2263 124),Z2804⟩,⟨⟨Z1079,Z4086,Z1079,Z1079⟩,Z1727,Z2389,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3209 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z1095 70),Z4093,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1741 u66 66),(R u127 Z2411 127)⟩,⟨⟨Z584,Z3515,Z584,Z584⟩,Z1263,Z1884,(R Z2566 u58 58)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3719,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1459,(R Z2059 u72 72),Z2700⟩,⟨⟨Z937,(R (R Z4019 u12 12) u76 76),Z937,Z937⟩,(R u127 Z1567 127),Z2285,Z2810⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2442⟩,⟨⟨Z622,Z3574,Z622,Z622⟩,Z1309,(R u70 Z1935 70),Z2594⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2126,Z2742⟩,⟨⟨Z981,Z4037,Z981,Z981⟩,(R Z1612 u64 64),Z2329,(R u127 Z2846 127)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3384,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1190,Z4133,Z1190,Z1190⟩,Z1801,Z2483⟩,⟨⟨(R u70 Z661 70),Z3617,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1353,(R u7 Z1973 7),(R Z2646 u123 123)⟩,⟨⟨Z860,Z3805,Z860,Z860⟩,Z1512,Z2181,Z2765⟩,⟨⟨Z1013,Z4055,Z1013,Z1013⟩,(R u1 Z1650 1),Z2353,Z2888⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3446,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨(R u57 Z1226 57),Z4156,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z703 7),Z3661,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u124 Z1408 124),Z2005,(R u124 Z2678 124)⟩,⟨⟨(R Z896 u66 66),Z3854,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1532,Z2224,Z2790⟩,⟨⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1704,Z2374,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1102 70),Z4097,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u66 66),(R u127 Z2416 127)⟩,⟨⟨Z592,Z3524,Z592,Z592⟩,Z1277,Z1892,Z2571⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3733,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1466,(R Z2063 u72 72),Z2712⟩,⟨⟨(R Z947 u67 67),(R (R Z4023 u12 12) u76 76),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1572,(R Z2299 u61 61),Z2819⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1780,(R Z2456 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3579,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1319 u122 122),(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3778,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R Z2141 u58 58),(R Z2750 u125 125)⟩,⟨⟨Z990,Z4041,Z990,Z990⟩,Z1619,Z2333,Z2855⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3390,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1198,Z4138,Z1198,Z1198⟩,Z1824,(R Z2487 u128 128)⟩,⟨⟨(R u70 Z670 70),Z3632,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1371 u123 123),(R u7 Z1978 7),Z2651⟩,⟨⟨Z873,Z3826,Z873,Z873⟩,Z1517,(R Z2193 u59 59),Z2770⟩,⟨⟨Z1022,Z4059,Z1022,Z1022⟩,(R u65 Z1670 65),Z2359,(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z490,Z3473,Z490,Z490⟩,(R u57 Z1234 57),Z1850,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z714 71),Z3683,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u124 Z1416 124),Z2023,(R u124 Z2682 124)⟩,⟨⟨Z905,Z3873,Z905,Z905⟩,Z1536,Z2251,Z2794⟩,⟨⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1715 u2 2),Z2379,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3317,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1113 7),Z4103,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,(R u127 Z2422 127)⟩,⟨⟨(R Z602 u5 5),Z3559,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R Z1902 u69 69),Z2580⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1477 u125 125),(R u57 Z2074 57),Z2723⟩,⟨⟨Z951,(R (R Z4027 u12 12) u76 76),Z951,Z951⟩,(R u127 Z1578 127),Z2304,Z2836⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1789,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3594,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1324,(R u70 Z1950 70),Z2623⟩,⟨⟨Z840,Z3784,Z840,Z840⟩,Z1496,Z2161,Z2754⟩,⟨⟨Z999,Z4046,Z999,Z999⟩,(R Z1636 u128 128),Z2339,Z2869⟩⟩,⟨⟨⟨Z440,Z3413,Z440,Z440⟩,⟨(R Z1212 u72 72),Z4143,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1831,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3644,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u71 Z1993 71),Z2659⟩,⟨⟨Z880,Z3830,Z880,Z880⟩,Z1522,Z2203,Z2781⟩,⟨⟨Z1034,Z4065,Z1034,Z1034⟩,(R u65 Z1682 65),Z2363,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z513,Z3495,Z513,Z513⟩,(R u121 Z1249 121),Z1860,Z2537⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R Z2034 u8 8),Z2686⟩,⟨⟨Z916,Z3877,Z916,Z916⟩,Z1545,(R u124 Z2257 124),Z2801⟩,⟨⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2384,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1126 7),Z4107,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,Z2430⟩,⟨⟨Z613,Z3568,Z613,Z613⟩,Z1298,(R u6 Z1918 6),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3759,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1481,(R u57 Z2081 57),Z2730⟩,⟨⟨Z973,Z4033,Z973,Z973⟩,Z1589,(R (R Z2325 u105 105) u125 125),(R u127 Z2840 127)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3376,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1172,Z4127,Z1172,Z1172⟩,(R Z1797 u67 67),Z2468⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1345 u59 59),(R u7 Z1962 7),(R Z2641 u123 123)⟩,⟨⟨Z852,Z3791,Z852,Z852⟩,Z1508,(R (R Z2168 u105 105) u122 122),Z2758⟩,⟨⟨Z1003,Z4051,Z1003,Z1003⟩,Z1640,Z2343,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z454,Z3427,Z454,Z454⟩,⟨Z1216,Z4149,Z1216,Z1216⟩,Z1837,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),Z3653,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1386,(R u71 Z2000 71),Z2674⟩,⟨⟨Z889,Z3837,Z889,Z889⟩,Z1528,(R (R Z2220 u105 105) u123 123),Z2785⟩,⟨⟨Z1043,Z4069,Z1043,Z1043⟩,Z1695,Z2368,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z3508,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R u121 Z1257 121),(R Z1875 u5 5),Z2560⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),Z2045,(R u124 Z2690 124)⟩,⟨⟨Z929,(R (R Z4015 u12 12) u76 76),Z929,Z929⟩,Z1562,(R u124 Z2266 124),Z2805⟩,⟨⟨(R u70 Z1086 70),Z4088,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2393,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3210 u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1097 70),Z4094,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1742 u66 66),Z2412⟩,⟨⟨Z586,Z3517,Z586,Z586⟩,Z1269,Z1886,(R Z2567 u58 58)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3721,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1460,(R Z2060 u72 72),Z2704⟩,⟨⟨Z939,(R (R Z4020 u12 12) u76 76),Z939,Z939⟩,(R u127 Z1569 127),Z2291,Z2812⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3331,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2444⟩,⟨⟨Z625,Z3575,Z625,Z625⟩,Z1312,(R u70 Z1938 70),Z2595⟩,⟨⟨(R u65 Z826 65),Z3764,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2135,Z2745⟩,⟨⟨Z982,Z4038,Z982,Z982⟩,(R Z1613 u64 64),Z2330,(R u127 Z2847 127)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1191,Z4134,Z1191,Z1191⟩,Z1808,(R Z2484 u128 128)⟩,⟨⟨(R u70 Z664 70),Z3618,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1360,(R u7 Z1974 7),Z2647⟩,⟨⟨Z863,Z3806,Z863,Z863⟩,Z1513,Z2183,Z2766⟩,⟨⟨Z1015,Z4056,Z1015,Z1015⟩,(R u1 Z1653 1),Z2356,Z2889⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3456,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u57 Z1229 57),Z4158,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z704 7),Z3663,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u124 Z1410 124),Z2011,Z2679⟩,⟨⟨Z898,Z3861,Z898,Z898⟩,Z1533,Z2225,Z2791⟩,⟨⟨(R Z1055 u69 69),Z4075,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1705,Z2376,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z141,Z141⟩,⟨(R u70 Z1103 70),Z4098,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R u127 Z2418 127)⟩,⟨⟨Z596,Z3530,Z596,Z596⟩,(R Z1291 u58 58),Z1895,Z2573⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3735,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1468,(R u57 Z2067 57),Z2713⟩,⟨⟨(R Z948 u67 67),(R (R Z4024 u12 12) u76 76),(R Z948 u67 67),(R Z948 u67 67)⟩,(R u127 Z1573 127),(R Z2300 u61 61),Z2833⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3339,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1783,Z2457⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,(R Z1320 u122 122),(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z834 65),Z3780,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1492,Z2154,(R Z2751 u125 125)⟩,⟨⟨Z991,Z4042,Z991,Z991⟩,Z1624,Z2334,Z2859⟩⟩,⟨⟨⟨Z421,Z3408,Z421,Z421⟩,⟨Z1200,Z4140,Z1200,Z1200⟩,Z1827,Z2488⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1372 u123 123),Z1979,Z2653⟩,⟨⟨Z875,Z3827,Z875,Z875⟩,Z1518,(R Z2194 u59 59),Z2771⟩,⟨⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2360,(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z493,Z3486,Z493,Z493⟩,(R u57 Z1235 57),Z1851,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z720 71),Z3694,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u124 Z1419 124),Z2025,Z2683⟩,⟨⟨Z907,Z3874,Z907,Z907⟩,Z1537,(R u124 Z2252 124),Z2796⟩,⟨⟨(R u6 Z1069 6),Z4080,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1716 u2 2),Z2381,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3318,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1116 7),Z4104,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,(R u127 Z2424 127)⟩,⟨⟨Z609,Z3563,Z609,Z609⟩,(R Z1295 u58 58),Z1905,Z2583⟩,⟨⟨(R u1 Z800 1),Z3756,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1478 u125 125),(R u57 Z2076 57),(R Z2725 u61 61)⟩,⟨⟨Z952,(R (R Z4028 u12 12) u76 76),Z952,Z952⟩,(R u127 Z1579 127),Z2306,(R u127 Z2837 127)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1794 u67 67),Z2462⟩,⟨⟨(R u6 Z644 6),Z3596,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1333,(R u70 Z1951 70),Z2626⟩,⟨⟨Z845,Z3786,Z845,Z845⟩,Z1497,(R (R Z2164 u105 105) u122 122),Z2755⟩,⟨⟨Z1000,Z4048,Z1000,Z1000⟩,(R Z1637 u128 128),Z2340,Z2871⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3417,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R Z1213 u72 72),Z4145,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1833,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3649,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1376,(R u71 Z1994 71),Z2660⟩,⟨⟨Z882,Z3831,Z882,Z882⟩,Z1523,Z2214,Z2782⟩,⟨⟨Z1035,Z4066,Z1035,Z1035⟩,(R u65 Z1685 65),Z2365,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z516,Z3496,Z516,Z516⟩,(R u121 Z1251 121),Z1866,Z2541⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1442,(R Z2035 u8 8),(R u124 Z2687 124)⟩,⟨⟨(R Z919 u3 3),Z3878,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1546,Z2260,Z2802⟩,⟨⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,Z2386,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),Z4108,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1768 u3 3),Z2435⟩,⟨⟨Z616,Z3569,Z616,Z616⟩,Z1300,(R u6 Z1920 6),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3760,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R u57 Z2083 57),Z2733⟩,⟨⟨Z976,Z4034,Z976,Z976⟩,(R Z1609 u64 64),(R Z2326 u125 125),(R u127 Z2841 127)⟩⟩,⟨⟨⟨Z391,Z3378,Z391,Z391⟩,⟨Z1174,Z4128,Z1174,Z1174⟩,(R Z1798 u67 67),Z2472⟩,⟨⟨(R u6 Z651 6),Z3614,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1346 u59 59),(R u7 Z1965 7),(R Z2642 u123 123)⟩,⟨⟨Z854,Z3792,Z854,Z854⟩,Z1509,(R Z2169 u122 122),Z2759⟩,⟨⟨Z1004,Z4052,Z1004,Z1004⟩,(R u1 Z1644 1),Z2345,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z457,Z3430,Z457,Z457⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1839,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),Z3654,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u71 Z2002 71),(R u124 Z2675 124)⟩,⟨⟨(R Z892 u66 66),Z3839,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1529,(R Z2221 u123 123),Z2786⟩,⟨⟨Z1045,Z4070,Z1045,Z1045⟩,Z1696,Z2369,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),Z3509,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R u121 Z1258 121),Z1880,(R Z2562 u58 58)⟩,⟨⟨Z735,Z3715,Z735,Z735⟩,Z1455,Z2048,(R u124 Z2691 124)⟩,⟨⟨Z931,(R (R Z4016 u12 12) u76 76),Z931,Z931⟩,(R u127 Z1564 127),(R Z2271 u76 76),Z2806⟩,⟨⟨(R u70 Z1089 70),Z4090,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2395,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
