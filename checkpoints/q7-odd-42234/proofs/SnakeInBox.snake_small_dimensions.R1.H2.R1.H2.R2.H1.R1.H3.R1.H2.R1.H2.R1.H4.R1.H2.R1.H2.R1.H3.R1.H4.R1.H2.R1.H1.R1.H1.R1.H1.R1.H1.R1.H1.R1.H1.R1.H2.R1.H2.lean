import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507057823917) (lf 286739) (lf 286739)) (node (lf 97318121824421) (lf 139649252048936) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 16711884953)) (node (node (lf 99516339658901) (lf 2023635) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (lf 14430101703) (lf 8265136760400524181660)) (node (node (lf 981871590655615122) (lf 16711950529) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996995749) (lf 1695823) (lf 8302034753247350751392)) (node (node (lf 1008911880453079192) (lf 3195187) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1548349) (lf 396363501956268052) (lf 1908841))) (node (node (node (lf 1417373) (lf 69826572574823) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 1736788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953526449) (lf 121510733373595)) (node (node (lf 118207768879251) (lf 16712016057) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 138553766936676) (lf 35737416622121) (lf 35737416622121)) (lf 15637995657) (lf 69825364451415)) (node (node (lf 14832345243) (lf 3178761) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 14966972619) (lf 1035953273856082082)) (node (node (lf 12013887651) (lf 3162443) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 1761367) (lf 16175145191))) (node (node (node (lf 1812127763) (lf 140203907735727) (lf 1812127763) (lf 1812127763)) (node (lf 102266125508770) (lf 126456320278586) (lf 102266125508770) (lf 102266125508770)) (lf 13624729795) (lf 51133398294605)) (node (node (lf 101715094462613) (lf 8523726942) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 6107537483) (lf 122610245099727)) (node (node (lf 6375858207) (lf 3326223) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 16174948557) (lf 125909316706469)) (node (node (lf 99517413499043) (lf 3309933) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 9076798002144061472918) (lf 7449976931))) (node (node (node (lf 46730922074131) (lf 16175194349) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 1269787) (lf 17114833121) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 6241787981) (lf 53332689952801)) (node (node (lf 53328528777241) (lf 3309861) (lf 53328528777241) (lf 53328528777241)) (lf 270248416591036442) (lf 14295916739) (lf 495452590436827174)) (node (node (lf 1324083581899038754) (lf 136349643374616) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732696719070832476190) (lf 119311441764505) (lf 7584194605)))) (node (node (node (node (lf 1335443) (lf 139104127590573) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 116560312827956) (lf 101716705222823) (lf 101716705222823)) (lf 292766964886405152) (lf 51133398278219)) (node (node (lf 810733705035423890) (lf 1728691) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 9298167940976408625308)) (node (node (lf 1946378261) (lf 1144052860462039232) (lf 1946378261) (lf 1946378261)) (lf 103916265447573) (lf 7449747535) (lf 6778806339)) (node (node (lf 2885984291) (lf 3277119) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 121510330785941) (lf 66528037642343))) (node (node (node (lf 385055) (lf 69826572574767) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 1867876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 120410684874907)) (node (node (lf 963857191877664914) (lf 68726792364093) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 15638143173) (lf 69825364418639)) (node (node (lf 12684861589) (lf 3326217) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 16040845519) (lf 59930162520101)) (node (node (lf 29139809902627) (lf 3342667) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 423386749323591702) (lf 15638257833))) (node (node (node (lf 10134659219) (lf 1144046262788341934) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 139650460008506) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 68725718605853)) (node (node (lf 88520954912905) (lf 69826371108926) (lf 88520954912905) (lf 88520954912905)) (lf 1080961229026328744) (lf 113813212455107) (lf 140202699612319)) (node (node (lf 12819112095) (lf 3277079) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 5839167571) (lf 130307497435301)) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 66526426882133) (lf 7315677227))) (node (node (node (lf 29139004497941) (lf 16175194289) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (lf 15369609413) (lf 139103053766869)) (node (node (lf 10404369013426501156891) (lf 17114800321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 837768498751226002) (lf 7315628109) (lf 436900847076114464)) (node (node (lf 10625756950164884652056) (lf 3227943) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 14430134419) (lf 128108608413863)) (node (node (lf 127005338427555) (lf 1376296) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 16711885015) (lf 8389501005)))) (node (node (node (node (lf 1122313) (lf 1135039063399170220) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 125356405981236) (lf 97318121808009) (lf 97318121808009)) (lf 12953575609) (lf 423388948615282714)) (node (node (lf 954862087519273109) (lf 16712130775) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 14564253893) (lf 69825498701915)) (node (node (lf 4093911069) (lf 3162371) (lf 4093911069) (lf 4093911069)) (lf 846777897163571348) (lf 6375989319) (lf 6913024035)) (node (node (lf 3422871587) (lf 3195205) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 119311307415701) (lf 62129454227497))) (node (node (node (lf 1695903) (lf 8523735119) (lf 1695903) (lf 1695903)) (node (lf 3959775267) (lf 2064508) (lf 3959775267) (lf 3959775267)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 1253401) (lf 68726725247036) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 139654083887216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15638143113) (lf 123710025195727)) (node (node (lf 1302559) (lf 3260685) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 62128917192781) (lf 486445941139456036)) (node (node (lf 55528357437477) (lf 3162451) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 135804653084887) (lf 16712016101))) (node (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 123158187999296) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 68725987057741)) (node (node (lf 119309428007061) (lf 17114718431) (lf 119309428007061) (lf 119309428007061)) (lf 1466419) (lf 113263389532354) (lf 8265145767599913156766)) (node (node (lf 14966579355) (lf 3244315) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 6107619411) (lf 1062975421309026468)) (node (node (lf 1026915284316102818) (lf 102264782405656) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244527) (lf 66526426882073) (lf 495455339215929386))) (node (node (node (lf 10182836931263069331474) (lf 16175145137) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 123709890928845)) (node (node (lf 102814874558611) (lf 16980582641) (lf 102814874558611) (lf 102814874558611)) (lf 29140480991253) (lf 15906480331) (lf 15101321433)) (node (node (lf 123708011454623) (lf 3244331) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276699) (lf 1744981) (lf 131407143297191)) (node (node (lf 126455515504802) (lf 117659019165736) (lf 126455515504802) (lf 126455515504802)) (lf 864796144299262110) (lf 136904298930389) (lf 62129722662957)))) (node (node (node (node (lf 11275534473) (lf 7584211047) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222793) (lf 138550545711156) (lf 101716705222793) (lf 101716705222793)) (lf 12953559225) (lf 122610379350219)) (node (node (lf 47830836371475) (lf 1144050661371723990) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (lf 15638077639) (lf 53332690001951)) (node (node (lf 6241624093) (lf 3227907) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 14027448519) (lf 15369789635)) (node (node (lf 15235063971) (lf 3162439) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 990910679573217428) (lf 136904835916005))) (node (node (node (lf 1543675923) (lf 140203907735783) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 3246879176145877778440) (lf 16980353213) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106114751783085) (lf 1044953874094915720) (lf 140202833862871)) (node (node (lf 2080595991) (lf 3211535) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 132505178595533) (lf 130307766132963)) (node (node (lf 10773348923201055662114) (lf 3277149) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021021) (lf 9076798002144061571270) (lf 136905372803241))) (node (node (node (lf 14161240211) (lf 508967238281003056) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 136352327729216) (lf 7315365933) (lf 7315365933)) (lf 1459221259950268482) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161576596) (lf 140204310257855) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 5167996997) (lf 9371950412022486253726)) (node (node (lf 8191210140627843104918) (lf 3277089) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 32439015923739) (lf 6107586579) (lf 495453140528414790)) (node (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 66526963769369) (lf 1941613))) (node (node (node (lf 117108257235091) (lf 811059) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 131955757547606) (lf 4228259887) (lf 4228259887)) (lf 1468229558850871362) (lf 139103322218653)) (node (node (lf 120407194820755) (lf 16980517057) (lf 120407194820755) (lf 120407194820755)) (lf 252230719546621972) (lf 14832738501) (lf 15101305041)) (node (node (lf 123708011454617) (lf 3211569) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844221082) (lf 51133264076869) (lf 8781695141208057757862)) (node (node (lf 57727649128487) (lf 126455112319016) (lf 57727649128487) (lf 57727649128487)) (lf 1144019321196232862) (lf 136903762026649) (lf 68726792429613))))) (node (node (node (node (node (lf 548883) (lf 139104396091597) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 1474612) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666533936) (lf 9150593986187843240088)) (node (node (lf 117108525703317) (lf 2023603) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 15503843527) (lf 9298167940976811344028)) (node (node (lf 981886983818403986) (lf 16175079617) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996995733) (lf 5436465227) (lf 1859683)) (node (node (lf 1008911880453062808) (lf 3244349) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738222026805) (lf 414377900465750036) (lf 62129454243941))) (node (node (node (lf 1679517) (lf 62129856897103) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 1753174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953526433) (lf 122610245066955)) (node (node (lf 118208171548823) (lf 16711884985) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 139653278580836) (lf 62125695688745) (lf 62125695688745)) (lf 14564335813) (lf 52232909938719)) (node (node (lf 10805813397) (lf 3211529) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 16040714443) (lf 1876069)) (node (node (lf 15235113123) (lf 3195211) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 52232641470535) (lf 132506789404841))) (node (node (node (lf 3422740499) (lf 140203773452495) (lf 3422740499) (lf 3422740499)) (node (lf 102266259726498) (lf 131953878499386) (lf 102266259726498) (lf 102266259726498)) (lf 14161600707) (lf 68725718605909)) (node (node (lf 119307280507029) (lf 8523726910) (lf 119307280507029) (lf 119307280507029)) (lf 132503030833321) (lf 6107553867) (lf 140202699612375)) (node (node (lf 3468267126628559306774) (lf 3178773) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 864792845361676440) (lf 16175079633) (lf 130307766132933)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 9076798001593970114710) (lf 7449976907))) (node (node (node (lf 29139004465171) (lf 132507192107217) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 123159530176596) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 139103322218715)) (node (node (lf 50031738724379) (lf 17114833089) (lf 50031738724379) (lf 50031738724379)) (lf 12148170899) (lf 7315529805) (lf 53332555735073)) (node (node (lf 53330676293661) (lf 3326245) (lf 53330676293661) (lf 53330676293661)) (lf 279255615845777434) (lf 14295916691) (lf 135805726957799)) (node (node (lf 96218610196643) (lf 138548666662936) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 15101272279) (lf 8389501029)))) (node (node (node (node (lf 1597587) (lf 1135039063399366860) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 117659824472116) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 51133398278171)) (node (node (lf 954848893111279762) (lf 135255098540210) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 1826911)) (node (node (lf 4093878299) (lf 1144052859925168320) (lf 4093878299) (lf 4093878299)) (lf 101716973625493) (lf 5302214727) (lf 6778806307)) (node (node (lf 3422855203) (lf 3309887) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 117112149942421) (lf 62129454243881))) (node (node (node (lf 647215) (lf 8523735143) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 1884262) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 999920078253867210)) (node (node (lf 117657945956498) (lf 8389492828) (lf 117657945956498) (lf 117657945956498)) (node (lf 62126769446957) (lf 139653412798566) (lf 62126769446957) (lf 62126769446957)) (lf 14564237449) (lf 69825364418591)) (node (node (lf 14832345237) (lf 3178765) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 8781650092566125297862) (lf 55531981545509)) (node (node (lf 55528088969251) (lf 3178833) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 396364601467912214) (lf 136905372803301))) (node (node (node (lf 10403094675) (lf 1080995317645164718) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 116561118134336) (lf 4094009387) (lf 4094009387)) (lf 8338874188302428700867) (lf 53332555767885)) (node (node (lf 101715631349909) (lf 17114783983) (lf 101715631349909) (lf 101715631349909)) (lf 1080969475564880044) (lf 120410416455883) (lf 140202699579599)) (node (node (lf 14966595743) (lf 3326231) (lf 14966595743) (lf 14966595743)) (lf 1116998273120665752) (lf 6107603027) (lf 1062977070778040516)) (node (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 48934106603545) (lf 7449894955))) (node (node (node (lf 46731190542357) (lf 16175177961) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 15369674949) (lf 121510733455517)) (node (node (lf 87421711769747) (lf 17114734817) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 14027432139) (lf 436900846807679008)) (node (node (lf 10625756967207516225564) (lf 3309863) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399648923) (lf 14698569923) (lf 131407143526599)) (node (node (lf 95668787273890) (lf 102265856147496) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117023) (lf 14564384921) (lf 8389500973)))) (node (node (node (node (lf 17716936713) (lf 1135037413527748780) (lf 17716936713) (lf 17716936713)) (node (lf 128104984289445) (lf 126455917625396) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 414381199000682522)) (node (node (lf 1237015) (lf 17114783975) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (lf 15637995717) (lf 53332690034719)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 828761849185206420) (lf 7449731143) (lf 811075)) (node (node (lf 11208532131) (lf 3227973) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 121510330671253) (lf 66527500738601))) (node (node (node (lf 1695919) (lf 8523735087) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 2080894) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 990912328639266970)) (node (node (lf 18143619768341) (lf 68726725247036) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333678124) (lf 138555109113976) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1044953874766020804) (lf 140202833862875)) (node (node (lf 2214846487) (lf 3293453) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 1513262256791076940) (lf 468429893160960036)) (node (node (lf 55528894308389) (lf 3277139) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 135804250415255) (lf 136904835899561))) (node (node (node (lf 12013723795) (lf 62129856946257) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 125357211287616) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 68725987057693)) (node (node (lf 101715631349897) (lf 17114718399) (lf 101715631349897) (lf 101715631349897)) (lf 3959857203) (lf 119860593524939) (lf 9371954918371161194654)) (node (node (lf 12819095703) (lf 3277083) (lf 12819095703) (lf 12819095703)) (lf 33539064487979) (lf 5839151171) (lf 1062977070777794724)) (node (node (lf 1026919682362613922) (lf 105563317338136) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244511) (lf 66526963769429) (lf 60480387891242))) (node (node (node (lf 10182981046451145187346) (lf 16174948529) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 139103322218709)) (node (node (lf 120407060603027) (lf 16980582625) (lf 120407060603027) (lf 120407060603027)) (lf 31339638464533) (lf 14027432133) (lf 15101321425)) (node (node (lf 106113677893785) (lf 3309867) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 51132995625029) (lf 135805189808295)) (node (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 1144019871287689390) (lf 123709622493337) (lf 68727060930637)))) (node (node (node (node (lf 630813) (lf 8523751535) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 139650057355316) (lf 128105521225897) (lf 128105521225897)) (lf 106115557105825) (lf 122610379350171)) (node (node (lf 1252017190694215698) (lf 2039929) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 14027382921) (lf 69825498701903)) (node (node (lf 10805813403) (lf 3260675) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 14966989007) (lf 15369789603)) (node (node (lf 11476983971) (lf 3211591) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 972894631594852500) (lf 15638257893))) (node (node (node (lf 1812111379) (lf 132507192058063) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 119859250413626) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 3246879176145877762056) (lf 139104060407996) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132503030849709) (lf 1044953874766020744) (lf 123710025162911)) (node (node (lf 4228112411) (lf 3244303) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 15101206735) (lf 128108474425541)) (node (node (lf 95119098552483) (lf 3342685) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 8191327264458147414166) (lf 16175145129))) (node (node (node (lf 7748434236364146507923) (lf 508967238280806448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3984766962290204688420) (lf 138551351017536) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13758931139) (lf 105181121531399715726917660)) (node (node (lf 7969822186296669536392) (lf 1148553160883421374) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 6241755211) (lf 1843297)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (lf 279256166205636650) (lf 102157552558725185994768402) (lf 495453140528414758)) (node (node (lf 56627600613411) (lf 125354526933016) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 123709622509781) (lf 7584194661))) (node (node (node (lf 99516339626131) (lf 679987) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 136353804124246) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 139103053717709)) (node (node (lf 120409073901723) (lf 16980385985) (lf 120409073901723) (lf 120409073901723)) (lf 270245118056103956) (lf 15906480325) (lf 15101304993)) (node (node (lf 864779649745649816) (lf 3244337) (lf 864779649745649816) (lf 864779649745649816)) (lf 855787295844155546) (lf 51132995510293) (lf 9076843046387410583718)) (node (node (lf 2066251531580122365960) (lf 131952670539816) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1581121) (lf 16711950553) (lf 110016824881924623227781164))))) (node (node (node (node (node (lf 548899) (lf 139104396091565) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (lf 292768064666533920) (lf 1794139)) (node (node (lf 117110136316053) (lf 1859795) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 15503909063) (lf 9298167940976811278492)) (node (node (lf 1286173) (lf 1144052860462170336) (lf 1286173) (lf 1286173)) (lf 99517816152213) (lf 5436465223) (lf 6913040483)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 414379549934518292) (lf 66527500755045))) (node (node (node (lf 1679533) (lf 62129856897071) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 1785946) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953460897) (lf 122610245066907)) (node (node (lf 118208171532435) (lf 1121531562716496056) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 15638077637) (lf 69825364451407)) (node (node (lf 12684894365) (lf 3227913) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 14966972615) (lf 57731139264549)) (node (node (lf 8338730055520019054755) (lf 3244363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714830349899919622172) (lf 52232641372183) (lf 16712016103))) (node (node (node (lf 5570224147) (lf 140203773452463) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 51133398294557)) (node (node (lf 119307817394327) (lf 8523595838) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 6107521091) (lf 122610245099679)) (node (node (lf 10805829787) (lf 3227925) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764072) (lf 1080987069898670284) (lf 130307766132901)) (node (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 1777753) (lf 7449976875))) (node (node (node (lf 46731190509587) (lf 16175194345) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 125358553464916) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 10404224882845128286226) (lf 17114800369) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824099) (lf 6241755205) (lf 436900847076180048)) (node (node (lf 53330676293657) (lf 3162407) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559987) (lf 14698602707) (lf 131407277777063)) (node (node (lf 127004935774371) (lf 139648178307096) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 136904298930391) (lf 7315693645)))) (node (node (node (node (lf 1597603) (lf 1135039063399366828) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 119858847760436) (lf 101716168335497) (lf 101716168335497)) (lf 12953575613) (lf 52232909905947)) (node (node (lf 954862087250813074) (lf 17114800375) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442498) (lf 53332690034775)) (node (node (lf 6241361947) (lf 1144050660901912768) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 6375989323) (lf 843875)) (node (node (lf 6644080675) (lf 3350935) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 121510599237829) (lf 66527500754985))) (node (node (node (lf 148439304618014) (lf 7449927759) (lf 148439304618014) (lf 148439304618014)) (node (lf 3959791659) (lf 1966192) (lf 3959791659) (lf 3959791659)) (lf 5033730115) (lf 8191345281055680184474)) (node (node (lf 117658348617879) (lf 8389492796) (lf 117658348617879) (lf 117658348617879)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (lf 15637979273) (lf 105784551419033653416149022)) (node (node (lf 14832607389) (lf 3195149) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 1712209) (lf 59930162274341)) (node (node (lf 55528894275619) (lf 3211601) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 423386749323493398) (lf 16175145189))) (node (node (node (lf 12013707411) (lf 1144046262788145326) (lf 12013707411) (lf 12013707411)) (node (lf 7315234859) (lf 117660629778496) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 68725987057749)) (node (node (lf 119307817394325) (lf 17114783967) (lf 119307817394325) (lf 119307817394325)) (lf 1080969475564880040) (lf 120410282221763) (lf 140202699579551)) (node (node (lf 10671579287) (lf 3162395) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 5704933443) (lf 1062977070778040484)) (node (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 66526963769431) (lf 60480388087882))) (node (node (node (lf 46732801155093) (lf 16175177937) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 102815008792731) (lf 17114734785) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834789) (lf 13758980293) (lf 436899747296051232)) (node (node (lf 106113677910169) (lf 3162411) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 14698569875) (lf 135805726941383)) (node (node (lf 126455112851618) (lf 105564391079976) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866543) (lf 136903762043033) (lf 68727060930661)))) (node (node (node (node (lf 17717067785) (lf 9298240007367613317292) (lf 17717067785) (lf 17717067785)) (node (lf 101716168319113) (lf 131953475846196) (lf 101716168319113) (lf 101716168319113)) (lf 12953575601) (lf 423388398255423514)) (node (node (lf 47830433718291) (lf 17114783959) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 13356277897) (lf 53332690001999)) (node (node (lf 4093878293) (lf 3195139) (lf 4093878293) (lf 4093878293)) (lf 846776247694688404) (lf 7449862223) (lf 811043)) (node (node (lf 11476967587) (lf 3293509) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 990910679573217476) (lf 66528037642281))) (node (node (node (lf 13825851550) (lf 69826438291535) (lf 13825851550) (lf 13825851550)) (node (lf 96218878664867) (lf 105565599039546) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 999919527894007962)) (node (node (lf 3246879176145877778452) (lf 16980484317) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 11216124835161333661736) (lf 139654620758136) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 972891882010476680) (lf 123710025195679)) (node (node (lf 4228128799) (lf 3326221) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 1513271052884099148) (lf 486444291670442020)) (node (node (lf 55528894341157) (lf 3178845) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 122609976631447) (lf 15638241449))) (node (node (node (lf 14161207443) (lf 62129722499121) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 17114587327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187619) (lf 119860593516738) (lf 9371954918371161129118)) (node (node (lf 14966579351) (lf 3178785) (lf 14966579351) (lf 14966579351)) (lf 33539064487963) (lf 5839151123) (lf 1892455)) (node (node (lf 1026919682631049378) (lf 116558433779736) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 53332287332377) (lf 59380205174826))) (node (node (node (lf 86321931657363) (lf 8892402629997261095088) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 125358687682646) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 123709890928797)) (node (node (lf 120409073885339) (lf 16980582593) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524986916) (lf 14832771277) (lf 15101321377)) (node (node (lf 123705863938201) (lf 3326251) (lf 123705863938201) (lf 123705863938201)) (lf 7010609527555859234970) (lf 51132995624981) (lf 9076870068535266394310)) (node (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689374) (lf 16711885013) (lf 68727060930605)))) (node (node (node (node (lf 630829) (lf 7584211023) (lf 630829) (lf 630829)) (node (lf 128105521160329) (lf 1523770) (lf 128105521160329) (lf 128105521160329)) (lf 12953559217) (lf 121510733439179)) (node (node (lf 1252047977422446610) (lf 16712130793) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638143175) (lf 69825498701855)) (node (node (lf 10537361557) (lf 3326211) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 16040730831) (lf 15504007363)) (node (node (lf 12013854883) (lf 3227975) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 990909030104334484) (lf 128108608659625))) (node (node (node (lf 3422724115) (lf 132507192058031) (lf 3422724115) (lf 3422724115)) (node (lf 95669055742114) (lf 123157785346106) (lf 95669055742114) (lf 95669055742114)) (lf 14161584323) (lf 68725987057755)) (node (node (lf 88520954929301) (lf 2089087) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783081) (lf 1044953874766004360) (lf 140202833862863)) (node (node (lf 6375596059) (lf 3260687) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 16174948559) (lf 128108474425509)) (node (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 9076798002144061571222) (lf 16712016041))) (node (node (node (lf 1220629) (lf 508967238012370992) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 139650862661696) (lf 11879686315) (lf 11879686315)) (lf 14295802051) (lf 105181121517887267174711324)) (node (node (lf 7969822190145161576584) (lf 17114833145) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11289668610479358230546) (lf 7315497035) (lf 53332690051153)) (node (node (lf 53328528793625) (lf 3195173) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205636634) (lf 14430150867) (lf 468430992672604198)) (node (node (lf 56628003282983) (lf 126454038577176) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 14564384981) (lf 8389533805))) (node (node (node (lf 117108525670547) (lf 6577340466) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 138552827412566) (lf 3154468903) (lf 3154468903)) (lf 14430036163) (lf 139103053717661)) (node (node (lf 120409073868947) (lf 16712081633) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524872212) (lf 15906611405) (lf 15101272225)) (node (node (lf 1008894837821505688) (lf 3309873) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 846779546229620890) (lf 414379549934633028) (lf 9076870068535266164902)) (node (node (lf 3837174995301750325284) (lf 136350717116456) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260897) (lf 15101272217) (lf 139104396091621))))) (node (node (node (node (node (lf 141841429446674) (lf 139104127590605) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 52233044189259)) (node (node (lf 117110136348821) (lf 1859763) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 9298154428528259072156)) (node (node (lf 2214830107) (lf 1144052860462170304) (lf 2214830107) (lf 2214830107)) (lf 103916265447589) (lf 6376005711) (lf 827491)) (node (node (lf 2617548835) (lf 3162431) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 119311307530389) (lf 57731273498665))) (node (node (node (lf 13691617436) (lf 69826572574799) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123400) (lf 1835104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 122610245001371)) (node (node (lf 86871620378770) (lf 2072701) (lf 86871620378770) (lf 86871620378770)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (lf 14027366537) (lf 69825364451359)) (node (node (lf 14832378013) (lf 3293449) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 16040714439) (lf 59930162520133)) (node (node (lf 1351717) (lf 3293515) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 423386749323591750) (lf 136904835915945))) (node (node (node (lf 3025491222364862709779) (lf 1144046262788341966) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288703019) (lf 138550948364346) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 68725718605901)) (node (node (lf 101715094462601) (lf 69826371108926) (lf 101715094462601) (lf 101715094462601)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 140202699612367)) (node (node (lf 10805829783) (lf 3277077) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764056) (lf 1728595) (lf 128108474179749)) (node (node (lf 99517413531813) (lf 3187075) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 53332287348821) (lf 7315677259))) (node (node (node (lf 46732801122323) (lf 16175194321) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 126458065109076) (lf 12685025453) (lf 12685025453)) (lf 14295867589) (lf 121510733455565)) (node (node (lf 10404368998033204142098) (lf 17114800353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824083) (lf 7315497029) (lf 436900847076180000)) (node (node (lf 10625612834976808796184) (lf 3211559) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559979) (lf 14430134467) (lf 135805324288167)) (node (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 123709622509721) (lf 7315693613)))) (node (node (node (node (lf 13020446866) (lf 1080994217999302828) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160359) (lf 123157382692916) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 423388948615282762)) (node (node (lf 954862087519248530) (lf 16712130791) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (lf 14027382981) (lf 53332690034767)) (node (node (lf 2214830101) (lf 1135043461647171776) (lf 2214830101) (lf 2214830101)) (lf 846777897163571364) (lf 7449731147) (lf 6913024067)) (node (node (lf 2886000675) (lf 3178821) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 121510599237781) (lf 66528037642341))) (node (node (node (lf 1433759) (lf 7449927727) (lf 1433759) (lf 1433759)) (node (lf 3959808043) (lf 2031736) (lf 3959808043) (lf 3959808043)) (lf 5570601027) (lf 999920078253867162)) (node (node (lf 117658348609682) (lf 8389361724) (lf 117658348609682) (lf 117658348609682)) (node (lf 11215908654132681343016) (lf 138554572243056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15638143185) (lf 123710025195735)) (node (node (lf 8117414157133615939732) (lf 3244301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 62128917192783) (lf 486445941139456068)) (node (node (lf 29140078370853) (lf 3342673) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 122610110881991) (lf 132506789388457))) (node (node (node (lf 14161191059) (lf 1144045712428351662) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 119859653066816) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 17114783935) (lf 101715094446217) (lf 101715094446217)) (lf 1080969475564863656) (lf 120410416439491) (lf 9371954918371161194702)) (node (node (lf 12819095707) (lf 3195163) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 5704933395) (lf 1044961022799544484)) (node (node (lf 810742502202319010) (lf 1245208) (lf 810742502202319010) (lf 810742502202319010)) (lf 1564735) (lf 53332287348761) (lf 60480388087850))) (node (node (node (lf 46732801187861) (lf 16175145169) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 139652204838996) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 139103053766813)) (node (node (lf 120407194837147) (lf 17114603713) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834773) (lf 14832738507) (lf 15101321437)) (node (node (lf 123705863954585) (lf 3195179) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276715) (lf 8043744303020015894674) (lf 135805726941351)) (node (node (lf 126455515512999) (lf 116559507521576) (lf 126455515512999) (lf 126455515512999)) (lf 140200551866527) (lf 15101272277) (lf 62129722662989)))) (node (node (node (node (lf 11342651529) (lf 1957999) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160357) (lf 136351522422836) (lf 128105521160357) (lf 128105521160357)) (lf 12953575585) (lf 122610379350227)) (node (node (lf 47830836387863) (lf 16577781975) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 14564335815) (lf 69825498701911)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 14027448523) (lf 15504023779)) (node (node (lf 12013838499) (lf 3342661) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 8117540287063797563540) (lf 132506789404901))) (node (node (node (lf 1204243) (lf 69826438291503) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 1810525)) (node (node (lf 3246879172297385738248) (lf 16980484285) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 97318524526761) (lf 139654889193596) (lf 97318524526761) (lf 97318524526761)) (lf 1044949476048404616) (lf 123710025162959)) (node (node (lf 6375612447) (lf 3162383) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 14027448525) (lf 486445941139210276)) (node (node (lf 10773132750418941878306) (lf 3195229) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021037) (lf 122609976533143) (lf 16712081641))) (node (node (node (lf 12013756563) (lf 508967238281003088) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 131954281152576) (lf 7315234853) (lf 7315234853)) (lf 1459212463857246274) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 140204310388927) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 1679437) (lf 9371954918370892693662)) (node (node (lf 14966841503) (lf 3211553) (lf 14966841503) (lf 14966841503)) (lf 34638576115755) (lf 6107586627) (lf 61029808365639)) (node (node (lf 1026919682631073957) (lf 117657945423896) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956079) (lf 66526426865689) (lf 60479716802602))) (node (node (node (lf 99516071190675) (lf 811091) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (lf 1468220762757849154) (lf 139103322218701)) (node (node (lf 102815008776339) (lf 16980517089) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986900) (lf 15906513101) (lf 15101305049)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844221098) (lf 46734814781461) (lf 9076870068535266394278)) (node (node (lf 26940786663433) (lf 125355600674856) (lf 26940786663433) (lf 26940786663433)) (lf 1144019871287591070) (lf 14564368537) (lf 68726792429645)))) (node (node (node (node (lf 147339658756124) (lf 7584210991) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 1572928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559201) (lf 121510733439131)) (node (node (lf 87421443301523) (lf 16712130745) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 14564253833) (lf 52232909938767)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 13893198023) (lf 15504007331)) (node (node (lf 15235080355) (lf 3342663) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 990910679573102740) (lf 136905372803303))) (node (node (node (lf 5570207763) (lf 140203907735759) (lf 5570207763) (lf 5570207763)) (node (lf 102266259734699) (lf 125356808634426) (lf 102266259734699) (lf 102266259734699)) (lf 15235326147) (lf 53332555816989)) (node (node (lf 84122774184073) (lf 69826438225983) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849705) (lf 1663051) (lf 140202833862815)) (node (node (lf 4228112407) (lf 3293455) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 15101206733) (lf 130307497681061)) (node (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 9076770979996205891734) (lf 9150666052579048063144))) (node (node (node (lf 29138736029715) (lf 508966138500743216) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (lf 15369543875) (lf 123709890978005)) (node (node (lf 7969822190145161560200) (lf 17114833137) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550840499) (lf 5436448837) (lf 53332690051105)) (node (node (lf 53330676293663) (lf 3227941) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205571098) (lf 14698586323) (lf 495453140528185382)) (node (node (lf 56628003266595) (lf 131951596797976) (lf 56628003266595) (lf 56628003266595)) (lf 11732417495893935505438) (lf 136903762043093) (lf 7584194637))) (node (node (node (lf 117110136283283) (lf 2023651) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 139652339056726) (lf 4228243499) (lf 4228243499)) (lf 15503777987) (lf 9298167940976811344076)) (node (node (lf 837756402579759250) (lf 16712081601) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740181) (lf 8707854109071898132676) (lf 15101206689)) (node (node (lf 1008911880453079196) (lf 3162419) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 855786745484361882) (lf 414379549934632980) (lf 9076870067985174806694)) (node (node (lf 3837174995301750308872) (lf 138549740404776) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738222010417) (lf 136904298930329) (lf 132507057823949))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c422384d0926f271c49b4cc388761342660c8db07ce243a65fc02d013624f44e18948997b0b4c17a4cbb855a217a65cc30b0e9d32de45287b71215327e2ee8c9e996b01fc1884cb380ae03fa658c8970016122405385c2995f0cec2134cad879e230a655c05106f132a60058051187d329e174888a97431e0c5d04ca58d222eba651c7a5114932860f28776993f157444b8adc993b206c4614c9b88e2169a64cc79b0e95325e44a85b8992b15742dc4c938e2e072c3ce874e99230f544614c8f801200342b74c8d8e0e1cc249dc93b0059322e3cb874a991311742cd4c87847a0dea642c47f0895320e00580fd187d320644a85bc98ff1f7442c4c7d871e22ba63dc7ed115531e616f837898ef2064386875898df01746374c7580fe0c521fec3fd0dcd31ce2ec8c5098e30d14042834a98df11342cd4c6d98b6222a635c1b3166531a60d9873298cf1f643974b43968600b2632c4850f4a17a425d4c638baa3142630c06d05f1317e2eb891298bb0e0c1ae4c5b8012002c3904c59888a10fc25b4c57889a12d262ac3cf1189314e1c088ae98a305943734c4f855a2162626c81710e9312e2a4857c989306644454c478ada03fa622c7070fb61cc2621c5490afd31060ae86ea9257007c26389a1125530fe2688634987b0f545ad4b4d912a2d3261dc721111530e64158758986f206c61ac697118130ce2a4864d0afd30c6415875a985f18dc2ce4c2d8aa62442615c68b0c5530a632688aa984f1f6445d4c258a9a153c5774c238e0e1f9422a872e98431f8c4564c1f88e212da60ec7070fb61e3c39749159392245257bc16312eb2bdc016491f92ea131c48f89a898371f5c3e784dd098d30663f18ade982f01a417b4c1580da2daa609c31f05a60e0c17a4c119256007a607c00d09a130363ee88aa98171524489c06d0afd2446489891098131f8c4554c07873222ba602c06d05ed231e1ea88c69343271c4d04c03887613b42374c018abe18ba5ffc67d10052ff602980a687830f0c1e04bfb89ee13cc3a54bf983d21dea5fbc5650aba1a1a5fac83d17e707a43bb4bd389162f4a5f8c897001a12245f7c77517db1dec41e81ea97d713e42374be98e2e1d3a5f3c5650c6a18ac2e180510cde03fa580c66f16012f9619d817901b92f8e1df831097c3120c3ba4bdf910a166a593c83d164d2f763d0877697b709b40134bd9837a2f5e0f1822497ab120c5e9c83b0ee92f463ec874a979f005c06e4bcd8d1a1b9a5e5c7d910b52f263d888a4978f0e645a54bc58c0222925e1c02d07be2f0649e89c313112be60e587af0e9926de57c89b6977f0e245dec7dd11592eee2f78598971f141c5c74bb9890a170a5dbc2df07520c3a5dac32f058a109a4dfc9bf128300b448f894097670e3c1ae4bb18aa21a343084baf903623025d6c0fd0c692e362b28b8c975721ec2c04ba981fa0dfa5d3c7ff004d2e9641a88c097471ef4452480588d61d2a401c80310092e864108b9f8e0a1d625cec7050eb92e6e386875a97331c1441087830eb52e5e49c883300592e56242877497270a5c01a4b918d361bac5c7c50911812e3635785bc900b20140134b8b91222cba3b0c82b0ec12e263388b8788ce16524a6c9c712992e160ab83f6970712142df4b819062230a4a7c9c9129d2dfe3f6878316652df634b88c496f71a5c5bcc82b11812dde2d3851311812dd641388c096e71a844624b71876a0de25b7c30d0ea12db6236802696d715242c04b69871222ba230c4610b292d9e404802696b322545ac4b6588fa16fa5b1c51f09a12d863de8b5296bf0f9c5714b5d8f7a2d425adc69111892d662ae85db0d7216f25abc6c50b852d562af865f0c5d0f061e0802696a722442f488a496a30cdc4524b4f9042230a5a6c6c30b852d2e31e88ae92d327144b44b49890a2ce25a3c4750b4e14543ac4b45890a1dea5a1c93b133b27144ce4b419056230a59fc5510d3e2cf623a85a69677151c2c04b398aba17742df4b37912e12143d285e90ef622142df4b3585a60e3c17a4b338e0a1cc2598c3bb004d2cbe2ae85df0b7909d613a8232965b1d3c3a684fb1002009a590c52716412cae38387db0f9d2ca60f287a70ef52c9e41d8034964b223c4454b238e0e1f8c3e64b21853600d258fc7070fad2c762788263004d2c6e0ec81a4963308ec1bf4b1790322a4258ac88906d618ba589c23706f52c4638d888a961f27640368a0e95af2b5c0034b0d80ba15fa585c89507de1b3446d4b09825a0de2583c0fd0c5d2c16238852a9607232c4454aed800e06d45764b018cda009a57fc2e515fb0b9c0074afb8bd616fa57cc9c912ad2bde49c8af5803e245e48b892c95e720643ad49119222001a578c06f15df001c576c01f1222271c4954aeb8f1e1cc2574c02d0a662b96572893695cf2684572c9c713552b8e16f83a906f12b863f68adf873222b256ec4850b712b6e23d8ad9899e112a56bc02d122a272449c4ad5927200b2569c1e50ef52b46042859a959f072c3a74acd94261e2450a4ac195822afa565c31f143d2b0656081cb1593287c563c32913d12b16533878914d12b0e235859495830c641878abf943e0c7c5014abd957a2a7c553878315592af655e8a9b0f122a7255ec7850f1e2a9255dca750b9a2a3a55ccab91576297c2e68a629577174c2e48a72957329ac53d85c71529) (q (ReplayFast.packedGroup 6 0x38a60ee81db15ad389e1c182f69c4b2de45544e2387aa2312710cc9f16922e5429481550da9387e3a7874b04da073a70ec2ad0805386e1c581af05e938664cc898e9c2f0ab44e24e1593423042709c8c1175e38464158aa49c1f0ab418d84029c1b246c4a4809a9c171c5c3cc888f0ee938263f08c109c0f1584232844a9c0b1f8457a4e038aa22892700c717100937fe151885c9bfb1cc456a87e515e937ee1ee83db12e937e64478a2a84b706c41c282a7045a096a6fbcbaf13f537d64628a329be715446eb4df1928a24ba09cc6110272183a6f7ccc910f937b653a868d150537ae3468a249bd30b4c6f3c5491bad37963868a9a9bc711646f0c007132d376e169887c9b8f371c07241398b4e16a46ed813910fa039416a891912a1377e0998041020e039212dc7e704b537763c387e71365376e382870b1ba937661698dd78e0e21f26eac50b08f2001c4cf4dd38c96374622a857c9b9f1c3443e4dcd923226926e5ca0d0d1a282a6e4ca610d1a297a6e3c94f15a937162a885a897231b9c5c8864b12e9370e6e18329063e279a6e1c9ed0646281a6e0c9e90646280a4e4c383139136fe6df8dc115021a845394dc18d221a5c5384dbf953229fc3468a8c9b7b1b2c36680349b77146c29284ba9b73003c22285be9b6f2a5455689e10dce1b940b0815d1b6b14c429789748947128c25488749b67021c1de8310865b27a419689ce9b631f8c5144daf953218f45464dad829605f26d5c80d004e36a623687509b4f0a5414c81a49b4b07a43bf4da38f421dd26d0c5250a42112a6cfc15501593676292848c98631c346184d9b943a366667488c49b1f363c6cbc7e3154536565d78a2c9b2720643e64d9182a203fa6c7cd8b1545363638387e30e5d362e383872e9b131f743f18a9c9b0f00bc36b46d385c2222a367c6d300621b3a054c155015135de22e84b49adf35dc6b74d8582aa02ba6c1c71d0ee936063c88795153d35fe170888b03320c3a6bcca8f0bb2276a6bbcd7714e617444ec49bd937a35e44554d7d8b3604ac2ca4d7b85c6158c4454d79915a0e3c507863d141935de2e685d913ad35d604280d8996300241718cb09ae731f445587ed142135c63bb849d0efd35be54a8a7b0b9e27826b6ca0f1416173450b4d6b804603fa4e1c1951385358e0d98b34996301fc5f8c313062209ac0e849bd937a22aa594c5f519452726169831b03660bd24e3c5f5179127160b283270811270e12f81ce937b28f431e8a3a936706c459949b18e3a2fc24d3c5c71865268e2b38cb0931b223c59449878512358a00fc98d003d001e4c6800692c726344b1494b931a252a494c98d125100b64de802c930326f44d34927937a249a498c9c3126124764e1891c9237270c48d4919938a24624afc9c512bd25164e28944924b271449242dd93920b724bfc9c9134525be4e4896e92bb27244ae493d938e24f249ac9c7126925b64e3898692cb271c4b6493f938e25922adc9b30ab524f64d8855a85bb260416e493592fe0b72016c93f005924c649e802c803f24d400f492f925e007a48ec931003d001e48e80069237246c00349199232001a636c05718d932a62b68ca8990715b46414cd18e0a33423b0c70d0ec133963cd8ce49a3b0d0468e4b7185be2dc2635c78718d52fd638f8bf497f31c7c5fc4b298e3e2ca26b4c7b116a5349e12f8d2687eb22441fa4d6786662eda682c32f1a092d2644b8b4884eb091c13a4cc389da330a6b2c7b31149358e12e82ca9ac3059418e84049abf04b43448d5d804a0f326adc4850bc612ca6acc205096d355e34587009a8f005c06f4bd3912e2f4a5cac897172924e644b888a925b352c418802d127227244968d470fd61fa400f4d5588d21d4a6a9c15106f135462a88a5e9a9f045c4574937926e00b26a6c2630479352e3298d49874222ba6a3c8ad11560e841cf8651003d351634e88c49a87045c17b4933803e26f44994d418d4215442d34d3f90ee1cba69ec88906f134ee07b800e9a7318f45304d37903629ba5e0cbc10059245648a8006932b26f44ca4d358c7a3032699ca67105629ba698c2af122f007c48b8978886b10d423b4d2f803e115c4978993938a264a696c02f047934ae4d6899193922642694c04b023a023a693c19503a9349600b80d49a47097c11e4d218c6e22ea68fc19d03360dda68ec0170c02037268dc63d1155346612f83769a2f2ebc5344d158a7e1c02689c4f1102134463488b789a1f14d4572cae50059343634888c09a171a2c4604d098fb621622ddc8810b75341e22f874a9a0b072c5db4cab85ce32aa681c47d0b71340636188da99ff15944454cfd828a046c0be4cfb84562caa67cc44d0a5a12d267bc859034e0a7c10f4cf58fda2162679c55114c12e9e234874a901b20045d3480b901600944064c6d80b231b2678c02d126e25da4ccc9c7133133be39887370e12115a676c791189d33ae4618ce987aa287a673c0230042203a672c717165f120c3bd43f582a6055c59743f387ea00bc1f94ce38ca622bc08886e699c31aac4624cdf852a08f266ec67d0cf6009a33bc6770cf2009a66dc69118e5085e10b82150979336634a86eb19af14142d34cd5804600941e44cd38b8e312a668c7850eb9333e189830f0252022a666c1bf0e99332e3d5875299930b4c50e4cc78aba177c2cc4cc58c5e) (ReplayFast.packedGroup 6 0x47402580ff1a2f10ec2768db680c7018451880630d22289431b8d170d1630042af862b0d2e0d344f889cb0bc216542cc843b09da020c03c80ff1b6f00c42684d1786460e34723868b0c6e300407086dd0d361a742b882d3020e345c461835d070222ec2188d43903628b268bcb910f2a3ba25c8ca2d11f233a21c6c2d31a85018e3488a251462157c3458669180218ac07089e90646391c34d869d0ae20b4c083806311860d741b18381071a0a0445d893112b23b8c516843191f21ff452981b30f2637f2031c69b0d3a0f6c45f8edf1262256450f84bf05a623e45168ee3071a32f417b81a900ba018c2ce891509da1c4c3e683c1184d01860308a2683f71e6c5ca4061972207ec46283d51a2e23141ea83db07ba2304218832100c229b45358a611496176447c8e4714d2209c60b8edf15ea36d431d86e480c338ec0308a888863288446283d51d0e394a0fdc6910d3a1a6c4f98a8b14c22a242e984311c8e3b940fd83db07aa3b7c4988a4f1c92256447c8167150e36d43764b919b6e38ac46283d51722345e6fb89fe972323141ea8b911a2e23141ea8e5300c323141ed83dd118220c40304b91972228826a1c38d1a852e4646283d50c9e394c46283d507b60f747238b909c5727a436e869b0d3a38ac1908e9b14da29ac72381071496305c47c8a690f2a3274774c8bf1dbe215c754c4e915e93a6e190869b0d3a18142188ab31d52230c6b08a5911f22ab44148e9b15a93aa6190869b1dbe3a6e70d8e489c5728843028e2a9707225c5c14e2b945e1a6c7238e491dbe07ea6dbce2b145e27a45108db71d0d38ae4f48e2b1442181451784318d361a7403083db086138ae7158a209d17206c5344e2b8c0a28bc2e98ee51c5607ee1918e8b03f538ae191869b0d3a0f6c1ea8ce9146223e449b8ea9145a25542988e2a9b6f23141ea83db07ba0c846db8a6d14d6292c2ec8e4711f229a460b8e9a9b6f0c8446283d507b60f747748ab314b223e470d85d5016236da774c5d51cfa018260bc2d3071a305a218c06d06420b4c21882f89cdb1f7c736406180da0c841698e4705f206a40304df793da23e46fb4ee783b21d7a68bca6d149623e468b4e539566296447c8e529d0f23141ea83db07ba391c7728b9083f70c8c74381fa9dcb0c8c7314ee39b6a38aa770c9e313a623e44ef424d872222b4126835a9bff20a46ff4edf87ba0f6c56a49b38ff226ca76bc3d51dad3b7646283db07ba22bc45586e51cfa0e44271897486bf0d6c1af82db01cd3b6e2fb8ac29db31fac4564ed787123b560b284049da72b543f48af49a73193469c4ed188d62fa2767c63d14493b3609380de9d3b3a745104ecb8c7a31f2764c13f026a02e2763c7050f0e1cca762c7c910f93b0e32c891d13713b06497895f184206e275fc8c51d77352c75d4ebd918a3aee34d869d18fa194470d8af51c822b5275cc0390aaa16a275bc1af05f53ad641889369d67177c2fc89d69d6311ac3a94eaf88d6166a755c38f115a31f43288d4b07b60f7475583db07ba1a6c56a87eb15e93aa61ea83db07ba3aa2020c555008216a2754ce1b15ea2b5434d8ea89d5b11942ca4eab925a23022adc001000a156a754c95715aa2e3c0b386ea9d4f04d437347c586b61f144614b778d522dda752c5130b4d3a8e3548ba49d433a745134e9f8e2621f274ec64d18f939f634d8e7c9d3736d43724e99911e1dfa032c5d3126e2b547248e8f0afe15f422a84531822019448a444f8f422e52030c5d3126e2b5472480611d1e15fa030c06b00c2304422789149d2f25fc56a4e958e161c2448a4e938d2e39a2748c81b15253a3e2a6854f12293a2e2188c129d0f386c73181a908623a1c1ee83db117e2e426b0c3831ac139fe2a48a7e970717ac5c14b918ba639fc0b38b9083f70b4c2e982f900da019c70d8e631186231434e869b1d162e5c49b8ad5124225544bb8c11129e39240b380e70dda0d8c298818f00260acc0fd4e8b84f60a0414281fb06c6039c4a8892500253a1613d828503f92e5e2e98e848863174c462869b0d3a230c73181a905a610c40d78e49172d10c67418e8b0a9a15f4218887c9d17246c48c89531276039c7454e8d8d8a00d2745c28106c53a2649b8ad51822392422a85849d0f174c73188c111861a7434d83db1d0b24dc49d8ad51822392422789191d07153c033857e889f1534227857c9d0317ac2de4e7f92aa255c49b8e491cfb2e3c3724e7b803e265c22c4e79903629e273bc82114a939d640d8a9c9ce7206c52b4e7183b230c2737c5e9097939b642c8857054636d2735c51f08821342734c5490b51399e1c18e6582be1012731c2d3071a398603782f69cbf1f3c26e87d69cbb11ac2ce4e5b8e2e1e5c3a647ef8fde14c442b4e598e0e1f943e74dfd8e0e20cc6fe4e5783661e4c646410785a60f541c181069cab06cc65e4e53975e2ab2150c1b30e6d041e17b835d08063584202803b020e0a840398945127539463c88c449c9f14846614e4d8abe19a42fa85989c9711342c04e498c9e192c57a4e478646386e1698e1a9c8b0be443b85770e65390e0c981ea9c8320cc4614e3f835206bc6124e3d88e22e8271dc6390a96244a71cc54d0a9e2442489c5d5122538de2ac89189c6b0f744624e33993e2a12637c73318de0be2718c691144938be3898e2d8aae21f2715c1670dd9))) (q (q (ReplayFast.packedGroup 6 0x405e14d83f6a02b0e642014e61872e3982809c7a7114940464628b810d59403e48a8f80a01b206c595500b83d61dfa804c7f70542401e27288aaa00b00ec0725003873e3c8a800c5350dd93ffe2af859c9ffb0e944c2c91d13093fee32a88aa88170c4c20583148a1f143c7fcc42d098d3a9e34c8ea69fef193463d43a3923a26141d14ff58d9218aa7f9c64d18193fc62fb80d69f9700bc7e54fef870222b27f6c3e7075e0dda7f5c3a906ed399e1e98e669fd30f746a24fe7864a30127f2c8270d5223227f1c5c918853f8626f84e11895043e7ef84050226043c6214fdf823204546214fdd904e1a6c4604fdb857a0a727ecc38f11593f5e0da839505e91c9e39388aa9fab15ec17c472790fa1c9c2be4fd38f2606cc3984fd182ae05441bd4fcf8e121c2c4884fcd81be036c0a3817e9d3712e474d84bc9f9700c44254fc99d0606d40d68fc780de3f1622a845315dd3f0e29086329f83053c1f84fbf829605fa7dec6971b353d0e2ed8f429f7706d46464fb986723ede04283109f6b008c01088129f67110c28c848c9f6311cc23a8ad69f5f0f141e380269e6f15242e58f369f5b150c25d4fab887212327d4c12106f9302e2e58c0a9f4f098c1be4fa586f209841bf4fa384fa063c1194fa198f20df41498d4c9f3f072c3a64f9d855a1e5442e4f9b8e0622147b6cf6d0e5d1e463c88d8a932314cc4c889ac9f3322b4455839d073613847a04f9790f20bd27cac4d908ad2bb60d68aec9f270e7c3fc88ac9f231c2c16a887c9f171c143c188211f161d627c7c2551f193e2e41088c10a22230c7c581410f061c143f68857126e25044d5899f0e5e144421584df08ee1a5c2994f8d95ea3e027c5c28317313e261c782f69f0f0cc45db4f85912a1b2c42188da9f0705340534f818a223dfe0a08ad49efb017c16b82f69ef716642cd812d16d93de63da801709712bce3868af29eef1d143a384fe9eeb119c78146a58d4a2e9272ac3231ca93dce2a989149ee333a479c89031df93dbe33a8671004d3db622685949ed7152c6e74f6988da322a7b3c6a511813d962a586109ec701240444f61993e29f2159c2b303f93d7e2e48e689ebb1e3c4fb418d831a06e27adc06d016d3ce67798f389eb31fb442b4f578c8e19246fd4f55863a30127a9c54913dd26fe2af865f0b311ab64df86ac9ea330c45524f4f92023bf27a6ce5114513d2e35d86b700693d261ed8f479052230a5b3c80716cd3d163398f438aba16627a0c5331e7f007c4d74f3d8e0e3cee3ed872e9e733bf479c8a2d19d2327279cc8fb14613cde03685809e6b17bc32f855f15852b762f18adc9e671d6443b85a69e63223c3cf88a49e5f3c947958c111e5b19443f988aa9e57194c794c393115d3c9e4c9892e9e4b0e44791c7f511593c861c888ac9e3f0c9c0b284069e3b1c440ed875a9e370aa478cc7e110b13bf677e8a029323264457a81b119dd3c5e4158a129c031e6c7004bdf8bea1ec42358bdf0e9d3c56492892e9e2705940394f118dca04dc3764f0f8a62139c42b4f0d889a3c2e2a5857c9e1303841b04f0782c6045c3734f058e321c6c0074f038aba17742ca4f018bc2166277fc55f0cd2166277eca3300c301845134efb8c022f22755c7f310ad326e2a48c9a80c327a475580611d393be63d8874c9d673acc4564ef782ce1b9a77ac64d14413afe456864d1d671f7453440619d5601846748ebf0636287a60bc55d0abe36fa1c5c5530b4d01860308eab1dea1a4451288ff182e0e2c5168c7d0d361a74328865311860e3c4148ad5115a1fd457a438b8d2e3acc2af838b18f93aee15487f510b10e2e329869b07163b7a60bc3211d7631f434d8651182e3b7a316cb8b198e01243164ef59dde0182779ca2d1de30e3c5de438b8c6e19442cc805d07162bd2777c8ff1b293aae75589e89ddb18cc3178e4f0b293aae0308eab146139460d98e509dcb15242d34eb78f4a2e52755c8f511e23b947558eb707aa3af2651c60119453bae21b84789dcb28b45d7868b0d2e3b94774c3d519393b96526889119d620845268a550aca3b8e2f48adc982f0c8460b8e1b15e93af61c18e0e9d6f32945274eab950e30f452b4e9b8a321512594c88f16513a1e6c8863287170b4c1c58eb696c717d4561462d8bbe157c663859500c6022421c862d00462d8a4f9c9f30c5501865178a271b82018273cc82b13f101864f480611a963aac75e4e338f2e1c5c3fe874c81c718fc0714df787aa3582030c061144d038e071861080c3018451841fb8e2e07ea613c82b15512e46031863293e70544319416782ce24c44ac4431998618ca083c6eb09c21b9a030c061175e2e444624063823a012c044406180c2018c559868b0d222a2434b8a7b069a041a031ca310d2e1a443458061069a018c4f989f1020f17746fb406380c60c9434d869d0d221a2c03085711c8e309c46184311b7e041c52788f9150e20847194431864a305c34582d3069a19a46fb8c0101c20d741c0838311761a5c34d869d0bba10c473c4c279c8e0c9460b869b0d3a1a441ea88bf184e293c76f88f915ea2a1c3ca8e6c984f0c9460b868b069a37dc33488bf07aa1a5c34d85dd149a3b7c47c8af514f2135c29887950782309c42b4e53943e38ae47c8a2c80c701840318a310b8a1a44345834d144a37de2af86690b2a1664600862b1b6f) (ReplayFast.packedGroup 6 0x190c5405195892a126c27f519389de13428c8d18d0c6a18ac090918f89ea1a228c6c51709d615128c5cc030c6a18ac09084f90d114626036831d2089461e09483cca30b12348c1c4b9097613cc237518187d200d28bfc017045145f600b8226a2f30a6401a50919a7222aa7ddc39921213dc61758f709e7307cc79c47918fb61e426dcc8bd22f10186175806090931f9c7dd484790fe36e23bec11d004d1de63be87788d07211c01988488cff19fc01186828273154409c5091874242427b8c1f31ee12eae2eb8baa9e7322f479c517b85a63e228bcc2eb1e71018645e8060a1831c1c8604f698ffe3da26eac4331ba930e63868c389b7322146dc49b38f0e26ca849c83d2125328e4478ca29b4b1c7c6d24f458bb63d127cac42d1f2945de4468a329c0f1c647034f8380a23e0a8bac4b90a3212f28b9c5250f4a1dd25f0cbe1006945c65368ab71d2629f28b7c64d19a545b600481c5199d45ae02e8584a2d30b944454af782be2bda8b3c8950aba222a8b2c0090111458e2f584bca2c3323c445515f8d362e928aec085066a0c4a8adc32f061d456666380491715455e449888aa2ab1e6c3bb5153833a07aa8a8c799111e22928a7c341174545362e6903ea29706540e84985876a22ea1d3c985074d45266da885ea28f17dc2cc5145810a0c525a6c5651699450e004808ea2830cd42fb80851a8d44fe202840904f20ac269fcd3f0af944f647183f0a2771c2c0c38730a2731e3c6224bdd912620e45ee5137906e230c141911ca26b203c45d513384a20bd2898c7070fb61e3c897c1a70e6126564ca897ca25b002c044512b8bf23cc2894c6971dc9449e12982590811449627484e30dd9448e1cd8af4a2431a2c64f511f84a20ac288ec7050eb53a4e2e38e92a2371f8c383911998421cc41c081a7061d445e31e8c08a22b206c67651138452089c0c981d4a223044c202510f8c92191c57a510d918a442e09f85a8a2130e74883c657115d44162fe8700a0f30a9483c51038e4e1162791c39b1e4544063fa88ad04a22162752c5151d492c1e2b68b06a1ff071418a50fd87ae20dc46150fb889a1d2a87cc821118143de455844d17a143d61c488aca1e7022c18a50f18a0e145442b50ef887a222a876c795189d215642a86ea980b0c4c0248cce97570c94602806d175543ae222848ca1d3094c20150e781fa0df2872c7e30e61353e1d08d4f05f91f0e30787c311813cfe79f8534a1c7190c60650e18fda1cba86fc643115543761c082fca1b71b542de50d9887e11ba86bc0fd0c6543560f88222a1a7347c0f550d180aa014c445477d90fe1df2867c0dd01be012405750cd810a1662865c6371811432625d8fab0979431e016896b03c143161c48a1ca1870ed416f8376a1831f6c3e650bf8016022a85bc313061e04a485b50bd85be0c3c85dc3b10766009a85cc2e10e360c4c187874d0e9e04a427d90b784de009a289c6971182169c28984789e8f09e47a350b58f4e2d42859c8ab115e1fcc1c98c10a163220c1bc837f025a098401350af866e0ce400c50ad81ea04ba855c019096d42a614d83f900622132852c55d2149429e38d8750a14b177c2ca50a38ada42862b5800ea13f13f409680269c6f155c71b509d85be3eda84dc897090a2d242278d832133028438f800ea12f150c3d08897090a178c6ad90992136425c84e846f180613ec84f90a1006a1aec38081470b81428641d86b70a55427e41e877d051621d284ec7a1090a178c84b909b112e15745a48c9f02aa1adc01a8bf5001e01242cc509ba1321e8424285e30a86356c84b8beb0dde327a84cc7a1090a178c2a190970976225c38b81fb17a61dec41e80350d76170405180a5003207940075097912e159c6c185b9107a3d2a6e3c6910ba634342be84551eca231473e86e502760a1c68746158c2a183c09d810d1b8d42562ce87490629424e3d181e70eed42461c7839f07be25b4608508f88fe1dea846cc9f16920554053508b8dbe1012844c2e1210f0b8c007508591862e0481c827b15a9420e23f800e9f87157c7e18c00a103171c83f40a980aa02a283fc1630c9e1b9a7d9c4bd1f6612e283ec129011141ee189804f199d41e61558974871710ac1c55077825a04841bd4fc99f92310a697c87d1156352c21786510c9a34ba83ac5f7011141ce13382caa0e30cac76a506f823e03fa836c4f5096d41ae35088c0a0d304840804f7f8a0e3dfa833c311062a0cdc0e85065912e1dfa831c6ab07b22322830c6970dc9417e1cc88b295db11542298aeca0bb0a0c807505b8a861e8425b4e8583ba3a143ad41ab836206ac57750598a9216040d9905708a60be417e887905ae3f7c398891904b224ba82bc1ad05aa0be282ac6a11c45414e3fc9051873622b2827c6a1175d2f061ca81b505f90f865e083e0a09b20ac648504b8d4e2312823c551208d4126238852d096d411e35085a8a08b059405a5043854a36d2820c3d912e940fe2a8868d0b5140f63268c4aa07719344575039826a04dc46250378a46134281ac86511b540ce0a08bc282e305c438050318f6a1d4a816c283205940be0c8818705e940b613b840290ab2154204502b876a0c52814c643115d409e2a586430afd40961f68376a0470e5417a9021849e100a023c067008d407e3818776a03b1934603501b8f461dda80cc5110eb1)) (q (ReplayFast.packedGroup 6 0x22ea952d30f0e8e1c6c36383e705ca00cc1e7890f095212943cd87b508d21c040f7815b034a0d9c11c802702460c545018a31145e370c9528a1e8ed31da40d2530f8d8e4c3c1b486311f86300a98dca0326364c769898ab2a637362498ccadf1156292c98bc64d14a14c3e363800d0f02234c98793158c56157c23784f3092614aa987c8cf07ce243c172844d0996300c7e1855f0bde26fc1b9888b0efa1c7c0cc8271053e4c349879313955e4c4660e8aa0a61f36247cd8a28a61b2a9c54f8aad156633d640c8cf4a617132c172800d261218bc1b9836901ea22ec483889d0f621ef4445819920294c262af846f0f6249644835307912e16fa8eed0bb23b94c160a68051015d4c0e554864315094c063c2911ca5ff1eb440252fd8ba6172454c86af14fd4bee0e5832f062d4be640c870d25ef1e243ac52f583ba20bc3ad42b383b60aca979c2c50f46089a815c2df20554bc62af8fc308614bbe8448314a5db1674975c05d05ed4ba622d84b709d6112a2e0c027077a1702973c1bd23854b9627c83bca5c71ebc90b52e185b6246296fc5510d1a17342d352dd8e1a28aa96dc5ef256d4b6616d887ca5af422444552d5910e0c4a950c71703ca4a82969c7170eea1dfc3ce81eaa5a349342f090cca59f178496580850b3213e466e8faf259b071c18b52cb810a48c2964ca290fb628b2963c7170f3a1dda70ec3291c394a36242928ca58b0a5c0f552c3980612da960cdbd193d426e3d0909aa57f1e843bc52bd8142016a92dc71724b54aee3ed8a74a5731f7453e52b78e2e1e6c8f752b5929a0392959c45d0b2947662ee91d8a56306b448852af8b3635f404452ad8de21bbc2ca52ab8f520882954c2bd043d48e64219238a03720e480d52a78912003a952c39908094a8e0b28a98a5431e743bd529f88be387a94ec99d125d4a6e8df8a98a53315a42b3800ea52f257c4975295891600d2949c63d18e50e1e1c38db4a5231e544fc42cb844e089413282caa51f009c236859485930994164528d8f521de2945c5f31ede1662944c1c5062546be42191aea50f12042dd46fd81b6035408d86fd02fd4a1615f8874a50706740cb8222a5030b84007527f9506299453a854b0b4d3ad64198eb48b5717242a485aa8b83020418843fd8b9a1a5c32688af07fa2df22ddc5bb0b814056019802716620b344058270966321c44358270877b0ef45984ea9873240542028adf180e094c84281131d5149f644885df192949ee4e792798656287a93bc79510ad49d60df874e9e3f0ab478f5273837a0c3a938c1c50ea1443e1a987ce9eaf3d248878f5724df209c7b34f5787ba3c947ab89372165443e7a48f25118a2e04353893715aa443c85947c78f8e183a936c019096949ae44481c1078a0c52934c70d1bb536a693483c5078e36a2934c889062a498c2c48b671175499e1be814f02014996345852511821dfc4158a76a4c722240438314a4c3236c3cd884aa4bf0eb41d58026a4bb25640b4525b8f362f8292cc8bb24af0ee492ac3b7004d494e1dc8b669b5322140138b671b5149461878c710629493e44088851086236c292877ea49b157451150e984b243a2810c2552041492e0808027029e0edc924c23906ed451e03c9146a48f491c4fb878d1535491e3c2879313f14916550879313fd490e54a86391511490612c83a2a0d30df41bb814f20d148fe2a4887ca47b1e140da8b3304b20bd291dc7a1107648e62418778a46f2a2c5b98ab6a46b1c143c2872ea46719ac3338026a46315742f0859aa45f22242b08563245b0c4c0de800ea457071c01350e58e0e4392914c26b03a9489e18e8f7ca44b1c7c911c71d001d48861368314a43f1b1c90ec6c90069486e66e8810a433221427d84fd0b39485e0e58f9f0e9e13ec85b52158e361c5c0f6521390fe22048f752118ad2029a907c12d07954836137826d062d482e34b85490b9a193461a8d4b0dce317c73e88c520720a1c0b34f078dca3c1c79f52098f4a12dc25986010031481e2dc85c30bd6029a902c56b004e2c04266862aa407072c18952018a4647fe2b28635169a18ac8fec121233947ee8fc85bd0aba15a404551f98092029a8fbc3ed06ee0a5446d4d5382ae354a8fac883110e1dec6c191f3853207aa8f8c6670c6547be2358ac30e961d3c6be84fd17b5404e4479012a3db003411e51eb911e1e9c3bb51e98f522d128f3c2e5001d479642288da9b8f343431c854b1042371a8cec14d2339478e4368700a3bf055c8ef51e18f2e1dda8efc14f0c5d477607a837ca3b71e1450951d9890216e28bec7bb22f9475e2978856a3ab06dc0f0893f12b5474e4218034a3a3303450a51cf8556100a8e6cfa312ca30428e5c0a3090200d2802c0170c0504f6309860f027a40128c0c3eb23014726052800e8433086400c51c78682351a8e2c09f001d28362a4854b14161b0c50651c383ca08928e0c5e50b7146fe3268c08a37b00dc48851bb8b8e44a28dcca151036286a7edc1931fb6075a8dbc26b06ed46d66088965046546ce0078239004d46c63588034a35f211401a51ad88722faa8d5c5c70d1a1b928d4ca3f036627aa8d3c31b13d1469631a862b024203fa8d1c441091946860108688a33f290c3f68a3ea33b014407f519b9096236a8cbc705232d466650a88191425465e3ac87870f0627ea540cd3914c6) (ReplayFast.packedGroup 6 0x4749bfc4a90b314d8e1698bb2a6bf224c3bf819d111509861058033006211349af871b0e8e4d8c25f851f0a423be425484ad0f361ed43d683f926d609849bec8ef07e14dee4fc8a4114aa3af45095379855a206463f4261a27a09829bbc0db01ba048c047426180120fc405781ef1462098444482d105c218bc694841101b62c3c9baca2126e71524511537194d2152453c4b0f95724c8443e936d26de3fcc5878580a6df1c34533426187e20694115823f04c2104420b90cf061e2ae4990936d26e23fcc9b78a90a6e3299c9b7c70d0fba1f529b6ca69142a30544ef536b8aca325a9b1c20b006200cc9b183f8a6d30f0445d53679472152451b53658952124c2dc5363a6be1d1c38d820b006600c400486c706ce18ac07f888900421e6c3da9361847e4c7a9afc20b006600c4006800908de300c01180ff06ce0fe299ac72f11564c5699a8a6486cf1b1c318420b80660b9410583671f860dcc98a871b0e8e1ebc3cb931ea62b082c3db9314a6b34d543458c549f6f0cc47db531584160d9c7e18369262a1e043d09358a6bb1f8c7e95359889a4d629adc03300620fda9acc8bb079e4d549ac8b4115514d664618d8d26954d5e5a08aa6a6ab363c55b534f9bca230c399934b90562a6a98acfc301ea157c018800d0d8e4d54265851f095212b43dd8c9711d6009c1f3817f26294c8e3998a28a62b166463890cf00c6070485e436784161edc10587ad06cd312655b8a6f26462a621b3c20b05ca00342378c03004600943d087bb189222149aa93150d6218941b381d7032a26141be83a912110d9e34582e5006600241e7836711764d2c9a7436785ca0d9c98f5351a6a2286a98ac00d0416300c4329314a417482c554534da69a2ada9aac6c7107e4c52624c6330c560da434586c10d8e31229a9c733154531a64fc8c6915354d465008c69154531261728009079e22ec9a7889918924d2a9a7cde5146223149a6520b95222a9c5338a1314ee0ff4905534d956a28045518d971fa6286a9a5c03300620c540458f8707ed40563d9931e8417405410593498d164d023b3c33724e5103e19b830e84170b9410587670abe3f0c1b480f506e6002431584cb0a3e009c93e84a9095a1ef42cc840f03324d1644e888aa68328b45d78a32a65f2adc53e8697152d4c969978a749acf2a4434b8a7688272ac453c86971525103e019803104e20b3420784131ace433c0444f518e3e2c923b3c20b0f621d9a707cf5115611d9e105901505ca00341e7844d0f0211bc601802509e6124c3d287bd261a1a2c36086b10ece22146f293251e7623d44c288bb03ae0e041b381a503b2383c9a0934518622a6a9a2cb990f2227e29a0caa510562322707cab11402286c7078a5ca64b1a2c9a04de58e0e37923b3c6b10d821a2c1e7863306e60da499281d7130a1d9c51853258d1600cc992870311764d0479dcaaf1e762a829a1ca9914de171c53f5341879e1d9e4628766a66f1cbc514532585ca4c7e0f781a48ecf4d0c53f420b841611ac105871b202a0b941e7844d0ece1b04358933f0f364c942a39338a6174d04556476784161c6c80a83cf089a4c7c98584a9092612943cd930d266e151c3b39325a64a2abc55b8a7d186e2a5a992cab926424c949a188c316fa2c5a9a1ca9922de29ba9a0ca6b1fe62a5299bc2e526714c36341852aa6171d1c38d82e500661594445862f112e0dcc770c1a50f6a07ba105d0151dc23f0c9a186270a2e12a410587678e02105c985420ba02a3b842af8fc306e60da49a18627099603d401384a9268a22ec17283cf089a1e043b387bf037609c414f820b261a069498993111b124d046c78f9b265e4ca2988cab114f22a4c34b93108ecf1ea43b39337155e2acc5508a1913fe1f6c72b533d94f61a5c54a5337879e1e0499e8d890f02280c6c793290d2e4cdc4fa81b3151d4d1e4fd8a9d155a395c50a5345806600c464f87bf07ee06ec1608270a6873b847e183691176157c80a844d0c564c741e7868b0f024c449a0cbaf1b1d2aee55d8a9ea67b23146c747678e3e07043b35311918a2ac2770d015001a11342378c030046009425484ad1dc2151c2b293110d624cf499fc8bb075e243299ed31d15724cb42be864d144d4c462269015180600342378023004a12a42568ee10aca221427982e50f024c7c318931506e61a0c3b281a5034e4c443808417120d4cee89c8aa0a66f363c39b932f8d2e2a3a770c0090c5618cc36086b106e62ae4996932f266e229c4c2808f1406243420b841107f6037c7708c1526514cde98e82e50f024cdc0cc9338a66f4cb455c82e5266e067c99cc89911154cde6c482e5034a1c0c994872f18964cd63268a8ea6670c3c18a833501154cbe3c087a9265e069c0eb898526234ccc9888ab926664cb46c4933510ee15243988a74a66b15f4326932aa6672a74998c7070e654cbe38f82e50ecf06943b3888aa6234c44559532d94ca29a460e8a6aa6572a3c60e8a94a65329ec53a8c1d14f13b8677089e1254b30744ed50158d8e4c7c95287b10d8e4c7c952888d07ce0b949948fc30abe0dcc1b480f50c56222c26581990f7a4052994c00d0d8e300c4699314a64f4c9c99489d50b9e298a994c5c70b962762993ca7314be17544eb532594d22a4c991c64d0af94c865398a5f1fe629e298fd30f09964962987c63106d2)))) (q (q (ReplayFast.packedGroup 6 0x402c9c192330cd218dc22693110f6e1ef43d283f3051a0a4c206841104e218b40e08cb1001d4c4614983cf0f024d541f993f91bca1e8498888c526561a5c99453f98f024f8c514840d17662cc29c1d3f50b76330c0a99382a7eb16ec8ce8634a017235480553938e061dfc6f2500ba716157c9f9820b0cd21134249939327ea18dc3c083f111da4f8c3818de510861ea480553f7952e173453e500b91264d7c80553f5806a4fce018814f27df330c31a539384164e2c334866b0cbe157c019802f07d2330c31a80ff119e31b43d287a1121d4e2e10584f9089a300c5f5800b0ad64f849c9863511aa055c1fc8b010f021a2c1468293079e0fcc1e0938b04e14f966258a64a727082c5f58c03079e11343c093e527264fba9f8cde527c54e463c09390a7df082c6018beb00164f842b58634a7db28c49f5d39711554fa65368a7d15664f9e2a485c90af94f9600593e10ad6235431a53e3a72e22ac79d53e18242053c07f53dfa1760c529d9c14f001e15b431753af8abe4ecc31753a1953e2ad455993af154d4d5e45d88d9876e0ee420bc469004d082e10584170e8e23649ab93a127be46c49e353df960e42849e7cb07277e18aa9abc03305260a348518cc321ae18cc007836901ea118c9e751b1806a148486bc56d21ad236646c935723614f761de8c7585c631d23e2cb4114820b4c1c787c51fb14f6e3ee93709d7f3afc45753d9940636e450e53d38b8616e42f68f82a3634f4c9d083f90066330c10590a311b2105c3a383cf2362220c31586330d163f0c20587ad27af231452493d7156d46c69e9841704160f3c9cc90a30e7646c29c7ca45156a4e3c4fe4f39948e2adc4ff8f3914314f5e5588ef114354f4e46c841704160fa439d90a3119e4f4a9eac3bd06294f4e9d091b127a31b1c01a48d991b20fca9e7c271004d4f3651c8db914154f2e3ee8a42a7931f7455853c380ae003a46cd3c311b2105c39d86c71986082c851888b0c66015c9e34c5d85a631729e3c45f001d4f165a08a54a787082c851862f0c56053c66193c180660fc28d8c88b0c5e18ac02b93be882f105c8d8820b25e203f49dc53bf8876003a9dec5991f864bc29ddc049001d3e265218f8914294ee622e800ea74300c49d053b39f864dfa9d4ca3f148a3074521530f866a0c428d8c41725e2053c7e1855f26fd105e6019389082e4ecc9d4930f11aa46c447a83f6a363105c60193a927664ee48d883af117546c698788d5271246c448653b9882e300c9d4930f11aa4ecc9c488f907ed4ede551870726a14ed63d3888f20154ea6105841727664ea460183cf089a1e049c98b07214218aa9d9c4171806082c1e783ed21464e643154acb959628ba20bc20b082e4eca9d4cc0327124ea29d9cc0327120fe460193a9806a4e9e363935da14618aa9a6caa10e0e3cea20bc417269a4d5e20688baa69b300c10590a3276a18aa99ac11f233943665518ab1183a2ad220bcc030416428c319862b082e43649d34fc380963f0a86cc29705361e041f486b311b243643d28a311bca11346c49336a1b311343c090d92637379479d8d8926694c2e9858ab2a1b3124c226877f0f52221c38e90d9001e00941e5804b03a20c5498d4417805e12b425490a30066124c1e788d50f421eec3db8de526ae4ed44818411082e103436b93b30b7e220c9d4934d1dfa4d7450253b380a24ecc7c153b591aa0fca9d9cfc301bd4ec66c488aca75f3e2c55653ad9b1a28a29d5ca471432296c4e489fea7533794226878108220c3c9a7c1a726452ece0d387328797008c01283ca84174d3c1058bb3274200d41f6855f198618ac9d3c68b1beb0f3c6fa53a5914222746bf534f84164e849a78034a747287c9bc89e8a743055c0a7939ea73b0ab452953979b124e5c5505381915a28fc1c78a10a69f00bc5d9855f00124e049784bb384162ecc9a7871b0e8e4e7401a80fb02ae4e7e6618630a73b0b9414b939b847606929cac3ed271b0fbc01a534f9766082c1e7844d1806124c9a78157006a2e4c1f6938d27294e663458df4a72f1f6c557539582ae00d41f6823b17261a2c17283cf0f024d649ca81a5034e28cc6f28733269623229cac88511760da431953598f024d629c9c68b272323149aa538d84761a2c17287810e3e06949c5c1a7118a4cc4551534f85ca0f3c318862b01f60dcc4428881006a2e4c14d83ed034a36940d3934e9d0f37949914bb3801a00245d988850e7611bc60180231d0e18aa5d9c20b095a12a4226938b0e8e1e6c3da87b10f5a330c5d95387948a28dc7f389d097670f3c9c3938d0d16055c01a8b930526069444482d105c218cc070811f023622ec5d98df4a71f3ce450b4bb382ae0f3c1f486b30d860d148678a3114062c3c5d99366a71b18c4077803517260a4c0d288890c554e2e1058493001a11342378c032712008c9c38009006a03fc14d938b0c6622046d2938c99eb280455b8aa31556297455882ad19e94e360d383cf269d4a6e94d8a6ea5fb4bf45375357a6ae2ad29a7cde50f021ccc9a78aa2a717002407f88d50c614e1e9c3938982ae053c3185387801200d45c980ff052618cc44481a4a70b00c49c1c03307f14d760308a4713d64d7451f462d8c5a3bf45248a3f14823e2c5214fc3823a03fa316cefd148d0986316927c841709842af820b006200247e1938181fe) (q (ReplayFast.packedGroup 6 0xd82a25d3bb0b7d4d4e31594450c654c467e183149d0f33245014871889a1e049888871110a151c444855f0aca15b45f5846f1806008c01284d70f421eec6f2941d11f223dc74386310d16366c55c8aa314922a645558a0114de29fc9a9857d10fa193c16d944303553a1e07f802f001e08fc0f78e870349512619880dc90e3508c9e893990952511c2378025180618cc0118d91001209043d08c5b00ae4c443dd820b03da4ce40a886c1006a21944385447a5e23bfca22c1511f85510e23985a69c4b36347125441952a27842ea8a6aa87f2b2c501543d889a50729ccc62b2732300aa1dc1ed04820a72a1bca3f07aa294a9deca4707aa296a988c20b089a1e049de88810abe159481a86b311be4c4451853f1836628629dec8df27794f463348beaa77b12a4475849326d623b43c093d10d9228c49f893cb27794fc6518844d26214f46518918b27324f2e31b862ca73318ac68b93aea6571c840d18035033e2104438c87105394c466c68a9f14ca29d498a93e69c2336c47ec462d98124caa105d3cb08be082a1b2c81b1c21082e31693cb0ad64fcc21f843b06ca082c27c844d0f6e1ef43d287810ad64c449cc863727a24fc29f6c6b10a554f4647a83b707ee4cb40e99344a7330f3c01380f5273218d2988c56b2622223431a837111152eb65d6800ea7970d943d8820b09f20d943db863708de19a49f65359915628c21b9c72f153a364c54d41d385be074a1b2c36508be0dca996c293051a09c25d9d36d14f11d8e3ee8a5686e70d9422e820b095212945d98365087e10e421d856b0c5a18dc226878127e60dcc3318763265a1a0c79e935907c600d4360852aa6b3198c486532da6d63cf23b1c7810ec63cf655c88d7a65a4ca49f293e71e7a2ab23b1c56b2796509a1b9c62d06ca15ac9f9820b09f212945d9843f087210ec31b844d0f024d648c58665004e4fc43c088d70ad618d41b8836906e64f441f180350a561d8c44553d1879e28cc1fb828d04e2069c9cb93d10e6e39d2a13c8970b714f46461935491af15ac31a837107da00d429588d711154d669ac931187da4f425d9c36508ba2ecc316820b16021e842528365087210ec2b5844d27e623e41db94370f020fdc149828d04e23a1e0d38e869767082c27c87a10c5a0d9421d8439094a50dc254843f0ad611343c09311231618d4332802706e20da41b98903111622646f2942714520a345d98270a873302451853118c5a0d9421d8439094a4c44a1bc3ed07de00d4363883f0a5550d6334863727d950ce44b943195fe222aa17c70714e950b616f90bb27be097c0e0837d285703f4007542987ee4fce0ab93f283a70b940e9542787ee054c0ab85ba86cb0d94235820b06ca50963349423889a1e04a0ed3ad14614dae361936aa7bf0b7c9ef436584162fac3cd8365283950869bc8ab2a83f054c01a541d879e28cc461941b905628aaa0ac8ab23671f74516436584162fac3d687b5094a124c25687470e7612a43168ef907da0f9c16683ef09f246cc3598665004e0d94a0a861d11a6505e2958034a7f7303452b537993fa2a9c556937914b10dbe40c8c4e86cb0dbc1b28270a3670fb41f382cd07de13e41e7844d282e15b430f91b327f62c041db941904e146ce44484f92176501c8d9837ca83308e4007541787da0f9c16683ef09f20f3c226941727f62c041db827106de50529fdc3450c6e1a249fd8127219d3be63618ef8a7f728c455c93fb181a4dc2a0bc2df282b233c44553cda7ce4f3453f5413861e0c5c171808a9df312a4249936a8c5b18b422f8ef8a8173bf452453d78cca009a9e5c157112e1b045c9803505361dfa77cc62d08d63be29bed40b279622aa77cd37d02ae082c31687470e7613e477c879b0f5a23549eb8b0107e60fe41e08415052609c29ebc68b079e4f5c30b941121124ce2a08c6af0d12503e8449406a81b1b0c3598ab928024224a058a6d152e334c53e537d8c5a117c9be540b98fa4742205c40b077a022ca04c331061d501e095812d06294df6316846b26f94ff61de92faa6fb18b43a3873b041612a425684930f6a1eb49be93fca8072ae477e9401946e4d9c2be53fd89f20fcc9fe841128020ef4187804d25014ff61f993fd28034f6451953fd88164fe494053ef946e29bc6dc8a08a70f175c2e489d6a6fb13e477c8637089a4dac9be8b010cc619bc55c88e3270e4ff49f983f11f8600cc9f75387957211349c393fd8a8e15f45105387a7e60f3c0bf83f100660a4c1468cc304e218d41c08faf01c2467450180d719920d749c353fb8afa29a453189ef13aa3c7c525537d9df24dac31b844d28024fec02e937d0a8e28c4606858314d14df69f98fc30c6a330c019937ca7f713e49b594010cca009c31b844d1462500c4448a2f115e0e0418a93fd144617249fd5403a7e628c4a01937ca80b288c2e885c913a9500e149828d18a609c2a00c4f90c6e11343448ab9025604840968a31115e4ff418a888905c20b8c9ffd3bf0c694ff65118c4b27f7280c1c78a36a7f30b8c20553918012069405782d105c2035c9ed8b0ea7170e245255383871e0e2450350e18e0a4382995ca3f16d2294a98ec3bd0621402e9cb88ab263918b6316820b271619a480593118d160f3c22693908c5b4e2c805855f0c5a4fcc1fc462da7161174105938b0cbe124c2af866b0b1a) (ReplayFast.packedGroup 6 0x313c52a4d73816a35cc870c7a521c135ce46e80b49ac728c450e8d73153a27ec6b18a14a1c302d4a0887b7146211343c08a2b145a438451454738fda31aaa08c7b10169501681e8a66a6e74dcc53e52fd955e1934549503da8e62aa277cc315061e0ce40454871911218cc4f98cb2816b21c43a380b5095240f4249879b0f6a1eb477c8a2f0cc65214331866f160219a427c8637089a0f14486940521125284187805d0662022c02485bb29461a2c70992fca80b2ae4a50805d29453be605a903d089a3be451786690c6e288c9f38a20a07b21c43d6903ca79b11c461c503d945e40f405a8871095213e431b8747089a124c23587b5279a1594483948928220ef4a0293650b7604ac4418049061e030404554899e72287463e9489143550162b284f928224f544419364a79b52749e6949b16d24fbc1de94a100ba528ca02807706624a0418754a38b0a2882a50d08927a9526e51b93e714714fbe52593e714994f369e693eea07b02d4438949b08d640f2a4fc8af270628146038a34a81f4e0ca00cbbf140940f627c86370e8e11343448ef9157240f45358a9519a629ea81ec6372802527463e940f2079526e05a88710f5a18dc477949aa93b29b49f38a7ca93728c4a48c8ab0fba290c5b48a5693c30e044578a30936f2bcc52a40b593c221c405a89b7117516c62d8888aa91f1594357862aa6cf33ac50e4fe79c4639dc4604d579c521d724dbc381114e113430284a909261294235879b0f6a11a43d68faf078224347f3938f0db64fbc6ab9497136e2084a48937a936f525c6e1948f13d628e49b38a05146a17249f38c1529020ab48318f9d08123f840b489b70cb5523e6dc8c91140d355e6e193ef14922ac45558a0114fe39fc50d8a5d1d7a17242c08cbd055a0f4c1e88067035210247d8815b1aae169a05ac8710f5a02d2a24ca91147a41345285409827e2b528adc5f3219905c6462882b292102d60b889e1016a21c26f8c3bd22b502d63cd87b514660d9405a89072812342c6f89484a8131594252849309521abc38085bb02ee4f668ce862e9be3159424984a90e8e4d94441862f1be24c4205ac7b5146628bc2348747120e4f641de80b5015e02b40299408816b11a4235879b0f6a28cc9ec83bd06ca1d1c05a8423944e523c46040b594664f6425684a9016a05e4a2440b594664f641b284a509521e042e5832d11821a2c380815b084628b45158a23139e0c5c63b85a500ba02d2a4cc7dd13bd525e5218db914295256028800e82e321c43d6817096af15945ab5493948e28f43268a36a92329041ea8a5482e32784438846b02e14c860aa9320a91f1a5c511533da67a2ad2990c14d0c6139fe73f8a6e82e300c4661844d095212943cd890702e227cc624ca310a8e159455c8c492642522e1b28c35144d52266dc8a02a90b3bf450e542181064a2a15cc2b904e14cd651e8697147139de73b8a569feb047c6594fe78d5e37c62b2862f266a16ea0b8c6b502e12786438873b0416278447188bb11be23846f88ff526da047c659888b112a233431584ed1f5e12a4256846b1fcd4db631786330d8e330a7f3c38114063a1c08f8fc3260a05fc06b8a211fce28ba6f8c87113c2238446f88bb11c6082c440855f0aca15b46f8906f24c21b1c468849328fe0e0422684a9095a1ed42348faf145e2ae42a3940d015e280c743834514464ddc9b68b0f1fcf3f9c4e7540d947a2a449348a0ea4c3236ca2786309be321c44f088df04163fd2129c85d04a6215a587c9d513de385c52549e190e2082c5878df11fe9172ea028a7b14d6172c4f0503d9416282481e8a0e9feb1b240178031198618ac44092609be31b24018820b206a22046618ff4961f21c42358b0e977f0e6451a4b0f90e21d1c39d820b161e1acc5df88810ada236c9c88df10c62148c01a4df181fe046c25484a50e012efe58786b310e21d1c2268781290a1e6c315862f09da3f0c25484ad094a1ed43d6870111de046c0bd802701fe467465980b101b6091401b8a31068a0bac18a8381284237c49ed8a3714d22efc52553db8b92288a6f8c8ad144222bc32a865727b616046f88070961f21c45878565157211343d68a312642289c81e8a20a72322246d390a2a6e729cc3268a5e961f21c43cd94850e8e1cec105844d29122c3c44194650d8e330c31993531966015c08d84a9095a4224a06800f033a06845188a2727221934a454b0f90e25224487844d290a1e6c3a3873b111612a425687b508d228c45138ebf0702523466180330d8e07bc3178fc3260a4f54743948f004e03fc004824304e2109406b8b0f26ce4dcc1c78a08a91f330c019802101e608fc0d293bea91b2334315548b946e3f6450454898f5a21c2a43d3751b9d5216361889526c9520e94b81b6a903160408b857ca73b4e744fb547f806a36940074d99943a3664519547d86962fc2438c87128f71134a3b5479983a2992a3bca29145e51d660e8a2ca8e719345485471865e0c4aa37c325139d51b651385cd144551ae0dd81a4a8d33fc406d833b02fd519e01a80f9001d4e069cb93130e5e4e02a32c8db289e18aaa31d397089a300c31586b315724c2c46b93131b164c52a30c1c7061d517e515945d9462516e51494599f1628b2a2bcf8b14ad51567ec8a0ea8a71abc44c5451a7c63cec3979314a89f148c661544d871e))) (q (q (ReplayFast.packedGroup 6 0x4f3ca468b1519860db43d283b704d61edc01992610e76405290ecbb30d16487446e88f10f4a4d3e7098a32a43b02d463480391c9e18cc1b58bb3243a223492788e5254b0e04930d3b11461493e39d888aa43b2ecc3d2868b089a1e0490e87b12493384c9aa521d8f6e2eca634cbb3007202d410588bb18d24f3ca4682e5249131a6727863301ea27cc22687810f6e48741728d1f06ee08e411d81a3004e00d429285290d623a643d893971bca119ca284bb397661eec6344fed83c60a72634d24f18d23fb49a78d190f021a2c2268e79276d2a9e5bc8aa69cf3379446094b91e2e1ccc0d98e78a49f02d493082e5269e00e4105844d0f02523411c8377076e50725d9d34f0f0250f445d80b50072082c68c8c69269e49847f6924f1c9e18cc07a878113e650f41db802708ce0ebc1b68381095a12a434187bf089a4cfc004808f0d621abc01a81e3260a0a7410d93770b9605ec5d9524f85ca1134a46823906ee0e041db93ed27413fb67f6934f0f02237ca1e4fed816a00e49b680f501f649841728009269e3464105844d0f0212a4256849326d6514c36386b3006a08ec1bb8381249e0edc7f6802702fe119c0478ab917674c1450180d7145e2ecca3c8bab2549493e172936d01f6514c363803504760ddc1c0844d27da493aa29c2e5089a523411c837707020edc51793eda7624c4a9a7c7ad016a00e439d926105ca222c634820b269e4fb499f88bb076e514ca4653ed8f6a4fb2a46c62b0c5e13b407a8026a7db1cec17287470f0211a49f6868b1c9e18cc07a802704720ddc1d58e1329594fb6172862b0c5e330c07a8033004e07bc107534f816a00e439d926105ca222c634948d26da03d439d82e50e8e13b46618027006608e47705261816a00e49e7921d9c9e435c0074f7381f60dfa634c7a118d139c656a85551ee5369ea53933098d31e6ca3d476985ca1c7c9cd862383d200d2107c239034900e631180390f7a1edc3d28565089a1da410788f314660d9451394a3118131265168c159ca227a2107c781089a157c01c86230f6e1da49a6856d0f4a003c9cb8d1908de00943de81d70926300c2528889016a082c10780fb1fde0de2107cfef041d1da601c86230f6e1e9422688dd11ce37942af8781296d188e3d88038841f222444283791a3e1894986939a82ef369c42540398ada15942af8547016a3464105844d0f0205dc23784a51806124c011802509ae12a42568769294a22ec1d7820f11be1eec47b88651bca075c55c800f030a188c07d86310d1628a45108a2b14461ccc39794810b02169c2d48257007211cc57746238abe15b4047817f1bca15942af8ab926a2188c5078a0b13973c5c61a46238abe15946f288891102151c4428c69189214ac312837f0336188c04980d7145228849918a23182a06cc4e54c4991122214738939a841f1da40bb87bf016a52942af8493180612942b68d190416003c107933f0d0652c49f68c49006a349c1098207840e0a72107c44d1a322204444856d02ee15943b480b5294a003c6f288bb075e157c2378023011e12a4601888504161e04470921d24c22ae40bf837f0c4a236c40b820f269e0692107c7bf0f0207641078d47145e37945d9875b183a2a6aa53cd8d27e34fc44ff524f9566363454f47698abe05dc23780250926300c25280b51a321e843d481d7294a22ec927933f296215b4442800f29561ac43b454a582ee508a72bcaa113fe395c50c524f9a32157c23780250f52075c601856d016a082c927800e82ef12a43cd8176a8332ef460687dd023221643e787d304a24c26389892aa4cb4bf45344769a4ca222444286310a560db43b45265911222143b28529034a0db4318524f91122204442926124ca347c927939aa4cb22244408885243a0dfc0d286250eca236a870c399177931264448885295d188e34585a924ca29fa0bbc55f016a11a492c80b5041611a43d681770ada003c2268c491112220487086230c4a0de490e837ea1c322244408cc1121e513c31880f5004e0eac92441778ada003c3d6846911121d1c39d80b504161e0487081770d621ad4a534177894a222405a820b0e024c2420f81772949438644488810d66236c40b944f0c6203d4013823906ee06941c081d921c22aa45798aaea1c32ef45cd8aa49a3302d410582df21c2506427c8593246642ec68c93dea83312a4a0c54bd88da4f7aa52d249004d506610580b521c2157c2cc807f010e0b7c23390bb004e50641bb50e1816a0b7c10590e109f22fac85d874706ee31e418a80fd294916c62b285b10c5552ee18a80d1061d52de9cb872f1bca2a8498a93e2a4c303ec3649260a1c3438405a8781296d389634593551c4a52e69a588c0a96f2614a1e54b58e6652ce55c8aa114ea4c549f254b181f61ad431854afa736078c01a521d86da08ec9308367243952b655b8aab1562280452e93c906dd4e6e9cd8034a9572204a3f9391006952a607d8034a1e70b7c1d48f8721e5529e3128b190069438605a820b21c2435c3a382df08d242ec9ef837718f25296a0c877ca1c30b7c2768c0321761d1c1bb8c7927be03f43be8239277d02d68709411016a23c422687bd145227a43c88a2ca947104c34b8a750f2227c2870d0e10169361e0198d86a9430a7401a4ebd93d23af450f4db78abe4d4c6db92f0a93700c47e1548993f2) (ReplayFast.packedGroup 6 0x4ffc01c87ad282e073c17289c306ee0dfc08f820b004e073c0c989c30d063ddc01a841d0539482e2af92330b3a41d42ca4f7780721e0429b84cb241648cc7bb541793860d94341826504d6070ca0b542383da5282a0bccad06ee2224173941183da0a74a01c03515b72b6c00753ff80721d429fac3ab1a3e083a986c41f0e01482e29b84cb09fe4c349e88471090230e490540b5938602d40e745c1866217029f2c88906fd4f5e83b8688a7a319849eb51b7a36e073a9bcc65f0b294d963f58aeea6370b7c2af800901fa2c1c03f8e250cce4b4e0e693dea49f3e9491951a1899e003a86cc4cf0069402e07e83789e7b00948d047479b861d1a712c63509de42ec598cc7906fa0a4c11e4865838a003a3a3d3c511863c5c5a08ea91551185e782888a841709ac1e640b584d60dea01cc2070f4a081c30b80390c6e082c2268781016a224c81a8b310cc619a443293d10ad64d9479e42b98ad600d407d8634816b081c01c8b310cd21d1c3d086631c4a02d421c866f0ad6185c21d8635233a002c07f82b9157218dc226878111ad1d1e01c8b310cd2198c1038e25016a10e4337856b0c2e10ec31a919d001603fc15c802f0062003427c8637089a1d1c3cb879d28062434a1e8883109a4b4a712c039166219a43318b01040e185c31b820b089a1e0439d8865092612a43d094271e792cc601c88650c6e113480587a1040d21963cd82068573225c5ab42079c4a081c30b924f007213e415c846f0ad64f943318637089a4362103d24f057200e471286630952124c31b844d0f02081c9b58ab911be235a103d24f0572300c01c84f908de15ac30b8e250cc619bc25484930c6e11343c0820727ea2ae446b924f0572300c01c84f908de15ac30b8e250c6a002c337820701fe00bc331849309524fd458086370f762ae4237800d089a1e046f2824328063ebc59881a70e664de2103d24f0572300c01c84f908de15ac30b8e250c6a2c04252849304160edc07d88650f7e1a0c2958035056e081a432d24f0572300c01c84f908de15ac30b8e250c6a03ec58083b7094a124c10587bb10ca4c6c93053ef8c5a28c29f2c89126c94de69f28a74a3cf29641cc8a16a383301c5084e25a8460ae615c845f282134666748a3285731ec410580391a322c0439d86171766188415c473b9112187c7d242b98572117c68c86170c6a03f48f384a5092600e458083b70e76185c27c820b16060ddc295823727fd346615c87ad249e00e422687810952124c22f87b526d6346431b91c111de38928e0d3e926f24fbc60391d085731ec415c4763a1760b7c77c461d9122470215cc7ad0e8e185c01c84f904161d8c580866f0cc6243415c8493094a1a0c30e93ff88be320ca1247638c2e00e427c820b0ec6009c07a812d06f2222417282e727fd1d8e3d686170072082c24984a50d061d8c30ec52b0c3a18845d94763841600e43d6845f1a32008492787470c2e13e431b844d1906505c9f487630572509601a80fb06d6003aa0bc45f0aca4d940078883146208e462983768ec722bc45591d107321d8a9f6c8b314614d560e38312a6a3099c14e5345a7be0b7c12f93eca63708dca0b524f807211aca124e53871229225d9c63506d63e9417393be8c2f1a2c5d986170d864d026b9d25f06f5185e30b8e5311ba35ca924c9ef14ca39445044d739ca6185c4738bb3089a1e046b9924f263535ce72980392466082c30d924908ba35ca924cfa508ba2bfa729c0390c6e113472986630cd243665138a2119a6288a746d4871455394e9278bb30c2e1a2c226878124912ece3db861797661b0c30b8e53089a117c34590d89cf30a541489064976700e49a2866317662ae47298637089a1e0492788d69ca74d4410580390c364d145808e791d1a2c4c428868b1466394c7118a1c96270edc5894e79a6a200e49a28b011766185c30d8637041639e29a8c8df268939e6345844d0f02117c3d087bb1cf228bc47c817114fe4f9c5374e799bca0edc63c8e7926a13896985949d181a38929a2d423249f117c30b4bb388ba185e01c820b016a13e430d90b10c2e2ecc2378aff249d2ece30d923306d62bf47d2436b85ca08e41bf40398072002c2b5843b087e2ecc1b593550c550dae45d863313e64d141b5906ea4931e949244e8d8d823a326f8c1c71be15146294884ca6ab4d5401c945117661174a29546385be222aa29c45f089a1e0498dc7a526353bd677a8a26a6ab00e45d9945111ce4d5215cd25f0572009aa28c7b7176700e421d856b176618aaa1ec3bd276e0c5418780ef0662022a9dbd06f26212ece01c843b0ad6002c5d993b70c6627cc83788baa1b3365486c53b7a76e00e20b8c17111812ece01c845b1765495650481b313dd2ece01c843b0ad618cc07a8bb324aa22ea5d9c0390ad61e045d986c308be50f422e9462a87b00e42b5843b0c6603d45d986c30d6627cc36380350f4250f2930d261166150f622f843f089a1e046f2845d296a069c22d8027046e0aec13888cd06d6222a5d9c03917664d563c0844d08be48749aa53eda1760dda9dbc781089a117ca0e534f88b6009a930c1d306ed48763458d94a02b0eac15c4e2594d249949f38a78857308dc15c4c698d164d3a5d9c0390f42117c3c0844d1c49081e11b820704e12c56a0d88c080732ecc01c80b518d20e0490e862b0c5e)) (q (ReplayFast.packedGroup 6 0x14144d686e8a9bb267423b401d803a28baa1ec2e72879536e7548ce987ae33a2620c01f15ea26bc56a85351881535e1c584568dd32b5429a815f0dd14dfe919855f294a021c9bf54d58a0a1d629f4cfaf11754de634d869d15aa2bd4329839d115d452e536845527d24446274872ea20f0e7488888aea00f1fdc8039234a1bb139c45550418742441a633c55f0bde4de2103c781089a319c1034e5995ea0e9c7328ad49bfb097c8a54ce9a21241024c5c6571fbe22ba3a3c4550fee1cba00ec01d145501962868ff8803b019420587810e8e00744f447c590564c0461c8b410a220f5c0a0802d127625ac4ce81e1086a064443e41dda236222460c401d9bca00720edc1191d85007641582eb0c0a4c044608c391682050428881db03ba20ac7c0893b0f8a25bc4ce8c91086a007443e47c5828214440ee802d1276262c4ce83df086a33a443e401d8f8a00741198e58886b14442d1843499d30b6c1ab8e2908662c7a3e2c97f12de33a23a3c40b1451019620587471bca1e043e289f914262a6c7e981b306461f643f387e5007237f453388f9142627e41918a9b036601926fec6691ffe22ec02e90dc80cb2954a6b883100ca23141ec8dfd00de0e5c17e4065906220cc30288bf29aa37f403285c9021d535634e94d4a9af295446088c302820f5ca6b88f71acd53660a2811b02f5535e30285a100ca1a6ca6ac8f715210196356897500ca0b5473047c58e8e23e43e254d3918230e42888c311092308c5a0814105063e340168e6313160f7a3e2c82b0e8e102c3c088c10d161f142af86690c5e21ac01c8595282f3ffc2fb80628f8b30c45a082831056230461c85111b8637943028a290f8a279c5038a091f023c741ea8c2312de25fc747887d19d30b7400184c70f9a1f5c3f38fa28f8b0a0c0a0851110921f144f78937005a308c608896b00de415c0f047c590920a0c2888f711fa606cc674474788161e043a383fb0f8a2aa455089ff184e2864460930103ba505c61c47c588161e043e254d18fc621246c690e518123084272811905da34bc7615417968214440a08f7117851f163e2941713f2284c54d94cf83664392a0bcde510562304656868b145230843f18c1907021f3c444941699d33e0439987e512de25fc2158fa3098e2c7a60ccc0928f22c8a3a3c40b0f0218143a3491f9426295460c8a9a8e8f1d1c6f28a29162a33a45158a311b1a44dc87288bf0fc630c461c8c09184210ac2728255030e2c8c3e78511123e08ca984c47d001d34f603f8ffe8817102c5194421839a2c0445d440ba6121eb469e840b0e8610843ec8b670cde532c47d83651b2a28b43458a2b144e1c3461b8a230aca5336a5c862aa9970d949b3442186ca108445d83bf26cd532651689e91c3a287a210c66d1602198c7d781cd0ea2243444288870e321c6c9ea830f001e10840258271048600cc268921d0c694c263d68d3d0f6a0d949848a1c9eef00c435a8cc49a7b102c7bb8b67077219bc07a87ad06ca2304a0c868b079e34f4317440b881628caa63c6570caa3042a62c5f715a143ce2e28ab915a235ba205c40b0f5a1e0487954c38e1e1d62879ca3121e62872568c55f15a143ce1b28e13283228b451591b30e1a2ef487890f2a983170c24e85bca94b157c04394a480bf017c7145403871e0b4c1ad5309918627a47b88a02a1e70e441c983511cbe37ea3a1c743040d1f1650e8a030f8a3dc44f445b1a65e384a205d3090f5a3ddc3a287430e721ed448382df0816204401184f109fa435c2d890f288170ea416f80250042098ca0890e708160f941f1855f03de083ca015425879e508ea0c8a328b63157c2ca888b0b622262a0cc36511854c263d68f770e861ce43c094230f6a4c22a08c3ab27ff098c1bb53098d061f6451993ff2822204426b84f109fa4c24a12862aa61328c430288890aca0d944609359115a288c1c081190d520ddc115930928322852984c39f0fa64c243e75411804a0eac134826321ce0ddc6b9888905ca03eca0854b9897e1f32a11c7ad120d4e9e26890d6a34303d41e6500ba3424e9a7bbca3328461eb47bb94b9267e2c041db8365195a221c8058f04a973198ca5c94bf8d162c52a5ccb071e09508e3da8f7700721d44a5087ad06ca1a0c4e194230386064c580933f117623ec1dc82cf004e14fc27f84cb195a52b2a11c7512942270c34181cf04d622ec8738663121a003c4e181cf04d6439c2b58adb284652de1f283e3006952b6172837f053a52a2873c2e721cd52864c281cd1601508e0e78265138602d407d94229eef3ddc51951cd8232136c8e64f778f5a3ddca509425295952d603b8f04a95b0b7ca5654af9c4a003aa56c365110a230c1e7943d1e0952863d69425294152aea5190baa9433ddc01c87510f5a5282a53c637115552861b28cad29415296919859c9c4b0b7c07e8e25160d52860e290a3038a0b7ca1e81cd294218bc31580f5004e528e266800ea9430b7ca1e86371c4a18849e88e1329424cbc6068412a943003c23e844a9eef1ed47bb549d8ad618bc31580f5099a009aa43cc77155d51e631b9453897e18aa7bbc7ad27fe3ddc44288871e0a5094a1ec0fd160e3e941bc863524664f4409684ef0d113dde3d68f77284b1a2c709541784560dda7bbc7ad27fe00e47bb80fb0ea2270c05a82e506fd4ffe1b28cac9eef) (ReplayFast.packedGroup 6 0x2a3c4ed90f50fd614224d9c9b30fc636348728c21164643d43ea84e504aa0e4c52a8a5113a608bc4168c409367290451a8a3d13d627444d985089d7318b46f287810f76370ca9289f714a628fc5478a751576284472383831826352c32882d305ee06a4608887d1d7230b2a92d52529a2281281ac01b11be23ac81a94a594624dfe3169493262a1f8c87a8a4b237e294281ad4a526fe006c46f886b00721e048078c011a7a3ffc07f8085029e40d43dd88832a630d2c518911b14514fbe31b93eea94b18dc00d941391be4fba9bfc01b11be21ac01c88eb282652949bf862d29264c54a92c7e326d152962af94a52a3b296c5238a1929a70e0c18f82d325d952966d89401a6d25004456545f912a5302a09c6370c5a4dfe5508a5b148e28644e487bb13fd4da69c188aca0bb157c3178fc30b39403e01094a49e234dfc0134dcd91060c4267bd315154130ae53e9373149a2da451c4bab8142003a5ccca5116d228f213bc825223a09dc42c49cd904a214c7888ad48037006c519493f927e263a205c06715d9006e205801b14511f164c0897c8037006c517427d90f63982103c70516662bb4397401d8a92376a00dc01d08161e043028bab0fb2006c5528de506ca1cbc42b885921822ebc46184df171e3d1c7fc897f1efd006e3c0840b003a1efca2f820719ee2eac4e687d903e618141b28dcd0f8a2e6482e83650e0a07cc00d885704fa1b745bc4b998f020d946e6870529a654742af92f10952018c2cc47c58f020074205945f040e33dc3df8bab139a0d946e687d903e61b6c3e2801b9856006c599885910ae2e845cc81ad04ee141429989ab127f24fc0f047c58e0a23ec3e24dcd8e0a504a69fc06325e130ae4108b33246a215c5d081b509be14147a049cd8fb207cc30286370cd2198c6f2827d2a62284a13ec36503e609f41b28a15141e27345048d3f1846430442c8ba11c262d047ee8ff91e8e25fc7c04bab99ee081ca2f840b003a1efc0f987810c0a00e46f28365201e2eac5528a130fb6307442b8aeb118230ac26f8507035a151c860887d1ff210b416b8dcc97570d945d594132a3a24341b287db2182215c25f852d09fe4da2a8ec36529a63c0c20988c0a0bb157c6154bab86ca319ca0988bb070223eca698ba1173254cc192902f1efa54945d58453175e4174a0c54d386ca1f1453483fb29a5504e50a87db0e62069c6158885111215ac2b68b2b1732003c58dc22b1635403e00e83650816379467b820728be1efc3c086370cd2198c8078aa514262774a8c8a672a3a0c9462f941322723a0c60e887b14aa3984576500f86ca07cc501827daa720fec51094d317422e64a9b89d90ba61f6c60e8b2b16f22d04741913b08a609f480754d393be0c94a6955398f8a2e84a9995372a4b54945255537864a01b462f90571d1e2ebc4cd8434aa6b17642eb8a62aa6754944e9553193ba0c9431b86691602198c5338245152254740368c5f20ae16147478e3908aa248c608801502c202eaa97c2831f6154b62b2862f2982014483749cd941e17644e64cf799ee28aaa8ccd671c25504e2b29413185743045d784bf1855504e3368b0107820b0489c81a719f609c267bd519081600743df94130676005c3c08b9903b21f6c4108cf71665504e517801d28262432a5cc5f70b29504e3c0801d08161efc0f98de50f8a0d9430286db0fb6307442b88c109be141c29987cd135626847fc512f94aa0c7c5094207a8be102c00e87bf0f02081c1df832f1bca0d94a96941311761f64673912f176e0c3ca5c8870aa5b37941df88fb065e005ca9688bb19ce44bc7c3830f062e0b8c43882e1010a003c8c68c0309e2110440784b5058253ec06681f1052e109a897c7d9225d54b619783bf1602071c16094fb061e0b840f88291116a09c2a09c32f077e19a4580866f038e504a103c01d121a102ca968c671bca081aa96d45f0cc6102c00e87bf0f020d94a9683b526cd514ea2990c0aa5b0d946f288bb0fb2339c39881a726ce0b7c999800901fa3e82a95c4cb099a1232a94c5fd066a02040ba8d468f8b0d945528a570f8a2302a93c545096954963e28b78a57b157c07e82e7257934be45682ed1a5d548e9069232a8bf517c5195521915a442443e839b125e062ca8fc95f036d541645688ab04aa195c1d195051821547654885d913b94b9696592e508ba4222a8dcf8b15254b96965950d25ca3eda954c1e32551196e00f89bb0cb5546600e8a2ca8bf0074205945eaa2f1944455551594ce40f463d4c3fa33a11f461f4d039106340c844551393a2274c5b489e2aa2329a47c58a6caa1f29e47c58a7c8a13176463981650ca2194c3758af5135a14d428494d4aa1b17dc866550b98224b6671c92d91221542612a95078cae0e8aa82c4530ae621f416d82d91221540e43588baa003304457a8937135a057c800550185ae246200ec01d1465083e172820ea36b20bc0c491b485270a4c1bc4c478c56311c31854ff846e0dda722ce4510f953f6004808aa9f70cbc0e3821e803b1eec00e54f998b653de173888aa9eb25947d154f38abe1652a78cfa3183553be0708c5ca9db0e0c18f8402a9d728f41698a0ea9d3044c89f54e7940a388c50352bd80f24af2a72c6510fee22aaa71c3b1038e0b7c18754e18ff23c82a6fca4116d229528eec2df23ba009a374c6e515ea))))) (q (q (q (ReplayFast.packedGroup 6 0x244c4e7511189ca4442a90ca110e0a284aa8aca21145628a45118705247d541699683f0a9bf295c1c18a148287050c51854b3a9662872a6bc56d1112148c8518631038a4eda1e5c3cb09a1050e0a1825b0036287447794b3945a1f74900d0f5143d3a9e11686169b4f179c0534c0180ba3f8a582c5272401050e12d8143296628c2581c00f0e7b11f4903422d80a232a431a84ef0c5d050e600825b0e7a212c01794d7102e08b43a1801b20ba199c581814309a21c645828a30960722546d3473d84b6535c6008817045a006c01885270a4647fc0a18a310a4600c440b87430e7a2c0c2a390a31d4e4994a499405177a1c346e787dd221d3a9e45587d90ea207149be4b038c6a18ac0908cb316051cf644288870e7a18d43158fc30c6e22bc1c0831526f9050e3a187810abe417431a86370cd603847e180ff0b3600dc2e285f729be2abc5548a9713fe29f44f18c770e1a4bd478e8fb10d323a9c04b815d0285537e333863729222c1439e93dd26f9535e3da822ca4db180c9364c01980228c2a68c71112215336240936a9803096c60094b39dea505299dc8870e7a0c3a600c25b121e4cec116801b04b61d0c8c088db10fe3004582905c9803157c3a18b05158630043158fff0bee03bc07c84bf00c652cc01384f1099a21943a854b3839a1d443ec9453945628b46c9c70d1b252c1631b8b0524654cee11687430062417431b825b28292c1645587d90ea207349be4995a72e4cea116ca31003608b44778b0504b61efc51586db03e618145148705132a0d9a8cfc14902a603724cac995145a1fb45bf923521ea3f642729505149526561b38a43146a2b843828a43233e2dfc4568cf724690d9e45588af233e1fb41c48a56845b2c1412d87bf03e61e04302890f07f637949cb8367155e2aa45508a4714da206413b931318461f343e7885710b2140c7fc822d0f8b1f14157436784b62c141b387bf2966265442593af102e514c442854721464e440de8e871b9d514e9cb88ab0c6e4994a299314a9674e5c44093af1156499498a8819183150f619781bd062d4f2e12a83a2a63b0cbc98e53af954a545454d4995932a006a582c25b101600e46338b051461369e333866b0abe177461f4b0584b64e5c6f2855f160a205ca669397294d30fea608c3f26d52c1612d890f101600e49cb855f0f7e006c58283eb11b6220c9d888ab070218dc6008fff0b2a05142fb8063065e109c109830e960b096c9cb94a7160926564ca88da988f0b042134b05a75e41724cad181121d0d9e518878104b61efc4ca801b06ce205c47786db272e37940f9860529665244456854710fa1f3c1a98a3f1992369a1b3c01b04b6265429d88ef272e37943c08b05279650f429d80310a560d9c623849d02361c02582caaf15522a8440c90c118ee12fc58254b3a72e37949e5862b287b12fca0488ad14aa0e2452054098f9a206452190f514ad26564ca825b272e4f8e518933b9dea22aa995d33b155d265612d880b00721efc3c080312656379482e8637132a2a9454d8c7b1551265648783fb0ae24e5c0f9863724664f8c12288ab155e2a8452388190f9e2164860822f055e26547ca51d9912a4762995c55f0cbe2d542f78fc30b2d4c465368a7d1816286212dc7ad04b549861f7800f24ab15b4a1e524f94ce40f4a6f51c189de18d2194c3291826391c7338e6303522e5a8dac8850e7a4c44317514b98023ffc0a78fc284b7096c5175001912a340212dc01b11da096a6eeca6d0b9229f26d3cc210fc643946c68cf789ca095408c83a31d8615cca90486f945254c4518486b8c6e50e212dc25b069a3794428801b0f02181446f88eb19ee1a2c36188d51b4e0bac16f886b15721eec4378aa91542296c5368a9714fa452c4ff907f0a9239a419492f5168e377457a94091cb121be55c850f153627dc5328a53151e52cc53a931525ea152488486e5115e22ac5a384df04b24002287cc091b1a30843f190e509ca0e0408c825506ee304411589a10f9e143c3ea486b85be006c46688d50d921b1c435803910de157c445932b089200d478384ff0f763c4485d823724c13c1e30d924e9b4f006c67b86c30d16237c4758de510a21e048da8ab90f76370c8e08aa91542296c5368a97143229f48a589ff1b4e152482c8849168e15ec78351c1a4aa4c548e051b5803633dc361868b11be23ac3c086050ae228a4a1c8a311bca363461084e5023246d4a688d6ca36b308487282551b1a53444978a0b1326535a67bc01b04b633dc8da8a290036237c518801b11d654c677a8c08aa4b2c1c79e8e24a36b0b7c3dd886b0072237c3c094c52a6133de00d825b11be23ac3c091b5287233dc00d825b11be1eec3c091b511d628c492ac7e321ca4c6492a91bf141d517ea7c9206a36b0d342af8a29287228c431b862b097e37946c6891f18421f8c8728c1909ca04643ea8255236950e6a1c91c1954240d68e08a529d7343642684e7185a60c7c1c18e6710fa40bc73849b394a643d451f45098d86054ca2f425b9bca006c3c088df11d640d434586c30a122ae49bf8c2b15522a8452d8a47152e29b42a4914b20fe21f42d387bb05b20b6c23989ff1232096c49745098036237c518855f0ae2006c81a86c30d1621ac01c88eb1bca21443c086050c5a18dc75c8fff21e61eeca629353097e26cc54d8a53147e) (q (ReplayFast.packedGroup 6 0x4cee3f69368a62331ac4f4526d852e07c28fecaaf10422ada8efca9d10422a8a6b0ca47156e2a5c4f18a5b14324ef46b04cf5a622278a605ca6f14fe302c4f243cb823e1ec41e549958e361b4a1e5c11f0f7a0f2a44ecd3d05c601fc9aa9232879726542af811f136e17d444e888d0796202c01c900f236a53142ca859b003218dc333807f19ea0e048ef93a5001d477ea9d8545096a43ac220888b0c6a4f846598fcb11b533d69cb93ec913b047c4db878119ea0ccc44e91de99eb517467a51df932a047c2af89b70bea202c01c859b00fe165433394c5003246d48078de50f02242c1de8d7f001e54ec2a284b508e228b440c8758a36b157c32f85f10b29265608f87b1132945b6170916c8797047c3de8565023e22442f494c1192e340c205848108fa23a44508ff507964e927fad3bb17e13d4e13282670629265651889951fea3d4c5144ff591ce047a7a9c11f0f7a26dc4ca811f0f022404a2c8cf49c3b51645194995932a28c2680ca37147e46fc51e4995936e2652607ca7914d2269c5494b1b953a2a3c61b8a74936f1edc08f49638326003a467cf5313e11d160b280ba8e873c5c50d44b18b9229a2205c62b23fa18d21b1c06f081507b64b181b6823f047c5174143912a4f04680411f84b6006c0a188e116361d0c0f6888506c63f2c8518ca71602047ca6b81c52722212a08fc1430036096c4708b1b0e8607b444283632146329c58088170abe15942b5888911c61e046078023206e18c408f88bb0fb21d149c8823f034a07643da88cf1d1a12c462789b6994f20240e1875086c707b42b2855f111222140a1801b04b6238458d874306c61ce470e8ff516ce1d1440388b7194e0c543188cc50102463428f926c9feb22143a881c52145387644287391102236c44488e303964f043a88807116e329c6624739960222d4284c1cd0ea10d8e00d81ed1102236c1e7855f04b6050c47085650a8e221458d88e30e861e0499d83630a121f6439c8e8d09624dec38688191bb6313c50347399482290c40c88ce8a13370c45d87510702069ca9b8e8d096232f470e43638ada15ac4428b01116a1d440e1800e83db050c00d825b11c22c6c47187430f0207b440b8fcb27324cec1b1862f0c56232c25f85230a121ce47fa88bb0fb21f34386948914593fd631584bf1fea222c3818a1d236a28843eb8a2306ae48fa39cc62b2a2a18ba284c25b03da3f2c00d83630286238458d87432732142439c4e8d954a4dc49348a14919f290c4f58c4f1469142631585230c5e3f2ca8a436384b6006c0a188e116361d0c0f68fcb27322c04336866f10120d8c39c81cd078a1d4444385088e733a1c74645098e320c5481b8fc30c6912c64fc870d13de27c400e89e686c73f2caa641ed8286006c12d88e11636238c3a18509096218bc315933b0e720d8c43f8883119e329c45b811f078a3ebc3a882cf240a132c0e281ed04820a74a334ca791762d9c3a28ca696df3ffc8078b6716de22ea1b1c62b097e18bc07088e30e861e0446d83cf23be452c8da82d11fea22ec3ec8a23143a0d8c5168a211b2648fc4fc8a550f96313a8dac88b236a0e04a6447398c5618bc4718743282e1ce443f8883119e303c0118021023e03bc07982cf11761d14a1d84d100664d84805543b801a50ec86c4c0f96ce22ec3a8826b07911ce631780e10c56238c46d83cf23be4f0439c888b00ae32cc1748023181d54e601184d08e731c0c39c88bb070254dcaa5835d05a6279c70ece1d140d54de52189eb1c3a28d299dc01b028623843da8b1a994f047418a44b18286006c4708b1b11c61d0c58088090f6a12c41e281cd0ea2221c38c871b26760c541a58c3f80ee003a258c01b04b6050c4708b1b0e8614243da8b01101219a4337866d11c62874258887f0ea2069ca9b8a1e89630d143a1801b11b64f042a284b127c218d426886fd801a1c6465344b18036236c005822d09a2123431a926d1a52053c37e817f09620362284c01b11c622546808509187e18bc31593c12a2930fe00d8509112a3404471866d0cde4f0461f53998cd2417258dc25b0f7e1e0458d939899533a1c43e4b1b8a8e22242af8565110a32a45168a2b1452428c40c8af3165606f458d4ca99bca3a1c50e8ca91bca376a9ccc25b273254e2a8ac8952a8d4e6612d93991f961efc0a1801b0c6e19a4580866d0cde553455c953f078a071ca8a554d960a30fa738d02d1ce1552e9b88ddb142955265498a6914ae28548c489deaa8f53048ce80510046481c23e84d0aa8b295c89c8a52aa8328fc89c8a42a733096c0a1801b11c64e64a9cc62b097e28b45159539145154ce53a8a792a0a4302a96cd931455541653b881914f14e669cc825b0f7e050c58083c5038e19a431b801b2a0a2ae4a8ad5332a29541658088951a02142445a9504a733096c0a1801b2a824e6431794172a7e18bc44a94c10a124674a96954399ce22ea9e0c031278155060a1801b11c6050c337866d0cd2006caa08033005e30fca9f4ca9941248fc5054c3f912a530461f85eb1952029aaa0c1430036550401a85090cd254fa284c8950a123402aa0c1430cd2006c01883f1200254fe7439514aa7b3f2489c553b8062002c26780ff0c69342650891991a122852a9cc819218154de6098a02a82f505ca79553385a221ec18a8b0d144154c65138a211406) (ReplayFast.packedGroup 6 0x477616f95a72b5200340e28b2d0046501c1d980f523ba31e411d83f7006213449c455a9ab4e568cacf55a780420734596559fa176009c07a8b30a95f56845e5959b0f56226c67590b92b4e0094ad188850e32567c2348541039642ac6ce94aeab4f0b7c85d90bd2b4b0c440e693d91661568e3ff8ba6ab43566c44d8ceb1796565c3ff87ab174e21fca9b559fa17a56763ff84691995566e5198a270d2e3652accd1b31851565e19c9584ab2b1ecc19b9216ab0b0b7c85d90bd062207340408026a9430b7c1da88dd2b0a22d4336866f1602528477c90bd0ada03f487388a116e208dca14d4290ea556161da898516ce201c40480f523ba2dc47d0823b07ee055c0188cc4a7f71d4401c874c9797288c9fd8a2a8dc718dc201840707021b8c5e588baa7f74fecac2882b15322c5c4728a92ab0b4fecac2959511ca206452b559590562972ac8c81906ca2ac29fdca212b222944aca8a5b0c9a30d452e88e527f5565652888f111ba295c61b8a5cab235614513558d9f4a08f242ac7d90c6e1b8c45d838110a95616ac88a212b2a2374ac68a1910a25612acad59116f6286aac8ca212b22564e5bd8a32ab23237480e8a30a98711cca6149219242304400981af03fd563e07a837eab1b239450a558b8c9a54c2ac4c1610dcd54463ed8856a35b1ef400b83410c0246b4a885587854a2162ac2c64d23a1560e7d1875aab0318048a7493f8f061c143ad893f2aff1e0c38287590fde11cc22b557985ce354c7d2918700b5272e5058a0f1396286aa9dcb7b144d2f163db8bc4a3db00bc07d862f0c6a13bc6af8f3d06fa47b4268550faa1e29d2a2cd45914dd3f9e50e88fd06ce1a2c7f383670d6628ca5e4c5fb1791515ea2b8a52a8cf28b45199467146143de32690f722dd421e22f9086a917072c85c93e18452089414581f099d728bc6758a2b11d20d9c47f868b2af223a447f948b146533ae5158a1d144254ec67588dd27c228c2a9dc8f12a75539ea738a1aaa7754ec5185317a1ea4c5c455557da182308c263557b8f92500aabcca7f21f229e20a5c601002e1ef46dd86d702aa052c68e557791ba28c2103ce83040d55d627b8544aae70b040e4917ea35b12ec8d684bcaae301bc327857eaadf374cab58af51c9255b6037857eaad71fc40da8b32925b20cc4964fc98b923f22859cf25216551a600b9468a4971f6c88a4fdb8012492a5b7cfdb03a91ce639c8b6ea88f19a4a2355698db60182967c335259d011e16b80468a2717342894d138e32344aa34c5f728d1492e92581029fb7349c7ed4f71917a3dc2a0bc669282d09de3c1827696630b7c59853f585ca4fd2a23d44709b14d7e38f935ea9f71e1489b4fa185be3e820efc71103bd2b6e8518adaa68b00949a24db78b2636da9d9c15727654f4e44893d2a7370b949cd52f58e1a4bd2967c55d259d46262ea9188a3eb00348fa51ab8c7246aa8ffc6c323fd011e2a780469a07222468152e58aba4b92a79c2c129f55136169944ca36346c4583476785c21d9a80dc8932035451e2b1914695bb225c56e51558e2e4552968c5a125a1486e27e921aa3e3157c8f851e5912647928f4c89723d1329e38d8ca689b319a4a79406589b201929c8c88527214a2617092889ff300cc8f64f6989b23fe22dac7171ed102a62da80a8a13f09bc84f556795ea304456a81df122145fe19d917ea88730445cb89110d32510aab2cf0f08b139961e98e64886b0c7c73382d30f120e0c17b8067205a376c63b8af30a9a15d4817891513362b5421a852f0dc9558e037864f1fc539c618f838314ce4dbc63b8af308ea39c2ab0c6992abf057c37341df904a077c3ad502d904a40b43ad555990462b52a88c601114a2204315918d2a215536278880e86cf0d9c47a95592a9a556aaaec8910bda2292aadd4cb146533ae516881919d628caaacc8f106cd553646e8367aa9a15944488367023e17a42de85b9090211f4205822d1986134478295569a271d2c689844aaa9f42e40e58229044a0af40f8554daa9a2404aa7555789e21d2aaa7ca232a9e522caab4c2d8aaa30b285cc1c52171555eaa688e9146555560e592172aa71d3caa8c45f2111553e47f954ca38f18048e3554d943a287caa588e711fa28cc1b28c90aa9754fc518554787060b4c7aa553f943a54ee51093e1a7c2289aa9bc3391df5546e5168ff3144d54569e088daa9131c643a54e1d86823bea458c63711610d9e5188a2914560d9ca4488e71c39544660184b30882147c24654d78fda28b2a44c8fd06cd50ee6f2887c86cf50ec4748a31145252241b38a3d152629443f690f486cf5224510864d06cd5306326949ea9132394a1d545b952e2a3c548951b153150ee5158a31146650eca2d54679f1628a2a2cd51114c950ee5138a3111fe28849f6ca1d27c319345b48a1ea49f493c55453d9809604740454fbd867a5212463ca2714663ef451143cb9a52035208fc11f0796237446353a594a639444f6537b94ea282c72889f0a6c31f6c50853559422279c6768a06a623002c2b690370c6948364fa8e51141d231e515811f079623c451688f511e6231c4488565298217a420585b90882147c26880230cda4f624dbc26d241a26dc18748c7943a289c50f8a331446208434b88c6936f013404543cb9456047c3d88a31145226dc1e5811f0f7a28b43f693111405))) (q (q (ReplayFast.packedGroup 6 0x41cc11455e584560a721b6c23b06da428c31955e385ca0dda1b4d0bb06d2427c2788630abc30b7c63c837701ea03f46fe8ef8abbf4f44a4e53e5abba4f9431750b1910242c431755dd960e08ec11b95dba93a003aaebca3f148229245218f8b148d56f6a33874b09e2009aa87d50f14ed1d8e0e68762a8af515c52a55b5a0721012a33c74f04da1d2a8cbc0fb29621c042758f768297052c2b28891011a1b0c1b388e90bd24dac2de8471090211f446e88e5161600d41f6900124aa205c0079169272e029cade8bcb232e29545528ced13f12f2e9cb8bcb15393ef69ec831496173f2c5854da1a8ce28aa046c08d11fe3ef4ada8da09f7b02340a595d71ad20ccc7de55d78296575c36286c12b6a023447f8da10bd222442b28d6922d256c45b282e701fa00d4aecc4190525575e0a585e9011a22442b291ad0b7216f447f80a3090211f411680350d06003c1f1823b05ca0ddc4488565111610740cf94acab8f13f440855b591ea0232ad7cb7f154556760f88226a53f00c401780fb001e0ae411e84ef1ae5023604695c683331ee4ae1408d811a1edc0a585e91122159447888a5253e0b7c857833911165674adf848108fa46b4a7c8a310e421b1401a81992b5e0e04ae855af85be3be407a8292ab3b0ce416f85e9112215944ca8719235a003c36086c501fa00d414990bb060e567294fc08d029617a444887b7114a56d41a1929f146652fc2f488910f6e22944788565231616f42dc80c7090211f4737854109a256ba94fc8f10f6e17a444885652baa1b0436295d722d2003c38c929ea2d31c6c8b455d78aca0b9c07e80a1006a016c03a880d0526357c10590d71986332a149c29306f957562de85b9014211f47829169001d40d6326903496cb003c0538b64aba719346038a02aba322bc45687e3262940d68df9034ab6b28cc0a5808d0f72570c44885e9297e46b205dc06d017546b62b285b90b7a56d424091acab9f20343a555cd897612e42798544ab970ce4aae408d811a571e1b3868b1b313d5651e8a6314a2276450783831ea957164ad81b8ab870d04aae53afa75e2aa28d6cf83232718d48c9862e811b242c0a588910aca0234a7c85e9029622448d695b90aca16f4ada8f83014e18d43178031232549269248a68ab7f12e421f9182a35b02340a585652b7e28a4ae388910aca570cae482df076a571418791ad03a2186c1368984ab93570451455c3ab8628a2ae3c8910b7211f400795c32b8257161da8d7eab870ce4ae0cc49140556fe0a595bd86821ef4aae55bba6c22852046c08d0bd2052aa50c1c90ea502460948090811b052c448808d0e321c6c00780fd294256e63458b15146556de5018a1f144e46244e754a18aca16e42de822d0a3e18d2046c14b0bd2052c04694a10aca224444582e505ce4d244488565001e16e4ada84391c3e228477d408d829652842f4808ca15b19bc5808b6703921d32046c7b30aca224444582e705ca35940078341011a56d43628181014e16fc21c874b16ce22dc45a90acab6b15942dc85bd08823e0c31a55b384d6075aac9c26f07994d0e231874a8297052c51145c7a8b2516c2e394051885477e55191df1869052e0a588e5144e564c515414b9442289c0a588f5268556c619f8efaab5f18ac8eec63501ea1a22207c1cb081d052e5118a2123ba052c47895ad946256ae51391bf14512cf626380651679052e510814b11ba56a65139343945a303e5188c5b18192f2e54d8a5313ee0dbe3c5836e934f303c55748c9951e269c550414ba3ba36840a5889b19d62f2c16f83b5268623245195343801219bc58081c11df123268ee814b1796226c67583b5144e002416f898519ce3be40ca90c3079e23220a5d1dd029636869cb945b28b230a45184c5b8c9a28c20a5d1dd113633ac5e582df076a368462d8721088a052c8d680fb01ea3be46fe81d12186009413689850c6e56ac9a183f700661514ad695a891931a5c46455ada15e228c45084baab57292c5328a6914de492c4f753438b8e4d0c5288a8f1526492c4fa414ba3ba3684390889b19d62f2c1da82df066e103c18881c716022cc4a4e814b27b1368644d8ceb17960ed416f8da10ada03f4873888b1662097c44f830e9b43226c6758bcb076a477416f8da1144246b407a8ef903a209b44c28637144e187c2e382df1116227cad4cbf100ba310a464c365119146b616f8b3106fa00940108dfd0ec5368644d8ceb076a0b7c19b840f0622071c580959f1662261427d84f101f64f6427b91ad0c56368400751ad8c4a46b2ad0ca5d02ca2792a2cd45914cd36866d086d6a3bb477447295a0a4c31b2493055a1a3ba5684ad487b10e361c64442889b19d62f2ca508f052b5656b419c9389004a3cf486b8b070a421342ad6c71b0e32221444d8ceb05be4b5418790bd00ee0ec471284691b3a1d4c27b90aaab5703f416f840f066e0ec471286c70d92235401a837f05120a4411055a9ab421c6c4428bcb23ba3c140e6888d113633ac16f80fd1c4a2cc4364830d00b654dc05655a1913633ac5e591dd2942223416f888b0ada428c0e287b12b3552be01194aeab371d343a784fb0ec652be0108810a3bb226c6758bcb29420b7cacd87ab2b4252bc8ee88850e321c6c78280fd27123e9440081cd1e7a0ec49d9932d23614e2616f8e2501fa367c598830900b5) (ReplayFast.packedGroup 6 0x494c04887a503a602445ea888f0eee2e4c07d837097ab0a6c42643718122074c1b882e503360df492b866d029618c425f8a33145228b4592c81b21811bd638387cc86e3223c59290a1111e2c9437a888b06e218d4007844126ae0a6c14b8e98964b15b4a7b46f5911e003c2b5888b06e218d422093fe83a702440e9879f11e249545ea8565244a2f4c30b86f516492f560e988f124aa02443cf888f244a2f5490453b590762f82464c8c914e9482647f92088deb23c492a80910f3e223c007856b0dea3cf494f847f1d4d4826478925501221e7c4478b2505ca2fd401a80fb1f4a0de41bf81952412008c0968cc4a4130f346678339030702ac0c18158999f2f146674b2591e24954048879f111e003c2b586f5164a110415c8635107a03d43bb8689051613f427a88748deb18ac31780fb0dea3a9a592c8f11e7a02443cf888f0ef61dd4007883d22f215ac11e80fb03ae357c1bd461785ca3d420e9c0910c2e23d492a935d111e074c59293b527a648243d28b2ea41300345f58d1f03ca497c27a848324114f4e9ae80912146003c8c58ad9890e2b629dac0331e7a223c3cc8b2f2b8e1d343a5819309f208f49eb535da44a0242592c1d301222c943d282e50122223c7b9884d052a0dfc30f8f50964b024430b88f524aa003c3d2888f08fe4ffa0ebc2df1649074e30b8091111e2c1c47a938903a6509400781d70f4a2cbc68f83812ba228c20ebd425160e02444478799165e258c68f874f08d2497a0e9c61711ea2c1c048888f03a622242b5800f26ba202c3d293ff1ee61dc4426828f27220a549f283770c520ea492f83ab232a075c19e8226a6bb02440e9856b111e2c1c007861711ea22243cc8f73109a0a541bb8e79870233fe5168bbd1461074e30b8b07012218ac31780fb006a074c57f8bb39ea2003a0e9d5dd11ea223ca4e844107564ffc9da83770f32074c40590148c2f02448698565176649549128617231650c467f82e5164933fe79e800f254e112c277868920ee39e411e4bb38122434ca1885651766122c2f49426976719b45d98c8324492ece580866d0aca223c67f8c8305ca2bfc9e992a717664d749ff54318aca2c1c317922527a7223c44582e5254e4f4aa14ca6f15322ac47f98ab6a84b00cc018856b21b218aa9ffc77b0eea0a6442653b5911e1e9c0f3877aa4a71c7438f92532713024438f871d23414dde23f91f4a6bb2c0439d844b0c422c4c9abc84d276934de69b8a689d233a4454c4f738eee07a40cd8f730069494e3368c83001d4686583800ea1a728b45138a231fcf30dc519449f914a127c1134f7794ca29d455193251dc93a9e3bd91790ee9185e30b890a90cb1e6438b88652b352f26017884c8deb1104007461781221e6438b888f0c2e00c40198b2f18d2120c92d851d1d4e2f249048b0708d21bd492b8d1e9d4f1c5c85681e526b931a6291851f0ee92f26336925721a51e2eaf192530e95185e04887990e2e223c1b38b0128ce1cec22f943086cf052c07a8b6726ae1d2a0a5c631198a13b4aab40918122239c0a542cb8c6a03f41b8861683470fb401a419f8a3e12ca048c14b1202052c04886af06ce22442b285e50b7a187447988fd033e0b7c2408ea71b41067e0a580910d5e0d9c47988910aca1874165848108fa1a0ca7c800f05ca222c0d1819f284a1d8e17294ad06ee0dfc13391a08597159435785e5112257548d64091829602444808fe68123052c480814b11fa052c16580910f16052c4798bc9295e31a485d88110ec6098c8734c69829602443c58bc914661ec433084f121ae31a4440921d0c552f263d882df296221fc442871b1e0a54dc5e480fd27120ec40e6829328511e2e3c580911eee57841da8da09eef1e2c048814b0bf61ec44798f7710fe52c49ff853f08d212f400c937714654ffe16f90bb27fe2042a58c74d0e9607140e684692b3d4dde1b28f77110221fc3d8814b2b2e008c33084692b7a342c31551978e1a1f3a7bbc7b105be052ca9b8bc918d200242b680fd1f4a4e22634c14b11e60b7c782888b21460714acd478b81220b7c0a585fb16ba21fcaca82ca81235094048436d8f16313a048c0911b4223cc0a542cb91e63682048c14b0bf61ec447982cb012200641b6803321921be43798b07232d0db604882cb029623cc3d881ef06da4dda048c2cb02961ec47bb802f015a31a42b682e701fa016c048829298d33c14017803318d2003c0f181bf273531a622f946727a231a4a4e53c787363b0a7bbc14b059623cc3d8836d006a1ac492a8f050dea3ddc0df94af0dfe1d3c68f8469041e009a7bbcccd0de91bfea5795928deb4f1c56d436d91e61ec42fd86b501f6495405581590df61bfc7bb94b108d254ac25942cb829623cc3d882cb0dea00cc8cb800b05ce03f41498fa506fe0f3401193d109a20db28cbcf052b1e0b9411d837706fe465c07a95930e992ea61738ba8ab1f4f1c70f46f58bf61ec447986f503de4dde01a86b124aa3c14ac795e72bc6117c234874926ee003aaf1c74f1c3e270caf155e78e961d3422f89c315fe0ddaac7d58f0e9e1d2ca57820aab1f117c2348aff001e465c3a69377841e20428cbc9c32b1e082a37ac6b501f605bc92a91971e0a4f4439d8bb328cd0b2e3d8814b0bf6005c1a088f3059600bc86786f524aa02bc9bb42cb859607c40df8d1f20e7)) (q (ReplayFast.packedGroup 6 0x4da62af85f516c611ac8f7866721d615142594069911a23a447388dd11ca1b0c36393691d0e1b249cb905f03e617d43de88a506324e9c52a8a57146a274c5288a5b14a6281c01a938310321e0c17b827310ae216442480690a6234c29d3d39714624e8e87a8a1ca6d34da494a93898032157c2fa87b116c643243338544a6d3417c94ac5f516b9417e5188a2d145628a43c193a29dc73b8c51a917b140d3b8e9b4905f1409321e19b94e29193157c2ce935301121124a9c45afa0fa0dea24fc88f1dc5074e3ec874b272d060e04880d303a600c436483ef01f623a447388dd24aa121c1728f5106f215949e983b326f6060a243c0fb07de1b24017803124c245cc2b582df0c5e4f4c79e8c8683a7034c47281d311d2034a0e9c0910f4a034c24386c70d86074c048888f1ee64a5400582e701fa00d4149884507da0e045d488dd05120a444328d5f0ef21c5c24f937b119216ba9bdc3391945232607e82e70ada02b402d805d11923084518449f866e127a7b9c71f05ca00d49ca88451ee54a5606984870d8e02444478035161f2114007847f1b05121e0e980d301221bfc58787a5090d2c3e04880d30dfe00242b680fd160e00d431a84cb11ba4e2237fc3ed23c9121e04884870e3e034c447803510862f822d7ca63161e29a2243c0d30122223c911800f06122c848f280348613210c243877483a7239c069c09101a61bfc38e871f03a603ec0ab925283a7074c47f929503a623c4048879f0dfe1c7c38e8887110a034c447922501fa53dc019883d1b0e0a4c6af83090ef22e4ca2843098b6e16bc02d83091149357e6ae8d5f274d031e38b8885111e12142f495bf0b7e22940638018a52b23f40e9c0910f4a4dec04886ff0e3e1c7444380d3111e074c3609431001e16bc94a80fd2bb222920e9d55726f6024437f871f0e3a221c0698d87001e03f48d8917311ea103479e81d2aaaf24049bdc0910f4a4deaa14cb011abd4dee04880d32852555c292937aaaaf024437f871f0e3a221c06994310066003c07e94f787ee45caa18d43117262f543bc5431a86200d43bc800f28a30a445d45431a8a20a545d4800ea853024444780d30dfe1bcc37786b10e3e1c7444385fb114a23cc007803501fa435c1498e4f09a212f48578d5c8dff075c47f86fea4a700bc92953d797ea00d29bdc4850dad4d7631384cd1ae5075e069868b0122223c37f879f1a3e075c1728bf5006a055c9bd8f72a54b288c9ba85a683af024437f90a303ae23c4069935d005e1ad407d92a5001e4f5c22089f31e7a357c11e8fd0a7af024406986ff111e1e7c345877526f7205c4608a32a6bb223c3cf8d1f16424d74007803510ca2ea29aec88f0f3e347c00588fd26b9347e29285290ee91bfe0698091111e1bfc68f82e51ea218949bd802f02ae21343d28f72a76b29e49b885a6a6f7223c01a823b06fe1e945904d1f81221e9468f535d8dae4a9c75352a582aa055cabc4d1f9a3e1bfc0698091111e4ffc952802f1b0e21945908ba9254d4a9604886ff01a600d407d815708fe494e57f9173ab1a0dfa68fc091111e1bfc06986b516423a9c01a88651752420a147c28f05161dda432c291052a1dda37fc091111e034c294917283a708f487340d383a6240404880d30e3e1c7444286ff06d2003a37fc1d311e60244069871f0e3a00c4019800f07ee4952069c1d311fa074c48080910f4a034a092d37b14f1034e952925305ca0034004809103a60494019803111e6223c59781e50326066c1fb837f1a3e187c06988650dfe1d32069c88f0bf6120c29d88a523061c040698018a54b024430b9253a4a61e94048525383a6024409290a30066223c5978c690c6a03f400784870eea14740f5888f0bf612ec10688a49d330e6450f4e75846625bc56a4c8387b200b2092c1d311fa074c48080910f4a320c1728091111e049473a8769005e03ec426837d03361dda73ac2e5032606543bb8bd506ed0496048888f03a6320c9ff88f3024a4a92667c381115a28c2092c1d30bf6003400488f30122219437f874d0e96070c105848f27a204943804c8381221e94048888f21464ffc1b4908286e339d455141d381220dc447881d3110a1c7c91280fd160e0da431a8f3d0066132c9ae436981fa320c58341d381220dc43cf888f1d322fd40e980312769074e048888f06e21e7c74c8bf505ca074c1e78b2107ca03eca149253199e50c485d83b106d2150416393d729631dc443a53d7911e4f5aa18c2e500120df40ca8ef90046501c6624ccf80120cdc0de8ccea4a71e7c4479252a8533a640e9837111e20b94048888f0f3e2c841f280fb079e4f4c1be819b27af42843bb53d39abe33146aec0231ab93a6604883710f3e223c8518e99107631a43ba8635090e50aa74cc37111e2074c048888f0f3e2c841f280fb079e3a6431a82e7001e1104929c7752143205c4618a3286e302441b8803324a6221438e871f001e03f4583863509de42849c4cf3d26bb1a2411e812d21cd494e1b881d3079e024485087a5012200cc018888f17c2205c9295357867e328a929c8c32851428647a90a0a41318c4172866d1602495c8f6c23906f94706243844aa143074c9ad837186e222149ae938901fa320e8e08c8286e302443d281d306e202444478b2107ca242a74cc09103ae47b2590cea717262c843bb43718122) (ReplayFast.packedGroup 6 0x3792958d5791b223f649d4514780d228a496487070e5e2af43c7877903ce4d1a697c069228e00dc00586c70abe3ffc02e9353009a134426b84f119aa4ac46f28d2ea563224c44587031a5f4e5c2b88e87085e55e46c88e871a5e4f4a6c8ca150f1e2842697d3b1071e51bc69793a8885f4e5c9c0887d085e115c4c789931b224df49d893d30ca624bc1c8839f140936469958aa12562286266ac8e31193335445d42e98b2e1b24034855f05d2113422e8db725e2003c2cc8d9120de1244673935f1176379455e938085d31b1c4c385970abe16547ff85f726a62324268800d05d2505e466888aa1571efc85549878046119c5b745978d921b1c01a86c90d8e0fb42cb82df130e42ecaf38377046e567a4c3c0690abe0b7c4c383ed0c0a119c69e9075282d566e5578aa915422064a885417957a4d766f28a312417143c5145075a44a455a2cbc8cd20ea165c2af920b29f21b1c364925f2bce003c22e8de5130e4e5c1f6855f16de03d43198d7325db12fc11587d49a5f4bb417c82551a5d482e2cb920aa43328545de8a18a417119c01280230abe53e490544198832107c867507580d2261c4874b6f8abe165483a8ffe8b2f261c1f686c90d8e01a4449890f2432165c268925f2c09165e48793970abe00942338b6f0ed2003c17380fd17520a4c148828907021064955859714221c1cacd4597a72e165c381959a8b2f370414893971ae2165c02e82f710f2566a90cc55f08ba11fc38e877f08960a449ae4987a4320fb4034855f11c6261445d88cd24ae0edc1dc846724160024a7c9147175207544c38291068e28a495595c0a4330fb436180690abe15c43ec880b19ce505ca8682df11c6430c1da8b711ade08dc11d80fd119a009c007888b09ae10a4381871d24322af402e8a290e6224a40d381f324a124a693d8d8b08ae265c4949603802a1d1651389cf0e8a287aa0bc3ed0d921b1cb01941709a2495cb02d0d72bce003aa0bc55f08ce13c4a0b8632ac07002c22e920b282e2c4ab00c55f0c5e018c7ff55ff985a21f2afec8ab155157ee49b8f2eabf30b0c0e38228abef48cc31b862d115e569c0e6871b0e320e04afacc75001d31362968c4cabe7302454d55f18e36070c3a655ef96ce009c45d826b0e9957b607a81292bd70a4c90f55e9858608a41368874abcf0b9401a823b272a0ddaaf1c335242d5786509838f15515766636906f2a863642ae8cde50e5e2a6c5798a9cab3722b47e955978d86224c7cd4fd3954228647e989feab1f03e48c9558d8e2e31a4661874b295e56f27d5c89300623eaaabccaaf0f1e2a82aabc2c1084e080c13855399b860bdaa91ca9f13fa394450b54f78abe18ac019802f19864172a39d1e516470fa448749b3a72e515459189b2a8ab2abc8608aa0a75718b49d58aa0a86300e49788fb501fd4f4ea2a8a3ca77313c445d536980fe3f0a56cc71d15b200d282fc3ed20be003a988d2330cce19a430d82371ae6243a963c62b160e4682184c8930e3a0c228d0c89323412bf62af871722d21d2ca33888b2436527457e51a198d21c7c8054caf82da32ba771c1e7258d13b62af86690b3901a603484ed0d86327a276d1a100d223a444684ed1f3601a42af85f5256e1e9446e88e5272e46844738b2911d23b8c6db93ef0b31358e9be8a3089db01a42af85f5256e22343d288dd11ca4e5c8d088e7165223a436386c911a23b8c22e84ed001e1c7c7a8819d0eed13b62fa855f0f4a2ca495b93971dc636dc2cc861b09da17d42cc8637256e1e9459483192622221c02d8d9f26f6453c6b15311806a222c75387771af6014c24a81e71fe20d0a771c3190bea157c2ca859b0c6e199c02e8545097a42bc7718a30a34322342fa80690f4a239c4728b290abe185c98886ff26d200c4421848324722f846c181eb110e4684007914f041a03f405684b90b26016a9b4c55f06d24ee42af85950cce003c2a2933b88fe12ca988c55f00d2185c44685f50f4a1b1c36488d5006a2c3c17380fd1e0e3bb28cec40b09a2464c011919ca57b0134174527d83ce1de282fc2e71e0d3f0e16f93df0762097c1be4fab91b6053c8c986350882360a7cdc8432a292c2e0b18db4916313b4867419f9f565732034c8dd146201a447288dd11d222342af819f0d86177c93e8b0b235a4764aea847d15a24af401a9397001e0fb411d82e506ee0e046ae84d1116218aa0cfc06911ca239c2af8f9b0bea1ec423591ef26d21b1c78280fd0c6a46340cf4f9b80d2239446e888d0bea3e6c568914f2b913e6e2af94f90bea3e6c51592af089a28b451487831b193e6e9cb855f05be222c5168a2b0bea28a43c18d89a1963e6a276c17f0246049c2cc4069911a157c034811f1f8617e44528d89171649f4060840b0882476491884ed09a13f0e034888d1b12177c8d64d8991ba28c447288e9111a3f0c82f8d8914a64a5452b933b146936266c48fc38bea01a408f88e511ce23a4446855f16c611ac9b491ef0cce166c01893c11e0a3f0c98888da9b1323946c493a2a0bf239446e88e920bd01a647288dd11ce223436186c700d24f4c51853a78abe4e9a9e9cad10bf2453c50193d30f624da29e9ca2d145628a4a3989e8a19b01e42cd4ad18bf2157c86680850672548c2fc833915a200e445253a7a6a616629c4c7ed145101a636386c311ca239c03493890f66)))) (q (q (ReplayFast.packedGroup 6 0x42ac0e393df0b1e28c46c48a28a1b30fb4a7f4e07924e202c03480450dfa39e4a6282df0abe18ac3178d3d231a03ec70380250762409486c800f206e134411c81c11982147c85e827110fe42ac879c20928d54096aee90249c0f157c31780fb0c563ffc69e80690efa132caed95e70752243a493c069008a1bf473c8abd298a157c16f93d305d619a431788e3076a261478184ed0c5603ec93d87d92a9a098c13690f300ba09141bb925107da07cc86c8a291c0e1cc40c281b712c2249cb014e7985be01a42af88930dfe455c38f871d1c0e330493091d29c0f19a469e800e8dfb1bf423580451c0e39e48d992b0a66f1d44989c1a705f14c4611b80349dc300cc2358f0515b6519c0e1823905ca3b82958c0450dfa11ac70394a71cf319a45184afd88d6224c3cd8afc9c0f157c3178b0701ea2dba6b6c3ef01f63e9258ec63726b11bf6a1a855f008a18bc07a862b160e01a45b7844d279e5234661944f04720b94019851f26be2af437e8cc1272e21fc58e946b03b2574258ed39705ca4f4c98f81a72b661cd41bb83e717951bf6034855f0c562c1c31780f516de513c9e78cc30a3e4d7c55e82e527a611344c3925711761f6499b404595760114235868b0dfa18dc91986670cd22c74a6281cd1ada381c78293dd2922544c67fccff152d381e0e687511ae71f649ac4d6d8c3648cc16f83b12bd52c7658e86fd1ac719a431b8d6299ff31cc52d4b1d8dfa186c3339233008a11ac58e83e71ae63c1c12f8263110e1d4258ec6fd2466011423586c90d8e157c58e803507da08dc5d492af0c3248cc23583ed1e0a142ca33849d1c0d2c7637e80450d921b1c01a846b0abe17dc2cd80790c321b24361806907da3c1428591ef1c0e1ed42508c7111611bf6022846b0abe3ffc37e8cff163a4d4c25f8cd51ad9367678295bc9adb28c451687dd2a592c762af80450dfa0b7c6898cff08d634f48078fff0d921b1c01a83ed1e0a35b4313837906fe0c3458e87509adb28c45168bbd0702579c0078e0708e24be45154d138e2e455a67fc46b1a7a3c1439c46fd808a11ac7ff855f158617dc0318633097e1bf466a8d1319fe35b46ce8aaf142a0e3c5214d9d9b261f745184d6dabc22902689c0450abe11ac7ff8ac30bee018c319921f0d861bf466a8d9d00d20fb46b68d1305ce39e41494d1388d60584144823b046e3ffc2af8ac30bee2dbc83e800f0246109c68987b5069135b6034890e99ab224c3cd958c8dfb157c022846b1ffe2b0c2fb80630c661b1c4668d6d19aa134400586fc99ab201c66a4d6d945a011446a846b02c208ac2af8fff158617dc03186330d92234446691691ada12fc95882e711161c0c94087d6a563157c0228ac30bee11ac7ff80630c6612fc36488d1119a45a46b688d502c208ac83e88bb0fb21f4c940c81914553c4655f87b5044e00443a24161975205826b6c79b0e2e455492d81e71c3d34be9f48ce7101e32cc2cb4045808a2aee0348a2e808b2344022493d8c6e07d2494d0bb2bcd16be16f8f068a17186c919836b20bd0ba62858f6882c3157c2ca8fff0bee018c2d740458d921b1c01a82e9008a19a430d86370d86157c0b082e300fe016c6cf94c5089a07d69cb81f482c3011433493970c6e058422681f591564c4a0b0c0450cd209cc1748069272e48cc12286190c6e1b0c345855f21e653144948abd115657f49958aaf152e278c989881915e61b9c8228c7310b205840fa8d309253224c369d22517f210be940888a85d30114334880b0d8e199c2a292330c6e1b24361868b00d215c41748009001600d482f8929007234bc226842f1ade2aec6b6893d056e079c00b822704460c640d393a9166a4c4a217c893006e11349cb8e870da6079c3bb8703256210ba494c57112523c4469749298ae217144948d6e9e23224c01b93970ae23a1c36987a903ce1ddc381842f115655e2174c6c90d8e00d402286690d8601a41748f1097e7224c9128bf29e2318dc9cb85711a5e35c43694d2f957a34ba6b8c893270134be9cb88ab148e28641698d2e97f34894642493da72e4d1c63d8e5692533a1c9cb86d3002e12f43c087a9115634ba369c8ab1cad0ba603483ed2621011636486c7006a01a42af82e9008a0b8c69e807f27a6113423392f101e6009c2cb9397121e4f540d387351451165e9f48faf244101162cb804500d24e5c2af82e90d921b4c22e8db725e2003c2cc906f05c2124418a93d326be069c55e873114511b4e02293971016157c17485970b2a3ffc9a984bf28a6157c4499225111635c41708303060a0a2c148800f161e09c42668f10808b165c3649447119a011422e92f1095212440078bf92bb101162af806905d22334369859711c61b0c3028fff008a4d4a369c781157a2c3c91286d2808b543493d918d097e01746b7868b0ae228a450e8707008a24f4a9992c9125207cc8558d9d88823672494ca2b0e0e1cbc6c9838b15264114494493d8e0e4894445830311761f6439787d5046215c444582d105c2003c43e8429144e411422b898f185a24f2822c4e509be1b92022c2db10fa15540228a7313ae411452653818f52079c587871f0eed4df63838aa0885f4e0421784e509be4df48a3c6e5152d34be6f2887d155e2a5c53e959b0aaa14c421742e98b2e157c1748d2f089a36dc2cc84a90922451a9e9c70322ae) (q (ReplayFast.packedGroup 6 0x210400580090d16237c4c386370cd648cc82f880d057621d429688ed293e451a4c3c0450f5a210400580090abe07747ff807d26a620342688753004a150494281ce894f046c361855f094e0b8c69e807f298a186c6cf805a894f011447680450d8e1b2408d8035094e0024005905f0c6e1a2c46f80690abe10bc28544a7808a23b4363811b0d9200d40ee804511be0daa0eec00b008a237c07e90d705ce0fb41bc84d111da357208dd21f03ba119c22e846b02361b2436386c30d16011446f80691082003c17089291b6e261c31b866b24660aec0e0873927aa00e443a8fbf1b0a129c7f8850a930f1b1c364846708ba003c4948db705c20114034855f25e2543483793b7062206f4476834a83bb1b2436381dd0069247e0e687528fc720e495f41dd8236403c02281dd1e0a186640692fe8b5f18b48a3450b945e544c3168cfe89370fb42d741dd808a23b408d8069008a237c2af860503ba0dae5148a31143a1f8c90041dd87da0b7c9e99075145e28a4518850f02c31e14515411ba43e046c22e846b00d2011446f86c3001e077431b866b2466186c2c9834511da3efc0b0834727560aec3dd81e3037608821a2c3ed06d5077602288ed023611740078045108211ac226806911be1b240ee943117e6082e5178a31123e28a43c28d8c83bb4bc40348045108211ac36486c711be18141f695e701ea0b9411d820b0ec61da40f18987145d05862fb8d8501b23fc400b83448237487c36380450abe046c3d68f0523de20143a795a328ce17142fb87d9101a48cc7ff806320fa18cc268800d039e23b4919855f1ffe0174034804511be058474381dd280254720b0c045057e018c02e806911be0fb4af6837b068e0b441488f1103b9046e02288ed008a046c33588df1f7e05849f74497a8d20d1406c4161808a046c91982bb0c32186c31b88410d86237c034855f07da08dc783850b1b0a0dec14e888705a22fe42258381213e076412d847110ea125c24d92af0b36037402e83191596058417b8a16959722bc550416199a22aa43f18160930f491c9ae4161915a2aa208dc0450d8e01a42af859516de261c7ff85f720fa047431984d108820584476811a95771e1451441618abe18cc25f80451082237c1f6829302c2220c1158291272628a451887e30fa924f6137826d18e922763c989fa8e73427c910462195422e7c554442f8bee43321b9cb2311b50a063da9274843351bc501411b945e287450194d3143d01162af80450cbe1acc2f78b551e6a2384315880b0432330c01c80310a76147c38084bb11de046c0bd80c9137d0866633804483bb285c55991e715960bda022c069145e01a40ee846b008a086455d842f08ce0a04226893d157a37949cb855f0c5612fc1b9442f80d211ac233828128e6224c40580391b6e11742af86d30cd61634217918d0c42513c6618bcf1982236c7cd9239277e12ec9fc86f5840a07aa217c8930abe18d437a80f9244a10ba37ac55f0c6a224c8d28035196600247cd9239263a07aa369c8930c56519466193f307e246841de841109db0b8c18842819b6e157c334862f0c56345c69741dd95760864022828103ba403c2af84ed023e1b4c43f95bd28ce48cc31546d3823e157c4ca86d324660734a3387530e32427cafa46d38abe18bc493905c89db224c66a8717132a32146bd800e83bb0a049cb81dd163a01a4140939704322aeca6280450abe18ac3178d3d20ba3c0c7ff84bf231a00c44938883121e1b4c9d8838109da468c85544ed865e13b418781bd29451b4e5578d93155113b66f8877c83bb01a41408abb008a157c449947303ba18dc2768817108600d436984bf15f91b4e31a80f90da513b603494731126157c46d890f07d610442068ad91afe003c44e8cb083bb224c140939704322aeca62804500d2157c315862f1a7a452c7ff84bf19fa489446d888b121e205c17082ff0606528c00784270efa11fc14f82c123ea1e04a2a885903ba2a72140cabb05d6086402280690abe19a431788e3273218ac69e94f7026212fc276892710fe220c39c93d3157a28a496486f50e621f540d3822b050207cc98f925129463eba140c7d5050206241248a2b036e20b449b895a89db157c334862b097e13b48a58d3d1126489446d87391116205c18188bb0fb21bd637a8a28957701a45178abb08d61134a3a8a289b1307241104d638f361c5ca334cc18a3e11048c94abb8432358c55d4bcf801a134481b851f26bd2bf69cb88ab28a92aee02282cc924f3f2c0a788da8dfb0cec5e742cd8abe52e4b004219808a1bf410c931b15fa0b3416f9233076235b486c8ee100690b3602282190dfa11ac57e931b05be157c315862f1ffe03ec1668025076243647708eb8859b1df427895db04370714853421995761bf4022821908ba119c10d880b059a48cc2c9942c859b119c85d845d05be01a42af862b279e523481284d10a4608e40e08cc106ee09c485e887f07ce43cc166421b8dfa0864233845d089a01142af8669130a18ac9e787d909a2148c28f935f145648d451442198dfa0b7ca6289271016381c91986671ada08646c480fd26d1086616f83b121b208e40e0803506ee09c485e93df07ce0b3410c858f043645d26c4c6fd05be381c91983b121b235b43338069124e4e5c0228e79157a531401a8adb001e21fc2228cc10a3a) (ReplayFast.packedGroup 6 0x2a4458b8b472afa544457385328653298c52f8a6514ce1f6c6359139183a20640d6893e83fb28bc0fe8893008a1b0c55c86c90d8e1a2c194879b0e2e3a9c23892a48653211444983291b2212ac9b8836a89571e043c7879514ca29d451f89f70a92079c80f8dda86530ca49b88a1506d72a746ec8a4286531a2c55c884511260dac25583291422283424dc70719510ca613983290f52079c3bb87790e0611c47728a39149a0b4c6ed831f07064ca42bb82f68653370c2178a75147e294c4fb90811cce386c1948db5103a3e72217c707227239448d488cf1bb50dae1398a63149628245328a370936212418f8e670dce2c2c37241fd86d607f4517436b87da01a444986c90d8e1e6c7b98b0f05ce344a0fec3ed108a224c02286c315721b24363868b03fa1e047b98b0f17520a443bc8471276a1e3c5328ee514e907f602288450d862ae4139868b03fa29a4549937114f2295c50a8a9d276a374cab8831f109211c4374836b05d227ea1b5c1b320b215ec99841fd808a1a2c3618ab9108a243c1b5849b03fa12aa174c7a924f907f6022868b0d86126c32783ed108a224c36486c703fa3dcc587803717520a443bc847105d23b9499442e98ae6169c2d741fd808a1a2c361849b0c9e192c1f68069112621143d481fd089a10bc17493d283fb370c9948c1d0a9239a42d38a1113ee4e742c0809308e23cdc490805d00ce07f407e82e700b507f66d29225001e1dfc21481d9122206a40fe442f8f520fb44498845089a0ba4217858d26c2281c65d89e68b1b3124514442f87da068c034842f20e912ae539820b0a921ea40f385a708e21de224dc8451126297c5048a650e0e30747289111227206b41c589ef08ae4e048de898e86d7011434586c315720fb4449890f03461b2436388d709363dcc5878ba921ae08ac43284bf0e0612ac1b5858c8b5f282c53a8aed227116365478a732a7a283a255ca6306d70dac372449b912621141f6890f0d86011455c88d7089a0ba434581a30f52082c37283ed00d241d49e9842f9752435c11584bf06d71f5442987d685d301a444382e705ca003c23f8bf90efe189c266829124ae0dea105d20d151d07763e982e91b15068e580861b162501a644486251632428a022c04511d601a208dca31140603fe63e8a1c80d3011447681dd01fe48cc333811b08ba164ca168069008a237c25395f71461046e07f92330cd607740348045094e046c406891e8237011446f811b27de03fa08dc1dd298a03fc333923300d2011425388df05be42ec6b690d9006a20fc16f90bb21b200d429e811b27be1ce41328874823718dc2c784bd00320b0c6b9887481ff077408d8069008a129c2af862b0c5e54340d18cc3006200cc1058db70b3212ac1b580ff07e2519207fcdb7198600c4233846b008a01a444180ff06963734658906e81ff330c019803101fe03cc9df81bd276d03fe01380ff038e0b0c00490d486d736dc2af862b198600cc23386d2841701a42af81dd023618ac0d18cc3008a14f446f846b289e119c25f82eb094e0d3416f93cf291a42ec96393d3030a0704122925103e60b0c10588748347157c0ee811b0c5e18ac0348045094e237c69e900f0346210441f94a91b3a0daa0d1c1dd0abe403c08d862b00d2011425388df0346452c46d887f2b7a0daa0d1c1dd201e34f42af811b0c5601a402284a71b3a046c0ee82df069a157c8078d3d2a1a18ac25f82eb00d2011425388df27a6068c29e942509964b1c28f800f096e009c85d8185038208e400c8245058609c40f9820b8fb228bc5188a29145630643ea8785105e08cc872951f12e1068e2af862f01f6068c2af862f01f60b7c7818d3d2a1a18ac02288db112600d4812820b217600642a0952b096d082e16f95dd204a0afc7f694aa83bb0114476842f03ba11ac10586370b19082e034811b0abe07743158cc3085e11ac226804511be4f04a328893041510be0ee842f0c6e11ac02288df287110be08d81dd08d61134034804511be129c2af862b160e330c8d0820a83bb0114476842f023601a402284a70abe0774335923309362034af894670ea61c64132800f0b5e20fc29e88748b5f563c01a458da8260112285ccc10c69126e02281dd11be21aa217c04511be23b40ee8637085e125ea4f8a30885f01140ee92330c6e046c42088df07da236c44189e121b10776166811b808a23b4034804502361b1c3648035085e210472781dd0b1a126c31b846b0d16237c24b850a8b1b119c97890d7274e03cc01382bb127a128a24bc11b03ba01fc1718069008a237c217846b0d8e1b2401a88410d861a2c253855f2a1a18dc919849b05761ce443a852d0b5e28bc31693f683bb01144768069008a046c36386c9006a10bc0ee80090016417c31b846b0d16237c28581dd0cd63efc02288df0236002436386c9006a002c82f9233085e164c2c6863708d6210403484a70abe2c8c390849700a6505a591d3ab0576079c4c3877904da2b2e2478874930f079c00b822283bb011447681dc894f1e8412d41dd808a1b1c364811b006a10bc23392f101e6009c15d805703ba01a446f846b1c9e21042af93a727a6128c3ec826311aa233414e8c6d03ce28bca008fd2885f046c02284a70f5a10bc1718d3d00fe48cc39c891e885f01a4361855f0236129c2178d6f008a1eb436386c9006a))) (q (q (ReplayFast.packedGroup 6 0x1b1c34580451dca11c417481e91d4e1c0c38b8a3110fa4e5c9d888ab1d0e3f7c97e9493262a16340d541e98a92238c3c0879b272e28c49d888ab1fbe4bf4a4981ab262900e6022801d11c623b49858363008a0074471884511da224c3618ab907d21a2c77284711b4a00e458794510ef100e63458ee508e20ba41a683fb0f021e6c4059397007207a472b8c2903f907a66d282df15c603f40f441fd95262a5c54789f5181a2ef489c8e511846542202bd1391ca24f2a00ec01d11ca1b0c51180570d8601140fe8ceb15721a2c3128a210c4e493c7af847308ea1524139870d10fa010c3698a310c9a45bc37388af208a1f446718c43016704cc05981668fa3193483f956110d51b4e5288a3d152e2e6498b82d9221219549b2462591be00720fec057003a096c02288df03fa2a5452c8a6b1566407450b8625237e2a7a0fec045003a237c1f6805704b61b0c30281fd14ee29349b98a7d0e1a301c50582df0c4a1b4c53a41fd808a007446f86c300ae096c55c868b0c0a07f431283ed05be1f446f282731dca28c44178475119b1b4c5298a8f262a44248b788af2ac24114435c39b12e920be81e95f28fa34dbc5338a6d0da62992312c6250d921b1c78295a32b4e24a4acf46d38f0a143a0fec0450d16007442886c31572015c46f81fd04e63b947af86d30fa219348b786e50dce4114282853502662b923e8c01d0dd3237c51846d38a922a445078a51152e11cc56f8dcf20821fac3f482d705aa2bba0feca6326de292c5338a0914da0e6418f88ad0fd61fa4671891d126630444a3897d03fa21f42d382d705aa10d6239891083fb21ec2aa8c2d05ea0bdc0d4807302ca44fa02bc0450d862ae400e88410d921b1c345889300ae1e5c38b8bf51d4e237c2388435161e07f43138a2080af224c022801d00ae237c2538bf5161e1894a5246279dca30aa312c84107da03f45d48c79051242ec2a08875213e13c486b41e9a1464894007877f08960a44313837e80af224c00e86c70d8601142538bf5161e07f431281e91d0e1b4c51480571bce293202bcde714f6282c02b89f08da73a1c0f48a391bce28fa312c2bf03ce18944c38347255518964208d2711aa0a720fec00b008a03f417388df1abe0a4a0f4ca6b149628dc5328a0913de015e1c18e54803b007431280450122211444687990e2e382c0fe877703ce07a446e8e1f21461254248888b161e11a48a8805300ae01341a1936d01ae049c3444625803a01140c188dd294907f60228091108a2234312401d945e1b0c00e8a2283474dcc6068a7c803b07f400e8069865228b200eca2d03fa4b7436181fd06c615240228ab90d1616a477281a30e4600741758273144e28ac50f907f03da28741f688cd00d107b623988190a9221f416d82d912223ec44a1898f012e01c4ab2858080d30b7c034888b1e0a03f45b8890e83471b0c0fe804515721a2c55e81a314ee297c5398a792a0a293453a932920fe31dca8887ef0fb6114c297885908ee0aac94e41a3945a28a40fe8abd008a1b0c55c868b003a0bac0f68ee508e215246f2860518461f6c89c8c1d034e113422981a30c97287443e82db05b2001c51589a9167a364a0d1c1fd1bca2af400e860507da0b7c2878a31119a0fb403482df0d8e01141da8b71034640aca7c830f117603d404580d1019e55d425a41ed94c6292c5348a6714ca1f6c89c8c1d10322bccabf8c4f10b244ec4cb82ab03d9189636486c7086907f6517801d03fa1636516884511261b24363878f086a28a20feca2d0d86288c50f801d03fa0d8c02286c315721a2c44988450d921b1c21a84379ebe3b942388549108a289c83f843705d228a40d5c70722723074611887d08a60b6c0d589e8886f09cc51f95410fb63074611845305d227ac0d58cbb036202646da44358e2e45543cd81e91d4e428c23f92d683fb0fb416f8069121e2dc407e9074803b28bc51680450d8607f455c801d0b1a10dc53b8a731472282c526870d086910de00e81fd008a1b0c2c68549281a1a2c55c8ee514061a2c7af8549086e1c346f744378a9229548978a41070639941698ddb2a8e0bdc21b871500ce38322c6ca6314be292c5048ac51ce228da00ec1fd003a0ca63c48a2a803b280c3618a23008a1b0c0fe86050d1600745138a1f14561c3402286c315720d8cab1868b1ebe024c772847107da0c7c8708a2b10322bcc23981d91462234419488cd0b190ca616b82d5065224442d7c7df1c111636034858d11163c1407e829300b60e04975458d834601a44438aff08be112c25f8627099a495c92c837b0fb208ac3e84363808a2882194c8590f9e0a7caf2401d957209cc55e857b003a3a34521401d9bca00745048a0f23324d845038a05142628445058d090eb61fbca61907f055644eca85401d9bca0ca41b18a75003a28fa1b1d139183a3944424858d147229341b182d3063e389a2c6c1ad0a923f24a068ddb1c9229044b381e115e515ee1398a2d095737942558a09141e46649b08a07142628445058d090eb61fbca618f3320fe11d47af82ab20f244ec608857781322442255cde5065228a460e88491846114c0ee8a7714e654145268c772a2241fc2978c11133211da0eed139035a1f6c6118849183a0d347728f5f06c60dacab18aed182202644b289a11d1208cc40e81dc86d7152460e84531846) (ReplayFast.packedGroup 6 0x2ae43c087a911ae049492495230a9215fc1058f0f06e63a0c037801f1822265c4888459035a44e21b9d36126a9011e02280470122211400e91e5052e22340c1915511ba0fa4a5242739fb2280a0d1c00b0e79011e51782730346011402388ed2a9508b638b91e0808f28b4022827303460074a3988cd008e288c44a83730066205c2b28a2b0f12289c4678037045a2d3423894870eb23cbc38794d0919f068c00e803304e6011c511802f112a0dcc2b291a5119e464c6b59036919f00742b288950e79233651b8a3d148e3fcc52141a391be068a420c1c706291f46601918d0c4a401425941a3945a09cc3e881a306520074019811f112a15940178841145631dc2388be7169a12fc661822d1e0a2f446c94841803a22540178a2b103231dc2388be7097e4304514482f912a15942e2936b0b7a11f48ce41a38fa222542b28273005e00cc00e91e5108a0a5c0d186d3a33a12145a64273808e0fb413988412002288a139ca2d144e09cc325c045181e2882139c64b003a237c01780330fa2159444a836904e60fb48008817006600742b28369112a1bfc0178de5157a1b4a3e8c04714451b4e3ac8471240d192e00e82cf8dfe28aa139d169160503a6580949c808f28bc022804704e6288407488ed14624fb451341fd802e522a074c045003a011c1678273023e03a45108a2b0c96205c0fe8a2d0a921c347f987dd1b9e2ef48878a3c83fb07f4557464b86e621fc51890f7144d03a61398045008e03a447694a481d3192c16782730b4201140238ab90c0a2af49d785491bca4e5c43e80e9276222ac97e9493262a20641a98b2a81d303a4557464b84e601140238a6d0c9623b49bf464b808a0b3c0238a6d14c6181428142738b420b3c0228047157200cc00e83ed06c6192c420825b11b621fc44082730da61f443a58cc309f247723e8c80d0ffe03d485846d380664f9431580f5198656f2139c2730d872aec515427391da09cc313ca5114b646fc52942738a9237943138b4707da007442088db110623b413980450c0a28c446691090d86193434c88af11560e6c76946c38a1e2a3a34aca910f122a4a325c045008e0b3c1b185a11572192c2c68549069a07f455792fd1b9e22bc62188ab1fbe0bbc3f492408c97011c1fd890e8b1b2a442c68aa48c4f20bc554457b965a0724013450394ce29a456287dd1032303475f8d9310b2215ca6186510ca60944281892a859f0114023801d1126479437f884507d20a5c8aa94a4808f237c02388e3143d06ae6f28a9b1426189c0ee4047945a01142d08ab903560d8c0238ceb059e289c3918273145628740f6c5490f121c3440c926918ee2d1ca6188550b5241fc0f642cf945a0d8c02285a1157206ac0238abd0c0a28ac074cc7708e637942a492c914521cbc611864a808f28bc1f683fb035600cc00e857b059e0a545d48f05008e03a43c4878d03d227ea074caa50f2a07a44fc40478af60fb400e83fb059e0a545d48f052186205c1b1834d0b4206ac0228ab904e600cc30286c30da6530c3e88a93142a1a6434a870d1736558c498875912a616940f480e9008e38a44fd47d187da2ea478290c3003a530c2a4872304e600cc3868b470fa2215634c894115aa265cab293e70dba094c72447d18e1a530c507887d03d20b5416b89f5000e0db47ce89af0fbe14ca369c27300662a445528a130d32558c0f489f90d93313c7ce87e11b691b0e51680450b422ae41b181ab07da289c83f801d0af60fec167881700660a548618ba91e0a28ac55f827303d227a41b68f9d0fc22154ab08db4886f36d47ce42cf87da00cc46d887f1102220c1b4843711720ee445b83b72bba52349028751001e064ca5681bf059d15ee1b183ed07f616840d58045157209cc3028abd0d860a54861857b0d8f37942a48627168e0dac51686990a922b54514956f14050dae6f28a9306d62a3a313ca9b1846189a361c3ed07f609cc019801d008a181446d888111060da421b88b924ae0ed41dc83b727ca577426b920501c2003c0c2857b0c4e289c34c8a2d04e631dc57985a51f620764023829d053e3422313ca911536284c34c86951092558c4ba457b8b4215ea312d18d258510de81290d9160107a63da90ad06cd06ae4718a1f008a168400e91e50dfe0d8c46f8ab9144e06ac51786950d32224c422829722aa15241e788e304e607a45168a1d14522b546e9843706322afc93d82e300ee44c41894437821e41e457a8385080507a64498845052e45542a483cf04e635c450e8a2929922b546e98fdf070a2bd20d1c00b0e3a068c3bf41ab86c600748f2829711be211437f8893008a455451785a1157228b4514878f086d068e2b584412349007600e921e816719346718c431dca3d7c37286e70a0a02ca01cd0f5146d007600e88e9145e007447680450d8600e400e8a7911c6068a01cc01d11da1b0c01c8045157200741fd82730d1606ac0f481fd152649945578aa50e1a189455e878d13f615246e78c43115e01741c082ef25f62b32312c54919c6310c5a38f5f01661b9a2c6cff3155107f66078a2683d3238c00e41ab808a1814531936f14d2299c56288191e6611d423988e314da1f746718c0d177a1f3463f865104a224aa01cc0450d86007447688e30072068c53c4039945e0d8c01c80450d862ae42a4801d11c6211447688930d92)) (q (ReplayFast.packedGroup 6 0x10de2428028885f03a400e8029008e159444a803507e20db410588ed2002205c24291ff16ae12fc0a6862f0c6e2bf21f8c56502a6053c2858b4c86db011c0149001003a237c42580e90aca1b4c02380292002007444a88df1096205c0748035091247fc5ab84bf289e13340a68cc51602358c51490c1145903a60148565008e0074022938d200203a41b6884b11da00d407d8487001a464a1b6c029003a011c2b28369271a0114105803501f6464c317800d1e7a4a7a074c01d008e00a4800889511be212c01a80fb0aca18bc45a8369244a18d4a27919301d222e41bd825f0ea208ac66085b90b8a2d5c0518093097e01145b8881711c60d8c1b695490fa61f6c9b08a532312276a1b6c0470052400400e88df1096205c2b28035152603ec8c9863501d212fca2790c11ac62a3a1b5cf25298e42ca1a7c19b03d50c268bf825b832607c20afd5a902bd049663d8a28805300a41b1812511da546a014c0291461082e44988db1072243a0f6c71f17e104960228029024a552a0a5cb69143904960928a22827f03ec1f78378824b04940228029027e28b412d801d06c656b45188a1f144e3bd46038a0321ee01144428f050e365492092c13f008a00a4023801d112604947cd8a23145a20e446d8fc1144228c4a5287970e2e43dc0a5863717310496014812506c6224c00e883911b60fbc023925b2b5907763ee81ab9f32215a0afca630a0629b209fc0290c96289a092c90f0053238c0148a2e821f072c19a830e805300a4077c8df145900a60778045157218140148a2314420ca42a48a271456206438694c3168e287c50e887d05b60b6448c89a52afa306c11781ec805300a4511409985563c62014c0ef0652026407780451572049450f83b505be2b040228a21144e152439182eb069a229c45e8a2b10321c34a618b47027e043c0af8029205a0c240ee415f821e21540d5815f069d06ae083840705563962092c09901de287c4288de505d628ac40c8af3259228a4575827706da216489d82ab23a9026650f80ef065203bc55f801d008a2ae40928363144e1c8c1a68047117a082c28081ab027e280c087850114561c34a61809903ba1f7c3f090792ace1b8c7414099821e14042a480290d32057cab08f5f020e101c31b809905562c1ca218185201504fe51594c315e60a0c42a8f5f027e0f821a7cad503ba1f7c70241dd90b2215c7f09078835703bc9404125808a2ae442880ef157a288450f8045157e18144288125114e011c00e820b0a0207740d58a2910a21f6c42c82a50d8e12aa0d5c287103206aa0eecde51452043c1a6913918460fc481080290d32077472c420b90a2212c01a80fb07de236c44090b10cda18ba092c36b14c503be47188df145a28bc00e8047024a224c7cd820b006a03bc55f842f159103be50f862906c6011455c801d008e237c09288931f36082c01a81310e2e03bc168887b1d0e222c513842f214627a40e2834f29923c7c1c089cf062a0174040857f16ce34821a7c2ad0f2a0f3c1e8834f11b6102440b81630d9103be3148363008a2ae400e804711be04944498f9b041600d40988717086e288c5139375021e21f4077842f13d253243ca82ad070a1cec62786e30fb2312c3cd90fa8e77207c3e0914881df03bc75e8a02886f04c4391801d11263e6c1e78a2707a2236c5118817247e1c4c21b842f13d21e546278f9d0fc214bc6da885520fd10de09880ef140627a4ab18e47086d18a60928a1c885f1c5c3ce90ad1f3e10bc0a540ef8e2e1e74856814b01de2d9c46495ee885f03bc5b3420b91be28b45178045024a237c5108a1f04160114023842f063249ec563937514521c1c89c81a710fa0b4418780170f5241ca217c047003a224c7cd80350262082c1758605085e205c514878f0fb644e460e9511144e2164676852f049e0a9449d894112be26a40db8f6903121f4a217c0451572011c00e88931f3600d446d8a29079e04c45138a2307e344e4810878f18461524087842f15ea0e9e40f8ea515a9082e022801d11263e6c0238e87157e28841058817006a04c450183a70c5229321d3ce61074e408c1f8462994a637a451a43f187e218a43c78a288c5328a4217c7db2a22410c42c43f194e628f46f48a8e874f289c514878f0fb65444424885904f236d2105c0451126011c00e88db07e2082c501842f1451082e44987a91f56221465090a2824b224c023812507de082c469925a841704941f7804723a6237c1058a2c86131f7c3f083a685cf1f9c8108730841728bc00e88df024a0fbc18480471452082c9c687db183a113431487070ada2c1c17380fd117218d4976837c8c53120c449873b05ca1c7c3bf819b26be18a4295873d143d18a631484cb24ae0df239ec52d197627a239dd22315b50c264498047003a01143d4803517c20c2424181e9110a1f445d6436780ba40aa0f4c71f03ca2cba092c893003a236c4218125110a07a43cd83670e762c020f4c1250ad62224449801d11b6205c46f804723a603ec929920906fe12fc11581e886e7082c556889d1539082e6c08f5d13f907a696487d2824b224c00e88db10860da409291690f361c5ca3181e9001e117c3c541259126007446d884306d2205c46f8045008e474c07d92250c5e18d45b89193198218dc580888b0852091410581251459082e3e891f4824b) (ReplayFast.packedGroup 6 0x49fc3b98aa715691dce89c8a2c8edf0b1419d8be32bc64e842d985ab28b23edc20d91408b67543c53f44a38676005c6e684a3083a089a251c33b11060c4c0de931d17c621fc90b8881002e08043e891c71a8e17f42d9889303ce1dbc3b992e9001e1b8c01a8537120a12dc27d84a28fa30cec20f8dcc8f832af4a0e478b891a1d8e00580ae8b670cec4418be3002e471c8a080d51a8e16cc2fe8899003a1cf64768a310e772a049f546f5950228c2371c09f0da705b469246c9a1ca06b442487071812308488882ed074221f44978e371d851b1e38b8c988d67172466992df0dca11348244699810e17d42358bdf1afa192e0e286298ac2158c007428d8f6217d49094289858e0a2414683768a1f1214753450b8aca02443578adc8a070b7c18890bd010e2f6a280c861117509ce1398a1c892f23444698158889319a43398a3b0d2228f2206c71712710fc652685c9149501163458d951466007600e88e700890d8e3ce8f9e808b011451742cf83922cb20eec7e90fd624ba022c0450aca007447788eb08920b3c0ee836314ae140c2858a5486c7103444a801d11d61acc1b18927006a178ca664363881a22542b2801d11de23ac45386b32b2e00d41f8814d01f240045c68b4d102e1bdc953948f097e28b43ee88ad13660e644ca850e83bb011420682cf01fa03ec01a8481092d06ae1518936808b011400e88ef11d652cc224413fa1e2335c42b40578fe63fea022c44900ae04fc280801d11de23ac36d804514ee54145268a790f120772022c44900ae04fc280801d11de23ac02286db0c0a0d8c0d58a5714aa1f74386878910321d642398c0d177a364c8cb86570caa131c1258e14835700744758a2d003a1b6c224813f0a02015c3ee8a2b0f1206aa1b1ca6714d2292c56287dd035720640d5405780ae288c02285c91441015e511844906c6007447788eb0a92015c31b866127a2229c2bf805d181a22ac4578a57272e0e649698a1480af04fc00e88eb145a0b3c2248363006246c4805871f10860074449834d11de2ef46068fdf0caa18a492d8a5300ae2f843d489ec8c53210c00e88930a0200c41a686db0c0a18a492d8a288c5343846068bbd0fba1c1c3c791391b1633dc313cf99197504fe22482cf006a00744758a2d01f600743598bbd181a0e0431b813f111218ba293c1c50e99142e3ee801d0d663034a3c8d92881b22542b2801d0d6618bc28586f70b710b3e517840d003a238447788eb059e28c42818a2d0fba28ac386801d2812524425f8637291d143e9c18a048a07159400e86b315b90fb638b92d6859f00744758a2d003a2384359802f081a0fb492a849708e24be400e86b3059d125e44a8565003a1acc5a68da70b71103600e88e111de23ac20694b31461103651184971196007447086b307da4954206804511de23ac3028a210a063c142878a031462287c28fd0e11459143ea3190a3038a4e42281c54907da379455e8a311452143c168887c892f103400e88eb092e2af46f283ed0d66236c44186052416112224bc3ed003a1acc46d88831102238492a88eb092e0a441bb85030a3e427c137881109e218aa28fc87f27f5140e00e86b312c6140caef449787da007435988db1106238492a88ef0066125c28195df27a2003caee81c50ec5140e13590d8892f0fb400e86b311b6220c43f802f00664e6c00795df21b208dc9a84449803a2384518440d803a238447788eb0d66224c37f884523ca0a5c8aa840c886f4f6c510440da72e28c4023d3a3143d007602280470286007402388e5081a46cc518440d808e4d620a1ca270237316c51040e9a80e3be2023c8dd003b00745174029900221d200ec0e90052011c00e8b05028611242b288950b722d34800840d082210dc01885eb1f0647e45fe862f0c6e0c4408d448794d231ec53242cb94da30345344047886e03a40188029112a159400e8449092e00a4023843701d20b2c800883f121d0b2e44a8565003a0b2c8b484cf090d12ae38b87970ee9125e1f39255240d011e014801d0aca2254224804701d200c4a2f4047808a00a42b28437003a462c0748031008e3e14245884315b20f9c9af8487808e0074022800f160e3cf411e8e252852439a224c029090203a221bc8e301d200a400e843702872c140a14437886e238c0748029112a00740188565008a45a42438b4d0b72024c0d185eb240e4eec7c18448890f22542b285270a3e0b2c800443781d200a400e8031008e10dc582913d200110de21b80e9006200a444a8565003a1204a2f44378052007444a80e909162d3404988e3008a00c47cd8437014e3e0c8fc8449960e2c043368fc32b6e288221bc565112a122c2f585b8885f54d44ea85d313b10db60f2901a8417028c74040e9805200740238565112a00d41f890010416212c433886111da03a408f836d008a20bc510842f23fe2d5ca278093014605348ce927b0c5e112425b863700220064a8980b9086e3e7c24b44378c4e18b40b28a96885f011400e8029008e159444a803507e20db4800820b109623b40748a21102e11c4217847d233a464c2de80f90bd6003c4ca8e871462527c3268f54885f28ac6f28abb0eb1082e0148565003a01140238895006a0fc41b6820b11da464480080e9085e1c5c21b91ff16ae513c0a6919d0c5e00343cd8f3d2b8e1dec25b86f50ea5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ae252844b09d6145c269443f813e159c23e80a3081610743de82b90186005c43f8887087e068c25a851b006a2e4c1f494f30daa14fc2e0423f883a1ef4205809f0f6a4b9405180a105721eec3c080c30676005c11f872108fa159c25a852d119214fc29b84eb006a112c15e9397119e109c1c087c12b35233e44387030f0202f496a8311034e0e0439887c1154123363e08f3a9193030c19d88c91a8e05cc3c548c98676020405e80c48e43422400781bd255200d424084b50a6e0ef4187423f813e028c050840b0676005c11f80bd02e61c8401a878b08b6003c0de92a88e4300cc390800d08b607c4a7980268e434224916423f813e4b9420e87b51806124c25287bd0816028c05087bb0f02030c19d80171a8e0204062802508b642249dd81bd255200d411f89050d6e1cf211fd2e511de225436592070a563e1c1878885272e08fc40b8381034a0764390484b919229b453288d714d1027e061833b013e4504042922f02da166ca8680af09f2212a04fc40b083a1ef415c87bb0f6a030c049833b002e027c86780af02b605e405e82e315722f8c494896711932ae44948943119a233c4648a7d0fda4242464c5ab207e11c45458a8122de33e437642b9803a006a04fc41d0f7a1ed498287bb0816030c049833b002e00c4017809f02a605b40aa8d4700ba02040628025119211c42498499091a11044ca82b90cee23bca2c93a10b5616ca15cca21134a0ae45b8867e934b2ae431b811f127e15fa4cac153018a4c8427f880b077e109c6f2821326660b44510893f10f923260a980c500ba1ef43dd87b5012623249dd845b096a14fc27a84f709d64c844ca83bf1175265655c89949193054c06281550f7a1ed43dd8093001a1cec39e8ab9119212d48c684f526422656494889d12cf297c81f8a60913b24fc44e857e92872a2481f8a7a91931cec55c800d0126300c5f5932112860e044644943837a0b84999493f8a961524538492995262a5c54788d7950231ea39ec53f096a2fac380473b837a0b841df9332883b102c061833b002e107401880a302da553c8a0873b001a461239dc0c3067610740b68d4701024504051840b002e553c01890c902a64eec39e93e10972071c1868441004e2ed429f84f509ee4c8445d873b0fa323a46d0441d8816030c19d801711ae351c3e8841d006a1204057800903e21094113441d81861f44205833b002e0af48bf8227037a1074050930891af102c061833b002e021403b8081017a20fc9dd873d097211f4057483f801a06f485c8bd7006a02bc24091828e7b4eec22d83bd004e0b0441f440b81860cec00b87a925ce24f4205803509061f4425d84b9010a01dc9dd851d08be56fc5ca80ae88171ea419d801725ce030c04f815302da003c6a3847f010212ec25c84f3018b0ef4623802681870cec00b85c50bfa17dc2f5840b0f524b9c0618031018a0e041df89290779030e00b833b08161ea449e873d018617ac2fb85fd0c0200d446b87a9127a00d424188cb015e002c1718be308de12dc29e890491af102c3d4801711ae249a49ec1e7057a089a494c093013e003c912847f25d215ac46440c58186102c3d484a30676005c97380c5062e20bc01a809f02a6003c912842708fe08043bd49278906247e29b84b691af030c20588cb0f520cec00b92e70bd617dc2fe845b09f2003c171805500a22f8c1888c030b8a0e0404986331191232e46593fc8e7b17ac2fb80c30bfa1714049833b003a1cf418b8381077e2322465c46919251cf630085f70bfa069c0e5873d07020efc00e88ed1195233e5438a93207e29e2466ca83151e40fc53a48cba6161f04995473d88161ea406184a30676005c97380c50bd620bc39e8201084e0fac27680ae8e7b48e401a809f001e4894847440b88160cec2fe85f7002e1cf239dc73b0d672acc5368a7d152e2a2c31c868d0d651cf600e885511c61cf2464c7c114fa2a5c81f8a8a8f832a044574721a75e22b488e8aa08817005c19d80c310aa17ac2fb85fd01261c84205831707020efc3e048558f6a553a3e0d45928b640ec8b8440b8676024c2e285fd018617dc2f587211196069c0e587c111920ef45f182e3015e054c657821308162152465c88725aa2f8c0d381cb11911c86062833b002e0b143dd917d22fe064c0e5883f077a1f042a08c590e411f060de81cb034e17ac2fb80c30bfa171404987c1001e233422d88cb119123360de87c1001e17ac061833b002e0efc5f18889015e054c657821308164ba2465c0170f76150420584b68f83072c0d385eb0bee030c2fe86010b8a024c19d801705c62f8c46487bb0a82102c3e048c98b665164a2d85490b5245c474984132b5e2aaa3e0c1bd039612dc226845b09f6003c1718be30f820b1443a8227053207c244eca810c722a2a42ac5eb260a06f40e381cb0c02030c06285f70b8a0cec00b83bd004e20fc09782c50c6e2af442a84b7089a235a42ac5eb0bfa151401880af10970b8c98e483fab3a20be019802f057a089c5c984268fa30cec00b8d47097612e40b984f30f170ef4966802688170cec00b840b0142120423e80a3001e1dbe5ec803488170cec00b840b044e45fc0c9841d83e200cc017878a881711c4049833b058a1074212831725f650f48e391411a8e069c3b785c50bfa222417182df1b0a003c220840b1b7e) (q (ReplayFast.packedGroup 6 0x124c3c580170bee17ac0fa89050532361c08f854110ea110c22087d909fa18ac3598a811155106600d85eb0bfa07d40198299052e102c46d430982be017404f833b083e349211fc09f0676349418b841b22fd057e19d801710aa027c00b833b02be056c06a8077003617dc2f585fd0b8a08fc2388309083251642d9945b0a92316c2bf441989260cec16287bb22fa047c8bf800d12c50c260af815b003617ac2fb85fd0b8a007420c82c50f760c2220cc929083222745364419925234e444e8486847f057c0ad801b0bee18042f585fd0b8a005c11f801d087e0c2416289290d66106469c8a6b188629ea21fc7bb125210645358a7b2486310a20cc89d14be4b7c5304309887e07d211fc5eb0bee17f430085c506760c240ec823f058a45f211fd4590b66516c2a4857f0dbe3b920afc01b0bd617dc2fe86010b8a0cec00b815f08e2215411f82c522fa07644768309861229ec53b8cd114e90c261848a6b156630cc54a4309861229946688a6686131524184857f1eee1e14a0243098afe3ddc5ce9404847f106400e94590b66516c2a4857f1dca1934997415f89260c240af8033003617ac2fb85fd0c02171419d801710aa08fa249c09f067602040b98d2486130cec00b8855002e00bc00d85eb0bee17f430085c5047f08fc0fa823f053e0b1420c8abd003a51642d9945b0a92171c2c0844d0afe12dc932864d0a5a47f442e41f58676005c184822682bf006c2f585f70bfa18042e2833b002e07d403b803510aa1e2c15e815f047f1eec15c841882bf089c8bc815f0a8221d427d84b682bf1064302801d2742057c2d941f5803618040fa823f057200d421fc09f002e0cec06a82bd105e0c348bf423f803617ac2fb85fd0b8a08fc3da87bb083108fe00b833b047e006c2f585f70bfa171408f954f0831047e19d80172bf2047c01341f5802e0cec11f801b0bd617dc2fe85c5019a21543c581f508321eec08f4419925210fc44e8dc883eb17f42f5840b0bee180400b82b9023e189400790a308b641b4315411f802e150425b808d88b6003a00dc09f0676005c06d8be511921bf402e808500ee056c0b6811f0036106411f84a503ea14ac249801d011a0ae4275452b8832027c37e816d002e0cec3d4893d0069124e24984eba19212e4ae684f32bf2009a0fac09f002e0cec06d807700361bf40b68419047e129408f815b010a01744648be5001e11fc221844109d607d4249c7bd092507d604f86fd002e0cec06d807717ca2324042811f003610640b6823f094a003c23f8443088213ac0ad805d21924f84aa781c7004e15043e881f489d7007404682b90c56463c86444a5a61216ea20cc01b013e4a1c275801b023e005c19d809f01b601dc042805d11922f9420c801d011a0ae455c84a50a560b040138537099612f422684f908d218ac59d94588a5713ac04f801717ca0cec06d8085003a023415c80771192089c8bf8193001e072c0e390a308f656fc974802689d7232400b87a9090612ec29b8027084b071c160917e883300cc04f86fd02da0cec00b84eb0f7a106421287672b3913ae08f809f0dfa056c00b833b01b601dc042805d17ca124c252954f03e9129619d8017058a14f4113917f0976064c23d800e83eb2ae40fa449395721ed43dd81f5909624a40fa843f113a297c53085a525bd07d655c889d14d5006e08f809f0dfa056c00b833b01b6021402e8be50d16006c6dd85250a361ed43dd87a90f7a0ae425a844d03ea1b2c55c8929087f22743738a8114d907d69d0945928b6174c2c0854b151a2a2c5428a831f162a1a00dc09f0dfa05b400b833b01b601dc5f2840b047e4c2400b833b013e1bf40b6823f17ca036c03b88c9003607d211fc1bd255200d20fac0170676027c61f80da8037102c0068567108e4c1c2df889511221b5400d93e125d248aa08fc09f0dfa05b400b833b01b601dc04288c917ca0efc39d800f023e10fc0fa8027038e0b048bf87a90f7a08fc15c88e30da910fe23e847b08171b4400e86d6823f005c19d809f01b601dc04288c90e76003c5f2811f08fe107447c840a883b007404692050036071c9f0440b813e005c19d80db00ee0214464873b001e11f42388be511c623d46df8ab90816069c0e5927f0ee628ba205c0170676027c06d8077010a232439d800f08fa2f9437e816d08f600d415e83bf11ea2ae44718dbf08e245fc99987b505a249fc510893f1bad047e00b833b013e036c03b808511921cec00783bf17ca16ec0fa8027038e53cc7c382c122fe1ea40f88291023e1eec138801703e200ccaba8c5700ba45fc3de8ab9144224fc2c041f588b612e425a87bb0a6e030eaba84f51175027e19d80170186102c20e87bd0572027c97280a1014623240fa83bf0e76003c23e8567087e340c903830f10fe071c013845b09d612d221fc0c3081610743de82b9013e4b9446481f501421cec007847d11c6028c00b823f11f61b5211fc0330a3607c425a94f3269d07d611f80c3119210743de840b013e1ed497280a301420ae43dd87810676005c6f2880b087e42240078721037a1134252849318064aa401a81f511de4ccc1c088cc83eb37949d086830a561adc0fa8a811e7510fe06188c9013e102c20e87bd0572005c006847d0ace10fc27584b508b60ef401381c729e64cb40f848c9867602043e0c1731a8d) (ReplayFast.packedGroup 6 0x3cc42af85990b2a01fc17f845d1765171e38e85c68d3317d40eb46839ca629722e3c43917dd075e472814b91e2171c47e81810946052c37a8a310d06075c455468391fe287c3cf95cb139e23f437a8165144202242ea86e6829723fc0c1814b0237046c25145c78b8e4dec4e745c78b8e060c47888fd0dea23fc6df84a3143e059405893270dcd171e47e88ff118d169673f801d09d914de50f90c5146114ae1be8377029e405a287c3cf06ee1292276c50f127e297a252cd1914390dd66d88a3083af365c55b4181911e06040e28e5b03ae218425541d788e223f40c081c51cb61ff43cf90b906720c6438b8b2d05c2223c5fa88ff11ca2184116819b03f61a6438b888f24b628cc51384a503ae03b46df8c5506e9129699384ed143e28c476b89ce83030604447879f0949143e49f8cf2894b117c23f8c93094913ae4eb8a7318a22932254ca5b0c86292a252c7170949060638b879f2b4e12a43cf8717111e003c1719595030212965f684aa830323f44788717111e003c6bd82e3111615b433f84a511ca016402788ff09d64dec0c0812f076636fc6cc44eb8e2e223c0078d7b05c6222c2b684a500b2013caca802f03d613aa276ca39225228da275c8fd111e54dc99388f10dea19fc4728dbf0e2e1e7c3bb88611cb61d2c24884a31e620c1c097815b0dcd1326ad384a9901a2e9c01344a58f3e1c5c447800f17a61294254850e8297287c0a58a3086eb0ecc1ba44a98e2e0b8caca802f03d512963cf8717111e2d12251c8fd144d12763dc8b5089272adc8fe88c0884b45ec5df82f684c33e948c38378814b366c345949f0c6e0984044ce31144d014e2ef889111ba23cc3de88a52b860294029846b0f7a429466e88b52941014e2ef88910f7a2d44ae1855d00a6166c95780090016013461d40538f7a570c44885df16a2237447988f511e21174233805316722e2c24080890daa0fd40a8955b083b495c57f83788113177c2ae8e4f0839014e2ef88910f7a2d44ae180531dfe19a4130815523f1014e3de95c31122177c5a888f10926014c33e8cc722b241f433e954280a7119c22e802700a63e0c46e88f50bbe157400780890b3222e421f8a3306ca1092029c8910aba00240298c3a884b109450f449391ba23cc47a85df0aba1a2c0aa91f9014e1b542cc803311720fdc6558d9888f7289c50189cf143e37dc50e44418c6e429221fc2e523d910964608c910891107ea308026883b3bfc3348b90814b42345a48c9f0092029477f86d51b7614a4106928c8833069c17e44158c7e5622184c993000a115a182c6b7250d08fe16a871510f9084e7dc808511723ebc233859e840311040eccc6909a1057e4a0899f0a9239a42d38cbf000611e208fd573082d03365378e7f0b01031623f845f096d027e0138b67174d023600b833b127a006c16292f322fe079401a816d011a027c010826d04be09acaab919f02a60fac47c89030bee17ac06a808f00161a241e793b3146636fc462409f802e006c162833b25e645fc0f2808d004e075404f896308fe117c25b886d0d8d027e19d80750dc5023601180250a820754234880d296212da00dc33b002e027c24980c50f5224f4973815f004e006c16292f322fe023401a816d01aa01dc08f847f12c502362a08927107613ec43a401b803617dc30081d9018a1ea42fe808d00ee232c11f81a7019a0e0498593b12655033619d808d00ee13b2046c49302be009c062833b002e1ea4973808d2106124c0af8027018a0cec00b87a925ce24f404f800f087e1b4c00d80cd00ba124c0af8027002e03143d484b70a5a17dc2fe8c930c4a076419d893d0c021c7421f8c851102360c3bd881704260c34100842707d62412109c01b0bee07642fe80c50f5217ac8bf829f272e216c4d341d98926057c01380c50676005c3d492e7127a0c2420c8077001e11fc22d84b682bf03143d48424818b124c00d85eb0bee17f4300809f0676005c0af88f903b21ed4254849d04261e2c0138077019a53cc39d926d0189084e1df833b04262f8ca1e82e3001e0fe427793b884270ae41df833b019a084c15e8427052e0fa4182821e842701dc39d80cd05720cec0f8821311c61b3c20e8bb7043e040c20a8158883b0ae447183059b7e069c182877314510c167098ab4842701dc39d800f019a00941df833b006a040426483f92976084c182842687f3221c444844a860b0efc4718b3107f107660af8493003617ac2fb86010676005c0ec82c1057a009c20c80770e76003c184845b18b212dc221830511c64ce2182c30527c110661df809f0676005c5f18d25287a0b8c0b6847a83b3057c47c83bf0926006c2f585f70bfa18042e2809f0676005c113917f03b2069c0e581c7037a009c20f8be31a4a37340fa888711120b8c0b68419001e361c9748471083a36fc55e8e0f188a49fa20fd17f037a0cec00b822702be0efc00d80cd105e07c2184c3bf09ea13dc45d415f8676057c02e841f05c60c24188441f813e0cec0af805d1a4a056c00b8855003617dc30085eb0bfa171420f87bb057224a42518a6d14fa2a2c31c8bcc89472a043738c091bd9121e3f68d1a883f027c19d815f00ba34940b684930f16005c11f81bd083e089c15e847b801e10fe22d803508f6247a20fc00f003618042fe809f0676057c02e8d2502da128c11f82010832))) (q (q (ReplayFast.packedGroup 6 0x9043b58dbf1bea0a7258bc1a7006a27cc6df8a2f1b2a28a45588b138f1e3232585c32f1616107c27d84f109fa2c6458983bf162e0c3a589cb0b083e13ec27e8b1919260cbc58981e5037a202c591c7a3058a088258cc07f0ac61672589cb0b083e13ec2788b12962f06f4589c00f0e3a1584642441f865e36cc1de841e96170b84171800f08ba2c2c3d48c931016220c17182e1110e003c23f88610ee92c2e3d4888305c60b84443800f11120cbc47c845d19262c4c407826d16152c4e4448887161f13c46424b0b901e0b0411081e708fe32143ba8c69109a0074269417d80624e1421388fb02f92c1e455923714f92c1669382229607120c6d14b0189c232ea538c01d14e12bf64608ab495df1b2c366848505d200d2576ca650f1e29a2573c087004d2b962f78ac295b729543c689ec919f17f400b88ce954f17cc45848a3a466543244fc4f9025a1a1241fc47d107d175652e801d149d15be19a80170f6a072caf190b92916421c5f4444591820a1c46244438b9a1b9a207c7b510090fb6519819fa0d6288a07bc7b1119a11ac85784bd0df22d8c2cf8885197103a65168a290f0628aa03bccdd0b1249aa02cc3b505be23cc47a88dd11e203a400480590eaa0fb422280770ac601fc221831120ce42bc45088a3004a166c9b480f7033e00cc1fb407787da1364074800911e601dc2b793d90ba90fb626c80e9001223cc1f685d509b20fb44798077076a0b7c207801901d203c40258b670622261445088a30d0213d427c84bc8bab0b7c1da837d1662008444f405989b203a446e88f511e601dc16f8059112215a44458aa707da1c5c52a89dd1556299c5488a8502ca175431c86910dcd2a9e02c82df01d2136400488f300ee0ed4221856f27b201ec1be8b31113f00941318681130915be26c80e9001223cc16f83b520ce009401086810b2d110e22280e90ad2224426c88dd11ea23cc16f83b518ea177c02983f51bfa0fdc1be803300a2436a02cc4d901d223c446e88f511e601dc16f83b500b229e45268a7f0ade29d4221807f06220cdc3b3d24b13e1110e5388a731b7e110a2b7c07711ea136453888f314e623746df83ed08874c9c52f863909d501662b7805907db03a416f83b50ac601fc63a8311039a228c66e859880b30ed416f807701d215bc00480592b4a0c3a02cc8dd01d213642b78a330016227c5158443079e0fb402c8b708adf237426c8445079e110c51944d981d223740698ae5160e435c7278d3c888b03a400482df076a2dc4025934520cd110e5b98a2481d323c403b82df076a03a44c2844508861364188850399ce022a26cc443088a060c074898511e20b7c1da833709b2339c77c44d99bfa339c51d444385be0ed426c83111146110a26cc0e9130a20241da82df088a060c3ec88f111ba23d403b93d906fa0a4c63c8b3104560f3c006916d0336227c1fb8b1102a615bc59b84d928322ac440c919689b35064555444380ee0ed416f840f003203a44c283112056228444f81c50e921cfc007888b088612e2222c0e9130a0ed42228b67100e021c281902b11461d242cf4445888a03a44c288f10bea203c03b84fb09ee13643b38019154e228425e4acd8bea1362222c0e9130a23c446e88f511e601dc16f83b5004a00841318c870a06430c1be8a3b00322284451889f01f63e0c2af84d907ee222c0199225033e56e45c540e991e2237447a88f300ee0b7c1da88b515ca41a40748cdd0cfa321c33d825f0472006418783150e42003c451889f0b122b344458031088a549a074c0e9032a097c0078ae702562b6c18887191142227c877874a95cf003c04580270622419c27c88a129112b9633480d295b70084095906680ef0b7c1da8339062201dc187909d0306020451d819504be23d446e8d2d159b0b7c080829307ee31e251dc2df076a28ea55fc37d157b0a4c55dc1951a452a9e16f83b5061e0c446588dfd010e28ee93390c28ecf0b7c1da83370ece5184188807f010e3e84080802f029e08f48614a0d8bbe12143d28c9f13c336ecae649b38fb629924d7c793299d269e3f5839f1159269632a89958fd222aa4b3c2f905ea045412c8ffc928717bc7d6493f912624a63ce87170ef5249e18f8ea8923f097411148d79cfa3bda467c5430f7612ea12dc7b72b02223c12d48cd851a271a465c08302ea035a458c6730b3121ce2f786731585154e2a98e9e84b717e400b914f068222044588031005e4324439917d04b608a2464c5e3090a16ea463c6711a2910f644b8485230656fc21e8d830ef62b7414c8f4a907f17ac00b83350146028441f800e913b29bc3268ab68b6f225c2db81551d4d21b668f8ea702aa4c1a035c06b0afd0b26164842690ab12146328eb70a3a4ffa425c88f0e2e382c423d1f30ef520b600c84bc8f3f2e0c22780a3164d1dce441887f065e485a39dc8831102021c84a472189f20c54a0385930d011b8e92685988987130c41687cc8dbf1584232859d213e1d4211fc79321c901c619794e2807b152c81488ab0afa096408a84e71822247400f8947132e00f403882ef1d3e08fa01ec003007a440a11fce83047e244236bc6970d1a1b4e51986d1803a2892359ca2b1466208468646998be226fa0ebc18103ae28a2251cab70d222a2a0ebc1d718110bfe6d78ab683af23c451884a30c7a289431b81d70d32) (ReplayFast.packedGroup 6 0x23fc07e886f168e007406988fd26fe35825a3c86f003a034c07e8bed14662d1c5188bf11d0e2fbc5f3806d1ce60c742124b47968e277a5f8ca4b14de28dc7458c90968f27945a389d11922274a5f7ca072372286c6488a0497db0cf4480801d16c2434a2b6c56d001600c4ac74be7894a230a437c091159a17ec07e886e97c330245144bdf9b2a288c34b8a2685c7221c17082e297b716f47df80d681fb23c407e801d01a623d45ecc4a5146632745164acd911e42d226ccb7d14450f262448d8282ff04a4135830d079103f607e8acd1b6e393207ec8f1145a17d4479866911ea13642af88f10b2a3bfc97880f501f6018c0bf8bd901fa3474ae444ad895a037207ec4d911e619a42af859525e203f407d8eff00c623d407a817f17b22f6c7a68eff09b219a42af859525e2018c05f80c111e603ec47a80f502fe433c02989e897b728443c889e700a602bc68e4bd988da2d9c92c4bd786fa0a4c11e4b6fa8ae296a5b2ca8f0fb62a4a4c6c567001a002c44885e908fa16e42df815516c91ece3d9898d11ea23c4a658bd08f67014c4c687b32b8623cc5eb8b6f14412f5e4798a2696df014c478809100b223745b78a8d0112384c5464b6f80a618e45b74bd191ba28ca5e7c1e523d1263638b84851c16263494c849e85c70b8c9538846979b296c52594c114a12f267018a22977f27d45be89f080b7016c007447b88f628ca0d0c12120ee0de40d0823c893f17a43d28485093e14a457e4981912217a43d284851216234445285bb235e028c1a147919ca2280a1e9c44d0f210f46286823312e6260401686a700c90e1e3d695a2870b0f441e98385070d211e42387749773282c6e58697003a286a5abc19d16ad27860408ecc8e432784ae685b90b7600c490846bf8bd21ec4632848503f61474ae6446388c61d4235ec3c716cd1a0638d81ce86431c5c645415d8e4222ea05cc01d11c21a0203dc07b001d02de35e86be80bf0c8405c80b702ba017a35fc6bf00692ece9cf8594975b14940aa803492c71d042ce4765801a00244b187650e990e5e5e082f920ae0bf416b83971f892ea694c840c974f1e0c41194d510ad2e7644885e9253216f2228c91508a22bd25ccc2df06f92e466f585a6971b166427c859a96df152ca9843f786fa0ddc0a783f696db20848354b57991e3d4203ec07d001d20de34e95fa8927124c55443db906e0f6c4614b558e1e38b22b1c5630ac2003c4428b4d88d60a0248fc1bb123e51aa0a3c147025d2cf623f8b3788ba12ca597c71d09121adea1386b715fb4c1c2db94268ad31e6c2b449a39ede4a3a39ec1470e0115a602485c501164ada237c74d0e9607345b640a9810e19d42cc408b8ac6158400781c51da101262e285cb1346225c2178049110a22242b38569001e02a43cd81c522da4a840fd8be90e9a0d2c00c846911f64f5425d808b10c652ba054c5c50b96268c2178049145e15a42b38897166e02a42dd83050d161aeca3f881715f902a62e285cb134610bc0248a2f112e22142b38569001e2cbc3d08b45166e1ea400c878101522cf40c980a7136e051c1a5873d11f611bc25a852d272e215c5a385d71a6d2d1e40d89e4967b01242e285cb1346225c44285670ad2003c59787a1166e419459e80a6968b277c2eb8a68967b00c45e44b378b8a268c2e58897009222142b38569001e2cbc3d480190f421e042178a2f0d72232459b9065102e46bc0a3873d11c211bc9cb84b50a5a2d1442b89de966f1d94053815382a6236a597d1830ef6079400c46f98df222ea024c42f0b96225c4d185c50b7e509c0aa86af0d7201240534afd95fa175c4608a6e95fb23044f2442f885e5102028c7ed21bd012602887a90b96225c2e289a30b7e509c0aa800b00922cbc171800915fa225c2df8019284e05540058049165e0b8c0048b19062a0744012846f096a146c379854495fb225ca1385bf02aa2c6434583811fea0d2c1df8d9527622ada028c5c51346172c44b94270b7e05540058049165e01441718b190d16460c00c8afd042a0814188928d0a5246bc01a8bd50daa0a541bf8a2f166e0ef42528b4516792bf600589a30b96225c2e294270b7e055458c918300320124597805105c61a2c6029471041a4a3440b8529235e00d45ea829506fe129459e8afd168b175c5104b3d918a279259bc53f28f6356a597cb190f422c9c58b91830ef20064106820525a92c6638b879b162f347c753476b8f3a1daa4dbc88920f5268e24285ca8ee72164516450383ca06921f2c3e506ed05f600d817c89db225c5dc417d8f5222d447d88f911ea0efc585832f02fa220444188971b9a1dcc187805d27b209b4276954d0c6513b62e584ed144215fc27bca2503d318e4513417d91f2238c1df8b0b065e05f40f48d7f09ee221c1719089254e4ffc0188d1f134513de1df832f1afe23e44718be311161c749dd9349177107a61978885111215a490b850317c505f60be88f9077e2c2c19781e909ee1dae38b921689ef554464941e999ce26dc407417d89f613c43b5817d110e22248e0908882fb1dac0f484f709f6008c47d8b0b11ea180c47183bf065e2f8c18793d91f4205f410884bc8ed72c2c47a880709ee13c427d8025004623ec30188e3116a23e41df832f0fb212f4259847f21122f8c18793d9011606f41028211009e2c5c7d0888b0c66)) (q (ReplayFast.packedGroup 6 0x19f466e8b67039a1cec18a8887211211943a8473b99ba073433e8b670b26258a0aec2df0e76337433488b5039a057418a89638ea2329c0cc473b85be192c4c28b67100e021c39d93df12c6222a0cec4850e2e225c3cd877b108e06745884d37912e2e0c2f580a31632509a697c74f0ea61c6c38c880d10020eb40758bd69a5b44b48b28b2e9a5740345574d27943e27a451591b306dd348e324892e904b2094aac4d1d8c86288268cc29b283d2d8603689dc888323fc514870704b636c45b08d1d1a3200641a181d70f6e17d4220872f1156113431b8fb30b29110639788ab089a110268ccd191a3b1edc47285f5165228cc4528a2b112234725e2c82b08452d865148bc516c227a43c38b2914552d865e288e516522d845198a2b1a3b288c47e953a978b096c5148bc51a330cdc5018a1f1a2f36c456f4bc5868627a43c381d71455096e6d88a2911fe287c5e28d1711fe1edc895955d1456096c3c389e8978b23fc50f8d17178a220c56f911b1405345e19c8adf14052cde2a886a3012e16a201ec643007920fe44a8dbd01e2082c01a46d7866a1b5a3b7c3d91a891d7623e8481002e171441f80db01ba30fc0b7876e86ab11f459b42858eba0a143ac413387b256d2088c68d0c7a22bc12c85cd0aa216a4088844310fa1844099804318220d5495a4d158fd62de45a08f8d187134263248d4899ff2c9c5c987788b7f225c67c85be964706f459140a1912e33e498385b90146028458b4cf9912e2214569929899ef2c9c43a4cf38d564432675c6e50dce138c57b4ba5807e3c4a41acba5106a40620b5d03902d5338635383d91189335e3538b7899ab1c1443e8b7f05da22b2669c3992051331e3958fd4998b3f8c2be8e831f8d330644785e9090a24043908019067a404a65cc7170f3217d42b191ee996b064c0e74b758d522dd2340c4850aca1abca13449d88d655d42a288050ea6009434041998e32003a052c5df1122066424e88ff11fa0292659c5f9114931a63488d9a8c3b06b46348f908a2b145413d8936887b17a44488b5d003231943d2848509721c8421e86f30aba1872658c4591a5614d2325c64b1b51232635d80a3119132be32b806a9957195486e93e6995344244d28c1119d2328e75a88c29933401ca7d89748fe31fc41ca81b51f2e2baa646c3d919c1322e4148c8787ae230a63ac69d16f131b634e90390dcd00f601e902698d70b5c03382f898d321dc43d8e4488a33a54398872f035a1142633ca290f1e28b262dc71d0e3e4eea62cc5dd23dd315e6ea87150f9d312e5858f9e989317cc2cc807f00f131166c9860711552e9e3828ba684b723f412d4c4385d654e2459c64d1165171e00685c698671e3ca8844c38e1a130a0d1c5670345303e69d92528f071e0cab54b2fa532512a56cc2e1181d26062af89809147159c597456b8abe228a081c56b15b103c62ae91d880ff1584756400f80fe003a075c0f1001d023e075800e80eb01d4007407980f2003a026c04d001d013e027800e8097012c007405580aa003a01bc037001d002e005808e8203002c08040098012040a616c0090201029e00480a6815f00240574c2b8c8627ba60cc6392abd19d6041867508d6167a251c05d0b01124e2518492891b003424640aba1a202aa607c1c5034930163508a2297f32d3c5154bf3a606299a5f8c89d15311096212901290d30074434801d271d20de87c869b1e9220da5f7c0930df903ce079800e97db42e403d831097cf15242e485a6976715242e48b76968f22ec3a9841987021062582c45f267528ee0bc9104860b178c182425f82563374334807f04be28ea543c87b10df174c2bf4045890a17ac02294268ae721dc45585730e5d104e2d086db0d1a21bc20940b38b9a11140594111822204642214981810619ac2cc486f803a2a1a434d3571215127e3d28b83093e028605092248ee31e945ca88e711ba2602218c157164109d6029843081c7263c4cb8965126e244400f82750d26156407146d7810a3f3234cca9110562a622b6c1630dd510c62ef8891114a109619e890a81f3034c2fa80f886d3221c65a9224853b2c9c3bc420d944e082636b8a2281f3034c43780fd003a2b34809833d01f20824106890b0d3246d432f8d3e841b20f441d8368841303e43d380fd003a404c19e82091216219c14e820d0ee212ea14ec7a701a603e444780fd003a404c19e82091216219c59e8869164e21bc566877b053a157c445856d001e4abc24a9282853b1e9c06980f901fa0074809833d1216219c59e8b2714622b342af815702a20a7431b949f0c2e494a14ec55f1dd9082607c80d3159a21bc2af8699236a197c031944f0c6503e60699013067a03f456687a7111e157c00e829d084a00d41b487770eea0794104847f001e03e4218865f0d6a2eca218c00f003a03f4518890b0862123c43a87d91f6a564c6a690e704e510c6007855f0b360134445442589061de410684bb0a7614f44854369968e00d214ec0d30f4e404c19e8319159a21bc2af80fd003a00cc0f382e9251a47ac4439225086228c44858d87057e0da41f98425053a125458244318abe1a648da865f00c610c2212c59b00ba018c1308e87084a280a5a3d2250e3e221c00e9013067a03e42b6868b02ae45cc6cc486f8bf20d0480940d38122034c1a08ca2893f127c5ca40d3968e) (ReplayFast.packedGroup 6 0xc72039c3fb071e22bc77980e70ca601ca073cfd9071e22bc274803f04ae0b4c48e89530aea01840f980018862182c000818906b60d841ee80e68c1700fc7ec8257071e22bc2748ec08aeb240c77943238e5226fa0c6c38d05a600fc1c788af1fb213a40c6887d04ae1b6c17b857508623b0a09dc03f1fb2095c1c788af09d20b4c7b8832326c60bdc1c689450aea04ea218c03f1fb2095c1c788af09d210c469142fb882e1d4a09dc60b1d8500fe169838f05f632f47ec88af09d2045c01f87b9123a254c4a386f5064a21f43e4835b06c204ec01d87ab01cd25167ec82d310fa3dc4abd47b98fd63f62039ca271206287a01fce1105a60e3c17d88af1fb232f412687eb007e15d42a381170c6e13a402e891d128e01cc1928e5d14d51eae814807288630e3c45786491fb213a41698431031a21f22f2c5e51de51bd61268a2e8bcb23ac2f245ff8c8629922f2c6d1071e2d2c51344318c1638dc0c4944c849b0bfc708418d84ae4a5c0c6411b8862046c1c7824d151a40a4537424d8862229c473824c85ff0bfc218c01d023628ca18dcd1f08610bfe1c7811b06360bfc47388a718fa17d437a42ff914e2a3417f85f10bca17fc537864318150c6e08d838f114e0b4c18d87ab114a0c647ec88af166a0bdc3ec8637034e01743a688850e2e166404886f50fba239c47e8ab08f570e3c3d58bbd1459196619e8d64863745dc08dc65912021ee408d838f06351ee647e8659944e1ee432c811b071e229c1698d4b1fb222bc3ec84e90c6e38443918945034e095c665893312c201840f988ff037235ac0c48f0925e12516708838f0cb232f418c88cc8f730e3c9d888a7117a2b5c32cc7b91d421ee432c8a63071e23fc75f47b99202196608d88a705d60d345e6838f11fa0c6e5de8a56849b1bd463e411b95be046c3918db082370c6c60383d515be1f64453811b166a069c6d88e5b049a15c40488b4117e5093656f82d307aa093460384e926c6043408d8933166a500c3e48961031206e40f9801f13760c7660383d526c6043456f84e905a6018443e86db0c16196208dd1a7180e2b7c3ec831b02360c7418c863705a60e3c1a687b9139e23f45108a29144e32cc2fc8ecb1102289439485988237229c2b8811a8637301c1ea9363021a2b7c274940305a609341c7831b007624cc4978961128a28b45708d27197a0c746e680729a4f06240dc82eb069a07cc870949686370bdc17d831b031228b44998ae11a4d1ca602e82fb034e36dc3a9418d8e5206326e6c5751d89365e6cb8c068b071924457413d827a160a5c5d2331e0e3e947c18b8a9b971174896859a9b9307247584dbb8f1a2802167d2330cd60b3a6d7c485108d36166c2874a950f0bbc543468f8f460ae2297c52f0d1e1b926d4c88921fe4a6220ac415012a559a69ec5f71a79369e04984ec9b4b327c5a48155014d21a631485dd25963c0c2cd8d7d0032003c013847d10d136764f9840b0c5536663a594671021365e31b859e9b1b1e6c15c4d858e3230fa6c0c08716cd35d623c8e1908ad30663498c189ad31c2c619c2d910f92076297881d1865349e4b081b8885b1c1c499892f12e6246421690c10faa207c1194d15923a24bc4a98919085a04f217fc2ff115e2ada604c0790b3521563f48d1484d709ac09480268927302458d43339466350c249808926f610f41998a3310aa301660288c090ab2a04519449381123682199c90101120ccc3d2809111ea1bd4a2d93971156124a199c33316a6434a311cb6d155102265e886230112240437a8d7481131ec40448623066642e46b48a330122240442584711446289c8dd8a208113188c04481831e9e2872044c623120228cc6a180891181188e5198d4315022f4469380191b02188c44887b10e2e21526c0ca33268230166028a249af714fc23484bc9a4f10945e8c8f317a12a2e6a1936694c34ddc844486989ea12d20e1c1c3004d1a8e04286a28a5740a4510419b8ef6066c423429786ee14ac1fb82970eed188e5168d2714611806019802f0db11096212857110d21804212857110d228cc3118a61144a2a0650f818319222872530c57126ae24040488a81282918063008a8b0122060c447937b229e3ce2212ca31084a2984510860101ee28b44808a1f21c2280a530cad714c5109651686db15ae10945368d3514c135d6a0a8a3090d328b48718a30884b180444d809103064dec21288689ae71a4458a4d718c4623025e8ca2701fa289451986231a192b5e1468ad72b62242a071c0e31f290cde19b8d6495af23344858333067a006424e4097812e025456b462397a2239c3114bd18c4600745e88a271d9e35c23bac88f0eea45526b8ca2d181a2f4237fc033005e102c37f4bd19462350c5e847758bea4adc235862903262fa20f6c8870e3e1c7400781ec8c47350c519448b910a4a643ba87770916188a6b6c71d0e3e003a6b5ca4f0c7a296a6b0c8191555357e5548819155d35268fe8aa89a8b28b463b8a2a9a7f00cc0f1939a9a7b0cc46ba46df99c224dc75a8f6684c3018c13046a3862607347bd859b06221194844431386261b7c18b45d58d1a1a5c2ea469f8d3e1a8c49d449d88d61ec42fa84bd0972146424e4d398d423652588c1a71d8d127e3d28b95110a127a4b1caff1a251b7e44386df21111cee66e83c50e75066638d81988e77)))) (q (q (ReplayFast.packedGroup 6 0x19ec7ba4ccb8f5a3ac2656c083025d314e0aa8bfc97f317743714bbb966e0cac0b29079080e0e142044b6d8f122db441090f111812db65d78789161e2d3c0a08ad51042364c8cb88ad1156046412584db15e92c3e4108f4710b12b5e2b18e5c956b1ffc3a9422183760b041104a89837a06324f9c9db0ba229d24d8c883110e11fc6d14989956a2a8c9808aaa920b17dc2cf43cd801a00bc2af9233047a27cc2ce8fd1099a495c094925f0799235e8b48c0e91371fac3f48c1091232a5453d933d0d1a0074544488f9b8228ba446cad701111e7e13690b68bab29442ea8a4c851b0a3451888f1145a22446fc888d146603f43cf487188ce13fa3cfca2316da2892146c79f051a21c451684410f3d21c63cf88a71bf222345198851051a517240acb6d14591e7e6fc8891111a28cc4478091144a1dfe51186a116f11dce7b78ae717751d8e7b78f428d031c7438f91c88b8342fc9dd456b865e1a3a258c78d154912b661f8bab01b1129e2f5879f090a26c484c9306859300cc9c282c8894312c453c4421888a338c46b43bb93e21e5453c430399e62f0a15cc55f1449057e2a5863910dd01562e98a20808b0154022833102be3edc1dd8a25057223e444d8a27094e28842e98a31028630a43ec831100ba16142268db12172361215cc01d113628b4482833117c60c3c04081a706060ae21ddc0451f6e28842a58055144e18e42e98045066202c401e857f146201745f1430396ce108215cd1391451057e02a8a2707020efc1dd8a3102be15ac5a58a2482bf0efc51880550702050c4574055808a05e42fe805502be3edc46383bc82bf01546938903145a1e5402285fd11f628c44778a33066205e41fd8a2102be0c0c51284a1077a0ae451186a90d5612b451d852d1bfe24c449b898906d60f7c64e44ad8c6e4f4463d8ccb14510ae60bc85fd09420ef447d868105723682250c53f0cc21c02181c15f1442240c51688fb146223bc51986430d42288c0928055008a23ec5188c53057317f40bc8331061e0c440e681c5187e170494c871908b611f429f844b09de1c020afca21120628b447d8a3111de28cc058815f0572240c51685fd11de28cc34090f9145501564818a2d008a23ec51888ef146602c434580551442057c35782b9944a0a2e321941482bf28845119375086e43e45d9844519e6057a134c63718a501560bc92e5010a3edc69e83bb02aa1d8c94580af00a901166448a21211210a416f8a1d05a201141348a271dea174c691854b26ea28942f58d031e5600743458edd146509a6481817900360b7c50e80451a4e34dc1988a2d04d229843cd8a290fda23bc519828b102e0ae43b9829f195a109a15cc7ed1fdd0a2e516801b14c21e6c51487ed211211fc17088831112221c198877f03d64b141458427077a1c1c40d87cd08b612fc6424269914e09a44778da084d309a45169089110e226c22f874b057223bc5128f57146509a62fe8179114e4224444888700360cc413483bd07760c04181845b09e212b406f88ef08963684250874e84d328b4453908905be006c44d88ef146609a42568da11eae289468f93d1099a008c43844ada11222244438a610f36205422d8b0e84d30cc400d817911de17f4453908905c20b7c441888704d2109c1e79385258a2fe422f84391b421dfc5308d1909592fe65198a2d114e2fe46b1880a808b32245108a31008a23ec5134c89a11222242fb8c88808b349c518801b1a6e0b7c50e82d1111215c44718a331aaa29843cd87a114521c1c43e854b26ea01145124d559fd2422421482d114560f6c8af8941133e1c3443e85490a9e11dc6ab4d378f021e345308a2a9a4f006c4f44d238c9a15f43938f2b115622bc27382591cf532260428c889a3f117c4438d8d1b31332e0e6830e97db42245f64c7d8eca1dea605c4850f5233e456e40a18f5212142f580a098131e949ab8cc0980b1d3c3a988870e361c64406807b06292fce197868f0f5e072c1de87ff1aa92f3675881c919b92e560429141071e005c19a816f21121d8c06d4afd8e361c6460444b38f361c5c44b8485172a1dec2598be90326147494c8afc97732ee45074b89805e0fda59ac16d238a1bf2546c227045207949144a81841a4a92527ca81180926fe3f68a8e937719546e849b99e2a00524a2d2990f93121469b47b98bba11ac2b18d7c8f57221494c81930e991dd638f8c0888cb1cec2ce846d08ca3ebc97747298ac64ada37ac5631585182e162860a8d1f1ed40e5830f110e554a305c33b22f917963da92128aeb1ed43a6438f871e45740de8628886311c42d5438f810a45740e3928a871b1a447094361889a4f9a1aec79b0eea218470043238d7647e218ecf47055d06ae42c813f0355095e844841e831b0cbc5db413ba4663672086c10d0c92191c499410d915e22ac1ce87f71265039e2f78881171101ce0138f6f170d00fe4068801284100062f28a3300e607cc01f9041000101ce073838f00e622bc17595691b86018409d818c807f039c1c7824d00e622bc7ec87d91de20b4c1a681f30002194c086838d0c920d74192831f149e274c52b8a4b14a21a3c2f98c21064650da000cfd9071e22bc274803f04ae0b4c48e89530001039e12680731fb20e3c45784e9007e095c1698a5907aa500c9b18189021a247460889b90f9221f471c860b03e6) (q (ReplayFast.packedGroup 6 0x4d6201813508111c863f98b008c8352d496a44438d1a110a2fdc59d00ba2d1a2f6c7ad08d617bc2a1850b097a072400c451f96ce020c653450b8f5a11ac2f785431ede1bd441644d99552346c54843f5864a22b461a8d4f073e20cc418881b02ee3102145c081296a2cb2130c4c10c82183a126c78521d2408459940a59466046c02880a51442305c58a4181978e289a052c0511442046c5198a1f014a093450e81810c6e301a0c0c2eb114e16642ca845d15fe09841e784d9144d029608d82eb1466229c146890b014a263457f8181079e4d6c1fa828b235a0cce34588c4851700d436a85bd23f23e0c2cc859b113e0a4a0c0c55d04c216642cd8b8b09f21a140908b0882ef19444ca411b943e23f428f407f8be20a3432f91b50abe4bc403f91692855034e67086a5126d031e0058baa80a3229c2b880c711ce28cc2fd805111fa1dc40698a250a16350c52740d3818e23f41454051818e23f44538571018e239c2fd80d300a2287451981770236281c6a18c90823715c4028811a82ef24040634051818e15c40c188fd144a28b40288a2881a70a345ae8332818f060451680d311d2287c513864d115e289c069801d144a121c06980c70eee060442185ed0d160e2450e85e91a060a341c091f7145217a41468b5d2a6e159c3d880190e42120401a817723922e722f6ca270c9a17b463188d28bdb273c51380d3003a2894243890f108617b406988e90302031c146914f114e2f2a487c777051a54da469c0d311d2287a421c8d3144e210c9f648d391d2034a422c4871451210e3bb80d311d20b7c106801d144a152c513864d0ae20a34ad595370f624c9c2bf857d00ba1134422864d1085211600c90af2405210e2b893270dca13ac2968c1f1dc91dde06988e91c61127ea6b88aa83a7121c516418191ca034a063d5ab01a61e643bb8181018e15c424f9327003a28942a58a270c9a074c226857c83a7229c38b864d03a622aa3bbc0d3018e00745128a270ae2302224fc0d3093e185e3d385e9090a33e464b88d115dd127e06980c700320a343d285e9090a239439040c781a615c49bd87a511ca23a424f80a1018d127e06988e9051a5604513864d093e1c5c5f0449f944e034c3d288e526f6127c3268571051a229c3bb8843108a00d430b884708fe303ca4f461781a615c4513937b003a19346478617293d1dde00e890f0eee07ac8a99160893f034c00e8a270c9a15c414688d3093e56045ab915517c12d5e5ab92c4821311348b5403b807604240724e1d80da00f25a8c7d91a35034e51380d3146615c40488b509813152cac5484b94061dfe6038a1e81a71e940698a270ae256ac04487171c5a1c5c3d2828d090a07ec425877b10c21d92249cdb11a35052e51684871449034e0698e45029628cc70e88ff144e1934249414b8efe289c51985710296060c5a8cd7314491dfe06982eb1c3a289c4538c0911fe40d20a5c0d30ae2046e08d8a1c81a738742b880d3144e28cc51286911dde229c501890b1466289414687bd0ae2052c5a885e90efe28aa70eca27146615c4326828d1c3a546c47f8e451c8e3934512869118c6273a726c0910302280a723c8ff143d39161758e31944e574c50f468f8d1e324c23483bc9c5b43dc5114e25872637ea479c8f314613026604890a9c3733842228ad49c333ad46084d0f971e343a632cfcf0e6528365068c9f0de631925d1c33d13030a342fa8ba2919b2bf48f7488d930220346cb477192020a3447f865911190d3e2fa88cc82ef0b7c146871b038a4e540bb88da85230a441a746bf887a2d4c85786be818f031c3b8490f9bd2236c146890e8acf1c642b3889528c510ee38c843b0e950b8617090fe8827104c5494e1588d617d438b8810988b1f746224af180ce2bc2708c7dd1525383610c82fc9c17020c3e04b17993e225c24286c5162d05f61df817d117538265518c1d15611626653805d110a16243a884191175381e33d8cdd0cd2495c7ed843e9b2f11ac97f8a71910a2bf230cc71b0c31278644285988f830cec3e046d7802e0cd44f086d6829b29f453a8a790b66121c5384145890614f425d40dd828a053406e47ef87320bf47cb805d0e6611346cb40e39032364c8cb87ef01c62162702c22504ca089a701c78514e938061cd9127115937e631b93e69bef32346544825904a3e726fac82715a937c62ae85df214a35f43424811a8ce1d2c25e8bfb102137be4e191b69bdb0fe457f4deb85be3faa6f4c033005e102a06bc16f238a035a6f3c893108a45526ecd1650b3916de28a8c10889f113c64f8b490f4220ec2db4dd58d1618c46df45258a4a47ea28cc46b097212f428c90eb1f6647ba6abc5f906721a8a5b1c7db14a5084e2fa8c890425233623588cd16c61ec47d9859f0ac6355a5e6c7b50cfa2f326e8c7b51a4e1ee45e6cb6717993736314859c80ef01dc31440f18d9603c26e0c55d1e0136de170871f1115368e00785988d47021435192890c51367647a83428ecf29d43b38a4c8827104c53c4d8d8aba31626c2d32d29fd329e2cf859b19ba329c3144d6b810a0cd4917950c9acb1c746424313810a0cd40e58312956b11b455a4d57819e006210bc46b09fa13d410b8eb09aab008401482651659142604381990a12009a69ec88524e218a269bc1cb0f6a3ac2693c46b1e05348e0bf87509a3f) (ReplayFast.packedGroup 6 0x1e6c5f4808b196a33944e1855d0c5222240d38717100a1f643fe880d06ba2f749eb80f70b3e17142f785f7182e3bf40a480ed199e0df20a4ca45149228145238a3913a20fd451e40f791121f6431b8f6f213e048477e837d1156291a064d21b0b3d02de440856308d6358c3cd8be9011632d48aa8717100a161c05b846b101a218c041882c816f161c440856308d61e6c5f4808b138622240d38717100a02dc28f80f700c6223c0a4837f1d0e280c02e82f8816f161c2b1879b08d62fa404589c30abe22244408717100a1f6405b88110032033c77d814904e902de05b88e7019102de2b188810f36022c2c3855f0c5222240a480b70193161c440856308d6358c3cd8be9011632d48aa8ce50aba157c3148717100a2134a578d990c0245946bd80c9118d02de3cd846b17d2270c6b18cb50e2e20143ec8de7295e36648b28bfb097a032413a80b7118d09d65188181915a0e041bb89bc8293161c02e856308d6358c3cd8be9011632d48aa8ce5111e18a40d38717100a1f64590829b029212f400c851f0106186442683eb07de500452d8a19148e0e0c17e41498292053c68c805d102e223c4e187d90a5a2fec431854504d60df424b8e8707e623ec79c938f1f1249dc500818113d5084e197955483af1c6c5a641d3837e1e748e141819b72279a0a5c1550e79046e3148da281fb005c111898703ca00d403c80d681f331b473e8bc2814b31b421040958e2e312c189927a812317142fb85ef0bba01fe1068a2700fe0226516801d1792288c51280891a6a28c2044ca2d139e0144517801d144a40fc04a8b3725be22f44718a1f24f2059463986370c7e18ec66c86eb20f22eec2038409070222ec3ec83e1103e09fc8cb8c570fa501fe3748a2714460144517801d144a08345e480598c7a183c260863d1a361f1c0884053912608b2028c05114660164518805303a50146028807f146223c451688f3144e22f40c0808900ff014c0a580511456229c220945c80a7052c028805300fe02440528019051a1ec44e385f508d61dc428c84b90686157423e92d703323aba052c14b00a201fc029801911ce1ec42fa846b11ca14647378e9b09ea4292048c14b00fe014c00c88a711e623c424e85f508d61cec325859480b323c446e8bd080a30164028805300fe1e945a98343012223c40eb8a30812301fc02c80530f4a01445a9834301221afa02cc05100fe1e9447f8cc080a3014447e8901012101460288851014a03e402c957681f323a405240f79b3a2ca2052ca3300a221441068d7080a328b44788a3100a228841ae80a5145902464798051144217c44738a33145a01fc029801913d228345948a23068603dc514904f144a0f4c8da405980a601fc00c88a700a2288402c87991c290166453811a80a701fc4e7805300b2289c048820d1446173c07e8a2d11e223fc5188a1f00a2059451086e70c7a28941ae80f881fb03f451888dd14660164048818390a22f7a07ec85101fa014451088a700b2260419e811b83a6242a07ec051144232e4029409180a6024430b8a328123014c0488a2d11e228c40288a210bbe1ca4052c8f1146201442208a20812322f402c80530f4e214413a8a2100a228c404888f5143d024645e805900a61e9c42882751442014451887b300fe024421e8a028123016402987a710a209d417583fb1442016451380530f4e01fc4e785e9090a33e4a13868b08f6318c0c184f680b323cc0298051144223f451685f1159a280c4808a1f00b22b84514405980a623cc0288a210be21ca2029c28d00b2014c51388f311ce17c447e88a71b42196419b811b1405014e02c8ba3012218dc02c807f051a014c94a85f5069e280c07e8a3103a6029207eca23145623c446e8a3301fa205451240538db60164029834081231b6c109833901220d0602c855d0bbe28c403f828d13021ef494a8a03014a00740e98ac308d6085c6f8409180fe273c19c80908427084c19ccba300b1084e03f89cf00b2014c048ca230b9e1b6c1068c51143d016603f89cf144202440288a2511e6152c51384f700b2244c501405994420244512805111e6084c5138a3100b223746348a328427288402888f5146101fe1098a030672287c9ab828d0296084c5018339143e23fc474807f114223d44e38da0842701fc0a5828d15a2355c5128a2926f61edc1098a2d14623684473833f890e289a19cc07f1142052c4c0807f1142052c14689c70fa228c41ba8ade80ff052c2fc828d00fe22920c0c6b31449052e5108051146223745108051146223c45e8408981fa28c203fc33f143e0ce450180891462060400e807f1216052c2fc888c85ff203444f407f91fa28b45708a2905fe01fc50e4181811228c419f8a1f0672280c2618a2d15c228a40c088e70849060619c8a03067e287c0448a3103022892044c0fd01120ce450183410fa327a44788a291ca228b2044c5f9011211ac28f40898bf223742618341011220142358a70898723c451880511442289414688ff19660ce447e825b944e18f442541d391ce289c00e8a2503a628a2071cd930986131407141d391ca074a0a5ca29144e096c00e88e50295096e453805114421f4450f828d0bea28a465b833914062b8412d8a2c8fa323fc9ab87d091a7338c37288ab115e3b742719240913f17dc6cb48438982183a3bbc0031cf5))) (q (q (ReplayFast.packedGroup 6 0x241a394c05113f91c3e0288a948de7014452c46e980a22432301c0510c050d1e02883468daf014455646cf80a2242235fc05115651a3e0288a7a8cbb014455c465980a229aa30cc051142d185e02888988c23014454f460180a21efa2fcc76f088a24da2fac5510083010430845f18f76005c2fe90c88bd3014493d8a2e8bbf0144517456d9b6215b22e7c53f096d0dbe3ec8a5d15562adc500880306de2ac211bc3b1046e2e622e1c5f70a31169e02e808316ce22ec2c98afd266d161e8448d0308fa314c59c456fa9ea1d82294ca4b0c72294228ec5290a3a1c022b6cd1b115a283c1cc8a50835306a448a455f833211922aac31f1fad09c6161827089ef207cac34135855a1e248168409026a058c6da882488cb1674232846d0e924fa2270c7891046475a26dc6e50b4e141467543f587320c7c60388ad0ca619443f58ea915ea1dbc1eb83f4851b3ec416b828c89871e14382831f247a09340da82d7117e1ccc48a842b173d127629a86e50ada197204ed1891c9202741ca92268803380449b840119c6041c6084401a6f24494a8b435f970232a2123c3d5210a10044a78af5048e0d7a24bc3d52116388a23dc1990e8252f2231c5dd1d5d0c0644390890602118a230c79503fd115e43b872b0b011106042930e86db1c7c1b64385855a17640b28f1f1c2e0e041c2885f0dda1f64690443da08a115a212c44d0d8d10860d38cca87eb0fcc34d8ad487e724b446043eb8eb61d7c387847687a739b460843cd85062f0a0d1c1a317550dee1cf87f511650dd641189cc86d714c4755435d87520b7c18a8311065e0742117c7eb1e4108561178214869f19f47034349a9c232621a1d039080d0d06a40806f0e5a0e5a19ecca907363b6219cd053066f2ecc6fb43239b6243d2189c5c91fc62f042c084e508a6304448c82d71cc10b3e85d846d0ea207141868dcc859b1ed46e4411b8c524acc08d42c98de621d214dc64b10e50a362aa887c84eb1e0c3c48e510fb630743e68859174e09dc3e28f6884e71e3497a870d106a2d048198b78848333cc75a8ad51182230c13f82158f9e1f4c38984db0a1a24aa108d3cd096d0806197868e83fb113460e4195993e2d241918f42830318a4230811a82af3d2449b836a8037006c0a4c5f70dae35aa09fc5f302f2005c3d48e0b118e3814013413b839619042b74127866a1ed40fe412189c2076a08ac11507450476388891882073a9409f401d9556007454240f79506007455140ed96ee32ac4ba40b7890a4a642e140ab94da301c525408b816e075c2358c930f361c5c04591ef0bee17d45f481a71ac620143ec80ab24362b5c02e8063020603b403e8aff013e03dc1bc8381115a2acc7068a1881ef1e6c38b808b23de11ac05b8c931ac62014055921b15ae075c076807d020656f496d8963146631642fb80631baa3152076c1030f361c5c04591ef0bee11ac05b8c93100a358c055921b15ae018c0eb8be908fe321489680ed023a03dc1028cdf0a460dec49f8bd48207040c05b846b1926075c3cd8717100a358c055921b15ae4af404591ef0bee018c96d87d91116224c854811d00fa009cade809f23e226f4518411d816e1e6c2358be908fe03b41028778820702dc2358c9303ae1e6c38b88051ac602ac90d8ad7257a1e6c38b808b23de17dc23580b7192620146b180ab24362b5c03181d725b61f6444588930206009cade809f23e20482081c0b70f361c5c402846b1ac602ac90d8ad703ae022c8f785f525b62fa407b807d024603b448682150422109a055c0b703ae11ac649879b0e2e022c96d8d63100a1f643fe880d01ee02ac4418127020604741bc8121827628c208ec121023a2b5a09dc2410301040e3cd8717100a1ff4055889301164b6c05b880d08d6324c0eb8c591ac61f6416782cd15ae361c03e8103079a09cc51841278f361c5c40287fd0156224c441880d0b6a02dc0eb846b1926022c8f785f71ac62fa43ec8b1d15ae01f423f8c85024e33fc26981570599049e9c28ff904e902ae3cd8717100a02dc406808b23de17d423587fd0b6a075c2fb92db18b2358c3ec9093032a0524241847f040202ac03e808f02762b5c31b8127051a0f3c14d88ed160d0a6e0488908851b056404886ce832b02dc3cd846b17d21c5c40284ab1252218c6ac4149964e496a07bc129213e2b5a05bc79b0e2e022c8f785f70bea171496d8c5908d62fa40d388050fb202dc3fe85b5101a03dc0e281950326065c5ee814904eb09ac2ce909f1f5109ae031826b06f908b63458dbf24660b320a4cefd28164cd40a440f78f361c5c40280b7101a1ff404587d908d6387c0438b1d0b390326593822c816f1e6c38b808b23de17dc00c846b1ac62fa440280ed016e2d9c66e859d00fa065c8ab879b0e2e022c62c91ef0bea201405b8b6708d6358c66e859d100e17dc00c80ed25b62fa44868087069201f40cb89c3024609ac0318cdd06fa0b24a0584d11baa365205bc0c9016d03b604592db08d61e6c38b8805018a321428b957481931e6c2358be9038a022c6b18717100a486ca57859d2b7a321400740b78f361c5c04591ef0bee11ac6b188051c3e486ca578dd8811711ac6b1879b0e2e201405b80ed019217bc3cd871708d62fa42b1808b1102358c65a877b0b8a11c42af8547249a2e4451340ed816e22042b1846b1ac6) (ReplayFast.packedGroup 6 0x7e62b185dd0bca075c23187b51b1a1c649dd85bd0d16384c6e885dd03ae118c3da8d8d0e324eec025846b14e206644438f0300ba1ee40fc8b59146507e63da8a330da2280c342802509fa35742f48bd70ea63a1c989418f80561c34288850d18721d843eb8fa3031e0e241ea81e1064e07e420149fd91fa18ba4f9cc3325b1263622286de90cb003438e84892532112a425c6610cca009a41ec379111218ba389c71310790aee331898484bb097415d83f6907b1c5457848398f5e212a255c44d06410a3e45d817f82fe16720f5c311062a072c1a5405386c61c5c44987971cb6014c41c874b038a07ac255828f1595171e38b87970b8e1d2a206c40d15fe1e6c479461b95fe00d49eb88651319123e3ce8717107a079c15f877910ea123c3a5443b8aca22f4374843b0d162de228bc61b11fa22ec38c934324ad10ee3d789c70a2e03d447e871908761d2c2bd84f90c55145e3d7862f0c6a19bc336843b09a240dc01385170c3f0b0c01445758c3e21fc2ba461f8aea221c30f8378939b52dc6f749c78e3633324dec22b1bd5261e13f8e74927f135c4c38e5e90d333a45a0484b83962be423d87528f6f19bc49f46cb86220c3c293d3d9125912b62ae85dd08d63c0c10d8d7d0e7621a40128684847702148b3847b246103ae44a80eb1902068c442852681d7159c44a86d111aa36f436584d501d608ec42540eba5321edc61f934500b603ac013919517b5082e85c9585095a068c0118fbe83474a642de820b0345265638b879b112e25140fd848518f9263647e837e9313159420649878456495c1bb4981912a4854a3187ad0f55258e29a86e492bf1a44469495ba9fa0b824a5c4bf0c55187e47e861f0e32222a495c8c3106624aa49fc66d004d24b655e8b9892571dbc5c08ad4925300bc55d83e48f0f2b544bf8707163e306c002843318721d843c390c6846f159444b898505be36dc445866f0cda1c7401388fd116608dc62d864f09d921063d084a68d83225c2b2888b0e3a36dc5d5949518b618bc3d2866f0cda3ebc42080268c9f1b14360803480d7193c03549138c565114319490f9c9e330ca4d862e921b17dc5c348018e3e50ca34fd1731bd218ba309ce37125d17b65b18a568b534ae453c4577936629a204dc55112b6257c49b869f0b520e2c2bb40418a0a154423c899f1296010404d450b8c7624321acc87b10f21f541ac861283bf11dc4cd899f122a077c4a04243852a090a17fc50b0cea0bfa285c5ed0a162004665490d8c7e41e20d5c3a7035501662a88058918f2b1c2ef40c997260322271c2d305ed075642c84e310b902be52686f30b8a0fc4a3685d10116150c4e988cf002e1b6425e846701fa3dbc013817510c61c040aa8bad015e0afc0ea88c681fb233c24180170a862cf416180fd04da06ec43a807901ae2c9a485c1e7053924260ba86650e010c76526923f14950ad618e82b481671a5c059490790f2331a275c73d09d5208e411934c8b0f17742c340958f3a025210bc7b5042d04b6010812c8b2f00942cb44658c96119246ec7dd16d91dd638e87748db3237400d42e391060b8a302c6050db11a1630286848dab181436a46878c0a1a1a004c605001124063028c2c82031814080467f8c0a19fa47fc605191d134e30284d289ab181426a46338c662892315c62b144918be3178a2491fb50ac51240f381e62892267c4cf1449199e3338a248cd719ac512466f8cde289230dc61b144903d607a8a2481f703ec512461f8c3e2892334c669144913362668a248cdb19b451246c58d8a289235ac6b514491ac63588a248d5f1abc51246658cca2892331c663144919863308a248cbf197c51246c18d822892265c4cb144923d68518a248acb159451248f38e3a225c0068489108d1d7619a875c91e3229c9f548e98bd657523a2c5e90e89161e64485868deb0e447124217842e1bd23f8cb171c41129e05084a68ac315846e5431f863e1fc20d0c5d7195d04b609681a091cf3f4c35f40738bde01ca2bdc7af0af5119639d846489bf137c65842618a960982472c7851665146604585188eeb22143ba48dd8bfa2e52465c42b1ae90f961f28b8882bb0ed40ae47658e3e1d9208fc7b5023d02363d4808c918f1ea44c348b3804a3f0a452c5f71c1505163d08144914300bc69f483f8aba20fa1aac5dd06a9122e440848a83db1c5c0f646758bee19d244cc79b1609224641d8b02911f17bc463488d8f6a55ca3c5c32f0f1503163cd80c490c717cc46542818e360a02426c3d71905118e2ae846282770cd409d40539072014a1a7c9f30c210b96172834e87770eec3474437886e177a425c71b15b120b638f8bce8793225c1e4482598ce177a387cb450dad1966576865886c71c5c1b146199b22186234ac6950e1d0fc61f886f2904755e435f48159bba1afa408d2450d7d1f4e6bc86108fa32b1432c47c788be3de23e2c4750e1a2de45a086ab0b46376c5e146318c62289231ac63514491efe44f846b0bee158c6be880c8f7b1e243ad47b797562bea028c051287d1ece028888e86e701441b947b180a226223d3c05111211e96028947c80930144024456980a215a2217c051085d1e6602893468ee30144a3b475f80a24ea22e5c0510b951d4602892508e930144994474180a24cfa39ec0511add1cb60288c70869701441a5472b80a2)) (q (ReplayFast.packedGroup 6 0x22f403a813f0142028c5158035057a07da09fc8bd00ea177c0a887b300a20c64005853f11f617f400b817901be2f94511814b027e36843da87c7044a06fc9dd413f802e17f45f28179219e0554982809301be1ea462d813f1c0a1dec21b80271102411c095862e82971ecc00b85fd063201440bc8a230bbe002c29f8be50126037c23884991c0a009c04185ab144101d63d980510632177c0a8800b11f614ec00b85fd17ca05e403a8035014607e40a5848d03e107e63d9801700a217f45f285df001614ec18c817902a223ec03a80350146037c02e81f90f52079425c8b35089a1174510843726ea16020fcc7b3002e01442fe8be50bbe002c29d831902f2054447d8075006a028c06f805d03e236840eb8f79144210dc9ba8e4a80eb005c01781e703c6433c6d082071755002e10c81510f66005c02885fd17ca05e418c81f9146601d4005802f03ce078c8678a2b175623eca2e820788fa1f1a005c0170bfa2f940bc800b02aa3d2c867400b8bfa005c0bc80df001628ec09588fb029607c46d081d72285052e2fe8179002e02840f2847f166a433a03ac5fd002e05e406f8be500ea28ac3d480a1127a381425d84bd219e23ec5d6814b027e04ac27c8687109507e6477805080eb17f400b817901be07dc16088fb28ba1ed46bd84bb044a12f401381bf087201d20fbc2270f6a07da005c5fd002e28ec25d84b50256164c3da800b17d507de47d945c82a3240c02841378e0a086451185eb0f66005c50183190ba61e0c7418151026e1bb429685070a6207dc03782f3040e007c3998853133e114c23b8b9e83ef15fc2c2854b089a1b4425a8e3d146504de2e982190632056c09b80df00ba15fc2a6854b0da228cc73e81df174105462e986e702b6037c02e857f0a9643e436940d581ea18ca027ca210f66086436d8051063214b48c681f7006205b42a2802309ea005c0fc815502a203548a1800b009e46ac31941f9944208642e685a1064e4c1415141f783f2146c510852d0db646340fb87b30432173400b832794420c648d586d114661a5c83086eb0c6e056c1e5863083f3288429686db231a07dc3d9821900a20c642d08545006a102c01284f5002e0af40fc9113095e036c69482a3a35618c20fcc6db00a21ecc01a82bd0432005c2a284f309ea16842059575231a28b418c87b5044e0a645c987b30f6a1d2c43f888511b618ac519868d175d07de2e685a10db6024c1068e68812f15442e6906b088a33cc2898ea5168501f62ee8f032596121464f8019096a13d428d854480bf0bac04580150bbe017c03e8efd03ee28cc70980970d7e4cba0fbc73d0fb207dca058a9914022ac45558a7f13ca10643a0878d1e3631dc3ef870d298619a423a914d166e1a3420a41f786ca384c99a8741033e19a203ec05f002a177c00c83fb011611ac2f788fb0a3216a43c0807c8243197c15c8ae480fb006404b870d2b221d6423884b50a5a01f438687590fba21744ff8ab705461f1204bcaa50fba2aa202fc0150bbe00641fd808b08d615c402f86db0bde23ec28c8781012e2aac5528a7713f22aa41b288ad1e36215c83581211155025e38695910eb211c425a852d10ae01f655889fb1b7209ca02fc05f2a322aaa02fd5910e7a1c341758efd00fa2a645008ab114fe2794270878d1e3a1ef4a61885925ea025c0fb805e80fb1c345bc9419232e1f340a0827f0a1a2f0a00ac4d903ae16c45e68ad70b86103c5b3807d085211ac3da874f034e2b3c02e808b03f20c9c2b1887303e60e94501873d05f20b5416b8915124600543a243a589b2075c2d88bcd15ae170c2078b6700fa10a4082846b0f6a1d3c0d387d928ce2b3c02e808b03f2158c43988a707f6238c4e582fd05f221e416982d505ae24644c183a50496233420c87ce89b3022c0fc83270b621ed423585c3159e158c43985df00a2238c26c8a13143628545dc90f889b3136419289e513ba277c4ec86238d2e43e22e1c5b1179a158c04581f9064e157c31185b1179a075c56b871900fa2d9c45d83810f6a11ac3a981a70ac6157c02e82fd140516c604581f90ac6170c2d88ae50bbe28cc709932f1ace1afe46e84128c4708642ef45b18f6a158c50691ef011607e42e187a70ac62834757805d03ae221c38c804b142e16c47b782cd04c609bc1be86bf145e188c55b46bf8d7e2abc50a8cc91f11188e2d8865f011607e4517862314f916c604581f90d7e170c23585b0945f18dc7b782cd144b1f6445547a78dae28cc34787a7175e1a8432f4a17811607e435f83270431283635f85c3011607e423585ef0b6316c41668a33119b08b470945b18c6e1f642d847a78dae1e9c5d745b1946622ac2d846bf8f6a158c2358d37159e221c0cc859d0e72571a2e1ca310ac602448d994a715851366347832513ad0c9e3da808b002e170a10bc7b50ac611ac2ef8091119a51ba0fcc7b51b1a118c0cc81d70e3217742f28563277616f434581f91c26177c1939199083217743da8d8d08d629c4a3782168833358455842178ac617742f281d708c61ed46c68719277616f459784811ba211ac5388f0300ba1ee4368918116b236f43428dad057a13f410b87530832109a193cdd10f6a363438184630bba075c2f28719165e11c42b193bb0b7a1a2c7098a2d064e4bdc555801d16b21f7426c43278d7e2aa46af92f7155d) (ReplayFast.packedGroup 6 0xc54026c04d014502fe4078128809b1ae40788d1f0a8a238c2ee88950aba02fc300872d06aa054c02681bb04de22e411241bb8016280c02e86cd01e2579c1148a1c82a7003c7d78d7e817f347c2ee8895037608647d781c70b0e0d5423e8d77043a0c3a051c0211a3e238407888df0a8a177444a855d193e16f405181bb003647ec7e581528147237c2ee88950aba16f42dc847d2776347c47080f10a8a238c0518d031f5e07043a840a3993e18042ee88950aba16f42dc847d2776008402e86d1140601447b18229014602fc41f8901097a0d14226875e8377008444a855d046a08642de8f632776005c41f80c10376078c15b821e846b11f42b080171aed08a616982f707064e94a6f421991a236f444a855d056e2bbc10c8235009908962ae8d1f11c6349c2ca88df0b3222ec9f4844d00ba0e0492b8a0300a2138c3af4219912a15746de88d511a23fb4577804d809a30ea094c02719ba166409488ba840f081c462421788ba3592103cb5b0d1619a415c862b097e50640458c9f264a2c9420941f9a08a232a0fbc7170f3636ba0fac89710da16e20e9c7d50f9e20c426341bfa11249cc0074193911249cc31441738e3e32820b6c8291be9059e345862a81bf05e42fe80de827f0234018813e82ab230462686e4826f1cbc39b870b04aa520a092c0170f76444c136822881ff20a415740df802e351c37e81d3277611fc3e340dd802e1ed48b140c78e2e2f4a05ec6b10c5502964d180830ec5027e34e869b117e21741298f4719e20ad203ac0f51959013e348863d0149002e2ef82190f66014418c8017017a031c51587a90016013c20d8a8c8017177c10c800b0f66031c51580a1041a288ca3687a9017a03fc5168a2700ea28cc501832500a20fec44687170116288404f814311821b9cab18829104e40e40b3409f8786027a063c0bd0bbe03fc51682190016289c03a8a3300a220840638a291a1a108c10c87b3002e014418c85eb01ba049409487c081bb028c0b6919f01ba1b140ac40c78eaa289c2ef87230e0a36841e083af1d0e030c5108d1f0325030e41087890eb221f487c854d0a92153c288869d03bd02f62ef80ff145a0864005807514661ecc00b8051018e05b40b980df014217ac5158789104204945148da10e0a02f409b844d0eb211c406184b4826f03fc03a85df04321ecc06f80a1145a0144063816d02e628ac5198821024a1dc2061c0c30a8902f607f80750bbe08643d980df0142002c5138a2d00a2031c0b68173145628cc410812514521e242f585a1002e12040aa84b5231a146c2dd80bd246228846e381370aca18dc315415581fe01d42ef82190f66037c0508a2d00a2031c0b68173145628cc4108125089a1dc2092c789043217ac3d9801700a20c643da811f1ef245d42388035057a3b9c11340df8bbe08640058a2301fe28b451380751fcd031e2ef80ff145a086400580751466013c5158821084603fc03a804f024a36840aa85df04321ecc00b8051063217ac37e80df037e031c7818cdd188e0f3c0fa40c7a286031a0fac0ff145a01d464e8a32837f0c642ef82190f66005c2f580df00a21bf407f807502aa28b451981bf004e311c1e78c9c837f119c22d91431755064e10690f8809f177c10c800b0f6602841068a2328da01440278471150216b42fb8bee809f177c10c87b301421ea407f800b002e0c6402785f7219e00c4ae6404f80ea177c10c800b0f660284a3680ff144e28cc51187a9002e0c645109375009e064c74941558bbe03fc10c800b144e01d451987b3002e014418c88a51442174c09281550f52028451193751502013c7498471032712dc049844d094634920aac0750bbe08640058a2700a21ecc45280ff145a28cc5148017063228ac6d086b310422e843378471084617ac2b280df1a5218cc601918d096904962ef821900a21ecc07f8a2d00ea28cc00b83190f6a20bc0928a2b03ea1e24410829f10ba14b40aa8a230bd61bf48e584ba82ab177c10c800b144e03fc51680750c4628ca092c5df04321ecc07f8a2d0016289c03a8a33014204920a5c78910422162092cc37144503fe2ef821900161ecc09287bf14060c6402880ff0ffa1f649f140ff8f7e22340a587bb0c16005c1628229032621d447c853d0a8228c40a1808d004e49b40b98427075a03fa092c0510f66177c10c814b06321eec00b82c514520494889414b8c161eec162829903ea20ec0464125824a005c16287bb0452069caf4853d011a28ac2ef8a311b62239209fc7bb058a00cc29e8cf703e904964288e2a80eb014447686d10bbe08640058a270f66280c5168125146201d42e98a21042e211203ac5df0432002c51386d1024a28c431e805100ea05cc51687b3140631ec514888d042e009c51084d70a9618f463d837b208215f400f8777132e000422c857f000a3452071ca2b227248d40d681b504ee038a092c8e300a101d62ef800b144e1b4403a805d024a057c5104125824a177c00586d10f66014418c85f70dfa024c09f946d144608346e2413f907e347c15e83e90782109a092c6d10016289c03a8a2d0f66280c518863d027e085c092413f944e1b44518863d00ba177c510854b10dd01d60058a270bbe1ecc18c8d471a4a17ac049914d1445002e028800b11de28ca005c5df001614ec0a887b3002e01442fe8be50632))))) (q (q (q (ReplayFast.packedGroup 6 0x1c747c1841c83c701d400481e3144d0bce14388bf0aa235040a98b771276267400185130eaa1d5c9a58f910519000e00184330c29078e004946d0546097c14388bf069a288c2a88b7716f2154404b800303c5087e382828c83c7131430a40758012008c334810700ea17740adcf0303c6166203ac00905e601d41a241078bee24342cc92570106087a031c6690046041c92b83b908ce24342ce806322ca1a7a083c669043e03d41bc4075801251b4460881b1062287c33480090ae2229c2fc89ab136a127426b810724ae056c0b2821f00ea273a1a2c009144d0bce33480230d1618bc07a821f076e495c233822c85cb18fc37342bd85061ec215bc1ad1c6d091e44b94270b7a12244008baa847355343a041818302294211ac063225a1072114c7a303ca1de210bca0b0d42539a0b3c59508ba119c031822880f303d45b3400991c223dc2ef82170ce6059c6e08f0308ba01e40418d1f0aba17cc11c807d001208d211cc02715fe495c11c83ad06ee1abc9ad84d10c55059e519821702ce17cc011800b10e611ac33a8b670b12280a0b3c2170be619cc0b382b700f9059e0b383c10571059e10b85f30ce62a9c48685950106495c05f845d117609b41318aff00f20f941fb83ad00661da466181671629085e47b85df0bde008c33982171e8a018c11acd271e0611742268d1f0aba382411484a51b2a4484a0c4229a4ae2bfc05f8fa71175085e2f78023081619cc15c85951162078e031822280ef261c595402380463ebc33d821d00ed060654c83d5147901061c5804082f7100c202817b254627920bdc8c511862e0481c827b0d5a05940b1824713a101de0118faf0702177c0f1817b0da2237c03b8d1f0e7a287c51389cf145a0594204820d144631cc2a88b3719b2142a0bdc023076a12947d783810bbe078c03b8d1f144e05ec52e907113c905ee6cd8b7d0baa3b544eb415d912e36da03ec2b90786166203bc0231f5e19ec1e383c508ce17bc039853f03020ae400688b709fe1354290803102f6223a026ca55154a2a4452089f9070a2772011c02311be0574470804d010a17dc644801b228a069c03e807727a6166c2268373264501f66448085043a22ec2cb880e809b0134011815d11be028c03e8cdd0cf60d141938883211211740db83f91aca11c40748d44836f06dc368407d814622ec03e859c8147222411a862880fb119c22e82bd101d0136011815d11be028c66e867b00ee085c026807c842f1b444498d6d1b6e455c00782df036e085a051c02302ba028c03e41b789a61484291951480fb008c470873d00fd008e03e8085191206dc2209145004637f411486690536289c5ad8a3285370f3c86184a4845301f46449145010a06dc01184411bfa4b44a8682b91466143c151407d80fa06dc011822919ba01dc14d85dd0b36117415ed089064d0a6e114807d036e19a41a282f2845301f411485a117f1097e83588c10d2229ca114c07d036e097c011821f0a02540c11485990b3a11742489089062a0c441a581bd04061de430b8c3a84532224314822924c5097e0db86e8844718cc727862e836f19cc2f7829b023616642cf926b08ce23dc89a407d844606dc1e586690b2601f412f8a33057a35b4227425f97fe164c33480871a3e009c2ee855d05be0b9412f8d850ea2003c3dd847d06aa14f426980350896354c43f8c9480fb28cc03e81f586ca3434513407d8bba1574242807d1ada1ea40fa42bd857a51221e5c0870446087e10f88ba8447021c0db8d1f004e17743398f03023611748448223075a23dc2ef829b0ce63c0c2268e09032a1294a0c43ad847210fc1f28900844719cc7818d1f004e17742ae86af078610fc3158f83060a330a103ca73064a13aa011c0230dd106de0db873d040e18dc3348223144e129419282a30759088e0db82070cd2102c5ff858f00ee19ec66e805d05be0b9412f825d1b0a003c3a887bb079607c4111801107d1102e51983c19a72288a103c0870782289c2528207100622ea103c20714650fa639e874487972cf410b853d09a50f0610f8984836f0f0433985ef0786021c1e5807311ee06da1e5c8f70ce617bc08d800d211207043a883c1117607042528263284600348448d6d0a050f0e15c8913121e16521e0c5df0ce6261415788f70bde046c04383c100e60ae40dbc3c32499026e04d81b6878734e451943c1801a422401281c1047210fc1f283f7120200cc15c84d10ed21654315844d0d162c5470443adab421b9a1d2c3ef02010c9e18a81c1064d0d1639d867b19ba0b941a24327864e0c521a2c2df27be0c9e0e387a4864b1a343488a7e85e712941518a32857b1a440b842b7856e29348278a56856f0adc53c8ee914710ade3508e23209e290a15ac00d1f4204040178d4d07c902f626780bc855f360423242a396b62dcc539429999f6430a129c181004d08d618a8229862206f41a541479f06051c5fe422581e243649ca8dbd2582466a051c55d112a177408d80a3069635fa051c55d112a237c2ee811b1b6e028a0aec73b0c962384232855f02ba021c5b393e9117611b469140238ffa1cec32593e908ca157c45d8023004a0c346d5421f90061ba210ec08508ce241210cc4cd001d078e2f481bb259e1b620ddc8c715921bca0a9c141221504a601885248147157444a85dd1a3e161c05f8faf038e) (q (ReplayFast.packedGroup 6 0x215c0818ae8819f0d9407486db1442172442b885920c63f947f082a515d1032e1da82df0196261415d86f90c6e19dc37b8097019e28cc36b904f0d1d033e00180cf14de2ac45518a7f2272069c600902a819f0ed416f800301a205c41e790c316e24d146fe93d900960c3c23f80cf096a28841b08a2282e328b45b9876681a30ed416f8003038e40ac1878a2100ba0cd42a585cb0afd032e2ef800319ce06143ec83b505be05c452e8a6f15622a8c53f85c90f1e44e40d3902b061e362c01180cb01a2033c2268335140232ec2968701096a1a2c64d417182e239cc52b8a5302fe0f3c14c41718fb205c45168a29222a27a20c2c3b505be19dc3318739075a0ad461f802282ff39cc461417199ce0ed416f800302e2008c8158327125a06f4013954d144634e447e84fb11ea35920b8c7a905be0cd49878017061e4b9c496826d187e1df423f845b0b9d058e35a803482b73d0442e41398cc622ea083c6af0cc603c62b2862a812f22ec33b8679075902264d98a6514121c1c03fcaeb036a01de0d6804c80eb2d9c45b80f51079018e03c82ba80c307341b3404d975e327440d90f1028201da011d4fd27b23e82004c8f513f9001e78e828c8007177c50f80030046002402880610da2280c03a88df00c601fc00a808b08d61c8c50e82d30706304c17b805d194e17dc717804d10321e24579870d1b9e02648178559000d01364fc87950099018e00a808b14862a941698383188601746e7846300c501fe00a808b29d628f454883831886373c02e855108c629ca03ac00308d601840118a030012014403f80750aba51b4044858880eb0d14001806111be0054045834d0046280c368800900a2025c31b8cdd0cfa19ec45c824501e251b40838a230d1a154403a8b3f0dca04e434686e50a621e2496f8473167e558403a870d0bea559a09cc8431e7d041e55289f9020e29da078c8df1406225423185dd01e208949ca82d10b4e08d2083c2ad0f2a1734346903f00ea110c5d886e518e6377c298894d1241025e001806101222b0a03fc00300c2002445a8d2728da01fc23585f70a3d02262fb807e80c7154453c4061804600240018063140e29740448a3500c2022c6e885d502e10226004806314a2297401180030dd21ff40448a5525fe227c665888702722dec52640638006002401180970ffa018c23592ff113e332c442828f0c6e2f34a058efd089228f463989d080c7018c00180970ffa008c0048051020e11ac97f87ad113e332c44288870e3604e42fd8637179a081c6f783cf16e628ca09cc4631a3e37444e1826a826b0b54a80410780c6000c04b87fd0046014433482b911760e0492b846d01df167402e842105f9018e01180091436283c0318a05187a018c00180970ffa19a415c88bb08d605fc66540638012008c5078a1b0112018c34880e38e862302031c0090006025c01187fd0112284c50d82b925fe041c4438063079e2d0204bc0090dd1022604580038006177a003c915122204d4ae240039452287c04b855d0112008c74380e3001201440018a031bca289ca1d85550da2155c2ac8571143a0e0c60989c905ee06b471b8007123625c44bd8997128e03bc89f8091027103be0b18ba4812f008c00180891d0e025c36840e380460024044800301c6056c0778a2882b7237c00140ef9d0e15740288a030da215c407785c5093621dc2ac8557144e1764516878f18de06b471b891112e2263c09c93a50142274a09cc78f18de06b40da8571183a1f6c2268f9509ee166c3ea805d1c4e08ca077ce871bae289c50f8a2d0f1e155c2ac9139103a30743ed81ad09ee38dc488893b131e1a4c21e40e38046000c04486d11d0e28a404bcdf3144502262ef80890c522204442800311be1b44004924d144e4b7c23880970f0203a45698372812f02242ae800928da008c92680030da2237c2a38629144e06141a68a030ae2025c07780e3145103be96f868d153a295c5528075109211cc6e782d7122204e431d8c10812f28a4368946d145a1d5496f868d0ae2307440e81f88113000c0448d1f24ae03c42ee889511be1b4405f84d3044a2bfc22e847d1bd902262ef800311be0d340118a030da200242b8946d012e289c0448a4d14f229d43c7831f0e924aec89c881d208a13dc07781ad15ee0b5c172842c81df29e453a942f0e9221f489c8e2f087a15640d68de0811328a4044800901de289c00186d10046280c46f857101c703a496480e2811303bc004946d0006025c51388df14521b442a88dd705a2455c044809103fa1dd2077c0ef0005025e004820c80eb058c31f8442800728cc03a80090006305c6cd40038bbe008c00480750006025c6cd868b0d22327ca758a51151e28f4507818115221c1443e860d18b9025e00185dd00ea19a403e40038046002403a946d02b6085c151825f286e06041438003146a293416983dd25be1544752887d12761c144ce8eea80070a1c45f8e2319c228e496f85511d4a3e44001821f012d056e03a86690012008c6cd868b1772175499a862f07aa53ba03aca3300120d3403a8c170bbe0ae431481850aba151c926946d16ee111446288c119e635046e28ad51276000c48a899d008611e43ab887c80eb01d451941078bba008c334810702b501d62ef8075068a1a440f18b5b11820f3c40b8d1f162a36542278b492136) (ReplayFast.packedGroup 6 0x8c610b87fd064211343cb83630462018c1068d9b144637e44c2423185c6262204ec09d0bbd066e0cd88490e0e18740d8ce3910fa0b5c7e2858105e24cc205bc7070fce06c204ec09d146500ee2bf803b1ec9027604e80b7042e21440318003088a08c45258a510a5209842e986e518da343a118c09d016e1114460821710a21b7c41889ab04fa098411286390ba6258a04ec09d016e2c520ddcb791521027650f8a2904fa089405b809c836306c4398409d846215942d08217118211146cd876f106208dc4988ad5140625240dd809d18c508c610b88510006174c38388c1088a1dbc511883126ea3a4c43e8dd3008632fc0b28d0f0dd502de05b8691044902de00182250d361a7405b8de50466292c5298a5510561e143ac8b9b278a0a0c7c08bc30f0e0d5c1188e8f10f908ce05b8225000608cc0288a211452506c5158a030f0a08d2119c0b7044a1a7434d941b11860f5c515829b145208ac3c340b7943e28a413b85650d16085c03180b7046609f4420828c8337308c0cd428d9b4e56da13ec003144108ce10b823726cd02de13b8565044a1a7434d868b042e000c45f80b700a2288445f869d0d3620cc75a892b12ee1c1c2e9885104661e4c0a58165037721044e740b7842e159405b81bb0bd21e8c25340b790662b5475a80031442205c38385d30aca057444b821710a208cc3c083c921121b0405b42339356308c1738535046508de2b2815d046e0ed440180f51f4109de031820c84d709f4ab842358e0a174c3ac861d118643f47c08e8f098655c46e98f8c84672bdc72486ec844b018c513421f983a3da4592421780c61ba2103c5d3144d07f651681f9994a289a0f1d1b9177223020eac15307c20a1c15e41d1984621247318c24836b06cc2a587071bae0b5416b88490e6606447e2419f8b9201fa0cdc849182106462a586452ad905fe51b905514bd04e68ed8a10814f1c1c532409b81f61ad4317406391ee018a03fce031455018e2ef807f0272026c031955a8137178c0fd879b090a1c5c44b877b0d6e4ffc94c87ab00620c14053880916ce19dc0ba851c80c728cc031809b0db628b450f836514561e2458a89e91a8a4bd464e8f9d055a14441ec81d515d1018e5198a1f145a026c0f980630272168436d8003144228ac3c48b151a8a2bcc64e851119160f6435690c70a9600140bf409b8272178c03f879b0966228c2348aff24ae026a031c1390b4201fc1da806305be026c5198a1f06ca28b45158789169e49bc28783d907ae1c3463b822b12761f5c21994dc81371e6c2428717112e026c0cd8296830b3f847a041398bbe287c5ec8a3300fe000c09c81850782018a0c2c365144228ac51687891446418c58a854929861aa40bfcc8b140624ec0b8c1351b9d018e33182df076a018c15d8379052605c47d04139878201fc09c8663145a32745d783cf0d1601d209cc13911b21b1a0b8c807170a4d6c00684d10c61056e0a083cc8297101c88f8404820f14142838be681a307540ad40cb8a92230c67983cc813306440f040978aca2b72044c48505d23d2c605407f94662a2c519807f0b421b6c001809701a237940748365011217b42bb95bb00a202643ed88c11186052c6458a9b07b207cc3ad88350d5a24ec863854b1b9e001409a409981d20d946f28a9d154a041c70788c30c3a43f40f9883507b2431a044c00300fe025c068834d145a177c074808906ca03a46f280cb14a62a6c42b88c1169e2c3c7bf896f0f9e0264ac140cb86ca05c452a8a0704ea152c06541718db60d944618c8b07b2215c60e8b8f08aa2ba2068c34d0db6026c1b980d10bbe17b42bb95bb1b86041c0a5c81b0fb61f7c64e8c8b273a0f6442e8b8f15d1041e1b98a9d13f61f9c38381b30c3a31ac3998fc500de0e5a068c3730f32034430887910e5103466e1808910364d5442c93a505564e74067c61d0099026e24285e3181620b43d486bb1e96228c2df82e915fe525414a901706fd025e964800300fe025c1b28a2d193a0f3c861822b232e28aa04bc3b505be025c673809b20560c3c01180c111920c145c187692531026e04b8ce7076a0b7c496826d1252009caa6853f09f6041c6ad89010f52074204bc3b505be261415d86ef012e4a6456e407f8006026c03f80d1019e2ac43ed8aa281a34aec53c40cf8136229c00186db00fe56ec02885770bda033c3ed85df0b920dc43f087df20c62ecc645897515aa24dc7ef8e6100de25744d582fd05aa14cc7ce81b8819f177c2a485c9153a1f9c3f28f91198a0d04608865b0d42263203fc34d00fe177a065cf911092013203fca33019629e453a942f14161e3c03f40cb945a032c5258a53140e15246eb95450f1e0b540da804c819728b4514878f019602242a4885905561e3c89c8dd703160132065ce8b237201443c7831f0a9220a4413861d191a05b449d8937062601bc03384508137177c06580e91bca0bac00180cf130a0aec31b8677048a034452e8a6f15622a8c2d28a7f1ac22aac2e493e70fb633b489c87591bae062c23a8277013503461b2819e819f032c1da82df0006229c67380cf15622a8c1b79139034e40ac18783350045033e3ec80cb01d237941a68003019e295c5298a55063a55140a5818b049e0132067ca2d14460d9467387d901d21b6c06783cf07b20f5c8618263004e135c51085c90a92))) (q (q (ReplayFast.packedGroup 6 0x159438b874d17d220243db82231f06033e90e84ec812700dc513407d9ba20082026c351193900865168a290042000c022878f009a008401b800b144e3654348807d1442174c5018a1d1cc6066a03ec18d0cd2178403e404d945a28a40108003008a1e3c1a68037001601340498a21019e280a026cca50f1e3a445b28a0f10922cac5898189009900865148a2d004200dc6ca8a271fba1a4450e8193193905f64d4821e804328b401080031452059e64e881b079e26f459541078aba35b449c4021945a00845148c151405024e33482b9020d00865168167006e00846ca8a270d221a2c5148093036e05f410641b79b2a1a6c3489419143a064e76f897f043d05f62b2800302fa20b4276866f0cda17043c541678006024c1978021017d024e01b80211b2a289c5148a030d161a445108a2d02ce024c10641679b2a1a4400183fb06ca379413a8a2a819f1f6c06740938aca002c21787a9090a13b40498f830c6a12fc3128011164a3d6c4ed40cf9092033a05fc003077e0b7c5db852717c5008601b80210b8a51b405f803b0cd2059c03e4021804200ec334807d0bba063601b8bde817f000c68f8077883e01c64418586807700dc0fe4021806e000c1d78021065e01c40c68a8905be064c5f18cdd047224b4494800f1b6605f408083651a1618aa010c0370006008433482b90e82339c03b8aff007628b203bc45d225a1672010c037069a008412f82a303c63a441798a22804300dc00183af069a17742ae8d1f017e0914010856115fe06dc074838d152601dc50741b79692327c7c1868b18aa0de20b3c55d0bba16840b386e280ef206c6868a8f16ca01dc89c419181421c3a06fc33b01bd047640d9139183a2c9464e8baf1656375c0c4827f04920d5c1e84107975e2c94345894a80a328242a48a0a8083152c6a8403b975e327434583cf0c565044aa6401380260dcc6c58a9c806f23ec0014013983a28a2001c5df0082177c00988df143e004c3688037140609f40c8854b00061c8c103815f0c723064033857d145a14bc01d8e2f10fa1c5448a891115aa16bc152881f10b614c46f1403b80261b4401b8a0300a218e4297854b0afa057c0338c19032222f416888791d0e0b4c16a8a870076041c152881f0812100c37083cf10b624fc3f08d14820f2e5c1f091ce8007000c2ef40c796aa047443e406395e2115c17c400380c6000c03080130da209f401b8a0311be01440c88a29104a066a05cc2df06961b2a04ecf83277622cc59840378bbe00dc020c00300c6018201bc037013a004c02085a10da209f40f488e1144e237c50f854b0afa30645168a1d14561e242978c771b9e10ac16d81de806f02740098041112a1b4413e854b03d2031c47082eb069a0ed416f856711be2b042bf805d20560b846d481a7039600dc4458a270e06287c2a58c19145a28ac4f488190f1214bc6e78e851e3a0b7456a409d808209f40f480c70172004c44a86d10a9615f42bf844d00ba02745d4908910ca06dc40384ef060222ea04ec2e10d7a086a020ca1f042e081c02080130da209f42a581e9018e2384391857d013a2144511868d23560e2c08384de813b152c2be8a2d143a08345118a2b0e1a373c04e907f071627cc2d74217840e09f40f480130da20ed416f815f00ba40ac49680e11762288a020ca1f0026238413e820703d21b4400187550a9615f460c820d1502288c63986e500823712103c01311c2289a05cc7170026000c1da82df22ae081c5d48da9116a04ac10d84f9017107a600988e10da207a413e42078e2e004c1da82df130a455c5d48b67100e36a40e290bd010207fe416834a813b18e416d835905b2130404e40c78026237c514806300261b44516827d0a96031c6b48a270f1e152c31c857d08a614bc3ed8dd705b6287c48c81fe818f031c50e41ff89ee306449d40c780c6004c3688a2d04fa44e40d3902b00ba057c513406391c2004e00985de8077152c307803b098a04d44a8403b8a9600ea009c063000601840098a32813b13146f140138026018c0018a21013a35cc513409d8a96085c04e87fd00c60c8422681e90af901861038a208027018c009820704f9004e5198061044a004c386809d042e366c3458a2b0aca1ff43cb83211312225c0638cc30469018604e82170ffa09f4009887700c201443868a2b03fe085a112ca33002609f410b809d0ffa018c0cb8321089a0894252887910ee085c3fe80630afa4d9c6cd86370f964cd445d838106b5089643b82170ffa018402881ff940621dc3fe8e330642069c2268f970afa0e046904061930a18dc337866d0afe018401341af94a229345bd8a548027004c51940b5910e341c57f4013943e018c05a8a27044a014458a869d0d36027413e8197042e1ff45018a2b04d620ac87e9367127610ec49289e90f1a3c745cb8395035e0a9c0ff89c50025089650f80b5162a018c05a8a270d36027410b87fd0e4621444538a2b10562d049b383cf109a0a6c16f8985127e2704115866f0cda1f3c01382450ff5065e1068b14816b09f410b809d0ffa018c71987970e2e0c840d3844d044a08c411985651312225c0638197198608d434586c50c9e0c6c6cd8b271dc6145c05a42359c66065c38b87fd0c5618d4337866d278615ec2e34233943e01443b7820d118211145118a0310623a4c79b8c6b197d) (ReplayFast.packedGroup 6 0x3462b886c881131e8c2f78543167a20b40688088828f154435087c2823b000c501811d1542051c0b08adf14a5060e68d8a8e82c3000c54e8aa1115618f44818a8e828f000c6d88aa0823b280c031811d028e05841b987930306240c56f89ec824b338409241839a3627d20b0c57102a322ac31e86c8828f000c08e81508273338460881259d6a321c36f411d9b6201f201dc7a10a8600ea07ec5ef0a860ae43d1801701fa12f42339421004d03465a491c9164d031e63d87ed115a04649378f57090e191c06383a31822322c6708936818f1e3c154899110bd023630487d480d70464398911104aa3b0a031c5df000601ac046811d00c6298c5328a6d14d2516424386d080c7000c035811d01d202340318aa1262a2a3c5088a9d1536174c1bd90411d0622bc02b8a87125e031c36880d0818f152c06340d180062a7455088ab15ea0dd44cd8aa323be31b45a78fdd12ea033e14183ea80c701ac08e808d01a2002c00180cf01d2049403186d10ba6516a08eca21011a04740018138823b002c08e41258c8631ec54985d31c3a057a08ec00301a201ac04680cf023a018c3c7926517c10476217865d0ba6028409240d18016000c035808d152e174c08e80cf800628645078ff7142902360468a6500d619640018a6d019e2822046ca2900d6023403e86d10c86127a046c06b011a04fa015c3df00563d1c068413f80063682046c00b011a28a206ec549176606146ff8074811b0374035813f028e024c03e864318f6064404689fa82a34df44734147800604fc2e4806b102a128463d85790e9104fe06e811d80d601f4412806281bb286c0018a19142201ac50a87ed0c3215cc08e40b581ba04fa031cf93016a21e4031413995424c545f04125811a27d2035c06b023f01f407ccef517c1018e43b870b0e1226ec03140dd858a0cec092406b80d6177a036cc39186254bc5a0406b80da28240358a6514ce000c3c28a6d019f1b6c364406d80da01f4368864317c101b60368a28818718dc5f040978aca1abc2f185430e0218bc48194d880db01ac0b0809700da01f4519815100d618747c99041011a28ac80394fb126625ac0f08cd108e2233c4f440b58c3a02d2036c09700d6002c0b0807d00da28ca05fc705106a3262036cf9300da175c4ee8705106a401ca6d890313a501b67c990410c3a02d443b88790e0a26ec393806d13b902d67c990410e8e06c46084097943601ac0018a111426286409c94fb200e54846d88f1717c2239445688c311821d6432b8f8e80d7177c475806b144102363c981b30c3a3e4c820900918d630447e28c6480eb33cc076406b80ea01ac04f843680d7025c0058075016202342f3806b1b6202d47ec8a3f007a02fa05ac075012e002c046806b014202d2035c0a100062a842f3881113fe01ac0da8a47017f1abc2b28246811b01f46d8809700ea02c40468aa314ea152465588ad073e0e8401e8bb315ea30441208be0811b01f404b8db100ea02d44678483011a3a6445640b59b6222b41cc8903135e27b204bc0751436025c2e48a0b013f23243d08841164e122a04bc097141601440018a1914222ecc6798903140e414c6544075a12e01d204bc003143236c486f80938d5e025a036c06d182101d62ef8a031442172c03e8db1001622b41cf83a117c219546088a29139e01b603690571c721604483807480fb000c51840798006294c68b8aa080eb21f40d082d505ae3f12035c7070c3a07446ed405f808a10ba010c79313d1000e00188f90042177a01dc5ef0979008600188e3004100de44b81f6804328cc02f8021008a000a010ca2d006e01e477e8a1d012601ac01b80791dfa00ec02f802100060fec03a86370f6e22d40308c3700fa1e043ca8789077657c405a8ba913f101f664e8baf13d2083407c856525ea1f245154075806e00ec03a802080f301ac01d805f004200dc0018093111a1edc6ca868b0d2e288c2b285eb0c5e18ac694918d0f82047c06e40758e822ebc64e868b079e01d2035c03b00be008415c86691db5017e5168021006e01f402f842f00f207f451380bf1b2a28847ee869d17be027c1b28a1d28323d244f48edf126e1e544e78a2b1e3a3c6c747806b07a502fe00183bf017e0b7c208837927b203d49a28b670f6e1d0204fc565112e05740fb4079806e2ebc1068093006e017c03e8efd175e1a6c34e868b013e00842b280c306ca287403c86371442280c2178e832a6228ac4f4854d0f1238a45cd40c3813e159403e80371dfa00842068a1c813f00dc0fc405f8042017c39d8003077e0abc45d405f804200dc001809f0116017c4e5409f8042027c3348d26813f027c01b81f4813f022c010407d8042000c03e83bf0ad501f601b807d030501d645a807480fb033c5018329012601f45d7868b019e002c1c685650042027c0d381c90f6e01e47438a2118c2273a04fc037012601f42178baf0d16033c005838d06ca07cc010800307f6051c7438a212832027c29886dd0f6a06343a687530e0611340618b610b09063600183fb0fb22d9c42c810504f234c41279132828f159400183af0f6a01e445a87b7138e0b0480a81f10aea10446c4407980060ebc31780791175033e0498ca5001600843ce818d03921edc5018021031a069c4c482d10aca0bd417c838100ba22ec5b38147019d064e73580d4831b)) (q (ReplayFast.packedGroup 6 0x502c38681770222185c0e741118222346a153ca9104e627d2150c1291dfa0fec1528a2a839f1eb423582b922d2387c44387191a5e23f44e181cf07560df214dc129050a0a6c150940a853704a477e83fb050a0a8414d42a584e627a2150c55d08d61eb42ee846303ae36349098d7d22d234b44438481139a34ba14dca4104e627aa112c1b7044a2de2094c12903d10a665038a0f03c62814a078497293d04a60948a02845b08bc0bb8af4825304a403e41d78aba17845388d7d2b9d04a65198285051e04a430b87af08d6075c162829b0532221c38c8d2f11fa072439f822d118a23041e7881706f221d42a0925e853751b405a869904bd0a662b1846b0f5e20143a7888b101a069c168866b05f2017456b412983ae158c3df87af0bba363469387b908c6179438c880d1ec62cbc16685bd0252009ca5b866711ae1b5214ac9a718210a3e0008a1c82b72d045bc815b18610a3631e8bb0850b018c2ef400380061a12141c0030cfd09f600185a884f7000caeb40ab800602aa0a6c003029909e60018d4884ef000c5f8427580062dba135c003095109860018536849f000c44e4249800616ca0a1c0030285091e001954a848b000c90c42418006163211cc0030c4108de00182ca846b000ca574233800633d2118c003241d08ae0019458844f000ca2d422580064cba10fc00324c9085e0018c26840f000c9de41fd80063ed20fcc00317ed07c6001872a83d3000c36741e78006296a0f1c0031431078600189e283bf000c53641d180062aba0dbc003155106d60018a968367000c55b41b1800629f20d6c0030d1106460018812831b000c55041838006202a0a8c00313fd04360018a4681c7237455140d38006060c55040d1918222ac30387cc80c7018c51440b58d220632031c0651456018c2b880b50da2280c3c2807d1b62054205ac07d01a602d451987850e0a05f403180d11a9631d405f40d18f0a034205ac0b5141e034c032807d01c6194c5f040e3941e286c3c2870502fa02fc34e80e2816b019403185710db602d43688a0314561e140d881b700fa34240d68f9314ae043456f896b0fee24bc0d9819114f2176c3f782b7036906ce3c281b30bde1fba0dbc8ef016906d651687ed19a906c647580b4835b1c147c987ed18f633545bf88ad222206b408c861303b506463c287050aa23e4443e813508e6334414281e082971e1489b90070e0a05f40c8903907b2441c48b814a83231e143828835226e02fc016839d12fa53a4457417d8ff222b412a8730828303f41c9858281fb53843c28705106a401c64c8dfb209502d603e8db100ca379436d80630ae2034c3c288ab16664444456825503b6046405a878519ae02fa069c065145502d63648a1a815f034c6088079873a160a032c00300ca1b440578aa100f2124c5474079815e019450188ef00f102be0328a030da2018c2b880af0f1e01f424386c8815f0194368807d016a02bc2498a92815f02bc03240b5945a23ac03240af8da223b42b64065946602bc5018063016a01940c88571028203f45d7414198f60504328865320063f7400f817c8323018c2b88a03015e019436d8a2902831e3c36440fd8d16327c9924065816a02bc0018aa110a2208c6958b25175e327413f850d00ca050474b40b5815e02d407e833f194a2a3a08ec7f301ff191c45540b5815e280c03180fd0ae21b6c514878f016903f603180af00062ebc827868b1ec102d68018d0924de2b843f68c7b0c8e24cc57a892f12fa26b44c9853319de3d6442f81b301fd02be5198a03016a01e4516811d016a02bc501806300fa03f42b881b728da3e4c6d88be1115a2b7c1d08a4d14a20644a7287071b161cd40da8c1081fb06c403182b90cbe026c59387a301fa17bc2a181610d6200d40f382bf05d20d1c1138495255906c603180fd0bde150c252833302c3197c15c870129b218ba0a9c00314b6291c9de82d30706324471194ed026609ec28a897720460ac208eca29000602d4501811d02a62aba08ec0b500c602bc50187550ae2047403e8db1033606c208ec6db1406018c2b8807d1b6200844558adf1f2622b44f6900903b502d6514811d015e280c03e8a2d00c606dc0b08f9303a25394a368db1115a0e840f980b5137208344e788c5088a3b247dd41d182c2289a0dbc7a3089e327c2428b490d02242c3274161920628b208eca290006280c08e8373155e533c4fd411d823a01f40cd8062823b04740578a030eaa018c2b881611b6206c6a3688ad115604647c981b10f2627c44fa819129ca30444cc81b50e6a21dc3848512836b06b439282ed2bfd06c6a3688ad115604647c981b113e206cc8048f2719dd06c645688ab1f260644150872f13ea21dca728b7d186a33cc1438fba8323046427281db125e1a5c4c9838b08790586001811d28da3bf450193f114fa4cbc4608445118a058438388e682c30fec3f2883112ce21ec181411d9206000c03186db140615c41b986c9155d02be5148a3300fa0474501816102a602bc2b6415394ae0e649d840af80c602243d18f931a1236c456f88ab149a02bc323855120d62dcc0a98e1882c301f4501811d02c2064488b8a928323058403181910337168422785dd16922f8462d86370dc5064616287a304be51b415188bf144e063668d863d0fb205520b0c161120620920b0c6db00c6) (ReplayFast.packedGroup 6 0x2057cf2b1fd202fa000c00111d602bc000807d04b61b42064c63d14c502f600c80038f5a1774231846b1a4e04ac25e8541000502d640682fa815f23b400040598d1a016204dc437013300f451040518c86317a01fc70d11561f343038b78800f02bc56a84e709ba253c09e400194060a140038001016a0bfc03e8a2119a6287a000c5df050a02640038001007e014407d86b500620a1404985430116026c31b86610cca212c11988af101a0e0421f88f50c6a02f400c80c509a102f63cb81c919861d4a04dc0fb0d6a1e5c38b809b0c622204223838703b1014601f8b270f2e1c5c2a180bd00a2355442540bd9102224406440518a862c9c3cb8717017a006406283871aaa009c07a80d500a218ba05ecb27017a00d424782e9101a1ffc0c940bda4761ac405e81e5001100fe01f816f01f61ad401887970a8617f444c89090e022034330884b09a218d4af888f4819322049eb88f48107099c12e403f964e1e5c38b85430bfa226401f8881070e3554425802712120354028c6b109a100fe38b88910f2e1c5c064861a800300fc0d98a1b0002292201fc099000e0a1401f8a050126022c5058a090b92078c1178a0b141201446558bb3131633cc0768dfb1c8100fe04c8007050a214448180e50106079c0d8810d040e054c1c18e231922323416994ed080a14548428955007e07842a98cbd1efa06a201fc6db016200fc0b48e6103bd020e07280070132240ca0780cb050900fe2da82b90cbe17cc01f85991cb6312404181c28197022c0008a371472032c51a40e5800e024c04cc0990bbd02ae45587cd0c6e252a04cca33140603941a680ab000e02d40888099036e29545338a770732032e65588ad0fd62ecc67489268133032c0f381df03623a8c386923f05aa0b5c87e8c8d00da3ec4016878d0ec225ac04c40cb8db6214408980cb0732410456f8c0721fa04cc274882b134e2de442a81dd113621a4499891d0f1a25a44b2897d12b2063c0b4913e819729341f88cab0e1a20ac751923f05aa0b5c82089a70196304421a876082271b6c4288a4b14be0e6456f8c07134e3a8c87e8c8d09d200b4761897d022e044c17b913f05aa0b5c3c6806c822328ac03e80070156039405a8a210b420d3436d9041162a287c1cc8adf21fa04cc80886ad117e1434288870d134e226c2b787d681df150c2f840e5946601f405a828f1426281c8268a04816b240c00340ab800e0bfc142406f986229da033c80d0246478a003c5df144e02d400382850156056c07786910222078c0f381df0ba6057c31c8c6d00de019c7b28c3d1cfa03944a78e1a82231a4431e812d025204446038c73007a2822096c63d28da055468d8c07028e282a055c0b502b603bc03e800702b604b405a8285026205dc055864d052902ae60380ab01662932098c565033904b605a815b025a03be07781b2825b001c05a815b00fa0a143cb8717025a04c40e781779412281c1fe8a0a8263060444b8bd30aca424c3278035026203ec3178637115622bc73e82590efe0a84504412da93e0a64326827e81ff226c07f8c10816b289c03e83fb000e0a140ad80b5022204a432e411182aa29bc0888a1a825310bc5a88994816b0a1400380b502ee056c3cb8717030204b40948a6f049e286c2d2857f115e22ac3f482ef04b21c4c43e412987f6073c0948a08839f060477a8c6d04120fca096c89717a623cca5b861b005e1b1409641818cba10bc2b2884082ef02d4a4241558c7a1a4463683f311a502d6003815b14660a140bb82c507f61e5c38b80b500aa28843268c2901661f6424781550d16288c096cbd30aca52dc01a80fb0c6a18bc09684ef035905de32e842f105a25120adc2850116001a02ac28f1405001e2ef800702b601540d98a9901df093c50d8c0714b901560ad8055000e05dc0778a91141e06d452889f507321e344578657039e4c62077c00700aa056c0bb8efd00fa174c0778a1c82ef0a6c531415b80aa001c42883fb02b62aac53781b31532093c50d8a010f1a410445588af04b22a1c0bb8dcf25ea226c57a8e391c7e25e4159415b87f6015477e82a700aa3bf41fd8181036e05448af878d02b5060600380551dfa06041fd81d7142609cc4f341d7945619344578a8707f63dac0eb418187f6299c13989ee80ab01542ef41119c7600f202aca33144e214400381110302015414d807d01df19346148c6d115e39f412c80ef054332a450340ef8c9a22bc73e8c6d069a40745438a55278a1c344158d1101dd0a6e50481df052b0fd45254181852a283c0da81811d52294214ac1f3053209fca60815284ff077c0008a36822304440038a21144e0a143d7807d0ba60d3416283fb016a280c0ebc64d115e174c73e8c6d150e28ac386882b168203be6e780ef178615344d0827f183504460888a26825302cc505411187f6001c0888a0903c6284c502864d0ba630a4469822f0fd21a6c7958dfb1681044650e8e9d00f9001e00385de81df352c0bb8294800f0a14088800703662a6450d8a5d073222bc31b863d05722b7c3ec846b01dd001e088812903ae0a6c5488a0f14e629444fa90fd191a1e34386882b000e30e214dc1af044a0a6c1fa8a1285372dec1fa8a0a83af0a142ae846b0f5a177423181d7242635f47b194bf0b79073e87e8854822304a4142829b05422aac0d98a9914fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1754462415f94924cd46cd415b826200aa0a9c3fb02a6056c059ca330166289a0adc00102a600ac3d08897090a03e438b81fb04021dec42388610ec9054e000802b011604c4022946d143a273c4288a33144e28a410694e108465394795844510623102098c08b033500ae015807c821b29a4250803c817b28843219490805700ac09886d1145a287451591b3103202f206fc015021a037a0a3c00108d602142fb8eaf0b3e18a469e909f05c105064df8a92826304c403e4133a5c60002098c1310266050417f802b0da209842954141826200ac3688a2704c22d2a02cc05913ad04f609e90df146d04f64558135a1ea09aa099c02b026223ac099406d80da0002099c02b0da202466d888ab0c7a29441918a3c80ef024403b413191da00aa095ca670bae2772015ca33145600ac095412d92624974700412b894a2d02015c02b00f902f645588ad232e364c38683530c1221f2015ca33005604a2034c001039640c2015c9030056065a032c4ff04321672015c0bd005601a202fc4b113f500ae00080bd0f0228740158903020a017c5108065144e3fa432688af1cfa26941c88c110dea328a082c0011b1a066423140bd943a041405e8f57145902f608280bd120600041fd805f024504160828129945623745164105920602f450e81051442289c12088371459045e0228000820b28ac00080bd005628740228bf300321eb42b283db0252045c0828a271fd2457c1168ad482531eb423485410421045e000880d077a009c0d681cd2b4e1d4c4438fbd044502f6000802b0aba045c05e85db0152268c01280df800211ac69380df08c502f605e81f4821b000469384fd095902f6000802b021a2fcc05e412382aa289a08bc0fd0055043600083310bc21a8a07ec00108d6349c23180dd01bf142431b8a24805700ac07e810d0366037c0f3406d99120e3a031c87d1ad21e1416d8cf300d900ae03180fd031a06dc3c281b30e0a20d408b810d07b606c4088893b120609e40e894c3005621f46b492e0822f08940d940fd945228cc51580fd0282287207eca2b022e1b6c80380fd1439048600085ef0235045e51580631789019632b8f2880c728a403e806500c6292452e83891841018e03e8065143a12940318a210246287a032ca2900ca1b6c03181171456019480381290db6401c090412980aa1c143c2817d07f6018c51b8db11156541c456411580aa40a408a902680cb28a4031929b1456018c382878502fa019468041179556045c537412387122da4883865529c2388c64881330b6e100a090c14101fb36c407e4117949236c438287850e8e22ac32180fd8f0a1c140be88ab115a48d41c981db08a630442b989f281bf085c648406380c601f2057c001038e06f47b7825280c7157403185db015e2aac06f8aa2815f157403185db01fa02bc5158141145103f65208a3f01bf037c061859481bf11346d89234815f0004031855d0cbe456c057809701d102be2ae85db0cbe01de2ca844d2759018e03e8063143a28cc9238a2914565384032c0af144d018e0f9807700c60e24032800107120fec25285a116d218dc96890f509d205ea03bca1d143e01dc51480df222e2a6206fc141145501de000807701bb199c7ba40d580aa2a8c54787d30c7a257a05dd11b00010196457863d0c922a4454c80fd151d018e13d8a41149228fc428814a80ab0bac000405199160152000c07d1406000487080d48003000450f401f9916287a005c629189100062ef800111de018a000c07d0016280c51980d500c6014400f806500021b6c0459003144627a421b8a210f2a410406e4051940628cc0288001003e018c03280d503e61b6c1fd808b0b96400c510812100ae41044ab89b902d602ec4e74051803e019406f80628003002c1fd80010246014450d811713ce1e547ab811d02510146091812b003e01440324117803e019403188971816121435d8b1880a3273c028808b1441000600f806500022854091812b022e277a095c001003e019438b889700c605e42f388c90f3607ec24287c9096626547538469046a07e428e4129800246e48e882451d7619241d14123803e024c031411780a2022c534406380c601f2066cd1b21be298a031c00b003e018c03240cb9fba2b547968af480c7000400f8a27011656645104055a4de04744ba401f803e01f2015c1b70f1208e42d188c0803f002c5018a2b005603543c49003003e0474684892f00c6288c2a8805480c7206406a4055a98605c200fc6d1019600ac53f805514020354801878900c61c8c08b8a6f2082015c2e4801f132e206478e94c315e2116406640cb91ba035202ac6d101aa018c01588dd14fe07cc80187890e46045c53780570b922064a61898b126624bc4b08135247e1c4457881b905f100ae51580cb00aa23bc091834d01aa1b6c1fd8a331a12400c08e802a824728ac06586af0aca035446e86d1000210649e4870d015501462a58050805730444b6802a8243400c02b904115e900ae3c48821169e2304353802a822f0484065411390aa02aa088c6ab1c69033e00a870e819701f451380d5019634d436840cb9406289c51983fb01960d346a580d5200628ac0678b4e81cb2ec481f8ddf0885033e7ee8789104243e41b58c350d3a2bd45e1899b019d02ce51080b3144503560008a2c8197015403e40018016) (ReplayFast.packedGroup 6 0x288410983bd0e324b54234853f00960d9402e806909e2427c319902711821714345930c80cb00ac09f40638056005409f404d8002018c100804d0056434a026c063005628cc03e804d00021ea42428cf90bba01c43f88d6d171a107a031c02b00260c6403e8a27027e00040e587b50ad6084c1de888525aa11a403487d909e213f468d89128057004c031802b00ca2b242f480358f46035c01a406580c628cc0158013159217a4050815a80c7000400980ad120600ac0448013063201f4513811f0002018c04487a3161636c403283bd083e095c1b4888308fe26c422e88670ef612dc121820504e22b9c18b4065800218a42a084671a36199c03240f3907614e443a40c5964e360a031c00103ca2c8a015c0010026031456485e9094a28cc01580f3024e10dc50e8a2b144628a49ba870500c503ce00085e90db22b22015c001002617a4564831901e6179c09787af039619047cf95a705160c5c596823102ea00ac462412f80fa4f141918a1c8223000446787bb0eb903ce03e953f0002004c2f481491591036652585d713a50316062807c81931ac40b140c59206000400980ad000228745f98a33144e3cac7f48a2b1452457c1a440bd8f5a341a056c045065901c60388000814700043ce82128027004c03e400b80160002029c0010fb2014a005c08505c2002a047c64311523aca03ac54900e9022600087970e2e084a01cca6f02aa298a01bc643019100ae34591e2802700ac04480370da2022c01c80130179022601c8013008309849d84037802600e45ec4013800200dc01580390026022c10080450ad21b440448041236622b445586490c86191c51b8a6913aa297c4f78391166e03fc3ca8af50355022600082010f36022c38b88930da212140fd81f70ef61d943ec88ef0199016e36880479a3a2f8201bc03900261b444778a2d271200c668d8a268027000401887d9007200ac0098183046a080402288ad0702016c01b80471465016e4ad8000808f00e40478a1c8063000401c802b022e004c0248031008e152c3218be1084a15f2023ca6f008e28da018c0010026045c01580890e2e1e6c10086c70e9a2984234845f039a071401388f500f603cc02d80371b3e02b40188cc30c69022601c8089143a023c51940898056024c07c404d97c24ec450e9315043e01348064013807200ac0458db10026102c00085a1112e17742c38107294e1b8a009c0010056022c6d8811700720ae405180890bde197c05481210b2a01cc062844d00250316000832f0f52079411040a3800217746d294a70235023e5118111145a2dd40ab8a20811328cc5169389115622b408c8a1d14463c947a481110196289a023cf5714d100e60a988eb02be054c2a1802b0112011c04787d9014600641a588ad070222ac01c80010f4220340628bec8147023c3ec802b0112057c0a9809f014605ac45540a38002054c2a1815f011200ac047809f0bfa1f640b7880d113205d40408665115a0e0409782e101e5023e000802b0f42011c530808902be023c024834b014604d419090b9089a2ea4020816b01b104d66d88a1d026a18b2051c00102be00ac044808f0092011c1a5801902a6150c3d08093014628cc38b838702e6031485c8d9b004e212c47a80f30d1618ba047c02b02a6057c04487a1013e023c0b8817380021c5cad340a39b62028a047c00102a617f4015809f02be011c04485430f4205c438b83870642396c44c8027089a07140b98041011e18dc21b80d98afa22bc9c58a36811f00040ba8c3f0e0205ec1638875164e471404780d9060e04ba0bdc033005e18120b9c84b11ea03cc111417182de05ac316416f9b6210dc051c8ad115605bc341404782be028c3ec804681af00042a185fd02760cd400b95f9097a13ec0c840a3800202240af815300560d8c6d880350c5a00e6051826b0c8600e2051c00102be00ac044804902a6024c0b78a32806b00042a187a10bfa0cd400b88cf25ce051423f8035187e035a044c00102be054c2a1802b0f42022c2f78b3d2112022405181fd02e200641a5803b08ce1e7c0c84171800205c4136826f228905c60008f6f043a009a051c0010056054c0af8089011636c42a187a10bde2cf484484a502f200641a5803b128607b4233817110ea1db4445858b1fde028a0b8c0010a861e842f78b3d211205c400087a11ede05cc3b941798a861e840bb90a110e905de00080850a861e842f78b3d21123d4c7b7928b02e70b1c090888117e9058600085430f4217bc59e90890572197c054812122b6165403981c1069605842338751216e1ad41338cf682e3099c13287508113000401581530a861e842f78b3d2112057c04480af07da205c0738f6f038e0b0c43a82630e7235b4281800e81cf00042a187a10bde2cf484481210e3e079411481731102039c2ca8773092a247a01acb27250a00d2057c0010a861e842f78b3d21120e3c15c865f02c2166405481210d6a35b4057807303ca2c9c0d282c304c60b220b7c8ad023205bc87a8391149a292c088854901da1114419821482df28d451b8a39067228fa0b5c26b0c8605fc537415f9206054e000802b02a61b440af80cd0fb2014c6d841699b6203320afc15f02a61b44015808b0121057e476815282b708346cd415382b6054c123415b82a61294015808b02b6057c6d890f514ba)) (q (ReplayFast.packedGroup 6 0x266333866b02ee03ac0134041825a0ae4445403d802602c401e80410132033404ec7dd02190266020803d28da1b4404d8a328083051c0068117002600f404f946d008203a404c8a8f13ea2944549814115222e9c3134099802600341a6863d029a346c5d880e5115e1a342a8810b12a6096430784dd12390186020800c807b02c404c8061144200f40098e110199018604c86d11466018404dc1170026287c5138a2d1442050c6368f23191644240654099828e01fc0b4807f00261b4411582270c9a23c203fc0132592026a009c07d002623ac00986d1016201fca368099028e028201ec5d30079015602a80c6800302740004107820e00020b3c167000102e605c8000826f015409b4023804600020ecc21b0001075e41c800082bb057400041cf83d600020e6d1450001072e23d8000821f043c00041c9859e000209dc13b0001046e08d8000838f0d7400041c5959e00020e1c76b000107066b68000837f37ac00041bd85c200020dcc38f000106ce6d48000836330140004199833200020d6c1ed000106ae5af800080f701ec000400f801e0002054c0a9000106a623780008093012400041a5973200020cfcb0b000106761b18000832f15a40004193883e00020c8c0552905063e4598000831b578c000418380aa0e8a0c0cb31000105fe9a2800082f7501c0004179a2b600020bbd3df000105d63a8800082e345b4000416f80aa49020b5d0bb0001058e85e800082bf3e84000415b80aa24d20accd050001055e63c800082a7324c0004149976e000209ecbb50001021e0438000810b021400040818102000209acae3000104ce18a8000825f0c44000412d85be0002093c3b10001047e1d9800082230ea400040f1861a0002077c30b000103ae0e6800081b7070400040d7838a0002061c1cb000103060de8000815b0cbc00040a5866a000203fc00100261b4400680a105be08ec01b80b1115622bc3ec83810132000400682df014201fc00989810da208ec1418567112a045c2e287ad041603ac06082e11755028600988eb0141028e68e88aa814301f400986d11b62033400080131b62003436882df013e22b41c09145034e346c069823f13e9027e00081170291026e0008085294e3702009c01300f9025600085e7010a4b2c2ae80a508da4b4a041ca7701061524679408394ee299c2a48b77067901fe0008335039619040994013802628ca031c9ef0f1a299a009c07f0026051c058809b002601fc0318147013e2884003c11721be40a412c8a1f19c20d7c8848ce121be40a412c854b0c8600341a683d714561a94003407f94660004006801300c601fc2a185fd0db604ec08b8ac90f5a051c05882df144210dc0489109012a230c04188c4812b0f5c1ec8a23176604b403a4091822e287a041c68b102e24244068875053e020c2018381051101fe00085430bfa1eb43578565121223a443f84c880e327d43c68a9080c7045c0f44013802601f2026c0010cbe0ae48ad401380c6011c000801300c601342fe800d010a01fc0388aa314022aac8658001010a08742cf93df089a2c4203fc001010a004c08b804d0a8617f400682df0f4205dc59e807f1ede19c439c93df10ea070459386fb0dde05e469d91c5079e056203fc001010a17f416f821d22b6278485d93df110237f414b407181861b8c3508b1480c701340098a33001a0104031809f17c21b6c6d888ad00e2008451440719b6200d45148117143e414c036c3371445018e5f08055248e00341a68a291b6237945109111115a05f432b83a3145620d4434404f93de1e4c532404d946601340b480b100c651b4151825f050e22fc5138a231a3628a431e804f0aa2414c26d4063800202140618dc0809b003407c80418002021415c85f72a1a166c335866708ba009c9ef81c111fa22ca009c01300f9005e09280fe8027004c00b8001001a0b7c1c780b10082026200bc01700f900d653280a700d5005e000800d05be004c1c78335002e1eec01a85fd0a8654a4afc84bd004e212c601809101de018c98280db00ba28cc0008db10f76005c2fe8543097a113401a800d05be0e3c036804d00e22dac03f40918d5e03c2038c001006a003416f838f009a04440cf406d806a37943dd80170bfa150c25e844d119e11c43978a9b26961d62020c001001a0b7c1c78111086d004e0008117029203e2006c013008200342f4401b91d610ba006c04100262b24000813b0082004c564804100fa00343688071145a28a43f6801b00da04f200dc00100fa0034368801b019901c6020807d001a1b444758090809b299c3c28a648083004c026800d008201f4510807100021b442b58089870240a2038c00d0da201f40238041800201045f98014808301045168a29001a23bc03e800d067e1b42020c8ed001900ae88c8000801b004c0068ac9002600342f480010276003403e802b008101963c4929080c7198435884cb0c6100360068013009b045c19640458aba176c4d1400d87f600ac0f9804d0db601140068a3300fa288450e8a2d00c628a43f68c7b0f1e22b432b865507223d246988af510b2217c4d688270a65018e38b80a2801b0004009804d00fa00ac5168045012a28a43f68319000222ac456863707020484a1e800d037d0116026802b0026018c032800103960c6402287b50ad628cc03e916d136e) (ReplayFast.packedGroup 6 0x7cc4558a2900d71c1c01e401f800e0034096801f0102004c6d888ab0022000403b806b146501de31b82b9001a17bc09080a90e3e01cc06d93f508220522035cb1b001a059c516400185720034003889702ba01045a480dd0e3a05ac0004043802628b4514805513d1004e0098db1010a22b45f081190086191c1358643073604e45374043812236c40038011010a2f8445680770db600d432a8119001a0d34009806b00ca0e6c6088019011a2a8c53f8d8f0b4a375c872844d0316056c82d804308610246008809300ef021407c406b802202145f08db1115a07cc00286db006a195408c809300ee0e6c0468aa30e0e01aa046cdb1115a0e6c0364005823236c413b931521ca1c1c12a9111182206444d080050312074a032c9ed00ca294a042c00d025a004c003801f01030d2c05d8a28803f07cc6d88a291156362c38384e5003d01de50f80139206004c07c406f828a52da009c9030022002c6d883fb000e00341a6806f28da22b45f0811900260044005800700320034088812d00ee52dc1f1807f8f4248ec0a2853d0906390c25b8591026501de0068011001604d40df8dfd052203ec3d0923b053a1da423f88fc80df066c00840138c8e004c06a8065816e060a005c00d0222001c09687a303260b140cf80f3296e240c0058378805704c4a3640119b620044003800d1bca04b403283fb069600ac5144065945237946d8800d069a22ac456817d222204640c1405b800e04aa009ca0102aa27d2008c01300b6004200ecdb117c200f42ff4011802607cc0328db11bca00444288095003a01bc9d888ab15d60e741cd86550322062c2b9887c80d7169403b8aa2802337946d88065002607cc00385e9115622b4514806b002204642b989bb02fa01de398809b10f901be13a8a5c80d7004400380d90bae27944ed814b13b9004600389d5149629bc532801114cd019600983fb144237946d8800d069a22b45f086570caa0192030c64300c222aa032c18302fa092c54d8aa32696465a030c54b0c8600341a688af0afa096402fc4e70229004e00986d11b6207cc6f288ab145200f632486470e6205f40c8818b0312023443e4013802636c40f98de50ae222ac4568119145244440be87310322061c0c5887d007a1b6c035855100de29fa01ec8ab1bca289c3288a29003f22ac45681190ae205f409b8731125e0c240c840139b62004c2ae88ab0c6e01da00eca9d01c62a6a009c55d1b623794009801f1156007431e85db144d007e6f28aa32696034200ec8ab0c6e3db2009cde50b4236c42b881f3115628a445681190e6205f48888191123a156c0c5887c80230cac0a5400b99fa04f2003c07d002602c4006812d000e007400f800b0f02004402f803d0e2e063408688ab0f2a30aa01ec00b00262092008c00b007a004c006812d0372051c1b9400b803e017c051805f003e001c01e8117002600340968085037217cc56488ab0c6e05e42cf88ad0c5211341c081cd0016069c6fe8737034a0ddc54e939d13ee4c140a7846112020044431405f8fba01fa00fc05f003e01fc026c79513d1007e3688a33001a00f408b801300be2b2400f88ab009a22b403f86db00ca015c08c808107362bd44f490ed055a209c030816c81030d344f681831ce63aea032c119149627bc39093c6803f004c36893c9022e00f4026807f14421fd403285c91316007c03a40658026001c13e406199d20d0a02fc6d100be01fc0308a3300ca17242a488ad17663f7c02b8cf3013e0242032c0071445018601e804d1441017e0068013003a04b405281c3259100760328a21003a018486f401d8da228cc0098065022e007403f89e900be02047918e771d75025653388dd14dd0196030803d001a02142f98065115618dc005859f08da05aa032c03d0be6021402f8061001a04b445586370b3e11344568381039a069c39b8a28803b018401e800d025a06e4051813b0da2019401e800d025a06e40f9805f00c2001c36d81170026092411585c9115a3f7c04e809501ee297400e8ba707360ffc0c2885e813f322c435409d822e004c02f86d1000e092402b80610b9222b47ef8549001a0d34081809501ee297400e81d50e0a2dfc126923f0137062c0c8409580c2045c00985c9115a3f7c2a4945719e6322c1cd80ec80cb0034096805f00c2001c08b80131562295c5528a79115a0e041cd839d021e323405f8a9c80bf004c02f80e880c3018403280610da201fc3fa8a330103001c08b80131c26288451185c913161aac2a4801f01d901fe0098a2c80cb1f74003801301620432030c147013d017e09d8050800f0034009803d00c2001c04a81171156347403f400780c21f644ca800680a3019402f4007801a00f403080950026045c3ec807f0136347445783810bce04b400388950d7247dc47481a303de22140d980d703b2083c0408416800f003408b8013007a018403f80951a3a22bc5108259000e045c50f8a33073a338402840078026001c558409b8276018203fc6d103e10186030807f013e028a030c03d0d5e159456e80130da204fa01ec06101360334030809b007a004c058809c807b026c03080cd007a02843ec89948137003401e812d01422624a3686d11466018404d40a1813e22ac77a8061828e0184009800d025a027c0698d1b115a2a4c1c081cd034e2c4a04fc0132591))) (q (q (ReplayFast.packedGroup 6 0x2d201ac007002610bc00280c300061e04006812d144200d44578381026604240d8403580263bd2018cdbb1555007e0018005001a05640288903000a004c001800d02b2018c02883fb000e0d34038842f0c9a22bc45582590fb200b400f805f1e15007e0068111025a007c017c1bd026623f40758180803f00340888007025a4f6400f8abf029100b638c80bc803f000c3c0800d025a01740778585089a34ba009c0050006004c00a80508027004c00280030f02001c006806515b6041423582ff00e2009400f863d064a31cc02c401f8572007a012c087033220340d44013800a000c3c0800d07f6056402882ff020a01c4a36803500610016361800380fa000c002800d025a004c68980070da20094016802f11fe010401e8381039e02e49ec815f03390106001802500261b44002805311d60332017c02d001a00940098005000e04b45d481ff02e100b60128003000a003409680131a26001c08881ab07ce23bc1bb93d9037a05fc0d986ff04790096002808b002701f400680030da20014003812d00260094016803d0702073c02e93d902ae0fbc9ca91f9008200bc18285ca805f003400186d1004a00b40098007007a0e04002812d005d01062178037204e08da01ec8af011e22b2016c013000e003400180250da20014096801b005a00be0e7805d204e2882016c003004a0e0447580030da200dc457402580260014003800d025a00b40128885039606640e7859d0ce205aa012c02d001a004c0178005007a0054012403d870205ac45686710fb20722016c003002600bc02086d1143e28b403c8f23023a288c48e8953005a00f43468c45152100be006800500ca0094002800d02d611b41c08043115e22140cc8c2e804b00340028003000e0d2c01286d1025a073c0ba808701ae00bc55f83a5009500be368812d06ee0de411e804b005e0402021c005001a0e1c0b54041800e00340018005025a459c2ae81cb0332167413481ce807b000c3689293144d00b6a368007001a0d344eb89d90c7a0392009c00311de0034001802d00260fec3688007069a033401b8a2129321fa4457854b034205ba016c00311de00b40068003035603843688a23051a289a016c0050006004c36888ef01bd004e476800380fa000c0028013000e17a2009c00d000e05641964003808200f4001801314de438c5584013808e00b2001c03d0086010400380050006065c0098079008a29bc32188ab1e161f6425540138026292a023c079008b049407f889b20a100b6016811d001a0d345de8c0d10360464022402d805a29a2021c03d000600141fd8041000e065c0308a20808328cc0218003000a022c002800d025a262450f801114463234510910917660102021ca3300060034002812d13120fec0038197069a00f40218a2d1442015c511898b177a206c022d1010305010e4818003000a00f4006812d13120fec059403d8006022c0024003800604a4001800d069a2aac9e48ab1083222ac4568af3232e364c88091cc805b001c3878060800700f4001802d1466001c9c38571143e020c00891090e1a2d0441a83d9008100b6001803d005a28ca020c93715aa226c45588ad0caa448a016c02d0aca2c543458a1f22120044515870d1056044a01fc007139d00b6321902921be09640099109005a175c78584e7027100b6003803f13b9004e2b8800701b20182001ca21000600f40028007001a01941a58025144628cc30b8005001a2c5434580130d423dbc15c804122d21c640044013835e00b46b38c17002500fe415803e805b001c0d7825f0086011c34c4013802651b4006834d21fa01ac53981bb0d323234751868b0e1a30c4a6180ab005a25043f58973135253c2009c00713ba275c5bd89d8800700f40028007001a2884032801300320d2c01280030aba176c0548044804b0094075816280d743f48af81650ede1002032c0c30f5e075c55a880d00ab021c0bb403fa1fa215401f40478c7a336a021c9dd1a22276201eca3314560014006815907f60d34152403582aa28ca018c2b90c2e01040e58199003f02642ce401381fa0012008c3d71c81001603e80050da2011c00680050022004c3688007025a00c49d88381006a07cc1a58175035a04bc6fe8abf22ae021c1bb801f0c5100d600286d1001a00440098db1000e00c445586470c6e4ec408c812d006a00f402189db153a0d3c53a8a53166e1544081839b09ee25d2021c0051b6222ac03586d0807b041c7a14035800a1b446d888ab00d6034a018c0051b621b444778030803f0fbc4804013800a1b44003800d025a23ac4768db11156034c05d8707069607cc01e4005800e007c00993b1070200140068055017100760968293019218ba002c01f03e62f84002801d0c86029a002c01f00264ec45f08055008636c40f980050db600d4519808d143d0156009801f001a0d341fd8a2127622f8408c86550306094412a90e506e231fc54e404383e6007c5f08d1d0022007c5f080132762024c002401f802600341a685711b62007c03b805507f6010c45593b115461924323870702fa060a02ac05500ee007c6d88013000e00341a688ab27621924323806507362bd460881251402279453f8ab1189e15442e88b37074d015603b801f1b6215c40098011000e22ac31b863d032a28cc4fa8a8f00aa2a4a03bc01f1b62) (ReplayFast.packedGroup 5 0x3400280091b62224c1b6812d0c52222c0e08be1115a18dc1c0811b0b3a04bc099849104061f8a004c0090026002c6d88be1115a190c13586490736005c537400b9b62004c0048be1115a18dc1c0800b1442287c1cd806d1465002e00280030f02003444b8565105a121400580fb018a23f2009c0ad001200340888007025a052409793d9157d00265f080090c7a18dc00280030f02003451385ef0a8604840738b3d0e3e03040f2883b09aa083c430887100aa009a004c009000a02bc0f4400b825a0a4c0ab8b850c5d002600580058006003400280090da2004c0db87890f1a07440a8806503be006c31c88eb0369004e00680090da2000c0038013002a00740318089017100760098003002a001c006800900a21b440028781025a009417f81cf00e20e045a540158012000c47680508027002436880050006003409680c3002600543e8802f0a96190c81483810039005600a80048027002436880130c86006e00486d10a960014006800700ca006c061812d007a007658681328027003400280651441002603e8003002600243e8801d0c8622ac09493c8803b004c004802f000a000c02880c30fa2007c003800d005a007431b86610cca05ac0bb80230051007600680c300061e04003812d006205ac0bb93d90526055c00e80c926b622143188cc30e9d00c600680030f0211a40e2828100d2221438c88fd09e218ca017c00300a20014003805b0f12033a016c0050006002402880c300261f44003800d025a1a54217864d115e30a41c087d9026600a608480688013007c00980030052018c56d80090c8600b4457839d008900b601880028013007c0148013000e0014006803f005a02e4006816b0cc20022016c00d0006018c0028007025a10bc45788ab07021f64016802f00061e04003800d025a01749ec8585157e11340d8403f801a000c0318005025a18dc3268071006a002409981bd157e03d447e880d00590026003801900061e04006816b007a1ffc6bd80d7005a1bc40044035800e003404b85cb00061e04096805d27b200d400e8abf0a8e392c0d8403581e200f2014c041000a030c006812d007a04cc02e8029006a152c2bf85d7007d00d60098a2080530014006812d018600f409980350082004c00187810c6e190c5378d3320d6297c2f180290e36271c4508f4b00cd00a600280c300061e0401e81b108be150c006812d026601ec9dd880d016a0c141618d85109e00a2020c005002600d400680c3003e000c3c08007025a150c01e8133036201749ec829302ae01049ad884b109e187a020c44d0026001c04b85cb14422cec111403d80061e040068127023e)) (q (ReplayFast.packedGroup 4 0x2c0028001032e033401b87d900723c34190400f80061e04000800502e61c5c1c380270016001c0048019001a04b44c4890301ea180c03781348017004c000c00900060dcc00086d111d6005a000c009000600140038a331b620004024804f001e30a44568be1001604643218093143e00841cd8a75002201d2007c009000600040278db106e630a4481800b802a000a000c00900060dcc0038019000a1e04006812d00160d2c00085ef0a8600ec59e846702d6058c09780870b16003c06d807280030004004801780062f8431e8015951e1e4c4fa40018012002c6d8800314660dcc002800d025a00040b088ad070205d46fe8a290a1e1e4c5df400b8012000c5198373000e0064002800d025a0fec088890300562f8409186370016005407d8017006601fa00bc005001a52dc3b48dfd037d00560018373001a04440028007003204b409a829300fe52da005c2b9001a046c00581c70b3a063c22e88fc80170ae4006800500061e040e080870b22003c6b2847f25d2133c01394b7026a06fc07d93108013002c009800d018600140ce815309f605dc003800902d608d4011401381160012005c00918ce000a004c00d001200140ce87d91156030c3ff8177025a1c5c0018781165a05ec0328ef51442437c01a400980121b444758db1019a) (ReplayFast.packedGroup 1 0xbbe01f40048003009a28b400088ed001d000600080050e2e0e1c006816b0016002400380b8801f0fec0078903000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h53 h58 h59 h61 h64 h91 h100 h122 h125 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,Z4047,Z978,Z978⟩,Z1601,(R u100 Z2269 100)⟩,⟨⟨Z459,(R u121 Z2937 121),Z459,Z459⟩,⟨(R u7 Z1126 7),Z4132,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1777 100),Z2377⟩,⟨⟨(R Z628 u69 69),(R u128 Z3309 128),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1300,Z1958,Z2483⟩,⟨⟨(R Z790 u72 72),Z3555,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1481,(R (R Z2141 u58 58) u170 170),Z2647⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2811,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,(R (R Z4066 u27 27) u91 91),Z999,Z999⟩,(R u128 Z1631 128),Z2311⟩,⟨⟨Z504,(R u128 Z3096 128),Z504,Z504⟩,⟨Z1168,Z4151,Z1168,Z1168⟩,(R u100 Z1835 100),Z2394⟩,⟨⟨(R u70 Z668 70),Z3351,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R u71 Z1999 71),(R Z2537 u117 117)⟩,⟨⟨(R u65 Z835 65),Z3661,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2170,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2841,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4084,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1679 65),Z2334⟩,⟨⟨Z556,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z556,Z556⟩,Z1200,(R u53 Z1860 53),Z2419⟩,⟨⟨(R u7 Z706 7),Z3390,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R u100 Z2049 100),Z2577⟩,⟨⟨Z876,Z3816,Z876,Z876⟩,Z1522,Z2221,(R u53 Z2701 53)⟩⟩,⟨⟨⟨Z425,(R u128 Z2887 128),Z425,Z425⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2357⟩,⟨⟨Z580,(R u128 Z3293 128),Z580,Z580⟩,(R u121 Z1251 121),(R u6 Z1920 6),Z2444⟩,⟨⟨Z752,Z3495,Z752,Z752⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2098 121),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4029,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1560 u27 27),Z2253,(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4052,Z982,Z982⟩,(R (R Z1613 u64 64) u160 160),Z2281⟩,⟨⟨(R Z468 u66 66),(R u121 Z2944 121),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2381⟩,⟨⟨(R u6 Z638 6),(R u128 Z3313 128),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1307,(R u7 Z1968 7),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z798 1),Z3610,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2150,Z2652⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2815,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,(R (R Z4070 u27 27) u91 91),Z1003,Z1003⟩,Z1640,Z2320⟩,⟨⟨(R Z522 u67 67),Z3178,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1176,Z4156,Z1176,Z1176⟩,(R u100 Z1839 100),Z2399⟩,⟨⟨(R u70 Z676 70),Z3359,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,(R u71 Z2004 71),Z2548⟩,⟨⟨Z847,Z3670,Z847,Z847⟩,Z1508,(R (R Z2193 u59 59) u171 171),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2854 u117 117),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4089,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2339⟩,⟨⟨Z564,(R (R (R Z3236 u59 59) u64 64) u191 191),Z564,Z564⟩,(R Z1212 u72 72),Z1879,Z2424⟩,⟨⟨(R u71 Z720 71),Z3427,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1425 u91 91),(R u57 Z2067 57),Z2586⟩,⟨⟨Z884,Z3868,Z884,Z884⟩,Z1528,Z2226,(R u53 Z2707 53)⟩⟩,⟨⟨⟨Z433,(R u128 Z2894 128),Z433,Z433⟩,⟨(R u70 Z1099 70),Z4119,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1731 100),Z2361⟩,⟨⟨(R Z604 u5 5),(R u128 Z3297 128),(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1263 u91 91),(R u6 Z1925 6),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z761 u8 8),Z3501,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,(R u121 Z2106 121),Z2630⟩,⟨⟨Z937,(R (R Z4033 u27 27) u91 91),Z937,Z937⟩,Z1569,(R u100 Z2257 100),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2803 u117 117),Z141,Z141⟩,⟨Z989,Z4056,Z989,Z989⟩,(R u128 Z1620 128),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z473 u66 66),(R u121 Z3028 121),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1148 71),Z4141,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1827 100),Z2385⟩,⟨⟨(R u6 Z647 6),Z3317,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1318 u122 122),(R u7 Z1976 7),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z806 1),Z3633,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2158,Z2660⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u53 Z2820 53),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1022 53),(R (R Z4075 u27 27) u91 91),(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1650 1),(R Z2326 u125 125)⟩,⟨⟨Z527,(R (R (R Z3183 u58 58) u61 61) u190 190),Z527,Z527⟩,⟨(R Z1186 u8 8),Z4164,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u100 Z1845 100),Z2410⟩,⟨⟨Z686,Z3376,Z686,Z686⟩,Z1413,Z2025,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z858,Z3697,Z858,Z858⟩,Z1512,Z2202,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4094,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,Z2343⟩,⟨⟨Z569,(R u128 Z3245 128),Z569,Z569⟩,Z1216,(R (R Z1901 u69 69) u117 117),Z2430⟩,⟨⟨(R u71 Z727 71),Z3445,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,(R u57 Z2076 57),(R Z2592 u122 122)⟩,⟨⟨(R Z894 u66 66),Z4018,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1536,Z2233,(R (R u53 Z2723 53) u181 181)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u128 Z2903 128),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,Z1746,Z2366⟩,⟨⟨Z612,(R u128 Z3301 128),Z612,Z612⟩,Z1277,(R u70 Z1941 70),(R u128 Z2467 128)⟩,⟨⟨Z775,Z3521,Z775,Z775⟩,Z1466,Z2117,Z2639⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4038,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1581 u91 91),Z2261,Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u53 Z2807 53),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z994,Z4061,Z994,Z994⟩,(R u128 Z1626 128),Z2304⟩,⟨⟨Z487,(R Z3050 u91 91),Z487,Z487⟩,⟨(R u71 Z1155 71),Z4146,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1831 100),Z2389⟩,⟨⟨(R u6 Z653 6),Z3321,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u71 Z1991 71),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z828 65),Z3642,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,(R Z2166 u122 122),Z2675⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2837,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4080,Z1035,Z1035⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨(R Z552 u140 140),(R u128 Z3200 128),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1191,(R u100 Z1849 100),Z2414⟩,⟨⟨(R u7 Z697 7),Z3384,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2040,Z2568⟩,⟨⟨(R Z868 u2 2),Z3746,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1517,Z2217,Z2691⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z2881 u64 64) u184 184),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1077 6),Z4099,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1716 u2 2) u36 36),Z2351⟩,⟨⟨Z576,Z3256,Z576,Z576⟩,(R u57 Z1234 57),(R u6 Z1912 6),Z2434⟩,⟨⟨Z735,Z3472,Z735,Z735⟩,Z1445,(R u57 Z2083 57),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z898,Z4024,Z898,Z898⟩,Z1544,Z2242,Z2753⟩⟩,⟨⟨⟨Z451,(R u57 Z2927 57),Z451,Z451⟩,⟨(R u7 Z1118 7),Z4128,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1769 u3 3) u36 36),Z2371⟩,⟨⟨Z619,(R u128 Z3305 128),Z619,Z619⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1949 70),(R u128 Z2475 128)⟩,⟨⟨Z784,Z3546,Z784,Z784⟩,(R Z1477 u125 125),Z2128,Z2643⟩,⟨⟨Z958,Z4042,Z958,Z958⟩,(R Z1586 u91 91),Z2265,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,(R (R Z4048 u27 27) u91 91),Z979,Z979⟩,(R (R Z1609 u64 64) u160 160),Z2272⟩,⟨⟨Z460,(R u121 Z2938 121),Z460,Z460⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1778 100),Z2378⟩,⟨⟨(R Z631 u69 69),(R u128 Z3310 128),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1301,(R u7 Z1962 7),Z2488⟩,⟨⟨(R Z791 u72 72),Z3601,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1482,(R (R Z2142 u58 58) u170 170),Z2648⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2812,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,(R (R Z4067 u27 27) u91 91),Z1000,Z1000⟩,(R u128 Z1632 128),Z2313⟩,⟨⟨Z507,(R u128 Z3097 128),Z507,Z507⟩,⟨Z1170,Z4152,Z1170,Z1170⟩,(R u100 Z1836 100),Z2395⟩,⟨⟨(R u70 Z670 70),Z3352,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u71 Z2000 71),Z2541⟩,⟨⟨(R u65 Z837 65),Z3663,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,Z2181,Z2680⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2849,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4086,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1681 65),Z2335⟩,⟨⟨Z557,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z557,Z557⟩,Z1202,(R u53 Z1866 53),Z2420⟩,⟨⟨(R Z709 u143 143),Z3412,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1422 u91 91),(R u100 Z2054 100),Z2579⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,Z1523,Z2222,(R u53 Z2703 53)⟩⟩,⟨⟨⟨Z427,Z2888,Z427,Z427⟩,⟨(R u70 Z1093 70),Z4115,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2358⟩,⟨⟨Z590,(R u128 Z3294 128),Z590,Z590⟩,(R u121 Z1252 121),(R u6 Z1921 6),Z2450⟩,⟨⟨Z755,Z3496,Z755,Z755⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2100 121),Z2625⟩,⟨⟨Z925,Z4030,Z925,Z925⟩,Z1562,(R u100 Z2254 100),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2800 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4053,Z984,Z984⟩,Z1614,Z2283⟩,⟨⟨(R Z469 u66 66),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2382⟩,⟨⟨(R u6 Z641 6),(R u128 Z3314 128),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1309,(R u7 Z1971 7),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z800 1),Z3611,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2152,Z2654⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u53 Z2817 53),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,(R (R Z4071 u27 27) u91 91),Z1004,Z1004⟩,(R u1 Z1644 1),(R Z2323 u125 125)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1178,Z4157,Z1178,Z1178⟩,(R u100 Z1840 100),Z2401⟩,⟨⟨(R u70 Z677 70),Z3372,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,Z2005,Z2551⟩,⟨⟨Z849,Z3689,Z849,Z849⟩,Z1509,(R (R Z2194 u59 59) u171 171),Z2684⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2855 u117 117),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4091,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1687,Z2340⟩,⟨⟨Z565,(R u128 Z3242 128),Z565,Z565⟩,(R Z1213 u72 72),Z1880,Z2425⟩,⟨⟨(R u71 Z721 71),Z3430,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u91 91),(R u57 Z2070 57),(R Z2588 u122 122)⟩,⟨⟨Z886,Z4015,Z886,Z886⟩,Z1531,Z2227,(R u53 Z2713 53)⟩⟩,⟨⟨⟨Z434,(R u128 Z2896 128),Z434,Z434⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1733 100),Z2362⟩,⟨⟨Z607,(R u128 Z3298 128),Z607,Z607⟩,Z1269,(R u70 Z1935 70),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z763 u8 8),Z3505,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1460,(R u121 Z2107 121),Z2632⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4034,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1570,(R u100 Z2258 100),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z2804 u117 117),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z990,Z4057,Z990,Z990⟩,Z1621,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z474,(R u121 Z3036 121),Z474,Z474⟩,⟨(R u71 Z1150 71),Z4143,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1828 100),Z2386⟩,⟨⟨(R u6 Z648 6),Z3318,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1319 u122 122),(R u7 Z1977 7),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u65 Z821 65),Z3635,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2161,Z2662⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u53 Z2821 53),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),(R (R Z4076 u27 27) u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),(R Z2327 u125 125)⟩,⟨⟨Z528,(R (R (R Z3184 u58 58) u64 64) u190 190),Z528,Z528⟩,⟨(R Z1187 u8 8),Z4165,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u100 Z1846 100),Z2411⟩,⟨⟨(R u7 Z691 7),Z3378,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,(R (R Z2033 u8 8) u36 36),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z860,Z3703,Z860,Z860⟩,Z1513,Z2206,Z2688⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2862,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4095,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2345⟩,⟨⟨Z570,(R u128 Z3246 128),Z570,Z570⟩,(R u57 Z1223 57),(R (R Z1902 u69 69) u117 117),Z2431⟩,⟨⟨(R u71 Z729 71),Z3446,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1433,(R u57 Z2078 57),(R Z2593 u122 122)⟩,⟨⟨(R Z895 u66 66),Z4019,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1537,Z2235,(R (R (R u53 Z2724 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u128 Z2905 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1110,Z4124,Z1110,Z1110⟩,Z1760,Z2367⟩,⟨⟨Z613,(R u128 Z3302 128),Z613,Z613⟩,Z1283,(R u70 Z1944 70),(R u128 Z2469 128)⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,Z1468,Z2122,Z2640⟩,⟨⟨Z951,Z4039,Z951,Z951⟩,(R Z1582 u91 91),Z2262,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u53 Z2808 53),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4062,Z995,Z995⟩,Z1627,Z2306⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3052,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1832 100),Z2390⟩,⟨⟨(R u70 Z661 70),Z3323,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u71 Z1993 71),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z830 65),Z3644,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R Z2167 u122 122),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2838,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4081,Z1041,Z1041⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨(R Z553 u140 140),(R (R Z3209 u122 122) u125 125),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1193,(R u100 Z1850 100),Z2415⟩,⟨⟨(R u7 Z700 7),Z3385,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R u100 Z2042 100),Z2570⟩,⟨⟨Z872,Z3749,Z872,Z872⟩,Z1518,Z2218,(R u100 Z2692 100)⟩⟩,⟨⟨⟨Z417,(R (R Z2883 u64 64) u184 184),Z417,Z417⟩,⟨(R Z1079 u150 150),Z4100,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u100 Z1720 100),Z2353⟩,⟨⟨Z577,(R Z3263 u125 125),Z577,Z577⟩,(R u57 Z1235 57),(R u6 Z1914 6),Z2435⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,(R (R Z1450 u61 61) u157 157),Z2086,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z902,Z4025,Z902,Z902⟩,Z1549,Z2250,(R u53 Z2754 53)⟩⟩,⟨⟨⟨Z453,(R u57 Z2928 57),Z453,Z453⟩,⟨(R u7 Z1120 7),Z4129,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1773 100),Z2372⟩,⟨⟨Z622,(R u128 Z3306 128),Z622,Z622⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1950 70),(R u128 Z2477 128)⟩,⟨⟨(R Z786 u72 72),Z3547,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1478 u125 125),Z2135,Z2644⟩,⟨⟨(R Z972 u148 148),Z4044,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1587,(R u100 Z2266 100),Z2779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2794,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z4049,Z980,Z980⟩,(R (R Z1610 u64 64) u160 160),Z2276⟩,⟨⟨Z463,(R u121 Z2942 121),Z463,Z463⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1780 100),Z2379⟩,⟨⟨Z633,(R u128 Z3311 128),Z633,Z633⟩,Z1303,(R u7 Z1965 7),(R u57 Z2490 57)⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,Z1483,(R (R Z2143 u58 58) u170 170),Z2649⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2813,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,(R (R Z4068 u27 27) u91 91),Z1001,Z1001⟩,(R u128 Z1633 128),Z2315⟩,⟨⟨Z513,(R Z3102 u122 122),Z513,Z513⟩,⟨Z1172,Z4154,Z1172,Z1172⟩,(R u100 Z1837 100),Z2396⟩,⟨⟨(R u70 Z673 70),Z3353,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u71 Z2002 71),Z2545⟩,⟨⟨Z840,Z3665,Z840,Z840⟩,Z1505,Z2188,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2850,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4087,Z1057,Z1057⟩,(R u65 Z1682 65),Z2336⟩,⟨⟨Z560,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z560,Z560⟩,Z1207,(R u53 Z1869 53),Z2421⟩,⟨⟨(R u71 Z714 71),Z3415,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u91 91),(R Z2061 u72 72),Z2580⟩,⟨⟨Z880,Z3854,Z880,Z880⟩,Z1525,Z2223,(R u53 Z2704 53)⟩⟩,⟨⟨⟨Z428,(R u128 Z2890 128),Z428,Z428⟩,⟨(R u70 Z1095 70),Z4116,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2359⟩,⟨⟨(R Z601 u5 5),(R u128 Z3295 128),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1260 121),(R u6 Z1923 6),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z758,Z3498,Z758,Z758⟩,Z1455,(R u121 Z2102 121),Z2627⟩,⟨⟨Z928,Z4031,Z928,Z928⟩,Z1563,Z2255,(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2801 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4054,Z985,Z985⟩,(R u128 Z1617 128),Z2289⟩,⟨⟨(R Z471 u66 66),(R u121 Z3026 121),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u67 67),Z2383⟩,⟨⟨(R u6 Z642 6),(R u128 Z3315 128),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,(R u7 Z1973 7),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u1 Z802 1),Z3613,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2154,Z2656⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u53 Z2818 53),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u53 Z1013 53),(R (R Z4073 u27 27) u91 91),(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1647 1),Z2324⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1181,Z4162,Z1181,Z1181⟩,(R u100 Z1841 100),Z2404⟩,⟨⟨(R u70 Z679 70),Z3373,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,Z2011,Z2560⟩,⟨⟨Z854,Z3690,Z854,Z854⟩,Z1510,(R (R Z2195 u59 59) u171 171),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2856 u117 117),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1067 6),Z4092,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2341⟩,⟨⟨Z566,(R u128 Z3243 128),Z566,Z566⟩,(R Z1214 u72 72),Z1883,Z2427⟩,⟨⟨(R u71 Z723 71),Z3441,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u57 Z2072 57),(R Z2589 u122 122)⟩,⟨⟨Z889,Z4016,Z889,Z889⟩,Z1533,Z2229,(R (R (R u53 Z2721 53) u61 61) u181 181)⟩⟩,⟨⟨⟨Z437,(R u128 Z2899 128),Z437,Z437⟩,⟨(R u70 Z1102 70),Z4121,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,Z2363⟩,⟨⟨Z609,(R u128 Z3299 128),Z609,Z609⟩,Z1274,(R u70 Z1938 70),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z771,Z3517,Z771,Z771⟩,Z1462,(R u121 Z2109 121),Z2637⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4035,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1575,Z2259,Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2805,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z991,Z4059,Z991,Z991⟩,(R u128 Z1622 128),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z478,(R u121 Z3037 121),Z478,Z478⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1829 100),Z2387⟩,⟨⟨(R u6 Z650 6),Z3319,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1320 u122 122),(R u7 Z1978 7),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u65 Z824 65),Z3639,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R Z2164 u122 122),Z2665⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2823,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1031,Z4077,Z1031,Z1031⟩,(R u1 Z1655 1),(R Z2328 u125 125)⟩,⟨⟨(R Z550 u140 140),(R u128 Z3198 128),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1189 u8 8),Z4166,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u100 Z1847 100),Z2412⟩,⟨⟨(R u7 Z694 7),Z3380,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R (R Z2034 u8 8) u36 36),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z863,Z3742,Z863,Z863⟩,Z1514,Z2209,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2875,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2346⟩,⟨⟨Z574,(R u128 Z3247 128),Z574,Z574⟩,(R u57 Z1225 57),(R (R Z1904 u69 69) u117 117),Z2432⟩,⟨⟨(R u71 Z730 71),Z3469,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1434,(R u57 Z2080 57),Z2594⟩,⟨⟨(R Z896 u66 66),Z4021,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,Z2236,(R (R (R u53 Z2725 53) u61 61) u181 181)⟩⟩,⟨⟨⟨Z448,Z2908,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4125,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,Z2368⟩,⟨⟨Z616,(R u128 Z3303 128),Z616,Z616⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1946 70),(R u128 Z2471 128)⟩,⟨⟨Z778,Z3525,Z778,Z778⟩,Z1475,Z2124,Z2641⟩,⟨⟨Z952,Z4040,Z952,Z952⟩,(R Z1583 u91 91),(R u100 Z2263 100),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u53 Z2809 53),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z997,(R (R Z4063 u27 27) u91 91),Z997,Z997⟩,(R u128 Z1628 128),Z2307⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u128 Z3083 128),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1158,Z4149,Z1158,Z1158⟩,(R u100 Z1833 100),Z2392⟩,⟨⟨(R u70 Z664 70),Z3327,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u71 Z1994 71),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z832 65),Z3645,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,(R Z2168 u122 122),Z2677⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2839,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4082,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1675 65),Z2332⟩,⟨⟨Z554,Z3211,Z554,Z554⟩,Z1194,(R u100 Z1851 100),Z2416⟩,⟨⟨(R u7 Z701 7),Z3386,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,(R u100 Z2043 100),Z2571⟩,⟨⟨Z873,Z3756,Z873,Z873⟩,Z1519,Z2219,(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z421,(R (R Z2884 u64 64) u184 184),Z421,Z421⟩,⟨(R u70 Z1086 70),Z4101,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1721 100),Z2354⟩,⟨⟨Z578,(R u128 Z3291 128),Z578,Z578⟩,(R Z1237 u27 27),(R u6 Z1915 6),Z2437⟩,⟨⟨Z746,Z3489,Z746,Z746⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2093 121),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z905,Z4026,Z905,Z905⟩,Z1550,(R u100 Z2251 100),(R u53 Z2755 53)⟩⟩,⟨⟨⟨Z454,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z454,Z454⟩,⟨(R u7 Z1122 7),Z4130,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1774 100),Z2374⟩,⟨⟨Z625,(R u128 Z3307 128),Z625,Z625⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1951 70),(R u128 Z2480 128)⟩,⟨⟨(R Z787 u72 72),Z3550,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1479 u125 125),(R (R Z2138 u58 58) u170 170),Z2645⟩,⟨⟨(R Z973 u148 148),Z4045,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1590,(R u100 Z2267 100),Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2796,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z981,Z4050,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),Z2278⟩,⟨⟨Z466,(R u121 Z2943 121),Z466,Z466⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2380⟩,⟨⟨(R u6 Z635 6),(R u128 Z3312 128),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1306,(R u7 Z1967 7),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u1 Z795 1),Z3606,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,Z2147,Z2651⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2814,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1002,(R (R Z4069 u27 27) u91 91),Z1002,Z1002⟩,Z1634,Z2317⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3158,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1174,Z4155,Z1174,Z1174⟩,(R u100 Z1838 100),Z2398⟩,⟨⟨(R u70 Z674 70),Z3357,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R u71 Z2003 71),Z2547⟩,⟨⟨Z845,Z3668,Z845,Z845⟩,Z1506,(R (R Z2191 u59 59) u171 171),Z2682⟩⟩,⟨⟨⟨(R Z391 u137 137),(R Z2853 u117 117),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1060 6),Z4088,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2337⟩,⟨⟨Z561,(R (R (R Z3235 u61 61) u64 64) u191 191),Z561,Z561⟩,(R Z1210 u72 72),(R Z1874 u5 5),Z2422⟩,⟨⟨(R u71 Z717 71),Z3417,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1424 u91 91),Z2064,Z2583⟩,⟨⟨Z882,Z3866,Z882,Z882⟩,Z1526,Z2224,(R u53 Z2706 53)⟩⟩,⟨⟨⟨Z431,(R u128 Z2893 128),Z431,Z431⟩,⟨(R u70 Z1097 70),Z4117,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1730 100),Z2360⟩,⟨⟨(R Z602 u5 5),(R u128 Z3296 128),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1261 121),(R u6 Z1924 6),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z760 u8 8),Z3500,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1456,(R u121 Z2104 121),Z2629⟩,⟨⟨Z931,Z4032,Z931,Z931⟩,Z1564,Z2256,(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2802 u117 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z986,Z4055,Z986,Z986⟩,Z1618,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z472 u66 66),(R u121 Z3027 121),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1146 71),Z4140,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1826 100),Z2384⟩,⟨⟨(R u6 Z644 6),(R u128 Z3316 128),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1317 u122 122),(R u7 Z1974 7),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z804 1),Z3632,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2156,Z2658⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u53 Z2819 53),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u53 Z1019 53),(R (R Z4074 u27 27) u91 91),(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1649 1),(R Z2325 u125 125)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4163,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1842 100),Z2409⟩,⟨⟨Z682,Z3375,Z682,Z682⟩,Z1412,Z2019,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z856,Z3696,Z856,Z856⟩,Z1511,Z2201,Z2686⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z2858 u117 117),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z4093,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,Z2342⟩,⟨⟨Z567,(R u128 Z3244 128),Z567,Z567⟩,(R Z1215 u72 72),Z1889,Z2429⟩,⟨⟨(R u71 Z726 71),Z3443,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,(R u57 Z2074 57),(R Z2591 u122 122)⟩,⟨⟨(R Z892 u66 66),(R (R Z4017 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1534,Z2230,(R (R (R u53 Z2722 53) u61 61) u181 181)⟩⟩,⟨⟨⟨Z440,(R u128 Z2902 128),Z440,Z440⟩,⟨(R u70 Z1103 70),Z4122,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),Z2365⟩,⟨⟨Z610,(R u128 Z3300 128),Z610,Z610⟩,Z1275,(R u70 Z1940 70),(R u128 Z2464 128)⟩,⟨⟨Z772,Z3519,Z772,Z772⟩,Z1465,Z2112,Z2638⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4037,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1576,(R u100 Z2260 100),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2806,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z992,Z4060,Z992,Z992⟩,(R u128 Z1623 128),Z2303⟩,⟨⟨Z481,(R u121 Z3039 121),Z481,Z481⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1830 100),Z2388⟩,⟨⟨(R u6 Z651 6),Z3320,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z826 65),Z3641,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,Z2165,Z2674⟩⟩,⟨⟨⟨Z368,Z2824,Z368,Z368⟩,⟨Z1032,Z4079,Z1032,Z1032⟩,(R u1 Z1656 1),Z2329⟩,⟨⟨(R Z551 u140 140),(R u128 Z3199 128),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1190,Z4167,Z1190,Z1190⟩,(R u100 Z1848 100),Z2413⟩,⟨⟨(R u7 Z695 7),Z3382,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,(R u100 Z2038 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z866 u2 2),Z3743,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1516,Z2214,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z2880 u64 64) u184 184),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z4098,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1715 u2 2) u36 36),Z2348⟩,⟨⟨Z575,Z3255,Z575,Z575⟩,(R u57 Z1226 57),Z1905,Z2433⟩,⟨⟨(R u71 Z732 71),Z3470,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1439,(R u57 Z2081 57),Z2606⟩,⟨⟨(R Z897 u66 66),Z4022,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1543,Z2239,(R (R (R u53 Z2726 53) u61 61) u181 181)⟩⟩,⟨⟨⟨Z450,(R u57 Z2926 57),Z450,Z450⟩,⟨(R u7 Z1116 7),Z4126,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1768 u3 3) u36 36),Z2369⟩,⟨⟨Z618,(R u128 Z3304 128),Z618,Z618⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1947 70),(R u128 Z2473 128)⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,(R Z1476 u125 125),Z2126,Z2642⟩,⟨⟨Z957,Z4041,Z957,Z957⟩,(R Z1585 u91 91),(R u100 Z2264 100),Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u53 Z2810 53),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,(R (R Z4064 u27 27) u91 91),Z998,Z998⟩,(R u128 Z1629 128),Z2309⟩,⟨⟨Z501,(R u128 Z3085 128),Z501,Z501⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u100 Z1834 100),Z2393⟩,⟨⟨(R u70 Z667 70),Z3328,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u71 Z1997 71),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z834 65),Z3651,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,(R Z2169 u122 122),Z2678⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2840,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4083,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1676 65),Z2333⟩,⟨⟨Z555,Z3231,Z555,Z555⟩,Z1196,Z1852,Z2418⟩,⟨⟨(R u7 Z703 7),Z3388,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,(R u100 Z2048 100),Z2574⟩,⟨⟨Z875,Z3757,Z875,Z875⟩,Z1520,Z2220,Z2695⟩⟩,⟨⟨⟨Z424,(R (R Z2885 u64 64) u184 184),Z424,Z424⟩,⟨(R u70 Z1089 70),Z4113,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1722 100),Z2356⟩,⟨⟨Z579,(R u128 Z3292 128),Z579,Z579⟩,(R u121 Z1249 121),(R u6 Z1918 6),Z2439⟩,⟨⟨Z749,Z3491,Z749,Z749⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2096 121),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z911,Z4028,Z911,Z911⟩,(R Z1555 u27 27),Z2252,(R u53 Z2756 53)⟩⟩,⟨⟨⟨Z457,(R u121 Z2936 121),Z457,Z457⟩,⟨(R u7 Z1124 7),Z4131,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1775 100),Z2376⟩,⟨⟨(R Z627 u69 69),(R u128 Z3308 128),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1298,Z1952,(R u128 Z2481 128)⟩,⟨⟨(R Z789 u72 72),Z3553,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1480 u125 125),(R (R Z2140 u58 58) u170 170),Z2646⟩,⟨⟨(R Z977 u148 148),Z4046,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1598,Z2268,Z2791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
