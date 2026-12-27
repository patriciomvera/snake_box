import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1957999) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 589829) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 8117540287063797563540)) (node (node (lf 253959) (lf 1859763) (lf 253959) (lf 253959)) (node (lf 26940786647049) (lf 1187912) (lf 26940786647049) (lf 26940786647049)) (lf 17248542881) (lf 51133398294557)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 15435874358) (lf 3288719399) (lf 3288719399)) (lf 98530627489893313900199942) (lf 17248788689)) (node (node (lf 837756402579759250) (lf 3309887) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524986900) (lf 7449731147) (lf 131407143297191))) (node (node (node (lf 1597603) (lf 132507192058063) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 119311441649815)) (node (node (lf 927837191354318982) (lf 8389492796) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 16912621692) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 84023517438318590189256710) (lf 3162383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 14362001480) (lf 16040452267) (lf 16040452267)) (lf 360328107062231048) (lf 6913024067)) (node (node (lf 14832345243) (lf 3211601) (lf 14832345243) (lf 14832345243)) (lf 34638441930791) (lf 1712209) (lf 136905372803241))) (node (node (node (lf 1122439) (lf 62129722499121) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 12483354682) (lf 125906229469349) (lf 125906229469349)) (lf 16980091037) (lf 14564368537)) (node (node (lf 5570224147) (lf 8523726910) (lf 5570224147) (lf 5570224147)) (node (lf 11745468587) (lf 139648178307096) (lf 11745468587) (lf 11745468587)) (lf 14161633475) (lf 69825364418591)) (node (node (lf 84122774184073) (lf 3244315) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686383) (lf 119861129461846) (lf 16174686383) (lf 16174686383)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3228003) (lf 6375596055) (lf 6375596055)) (lf 66524279136297) (lf 5839151171) (lf 130857723248842))) (node (node (node (lf 368669) (lf 132507057856689) (lf 368669) (lf 368669)) (node (lf 88858040197222780681601030) (lf 16644104312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325087) (lf 122610379350171)) (node (node (lf 46732801122323) (lf 141304358969585) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 12080185396) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 50029859659795) (lf 3244331) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 10805829789) (lf 1089543) (lf 10805829789) (lf 10805829789)) (lf 16711622809) (lf 51132995624981) (lf 16980517101)))) (node (node (node (node (lf 286739) (lf 69826572574799) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 14362001413) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 990910679573102740)) (node (node (lf 647199) (lf 141303956185305) (lf 647199) (lf 647199)) (node (lf 252224121671548936) (lf 14362484822) (lf 252224121671548936) (lf 252224121671548936)) (lf 17248526513) (lf 68725718556701)) (node (node (lf 7822122132367603810436) (lf 3260675) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 17046683702) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 14564335777)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (lf 101716973740197) (lf 4058707078566841499718) (lf 1044962122311188646))) (node (node (node (lf 172037) (lf 17114718439) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 1187847) (lf 55528894341157) (lf 55528894341157)) (lf 12685107373) (lf 8191327264458147414166)) (node (node (lf 401425) (lf 68726725247036) (lf 401425) (lf 401425)) (node (lf 128104984289417) (lf 98966247473176) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 16980353229)) (node (node (lf 711652314142883974) (lf 3293455) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 16107044936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 43985364615176) (lf 1876195)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (lf 30239992635415) (lf 12396716465226540220432) (lf 1117024664621465768))) (node (node (node (lf 1122313) (lf 62129789599792) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 14228185172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 1794139)) (node (node (lf 10134659219) (lf 141304358887647) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 11274879016) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 14967070927)) (node (node (lf 101715631349909) (lf 3244321) (lf 101715631349909) (lf 101715631349909)) (node (lf 16174686377) (lf 136353804124246) (lf 16174686377) (lf 16174686377)) (lf 981897982156300482) (lf 59380406452260)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 14430150867) (lf 130857051963562))) (node (node (node (lf 1286289) (lf 132506789224625) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 17046757502) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 122610245066955)) (node (node (lf 46732801187861) (lf 17249067249) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 1026932878448541828) (lf 14967087321)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 56631493189671)) (node (node (lf 10805813401) (lf 1089553) (lf 10805813401) (lf 10805813401)) (lf 34638710399003) (lf 50583239802900) (lf 15906676941)))) (node (node (node (node (lf 1204357) (lf 13503521126143398363182) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 15301640197) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 47834326425623)) (node (node (lf 1433745) (lf 140754200363224) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 17248428193) (lf 14832853205)) (node (node (lf 30238247673875) (lf 3211529) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 119859250413626) (lf 7449600047) (lf 7449600047)) (lf 1035941177349128326) (lf 1153043565163249824)) (node (node (lf 4093911069) (lf 3211591) (lf 4093911069) (lf 4093911069)) (lf 103916265447573) (lf 16040730831) (lf 136904835916005))) (node (node (node (lf 1220741) (lf 17114718383) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 10201653272) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 999917328870719638)) (node (node (lf 1450129) (lf 140754468831420) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 116558433779736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 3615931174303144902723) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 117661971955796) (lf 62125695672361) (lf 62125695672361)) (lf 1486237360290627659) (lf 15504007363)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 252231819058266134) (lf 16174948557) (lf 16040960171))) (node (node (node (lf 79791760605864921497911300) (lf 132507192107217) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 14630838362) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 52232909905947)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 125355600674856) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 17114587351)) (node (node (lf 7969714099905612644488) (lf 3227941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (lf 12416622761) (lf 14698602707) (lf 62129722662957))) (node (node (node (lf 1679493) (lf 9445818464107209818288) (lf 1679493) (lf 1679493)) (node (lf 1035920284480454790) (lf 11275477032) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12819341489) (lf 999920078253867210)) (node (node (lf 83418980840616371656237060) (lf 17249050865) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 14967054545)) (node (node (lf 120407194837147) (lf 3309881) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 139654083887216) (lf 33538661834789) (lf 33538661834789)) (lf 15906611405) (lf 56631426072614)) (node (node (lf 1335331) (lf 11274616837) (lf 1335331) (lf 1335331)) (lf 279256166205571098) (lf 119311307530437) (lf 139104396091621)))) (node (node (node (node (lf 1335431) (lf 17114734831) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 47834259308566)) (node (node (lf 1695879) (lf 1153058409375531192) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 16107315312) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970829394080) (lf 121510733455565)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 1859683)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (lf 846777897163571348) (lf 14966972615) (lf 136904835915945))) (node (node (node (lf 73735) (lf 1974385) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 12080701492) (lf 125905692565667) (lf 125905692565667)) (lf 12685058221) (lf 16711885015)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 126454038577176) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15235326147) (lf 52232909938719)) (node (node (lf 252219172996694036) (lf 3227927) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 97318524526761) (lf 131955623329876) (lf 97318524526761) (lf 97318524526761)) (lf 13893214411) (lf 1876069)) (node (node (lf 2080595991) (lf 3277151) (lf 2080595991) (lf 2080595991)) (lf 31339772813353) (lf 6107603027) (lf 16040878283))) (node (node (node (lf 368657) (lf 132507192074417) (lf 368657) (lf 368657)) (node (lf 56628540153895) (lf 15436144742) (lf 56628540153895) (lf 56628540153895)) (lf 11732412989545260630046) (lf 414381199000682522)) (node (node (lf 7748434236364146507923) (lf 140203706269886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 7969822190145161560200) (lf 3309863) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405347) (lf 139652607492186) (lf 3691405347) (lf 3691405347)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 14698569875) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 811059) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 1187894) (lf 26940786663461) (lf 26940786663461)) (lf 12819308705) (lf 999919527894007962)) (node (node (lf 99516339626131) (lf 17249018097) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 14227767350) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 17248805025)) (node (node (lf 102815008776339) (lf 3309885) (lf 102815008776339) (lf 102815008776339)) (lf 33538930286613) (lf 6376005711) (lf 131407277777095)) (node (node (lf 6644080675) (lf 442373) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 121510599237781) (lf 139104396091565))))) (node (node (node (node (node (lf 286725) (lf 69826572574823) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 1089608) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911276699) (lf 990910679573217428)) (node (node (lf 385031) (lf 1728691) (lf 385031) (lf 385031)) (node (lf 31338833158153) (lf 14227767313) (lf 31338833158153) (lf 31338833158153)) (lf 12685090977) (lf 68725718605901)) (node (node (lf 117110136316053) (lf 3195139) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 16107044918) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 14832771233)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (lf 252230719546621972) (lf 6375989319) (lf 1071984270166999238))) (node (node (node (lf 873787397950718084) (lf 132507192058031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 11658617006051033448476) (lf 122609976631495)) (node (node (lf 1187857) (lf 8389361724) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 17046683665) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 14832804045)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 14630469704) (lf 12819226791) (lf 12819226791)) (lf 360328107062231048) (lf 6913024035)) (node (node (lf 10805813397) (lf 3244369) (lf 10805813397) (lf 10805813397)) (lf 34638441930775) (lf 62127843434569) (lf 1117024664621465828))) (node (node (node (lf 1237127) (lf 62129789829200) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 589831) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 136903762026649)) (node (node (lf 3422773267) (lf 8523595838) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 12913148743045081579550)) (node (node (lf 101715094462613) (lf 3277083) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879686313) (lf 125358687682646) (lf 11879686313) (lf 11879686313)) (lf 13893198019) (lf 59380406698052)) (node (node (lf 6375858207) (lf 3178861) (lf 6375858207) (lf 6375858207)) (lf 66524279136281) (lf 5839151123) (lf 130857723248810))) (node (node (node (lf 630813) (lf 141303419347153) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 16912449543) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114325179) (lf 121510733439179)) (node (node (lf 29139004497941) (lf 17249067257) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 140202699579599)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 10805829785) (lf 1106053) (lf 10805829785) (lf 10805829785)) (lf 136901614182553) (lf 46734814781461) (lf 16175177933)))) (node (node (node (node (lf 548883) (lf 69826572574767) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 14362386518) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 1761367)) (node (node (lf 647215) (lf 141303956185273) (lf 647215) (lf 647215)) (node (lf 252227970163589128) (lf 14630469649) (lf 252227970163589128) (lf 252227970163589128)) (lf 17248526497) (lf 12839352759550854397980)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468971) (lf 12482838586) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 17248755873)) (node (node (lf 4093878299) (lf 3293509) (lf 4093878299) (lf 4093878299)) (lf 103915996995749) (lf 14027448523) (lf 1071984270166769830))) (node (node (node (lf 303109) (lf 16040911055) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 1105937) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685107357) (lf 999917878962176150)) (node (node (lf 663569) (lf 141304224653533) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 10200989720) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 16980353181)) (node (node (lf 963853893275631750) (lf 3326223) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1450033) (lf 16643981384) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 15369789635)) (node (node (lf 14832345237) (lf 3178845) (lf 14832345237) (lf 14832345237)) (lf 34638307581975) (lf 14027448525) (lf 1117024664621449384))) (node (node (node (lf 40134926082057) (lf 62129655382064) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 14362001415) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148527) (lf 52233044189267)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 11745452195) (lf 116559507521576) (lf 11745452195) (lf 11745452195)) (lf 46734412128323) (lf 17114587355)) (node (node (lf 119307280490633) (lf 3277089) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855234388183685070992) (lf 138552827412566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3162479) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 14698586323) (lf 1941613))) (node (node (node (lf 1417361) (lf 9445818464107210014928) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 10200743953) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 122610245066907)) (node (node (lf 83417800140907063963435012) (lf 2105599) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 1026937276495052932) (lf 14967087313)) (node (node (lf 10404369013426501156891) (lf 3244337) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 837768498751226002) (lf 139653412798566) (lf 837768498751226002) (lf 837768498751226002)) (lf 15906513101) (lf 61029808136231)) (node (node (lf 10805813401) (lf 1187973) (lf 10805813401) (lf 10805813401)) (lf 34638576115739) (lf 46734747664404) (lf 15906676909)))) (node (node (node (node (lf 1335429) (lf 13503584177088541343790) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 52232641372183)) (node (node (lf 1695889) (lf 140754200363192) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 855787295642878112) (lf 14832853197)) (node (node (lf 47830433718291) (lf 3227913) (lf 47830433718291) (lf 47830433718291)) (node (lf 4058562945784431853606) (lf 125356808634426) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1035945575395639430) (lf 1153043565163184288)) (node (node (lf 6241394717) (lf 3227975) (lf 6241394717) (lf 6241394717)) (lf 101716973625493) (lf 13893198023) (lf 128108608659625))) (node (node (node (lf 1351813) (lf 140203773452495) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 11274616839) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 14564384981)) (node (node (lf 1712273) (lf 140754468700348) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1826911)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1486237360290619458) (lf 15504007331)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (lf 279253966913847318) (lf 1080978823360118928) (lf 15906660555))) (node (node (node (lf 684626317392527492) (lf 132507192107185) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 423388948615282762)) (node (node (lf 12013723795) (lf 140754603065534) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 14967038111)) (node (node (lf 7969822190145161576596) (lf 3309861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 130307766132901)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (lf 12416622745) (lf 14430134467) (lf 68727060930637))) (node (node (node (lf 1417373) (lf 9445818464106941382832) (lf 1417373) (lf 1417373)) (node (lf 1035923583082487942) (lf 12080021521) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12819341473) (lf 999920078253867162)) (node (node (lf 86321931657363) (lf 17249050865) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 17248805081)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 138555109113976) (lf 33538661834773) (lf 33538661834773)) (lf 8707854109071898132676) (lf 60480052314150)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 270248416591036442) (lf 119311307530389) (lf 132507057823949)))) (node (node (node (node (lf 1597575) (lf 16175194319) (lf 1597575) (lf 1597575)) (node (lf 24741763391523) (lf 16107217008) (lf 24741763391523) (lf 24741763391523)) (lf 68723570860077) (lf 51682885550102)) (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 16643981329) (lf 128104447402121) (lf 128104447402121)) (lf 1153025970560958624) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 3260685) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 6913040483)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (lf 828761849185206420) (lf 16040714439) (lf 136905372803301))) (node (node (node (lf 188423) (lf 62129856946257) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 442375) (lf 125906229436579) (lf 125906229436579)) (lf 12685058205) (lf 14564384921)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 1342104577880981547) (lf 131951596797976) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 252215324504653832) (lf 3277079) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11879702701) (lf 136353669906516) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (lf 31339772813337) (lf 5704933443) (lf 16040878251))) (node (node (node (lf 630801) (lf 132507191877809) (lf 630801) (lf 630801)) (node (lf 56628003266595) (lf 16107044871) (lf 56628003266595) (lf 56628003266595)) (lf 11732696719070832541726) (lf 423388398255423514)) (node (node (lf 1220629) (lf 141304359002353) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 1269787) (lf 3326247) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 8043744303020015894674) (lf 13429734148748914294828))) (node (node (node (lf 253969) (lf 679987) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 12482723857) (lf 22542605918217) (lf 22542605918217)) (lf 17248542905) (lf 1810525)) (node (node (lf 117108525670547) (lf 2105593) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 14362001462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 14832836817)) (node (node (lf 120407194820755) (lf 3162431) (lf 120407194820755) (lf 120407194820755)) (lf 31339638464533) (lf 7449747535) (lf 131407277777063)) (node (node (lf 2886000675) (lf 1089590) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 119311307415701) (lf 139104127590605))))) (node (node (node (node (node (lf 548869) (lf 62129856897103) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 972894631594852500)) (node (node (lf 647175) (lf 15168323762) (lf 647175) (lf 647175)) (node (lf 2066251531580122365960) (lf 14228267092) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248526521) (lf 68725718605853)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 16643981366) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768159698950) (lf 17248788641)) (node (node (lf 981886983952621714) (lf 3178821) (lf 981886983952621714) (lf 981886983952621714)) (lf 270245118056103956) (lf 7449731143) (lf 1071984270166999206))) (node (node (node (lf 1089541) (lf 140203907735759) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 17046683653) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734477227884572) (lf 122609976533143)) (node (node (lf 139273) (lf 68726725247036) (lf 139273) (lf 139273)) (node (lf 128104447385737) (lf 17046839422) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 16980353237)) (node (node (lf 118208171548823) (lf 3244303) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 15301640264) (lf 16040452263) (lf 16040452263)) (lf 40136872591368) (lf 13060754226330580041762)) (node (node (lf 12684894365) (lf 3260753) (lf 12684894365) (lf 12684894365)) (lf 34638307680295) (lf 62127843418185) (lf 1080992019110461608))) (node (node (node (lf 1368199) (lf 62129789829168) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 1105992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 16711884953)) (node (node (lf 5570256915) (lf 69826371108926) (lf 5570256915) (lf 5570256915)) (node (lf 11611234467) (lf 11274731560) (lf 11611234467) (lf 11611234467)) (lf 1613893) (lf 12913288357382577569822)) (node (node (lf 119309428007063) (lf 3178785) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833321) (lf 126458199326806) (lf 132503030833321) (lf 132503030833321)) (lf 14698537163) (lf 59380406698020)) (node (node (lf 10805829787) (lf 3244397) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 6107586627) (lf 130857723052202))) (node (node (node (lf 630829) (lf 132507057660081) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 16912539772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114325167) (lf 121510733439131)) (node (node (lf 46731190542357) (lf 17249067257) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (lf 15906480331) (lf 1892455)) (node (node (lf 10805829785) (lf 139269) (lf 10805829785) (lf 10805829785)) (lf 1116994424494424216) (lf 51132995510293) (lf 16175177901)))) (node (node (node (node (lf 548899) (lf 69826438291535) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 52232641470535)) (node (node (lf 9961593105864873607174) (lf 141303956054201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 252227970163572744) (lf 14630920282) (lf 252227970163572744) (lf 252227970163572744)) (lf 12416589985) (lf 12839492372788973043740)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 1153043565163249872)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (lf 103915996995733) (lf 14027448519) (lf 1071983720075411622))) (node (node (node (lf 565253) (lf 16040911023) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091067) (lf 972895731106496662)) (node (node (lf 1187977) (lf 139104127525053) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 963857191877664902) (lf 3178773) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62125695688749) (lf 16912449608) (lf 62125695688749) (lf 62125695688749)) (lf 50033081278531) (lf 15369789603)) (node (node (lf 14832607389) (lf 3195229) (lf 14832607389) (lf 14832607389)) (lf 279253966913945638) (lf 132505178595533) (lf 16040960227))) (node (node (node (lf 79790579942186610048679940) (lf 132507192107241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 14362402902) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148511) (lf 52233044189211)) (node (node (lf 12013707411) (lf 141304358756543) (lf 12013707411) (lf 12013707411)) (node (lf 12550791339) (lf 117659019165736) (lf 12550791339) (lf 12550791339)) (lf 55530505150531) (lf 14967070879)) (node (node (lf 119309428007061) (lf 3178789) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 130307497681093)) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (lf 11511025036863824265240) (lf 14295916739) (lf 68727060930661))) (node (node (node (lf 1679505) (lf 9445818464107210014896) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 10201735192) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196232862) (lf 122610245001371)) (node (node (lf 83418980732527781374738436) (lf 17249050873) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 17248805085)) (node (node (lf 87421711769747) (lf 3309873) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 60480052543558)) (node (node (lf 1319069) (lf 10200743941) (lf 1319069) (lf 1319069)) (lf 279256166205636650) (lf 414377900465750036) (lf 16980484301)))) (node (node (node (node (lf 1597573) (lf 13503584176538181550126) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 15435874309) (lf 15235113123) (lf 15235113123)) (lf 33539064504365) (lf 51682885648454)) (node (node (lf 1302663) (lf 140754200232120) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 15436226662) (lf 97318121824393) (lf 97318121824393)) (lf 1153025970829459632) (lf 16980353243)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 1035945575865442438) (lf 1153043564894748832)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 14966972619) (lf 136905372803303))) (node (node (node (lf 1613957) (lf 140203773452463) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 11275395112) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 136903762043093)) (node (node (lf 1204243) (lf 1153060608667254972) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 31337759301653) (lf 3162391) (lf 31337759301653) (lf 31337759301653)) (node (lf 11216124826914795126800) (lf 125358553464916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 113813212455107) (lf 1859779)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (lf 279253416822489110) (lf 1728595) (lf 15906660523))) (node (node (node (lf 756683911430455428) (lf 141303419363561) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 30239724216359) (lf 15301927012) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 423388948615282714)) (node (node (lf 12013756563) (lf 140754602934462) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 131952670539816) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 17114587343)) (node (node (lf 7969822186296669536392) (lf 3211559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (lf 16711622837) (lf 14430134419) (lf 68727060930605))) (node (node (node (lf 1679517) (lf 9445818463007429755056) (lf 1679517) (lf 1679517)) (node (lf 1035923583015338118) (lf 12080783412) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 17248542909) (lf 999920078253801626)) (node (node (lf 99516071190675) (lf 2105597) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 12482723894) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 14967054497)) (node (node (lf 120407060603027) (lf 3195197) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 139654620758136) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 495452590436827174)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 279255615845777434) (lf 121510330785989) (lf 132507057823917)))) (node (node (node (node (lf 1335443) (lf 16175194287) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 16643981317) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 423386199232135190)) (node (node (lf 1695903) (lf 68726792364093) (lf 1695903) (lf 1695903)) (node (lf 101716705222821) (lf 16644186232) (lf 101716705222821) (lf 101716705222821)) (lf 1153024871049330848) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3293453) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 6778806339)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (lf 846776247694688404) (lf 16040845519) (lf 132506789388457))) (node (node (node (lf 319495) (lf 62129856946225) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 1105974) (lf 99517413531813) (lf 99517413531813)) (lf 16980091061) (lf 136903762043033)) (node (node (lf 5570207763) (lf 69826438225983) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 136349643374616) (lf 96218878664867) (lf 96218878664867)) (lf 14161600707) (lf 69825364451359)) (node (node (lf 252219172996694024) (lf 3162395) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11879702697) (lf 138552693194836) (lf 11879702697) (lf 11879702697)) (lf 13758980291) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3342687) (lf 6375596059) (lf 6375596059)) (lf 66524279136309) (lf 5704933395) (lf 16040681643))) (node (node (node (lf 237573) (lf 141303419347177) (lf 237573) (lf 237573)) (node (lf 56628540137507) (lf 16107233392) (lf 56628540137507) (lf 56628540137507)) (lf 11732696719070832476190) (lf 122610379350227)) (node (node (lf 29138736029715) (lf 17249067261) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 12080037940) (lf 4094042157) (lf 4094042157)) (lf 97926681115943859833552900) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 3162411) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (lf 3984911095072614334532) (lf 8707908163813707907236)) (node (node (lf 1297054836638056464) (lf 57349) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12416524441) (lf 1744981) (lf 13429788193594314162220))) (node (node (node (lf 385041) (lf 6577340466) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 12483436602) (lf 26940786663433) (lf 26940786663433)) (lf 12819243169) (lf 51133398294605)) (node (node (lf 117110136283283) (lf 2105585) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 14630469686) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 17248788697)) (node (node (lf 120409073901723) (lf 3211583) (lf 120409073901723) (lf 120409073901723)) (lf 33538661720085) (lf 5302214727) (lf 128108608413863)) (node (node (lf 3422871587) (lf 12482723845) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 121510330671253) (lf 139104127590573))))) (node (node (node (node (node (lf 286727) (lf 62129856897071) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 990909030104334484)) (node (node (lf 385055) (lf 2039929) (lf 385055) (lf 385055)) (node (lf 252227970163589156) (lf 14362001425) (lf 252227970163589156) (lf 252227970163589156)) (lf 12685025441) (lf 68725718556749)) (node (node (lf 6641530511650192507012) (lf 3227907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 16912449590) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 17248755921)) (node (node (lf 1286173) (lf 3195205) (lf 1286173) (lf 1286173)) (lf 270246767524872212) (lf 7449862223) (lf 8781695141208057757862))) (node (node (node (lf 73733) (lf 140203907735727) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (lf 12685107381) (lf 999917878962176198)) (node (node (lf 270353) (lf 68726725247036) (lf 270353) (lf 270353)) (node (lf 128105521225897) (lf 92369177608216) (lf 128105521225897) (lf 128105521225897)) (lf 6644342851) (lf 14832803997)) (node (node (lf 118208171532435) (lf 3260687) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 15435874376) (lf 16040583343) (lf 16040583343)) (lf 43985364631560) (lf 15504023779)) (node (node (lf 14832378013) (lf 3293521) (lf 14832378013) (lf 14832378013)) (lf 34638307680279) (lf 12396576851988690042896) (lf 1117020816129425576))) (node (node (node (lf 1630343) (lf 508967238280806448) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 14227767303) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 1117012018962530456)) (node (node (lf 3025491222364862709779) (lf 69826371108926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12550774955) (lf 102265856147496) (lf 12550774955) (lf 12550774955)) (lf 46734143692867) (lf 14967070935)) (node (node (lf 88520954912905) (lf 3211553) (lf 88520954912905) (lf 88520954912905)) (node (lf 16174686381) (lf 131955757547606) (lf 16174686381) (lf 16174686381)) (lf 14698504387) (lf 55531914428452)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 6107586579) (lf 129757540335786))) (node (node (node (lf 9887797121271134814212) (lf 141303419314385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 121510733373595)) (node (node (lf 46732801155093) (lf 17249067249) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 119858847760436) (lf 11879686315) (lf 11879686315)) (lf 954875284410613892) (lf 9371950412022486253726)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 61029808365607)) (node (node (lf 1319071) (lf 1187845) (lf 1319071) (lf 1319071)) (lf 1531963) (lf 50583239802948) (lf 16980484325)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438291503) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 52232641470487)) (node (node (lf 1302673) (lf 136904835801273) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 15301640209) (lf 97318121824421) (lf 97318121824421)) (lf 17248493745) (lf 12839492372788972978204)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 117660227125306) (lf 7449468967) (lf 7449468967)) (lf 963883583311200390) (lf 999920078052524192)) (node (node (lf 2214830101) (lf 3162439) (lf 2214830101) (lf 2214830101)) (lf 99517816152213) (lf 14966989007) (lf 132506789404901))) (node (node (node (lf 1122437) (lf 17114718415) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 10200743943) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665325) (lf 999917878962077846)) (node (node (lf 1319057) (lf 140754468831452) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 10201137176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 963857191810515078) (lf 3195157) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695688745) (lf 17046683720) (lf 62125695688745) (lf 62125695688745)) (lf 1486230763086635074) (lf 1892579)) (node (node (lf 8117414157133615939732) (lf 3244381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279253966913945622) (lf 16174948559) (lf 16040960203))) (node (node (node (lf 79791760533807327459983364) (lf 141303419363565) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 51133398278171)) (node (node (lf 14161191059) (lf 140203773386943) (lf 14161191059) (lf 14161191059)) (node (lf 12550758563) (lf 119858042454056) (lf 12550758563) (lf 12550758563)) (lf 55531042021443) (lf 14967038159)) (node (node (lf 6789122479188201341064) (lf 3195173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (lf 7315497035) (lf 125909316706469)) (node (node (lf 12819095707) (lf 3244399) (lf 12819095707) (lf 12819095707)) (lf 11511308765289750265880) (lf 14295916691) (lf 62129722662989))) (node (node (node (lf 1286277) (lf 8892402629997261095088) (lf 1286277) (lf 1286277)) (node (lf 783718705347707014) (lf 11274616849) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819341497) (lf 120410684874907)) (node (node (lf 83418980840616371454885892) (lf 17249050873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839556) (lf 14967087265)) (node (node (lf 102815008792731) (lf 3277113) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 138554572243056) (lf 33538930286643) (lf 33538930286643)) (lf 15906480325) (lf 60480052543526)) (node (node (lf 1319065) (lf 10201636888) (lf 1319065) (lf 1319065)) (lf 279256166205636634) (lf 50583239688212) (lf 16980484269)))) (node (node (node (node (lf 1204359) (lf 16175194343) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15436128358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 51682885648406)) (node (node (lf 1433735) (lf 136904768684216) (lf 1433735) (lf 1433735)) (node (lf 128104984289447) (lf 16107044881) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829459616) (lf 14832853149)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 131953878499386) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 1153042465383121056)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (lf 846777897163571364) (lf 16040714443) (lf 132506789404841))) (node (node (node (lf 1105927) (lf 9372026984762097385646) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 119311441764505)) (node (node (lf 1543675923) (lf 139104060407996) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 69825364451415)) (node (node (lf 144128933447761928) (lf 3211543) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 11216124826914660876304) (lf 126458065109076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410416455883) (lf 1859747)) (node (node (lf 6375612447) (lf 3211615) (lf 6375612447) (lf 6375612447)) (lf 1515577) (lf 5839167571) (lf 15906463915))) (node (node (node (lf 237585) (lf 132507192074449) (lf 237585) (lf 237585)) (node (lf 56628003282983) (lf 15435874311) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 423388948615217178)) (node (node (lf 14161240211) (lf 1153061708313116862) (lf 14161240211) (lf 14161240211)) (node (lf 4094009387) (lf 136350717116456) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 17114587295)) (node (node (lf 7969822190145161576584) (lf 3227943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959873587) (lf 138553095848026) (lf 3959873587) (lf 3959873587)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 14698569923) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 811091) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 442385) (lf 1384489) (lf 1384489)) (lf 12819308721) (lf 990912328639266970)) (node (node (lf 117108257235091) (lf 17249018097) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 589878) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 14966988961)) (node (node (lf 120409073885339) (lf 3277117) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 139654889193596) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 128108608643271)) (node (node (lf 3422855203) (lf 12080685108) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 121510599237829) (lf 139104396091597)))) (node (node (node (node (lf 1597587) (lf 140203907735783) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 16644087928) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 122610110881991)) (node (node (lf 1695919) (lf 8389492828) (lf 1695919) (lf 1695919)) (node (lf 97318121808009) (lf 16912449553) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 139103053766861)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 14227767368) (lf 12819226795) (lf 12819226795)) (lf 43985364631620) (lf 6778806307)) (node (node (lf 12684861595) (lf 3178833) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 136904835899561))) (node (node (node (lf 581639) (lf 62129856716849) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 12482723847) (lf 125905692598437) (lf 125905692598437)) (lf 16980091053) (lf 16711885013)) (node (node (lf 1812127763) (lf 8523726942) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 15235342531) (lf 69825364418639)) (node (node (lf 252219172996677640) (lf 3195163) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132503030849705) (lf 139652204838996) (lf 132503030849705) (lf 132503030849705)) (lf 14698520779) (lf 55531981545509)) (node (node (lf 4228112407) (lf 3195235) (lf 4228112407) (lf 4228112407)) (lf 31339772715033) (lf 6107619411) (lf 15235375275))) (node (node (node (lf 630789) (lf 132507057856721) (lf 630789) (lf 630789)) (node (lf 56628540203047) (lf 16643981319) (lf 56628540203047) (lf 56628540203047)) (lf 12819325103) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 17249067261) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 32437673615379) (lf 3195179) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 16711622825) (lf 51132995625029) (lf 16175177957))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 31339370061861) (lf 589841) (lf 31339370061861) (lf 31339370061861)) (lf 17248542897) (lf 68725718605909)) (node (node (lf 99516339658901) (lf 3162371) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 15301640246) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 14832836769)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524986916) (lf 6375989323) (lf 131407143526599)) (node (node (lf 6644097059) (lf 12483338298) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 990910679573217476) (lf 9298240007367613317292))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f41cc4c4d8c6e3132678c6cf0e19324e40b878297c3208c5f04b7b9926322c5bd8cf113e933be40088be99d3040c3208152992733a45bdcc93141200144f68c77140a19045bd8ca8992700144f6863b1916324c4fa8cef19e30ef44fc4cef99d2324e087802d00522dec6498a04991b069c2b88c8c96f733bc00289ed021e279c4ef802502062dec0a986030c0a069c2b68079047a10e41cf4cef800a27b41db83d719d133b61a182b499d720843c14cc5998a33a666489f499cf1f2c3ac4ce5896617fa671c36117713386127878c998b331400289ed19c231dc3208a0499c300144f6863b14113316670800513da043c4f389df004a331463b8a05020605540a9805516f61814301867b0ada069c03c823d073e104c22188a3144133160878a0919c633145024ce3800a27b408781030b92054c30186ef0c55338600283d313d9337e38c8cdd849e1e1266ac8b311620e640d58b90999f0f8444a4ca387b6225264ec72f0f05322e50e8c8b000a27b45f7c3e117dd2f6e40c8bda800b333c0024c99811a116461ec92713a225fa4bac9db12e930ce3f088ae982713ec3b649e58e522212002c00513f2304c50e83c91895001600289f8934b1f7c3ad42858af23262002c10f1826287466a8005144a0f0c5048029004e04fc0ed828492170f4463d428598862814368802d0052009c66e400593ea3354002405d87a230f2002c0270052304c50e83c3022a04fc0ed805f00ba2794016800513ba0a1446088c30b0e07744a2894b1202242c490898f134a327461985050b52328a142c02b004e11241d5844f13fa109c24c849706560f4414249b593b226d266ec5eb0bde28042da867b0c621c4c27885a10a41336e1678cd996fe221266accd511d6289266bc361084e0e5a66ac0270052304c50e83c3027e045402e89e5005a27740ee88fd128a28644808921193a230445f8455011a160c2bc8ca2993b27944ee8c9c99a70f441a48492925726f4486c08d121a24aa668c41907dd304e6098ccf823227e2666cc1913f9328644087c2992317446484c139412328450486391825332e43d85ea982723ec6094cc9989627e2609cc9513ea27e41a78c12998f12cc2884cc5805a00a46494cc3886622da660c17f082132fe3f98078997b10f44594cbb901a22fa65cc7cb114132de3f98874996b1fdc6464cb389f632c64018caf8e361db2656c4fb19571c6c3b84ca998ee2812653c71b10061dba652c80f118120ce371883311a1328e2908a0099430edc47d8c8e993f0c8c0504c9d9012202c0464c9b8f2a224264cc57b117d325e1ef8c8e992b0f5444a4c938bd6300c2da8a0d19231b1c3154c13805600a46098894991f18e444a4c8d8ff201e2645c8fb143924f64ec893c9913230c2c388c0990f02340b48923127f276c49f4c858f9a2fca641c81911a5320622488c298ff18542c288be98fb202445f4c7b8692126a142c28513e131e6219840a98ef00b40148c6e98eb1b54639c82f11a131c6272807898df16dc2f54c6d8db231ae2a2867898d3137c2ff4c678ffa01e2632c8e518c71e641ef889298c31acc45f4c5f903e234a62ec6ad115d316e31c8c5991f6224262bc6351129300e01680291805315631a889098a71e4444b4c518d66230a627c3d5112531362e4862c989700ac0148c49869e0e0a623c46317193116359862a9887172431986d10c55310660b89f4987f1b743184c3393ca277446188c10b0e30ca61ec349093930d62e58c34987720644684c398a8e19e261bc6ab00f130d634886729867203c0464c3187be0d241594c2f887e01e2616ca1118462852615c8ef112930a61ec8896984f200c4604c238e36308a612c7cd1421308e016802b0e8d308627c876c983f1c6c3a34c1d93ae255a60dc8170f0930661a88c17805600a41c14c1587aa225a609c3d5070627d2608c7911121303e3f388b0981b13fc30a85870ed9302e1ea8c0991f2224a603c9251327275c4c94c058b7e1ad427f8614980716e42f54c01811a2484480894503b92ffe21e849c97fb23dc448496393a2258a5fdc35108320dfa5fcc7210b8221f25fbc56d00f12fd626a874697e71c6c3a24bf191c62fbe322889497db1f4c3ea806697d713942fd839d087610e403c4bd58ac62f525f4c5c90c6a18aa5f3c75f0eb615bc3fa807897cb1d7c3ad856f09cd2f762cd8bdc97c70b3c3e44be1904202825efc8170f912f7619380a097b723844684bd98aca0bb403c4bd78aca19da5eac565115d2f4e44183fd0ce52f4608e811b17112f3e06d85e8979b0dfc5e5c2190ec12f2623586e511b12f1e0bf8672978b04641d74bc389aa179a5e0c25907592efe2b887c0977b237c4584bbb880222125dcc72f11092ede481800e976b03842f44b93801e08a45c94bb38bb2175c0114bb18d3e01e25d7c43717212eb61b3836900452eae3e187c905f2159403c4ba988c610225d3c831105e02825d2c9231747019c5d0c905122d2e7e48080e1173b23fc0074b9b8e6a151c3e34b998e6a1cdc0114b9781d22e560078b9380ce23fc4ec891497231fbc3f68078971f151436f8670971b0d84213840a9717113c4604b8984ba097c5c3c00f011a240c4ed8922970b24145c1c92301192e0625c84b50f812dfe2e985d500452df6134878896f7220c2e685cf0206008c5bcc2330735) (ReplayFast.packedGroup 6 0x10f453a438b93d628b44588761071608ec66c4de597862a426bcc4fb195d349667787828afb15f454e864514da01b4034863f0d622a1437e867b1af22ffe05880af07aa2ffa2edc01d0042176a2bec6fd0dd201a4036867b0afa349454286b114f22a3435b8aa50d721ad42df85e71bca34c46f3844911ae20046f486131bd70eac3b94de99ade18626f3ca290146279c6f3861907660ebc27e835b1711379e51480a313ce184c54084c717a21dc443c83ac9b9f24940464d25951a15f435b8aa50dfa1ba433d85f70d4a2a8405980b11a4a20646e888709a4b2a6444f87cb0f9a2a4439487590ec234944684d8b89f61862692c88710521ea41518d248afb2a342df86fd1452028c4f3867b0afa2a943298655117e230c30a8617062216140df84a9011a248c4ed89171332362c54286a51542373c44f88a31532062c5f64d8b8bce15342974d858f1e1d62698cd311b1629d22beca8d0b7e1bf437480af015a19ec30a8617021e15f43528a851ab2179c06d8d85029e2a0428b88d111aa200440c8a9910861f2c23788b09b0b3614542457d951a16fc30a80a313ce19ec550889f1146194c32a854f03160b942be84a9132f019c48a89d9132e14ba6f2ca951bc720a44684d6b900235aa6f0c79d14e1377e254852e9bbb20044384ddb8892124a6ebcd13110937560478a2d020603f40944dd39106151c5cd84070cf137463e5889e9b6f0b3c2084b99945a27ac5cc48cd844e29c2456c5bf1ae11ba66e986e9153a36dc550867b119a118c53e8dbd114629d420983d51159371e31f8894919b374c3748a9d11ca02c405788cd0931354e3e5875a919b104c6db8aa1114b19ec45146e994f2374454488a5153236dc55086e914da374c359867b016202bc6b883c3023221ec2df8dcd1146227c1d78a8d1522104c3e584490cbe354a456c0b1015e124c466849c8dd3371c45680af015a040c1e986e902b1371e53a8dd30cf636dc5508dbd14fa118c05880af0dda371a6a9c4990e5223243e048a59ba623a46db8dd31ba22a2433d88a4915302cc0588dd4914b2a8405980b1015e29e46eb88a909361274467841310e21f2c45248a9816202bc1db83d314da04644548413093211242318d5314f9375e55080b3016229d46eb88cf08c621c453e87cb1bb310644534dd7954202c40578499082622a605980b111521f2c40c88709bab20644394dd39ba222b4049808f0d221b9a6e8c6ed0da236dc5508aa50d6619ec6e44dcf816602c445f889f10021f2c4384dcd8f9a227a6e5c71b1a7d372605880af118611246e3cd7d0931371641b87c09b870d842054dc1816202bc46188a30892104c2494dbf820605626dec419114536ee224849a9a4b02c40578d25114536e640188be9b6f1a944564db5869e0dfa6d9c7cb1161358e2788d629b5b036c6d64db19002234a6d7c0fd073936b626286049aeb089c5f948ad9aea1b444564dab844e1d1a6d4c7bb0821369e31e8ca29b4b090415a4da3816602c443988ab10dd36862058a7c9b3f1cbc54a4d9d8f961d0a603cc070119366e5d688849b33039c1c14d9784b21dba6cacbf515013636113837e9b13089c3a448ad954a363453a8a79069e35d43638a8d0dda362454286b30cf602c40578d95115a320424c4d958b721acc6c9c65310fa22fc295871910021f026c8c72f0f8136363768d891b1a2a926c7c7e11161363635980b1015e230c224843d0931362e05880af076e2ffa6c4cd7500da01a436386b09b0f16dc6934d758dd235d26bfc727110935d65428a891aea1acc33d8d7f1b0b29b46c1c5b71b0335c453c4d7f815e02b40a880db1ab135f620988a29af7109c2364d79973a29d26baca850d6635d26bbc82911a535d60878a891ae716dc30b4d718232185a6b7c4fb150135b605980b1103235ae3f088709ad319ec3894d678d961c4a6b2c5b70bcd358e400876c9ac317640c04d5f900223426aec413116d356e1ec88929ab316dc2f44d57878629e26aac6951165236e46d88b09aa70d5c1d74d5189f61dc26a7c449089e12646a6c42d14f9352e26987429a93132427985249a8f17044804d4591e222ba6a1c4c50c0d35063e588b69a7f09643b84d3d8b7616f45ca4d3b86c60d940114d3980d227ac1cb839f06ca042269bca2913ce028c06f80e517292ede31a8a8109aa2a12481c9db1205241648284cf176d2e965d2808c9a6b046430c4d33869e0eba698c3bd14f134be07183809a5b039c6374d2b922a019a694c6b30e252e762db8d22970b2e1448b490192022e72693c4fb0c293496209849c9a47039c2f44d2181ce0e0268fc4d50e8531b62e88c6c9a3b023440889291376274a68dc6830d0a019a68cc9d9132d345e25a856109d934562e5867298bb23cc68a8c2f0fee317268ac8b311621abc65a4cb78b6232da689c0d3025130be2208c2e9a2317442e486b09a1f208c13687849a1b343435487fb115d34366338d089a1707b435587109a1322bc45886ab185d341e5ea854899d714346754d058ada139a681c56d09d93406411887299f702bc0598a890c721c525d8ccfb0ff61ff45d84cff8e4e1d7a67eccfb0ff21fdc5d8cbb100f211044594cfb915e22c421f8bb099f30f1467bc04b027d33d60e381d309312ec63508bb0998b0f74645c1ef02ad2dee6458b7b13e233141e089f899e7)) (q (ReplayFast.packedGroup 6 0xdfa740c24119ad39fe3e6884511420cac20984949bdb071c2458dec87d70da41f54e7d8db62362738ce710ed939ee3d088929cf31e7c4494e778826228273ac7cd114139ce2df8b329ce321dc30c4e6f882210240cf8baa9cdb0edc1de8ae3084e124a735c7cb109539a63e587c29ccf1dbc3b988790c260ec265fc7f5197d39961de8af8931f27644c74e638e8a1d2438e84d89cc30d5c22783ee9cbf19c417c819f17aa01e272ec4fb0c35396e22b8e598d82230a72bc6af0d5a01e261bc6a9186d39562bb86149ca70e6c1cb81a902112f965f28e51806a1d7a727c71b1a3d39363d08d5a9c9713545914c9f846a1d6a470c045193d236e3f0881911c2236a722c031006a18126b6c5d10ce523866b688e111a2234c37186e51c8939261a8834f15e9391e2e486350c053916232843f088211c405089e3196a01e4457856910e135b64708d6c9c8729840504e4183a618c271fc9d9124138f601880350c0d38a65488629071619ec71449cb93b2272a71dc08d023e249c4e8893a9c730e2c34d86291c6719ec7194e3586a20dfa698c8df1a6138ce5488a850b6e179c26a8a8087130e2c34a83889c631a441c5438987161a44550862907122a5437480b3015e19ec54285b711f61c543228a6d150213ec7188a991c661db439087231c6938de20988a69c6b179c2f4889f09a21f5469b4e339002200c4688aa49c6316dc5e18a91016602c43cd8e2f8fbe21d2715c66311090e2654086290dd20e2c3488a850b6e38ac397867b17862a4447d80b3015e1c543228a6d112627ac51685e90bce039c262838914e938b620388849c570e2c314867b0f222a44714ca810d222a14713c5b717853896309852687131d7c1c4823b17662212711c43d0739388647288d49c3b239444a4df191f2326a6d5c8f9192918a63148a9d0dd223ec67d477f90f617a23aec71b1b5518a6544877f0c5238845528aa10eba2a6405980b1015e19ec6f84e15816602c40578df1913e228c3e5841310e220046e9ce1d1181368e05980b10f96388a314c75d0c5135ae07e83988eff2a243ae8a991c422a941c58a790ba21ba43bf86270c6238544798aa51ad623023bfc38b1c421d7454c85d10efe0e2c55286e91b4620043f08a9509e228b4049876d0e322e2c44285111ba629f26d1ca9509e20e2c6d188ab0fe235ac6578a909b47024403589eb145a024c6d187350a21368e44287c10f86151c1098df08eff0e2c2e8809100d627ac516850b0efe22145d687e1102e1f0c10982d08eff1ddc3bf8da29c47205c4384e218eba2a6440c86e90eba2a6470fc8e911a11d761c586910eb9387622484989c371efc2084e199006367a70bc8df11a938562248a79016202bc2278a7d085a124c0a28dfc9c270904155475d87161a543ae4069811e01a4707c0d50301380607385ee8ebb2a14700838b0dd219ec55086fd0c762a045368e0f152a29b454288870ba202c4057808f13d628b40368a7907861cbc44f88a31b9a1f2c2098a911c2234ec2738a75069e039c1c18219093a1d743c983e49c23007c28581290c61383e1c585d10dd2023c034867b1c162a443948a791c1e29d4708836106ca34ec0c08c389c230e2c2e888849c1f0f0c05880af069e039c6de838114fa104c24c844908c6309c5524e0b8e361f3468f4e0590021f0a700cdff15420e2c374867b1c02381454a85d10c4e142c53c872f1c160ef469d8a749c1b13542f74e0b8e5e043c53c89eb145a228c2098d3b14ea36f41a78a7d075e2eb422484091bfa0b3c09180229a7727ac5168d3b1109381e1a68bb89c0b38046ff8aa107161744374867b0c4e38147038aa49c1323ac4684e078dd202cc05788eb0e2938162788a79016202bc40188a30ee623045c5841304b2112453e8a711bfa380e1ee84929c030e2c2e886e90c5537fe34a838a9bfb023c5168ded8252344c1f5c0d108150e2e37480b3015e01a4036838b07d637b435843eb8d4a0faa466c8cd070537e611383829a9f353c53c4d6b816602c46b54d4f816202bc6a74def8a921f021f5c3eb15220e2c37480b3015e1c5447e8a99154219ec6e64dd582a229b26d2c2690f0918a647e8a9887d70e2c37480b3015e1c546d0838b1bde01a403686b115420fac2e486e9016602bc38a80b1012227ac049867b1176369454a8dd5113e228c3e5841311fa2a6441b88031182112439487c10926152400f84b5097618143148143020d375633d86e91b4a1724313862b0b9237e42598dd50c0937e651680930a2136962e48aa10c4e18ac2788a811bfa29d46d287931bf229c26fec5c90c4e142c4f58a2d1b7a29f45d689e49b4b02c40568df914e20f446d24df98b9237e42e480af015a37543028159098a29b46fdc04b0a4937e61e98dd514da18140258df7898a14926fac801118137061b089e487d71ba4059838b015e1c541f58da191d62a926c9c8fb15390fae544838b1bde2a3455086e9016602bc38a86b70cf637042428a891bde2a84546867b1ba21adc2df8d930caa230c1a6815b08920fac6d04df386c222126f8cbad05a137be1c586e9016602bc6f6c8f50e2937a61b288848afb1724313438b951a01a4036857d151218cc35886fd0cf618cc5428a810c7629b42dc8bc307162a426f3c72704821e4c3af438b8b721f9c3948d2314ea0e2c26285e699b3) (ReplayFast.packedGroup 6 0x202c41d8bad0a722cc4367850d0b3d38fe71f808c9db32e9c1f58a49150a281c2138495092e0cac19e83431092212c5c6880110061f2c0e2819b166e028403c872f1dab14e43e04ba7967e0fac57c8ba707ba2ac476d8b311daa16fc5998ed78d96235276acd710d662352744c4fb1ce136c67368bec974f0fac57c8ec116763b5c57183bd1db62cc474a832b067a0d0c744834f150a281c6d88849108a16843e58ba71d4f3a9c59e4ba78f9629245428a070f9a2cd45d381e71da92e9e3948497082610ac1bf807904323b645d386d70e263b762b687609d2b0d3c5248a85140e125424d841303de0dfc55880530432046474a82aa9db71b4446a4ed98e521f042b087609daf0fac5248a85084e2e3424a8497038a0cf476ac0a10daa23521f5c3eb11fa2ce2746c2e306fd2e8640d80a089bb149c29484a109b92e1621088a28c970c4418783ac87d72be47608b3b163e09dc5418a05148e0fac1db83dd07a22ac4571834f0c963a345988119075e0ec422a8457049e23d459e8e6d1da622fc5d086bf170a2fb2769c45708aa046413b8a83148e200c4048b37011a1cbc75289270f26274459a894b0f9a07745d64ecf8e5e1e32746c64b163e0fac1ee8ab115f20f44571834f090a0edc13b8a83140a291c47a8b3d1b362456460845508ae2e843ea8e6d17da245448b89d913b624844b4808d0666168c4244e6d81c610841c04d9b9492281c40088031d8e2cdc14c8e8d0e5e1e342858d9a9ccf08fc16382fa8c9723ac59f43eb95f23b0459d82771506281452388eb167e192c59883eb11ea2cf472d88c1117e115435f808d124624844ed89d9122e259c76a87cd17da2cd47408ae31bdb0d3c1de89258842346c45143eb95f23b0459d8b1f0c962cc44758b3f07d62a0c5028a47150a281c400880b1006202459b872f11ea2cf472d808d1246276c48b89ad124a0cac1a18ded0f961f345f687c1166a061c740807915c615841a783bd08423a0c3b14ded95062814450884b113e06642d2868b00ce1adc2df82e1083e185457185171d021d2459a492595062024523880b15f23b0459d8e5b011a248c4ed89171006281449281ef092639b420984271142228c5718bed069e346e0cb8380924b09dc5248a83148e2a145038ab100a604641e182b3124a093c6b8887b0761192e73383eb11d62cfc7608ec70c162cec57c8b1f04ee29245418a05148e281c6f687cd0faa2cd47408ae3069e0ef446088bf08aa115c3258ecf065621242d1808d1246249c4ed89d1122e26e45f686c30842346c451464b8d661f3459a87cb14922a0c5028a85140e104c2158429114624741bf80790cf607c40fc821916fe21f43b1864b0ac219c45994ded87d623ac59f8ec71bda0cac4224ded949239dc6f64ec794922a14503880110062cdc39787830f0a1434285826b04d2028401186d303ce05e409381d887d70fac733c8f5167924763ea88a306fe0e04116819712a624745f64ba19142210c7638421083e16945d04bf980ce24764dd891c87d73b044758b3f16762be458f82771506281452383eb1662396c76988c1117e115435f808d124227644b38ed50f9a2cd4740879315c62cdc1a783bd09f62fe47338bd11ce13b56450884505ba0cca769ce5b04ee2a0c52388011016200c4048b37011a1e4c49189270e5e2cd44ed89d10f9a26b44a588a1113e104c0cc81dd175a2ac40f7849306560a5c425878d0b4a13c43458ed18d6e3a1e2df8614975b04641e1813d124a186c30b8519092321dc3a143eb91d62cfc5d68ed10656124424482a907d61e4c59a87cd10890fae7608b3b10722be413b8a83140a291c5038b370f461ce47408ae31d0e2ac431d8cc502b20fac42488bf021a168435981ab0e1d3b4676088eb167e2eb459d8af904ee29245418a051bda104c213848b15c639b41a788a111460dfc1c087cd0faa065c59a8bed0f26246459b89d71d2225441164ded89261be438581ed03de079c6f6862b1d1e220c2054bad94922a14503880110062cdc3978cdb1d9e0cf414b878d0a1a142c0508bad1cde102c16781790045336e5248a85140e10ac5d583fb19b53b3e74684930df21c2c0f78ded0c553b3638488749d9721b42b588729d933a045714ec7908a228420f83329d8b131428f4ec187be23ec44988fb1d822cc458f879f0f321e8459a8b37167213ec7628cb1167d3b1646a86b309f618543658e729d870d3c08c83bb07613b0647d8c969d7f1e7c44b4ebd83da126275dc71b1669240e481800e931726ec4c54eb98ee6043c278862e9d6f0b341944eb586662e860338ba112d1328665084089313275c4c44eb386060c041d64eb1859a0bea757c41308113ab62098e8581b60e024abc4951d0a0ad2492c6c1117a02341d983af124a0d644eb895704c53aae4ed89869d5310b44584ea7885a30dc45a4ea5900222f430d84f10f0d3a8e2bd884a9d43083c10684089d3f1f2c74ec7290eb53a6e08c8ab09d330ba42044e979052236274ac24f07613a4e4588b3c9d0f0ef44018e91069e230422b84551d0d3a4612e87230edd3a3e648862b0baa060a61ec805100e023461e845c9b67200c73f8b3d085a12541958db310893a364418b7f1d170b3c2044e8986922ce2743c803108a21243ea8285011a248c4ed8917129e2fb411680e307053a162098e838432))) (q (q (ReplayFast.packedGroup 6 0x982132c03d04c9140601f85008a0b00fc2824503807e140a26dc02d09b5136601684d88b4f02ac2d3404f804e013a026c027009903c601480f08b5302ac2d44051804e0142075c02901d534161ea8cd69a070f447404bff91de2ffa663c047198d335601a8d0497c300d46814bdd8086344a287c0470a1d144e02385128a2b011c28a4511808e1442275c03509d5015602080548b6702cc2d941078062041a085c031021504260188108821b00c4086434b81620d2a029c04100a52ece0238bdc8253010c094412d808604b2095c043025509ce022827284df0114137412f808604ba273c03509cd0936019824c84e301141384275808a09d2276c03509d913a601a84e889df00d4277424b8066092a123c033048d09260198248848b00cc1224ba7806a345a47fc71b0e421c8c007822d11fe27644a64b7f8a8a19c214cc42d1aa90a4e1498a49150a117c23080a1174e366c14c834917c21e5c439858d19390a666cd8ba705262be42318b3f14922a1422f8461014211245bf83df07ba11e41e88ae3069e23041db88010e5e3a4c14c878d0b1a14342cc86470e292dfe59c8d9b174e0a4c57c8463167e2924542845f08c202842248a071d8e2cec5bf8cd515c60d3c1de88c1089229245428a0710021cbc5d98b3311860eb435b824f16623b4e286878c96ff0a4c2318b3f089223041498463167e2cf459d8d9b174e2be45248a8508be1184050844910021cbc7698ae3069e0ef4749879316fd3b4e6cd829308c62cfc4008b3d174e2924542845f08c202842248e8116ff2cd43e6889f118619ec3598b7f0b1a1434764c7130e1a07bc3234cd5885a0d8466a4bb38a8a1f043e48be3172210145d986a10ced3b1e6cd8ba718c5366e6cd8ba705262be42318b3f14922a1422f8461014215d422485af1cf62cec7698ec707ba0f445588ae311820d3c1a48b3715062814523880110e621c458f879d0f962cd438d874311860eb41d784c9038204445c44ec794922a14149845f08c202842d7834908c62cfc2248ec71d922302769caf91cca0f0c5718ab1084e07bc02e4ec9950a281c40082a710e13b1e21581ed093939ee1ef8e7a9d8315143e04eb183d21272753c59d0b1e21ca6d9c86d0b2221d26d8c44911812e9e47e829308f623ec59d8db108c62cfc57c84491b661e4c3938e81174e2b8c1a788c11d2720043c28dd7849e0eb26d9cb390526118c59f844911822cd447a8b3d0f9a20046d8872f0526118c59f88f5167a2924542845f08c20284224889f118619ec3598b7f0b2614343e48b31080a1adc6d94b7f8d661cbc5248a070f1a09a45bf8b310d6e2ccc2a28e9296ff29245038b7f0c4e18c431d8dd69d2b1514397882b0f813a4e5d986709cff03cc0d74db38cea2cca6d8c8fd1b372cdc1498463167e11246138b3899b717443134c8d87762f125f6c6b30e1d2eb61ef8e78974f0edc1de8ec892af08fc3ad49238336125a490c7e90f8215843ac491783a2102a1f5c5bf16610a4e1f58a85140e0a4c59c8349124624841498b39122e2e9c1f58a85140e22fc3598957082610ac2418429114601e433d8ba18b621c4a4abc91705262ce41a483eb14922a14503849903da079c5d082a712ad2e865248a85103a2e824abc87110da16c42d782a300f23ac4050492185262ce41a483eb150a281c4908923967a10b424c88b1191a22ca490c80105262ce41a483eb150a281c4908413085610a445080790f9616c4438492190020a4c59c834907d62a14503849903da0a9c4388ca10b620b1c03c42a78fc61f9403c4293963e245c1ee8ab107a22b8c57c83b7174e0fac13b8a83140a291c5428a0705260a9c59e842d123a07b43558499116a0cac3e58844923b2e444584915858e1022153c34f12290a4e48b8ba707d620044018b370e5e247459e8921054e0a4c3c24921885a2a14503849903da2e443e188b5058e30da48ecba710062cdc39788011d822cec58f891707ba2ac41e88ae315f20d3c1db8e6d123a2cc466d8d9a923b04641d783b1049e3b4a48bc3eb15f23b0459d8a49150a281c48b8b390692125424d8413084e10b4215842903de2b8c59e807900a60d3c1de85b111420dfc4ab87cb04321e743cb887105562cd459b8801049e1cf43b749179d822cec5d383eb15f22c7c5418a05148e2a145038db315c6248448e832b0686212442285a30f963a9c1de834f1182115422b808d1246276c48b892517d9261e0cb88a2923b248457c8ec1167636cc57183bd069e0fac13b8a49150628145428a07092a126c209842d03de2cf40298e7f12ae228459a891d0f263a4459b49219b662b8c1f58a85140e3a4c1a18921167a10b461b8497116a07b45c849219b662b8c7498343067a0cac5d38803166e20244058af91d822cec1de834f07d62c7c13b8a83140a291c5d6883b0f9a1f4c59a87931d8e2cc472d808d124624844ed89d9122e261c4878db1009a13725d6c803166e1cbc4008a49150a281c42588a10826125c0ed81ed03ce07bc03c80a1156214e45d687c10fd22cd2749cba710062cdc397880115f23b0459d83bd07d6125474a8cdb166136ce7608b3b174e0fac57c8b1f04ee29245428a07084e3a0424a8497166a0cac19e834303b607b40f381ef014201e45588db31db22eb44228e7f0f963a4a5d6cb370b5615d45418a471002) (ReplayFast.packedGroup 6 0x241c4a18dcf02d20c2c1fa4fcd8bd217bc7c284d71a553f2e45a86730826056c1f74bb58b7a2ed2265c5bb0996179a79bc3af0c963cdc0904fc98bce1c6426287609f8f104c4594fc58e5e1f0a7e1c4d50e913f0667c89de9f7f1ca43b04fbd81ce3eee5058ccf13dd3ee62e886a09f6f1f9c5094fb58fce22ba7d9c737058a1f0a7d8c351082e3ebe07483809f5b072c24c4fab8036005c0224fa980960a2a7b7c75f0eb208147b74fa7927e257415c83f3017205a27cec7270fbe3e727d2c4990656212a7d1c7290fd61d827d0c04b0a513e7e3938f9d8f1e1d6a7cdc7e715213e661138e349cbf11046178bd50ade19dc7cc86069a132dbc4018b68990f0c2c64346a1916622bc72f86728d3f3cec34f86a11a113e660658efc9f2f20046304f958e423d363918b868a9b16e42f386550ca6230c45f81630a9a16047a64f938cfa3cd27c8c4c50bd53e3e3f387609f1b0f1c7b5c3511ed53e2e1c18f8990ee178c3a34f8790062e2a7c2c5bb0b7a2402667c63d199d3c0644a83e11e013e0e0738aa69f03171c4834f7f8b022e92357c6af17213df63ee806713913dee25085049ef32a4c52b8ba49b5b1d1c6d683829eef171443e4f7584ae094c5c34f738c6e17fa7b8c75f0eb23dbe17b82449edb17fc45c84e5185d3dae20a822306fd341e146828b03e609923fec7e70ffa395c45747fd8ffa1ca445882f505d61d843e187c709c6165c6834f699df62c1a7b3c26f1ecb00841028be49ec70f8444c4f6194161ab27afc44f075d3d762cd850e9eb71684400886a9eb31c9c3c887829eaf173427184c29eab1c9c3ac4f53865e21227a8ca1315221ab27a7c4531e9b11445d24f4b8f2a224a7a4c16517293d1e3218cce9e8b24c448c4f438ab634aa7a0c0bf0cb5301e01f8451117e161460385028d5b3cec35786ad1a132e446844f3f951a006c00b80191375261625685770bd2179c07085170aa2261279ec35110f93cc679881669e7722bc45984411721261626d8985131e240439185029e73114471d4f379272373a79ac4d70bcd3cce38d887c9e6324fc5c14f2f8b7e185a796cf2d07820f1c56e4f2d95860ef45624f2b86ae0eb2794c2c10f893c9e259862c9e4b3c1425f862c9e470b3c7374f21820a10ec1cc4f1f8232186a78ecf1d158a0f2c5554f1d87860f045534f1b83a2060a78cc3cb00960a3278bccbf00f213943b04f1586420c9410b4f1384da1e32788cb0516323bec5ba4f0f859e0a9c3e14f0d854e1f02785c09f0b2a3c263e48a4905a13c1e2cc859509853c1602380430c593c0e5568f019df62aaa77fc09d0b3204a43164efd83a20602728c0331ca13bee22788c29df32d8c56d8b6b1b962c2277bc03300620e6a77ac7371de70d8c4424ef190aa21743e04eef8b9a1cd44424eed83aa04ba775c7310f053ba61cc839f06c6091a02ac0ad00a93b9e008801306d53b9657f8a6115b93b8e55a811915f93b8601082130a921f2276fc605035617fa76cc3650b9e221252ec6e90d322972763c34b05e63a4e17387c29d0312d426f8d0c94b300741b28a589c2336f444f87cd15d137be03a81809b3700cc018839e9a2f011c022878c9a2721f43b886118c220ec2686c7c114921ffa534c7c314cb1d84522c207148929861138bfa94bb197c34e8a4900f1296607e8a5587360e6417a824694a3172c2a3853f0cbe13a42ff4a4d8a8e130a524c7c105da1f22522c2e9048929065c0872909ca37ba51ec22517e528e647a8d0c946b174c68940239436008a518ca0b147928b65038a38945727ec51a4a23944628c24f5ca1f1459278e5138a2a93bf280c4ef49db93ee276a4ecc9ef13b1275e50b89d693a3284c4e849c193e627024dfc9ff137d26ee50789ba814327ac05049ad93d626b24d3c9e9134d01060178040806f278401b4983804a260a02ac02f00a9014e0178052809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050c9e30141006e00d80a0803300640504017802e0282011ca5d004528f65268022947329240114a35947a008a518ca65004528b65308022945729a401149df948a008a4edca3900452766518802293af296401149d194aa008a4e0ca35004526fe52080229377294401149ad945a008a4d3ca2b0045025e04b8022812b02540114047808e008a022c045004501060208022806f00dc011498393be008a04cc0990045010e021802280cf260c033495b9306256a046c9bb011926664dd89a69237274448d490993a22422007c9d1001d247e4eb891e920f275c483495193ae254249cc9d7127124c64eb89309227275c489472593b61c924bdc9db1359257e4ed899892bb276c4af494f93b6253a497c9db125d24d64ec897a925327644ae492793b224d2392c9bf0e49247e4e08724811b24a4046491b924e0232033c91f00cd246648c80669213246c033400f9212003a483c907001d2f8e39b8be297d700d45f54c3d900630f25e8c03b17a12e2601e8b889a27006c7084cfd91e633f247fc02b11fd2486394892098f30d8463c4d0f8e66343a685c8f51a15312e1de8c4a824300ec090433581520cd25efc72f17bd0cde054833683bb029c0ee40ed805203b2077c02901dd0cce0548332845f00ac117422b805608aa116c02b0459047e01d811e84c700f41314261807a)) (q (ReplayFast.packedGroup 6 0x286c54c8a971432296c7dc8b5321ca2ce47ea8bf50cfa2e7e38e871f173d439635290e38b92180a870cefb16053ee634a8fb8a1bf2a7450f895aa1bb3cec48e843f186d436e01980351f1d436605780b30e293fe66858011141e1a542e88ff90ce6079c0c050d78d4a22ca86ac03f007618627ecc6b70d7e1b041e38f8d06a2305c79c88c110163f62869c90f009d4346146828906020cd2866ca1b1532256a863c3c714362a6454b8a1914b60d441f386b7219a2d4c34a8e5f17622ce45ae82271f32104c45a887d0f961c7438f8d8909ae2e7a7fcc6950d8e1c42603c351082e3fe25cfc3511ed63ec41c18b9f1a5528e626b87cf1b11256e60784411471140e461845108a63bec2db887d0c2a12b42818c07132a0294054895b1a0d3f1e1e28d2f06a2305c7b582271fae0e0c0738a47207a431c7a74f519ea23f1c7cc50cf83ce1262866ca1b153216dc2df8b391cbe2d4a4dcc91b170626e436185b91746413e268867d0bcd41061a888f514c62a7c5b98b6f165a0f1c7b58f6918020804583844f075e3cac5c5825119120704187808d1e6e259405f904084032afc0f786b3078e3dac5b78b2d14422a7c53183510d821afc35b8b571a862304613880b12362e0c4a1904f167a16dc7d8887d1746169426885e70a3e17ac2ad84f301c23624392816904020fd2827c6410b961a44338870f0a8a14fc2d94d43889e2c1a600c3c71ed6288454f8a63009634bc7128b4b2192413c460880b1a862cf40738cf9036e3002865c94b03b9350e02586b30c6617242be862b09e2043c293813d0b4a06dc6a150c9850a160c2934e259a5e012c7b586c10d7e413c460880b12362e0c4a5907303ba1694712813ca09f22f47a785a510863f962ac8fa09fb3373c7ec8b8312ba24fc7c683c706a216dc7d88c8710fa2e8c7f2835106fa0384144816903fe410279cc6b70d7e0d447d8904f176a3ce2863c2270f9e0e0c3a280dd1fcd43163b688770c29430e13e8528a183202c46050bf883a228a85ec331109542ee20d90b98faa228285bc94f00963c640888525045e132448150b5860a0c3c14550b385c62282858c41b114142be145828905b60cd2856c45108a63472855c9d5102142a639182530edd429e2ff90a5896a428e2b084e89d573aac5d182251cc54286339905d0c0d427e26a8b2e9dbb1ca476e87290ec21d6c42a8b8109cd42762dc85e6a13713cc8435013924e24042799012a133036c3034d418b96350284bc0b70241350e8398b829a831a6c6a18d40a12b18dc30150938b961a6c301509184020ae2847c351211b19341f74ffd97f2259420c83511ff941e683c8782a1170ccc425508989ce1d82806c3c51a413ff65fd8ffd2019421e2e08614a10b0cc43ea8844a10700a40158384a10302a4424507f895e14ba7e2c2b71002202c15c896517f23f14549507d97f2089c83dc9c70fb541e627890778b6e185283acfe310f941ce1e28d2f1ed62e8a831d0630ce141c63ef8758a0df240c81e506d8ec241ae52287c6a0d32e8c6958b83120220242968588a0cf113c5e24d41878e3e646c484131a814196297865aa0c7074433b50618e6e221281dc04b2075417e08989030b8221f42568614993b32745ad505d833a032c083505b833a181a7bdc5271ef614a282cc51f1645415e4798b02a0ab113c829c2591e55346e1a88d1aa01b40341f94c8786a20e041f783ed01c206f4643504fa07a413c2a98ba29e7311442278453207a3ce42658dcf12362e8c006899313721b0c2db861910fa179c39184d10a0541463f388b69a37105c68d504f917a40f4421855b174541362788526a097113c51d903ca09313c42938a7ea08f08741c14d2f86a2105c6975045800e0ae2821c3c71f61410615c83f4a07f106c45082d907d93d4e4058f52a07b114c2288b82a0770a142c28526947b1f6451e4f5f86ae3d7a81cc0fb035d40de087862aa06b29d400b801b0032276a819c3ef0c9a230a818c5c90c0940be59b8803167106e60dc80bf02d140b6025813ca0570c0c1455029837e06d409e4ffd83763ff2813c0b907e6409618482b8a0470d4420c8dbd1142156c7b5901d031a0fba810c351083236f4450855b1ed6407e736901d8d1624244d8501b8ab61a2c4d98f8d00cd406600c89c0a02f00644f54c4b989627e27a2cf4501d940560fa82d50571404e30d86150182047a808c0b70b86185a807c2f1030e111a806c21d0571402e0148027000a04ea804c1fb07e5401e05280ab0702036c30384c5200b14a453f50039c6a3dac800c21d17293ffe27185fe9ffb0d447b58381121202e44a181689ff738fc6de86870d123dac6954ff981d20e1263fc6bf18fd3fde2c286149feb1afc65d4ff3999e2bea7f8c3c706a210646de88a11f1a38d47d883810ab608740708d2b127a24a40b48fef85720fca265ce3f09962e0a72fc69b115e22cc2e58e5f0d413fb6576880315d53fae26a85249fd31c6c5fa44cb9a56132c48149059fce21f43a3835d12093f9e38f871d12053f966ac85570bd53f3e2c385b70d8221f438f871d1f9d3f8e2dd85bd12053f8610682d09e73114c79c4c45821e31127efc5b716993f764868dcf132a24e408f80e10a063f6e26a85ea9fb3244c0274fd7814a02a41464fd589aa179c43b8bf49fa70c1418782869fa3129c43e4fcf801e) (q (ReplayFast.packedGroup 6 0x190459d8fa7917e20248794725907a1c9463e8a9b14be3e9c81e472588320d4459d8725201a2d2431d8abc9f4f2a6c50e84190c8241ca41ec41906a20f1c7cc8f8d21062fec10c8dbd1142230c77d88bf18ce19ec68d87cb0fa6114c4018809107a3de45478fa70e5e41a43b085f1200d43d620c8b6d14322a5c1e38f991f1a36f44508d1b21db156c83dcbf920f543ae22884531f1a410c7f8867f0a99437e3fd90e121d6230c876835108320e0406d8451089e114c45f8803107a2a1c7d390690b92437a839cabd20e6341e3e988a0907b20244018f6b06a2305c228844f083236f44508d1b0fa620f448c8f4f183a341a875c7fb21d64382879cdbd21761a243438f4ea1d743b487550f18d061a147a750ed878e3f1a875d0eb11861c9687890ed0b7e1c94834ca83204f19fc6de472597f608747b58a61117e202481e895d10061144229835108320e0460b887d1b7a228439284ad1a361a0c41d902720d143b6228844f08a643c445f90ed10063e9a878c03f20ee291a7d3cbfb043a3dac87982651f4e2552876c8bf101211442298bfb043a3dac81e8fa786a210641c08dbd1a363e9a875c41906a20e0406d8fcf118611442278bfb043a3dac1a884190702177445f8803101243b487585bf21e2255413290f3207a00fc01d861ca1e70294054828aa1e324bc4ae82b907e605940ae80eca1d72fec10e8f6b06a210641c090eb21df346c6de50ed917e20245fd821d1ed60d4420c83811cda43ac1a88e6d1012200c20c8dbd11421a0c41e8f6b08a20d4460b844f14ee41cc7a789551a0f00e468350eb88a2114c5278a8b1f4e40f286fc603215b19ec6de4a398b7e185445f84fb09ee42b23fdc20114721fec56c4fbd83de1c426a0c5670b651fee47687fa99f716dc5654a39840228e46a04a8d8b1616ca51cc8fb151a2dbc7de8cfb16c2089c51c90df1695439638887150ad216342d950df91f61acc1a88ccf112a2afc1db838301b6039c59e85c90afa437672386050d46431e25984e894731adc5ab86bf0d8223ec7de8cfb16c22c1c22783b9147141068738b829473089c5108a9f14c60d441c180db1f9e2cf451c90c117053f3e2e586910c053ef654f8a630c8a18fc31c8abf167a2d2c59686c10d7e319c48d894b01ce0f147d881dd19f133ee6088b071f0e2da2546c8fb0d663ef431c8a8d19f6282c2814a8d98023ef432288fb0d661adc5468fcf078a27bc2814fd981ce3f6a7dec8fb20820ee41a888fb18023f6447d86e91f96089c1c185031f7a4332495c92b0d8541063748c9c9fb31ba435b8fcf9f96089c7e784131c693f3e28188b30d2a283a7e5ca130a053ee625d85930a1d3d4638887170b1e16ca6a0c2011ed223ec4618efb1a9e32764fd850298df039c26a8c6e980323ec4ad87e7071222ba100c201173f2b6447a87fb93e629c4281cf3b0d564372100d04106a2431c2818b73165a3da41e386b318022afc10081ef169618ec3888715160e15a422783af0b66043c2c6862e8a07140c3598b9f143e2a7464e8b491f8e1fec59d90df16be2a7450f869f16aa1af435d8a9b14be287451c8d0b970640f48604a399ed63ec451c8ba28ff71a9431985c90ff6342c388870d21ca17fc0f781070ace007c2744c9d953a287c35b869f16a92e7e6a083c71f9e436c8768c671ea22e7c64e88c11716114c57c8f8d078e0d4460b8fb113720a142c1851f09aa2bfa64ec3c71ea2436c8768c671f1a0d4460b88bd0b0e3ee435e8c9d1fb13ee67a886b306a23ee45058a13140e283c2e884d50d2a3f2c3e58d88a1b700e401e8a532103089c1444fd9878e43b47c68351182e2cd45238f991706105c5d187cf09a636227dccf51078e1acc7ec8fb921e22d3a7dcc3c70d2a3ee47cc84d521dd3ee63598e251f722d0a7ecce2516623ee45994b9f86a2305c5218b25163e089c51c83831f122e7c43e4f51878e3d427e7c6b31c4a256a79cc0ab2101389605780b30c521c4a64ecfb11371319e22890c08ff718cc64e8d0b0ff6319a6a0d0db1fb20f1c87686b71f1a0d4460b803113c2280c5098a0f044e3e646a08e250706105c5038f3901c23f3c4604fd9a1b61acc35b8a8d1fb21ab487550ef882643bc6c450ed9fae089c54750eb8d661adc54683c721d643b4878c2271f3213547ea84131b1219ec877c7cb116943b634f8b4ea1d71a7c5994fd98d6e0f1c1a883e7148629fc5918b251cbe089c58f838301ce3f6286dc6b30d6e256c546c0af01662a3434a87129f8f0ee45824f6d878a36627b0c1b303b9327635285c91ed9140e28183e71e21140e4618efb117e200440188090a0629e47e3895b0f5632743198f609f8f1ba44ad87ab1f8e32767c683c706a2305c57c8fb1193a089c51c8fd720972e8c8254c9d964a294c5478c9d1e9e13c42d290d989a2147a4adc95b0e52436a281c3c71df629e486c85031ea31a947a84fc78bba433435645038f560f1c45f880910062004461845108a63bec1a890e90b6e140c6b98615007613c42798c9d044e3f1c7eb8fdca1d33bec57c50e79fce21f286cc8bf10061ce44ad8033006a285c7db872f0ec11ba637490d8a19b00c401a8a070d4a1822374c0af01661ba438b50c786a22db45b78b29078e438435990c7168e43345ae82270706439c31d86331576039c59c50e7878e0d44113838301b6) (ReplayFast.packedGroup 6 0xf141a88d2f17f63dac1c08d2b0432087480e80db01ba24047cf86490c061714482498b8ff610542a6c98b0a993e661e3841908a20d447c690431b7a420c1c0867f0d0e179472f8ffc9e030f1c7cc4d4588320d441e28d450c6629848418f6b16be294c5478b2516863fc451c90208a9b28147c6854c93170f1439c841910720d447c68dbd1142420c6978bfb07021f2c2ad8219043a03747cf8d4f0096262c45f90c91e0216d42e589049e030d4420c838101b636f4450855b0cf6420c7c68607200e13147a78999807e14924c5c04b20761f6c4e3898b133216a426e4d4f94fe290c5938f4f204632ea6a2cf991669342e5178a6b156a2acc35b8a3899e300c401a8608993b16bc6784c6f8c5a31762cc8cc6920b15342e4835110fa241464e8c6f18b932765a48a4b168a2a1c3908ff1120632ec81e4c6f8d6e185401f84fb09e613dc549906e98bb0f145459020920b2c8c53f8a43164e2c843908c0520dd15361e28b3b1506291c58f8ff1117e36f4810903b21e1105622787fb082a2c1c1a8854d18ba2414322841311ee353c64e900d13dd31762a688f71a16317431f8a85140e3cea62ec44f219a2be447b8c5c8a9b113c2a689050c72191447b8d4f211e327450989ef141631bc5014c9d91ee140a482c8f70dd2113c64e454d9f8e2be220ac44f0ff610544828b070a9a3c02507c4e51b0915364788413089e114c1a883c71f1a3e6460b837f070208746a2904301ce03842a68a5314262a3c5488ab7087e30bc31d81ef186e152c2d88b2516861c4c69586b3202515366a287f1078e0d44209838101c2410c1bf821d182e3e34478845108a610fc457867b0d2a0e2c61b89e113d2283c2a686bb0995397e05580a52009351620983c706a20dfc10e8c171f3223c41f38d45166a294c5098a8f152218cc3208e5f16862adc5a790451fe622fa6a2cd451a171a9435486950716281c6174905889e2c1c78090df1072113c2288f8d120a112468586ff0d2a0e2c4788499068e30dc8478a12a1bf23c42248d0b0d4a1bfc34a838b140e12641a38c36a08b2cd45a786331f971adc5a144158ff6411420a8b731e0323c454e8a1f0a0510562278415160e0d441e384131a423e642278fcb11e21ba45098ab7087e3c040f78c3721af16c438b4fcb91e21ba42278d450d523c064fd8c2e9a8b1fc46a24415878e113c20a8f99160e423c57f4415889e2c1c41c844f08a210547e58905878e0d4439c8227182e0e0c86d80e11f12241443e895512d21c7c38d8f009f9723c43748fcb211f23c43f888b0a11b16e432a505f8192041a822c7fb208a2cf44788a07150a140a822cd4311e2433462ec6e918b93fee1a388709fe716fc30b861520be161481e4fc791e2435a7e2c1ef092d3c061328335050d342e47888b2916b1f8445a47fb8ff61c9456a8d0b1e02230c51989f114de10641a88dbd21761a1c3448ba307de319c64481bd17053e9e47d88949e0327c45378fa71185342e2278ac4983307e411647258ff60d443928f011f8a423c60c86450c7e18e468589ed078a305a685c351083243d468583c5145e2ac455990f70d823f1a685c351083243d47fd90de983330641dc89f914ee30641dc8a3b078a41146de90bb0d0e1a245d18ff30d821afc685504593f23e9c541906914d53e9e20c83511b7a228485d908d07de1f4c0c6901c983343e47d38c191ff736f434490bb0d0e2fe44b2841906a23fec1f68c6720893e9e60c8fa721f3298454790f3152623ec6084d538432354a879c8031e71423e7e28f0108320d4484786450c7e18e487a90f9078a2ac451789ed21ee43ca87cc351083243d460b90df21ee43e287dc0e7027543e620c8351201a28bc87950f78d7e403455950df86a2106487a8ab116621adc810508f9e023f14847841911421f342278a77147627e43598dbd21e619ec33f86bf11f63ef447d871103ce2bf457d8aff192217443948bdd1109423e780908f089e0f1455586b31b7a19ec47d8fbca11f3c048478fc49fe72aac47d8ff28abb16942ae508f889e29dc51d89f9083236f445090bb0fa6346c811506991f63d1a811d01d0d763d3a7e2cf011f8a2a5c50c902320d210646de88a10d0e1a247b58bf9138e29843ed5023a0d22a5c50c8fa7883236f484790229e033c04322863f21ee230c1a8841921ea437c1e28a2f13da3e9c55850df86a2106487a8c1721bd43d6535900d1505437e20c88a10fa642ec6de8d1b21ea36f433f90dea1eb291c50290f4a1ef10641a88abb201a2ce2780cf01118543863e6884a9e03438487b83c511f63c0287bc44f14ee106445087d31b7a42ec22789f91476346c87acc7d1e9d437e20c8dbd114242ec68d87d308a23ff2834c3b916053f162278b028e4b1fec7e287249f8f36f485d86890d0e437a7e2d06921ea3f147e350df9746342a834d06921be423620c8351211a36f286fd0f51f8a2a6c52f8a1d20463fee20c835107de319c64481bd1ff541ce3e68842a0d343d47e28fef889e2c127e2c41906a20f1c6de88a12176420c1bf8c671a361f2c3e9821d1fde0fb446088031f893fbe68d83510832420c45e8f391a563ff4494864d1fdd3fc66de84191142156c1e38d1b08a611447a786bb1fe2406a41ec3c71f621afc35b8c8711811c963fd90df21ea230c41e8a9b14be287439283c5157a))))) (q (q (q (ReplayFast.packedGroup 6 0x276c02783bd1455013e0098011002a2204017803303ca013c3ce83490f2e284c1558a0313ae093c26a871b0ede1d0c40087cb0f860c7413a404f8026004400a910913b60d34440803500662704027841306fe089c89a404f8026004400a910913b607944e0804f093a076c72889d901ce3f02728c0130022005488489db03ca27048a5804f802a004c008834d110227a44f08035004a00cc19588610ec2284c113837f07060a3420980e701c203a47c488b11446410c43e90230e3a3f9c48089111a56013c3438fd483cb004c00880152212276c1a68881006200bc7288a1322862704113837f0706104c07389ef03de125c0ac814f03ca18ec097514b83de12728a1c02f0066450a8a4c2270e89451e0eb81d108190796018802f03ca45160e9814ea263220c88dc03500621a943035109a212289c88d8015002600444fd8d9b08260d844ff843d2262288a8a1c349056944d650987df0ec144c600a80130022220c4518e610cf6056c71e8673140e19fc4dd511b86c227fc4fd91158d663bea884d10918761b8c372911aa21330ec505910913f6366c018802f00223bb488a912313de053c23988d3104e20940505123802a004c0088c8f13d60d3408c83c3075d44563598a0b002a004c0088031005e1b840e589bb029e16fc6b889d8a21327ec1b089ff0892113c6418a26991f323c4fb9109220718e47ddc8fb19293bfe7c2894d0455325e38e871f1201323e0088013002a3bfc51188ef0022004c00a8eff14464424881888100e200cc8919109192e0edc6474c97a212440c503860b1f76039c1a68383044e325c4f94ff387c6225277fc015002600444ef88fb2212440c5038eff142613548a1860b002a004c00888951fe63eec1ef80e713823834113889d0e913fce8849103140e3bfc50984d51fe644d41a680150026004488a80230f9a44c43cc8d89138144c600a80130022008c8849103140e3bfc5098e0b13ad3bfe8a191350f2223ec8848883002a333c77f862b0c4e2f7404e85109dff220c00a80111dfe1b4c2888bdd0c5944be40188449fe7450c1db9135221200540098011112a44bc4f789fb077227cc7f988f90f3e1e645139131004544be1e2912f13e61e7c509512f802a004c00883c513e6239447c8799144e44bc01151438c72442289cc8770bd544d662d9109802a004c0088a0b226a281c2db910913b644e44ec80e72286284c7ed8a02a287004c0088015226a281c89c89d9141616dc440803500661d7c3c88a0313ae13ec69a89faa2831c4c444870ea27f318c89ecdf9138144ee26a89dea2730f843228011006200bc0ac913782aa07940975109806200bc88489ef0c8a0f6c685510991f6442289ac8830c7e3912884c3d5221144b63c1912b8f1220b41375109a212282c44a863f140e16dc4fd811906c227fc1a683af1ae2112422786b311aa289a884c011002600548848a23076e44b44fb89fb11f63254322863f13b2281c50183bf13e639e46318e4d142644ac4eb512d876e00c4017912d13de44ce3228d0aa263284c897d01313ad44b60088013002a0eec515512b9c16008a894c71b0e85449e26a8fb6a24b16dc6b8510991da442450586a5140e005433d888100e200cc5018e272247284c3f39088a24309644e0511f905e0282710c4631c4144761888ba4a2370284413911988ca234a88bc7cd0045445600a801300221e846c689c0a227135c888c4cf1729443e3e587cd0ec2284a886c82b0a99442e2ca8676a21322cc883c0130022441621e842d06d5440e44186351c89438e31990e2a2031fac3f48078a1ff096439083b10236241a87ec103073143e627e84ff170d110e221844500f12fde45888af088611145fb50f782ee19da87ac0e70bd543ae0d0840ea1bf102c1758410a11f09043ad4eab8b4e3aac4d050838e8a41be43c837e94a3172c7e7869120ba19cc5288676a08b09043f587e9072e0e6c0d48078932f21f432a8659095e1aec2a78996972708845c94c938e5e324a821c41f0fb22282811c71f06a621f2809c71b1006404c3b6501b807e408a809c803117e160c80d803f1182404c0e1871b0f9a3ce44218e3f133e1d0c2c185510b4d408e5d18f6aa04318cc2ff501b90061c6c3e688430a2e1d0a809c30d194d401e43e83af075a1c8408881151711401620c83809ffb0f4c66b4ff391ca333a7f8c8eb1db53e660e681289ed7160c784c1c31705353e1d7830d076135162e084f30c3131c606e83550701262e3018605035a31c2482c7530eaa15ca2a6c8811e11105620a844f0ff620e4482854d160a10647808f8d1422294c5478ff121d635144c5454d889e15345824a398032006c021454d907215347cc898b878e36f468d83510832420c4508f8d131618ec3208b311506291c58f901b1fe228e24c5cdbd083222842ad83c71a360d448418f8d156228bc5358aaf0c66408c80d8a391565153620c8351078e34842a64905882a106422789051e022c12482c905089e2bfa482c44f160a10547cc89050ff61054227805513162be2685c1ef02b1262e6de84191142156c3e5867b078e23f441c835121062fec7b583811a36086406d8f9f0c063f3c2e485cf1a9e342c0f787111dda0542482c41508320d4480687fb082a262c4824fc78d7632ea482cb3b1536297c50e8dbd083222842ad87cb0cf6) (ReplayFast.packedGroup 6 0x348a728d10f220e457a6cdcfcd069a278401291648bc7443c44086b30bc6289c6cd905111563944884ccef0f8141468878013002a004488386b3009e008c2f18a271f9a0d3444189e913c2009471e8a07116e41443e58a13221211542278457137e0d844ed88bf10122e0c8b2cfe710fa1d141108fe2a2131acc2f188c3144d366e35985e3144e230c00a80130022443c02780230bc6289c6cd87e714261f2c7e6834d13d227840128455089e115c4df836113b644244048b831b9e3f9c43e87450e8612941108906a213178c6308a269b37442488745e3991e178c3e58d9aa2a70fec1684e51802a01c42ca865f0a91366e88791071779323e88780150026004464789eb076e0ef44fb91071b35178e8a99165119e443c72891070bc6366a8b2d153002a004c008804f00460d344698801108a3acc2ce88010d66005400980111f9a27a44f0802522b61b5c36886cb140e028450589bb0b7220d430b861513ae047474890f8a2a7237c887c011002a004c5119153137e27ec1b089db22b6281c0278023221e27a44f08025113e22840cc86870cfe107c5d189bb22c2289c8b286b3117e230c405880922d3115c5c15165802200540099153137e013c887836113b627ec8ad8a07113e19fc4dd9161144e27a4450841f004a06643438ba30cf6220c339867102fa45940f78545002a004c008802313d2278403880a10b660bf4387863b1416396c5c191678d7e31f28b2c011002a004c8a989bf13f60d844ed8c8f13d60ef48ad8a07221e227c33f89bb0cf6220c339817d080e100c33889e91142107c01281990d0e2e8c4a3834d13b23e640739167146218c42c980a122ca04ec7b0813ea2cf27a401285b7023235c41d78d4f203618628b2c0151406144402589f3105a09ac8b1c33d06514586231915791d63b5a8a9d15307ce443c00a80130022220c037889f0cf638f4503867f13f626ec8ab8a2711d61b2c46a867308ce06028a9d10f076e2284209841922a5457e47a88b2a2bb10644504fcd802a004c0088a2b002a004c0088c8f13d63f341db83bd13ee366c20991071446443c4504fcd9f9a04444f78011002a004c08d8a31021e00c4017863b03de0542891c4d51f1f3e3c5094fcd9f9a0d3400a801300220ebc224915b140e16f48918a27089e115c4df836113b6038406385eb07060e040c582e108262ed44f4801500260094008867b0aae34ac459893d144619fc0b5512391aa3b6c3599122a2b700540098011110600d401886070cf61a94511910f113d3f3600a80130022220c47a8a23221e227c450867b082638f45038fcd0cfe26ec8ad86b30d8e282c08d8d72a2b7220c71e8a070b7a0d3400a8013002219cc0ad80c7021e046c0888a3113de456631d862aa2af00540098011221e227c441867b1c7a281c34388a10332013c011834d13d22784012844f207e3bec6338c89075e2e8c0e08b82a21f00540098011009e008c44080350066443a8a9cd9b13ed448e30b8a0a9f9b038406f89f713de0f4c6cd4e458c962e0a027c8fd009d320e22a864b118130ce4f48015002600940088801102e230445f89d708aa406c65749cd859a1f0a39dc883006a00c400a8013002216fc2db89bb145a1a6c30345e3802a004c00888d111a6075c2248e5108ca27ec1e980a113b21b8c8918a0a809f005400980110bc6289c027873b07a627ec4ec881911a2234c0eb844908ca448c05086e314611cee2f18c83144d178e02783b7107200540098011069a220c44089e913c200d401280331c8a38f45038c331446454c3b08a130bc627cc1e883dd13b6276482180e71cda0e0c8a882210d0e3f322f1ca13076e0d342f1887d22aa1cec4e688a08e771a24343871f0e3a0edc1a689e913c2009444e87d90e7a1cec695837f0bd624044fb80df07a627ba8aad135113d178e1a689e913c200948ab889f11461f643eb91550e82178c1c189f706c227fc4fd841d089e3f341288f2aa2ab21dc4f489e1004a17bc3a3819522a9455e43b89e913c2009434386890bbe1d0c3a387d922ab087c69e51539072454c3ef8a12a2a70054009801114460edc3e588a1113e0664343834d22a227344e05151876e27a44f080150026009400883d107ba276c4ec904301ce34ac1c182211f0a21f48a7c73f0bd527360cc8687069a27a4012913113ee0d844ff89fb08363bec2278b8b1746161c795864b139a096440851319b12089c7e0c5e5070530ce6198e458cf600540098011009e0d344f489e1004a39145038fc1142644c4511889f11460b943eb9135229e1d042f7819506fa34ac4fb8f8507a2087c4e0514f802200540098877229b2fd44ef513590fa1cec2f351318fc2442688388b09f83220401a80150026004401987610f961fc444f8a229c8b005400980111c8a1a945114e459106391433d80150026004444f87cb221244c47e088bea263220c7228881100222f43e0852b0cf6005400980110c661a4450589bb0b7e194a884c8831c8a0054009801111863f06319869114163b9e35b89ba809f005400980111106220401a80312212276c0278a2d1c8a181c33d8ee7144e3f04511889f114636f43e58413137e44c422484011c0a2302898c6ff092d3f0600980150022013c8988a2c9dcf4424641cc831ca3118c77341e583de126a027c0150026004464789eb2212)) (q (ReplayFast.packedGroup 6 0x10242058575059a07bc32080a1039a05424ffc34f13c2009443e90230e3a240408880dd018d20f6619867b221e289c41e89fb002a004c00889ff140e18cc3208a0b13b238f42da85cb1dce35c2503c9fb221e289c41e8c33040227fc6788a13077a19ec13b834f110e013c4f48015002600940088a070d0e19fc34489bb1c8a276432390cd1a42039c36385d10826107c1c186731a5624640be8951045a07cc0fc83ad10fa112471184090aea45ca722c201009e00d4018802f002200cc1ee81ef0c76053c505812f1dda074c2db817d10fa104433a87190f6e1d82678c3bd140609dc1a789e913c200c40178025208633c450386870d1213548a88ba31c8a24444f7804d03de18ec294814f14160a140878e5b1a17353c5c14cf194060ef413b834f005e00540098011006618cc3208a0b13b2046489083b1075e286c1278349055e1e5c4eb871b09f6397445e876c93ff280c33d83bd069e005400980111a1627647368cf1143627fc509904322ee39164f489e1004a1a1c073838309aa34ac1108f850bd533c61a783bd219a39b433d89e913c2009485c8cf1140e1a1c6908ba3113a41d44048e44a173107c85c5121869e0ef48668e6d13d2278401287cd208641d4404864b170638fc5d189670aa6422a866c457022a0eba83ac9e913c2009445f88c11086070c22a85a30b4a2e92685c3dd1a1530ce41e820107ce443c51389fb002a004c0089075069223f461989dea0eb00d400a8013002200cc0118dcd1426227c3e58fbe986730cc50989ff8fbe27fa619c3bd069e27a400a8013004a0044451889f208610843e587d71a562e8c619887110da16843cb89d70e3621f483a838304421d0428f89e913c2009427c84f5120203041d78d4f22d141d638d8929069e278401280bd06fa1d1c264890104ba080c1d68309057527fe01a80330f3a1d8a41ec201002a004c0088a23107a27640088013002a288c21689fea0a31a6c7c7c5cb0c0d388e4f489e1004a3e1471f81f303ea1154759864b062527fe0088013002a288c47a89fe990f1094484897693ff005400980111aaa22cc4dd867b0d4a4144503483d87ba08042168031005e004447a81ef1a16125c0a7863b08c204ba100c9fb221e27fc6438f8f040227bc5138015002600444f58a231e8607bc47a80130022005471189db077a113c1ab8031005e0ebc087814f02a20f7431d89c11416113c4f489e1002a004c0088efb0d6e20f44dd84131aa93d0e0088015002628b432090cc84030054009801113d6288c513844f06ae0f0c1008a2d219a18cc5e28a0a8403289c0088013002a288c4f583c31c46276c2278357006a00cc07383ad04023d0c50987f11f3e1d8c4eb879d2241080600a8013002227ac4ed8a27089e00d40198023184e41d41008a1714261e4c67f4f438706093c4f489e1005e00540098025002200cc0f98229044e27cc1a482af0f2e280c4eb84d50e3617ac2f787431f623e147a1507581ce0f0c227835713d2278401283831df6230464483af075a07cc0e0864b02222e0c7f390749f1f00440098015190e288c8878a2713f6004c00880151c46276c4ff844f06ae45bc7c791750026004400a8e2313b645bc600c87d1dee004c00880151c46276c7fc89d901ce23bc6008a130e3644fc50b4ff987c2342a7c7cef711de005400980110b6e16e451889bb0c721b1c7fc4ef7802a004c0088a2d0c7e4332643c9ff221e27ec64389f71dee3e3c50f4ef793f6443c64389f7144e3bdc227835713d227844608efb19120ebc1d6864b038202344b29178a2f71a1c44f517986ae113c81f804f00620054009801100660e6c1ce83d1082627041f682510571321e513916f190d45de6788a2c990f1064227835713d2278401288a11b7a40fc4608efb191240cc68d855b190e40728bac6390c8a282c5e289d89a1700c40178d0aa2df00c401783b707760ef44f79133143d443e8b7910f08ca119c36a80a0a21f23ac8875173859a0282887d10f11a545c62df887ca2df443c704516d88f21c425f8c3e117e145ae2e58e3ca2cb24244bb8422a2b7144431851598eda1dcc3908bd0a21f443c893c46711d6448e36b88d4a23f039c8024f8f809e00c40198f8ea21f20c488f510788c610b42044e23809e00c40198e229def013c1db83bd1dee27da7c7c3d50735323e21384088e770c6c1a5404f802a004c008804f1455178e1e48d20809f178c1a6801500260044647804f075e043c39d8a311f1e366c4f74f8f8bc60d3400a80130022323c02783af021e220c39d8a310c6213c4887910722b623d450388b11166280c33d8f8f0266449c2924fcd90121afc462473ba21e441c39d867b22bd1cee00980150022443c39d915b140e179c4ef910f110200d401991229f1f00540098011140e443c88385e90b7226ec47a8d549ca315442a98d649c2f06640ca8d589b37220c8ac404f8bc6443c224804f1c2e289a027c0150026004422a844f08ae26fc1b089db009e456c516404f802a004c0088c8f221e013c011888113d2278401a80331ca220245c18e3f1f1e005400980111f9a013c011834d13d227840128d9b1fce1f443e7887d1a563f8c07482210705394688791071ca223d44584e51802a004c00888bf1ca2443c883804f004627a44f087cb1156210c2bc8b831b36303c50950518b72) (ReplayFast.packedGroup 6 0x30de0088c369cdf004473742a780220a9a729c0111ca532d60088cb4976300445d84c2f802230ba67ec01119f92f660088bd897cf00445f34079802201e25d5c01117552e460088b90975f00445d74d67816602bc6b346af835a0684206438d80221abc8d088b3110644148d291a90c0e01140238881071a1e244eb89d10f9601045f98219234e04144ed8d7513820abc24782b0a34f004488289ad1721468600888830d5e44148d291a90c0e26b40d48b90871b1abc8d088b3234e469488288830c8246a430381a9071946a62b784e8a343469c8d289d1220a217401186f32341469e88288830d5e17fc2b784e9234b1f9c88251a389d2181a8d0c0110e72220c3579105135a2e443f684e90c0e00440218883008e18c451886af110206a40ce88b30ce623744dd89e3231a467e35b88be871b0e3408346af802244144d686aea20b1a9488288b6a33b15842a4515385d6454a8cdc19f0301466617587c6a32f20043c6519585d20b428c6c011231931e647a8c78a32710f40d388b2a323068c24c4c79887a31e4458518f8342060a89dc3bd1b69384e1e88e129e1315e47844c79802226b45c884450fc2008c3f387ef0f9644ec45988df18f1463640088031a2e275a89dc011135a1fbc61b4c7993c628ac0088045008e31e44df8b8b1002200c76789d698f311141b0913b07a2091c1ce81ab033a22cc23d8c78a2770d844e88cd71e420864516913b0e91140e0088502a31707ec1314b9389ae133c5c94ead8d36172c45b8ead0c0d1e1e39788170f0d462630c85830c2d461e12b8fd30edd461608b8617036e04e2281c8f50a05460e72d8e3ea303089410f8b94a2ff0d3c515517d84420d4c1c1517981ce44c28bbc7a117f945d6397882d139945ce0258fa1142614928b7c8510e2545ae27d916989aa37ea7fcc04b1ff1454635e88c2a28710840718386a27f404c011513d8b7244e633f85e6a21f16fc8875131844e37e443c8bf4a243132438e8746a2370a3428e884aa21f1adc30b50758b5e21aa818c2850b514006487804c9ff313d42924fb78c7e38727a1c6b711853bde47788929ddb23b44574ee78b6e21f2722c5b70c31388e3388d8f8b3a1f026aac1b5036e230a600c0e713dd289e3ef8762943f079c3874a1b86b616f443e4a17983a25aa509c5770b51282e2638b949407135489c8d1e93ff10cc1ce49fb899e179a4fbc67f114527be2dc867f0bd127a6397878693c318dc8184201923201c64a8822c809f160c3b64035859a11a420840338cf61c42018c223200100be35f84f70c2900963cc8896802b230c644892a802717444dd401193f600540098011006608040128a1f1a0a276c1a7802f144610b447788b30cf645bc77b8d55009e26ec4ec85b9173a28c431c8c00805f004c0088015004a287c4fd910f144e00bc51680350062005400980110c7e3fe43028fcf13b216d42e489bb141601be35b8d70805f004c0088015006608040128a1f1a0a276c8878a27113627ec0178a1313c227641dd80e711f6280c4f786b313d21e7c3c889c1009604ec0878119146218e4037801500e218ac3178d110a22163438649e98bba005401989e893df23ec01a8015002600440198bad138227bc67f8c5b13ae282c4f9c2591d8527be00a801300221e6c3c880231b72275a4f4c72917c92786012804f143d00be0128a1f005e27bc027c6451ff100be4fd8013002200540198201004a287c68289db069e443c51383bb01ce013c50b913d07760d3c017803307be1e64158824f11f6226431c8a0b107b04641d8404fa026286c02789f307be1e848a1404f8e3600540098011044e4532012c201009e00c4019802513ee109c1ce40a184de1e32012c9fb221e289c10080150026004441e89c10142284c4ff8a23077a0d3c4f489e1006a00540098025002200cc6788d8f142e33fc393878f0ec2280c01187cb2172227c450867b084241d4404864b17062e8c3418687137645ac5164d8f877a0d3c4f48035002a004c0128011006609641d684550e521d843e587df113e22840118421083e200c42188bf0ee6154c80d49ff802a004c00889c10142284c7db803500663efa050c3e7002a004c00880a1144610b44ff899f12e6004400980151446089c1de834f07060dfc0ca842500ca0b74172828d1b120054009801111ea363c011884b050a14742d349ff8022004c00a8a23044e0ef41a789e1004a0e0c1bf89ff13de388c8a4871f0e3a24040708f429c7b160432d4e23832a00440098015144627a401287cb05ca10944bc8bf90f9e286c47988b093ff0ef41a7822707060dfc0ca8cf1127a0054009801101ce0374516816713fe16d488d40a1844e0ef41a783e713d20094821838306fe10846198ba31a5624644b4893d131233c405080e701ba059c4ff887722921d1c3e684a509b23c64759833499e3115c1d781c1118530ce3eb8d89132f155c44f40a1877a089c1a7837f08420e0c1f3893d0142265c503c0b902cd265e1de9043004a0d3c1bf842113d2227c3eb891912620e0c4cb8f892269265e4f789e9006a00c400a8013004a004451680ed0c8202f44cb89bb0d22172c30040a193de0ef4113834f06fe108420983832086013c4f489e1006200bc00a8013004a004444e91492262362438f871d145a155c4808ba3016e0ebc6a784491706))) (q (q (ReplayFast.packedGroup 6 0x1f2c1138aa114e222bc44688890569421e5448a9524062a0484392091542382c31f8a84a4130e247765087952a13ec39b806b06da1ce412592030e321f2c6ba8a71210e093c3b85207a08e181a901c72f0e522a449038a990dd2480c54a520791f21ba2901c8ed11c62a848098aa4a3fb12e42764e199c3222fa849c17f0ced411e25c84e89c531ca45484e25897246a26b7c6390dd1233654486d11c491e2e1a99046871729e46b78a95071623343c78a990f2629c43c5810f150228a405780ad0146279c08c811d023629b40ab815101b638a4849909b18fa23145c350938f16043c05680af023229b40a880db241219ec7188d59150938a61e08e28918b115440588c49c530244047809306b20f4c823903486271154405832f04aa0c4a466c78b021e02bc0568091011e024c5488e292412230c849887b14f20e8c08c8a6d02ae05441e983dd01b6233481a50e781b637e2849ca911c524824540878b118622fc18881bf1452028c0178b8314f241e651489e719cb046c1d390e6871735bc54a872f150235bc54a878b0c16024c1c58a911c52482483c8a85117e20043c1850f0b9a339283cc10f015e02b42db84d50bd6036c0a88a6d1abb046453c438b9ade2a541c59209117e20046ae9079150935766ae8dd58b9a3ffa6aec60b0126339e28787828717339c550878b145202cc05880a313ce19ec44f88a30f960b941c588c3117e06fc400831110de2a644048e310fa62e0c5428e1717450e2e6738aa10f1619ec44f87cb0716184c3488a8524063496262875899cf1f9c6b78a950f16043c673860b0122023c04987590eb6131410c91fd206a375454284e30a1e349406d85fd1aba0e1a692c091011e024c8498f3f0d6e34926eac0af015a16dc2f580db01ce37528fec75b04321d64262810f19ce2a0405780ad00da423c11d8a7123fa2a1427385b70bd612cc06d815114da012c144824f0f1147f627189ad0b9e03f430190930715339e05780ad23f91e2e3c58a85241635bc2db8a950122023c0498617221e482479f867b1c521a542f3872715421314673889e8f1738c49058d6f152a182c90486170c3613c445f92070f16093c3088a788f1720043c5520ba41a482c5428e310bfe48242da8616a41735bc54a920b0f1e2a643c98a71150228a40518091011e279c04985b70c2e443c30c91890d82482479f867b0d2a179c55084d10a2e228c44f82e51c2e2e8c7a98b82a41b13149069215150a179c33d9212a42b48347189213a412185a906c091011e024c2db85bf150a3cfc9068691241148366b78a95241616dc54284e3011e024404985bf1e7e1d443c787930e4e2a0445f88010f863f3c53880db241a29b4908c3cb241f012c09d520d917602440478093020603dc81a87fb135a0b3c53e520b80da2a447149209117e200430b8d730b6a21dc54285ff098a13a46ce8b809bf30f1c6fc5209816602bc5f65207815e02b404783b71aae29b4902c15702b2032409752038b6e02cc05786150d661c3c33d85e6a3fb0edc0ab8de19aae29b26b7cd6f23fa2a0451480b30162028c4f384fb1a4e186c86288770b8617044008803101a230c3b88a99037e1f7c7ba8de110dd35be047809101261adc79f80af0d6602cc3878691150a16dc34a8aa10cf61afc3608a290146279c2f38d6f0bd2227c45181950ab20b945d18b83101e1dcc18688c0a3fb2a448fe86e8a403040c30151ff8e8e21e41c151fd91ea23f45509013153147ee046895904c147e63f484e10f82166c26151f7869221b28dac793236947d62208b908c2321ec30850a39702428a8f9c1ab19aa47c600f8108a3df0b3c3e351e787360e5c0d491e6a3db0d841cb91eb885e10c403c51e986c61cb41cd83970eb61d7c0d4856f23cf0be403c49d5921a27528f2c36706d228aa8f1c2cd08120c9c3e150c1860643028f0c7991851477e44f88a30fa6107469551dd85c60dd4033887d13921cf43ed51db898e17941c3838105c607dc1aa8b94a3af17248eb51d98e5a1d828ebc6350bfd47562ec85d71455474e2b881ad00f13e062e28f80a3a30d8487e51cf8336060a8e6d1cd0d5630dc65a843511613cc632d86530376063479851cd916622bc21b8cb4a39716e443e44459722111445951c98f2e471e13587849a971f5c6a551c58832107c22c89351a55470e37291c188ce23528dfc835223146f653c8019002e006c51551bb91e60d2443a51b98d22438a8dbc3650e5e0d8c68b83610a9a159425a84bb0f061e341378de7236b1e5c3ff51b3805a00ac3a451b194360d6448351af8e7a41ba670c44f17160eb44008ce0a35b03f40828182a217172c8858d14a35729b400c801b002e27628d3c34f1e65033e067810aa34b06a408351a1a3420eb41d7825902322ae28d0cb4520a62c3a882c39b019e394a843c0b1015a0abc44782aa9acf23746b34bf78942421a008c01117ed110e00884429473004451c51018022440248ec01112391ab600886aca08b0044822498b8022262a350c0110d411a7e008869e9f5700447d54f1780223c5a79dc0111e751ff600887fc9e1f00447874f2380223c8a04bc011012d3c360088f0c94bb004452e409580220252021c011008502660088098808b00440224f0580223c12023c011008d345e0088d169e4b00447924e578022395a65fc011197d) (ReplayFast.packedGroup 6 0x36545524da18c522a242998aa1145202cc05780a30122023c4f380930e26233435986c7154a2a046cacf3f0cfe16e42f480e50bce27dc44f908d0ca622fc46184d105ca06ec2c0911c9aaf104c5368a890a662a84048808f012637846ab89f711463cfc34486870d8e2a046b38a751a772a242e8862900d619c42a38d3a9acf28a405189e723b61eb26abc4130a662284550468d8f9618a45448533154202cc0578091011e024c34687130d8e3cfc66cc67f113d1a3634687df15311a3653687cb0a661a343148a89154201ac048808f0126336481a80e713de3cfc36385d10ce619c469cc547110a01a606a806906ce26b2698c109073933662998aa100d60244047809311d62a9444f88bf0cfe200c79f8a950d8e174451a8d3a97ff29b41db83c9079629d453882411a711a366d0832d951218a435989af0a662a84048808f0126227c344867f0d0e3cfc19685d10aba1a324d7c5790b0e210a346c06b0122023c04981c1036e34ec81a80e7079204e2196ca290146279c36189b7137a2e8c486832d10162112299c8f50a6515762a386708a6737fc05980af0dd21c4c3598d9517fe2a7429983b71aae29b431d864115122a0454287cb015e02b46b9810f029e036c5018f9a8a6736543e58dff0dd238cc5488533151218ec3198a6d150a2a0450180e7197a29d2299cdff1166336454880b3015e37fc3898d310126023c30586e71166104c3248aa51b2a1f2c35986e91ace2a1432085cb14da2a048418c7121361f2c44d8a290146279c11082290fc2240c4838a99133631f4299855d070221ec45f918510162e0a2aec9af150a028c4f380db01c6181c48c868d098a15726b3cd31154a02cc0578dff0e261acc6ca87cb1502347c6b387e115310146028813e9acf16dc30a86171452028c4f3871b095a22fc461880b101206fc5c18fe720f2044c7ee4d319bfe22cc466808f0122024c6ff8d671e7e16fc05980af0e262ffc54e8e191a621acc30a84f11aee20a4767824f08920244047809314f210f41d6834f206938ce3f38d949c332a54466808f0122024c6ff8d671e7e16fc05980af0e261acc6938a8097ff1ba431f8a850c722a243228a6d150236543f38a9109aa34b45ff4d959bfe22ba6a6c0b3015e1c3c363838b151134860f889ac99970b3c4d647ad879234840738cca80d71ca454887ad150a01ac5508e390e322a0468f87cb0f6723d445744bf897e14423d6c72900da411c047809101261eb479f872910fe01ac5508e390bfe181c3978a950e6e1cd44d680f714da18cc5408a8909f616fc69a8a788f5b01ac55087291c7221fc30387370e6a26b407b8a6d0f5a2a740498091011e03f481a83c9019619dc3d98ead116e0d446a6406b8e5201ac3148e331c6201aa5dbc17f081d01ae3948bb70122023c0498a910e5e1cdc39a89ad016a38641db806b206a480c54291111b2a2a248ee8a6d01ce27bc79f920b14fa0d4480251dd90fe048c8ad51118d0e1f5c44f4d95a086444407485b71452028c4f391dd172636528eec0e90e32028c4f387430e8e1f348ee51118b6e28a405189e722fa35642f586890d0e4442901c0930122023c03590350e6e480c39a89ad176e21fc30380cb0192345479f920d240e2a22906c7350e5e21fc8ad52078e3216fc43e834f14f1480e036904680d71cd439b89ad10fe01b490192070e6a1cdc4d68a91240638645db888110fe02cc0588091011e01ac0498a8507a2091c1ce841313ee3cfc33887b30f72121445088710f9a2a62905c87f178d365638c8d949c332a4439a8737135a220443f87191c32480c1cd82190e8e13143038d951509480e5db887f0122023c04980db019603f43398a8513de3cfa70cca910f5a2a743978a950e6a1cdc4d680b50e320244047806b012640d41258e190fae1f649018a71078e29841138747230e261c90584a10ee2096453c520b93ce028c48c8a292416094c48349878842261c1c3520b9452028c4f389191a56241c494835324130aec1015203816202b40488275055538663978a950e6a1cdc4d680b5176e21fc38c8a29016202b40518091011e279c049889f0e8a1d0c6ba8229044213142ab8a710556093c3b884a1120234ac3448685150a3cfc6fec607019619ca5dbc72f176e2a946fe872915221acc05980b1152a404c54c88bf118632ec4008e19210f1bcc4384e198892220438c8a290146279c3e587b5113e22843a1874508260664170855708123d3c53e4dfd9c322a6454087ad153a2edc552838b15121acc43f8719016602c40568091012622fc46188010892421c2ff8a850e522a4468f8bf50f960864438886f0e5e1cdc39a85110f4e26b4316812314f209d477d82ab14fa12146fe5087816602c403690470e961d344374e19976e2a943598e189c5316fc6934d9f8122023c049867f0d963cfa5dbc6b30122023c0498a810da22a243658f3f0b7e349c6cf4b998f9a1d0a3d6ce29240618fc5428a810f5a480c444872f152a0e2405980af0c721c4c54486b31b0d1eb65cc8a99016602c45db87ad11ee21d25dbc0b3016223dc4394b998e720e2443f806d176e29d48239087150a181c07e8b98a10f421c55087cd15021c6468f5087976e2ffe5ff8a74976f1ce490183890e3202c4056806b06da1cbc39b9087152a092c31a8bb715022a143a187471c16)) (q (ReplayFast.packedGroup 6 0x477629a91f8a3b70d4488f408f8972023a7bcca151ef1283e3f98a0e9e1716747854f2590fe3c928e4c82323913c260558f089ed700fc7b54f138e663c4a8cac73723dd42464148ece9fc30b648484f578e563d5a712c31d1fc102ce2c980b28e9b1d3471251538426454a8c2c20723293e660688f98a2ab01a400c80170036275a88ec069002e006c00c8d1691c301a44704fab80323eaa888c42d116541e62628762a00b0d5c1d84ff7889e3caa7eec01d0476394a7cdc41322753dfe06e8382816343040584ee1803a041a756c8770bd13a0600f81809c731e6c6054e3397463c22718c0e707760e026e4c79f1b9138660818e1587ae0e6a6ffc2411bcb0f441cb4dc98c860f8c44b4da386d222126d0c2e105ba0a1a6cac20f04dd360647c8f629abb23947a34d4d9f8634e614085289a6f081c1234c7d89aa2a9610c85ef01b60e7a550c2cf0f852a763e68d749533118c4694a95869e0ec2544c11502792a1638f81f30e8927564ea8814950300842874a7d885a22da53cce3f14e3203c460830d0a6529b61708ba494530d3c64649e7803e041a4d6cccf0251231624885e68c53091c1cb45338e361dba1c5c7d11a550cb615a82b3040a092a059c4bb0a2102c64058848815f1f2c5e540ad82323a22049c6411b7d01b62df806b8d6e349a034c0b111f62a744758aa511fa0cb40568a8500d602cc0578069151218cc2e4870f1a9a1acc45f880114f23bec53e806d110902463428683174501b619680ad150a14cc035809300da3b841b485ff135a023e2718e8080d302c44758aa511f62a7419680ad150a01ac048808f01260e2c37980690d6e3cfc2e586711a723452051c8370f8501a60568a85016223ac55288fb153a0e2c3208a6d0de623f454c8533154228a40518091011e279c04988bf118631f440580691e7e16fc69b8d711c7e02344c08459217643c48ef4069865a02b454285cb0ce619c42a380690c511ba600e81808c5301ac44240b1865a14cc55080b3016202bc38986b30c521b2c55286e9153222fc4618801089221c424c88a98f9639da374c533154202cc057832d0e2618a43658aa5015a2a14374863315121acc3208a6d1186112432480b10146279c6e4849b09320edc20988a10fa61f5480e81970326357409c4629815a2a1437486331512023c04880931e7e16fc05980af065a1c4c3208a6d0d663602196c0ad1c622a12056c0ad065a02cc0578091011e024c2db85b9151218a479f863b0d8e1c3a056c8a9154a0cb40568645153a18ec544853315422a0463f8d95118a19ec3448a95153236845388a789523230c53ac1bf0c2d29c663f8a290146279c72d8d5717062e8c85c87d5217629d44508a7d08260b74170836110963f0c5488d03073229c406d85eb0a3a0f041464da19452028c048808f13ce024c1e98a79206a396c6ab90b917492a562998aa1065a02b43228a8111522a9431d8a890bba02cc05880af11fa3b2435988c31a4e112454a84991b4639da462c8a9154a0cb4056863b151214cc55088c50d7e1b046d08a9911fa38526f0c8011b6136864548aa5065a18ec5448d950a662a8451480a313ce227c45182e51c2e34ac71f8d5714f123162998aa1065a02b431d8a8911522a946ca8a290146279c4628a9922ce227c45188bf1186185c1728e17101606fc5d248c591522a942998aa111fa3722056cd9511522a941968533154202cc05780ad0122023c04986e911f623f454e8a99071618a43878d4d14f21acc79f867f0bd2036c0ac8a290146024404789e701260edc1e99035069e33c445190b90ca622fc46284211efd36562998aa10d0e227c2998aa10d0e0cb43e98559153223f4374863b1aca2a226c9c6891145233634384d10bcd22a6475832d0a662a8405780ad0dd2233432285b71502364c45485e7098a135454885e901b6365454a84fb0c32043c0a7806b1ba2367e3ac876105461ea26cac533154201ac048808f012620a446886b30d963cfc6c1c653113e14ac3e587c09153364c4668a810b6e22a46c18a950f1e37926c1ca811032360a6c9c533154202cc057867b1b3e1c4a6c1c0b1016621c43e58e4f0fbe2a426b7c81710e51a363c888928713455426d432d865a0e242ee868d0dd2182c3234389865a1a3453680b3015e0e2438986b31b051a363468d929acf175c4424d57901611544604d3b81ce0e1a346c887065a182c2ee88eb0d1a2a9269bc1170d82185a690c2dd1089332e2c38ff6978f17645e34bff84760e72346c64707150cb6544832d153a23ec6b7432d94da0cb45488bff0d1a2a925ffc8eb11991a363148533154202cc05880af15021a343e587cd153223f43898f9710e11a3626a8d1f1406228444f87490e3a1c7c34382e11a6d0cb653685dd1aae2ffc6d0868d11fa2a64540808f0122024c5448d951bc237fc5528533154234ec81a832d1142228c3e986891acd0cb62998aa12172039c544808f0122024c79f85d10c5228a405189e70842106453e86730ce205fc665832d113a1f4c2f48d2b1f0a151c6904ccb80d622fc40087c30a8e332a69dc08f0122024c69d8f3e9bff23ac6d04de18a662a842dc867f00d617a40738a750bce27dc44f84c509a2131c17287611a6e08641208a7100960a240ff81fd10f936562998aa11452028c048808f13ce024c35986d10d8e) (q (ReplayFast.packedGroup 6 0x228c33d85f1043208ec5728db515f517c665f887f17ce1d845d485f110cf219c388420790fe081a883c5c90b9e173451885cb110621fc883918f0812081e10382c31e2d463e167840f039e060a883c5c9169a173c2e68a31110601cc883844911861acc93682cf081e073c0cd918f08be00628c7c5af11fa1c4a883c5c90b9e173451888831d152ea643f870f0e2617c43b0885d0ebd10de2e485cf0b9a28c44418ba908c6104c2e485f3168629e488385cf0b9a28c42e5888310fe463c21b81ad033e06945a584111142081c3e587610eb617c447388d310ae1c5a8c7ca31197e4a6a883c5c90b9e173451885cb110621fc03a80771e2e0864103823b253a463c5724a798b92173c2e68a31110629e48838b4b23f21f2c450841317530b3c5d4529d8812103c2358182a3f3220c2e585cf0b92173451885f3168629e48fc887f0ec2139494dc2cf0f8646544178548a53310ac2148078a3f30864103823b15ca118c204918f882644ec57d510794f2220c94c91069d5f10dc21a807894f317245a685cb16822d1c2f98b4323a2173c2e68a31150e292c504888310fe0b3c53c84491182322446188011006202c35e8be30f862d1471f87cb22021f9c3f481871696496c450889f0f1a1a0c12782691a5636845664a7994620b3c20484110826067c0c19101013a46548ce876115f6086411d913b15c917ce2e4873925323abc2f98b4714f2104c2168e75169529e62e485cb169a173c441887f081e10240e784490306230403a807310021f0c28187fe8be717247578b4d0b962d0494c85cf110621fc8e68b4b14f2104c8c7840f0812073c2248183239e2304461807510021acc2e485cf0b9a28c42e5887f17c61f0c92d854910c616bc389885d0f0617cc5a24a79950e292c50488a111461f2c3ec87d70d0a1f0c6958801102e230445f8b4503861aec53c4eaf8b924a644418eaf220e2d2a757d2990b92173c2e68a310b96220c7578b470f9a22842098ba89d5f220c94d8825104e47e400c88a108d63aba94dc87f0f861f8c5f185490b2a387a94cc5c90b9e17341678a30a35b46b41ce51cd91e2473294bc2cf042d47462e48afb077a2b941db83c31566109c8e845f38b92173c2e68a31059e17cc44185b510fe4a5c38d887d0a6623041d28afaa52f1c6c40088030f862d1c3e587e116961d1410c887d1142104c1b8839d15c94a5627d86b7164534764608c891a394a4e2029260a3eb206c40e801680d301a48fa51d380d2474a8f3c06923cd47b603491ec888b01a422251cd80d247328f4c06923d1140e0348502802301a4008444380d2110a880c06922012476034891c8d5b01a4356495b80d2256a822c0692089262e034898a8d4301a4350469f80d21a7a78bc0691e2d3cee0348f3a8ffb01a43fe4f0f80d23c3a791c0691e453c360348f0c803301a400c401780d2005a00dc0690035395e0348e56997f01a465f4c3780d230da737c0691cdd0a9e03482a6996b01a465a4bb180d22ec2617c069185d33f60348cfc97d701a45f54bd980d22f625f3c06917cd014e0348052976701a45d9407980d201e25d5c06917552e460348b90975f01a45d7529185ca45928c7c40f0812073c8c7528f8b7616f45c4528d84522fcc172837ea5172d5c7a18b76a51301a47d580170036006402389e8a50f01a434e869900f14a1608181a5034e43f44418602a5070bd4125528180d2014c155527f833e060a80bc0690036405a721c0690dbe1b84721527d8ade15c4303527b80d20904847875f0ade479a93ccd3f10f20ec293bc7110e2a15a42d951eb80d247aa93ac2f905ee0e7a939c0ff07a63ba28b7c84f22dd4066034801b203149c60d09214a4df0324094491783ae245a936c0690d461a9c03c526b8d3219da934c3d1048d44664189118a4cf1f1c3e0832105a149960348019002e006c4df52638f821f1439b9261863e0b4292fc0df07a62ad292ec06911de1a7a92dc5930976152292cc0690a7e01e434b81710ce5495e1b4836713b5495641a88d8a4a716cc3895215839a4852431c71110c61c3a928c4050f8d493e193831f0f8549363c78784a497135428f5249858e1f0a923c55f0ad61f02922c3c315b9490e47e91f6a483096412e822aa47f07bc38a523d925234aa503c6590ca606f4503523b8daa48e641288d0a46f119c2329034a46b0d1c24e523380d221b443583470b6230dc61788b8824f049c04a523183a60362917c7cb0b4221aa916c44f06ae0ed2915c1e7206948a62d9870ca44f079c3885225a0262bb2911c0690dee07b415388708187030c0b3522184d20ac290fc6390c4d187636088c3037e18722c0c8c3117e194c18885811a3948762a285470a1d322e32283e11915486e56f835715b948665898227158d3b967728ac4a42f2c5c3e68b12a42b03440c0520780d2235490388d0947301a400b8a38972f16ec1108b96a4270494315520d8dc631ca905c0690032006c00b8a22a40f074c5d95203864a3eae0348faaa3f31f3440c8b46a16f001485b4ce186ae33824c2c877130910561b684148e4b09dc39247fb91761fea8eec73523b947be034819d00f142de01d90b69d5702ac75551b190f246c28e2c4212389105613b84148e4b22ec3925181805646025c9c02b172543e601f90f88ff70db43fd4edd8fbe3b727bac03d1ee9) (ReplayFast.packedGroup 6 0x4cac2ae90a296ff17645bf8016a1474df49c484e69bdf4e2c9958def26ae4e34931801f002e16748515263a65637bc9ab85cb214a19dc0c0807500e6411c93350a3a146498c274538d8b964294338538b864e428c9c3533796be2dd45b9933716cd47f657f83c3156d37be5d3934b270e37bc9b286711e1616748fe926380ee498a6f7cba71bde006c33b84ed10fe4e2603b9266a70f0c9c7949262a70b31444f153839186278a9c0c0170b2a424e2ec90929b5f4a6c1b28daea6ff18c4313863d1f314d4658c8b7526a22b5a9bcd379163545b623d916ca6fb158425a84e6a6f72c6c5bb937995b21c945785377a5360e729bacb0f0ff62b92805d00b13d94dce9a18b0f1ae22ab29b8d2dd0c59486690c8adea6db172c9b68674a6df2c241de8af2a6db4d7c30150878de2421a9b5c4b30a1d4da612482fa81431e640505367802e008a9b2c5d70bb202626f7c01b002e37bc276536391e621c29b0c19f24294d7e0659346a6bb03447cc934702b14d6e2eb85d9012d4d2644a84790e2d4cde8098b6c846f08dc17d532ba66e4cac9ab934900314d665b28ad516062aec4f98b468c3f187c287535783ae073c68a53498e6e493a995d33700424d24995872d0eaa4d5c00c817d03ae19d429f84e6a6af0d9c19193558592085a9a9c46908d60062995d32b26934cdc9a453518e4a2bba9a7cadb16ea2bcc1e38adb16d62f04584534d91fa21c29a4c02109d6139c396875500ea15849a4934b83ae073c33a5349803a00644708181063e19dc4418216a66f4cdc2e587370a8a1f049678670a68f06740c04d8f8b2a363a6a8cb4d16d635445974cd186a2334299bc545266d4d060aa81570346043299fcb390b6e2d1a99bd337267e1cb46c79340a68b30bc45b5343961e16dc5865341813a008400e8675030201d4273533fa66e02745d3801d004213b403a818100ee19d42ce9262a67b0f4c87e533b95b62d8c5b58a9d15e54ce65b284fb16514cde2a29194a66b0d0c17d53338e662212998c02109ce15848ca532f869e0eb2996c34f17814cae5d39194a653159c273518da31a200c39789d6a64f0ef48de4d41812a026441c88010b961a4446088bf08921acc33887bd0a7e16cc3868c350d22172c7e7819d1a82060424581ef08120d8482e5325908a210c450889f0b4a066416e901ca00f154c80e4f95a00e21f422a8f94a6472e241d6513fa27e2742990c0790a7e3c3298fc1d3039a104298ec1cd01a204ba98dcb690cfe2d4298cc4fb0a3d4c5e03a8077088d4c560ac8ebf00a948fe47e923ea6270da4208455d8bae1572988c44b089a2e0a987c24107a20e7a986c36306ce2bcc20c8b1c897f21fc393862d0c56166425f530b8da61b3c968c01925a1435e47e90d6a613159c2b68716a60f0d243cb82b2972f2fd45da85ef172e179a4ffc36113fd4c1674286069f6b1a6c7da53039aca179c2dc8b40a53f01e494d929e9a831c3c6a085fea6030d7c43e52ff910a0d8c1b28046a5fb22041cd52d98e4e09a496c52fb8e4e1e0c3c6879304dd4be6393879325ef08d45f252f5898a379a979c36506c64b72978c63724014bbe11e839ea5db189c315850d25d7049451c49e182062782974c78d13d21c9c3d54f498e4e1e4c3c2415d82ba3d22973c32304dd4b963028edf020d4b8637992e0a5c719ec2ff52e18dda17fa96fc33d05554b762858046a5b7480c3c452d98f261e2296bc50b0f194b562d98716a5a70c6443852d1802e006c4f152cf8b3a075c1938018a59b20b44158a38a597254448c52c9903e23a446b52c78a8e499a962c50b0a1a005c02352c38036005c00c8a30a5834a2488e877710fe18c295fc1ab0211284e2928a130a514af603c84e50bfd4aee03a81a3257316cc38752b78e661cc402152b59ca604240398246a5670f2c958c04b05114abe177834aa55b19049368602a55708ec1cd52a980aa0554385814ea4b31b3492c52a787ba07bc0a952a5841e082415752a386ca0d8c4f152a1862e0d2a10ac7c50f82085416850d99ca2436294fc0ff07314a7633f8658a53710ec21c8078a3a3474433951f98b9634548e8c67102ee14fc03c518f90fe1f245248e24a247175c2ec89d6a20f18d42be50f191ba3b6a1f8c3f507e20d741af841d08362e527aec6a7054d3c6e11983969b6b1e147ae8788975323bc3564b798c7e3e9a3b3c23b0ec1081e5bc85c91b6a2ea45a68207161e2a1c52585b51e362bec1ab844f19e20eb4325887d0ece347278dcb4d17162bea5bcc5c916f22bea6dac5c917522d342818b4b040e2c3c2e58b41150e292c504809198ce02446da8e6990121aec45f4db588a642ec8788e3f23bd024663390bb1186322435e8e3f170602448ef4b79876e17242e785cd1462220c1de83c307822b945598acd02062de22f8c8e90be2209c412801908ce448a5d4c5c90b9e17345188ba908ca119c00c88eb105e17c25d4c5c90b9e173451888eb0be223542ce86d714f320c400c45f3859600622f8c8d111a6075c36a8465003110de46f86ac87ef143c3c642078b9221fc2f98b4314f210dc5a691070826081c22483f7118247344008b4b1cd22282103c5c90be62d0c53c8437220e173c2e68a311106081c0cf8db6840f17242f98b4314f210dc88384130b9647442e785cd1462220c1038411239a060c78d8b4b038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c34a2a54538b965132a27c0cd002e180c37a8338a81b04049564e238a8a388a9f7c2c106760bea9ecc357270f0f049f75361937e28ac2279384a55317cc9c3500fa81a4d7a19cd4210cda06bc03c82c106720bea788d15709da1d2c4658f110f263a5420984c50c924aa42ee85cb09ca4a6c724937b26a23cb462093d91a2a1acc9b086030dea1bcc3208e5f07ca5154807849aa87b0bc422353d98826228c450855b1c9219240ad8e5f28aa065c1c08af315be4f6456e52a9882613149be84e7286e1f1c03a85670d9a418c0f39449056e19d42da85d10e26191c0ad9215090a4aa406d85eb161a2be41ab83f29e23455c276874b119613143d4942509ca3c429b0ce490826036c0d4844705d61f0c4008f69117e4dba7b4c8bf07022bca788d29b0b961774a25944d0a224d84442944f1a2a1acca2980cd002e180c19e86f50de6126c1db8f111c92104c3248c411cbe50f440087c305d601e40c38f6928ab2284451855b203a1f541718b0322762bb2a29d44f1a2a172ca25836b27da2004359943d917e2dac5a6943d165d3da658d8f6916ed514668d901ca6c31b1c3199360a84b4df427390a30f821f1ca108075003a509404e8836a89f067c70753618ba219cc9b0862ea89b512c366940d0ce5512e2a286c90ce14e1e3e19203270e20daa24c6cd143d511e1f681bb02d151165a28d711571510e55d8b03267234d2a20c84905be210a812c3f3204a0fbaa1fc4fb0ee502b65858b15161e2bd40568aaca817005c0ba940b00f150f627d90c49247067c491543b95ee349c58051579196455a8c8c1a9232150e60398175012e0b42a1bd37d2146508400c5435a59608aaa19c5eb032e179aa18c357160950be88e8f131a2d50b608d90f8a85742949f35429969a2cfc584912515814dce9b98af4a7ef032402144eda7ee13b2a13c3d1073550960c085f30b3a19d2a11d4210a7e4fb43e182c127d150863e083210f8d507e1de83c915554f965898b8b15fd13b69f284ed0f455076a0d880316063bec58b541b962a3bec580513f802e482c8aa8019227e4b42a0cc2c1012e505e1338216a82b2c0c5769413877a0e02a08c0172416455400c89d10046503e3e69128a81b026c41b93e0a81720c4a04c2c10f85501e0bd8094a80b1f348ae44ed9d2a1cbc27690a509d24f543e0926b00ea20b40e893d0a8073a5c3978e951aee1b8446490910f860c7488e44ed8e5e3a545f084ed174e01dc3e390630be6499aa00c83504d61e329ffc23d072d4ff6363857ca7f72bfc8098b02a7f30d8c99953e5a7ca4fde2e584eaa7cb4e249f293f5a14a418a9f2d3e5278e0d2403a856109d64f5433b93e71dfa180c8fa9086a7e72c745bb8af327e310641f953ef889e2f029f6c7370be61f0a9f5c737058a1f1a9f0c17102f64f8403c53e980f20b4407d8096a7cf19c49ee8676a7cb42943d388171b214f8e47488d2a7c33ecc04a521ba6be0e72724ce4924354f7e2278af8a7bb07449af53db90460d049a651379a862c6a52cc15914b244da9ecc357089e39845c58f5f19e240fc644841d0c9600ec5d253d78cea1c3c0e2936ca7ab4294274856d0ce14f4e1138af0a7a3005c0c053cf8d222f829d6c3d5073109261b08248a7271e6c27448cb91964eb425c84b50bae1f1c9278b81080a19e40eb9392a79b2bfc1de8ae8a7970b1c3e353c9967e35945a653c78f3a13a29e2c88506d20d9c78253c38e9622129a7cb0915e60d3c9a753c19f3218ba124c36704914efe5a58af1160e28a455f4cdb8db6336a9c7c361271d3c2e92782c70f861f1c2a288369777074c51c48cb91962eec3a5924f275a00846f78f0b03ae006a9d6c8cb0d224eb29ded37516994eee32f87c10b3a20da9dcc5f719a94ede02082aaa76b239464a53b38d2233529d8cb191b7a2bba9d7c36b1c1e31ac00b4d958e963a543c98bb910524dac6ca878c9bdf175c6f753ad99aa232a9d5cd6514594ea61e08bc0a74f221477a8365012937be00f85471bdd4e9656d8af3201a2b029d1c69700f14e8659e85b716954e7e5868b3f0ff62b8a9cec1ab035a0e72995c09d26554e6e587811915594e6694d930ea72f0c9c4685395961a4d0c2f3539188f211ec38a5387842e025a5d8c8df17612eee4658bbb03ae197c9c3939117024e4e2ce801aa723232c9c4c56d09d12eee465856d09de429427485cb0d3a19e400f8bbaa6c74a6c1cc52d3864e4b4a9abc8f91ff54cae04f846c9bdf37bc33c5263868e4d8a928c71508f222526f7c1a11777073c0c048cb88924cac46592510e96493c6f784e326ae233c931938101324e2a467c5cb24c6233c5dd87c2a4c7172c68a840313c937be6f781d7119649443a5924f27124cac224937d24c537be465937d1bdd4e3e8f5839ca4a34e2492888cb271e4e44995935708924294931d2630b3a006c9c5539191960c9c8529262a6774cec5b8538fa71a49429c4c46311954946465932b174e4d2c8498def24a2498c2ce801b09d5498e3e087c510fe101433b5251864e2e0404b4def8ce219d443f9250919737bc93184e326564d5c3a5924f09ca232c785844927124e2e00b9384a713498c9ab8def0e964cac27286cb1197172c9278d1516fe0604039819b24c21f0c23686710a8a232c40c9252a4c737bc3a5924f2656498c0eb8f0b0036428a931cdef0e96) (ReplayFast.packedGroup 6 0x20a473e850e94fb2e9c0568a7d1a830d9c4f24a7d815a29f45d380ad22ea36543c78d410d662794998c3690046278c992d18d117d35065d380ad22ea1cbc6ca878f04ce1e4c3248bc70ce2474402389eb13b6010c01b8983134e008c4f189df1456288c9be82d3058e3cb41a785dd0f86200445f86311aae33c451886bf264a2e0c6a087d31746190473689d89b2b232c4148e7d1b2920f61dc883ca30716642ce878ca2b30d9c698c73326aa09b400c42c38586085a661d3d315b12e9e2e584eb0bb217442e585b510fe232c26284e70a9645643c7879319862e9c51680371306269c5118a311a2e008c4e0880123aa50cc8428d2b1a62278c63f8d57230545662e5937d0ba217642da887f098a2e9c4ef8983134e448c51884fb23aa147c6938d8b0af21f0440091589d3323f47644cc394fa02b25d3c5cb266202b2133c0ad11960d845d382670ada17f494391eb1d324e3a133c0ad174e172c1b08bb9174e099c31f8fcf01fa232c76b85cb015a516c66190a509d201dc8ca93e90f4251861238d0484cf02b45d385cb06c2131413385fb28c242948498bb928cd51a61b084272679519e3d38361232a27444eb871b0e8e519610c942687231acc1c8546382323972a30c75509ca4e3aa2dc3612785099e5d385cb0c0603f406d9201015a232ca30826728c61e5c85293d520c61ecca2d89eb13be27644e08a3114560464908545b8d92516aa31c8cb015a2e9c13385cb0c06518407e90a50f564f5483186cb0d92518c01189e31a823642a31c3610e6608cc134935484cf172c301946101fa4804a3190a50f4e014c9ea90630f661acc36482670723277c4ec89d71462397408c8a2a84cf0d8411980190592099c19f840907220aaaa31c7a328c304141b084e523d6245403c4ba799aa2e9aa2fc39d029a0e5a5d3cba709d5517610c8748a8b70d843998019059210443358884a8b3025c04c80952821515e5388ba4a6ab4d5400c4d318d963a5a5d3c755015a232c5d3909309ce01d41b084271ffa34c2a29c8192641513e8ca8099289b1f04a108836a8930ffc3e34ba786c215845d391eb0eaa10246e1938f058e47baa15c5cb27ce180a9f4c0970132025489f53cfa0262c4a056c0ad27d218fc7e78a79279e172ca1553e989d629e69f4869114f150e63fd942595da2bac7c38adca01f200c3b94a79a7d21394056879f0f221e6c3a58a79284a18fc2e586030b96388c28893fd201d508e5618d9715b9403e2e58e23201e345435980db0b6623eca26871703da07bc0838017284620049de88bf15b62cbc5798b091582012c1dc8119027550969f484e5015a1d541ea929b073e17ec7dd536d8b6602742c7936c9b8b50847118dc4a7d302b43c8879b0e9629e466a9424a4d719147dd4a79919602b49f48a7924d550de3e68d888f731ee4442526b8b96429427493d500ea15b493586e10dbe4f9c9e88603106222244694a79815a4fa42e588cb0e961d54272888511ca235446986e10dbe50e4a1b8a79250e197ca245359a6b22bb2a24d42127d6005c1b54a798b96180c0668a7906d550e664a83d5253617ec1cf54379112235446986e10dbe20c400b801906d54fa627580ad11961d2c47288d50dc21b7ca1b53b3910619dc8318e0e9daf238c76b40ada76602b23d9c5d10d8e19c2056c7b301594d867ba8770a5d321a424d51578c82480286ac5990a21428e06d839c9fbf402ca284f11962e1fec57640d181a2010a61fc5d1187d3bc60ea81cd0ce913b67ef8b3e8627507445f40ada2ae13b43aa874b119602b43c7879d0626172c2728e23214643543e193ed1de2345447e8f10a1ab20748fa91bd0032455493292d120324f644f550a389da0c4c2728daf01593c467888ffb05d60d1c7b4c6f709313c4616893e90682421c3014ef1a8723c5c16093d09b5f1b3468a93e1038a0ce642a88570e250c4e27680ad0e964df427390a30f821f1c778856710360ce42f940ada2ae13b43aa874b11963c4405687931d2a0c4c2e584e51ed222143c98e950b9636bc9a88f2d26c21f0c9f6911d063a4354a1192e91a2a187c3015361905a1de48de926519c24b426d7cdaf1dea4a8c97f942f137e28ac4008b8aa1df3bec56e50d5a87201e49f793d09ed313b43a591571e2202b43c98e9511960c4c27284c50b96418c74a85b30bba1924a2486cd24b2190468a82d327c205ec4008095110a4e9c1a6937b26a23cb46208e5f1ed222fc46090d516162b1c56f8b1715ea2ab49928d571cda012c3e9901b0a4943563fd94589ed30d346208b1d15e643bca2b4313898a4df427390a3286e1f043e393eb0a96159c400873b056e418c2e885b50362512436681e70c8e19d4249815b07a639249cf937b286617ac9de802921aa4fcc72f8c7f1ed22b1c58b8af5062642145d24f69a8b60fca19cc6cd0cea071438940ada2ae3c4427687550e96232c26287a9284a139405640d58336383a056c5cb1c46514c0568d15110a513c2e588850d66388c06a836b27da0064400831b27de01e40f683390926036c1db834d117e3da49868b7681ab3bd49b092a2815b172c71185dd0c924d7c8dc93990c061904442805301aa383c1b58187041e4fb400c880106360aac1db80ad16322dd4a2acb8b160902b67248c411cbe515c460913728aa02b4a2dc41928b32e2c56e545796ee)) (q (ReplayFast.packedGroup 6 0x912218d0310e521e74056946706c21d84121823b270a245c21891eb264214fc42b85730cba22129c2c6b30e522734a00801b002e4e1422493d302ee10c46e1529f87a64a7aa33c72914ca3e5c3e1545b86c21d8411d945aa793074ca335017802e405a818c7290f3a02b49e48761048608ec1b0946b2062516e4f285d70bb20252818c729139a0d84a00883922aa006c00b92c3134e27044ef803709f63fd44f285b50b961874a2d8a2d1002203c86c87c1264224349d1866f086226a48188527009646ac0f580ff035d51ae2e88dc0a8cf06ac06c54598b6e362a9e4c729139a50043ce80ad28b21ca49e48760a8b71dcc12c8a2aa79329145cd87c30f8e2004460844928b64f240be888308214f2652293c928b729148aa8019002e4b0c12289c113be13ec17a8773081209648f249cd903a27329d1c693274548fe31d923ea8b31e7405687290ec21744a008a450f861f1c400881d0a7e2304224940302fa3abaa24c0b30c61500e00d8a3922b550062a2881b0f814f260be826724b14f0e22f8d94a7731a442ff42539c7e259c19a4203843a0d4c1298202a72b0ee4996c34f1b31486e31d81ef10cd3b767fd80789cfb16bc9c848cb93b628ac4eb89eb13820f04996426785ea1032056ca79015a232c74b8266987f175c00d817d0cf1099e133856d1cfa099c3488a790e9602b4133856d0cf6232c262937d09ce007c2eb84b30cf2068403c93b9242a06040e28c3f17360bac1738493076e4f249ca8ce115f6359457c4a358c4e18ec51a4a7984ce15b490d84ef278629e425a85d7003e02b4133856d119619e40d0818100f2071476e8b9b05d60b9c47584989dbb4f0c53c84b50bae02b433c801f04ce06840c0809d0e9651349e18a79096a175c0568679003e099c0d08181038a486c2b680790eaa232c76e8b811736216417584988ccb220c33290dea78f1c0c24c53c3a436099c2b6937d015a139c2eb867903421d2c9dcd3cb00f14eae565825915f14cd611e839aa6634f2c3338eaea553011c021862ea4371a44133519b868e4a6417d4eed8f3613ba757d2990819222e24c888b092539f634884ee97c30c8418e878c8cc3051c24940ad815a12e4133865f2842388a056c267119602b49dc865f0cba19ec262945b0cc222041b487c71e0a0b1c518928727551986330865d08224f0c163928717c138ce31f88669c5b1b6436e801a9c471b24366801a9c370d8421383d508120c5424a4d9586821262698d0c105ba38ca5e9d19b2435219e433870e87230f0457c426784ce12e425a8390974f2b8c1138aca94fb50043d548c982322a523dcc22715ad0e462eb90631c46508400d426787222e9c05688cb1192099c5e386710ce647446ca8bd302fa0ffc17a8a7d0f72236253ec561272615140568a7d0e6e34c49544a7d8ac24e4c2a280971c361f0c3a58e7c84cf0e4477688cb015a516c13388c907223b5c46580ad28b62e9c53e8e2d2126512473ec72f27d138b68528a7d919602b4a2d8391174e1d2c3c88e2326622792464c391174e02b44658e8b119222dc53e8bc70ce2474404b8099058e32847108e1b906e1e448524a7d91960e4476b88c9119602b47458ba714fa4294849867727d21cbc71687c694fb232446580ad07222e9c3a587910f3e37149be85610cda103416382cd00f20d2c31f8fcf11f64642464c8cb015a3a2c133c3910f3602b4852909313a21e844e0879513ae1314133875d13b50e4653e8ba7015a232c26293350722516c73e93c71d5e386c849867720c6025c04c83ff0f8a20dc46488af28213abe26294490ac23abca2d938126aa51629e3ca7d072239f446580ad266a516c26293c71c3622dc8499458a78f29f41c88e7d119602b499a945b174e131471193c7212651343e088c9117251629e3ca7d072239f446580ad266a516c262866d116e102c1b494589cfb232c056933528b61acc5d394031cfa4f1c2b090930cee0ffc3e28801103222fc4f1545ba32a19b46db5453a27628aa70dc8810cda386aa01d3350d662e9c05688cb1d1639f49e3807500ee15842b3909320c6025c04c93d3110210243dd834926994f4ea29932119de4b42745c3671d1539f653e87a707234cd453e8ba7015a232c3a587551c460e443ce8e7d289215843659381a89219b46db8e230d664cc420882c7059a01e40d4940327a64e02a01c9d7004636e44f1533186d20fec051c097014539f673e86cb22a71acca26866d2662102a1c8c7550e964cd453e8ba7015a232c8a99403072239f61b382cf1d42085a1c8ce2328b61acc73e85610cda4df4205840d06d20b1c03c86c7281a0e4273ed0931cfa1f02a2dc6b310321b8436d935527da28c44eb89c113be13ec5158d3f10ee349a8a9c74b266a2e9c05688cb2806454ca24866d1b6e1acc4f2836907f6278c67787c2a893512433b5153974e1d2c71180ad10321b849aa87c327da025c8a989e4a80729f43d44db786ce36da9e9c1d501b14d56370836902fe00d49c05335974e4f540568ba723a20b1c3aa93d326aa4cd29e9c0ad174e4744163874b0f861d5453e93d305f621643d453d3815a2e9c9aac42923a129f605688cb1d2a45d453e8367059e00640be84109b2b2e9c05691d1086b10d445b4a7d9b2a29f4056872f174e42949ea90930f821acc73eccef13c5365674a88cb2806) (ReplayFast.packedGroup 6 0xb1c5cd867b0bce21dca50514d815a51fc35994950e3623f4a4f914d274601e42ae8bc723a205dc43f85b50ba2308ca3e94a713b6269c5118a2d1462410c4cb8a7118fe51eaa53c2cf1b6e37843e1514d8e3651fc163834517364532a52c737139a00628a6d299229a0a4aa51c04d0aaa14a2a50cd7d229b0bec5db821904624532a4fc0ad28fe52748f5807903da0172a3fc5b128fd52762178345058e08f417d4443888622ca636c17f06d2197463684110dba0b3400b4f238e6e0d9c791549ba32a3a2c29f9298a9330da432e5497901a13fc3b65495854a1e9a8fcd28723f1524e1628236a9234c8403c53479a2a1574a0e8f8f27c24d1a80cc0172031523e65d8f4f11855236065839ca9170a9c76e5489903a0d0422f92230931521e8f58361290b102c204817729010c0e7e988c106060c341434a4d8e6a2932a41c55b0e8552061638078a8ff1f8c29f86930ae5265e3eb8997225151f601f803d0ee1367638d947514e2308c45e81c30a661db401e858328f624aa6c9c4211b2534de2628d9d14f10ba61748d36a8f71b045c18ba328f31a2470b88a2a8ef14043b8547589ae1f5c3a148f191e222e2a37cad11b2e2bfaa2ac5b100f1507607e8f8e854b140c1524431962e2e2c58142a5854a2ddc2188b1d27065074394945504820f443b090450fd2440444192a32732151c0d593e6a8ab2dd4579936f015d4e1634486871a5529a63948547270a157433c81a122010a961528b6714d22db4401843128aa2c62822c2410e5241143b0541d94d21ea29e4ca87149624aa8f3c7530fd2479a84cc0ff073d3a86390876c854b0a942188a6927061ea47508b6916de44dc6134ea184823e8c39487610fd21f2c44f867b1d42220c1e890449d434264750941ca13322fc750c6b327924e62684c2dd203502be8ae80af17f50a9653487a904ee1ca421893831c920a9475085d11a12113c51d8a7716062c0457b8afb1b72200c35f91fa9d4339243948d09226e113c5818b0115ba200c20c915d1b7a22fc3e5867b0d664e043b086710ce6086411a823f0a7e3a840ba80789a1323047f68d091bd710648ae8d9f8f963812152c4311c9229a45858b15162e2bd440188c10e160a94587470b89f637ac74442a594d210c456f83bd162a2c5c40188bf0d661ea439493830ba20a94586870b0ec23e8c3f4928722a647bc303470b843208fc1c1928721310a963058431162a29a458b880315be0ef4460844919e2355c45f8a7b147e192415287cb135e24aa152ca69077a1ea4394843127064e046cf8761043208d415282a122760e0c6cc89bf0826036c5568123092a124c3858154a8db2b841de8af69d0739945714a6988624e0c39487df14d23a0c3b082430476499c2a392a313c617644424e8396ee2c743ce87df0e524e0c579835108321d845ba8adb15e60f1c7414a698fbe1ca4218938314d21d84121823b24ce151ca37946d13d551be9c18a690fbe1ca43b08243086208ec3ce92670a8e51bc8ea912327b251b44e0547186ae4ea2891d1231bd2275a990c5cb264147568ea9470a6430414990547382ea19caa38cde9145551be4df946d8bb237a2534c4310fbe1e74534946d16e5514e48689a928a551b65778b1906a2106456b8729082a3812876c19721d938161f688c1056e3812534c4310fbe1e749c18a68836f07040db51fb89f62304609877308a2114c39191faa8d710641a883eca8cf373c87fc72321fd516e2ad8fdea0570f1c1e58aa89797095c8154a6994d22f2c58a4a698e5229a44608b8b158a105456e4bcb9c923cb46208729147e29ec5638adf15ea09645e083b108aa2f2c534c80114d12f2e45f876f21521dcc7b58721120602dc5e58382836f06dc09e54538a4a149c2a885a8a79347bc339538b958e0f0457a53838ea229e2218c43122021fac3f4817725324e8c9a786b327061edc2a285471d5e103c8a3844908be0d9c9c55383a12619dc44185d7081e102c167844927054d3e8e8867511061edc207523988520bb42045153a50e34527dfc34106513e6e36f92389b1f2cb427d8b4a904b20944384bb786d22eda218c0ad08621ca49a791531f364e044f185d92792363c7df924f03ae4b429c0c5d72709454e8a98d8f1f7e493c0eb9016a69f1ca41b39195059e4d3c29f85450f8608e403c883702ee493c6db5153a2a6175c2ec89eaa2a74e149e489ea9f371ca421880ad1f360d843b0823b13ca175c2ec9123289e008c29f866f100647ac6d88dc29f371ca42188f9b1b1e51342a38fbf0892493c0eb801927153efe6c7944d0a8e19b4334865f0a7e36dc9c091529f371ca421880ad1f7e514c2eb85d9289e15143378f9b059e36dc3e1924f106d3e6e2eb85d9289e19bc441821913b6275c0118803118211242058f9b23a9514e05684311f7e1ca49c293c9289e514c29f8545059e08e43e191d100f220dc92786aea7930da40bf865d178e19e4785924f0a7e151403c93c9002d514e05693850132025c41b87c3058e4f4e9d191d0a70b151c26187c10b3651329a7d195059e085c2a287c3064a20da990d2870c0d40c62eb86730ce205dc29d80789d43514c4ed465d82fe2f1c86f93a2858710a475082c2886302b43ce84310e5250044e692d128b61ca4a0089cd25a205f48188db70cb940c6224934e8cbb1d84133ca4504ce))) (q (q (ReplayFast.packedGroup 6 0x2dcc1528b5f16ce2cac59d83391c2a2bbc8218b190832135438d88a30d0e1d1c54d8a1d14be19248584e158d665274083949506721acc8d292c7015a4e8c70a51a5820e2dcca4a86b323490ce608386b30672527642e885f0fca1eb41534339a93a0ce25cbc4d5172d0ce6a5380ad28fe4e8c03c91d1178e05dc43f89eb1b6e0b3ca5681c906721f0aa4ed4a7292a0d148fdc42923f534f62f785e701d234f2a39c7e5293947ee1638bb7291a27aa70ad47f00f23854a3989eaa163135438d8d93044234ac7c28d1910fa0d5448084f5096215fc2984deb8b9617fa217c42f047a0d841cb4d6d8fb242c24e2c911134201345094107820e0a9c3f2885f10ba1acc15289c50b964a1c8a98671033a42947c749c58d661eb69d1870d0e2607ac0cd8d6d0c8d041e08386b3054a271496387ad1bd6172c94394b122a537ae08382a50f5a2c4c5b09495164a2d6c5298a8f138a02b43598277166a52945748351083236f42f1867b156e51fc03c81eb10ce18ec5a186bf0b6e21f438c8deb117a113c8fd54a58f5a041c4e292c70d66525415294a4a96319c429f807902e205d4a5689d0a94b02b4a3f93a300f23854a3989d09c2b08cc1b194ad03c205c443386730ba238523d6c9c5015a041c359949504ee20e4a5187ad1442298c5b48b2d167a2c6c38d8bf529420b8ca52836d29530d4411088c510fa3e142ad89c30fb95296a508b3d165a2da438d8bf505c62a7c51088390c9251fca5280790ab6061c7be54a38b9651ee94391530ce214fc8f78f8e8f5b041c4e294a30f5936768218d2a8f5b4b1c05686b328fe4e8c03c9473030e1acc6ce87ad0e6e52b40b886730b6a1744a3d835110fa37ac38d844f160151ee5758ae115c629cc4fa8a3728f62b923d6c6b3145a276c4ef94a909aa106490d87ad13b136763248b0d15be27f451f8a7b162a26fc821899714e252b46958d9d0362322471f54a3938a528ca4a54ad8e6e50049e4d3c9003152aea198bf8a58f008439a92c6a94702b4359947f274601e4a5194738bb251caa51c6b327461574056947f00f2528ca5494ab10aa215c386871303d6191aa55c73728020d8c11993ed03c2219c70ac64701fe3852a54ca2d13ae00dc4ef89a7130628c4a3dc4d50e36265c53886bf0e8e44a4171947aa9474e8c2e88673033e066c8fa53c9903a4fb28fac8fd00b9271608386b3054a52544e28b6116262a3c50882d3107236bc59a91f515d236f48ae8d930d0e41ea8facdaf234b0d14039823d16fe19ec6be83d111fa01748a5839f295a04224e2c1070d660a946d789c49ac71cd42a384c31ac63c327efcd150aba0d140398077015a0604a5493e1039e0714a46885509360f748d28f8e9b5f172c03b8691186a15746d7935f2345271608386b3292a27147ef82d304ee20e45108a6316d22cb459e8b1b0e362fd4a508b7f118a2bc42ad835104421f7443e8f8513853f7e4e28107292a4f241a2807305a61acc32494a32956176433986712896056c90a817b27a202cc8fa82c10f861c6431888fd1c9221f49a18fdf082639841f78b0115f229dc6ce4fdf85a64fbc8a582190e8e1d142ac85df15062b8c7418fdea9571acc2ae807311fa52a439b8fb32802215c40e871303ce0062a54c9db012a26fc4eb835103021c6c43e85b50ce5528e2ae834500e6228c209948d295617643398671289648540bd80b3002e47d416093ef0f86392410c871910fa18c49a18dbd15c22fd4571548d84620b1417d53c98d662dfe11e834500e601dc1e888fd253652a48a593ef073e2dfc08449c585a6041ca4a8277107219eca4693c9118b28845318b69165a2cf4578871b09aa2fd42f382210b7a16ec4838f85118a271448785ef0fba039ca5154af809a14a29e4c67b068a1acc32488a311fa104c9e487350a8e37bca0094210932079c00d53c98cf60d149e481e70e0652b49a694ab1036207400c53c9868a19ec47e88a30826452c3598499093a112415188c119124fbc724846d265620040d88cf50a224d3437d862f27922d1459b8aeb173a2ae29e4c71b14e221f49a193c91b7a16dc57154ad83ce1c0c8fa934ca2970f748a554ab937e36f44ed548d8c92525413b810705a60db4a52823d068a35f4a4682fb0e6a0b04a0094a9003552965108a63153e2da45968b3d16361c6c26a8bf51aca179c43d8eff03e607d429988bd0b0e203c1fa81bd1255523611e83450d6635f417d82c5058252942ec948d0cf2151400b94a991fa079c02e548d86ca5232a52c041008a0f4415541078d660a9408387cb0fca0a9c8fc8177269e52845b0534f8f96227c450867b08264d3aa50cb69165a393c59e514d82ee4e8c9a781a50e25041e1528107292a1acc056914ca46314fc8ca514d96c2529ca3f914d274601e45e391d102ee52844e8514da94e0b1c918914d0cf62f1c339944b13a205f4a52514d9146104c8cd8bb704622742083c2a5292a45342e586b3294e1a4461a8bc723a205dc34885cb293a0d1416380ad28fe23f4214919b054612740f78107234548c6441887f0f861f1c400866f11821124208465d86d219749188016a94f1cd42a39401139a30faa4fc1770cf1453605686b3292a51fc8a6949f274601e42ae8bc723a205dc4eb94a190fe529aa4fcb37164e2da426a947f058e0d145cd949f178e275c118919aa93f) (ReplayFast.packedGroup 6 0x52b62359499012950063949400a95719cc9e8c713038a066c9e854a9838a4d7aa53cb0d27563cac57c4d159a2a3e3c0e7935ea94b1ca492794a38f8646143b04d338a8a34caa50c46708ca3e6c80b549d904e234aa4ac2a72801344e1e0825906ae344aa48c3c714c1523e5498e1514fd522e08e90f8a90b006400d89d0a8ff51fc59243a98ee20ea443e547f96b62cd46c38b42a89316dc79e538d966e2cc46bc8b1ea69f500c9a3c6db03a6073ca248678a6431b2c34b930183da1c4a953c4691e46025a915d38d2437172c339935f0c0d38ae39b87c30f82084c71551fb8f862204208519b80e64c828a9c463290d29362eb8a4c9fbf048c0214fb3820e20643658e1e9e530b1c6fe8b9b13c53ade9f38f8e9bfb0b1c5db4d63863a083413a4d5182fe026269bc2f505e20aaa152c1011f9d041e15281070f4534ce52491f89a5f35c45844cfd8b4221225cbc5a1108526ce03389b30d1d2dfe1de8d328c032ce48098b3c867f2d1c8098b4a820f33f40834237817a03b2083c107292a2cbc5bb82370d660a945b18b7516d61b1c5a68d87167e0cfc58e86910b962cbc5b586c7169a13ec3598d270c3621ec0878b7f15e64dbc20c860107022b0406d8641254d0cfea4a8107046e1b2436692d1067e1b1c35982a516c62dac38d845f165e2dac5a684fb218a3544400824f1d6d2dfe5a69157158204645844249868e524a11bccfd054a041c5b18b6b0e362ddc1248b1d16fe172ca4a8d37046e2bcc8ae8dbd0f9619eca518dfd1fbd08de152810716c62dac38d94951a6e2dfc1248b971f1e041411b843929452e5e1e885cb0e361a74943843927fe358c9514237854e08da300c35108321a442e58b6b0e36299c5128aa3079221f469b8d4b251a31c46978bfb070234ac11080db120218042e0863316992dfe5cb8107167e09245bb82a516c62dac5ba8b2f09aa2dfc7d9921b169a3ca474c4fb3963a2bcc1a88419167e178c5604b7f820e0a945b18b970f4e2dac38d8b3f16c62cbc68f87cb06722dfc94d807903da47d25cbc10704922c745bb867b172e31f66de8af2972f19ec0838b3f16ee0a945b18b6b0e36228c20987a707a231f23decf8526022402124c10704922f1c8a9855d2532278c3f192308493041c1528b97167e4a1c34c84290fca0b1ca538bb723361ef44f182310492103a5cbc67b020e3ecc5bb82a516d62d8c38d947515e6299c5128aa320862e5c5974fb3884e041c8a98107084e3eca63ecb2f18fa2fd23dec66702fe4fac4f142378b9619c429f8d150aba02b49a388590f7a3e3ca0e91ef046e278a8a9cbc70aba278c16783671d16103c0e78177054e52b27d9c69727460a9c7d982c7294e206c40e8bb725a2278c0be90f786ce103a7d9c2c7294e3ecc5db89e29f5b075c7d650ef863e102a810c537204215ca843c341103a488a6b0c6711ac219d2810c84d0b3d3e2e2db8af89e53168498c4e2d854e20747944c6da532117c24c4c239f1621f24e5c01d021124461e8823d0555204648894ae820f33f44088107054a272c5928b5b151e284453c8b4309f6397465d8d27213621dc3b88bd115fd272e4e58107118631b440882a5292a29e4a0d91370672230c45f88010e36308ca3e8e15197634dc81090871c5a2c3c57a84fb1cba0eac6555087a1de2b7a810c6910b9617fc7c78105054e01e49a38345210d29e634887b3214a29e24e5c811020e0a944e5949494f31a442e590209397172c3488a790672272a70ac0ab014a2a1c27d852694f329e485290f7054d31b60839495165a31b470a8ae116162c9c53f8a43140232ec7164c6da92a20440838b270e360ce469b8c6ca1634a64a424c6d8d22272e45f88c3100211246f5834911fa4a6424c870903da522a462c4d50e362fd4a3a90431b26088469589191a323e14298887d06aa241c27a84b09023041c152949504ee20e48588811118a272c5898efb15fd272e408871b139628845318b2d167a528458d8af117ea0b8ca5449cb939632ec6368a47150628145868ae31c5b0d4420c89971b7a35b4461903d1e9e25740cb818d070a08848124c6d8e3632ec26a8bf50056265c68f8e5f28fa230c3ec947f22a62b7a4e5ca01148629fc5858b1f15c2265c6b68d93291d20465498a15164e2d6c59b8b6915d6410c6c988bf11860c444e18d2b139620442c2857b2495270e6a58877119923164628b2516c22cd445f88c3100211247918d87168631b44e887350a8e292478687c10f9205dc1668e2d269d231613b88390e3647ec5108a63153e2cb459e94a115e213545fa8229044223142ad87dd1386271c7c294aaa3f71c6c19c8a71197622fc46191fb28fa200414984491846265c38d84d517ea347c72f82e30f9651fc1a4929911fa4d3465084990b5e0b34915547f9b2608846958f8510fa4b1e1ba85eaa3f72c7c5708a7f148628044cb90431b2634ac71f845715ed454e7a790bf8d1242fa858c107292a385619c88c3089236be1a483d111fa4a6c24a43398fc602b4a3f4107820e2dcc35994950672172c70a8aef21622c646d7928722a61574338853f00f205c40ba89eb295a46963e5915c9b5f0a943598daea1631acc8fc87e5068a529c8fd4e158672172c35982a51c2a4a1c2ae867127aa14fca484e15a92a1acc19c8e15054a36be3f28dae9c2b51cc8fc4339820e)) (q (ReplayFast.packedGroup 6 0x8c69d1887f110617642eb8bbf0cc64fa411893eb28320bcc17c8837265623ec24a4e2b84260824715820f0f8e165c155831b106d32ce5b78b61165a2ddc6598b4a94d315c43ff418181a629a42e581812706466c8ea8181270629a4943933584863e8a8cdca6903024e0c8cd88c51bd13bce3968ef29bd34e0c8808de8a3ab17fc68a888911a906064628a691c66475406983d90302172ca0e418181a6172c77a83d9268e466c99a8181012a0114020921b250e08f469b839f0bf24ed28eace3314d2034c1ec85cb118a4754a0ed0a527aa02b433884df0ffe17f493a51d581a653141ec85cb118a466c0c091d5266b50741b280fd266a4a1a0c0ca4d030214529f2d3e516c5475677a93e89b3f172c348863f0bfd29a653480d31b3e4e0c3948c9111c62344418882f0a2a29345f891c123aa006400b92c3235628b44ef938189f616dc69a536780324d9a951c58b23cf157c2d94a6981a6367c9c188c523ce236639485d111b229a49d388850c7a4bfc5ee8630a3cf034c4628d9f270637a43f593a30aba4e0495191e6a703034c9c18de922024c54a6788030fd64e8c2ae872927022c2c5c58af6a7034c549c094d3961e4d0c57a8aad281713ec69a538190064c545c591d5a3aa0f547eec3631fb94c561ed864501fe07ac98a51e787aa479a6f4c7290ec24e04121823b24ce1514a05935b1bd2025aa05c8372815500e64880d2a68f174406988d9111223544689347241a0c9ca014d9f81a632440698d9f16c22d2ca6a88e311a22004a6954d596c223145b78b771006534e6bc8b2c9b3f034c6cf93cf118a53465ae8b6310064f926cfc0d31b3e3b5c47188d1105e52f2a67cb47267e510a6cfc8c517b6034c71983d90e36367c9efc7cd20262cfc68f8b2e9b3f1c6c5b88b39267e2ca458184d5299e4f7c22783572952104c43f8d9ea95301d403b853f0d26336c6b04bdb97b62c72a42c8e511aa234441794b4a79f239446a88d108ca119c41791a1802e5212719c8c50f492f6e9e78b16918b034c4628bdb16d61e845698b1519222c0422792e91c65367e6cf87429c672c541ab8ab9077e4682462c0d31c66034c3cd8bdb118a2d8c38d8b1d165e0ce464884ed29523cf457954a989da2cfc5b1871b299d23160698e33118a2cf4069879b16c21c6c58d87a1067232445a585b729523cf45784a5982060f6c3218a58918b034c71988c4a98b18d446c48c581a63244462879b166a2d0c2db8b2509f62bfc69a92e9156d328e3228ca2918b1c6c0698c9106721924a6289fd14f62c3c5869343147e2c2c7fa94cf118a2b7aa67c3d525364f7aa62c0d319220ce43d094a90f42392497494c50e361e84773883d95962be49d58ae3107a2ac2974c8f70f4201541f081ef0c8a055c38a920503a64ba2a66c3c51b19532e5658ae3174e2ac420c83c51c6952a647b805507aa4a6ca5f94a9155e2b245908af70232096491654a9a95253165668afb20a62acaa5fc1ef0c8a055c90281d3092d52a638d84fb297e33ec2db94a8a97f1c6c9ef8acb295334fc57c53dfa64e0d3443e5327872e08645fa4cfb99f62b32829c44f077e414a938c01f025138ce2e58691186a18fc71994a90c053ece9ef8b0c992318e446cc5d11922189c05988d885df0bbc17a84988d43172c34d86a09c134c9c46b4bb18b624a6a4f5c3b915dd236633892710cf1034ea5f810717623ecc3d480d311b2175c2ec89eb16e652fc3949383020e08d43b08e09105e20c4a6290169c13382408348d981a652fc9c1810711b215745c786730ce214fca658831202e05ec0b894cca997041c46c86710a7e19cc5c7855d01a652fc39494cb220205c4a68901691b3041c06988d9105e20c480b84670cf62dcca5f9383299e145452693b10e524e9aa67cff1020d236606994bf020e533ca69901708ce2362a69c10729a3119447588d6a99f1ca4a6193a2a99b27ac03c82391f45532e9f093ed202d2efe43f8663177e3432a64c46508ce405aa63c2430ec1060604e801f0a82060433c40d381a6041c5d894bea9470adca51469f91be1a7aa41c55729055296574871b15d54ede2cd859709860262993c6911a29470647591c09d8344043d786972949034e7d980d30f511eb64178ec081a752fc3949383020e53049d1855d2992144406987ad16d22cb45a584fb276e200441887732416093c66d88830bb2288c11a82170f621d8266dd3a324b219c23d6c107297e1ca49c194c127461574a6487ad1106176466d8831264e025411a876122021ebca52c1710ce94c9e3949265264e529481a5327a64e02ba66dc107297e4e0ca6093a30aba53249db47ad820e52fc9c194c127463ecca6394c90ce214fc2d9807911d61eb2069d3a30ba21ecc3188cdb24b22214069863b025153264178e08a98f4e0ca3d87a8a98b1f2c88087af113e05c433d8674a8f7172ca60947aa947056c1fa540b8e52528a9f6d3ed2816025aa52c3d120894ede46888d908ce119423f847b294a238400c80170ea64edaa61c5451491530611f8fa2a97f3ecc3d154bd864e119c9329155003600649618017237a28b44e883571e6716dc79954bb8a8a3432a5cc1c903a6055a88bc0170032445c4e854b787a208cc1cf536387a24d8a5dfc53f177d52d62328467241552ce1a18492a9632cf45a58b9d15e152be413846511ad) (q (ReplayFast.packedGroup 6 0x1eb2a0ec71b16be0db489147ad91d622843e587ad29922352a0cc23116320d445a48ee71675504607485e8a53b1f441148bf2a3bf42ec8ef4a358ba628d2939c43b24e53ed62dc929c8ffb3ed43fe535d9052238c46886cb0e5e1b5446981d711c21e3488e831f0f92493c2b2925aa6470ebc08e811b26453aae8d98eaaa6ab006ca084ecd91fa3b3232ec17f0cb9233e39488ce930b00fc4c24e63a366398a8a6c0732299105645d8414a5d34ba488f42538152094a77fc02b1dfd28d62858a3485870d9c16152c1839a4d7289fc01b227d4aee51c92c0a44706ac95d46f98df2488a93cc25924f149ce03992728e4b0db4392425b8e46096a88bc01b222d421e37c90869d831b347604e1b88be386a97cc02125f148ce47e9232854b1904152532191d64c82716c0731c594a9e41892a692230d0c4885263a6aa2f1a101c72304051fe63fc9262a7e30d449f853fd8c664ff26f7cdef0ab91e2e1e3878aa32712048c94f0f8e6e3c3aa01c8e9295d37ae34d8dea8c3f166430f530b8da24c2a955c363255547ce2fe91f2941f1c9c507495b91ea256a06ac1c501a9495e1b09256a39f07148e7519d896a46728e9c2f923a5096e403825b0edd50064028b82a7eb1f7ca0053eb81724092118d25d046137666ec875aa7af21fc2eb8be49d3751145804c919d362cc2118cc9104614f3e8f48241056a0ac419e82748463034c11893af91f6313a5e7cd7d179d351e2e18d46a3d308ec8f4523789f62cba646c7210e46037c48042318462034c88f8c8d16362d2c5788b07157e0eec08c94851ebe2dda646c0d3223e39246468b31161e2bec5728ab3083238c2646d3af01a6447c64691c1246e2c5457a8aad27022c2a91bd237284a2bca91bc0d3223e470447d8e49246e2eb4a1c52378832447c5848e311581470659f8ae315f23ecc5148ab0991b034c88f88fb1c923b5c8e088d1089211944179237235632348de53af81a6448e891906aa6ff191498a536d8c8a0f6c44c506b8e521f7c3ac875b26fa41aa98ac3e31131475639487df0eb21d6c9be82430476499a891c7290fbe1d64799c75b26fa08fc11a92669c6708ec5f24de98eb237669be883da84237a2118c0d318b608c45b08b3d16d2034c5a588fb290a2cb47198cb28463034c62d883d04622d6c5ae93cf26fd08c647d883d04622c545ed8f33161d08c61188b37164e13540698dd9223f23ec7b1c6451ec537665a28b3711f6034c55c8d2d189e2baa118c8fb107a034c118889907c2533c9bf8ed711a24e442c894bc846323ec0698645299e404c3e693151dae234440094bd0b2e164499082310cf6313c6ec4f3391a220048ea48c5a67e404c276483d81a6448c1db883d07aa0f7c1f08c5b1c9223145898ae9223e2ada462ce4927064db47998ae5118a2b329c1caeb15a62ae48bc8b26a6db2b7c5638aad22f22c2a41ecb3707aa0f7c1f08e49107a32445985179878a45e29a3d4cd15993b361a482b3056a0814941824b093a0bdc766531986920acc15a820504ea0c9419188730e12126a98ac4ed165e2d34560922fa8162c22891c0d3181118063008b349ca70bd403c4e338e3613546bc93190e8620049174109819606740844bcf869a21ec5e783989bd346143e348d98ae215a443a48c5883236320c0c2f71161034e0c0925d01a508c69a58d608303034c0c082312706367a118c8c50302034c348863f1b3e4294056856f26da4f5a0c0c0d30462060476b88e311a20c9c417846722a908c60c0823115d623140c08b6b162a034c46c8b5b0f3e1fea46cc18116d22c54462940516c908c6462818116d62c540698b0106ae113c11893830f3e23645698b451bd24c5455c89c1877e2f12118c18101a608c46488b448463060459b8b5b118a2da43d28b2709aa2d943e68e270e8619ec38c855d01a606041ec912324d600741b182331ca5060606982311c6606049c189c10b961ca444285cb11ca23544688d1508ca119c417869d00324eba4e0c0d3046238cc9a3879f11c6234440089c1165a2b645a58b0709f64f7e12c8772938323141188e330302034c9a38ed711c623441939383105e145452689c116164994a6981c90c8a49da4e0c79f1dae238c468882f246e3924193841913814e961dc83c5155527068e08bf10032005c8d58a2d201a2702719d40301a608c49c18d9f01a608c43cf8181118a4dec0c080d304621e7c02a88c5271a39249d293df1c664e7a9efd4d316154e9656f943915e54e3647d864503de0f8493b809d240938ce20c8d5f8ff64e922cfc5130b3d08c611880d30b961a446cf93f5245508c611893470462034c7198b61165a2d2c4718d5f1af138ce11880d3279e08c406988e511a2200471991d5161d38ce46281810462034c47288d1100238cc3e688d508ce52f42cb85912642358433d8dd9a71a393c6ec8ae0a76b005c4e851d59af22c2a719cb471af22ca2118c231118a034c7198cb323aa4dfea68871b27bd47565a38b3916ba2ca426a94cf263207bc2d091409c671744339867101664dfa69bcf1116e1198e3fd8ae88463034c71983df1c664e8c46280d3068623ec11886630e6e225432286ff00a6127424d8d3723370c8c13a4e2b96de200c5bb4bbf96ba200c5b1466381a623149d1834311f6221444a86450dfe014c24e849b05f234dc9278e2b04e9) (ReplayFast.packedGroup 6 0x1eb47cd89d721d24974659cb13162a2c7458b90131635275e44387ad1f360f5447d82310d9a1b244ef80531fba536c39489d71966371418c924f093a07b48804dc58e52125c24a81ed06360c5488087c2996711b441b8ec70929275e394929b087214fc3f492668147028c36486cd11f6275c37786930d2a4e8c5188f0b227d28c619d8c6c93af028c36486cd11f61acc88889d7227e51fca7d845f19664e34a2785b7146235c49984a3191f6447c1f081ef0c8a48143d282a90935277e88f83e103de1914902879f00a927661f081ef268d275e47d92312532275c1b08d0507aa340c70d8243255e0e6403c81a30939275e47d923125321ca40518bad00aa52846e286690a8e22146a0836923ca27644ef89d714624e045164dc5a4624a6439486c921263714a26810b0cd644040f681aea94323ec1f094bea9371ca416391010f8d4ede3228ff30f4a22429c6cb6b169a13b46938b2e9f17014c15a466587c207bc322815288f33e2c57d40a38532028c23c869327464a646fe866508c2117c89f938d10fe1cdc9db538d889252ec40088c129f919969d18dfd1d1619949db44798532028c65988fb178e15749f4836729f64e34224846108be44fc2a2867517c60fe4400859129fa1c4c0f7847902124cc41cc944f14522b845748d7915d5513ea508b44a71b2f1c2ae93e91966526c4548e8a9c630d3c718533195722aec8098ab681473c2c9988545246223ec5d68055271a028c2da88832162118422f92c3237a50648aa940b23554cc62ae8bc70e52513ca6686749e1748c43948697274644041638f0b26614ede9f487350a8e157434984ef1a1a29349db8514a9fb2dac5a68b2f1af22d8a051c55d178e1ca4a25867323a235044f284070fd6028aa7dcb0927f62c02659ccb316d153e6a7b817d293236dc04a54f78136027461f54f584860e72a79c3e31d7d0a664768298a9e3118c46a54ef844e308aa76d265237a4b4480c91ab20a64552a75cb710f9a2d8a912caeb15e62bc49128ae8a9d301d403987fea9cf0c943e454e59422294c5478ba48087011c0218630a9c72bc4583834f15e22c1c55f94e187763662a6fc45f059a10327f4cb691fd22d82877d0ef081d41861b39060a9bb039c09f54d58ba2189c31580b329a9536e3cf83d9279d536611f8762a9af012c87d54d59f3219e2a69c2f5049953462e88627016619c25ebc2f917ad533e2b784ee9b8b1ca46e294cd0ced39ee47c8e7aa77715149b28676a46348c49dd54cd82ee44029ddc7290fd214fc9dd9365289948c63f49230a93b0d6c4835353806a00649a9949ca8ff51fc59b4bd78ffe29a45eb54ad8dc252b283cc7cb20f1532e394836104764a5aa64c07304862f9a9ddc7290fd214fca10944d1b8a4eec8ee867902fe513aa62c36123d647b41cc824301fe01e2a5ec761015a1d6a750c4fd1d4152be08d8a94a93f482c9dac46b29394a9e9da949d234200d6953836902fe00d2a4ec17d1b6e52729dac46926a611ac00d93b4a93b026c37094ad187f151c61f52a790620b3495387350a8e1f22a4ac8c3117e11244008f229acf1cd46b354258a8a527ca4a50e984621b2c35990e9284a506ea0d8b6aa84b4974a4e9424a9430cfc5a1549d9df64fee9fd8b06a85b0474a16542589da5092a3fc601167d43a611886cd0d920f5447d90e9210e4552874c2310d9643a411886c907aa23ec366947f2586421e1a0881d210e127494d83391d9551fe11886cb0d6616dca3f9424a90b4a6c24e547f9df6361c57b5449854e4d32a12cb631612470638d91c0a1d32cfc35990e8a68f19149024f9b84621b2c3598af31f3650947f688be9f3708c43658af315d61b343598ae91f362bb4809925d15e13e6e5718ae50b6e52bc5548d7115b9390e47493471f36390ca64949ca68f23a4a5088d4a0e31ca483851d58f3647528e0c35710f9448e0dc8e609abf0d8c04b4bcf979e21f2462c8fd06821f7c40e886c8f5b1eb4359836d0d9623146af8b15163a1c6c58994251b722c5a6afc7190d961b2436686b324ba357c5b58b690832448c5b287fb11421f2c3e6944d16b64df43cf8758a2472d1459b86b3295e2ae48928b009abf49741b6871b2382448c9a38d5f11f62eb43fd4d5f8e36357a9a3c36d284a2d0c6c38b24a2470db492e91c1169a361c5974d5f9b722d72462c8c5166e2d142db8f3d162923164628b0d161e0db47248ee6918b49741a887ad0d961b341b691c1118a3b9c5a548c586da1b3436486cb0d66470489188c51abe51245a1879f2779357e47d911f1abe0f7c44c86f500a65124961833d093623841594d5f88320d441b68d5e918b0d44462887ca2470db48e094af268e51fc6c391230f362c92a3fcb4d1df62bea891d12328fd4d1e20c8351290a1e84a2493471565521639c841906a20db4a248ab300a63b349a351c1967a2cfc59894850c024e7c3cf911f23815216a42942516695216a4294afa23e07bc1f086450f42015490254858e72014ca6587a11d9b0f7c7669176a84b1e6c891541d973a2b02697cd2f1581469600b801b2349506600b801b0032277a8d2c01914590dae00f802106d538163b486188f5b08c40698b67283250745b68b190e362d7c4ad8b730e322d2459d87ad16ea469420c8a9b143a0d4452f91671c0a22846c990b90fa63d3a3d6cb190832))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc61a8435038a1c3c320855d27aa30fa4edcb0b162635e458744358b961b2c34886710a7e10d48a9922a886b1b2c2e586911a663b5c19c87a314f21b2c348855d0b962e3c35091f9006a10d4931935313b64a9c8de82c71f564554a0c8c6b2586445c4d38983004645fc38d83bd153a1d1480c8219055e4d546bc82f105e613244008805194211249914d518aba19c4339853f02e20a9c9f04d338aba4f5490d44358d9647e401a8d15086a527a68ac82f0a8a2f8c6a84c3f8b96428234dc75b203a08640cb8384886b1a6c3f7843497af19047de4345868a08f415a4bc980aa053a52ec72d04721d6a370c103073d1b7e94d94f48db7125ca1e849a86731b7c19c86db14ba1b8474b872f0b962e3c3398d15039e1d445d94a5d8dbe1b6c74b83391bde172c52e433990521cbc36d83391a662f2495d4a7d96c22bc48a48ad88dbf1b7c36586e1187e1b2c74b8def10521cbc2e58b8f1a2a143c3a887828dbf30fc2e586df1d2e37bc52ed3d51d2e3454370c8291d2e1cbc94394c324aa119c88e46df90521cbca0e91bf0dbe1b845eb872f10522974a0e8c3f1dae172c53e850f1bd6007c2a392310cee01d477e4a7d94fa40826f5c50f096641446f554258e621ccc04a47518ea202b292ac46524a91a8646e86a0a37f23a48df50518b96187c25984bb27ce4142a0ec6df0dc244729e9c4290676124a9c6c72709c63504442836923a9380e0f18e02a70309ac7a45357a532102261fc5cb177220a43979061006a0da46a88d1726ae30fa9bfc4bb1dd54d5e36f86e1003535462e586df105e151469986790e6a3542635c017003601024edc035295a276c81a817f18d54d1e07b8604a66742943e2874da14a1d343e4466d8036005c7d580190cd93b5e348863f0d963b5c8b68fb698d71b7c635533187be3eda98cd31309f621dc69a531389f634fa687c7951a1d471e41691c6a5d3143c81052db97ca3dc4122807709cd4b3671084bb20414ad695a8a549e2720b43e44dfd962e3cac5814d0f903e4a225ebc0210032143c41a8f128cdb011c84844698e5e475219cc46924a90436086935d01450436051872f021a1b3419c466b9a1e006219cc0a306721e5447c810d212619ac00c8dfc8cd7208c1a08d011d961bdc6364339821a1b34086866d0cd617442ec85d71106028c36488fb06722f5c631879126b601044ec8f0b1a0a109c174840e8cdb04340518df324ba1b1c36483390f321e443368055210f276478543398d922ecc81090870d920ce28fdcafb08f21852849c5990b3a1e0a5ebc01905921044193850f1e2519b68ba882d059a1f24336854717ae144a19ccdfd105a0b343e483390a8e011a6fec6cd1c46005c8ea466586360c5c3c24321863a0c843c2410d81461cbc0518665021937165748b4315fe28a455b4da3969a2bcc5848a291581330659f941d169919968fd85451056530c9b293a30ce10436051810d0f2a205c649829927a637142e8850e85330b1c3f287c2821b028c086801d004219942e8850f053200644f1c82d285d0a66051810d08c20a62332c36726650a66a7c9086821b028c84987990f2204342eb85d91a2e278c4008db10bae176404a935b0ba2220c02a90b113b201dca308f0a821b028c84987910f320a6466093d31be601cc6d18dfd021a48c441692cd0cca3c2a6fecbc71bfa005c8e99174a463345c2a38d0ca1270a6405191e519824f4c9188bb32932424c8ea87eb0a8e006c4168d0ca463028c8f28da3a9ee368c04a51fb8a8a20ac5f151e58bae17648ea4bb3a04223845d987848cbb43bc32e51d5808a011c3c4511191de44428a6c01b0032010a89fcae9069e2bfa874cb3f165e2bcc56d8ac122f22d8a849d49929f245d400d8019008e41aa843cf23105a0062835d2db285d40863c492030f0538862cb85930f0508c63c2859b0f11028e05186cb1c4208c27cdc8f70f424dfa660c0770d264742051c0a30d8e18e447d8ccf29a92ede5b88e0b16c5277e084840e8f5b4cc455f4513a1de2edc1b3809686730da466040a3910e028c47b83390f5a08c47cd86c90d9a0f548ea90e9210e499219cc0a306720d84682842707aa0e6471c851300a6042420782e90f424532289d11f29421e8402a4339814623dc19c846108be277c766805524623c2c8f285af1036424c289906a93bf23dc3cd89df00a6453489f85af0d9241ac8108db30fea32fc9d181ed22dd44fe77691a4a0d716bc3648873068e11f49d187129ddb46ac9619419206a46f480c811901ce0eec907433981460ce440e80a3067241ac04f85151dda0d0447b8ecb10e631b438488908673028c19c906b1d9a015491891e529f244fa818cebd197d408647b834727461c4c24688928673028c835833923f5144e2d788f726ae02b49d190310e26144c0f6902100f148c697486cd13b10ce6766805506724a6485894a11102220c8f2942529f23c2a8fdd06b1d9a23dc88f91e529f23c2c2d7909310d5479636486cd1e153b3647b87a11d9a4dfc029506b8f36447c029906b229b23dc1ef931922ed3bb6166833923ca3bb48fd817f229947963f182a709de05dc989914d9e46293404b513f90363c2a849d14d054d3f7659e8b61165a2bc456c9179157d3c2e8d59019234250648d291792069386e17b824a9b8b4e8c81849d780423dc2051c8870146) (ReplayFast.packedGroup 6 0x4d02a96c79b18b554ae80c91bd11f2006c00c80172a4e4b0ca0c863f1122326c3cd915513a254a638d9312934b1e6c4d255278c6a54962e48f04aa4704040f581509e4b3c943c452498fd64922a90cb8d084e060c8e78075033a334c2a4938f05d21f7c3e04f4da58626ec2e880429d9f20047674bd182362f443b98771100e3d32a8fc1ad0d6154763208ffeaa3718940ea9020a9ff17245dc512b86c62f7496e94fe9eb31c9c8958f58aa3321ec1e48380aa2f0f045845515840e180a8ccd1d3035a1cd43b0856d096a466403c54e78b9a138c30391d30ec110be1e8842ea9432a2c01a8aa2871316e44fb889f0bce0b940ca85591a5624240338933131a2724a50838901d60dcca73887c8713002c05d8388a94316e42f3855909aa1f6aa12c00b01723ed4846937f8afe14ba95dc5c91db23bcc4428df31e0a138c74992baa5131d446cf4ce78c7e3f3a069d37f01a6388467340d38e6650940698099251113b627680351ce739cca508b30aa273b8c5a0551193de543e2f5950d965a13545b04e73a94239ca680c6651a01542e3ca8c0aaa131b4c31c862a98531e8461455078da21c32a82cc6f198e0274937550384b213e44028772aa03227c451854f03164a42a7fc1d50c4d435686a926ea5cb4ffc03c4c6f8c6a17246378be8a1ab02740ea8cc7220d03262e4860525ca032400f8be921aa18b29a3c6430b9e4d1a1c5c7cf071553f645994f98fde30daa7bcb0916d6096454a54f589ea13e45c354e7992e1f6aa6dc7991125535671294e6a99b2cfc27685eaa97f0acc1588343049552ee4408883098552b607a8c78a957244403c54a9806a041aa50c5b90b6e2d02a4fd29b296601e2a4cc26b067a0acaa43c28f0f1151ee1b28398a8c34a6c9778078a8b7513c5a6543d8ade499aa16c3c91eff0d547bf541d8c7e31629f6c219107a1c643a353e18b22167438a53d5817606545ca5285820a0f6c321928502b14ed62dc8b58a72f18ac092914ca6a70f7c01280a2a3db0d841cc91ed020a285e17b8078860307cc18082db04c6285c199534f8e4e1e441188ed6a577220c7ff5265a14a50aa8d2cb1122ba2b9a8b0caf522ba2b72107c20f110622041188785105a1ebc8318018a13f2c648ae8aee9db720bc41485109d271ca48808761048608ec9338de38ac601e20dac1b503660eba639cb3f213e2d8a365d051167500d636588eb18e623ac01a86cb18761b2c0bd912726cd1a7e3f28e9310d900d6475803482bf090c3ad4035806a1b2c6f191611db61a7c46888d522324d4c8938801089237bc8d285b724ca005c00c9155237a269c4c1803706ae21f43908723217649148bd8929218a2404043815f05720fc234fc6cb0d3e52d446a4edb8d96174476d92bb269d4d9e00d9366a70b3944421935f8ab2156c6b253558f26423a9a9d1272585469689391a4a643169c42152ff865e38fa72ac9af1caa210a8bdc7d322f5337e43e8cdf07594aee9cb8edaa54f20d446852638e4e4bfa6adc7991ab5495625d850ea49b2cf459c8dcd1669453600b914ca48b42ec9c291dea18b0d5c7488ea11a8e4314480825f0896046c1da420d841a09ba918cafb077a2b92915cb03077a2bb290dc9191a56241c862811b1a9d47660b483f294ab1ccc52a51bf81b6509a8dcc24107ae0e5a8a9c34f1dcd431671f890102364622850c03f007639145255051965613545af50398e4e49327deca7b17493bf65f3823f00f108ae4a7822a9daf1c9c1fb4ec58f221c9c8104e439f56424270fc03b1c7538263978799238d37ae2db887d0e4641dca168d72939f241c4e74447892a126c94c929b05f206942234d5fa3a61262699c4b909d534561a3886c99b705d481c4cad855e093c3b74c6b827a29aa0a4c499029212525c7cb61195e2da253ccb4b157e2bc458383c91191233e5b48aeb22ba2c52465d41f248a2aa2350c23f055915e611d91d8886b2bc489d8b0686731ccc3c240d38e621ccc04b40359dae034c721803482f7119441888d6806b1b2c2e5803529521a445c785b302f6026c53c417b8d96172c01a94a90d222e3c2d98ed701a630d42ae9017106205ec39488ca82f7172c34886cb0aba00d49ea88eb1c1100d60698ed7006a34549da901681a71b2c06988191c3d034e36586910aba30d419c85cb086a15e435080d302f61a4435085cb0d9619c429f855d171e30d490d8c6b1062233a635c5cb0d222e3c36586710a7e16cc53cc8eb2955233e39493ed22021d5c0ba8d5f17a51a862e586cb0ce214fc8fc94870fd6233a2bcc4350d961a442ae8c350672172c2bc80d30d4205ee66d817b0fd6297404a46a186721b2c2bc80d3086a1ca42e586910ce22e3c3508c3526be3f3c3208a7910621ebc9059265206a46ac3ad83c904322fea53cc5cb0d961a443388579186a4d7c7e78641086a46e419c86a1171e14fc2d9855d0bba192453c948f18d6005c00c9265206a46ac01190bb1b7a45741e4945a98d71ca42d988ca94f31ca490588cba7da4c8488045799dae1b2c21a87290d2215742e58b8f186a0ce48fc803524c605f49a991bd058e1fac51c91552832269c4c187c31886200496184fb218a39c43b98ea10e162f4446585791d8a51ea21ac5cb0d221b2c2ae8c35086a05ec04a8ef514f12a765968b4b195a2d8253cc6cb0b961a445c786710a7e)) (q (ReplayFast.packedGroup 6 0x30ee00d8019002e28ac00d8017003226fc46d9017006a3cfc0209019134e260c01b8a3918760f0412c8f2b089611341ab8c0528ce344a520c8db202e00d479f80412032006c00c8017134e260c01b91bd07820964520802318c216fc5f88801100e234c22493a9076621e41ac835b29160ea2630ca391877310c9614bf184b20f043b7887907620eb40df87210ee642a43858119023643e448090d31795290639480350082006c00c80170fbe206452087c305321d8412284632a412ebe1e08a2a93b33f2443e4787975e3aa2378c6590a9e227a336c9ab0ab634ac34582e31a75092e2df86b71e62377c30a420190021f12083c3f51cc20b5c15c40438036006400b917f06ae40d462389be8083041c961820126ce23f402092d1261630ea020c01b0082041c96180170032010c44185b5255218cc516863b23565064125915504024d9c1a48bf10f3a274438d84d517ea43d42f58219237e40d2020c107258608049b383490036006400b804123421e745f88a2d08d318cca924041820e4b0c3638f3f117608049b388fd2832006c00c8017008218ec31986f5235628b426a85b921ea40d48fa8d7b1215010612591550e36041c96194190036006400b8041147233147829525235616d44418a2d09aa43d481a8c7907a24c9c905841313ed092e100936711fa0d2408392c30032006c00b8047008228e47d58797260e3c9483582af07a221fc393824b229a0bdc37888748403041c96194190036006400b820122aa19b48c684690f262744630801b0032005c95480430c6616d42e88a2d0a063cfc26a9139241519b610089d922a9080608392c30036006400b89a7130600dc51c820125a24c2c01a88eb18864aa479f91bd29e228b431d85b9137e46ac1ab8503241619fc43e85e9191a477a100c1072586506446d9017100622ec3b2883904ee006c00c8017134e260c6dc88c10d664aa431d8633237a46ac51683c31d222e2c4df866d24164fa4809917b1a0640d41a78e6d1b3242e4100466d8036005c00c88db202e11541e189a7130631e481a895b069e366407385e313a208a4706871b19620664a41901a820f041c96887870cd92f4660285bf1a4e13ec6c586b917a119b600c80170036008c01a8f3f0b7e46f44d38983006e19b48aa8c052832349c27d8d8b0d722f44618c72107511e1e08392d1006a3cfc2df8a391f5646f4475801b0032005c02083490f0e1e5ca0c915509f630c481a83d105563b1469a91aa9d8b0f440f7914b072a053a618c7870f2e455400d8019002e1e744e8871b020e4b4401a8f3f0b7e45fc43e47878692041c96880351e7e16fc7d591bd0032006c00b804700820acc1ee91ab023250646c59155103e27a2083c0190036005c0238fab2832041c618850324163b1436086bf0f0e29b63c987270f111e1e00c801b002e011c7d5878704ee006c00c80171456445c450801b0032005c4e880231b9a06644d380371aae2e0c71f897b12ce29b434580650b4a422a536d1171142006c00c801713a2008c6e681990b6e233453647878f2e1e1a536c01b0032005c4e889a7130600dc01191171aae22845368fc29d8b005c00c801b008e22fc4008e898e5e50ba618c6b70b7e006400d8017008e269c4c180371f5631fc7a188bf221e06fc400831113d22e0c8de879319ca2742083d41922aa041c0368f3e820f50648aa84fb11b622ec00d8019002e01047d5810718624d9c1a482b307a20f7481a91bd23563c7c08c8a29117a3a22618cff509f6269c4c18037100636e47448ea10d822f445154bf18036006400b80411f560acc15783b707a20f7410c9035237a4cb48d54baf975e53f24ecc66d25a1236e6188ec50cda31644ec92c322aa236c3cf8bf1283240648de93192355236e00d8019002e455462c89d9258600d479f85bf11b6010451c94190f4a13ec66291ab1a6a46f2762c9d925864b446188019002e006c0238fbb1f4e0f7c1f09019237a46ac08c9419263245547628f0b221e29444dd4c3193b24b0c00c801b002e011c31f8645235630c44478f6325a23bb4762879920323c2c95a91bd06c204641df8f5f137d3d8e4ec92c30032006c00b863f145a16dca0c8645235646f4336940b22a930c600c801b002e18fc516864511f630c2776c9d92586006400d80170c7e236c011915501463cfc687c6b71b7130c64ec801b0032005c0208fab189e3bb45d683df297d276631c801b002e00640238a390c5e1b4400d80170032011c51c862f0d66236c011932525a1236e00c801b002e23e484380351e7e2764605903518624b0c62a88db145a482c2dc867f199e348c8d54c31a832421c4ec91bd1a1e45547d5801b0032005c0208c31203223e498c8f632355276600d8019002e01048de90871a1e455401a8f3f2832549c96184fb0b7e186408c89d92355549e843801b0032005c3cd89d1283200d479f88db2a4e482c51694ed8b724d0633f8bc2a10f3eac00d8019002e0104618901911f246f4843903507aa542c9a0879b28322744a9492c31b4e549ca769257256954a6a949154a6833eac00d8019002e01046189087181640d2618c7a11861421e1b68019003654ac9a0908723421e6c39492daa10f006400d801706da010439c9086a683506400c801b002e54ac516901906da010451c952d13a245e48d583e10c7a) (ReplayFast.packedGroup 6 0x31d635b8b5698c32b746e58ac2989b23d46178496988b29cc72d8a370aea4fd45768d571c7e15144fa882b1d2a1f2c880889f0cf63134571924515be2f8c6224c4da216172c0bb8671222a2b7a622d3650a8a05dc3648678987f396c2df86b71e86443c4e88ce51705306e3978c1a98772acc5668b21166245e45a14bbd85ce0d2a25cc4b9004201dca1e4baf961e0d5c57d4a419df6183c7af4a2d988a3d7a515c221001245f41bf81951e89288e9438eb693bf00ec01e8a951475274645f8311118526fe1ee8c7a91c7449c471911918ea004a4ddc50329f5269e2dc806a93072c248cf8afa923b22cc355891c902715bc2ff446989aa2aba219c39905d2277a056cb3315f2011e648910e808317fc301856f23dd00de0828b90804710cc607401b9b6a12f43c4401791ca446490691c311b5004e00992d10032006c00b80470086390c8aa40138082236c80b85032416010c8aa801b0032005c4d38983006e1cbc40988c1117e1acc0e18a2b223a115440b8023217202b4961914d0026081c5c18a2d1b2645ec5d140ad8a06482c0208019002e006c02191550e5e447440b802321723eac0238789102623044df8a2b08aa22fc0e186b308920db44d38983006e467c35f89bb170611a4858888313a228b434886710f5e02b461f86410bfd274685c8d93270a2e8a234c9a7130601dc2a591f91746364c51640418086455402088c11002288a020c503241611a440088bf0d66005c81a8019003611248de845708aa26fc213925707ce010c8aa80412032269c4c18037102e2e342048023058e42144e889e500262e0c4ba8a410846341c5d14a418036006400b8187030647e42e88a2d28f24b0a009c01b0032005c35f86bb00264b0a4e8c503241611a440080412032010c8aa80190036005c4df8817004642141f389a71306274488b8dcd1142210c0cc855322c9288e397911c937f006c00c8017137e288c2278a2a9447006c00b80190086455402388c1100250bc021872f22a924e61c1837f032a0b946434813900211a600b801b0032010c8aa80471d11086e02594528087236c80b80412032005c00d80190086288c63c9035078e45fc47a86ad12b628b44e8871b29dd010e02192d10082406446d90170036006400b821b137e4f64515421b9026006400d801708d228b446d90170082406402192d1134e260c01b821b1182230c644880f237a0f0412c93a90766128c43c835b06b246c41d481c1094243e448685e7137a1f6e33f86c28437006400d80171456010c9688a41117e203c00c801b002e11a451689a71306086c6b983a71bd5086e46d901700864b440209019148232ec45f880f0036006400b89a7006e115c5c18259078236e49b388011026264c49c8469145a260c9618baf0ee2286c3ed887b1fc616ec1d885010242012c959828b0436094a3edc0412032006400d8017145a09643b88983006e21f43ed91b0975f28b44c180370e3221dc43c87230e420a641d88907016e27bc2f489bb0cf6174436391d09483204c00c801b002e11a451688db202e010480c804325a2269c4c18037117a070c8548a41237a0f0412c8d9717e2271c43c8721121a0ec448389bd016e27bc3614a4180864b4400c801b002e11545154a398d0e348a4e7c259138d204e02192d10032006c00b89a7006e204c02192d10082406400d8019002e269c01b91bd04b2115422b89c71b9d204e46088c31912203c3598dcf0d821af47a6446991b6405c020901900864b4400d8019002e269c4c18037237a0f0412c89c708d221e41a7835706b60d646cb9035137e203ca3491ab1026241c6e78457022a0eca409d1bd08d2010480c825910f21dc43edc4f5283111a646d90170082406402192d1237a09644e383c108d2006c00c8017134e260c01b887d275233c4391872108aa1f6c6e78813120d271e65d880d0b061dca409d2c30082406446d90170036005c00c825907820ec40238a39022231348d547db99e243fc7fa8dce894721ec43b8d97117a4ea2234c8770082406402192d10036006400b89a7130611a49618ff50b86170425186c10c1a4d82251c043002e006400d8469258617042e192d1008240647fa8877134e260c461941909f639743b881bf1ee911a600c801b002e11a2021ca390036006400b80351e7e010c2df85b92586310c51640438036006400b88db202e128c4e8871b0fb6482c43e88bb008240644c180370086307c6428a2b0e360f0412c8d9706b60d648c38cab0b0a12844e788128087006c00c80170946274438d80351e7e1f6c905887d0082406451e89a7130600dc10c821f138e28b48de801b002e00641ab89bf22fe40d41a680350086109c8d649c78cfe27bca3a85e7099e1d049ea88a68fb7006c00c80170946274446d9017008240643ed9035078e45fc1138d7506fe1f2c2098bbc8fb7006c00c801718f115fe3f3872920d9128e00c801b002e128c4ad8a228947236c80b80412032006400d8017148228b401a8f3f0b72269c4c180370cfe27bc4fb889f0bce065417285591746128c4df8baf237a096479583e926223ed42bf86548947006400d8017148228b401a8f3f008240644fb89ef032a19fc44f82e51306269c2dc85e70ab22fe44e38d2b1a3224f448c89890e720f9c8de8a070946136c3ed95030a5d290661d88eb1481))) (q (q (ReplayFast.packedGroup 6 0x424c81040978f26025a310d12b1aed12464419104886310c45b84445a5ba1434009842708c205e46e144378e5e159492d8436871b1e649d7414b8f32447a04cc0452536159421391d3082600dc0c282ab22021f2c0a593b301310a6e8d98a1081331f2c04c829b19722d84a86849119e50a6e3e5809901b632e45968b6128ca3f0a0a5c4272536152c209836d04ee052c014809911422a7c5318b6f165a2d845ab950d1636347c7e185b9286621e438e871f286a0b5416d83ed07e62114425816302ca0c442d18b868297104c0a580990b720a5e4508b5682972284679409991422cf2022c3d1013203d4022809506c63c6a022c045013212f40a5838f17710a460ea92048297011428484bb097a142c04c81850556440401b83d105222004414882d0ef21e0400982b1055a078c0a583430ffe29a42b5906317da39cc222429187a2011404c872f05221e141cb84bb0a120084397818507a20d843e48a490a9a395c3be833d0cc10a4602284bb004209ac6f283610a99011604c80f5006e06141559101299e1cbc1e8829710560a443c68269008a150ca5d8396852f026407a80db006e06141559101299e1cbc1e887cb0c421e0c3c6826b04d20a6c0228297002652e4526844908c2119c31d8e7319e622ac1c68a83148e281459c8b3301222c321c6ce7319e617ac1c6867f1c962d3a679d50f1679188604c8037030a0aac88094cf0f9620043d78829105a004c39783d10c420e5c44194bb274d18860f180f50e5e0f4410c8233071e02544428d670b6a1884249844919e63902310c2a1290d0a7e2308408851f20ac4168012813307bc1e88185055651842b2839f0432440493a8a69006e533c39787cb1c060cf4150828f053e1e143c48231029e056440088290f6213c4009810f1de218840e981cd081a39cc7208cf311563ecc72290a10131380e1e8947b1c050a463c182910f19380e1e88493296e380c1cc4e57a4c20c7c721c461002539065968b611f862cf2701c09508921cbc1b093b32976498496e87c91ce62004414844519e62d5c5bb86b7169533ce46088aa888b111445f88ab96b22cfc6399138888b22fc5bb42ab80ea01cc21d80ff261e1ffa0c2c3d1087a111467987ed17221fbc0f480ff253e0e7ca5b836106ca025470188df115606bc15584932526073c23681850a8e3c4a155c33d05420a7c15581cd029d380e24e8497067a0a8414f914505550a5e13582971c06004a6efcb751692443c5aa4cf391021cc439994ad19e511161e88ddf11ea0f442229275186e32f2222c8f5006e4afc2224deb887a24726efc36519e603e45c84dcb95820f0c5844d7791060d8c9b84d178bb2175c04a4c3f96060f0c55d474d8e9a2114218474d908a2dc21fbc1d71c810aae3978013259a443204bc72724f500de01b80690fda00dc034856f0ae230fc6f383d10f960fdc2098427012e09a411987331c3233b444285cb0b92014c155848908e235dc3a64ced8f2e0d241564c3f81fa173c303474d9142288454f8a6316de2d845838b5716962ddc89b8fcd187d0fde01b83d107320e5c07e8233012f0fdc04ac095012d0fde01b85cd0e6222120efc94503b902665438a0919da2d2a034c3d11e424a6c972403783be02641fb803700d10fde3c9856f09d21e5c8da808f00d21dec0818053122102661b28363110622041fb80770aca15c43038103071e014c3a6877d29764e9c04bc099012e004a3bec3d10efa1de4155833d236d1d3647a8cbc87ef4a6c3cb836506c60f443e58069020a040c5c8807900a60d0c488824f04d61df40228a4d2976150c00983f7224e220c2ff863306c20d340f3849308921d345258a8714122d2c5a68ced961e2d1c0488b408e9b1d345608b0902320ed23a6cf431dc62bf49168b108bf31adc77d43f78cf617e40f39127092611240eb857d071b227c9458b4a83bf01a41c78363020a2e4408180fd0e5e0f448ea83f703be0e3221bc7af0f050fde2b7838d80f2014c67641df8e5e471c44180770aca46dc261878100a60ac2034c72f07ee0e348e3806924fa077a1c6c8830b9e1734a13823323a9077e1e8927527324d8c3ff8817236d01a61fb83d124ea1cbc3f38b9100d21fb472b8cf3073e52dc8f6888306ca0e348c2860709661d343c4882b051e480c0ef81af039e124a1fbc3d124ea0fdc6e58d17086e2e4403487ed1cae0e7c0d791ed0542124c0e7846c9a2f0fdc3c9879707a249d43978a690ffe345c2b7882b0c0e004c76c88830b9a509c119809487ef1e4c3cb83d124ea1cbc04f882d04d6377c53487ff0ade181c2e685c907ed377e93a872f0fda395c67988830f1a431c3034dcb83ce0f44009882b1a2e2e44034919319e6066ca5b8dc306ca0e342a1854c9a2f1e4c3cb83d124ea1cbc53487ff236e15bca1386070466173c2e68d1690df205c39787e310de157c3e04cc591fa33126bdc1710ced33161a48cc499cb1f8c2d8886a998b1e5c40b886d1d9621cc2d78dcb002635ec66282690fca205c39787c919ca324a6bdc797102e21cc2d7886d054e372c00987e51d961cbc3c281e104d235ea6e5c72f239135ee04d8d0705a13396397925b23ca3392683d29908c21262672d25924b533163cb8c1a991b089c9ca4c8787c218f444c4c7b8cfe2d62411cb3b0cfe2d52410c8231042004a63cc6470e21) (ReplayFast.packedGroup 6 0x339a8eec02104da4d3a87ed10103461fac9d1944b0fd21f7c085863f0cbb16cc47d87168a27197436686c9220205dc3f593a3002643f42a387e92532144a8e7cb4b021e04b46b98b3d0c823f3a87ed0fd26b619da87ecdb7259e2f8a5e3c36913c9197688081770fd2197494c8eec8cbb44040bb8c3906d21fac5e390fd012a474c0d585d90cb943f65e393650a8a19e40d0817f00f2477404a4e538b6e31fa1b4c36706d1387643b889f0bbe1d0a69fd2d925f5296618c92ae93c30f045f892791a7e047443b887921fe332c3258dce8e0b00dc9aa41c78c8a38740e343db80aa44ca0e3d1cf20d2028c5a98b3916522d940e385d5168d071e4d38b7082ab040c1ed864300aa4a146df8155038e2784382812f14b20d9427290fd1ca60e6a382c5c90e0a369a4f0c15507b6190c6df81c7268e278409751f9a14a47e28d3c5bf234d47e604791a90f81420612c83b9210138761f08e1ca3cb0f847d351cf91f62c0c1f08f470d1a2ce45ae8b290c8a3eec88f8aed0f322b5402a83b92266036c89851c3869e21f27b2c463092d3d667ac8f6510a9048e09192b68e0b0f6c31e92010e0a36fa716c43b092535ae4408d6b1c5945e641089e8a2bf2204835c363238538b63988733012926b62858eea86470c8c13947818da22342311c1810bab23ec66742c9961a2ab45858ac722f22c4a0c0c5d10ba618e462d88fb112a0f7c0c085030f2a1e6c16485110baa1b4c0098623049a01dc2a48e2c8c47004c7b1888310fe482a2eac50311f6316c31c85c90ba2175431789ad038e219c38a85b110d2547c67a42c98b9217442ea809d0d9e16bc094862f0e2a1c342cd848d03da1ac42b88870830318e447d889507be316c2ea82c912b61e940c086230d9e4792311cf151ec6220c43f801304da085c5f082bd0c4630dc93b848322bd060612694d303010b2631c88fb1e2a22541ef8c5b002e17542e9887f059241ac31186cf0f0141ae2ea81290c5e47943bc91f89e2b02740f386d324ed0b263d285d10b9217542e9888310fe04a4164862f016614442c693910e2a1c3424181ed239e3354358840b0ae241aa164c7a50ba217242ea8f63110616d443f86b30d9e004c16491f91e2a08648ea937b273e19fc3a986530a5620f291ad3170906547c96a42c98592117c208927f0811479604e91e48f5b1eb456052298ff62ab2905cf1523f33d8c2f98faaa3cb1434094862ea3ab2ad45998ae715fa4e5456751d18e5a4bda8e1c36525ba44b28dfcfd9154d44569c18b5a8dff1bfc88a51bd8d5230ba8dbcacf0b722b2a8d8cafb0b7e2bf28d6cb4d0b7e2d6279dc67b1e753ece7d98b3ea3572b745628af9155645e457b51a195fa46665a78acf15ce2ad46468b32a3272b9c2dc8ae2987730ec572518d81b20252108c9e90f060844137518788ce12628c1d3b5167d3c167828ab8a2ff2d1435b8b509f973f2c5a74317864a0c5c43641a7a4ee01d40d39228a2df07bc47e849ca2ab0bcc61b514d8682119424d4f258ae2474c7925115a22a30da89ccdf52699445621f9234a1331c8c43e81fd0ee111a62348ab091e31a944784e9386c644525eac3d72131222644a8889112515fe2bf8bd49c67142c9314d8580421cb47194cbd8eb2138403c4c0f8e4e36120d6c36306ca0252011c36501f20e72008c0230fce32f46078011035a3a4a886c0f901291b5636a910c9eb31c9c7b88f5925b614249b5512b821e443a88ec4b31eb1445e7b18df2a22b0d841b29267096a02524d2c729134944460d19089892e127418c834a97ab1ca43f38c0f115e06b403c82f5233242222bfc7ed115e2f542b6857ea21b1b5c00945138a2643bc109836986d202526dac0210e6636d2885ccc516d5441631f8bfca1ef0eec58449d78e5241844f28f7106d2138c04a40ef827a04fc05b80ee90ab08c43c48db526d6275a0e5c85710aa1c5c0e5870ca1a7206c40e8012a1634964831506b907a1d8281acf631afd378638d871f04c5213e7a18b46909b3d8c31544cd920613345d147e18fbe1f843e58801103a206c40b884d109e214c00981c9206a37845b08b692162072424e844916c22da45838af1076e35d456c83dd069e0eb41278bf3043241aa858c71b160e01746cb8ad8a0db0d842074de19032205c40e881b002640d40e48853109e1f2c2248de116d62c2424e83b720da2c741ab908700ba2f0456d5087963a4574579506d903a206c721506b80a60aba81ac1c903ae40668e9916ea02f21fc7e4c7c30b2e1f1a769c82b1da53eae43f85d30ba23dde3e187c90aca15227b1c5d50ba602527a6c1d700253d1608081ad0c05055632183db02060552444c8891bd53cfe5948b2d164a404c59346e58dca004a417c82f00253c962059239034201e2790c63f1aee180c7ff8f0b81f60252782c0a3166e2e7433d911126353bc61a794e0978f15745e38094941716e44f785e7119a039406f8a0a9873175c61c4eed859e43da762c80f08a2230275bc8fd26013a263908f768087119c23280429c97239c91d4329802609b42f9882d0651287e3698a1e9c831ccc1368f150f09380e398850b0c4e1b3c6f2c62d2a36189a6bbd26d257933ce0e3870e997344045f6c75b0eb2090c272807893c70414455c6a70c0518863938d7f1db218823c0c9e300251df6009826f23050bde17b82468cc3)) (q (ReplayFast.packedGroup 6 0x172ca25874d002613fc3ef87e72202144c069801901b2053415285d9295200d43e5802302b6172c4f2402380a61d44011937a8ea30cf49524023869a4ef479688cf11424c34401802322c2310479c8a3f17e22b1a3a6d3a3216113fe3f5851302b603642e587291db213fa2ecc5cb0f962dbc58b915d11422bb420981ed19b613fe779809482b7034c3f387df0a2644043e5815b09fe2dbc5b68b170bb2457457645d98bb22b5458183c305562aea2ecc3c1160513fe0a680d3006a00643f3851309fe2dcc52f8b7516322cec5b38b491b72319c2ec44ff82b605340698035003252a43f385132202061c3f587e90e5213fc58a8b3716d22dac5a28a151526295c729874c89ff4e8c32487cb0ea213fc3abd0a1148d1d4601a8b1d16ee4574579951715b609049cc875f27ae4df49f344ff876e061c3e5880309fe2a7c58d8b3d16964e847fa8db903c21b044bd8843108a23046338b8b1ca20cac22481ed121a1a3c71689a91ab252c457885a701c238ec6c544ff9006061c3e588a109fe27f453d8b0d22f636e442188451a62230227fc7cb113e200c85d84ff0baf154c42144ff9006061c3e585d719523ce427f45d79006061c3e58a09150e13fe5d181e19086319c45f8f091181056e0a6803500321f9c3ef85130c9244040c387cb02b600f42eb81e109fe2d2c5048b4d150e2d145878803117e26bc8bd90bb1e9e23020f0cb0d167a2cfc5028a8303c22cda27fc7cb0fbe1f9c8808187006a144c00c814d02b600f42eb864909fd176654d8a1d006a2dd436086bf1c7e491227fc5b718ee176458e8b7729422dac8bd90bb248a2e8c4da89a109fe26bc36281c10c3251643a844ffa0ee361c27f87518ed64c822eccc770b6e00f463f85d9162a2da4549874d98ce45ec85d8f791e9e39622ecc5b718fe31dc01e8803184e36e479c9385108621140e1830d1c7e373c4cf8d2b183a169c198870b09f6426413045d79432175a0adc14d006a00643f387df0a2644040c387cb02b6286452d85d7952e2dbc5b88b3916ca2c5c450889f08361a1c6958ec5168e394c1b5cf4f1cb238fa0a6c7eb274644042e887b30d8e05343398547041f05d404a415b8032056c59b80190fce2da42898b152202061c8bd90bb142a2a4c52b803516d6083c4048f4f1e562c02107c03516d62e2c580415b8fce00d428986492202061c3e5815b161a2cf459f8a05150607864018843113e42ec803415b8f961f7c3f39101030e192401a851302b607845bb8b07226e3caa0f0c1e114ce52845128b0906ae0eb4226844b248a38fc40288430aee1dca0f0c8030e9a22fc05490c122f642ec3b988c1171627e480d415b93fa29ec58d8b1d100622fc3a690c1114245ec3b98d091181053600c87eb27461744a2585d10d8e19cc010915b1f3218eca6840238ff62b74561938715d500663f387df006a034c3f593a30a26192488081870fd21f2c3948023041e056c2a287b70f5e053400c82fd04da078430585d10d8e1e3433985b31de64e043c284f103361c3c9bd87530c76085c1a69351273e34dc79688a1261a45ec8b08cf104260dac7af8ac716162b7c073921086d7310401d811106d629ec5638b0b15be012c6cc8525098e00c21b5cefb0ff626bc539892a842748a455441e1803209b42ec414d82b61ebc2a2820f0046008406987eb2746144c01a91010fd21f9c3ef87cb02e2078436692591106174476b824f04d24a842d9870f0c8e4a7c9bd93511c923cb4450841322c206bc1d6814d1bb5056e1078023003a1f9c3ef80350fd64e8c2899101030e1f2c39487b306d6175c3e482b7230a389410985d9013a15d4364867502b62f4c3c68f4909e24dec9cf8d37277a42847228b7b114245ec83b81c11c9245849f98d57188a1fec20f8fbc8bb3008476b45d7804620ac760801886d70b2c789420f80461fac9d191010e52172ca25820f1af60d968ee8018841f1fac9d185cb2896008c01092590f6e1ebc00c826d041e17fc3198ed6841f1ca43a88757041e085a011c7eb2746144c88087290046172ca2580d9012a05d407d86771f1e438c92c875125d103662e5854709c6288a011c7eb2746144c8808729004602542eb855d0a8e388c35986c727ce19dca6a882d033e0364526875113d1036628987290a8e3c4c01a84f101b20c843a9839f23f60f4ca1480f99df64dca06cc51306d6359a011c7eb27461764a25910102ea19cc33b87af0fce1f7c28987e90f961ca487e91b50ea600d436386b302ea176473f836501f2008c06c8413239d39fe9bd939f231e45842db88a11ae2104c78181eb1cfd3c0e7819428a1fb05d49d185d90ce61b3436386b321f9473e36686c70d6622848e7518f969a2bec77d8b0ea1fb004c01a85d9110a40849c0836509e24e7c83b93bc81a71fac9d191010e52034c00e801f0bb205d4339944b1e421b1c36680a30f224ba2069c7eb27461ca406980950bae15742a38e231e42028c3c883211e25034e88090fd01a6463c051810519cd463e11d83630e5222143c885cb27ad43f63f593a30a2644043f4872923de05c467380a30f22083c442866f240220ac8c7823081a71fac9d1872921fa172c2e880a30f22482c33a87af01a5482e36686c90cd2480646d91dd8be63c4a87ec7eb2746440433b8673289649643d786c70026477405182a521fa) (q (ReplayFast.packedGroup 6 0x190c4f34d5b9c762c6a685c8ef1e750b2672c8b0b11f6005c16483d50d1a2c4c26a8d5b158e49ac556950b0bba440c9a18b0f162e27f453d8a3f0cfe485c5888035163a459c76c8af502320efc7608e070e863f9c8668d0a9db32c4c2ee945d09213b5e0d688849d83037c2f542c98bba005c56f88990f221e641648ebf8c8a479244cc89918b62c3a73fc1ed2429226644c864511f6357656f8aad01ce2bd408c8adf07762c2c00b8c63241e2b1a44ccadf0bba005c88f88fb113230441ef82c898bb2f0443c8d96897f08644d2401791f62fbc57a8b151616005c58784fb1aba2c340518b110b7234d4556401796163574586801711f6440c31c8bad199e2b7c3118ac7155a0f140738e4900963db409d8219021e12fc316862b004631743b04bfd8f362ff26aecebf162a35745638e7f162e2bd412c83d516163edc8818b1d161e200ca1f4ebf962a35745638af515be41a455683b904b218fc5859319161e3a6e0648c6f021e2a5273fc0170f362c546ae8ac715ea23e462a8b0f1d36190c6c04d5d87be23ec73c801697b71cac04a4017802e2f6c9988e7e802f2f6c58a8ac71aba2bd400b8ebe9abb39fc6ae8bda9d7f2c3c74dcaad26322c2a5edcbdb1cfe18fc8bb8ac7162a2c4c57a8e9b161e1c6c9898b0a9d372f6c73d8ac7162a2bd412c8e7f0c6a17245898e9b021e18b42788caa9d372f6c58a8e7f15ea096431a88f9192a225472483b707612f6e58a8bdb16362ea473fcb1301462c445868503163619fc58584d5213939662818b1a9c774974588476990f21da41d84e2d8442308c8114e23a9063cd26f4c7911bd252f2701c7d1044a3f0a6edc5b90caa194ca128167011214ba6c8cbe708762f526bdc6891acf03942f44d5f8d0e35942ac889e9a77265ca2b46258d6618948cb88be87130e244f74d3186aa03841c14c2390ee21ec61148d58daa2352266cfe70e8a1d0c11084cc9a13079c3894cdb9aee297407b4cad8c82180c622cdd501ed31062d9858d0d9e15f2518c4f10d6615f2376c6a324da1bb43778a308a2f145c2f34c3581fa2212618c71b19592f4e43c90fe8ed7182c3b54aaf806a3ca252cc0fd1e4126e64438414919f00848e8474d86ae419a10bc363042d173e2e98e02821720a46c840fd8b9a042a04ac0fd012905ce0b9809482db05b404a417982f20252079c0f3012903de07b809481eb03d404a417f82fe0252066c0cd0129035e06b80948217173c04a40cb8196025205ac0b50129007e00f810a8307007c0c1412b803e04aa00ec01d030504a600e8128825f007409745d995b24acc596455195622ad44fb8abe8a272b3c33f8aca886b440480b40fb8b72413a020c5d90fce2da43f591010fd21f7c21a85c90d4e18cc8718fff008203ec0d487b7012a23ac776851316ed10d63f387df09fe2dcc2ec8b6922021d3447580d90fbe1f9c7158b77003244040f68b3d16de2d5c54f8a631442061c3e58449086a2afc6dc86bd0d76210c422832b21822e0c2a88ba306620b6c16e8ad9119e2bc41e48d3a919f0f4471645518b7219f42a885e6886b11243ef87e71c562ddc00c910103da2cf43058b6f16ae2a7c5318a21030e1f2c31d8b2d1b721acc35e86bb108621142d0832b21821c3c4dc91d305b60b7424983d308691d360f68b6f16d21d345bb8e2b01b211243e58db90d66210c42285a10656357c389474d9fe24834a5a45d98fce00645ab8b690fbe17645838b6f16962da459684fb0b7e2a7c5318a2118622f422ecc7e700322d5c5a585bf1b162cb227fc01922021f9c3ef87cb0e9a008c4678a4d11c613fc3cf911f015a23ec2ec40ad967e02b459845d98bb211241ef81ed1cee125a2ecca59155e176252ccb590cfe2962557caaf15663d0c55a4aaf99b22d045148afc8bb317645794a5999822bca526c0230f3e316a447d4e3167920c61ef8ebe834b2b9c3fd8b10833706940cd8eec8427071c55d41a7984e2d42011c1a711c61f9c00c91010fd21f7c3e588310046084c373cb5919b22cfa109c0231062084c5a88cd9166d17667f688c08427008c41888c110062ce466c8b5280472ddc0118b68834f069c52688cf0892238c3a6801922021f9c3ef87cb11f6316c0f686e71f66176410990868dcf1fac3f487df0e524a6474584991ee20d2c39d831526fa1f220d3c8cf0892238c3a680190fd644043f487e70fbe1f2c0d3929903da222c1a5831511f64224357888f0f6d069e22488fb0dce07b4844888b111e0d2c04f81a70d66176418990868dcf23eca8f81a50dce126c44792350e2e163c38846e78696027c04d85b30e2e450431c86e6949b0154224910103d20f8447d8497035244ca109d43904264dd456f8b11144719fc5ce48cf8fbe1fa4880883191f61a9c31f87b783da3d423d7cd2716451dae74d943b0c2e349c08c8aae842f08ec10b475390621b523a8ced91dde02523a6c7e925360f543f591010fbe4ebc3cf8753073e068c47d90888bb32ddc5b48513a26e008a27fcb6f16ee2d2c5b48d0f16ad05d65838b4b1ae22afa0adc49d14b2125a0a6cdb916d103665bb80239c56230200cc7e70a261f2c06984ff00322bbc5b9915d163100663f593a302b61f9c27f87df2202144c00c80d90bb200d43e58023012a05d407d8c351f9e1acc37a8cdb0826233c4508db916ed008e3f593a302b6) (ReplayFast.packedGroup 6 0x18e46088895076e008c5978b3f17de2b0456d804b00222ddc3948b0922062bcc311834f01ce476c7b6813b002e08640878bc71e4e1d822cdc4ed165e2fbc56083fb16c61ca42758b6b0f224ebc42a8f671ede0c749be8f1289d748bc5a6401191da1ff400843fba56a2cbc56d87cd0e722a8c53383fb09d62cfc639859b169a13b471386890d0e3afc56087431d821c748c087488b37440c84344eb8c7e0fec00b8adb1f7641a457993a514c10fee41c8b2f0f9a1ce41fd88370e5e13ac5a68c7b182a20b42cd4c1591361ce46cf8c1506c24af43a88eef00ea01cc16787ff2551305631f90691142227c209867b0c1217fc82e8eed01f920de44d88390f4a498c99d863f1829166e41c8b2f11361ce44008d3316d620dc2ce859b24c6441c6bc8b4c9a672cbc415801309d62d346998c7b967e043463d8e269a670fec41c87cd0c7e23ec23081e724ee07446db889f01fa4b8a275c73910722cbc1608b3f021a460c9a08b5887f72cbc44d8739214a0fec59f810d24c634cca6784eb16b250843e084b70cfe20ac6f98e27002643a45a681252a110fee26288390f9a226c39c82c1169a4afc96483fb22522daa1fdc2cf01fa2ef4160872f23f22214415826f08020fec9b580130f12222e0f3888aa5931ce41608b4d257e42945979333100235e45b5872f10561f1c009856f0ffe0bcc47d92c383ce341a95fc739165e0b349998801105a35e45b552bd86c21d4479192b7039f073c00e52b786c21d441678bab1dd94ad62818b7685e30f840f7849b092e4c5c178807903520f6a954c7c30f8e165c2a452a591f62eb208bc11702262e1a950c095073148062e486351c8e4804302527181ee054290fc5bf23850dae71386870d12491485d836a9c5738ac5b445d38c72174c90f862d0da649c2949c4191c614a2e40b87c2a167107c859906ea50b220c2ff527f8c6a1e44064498ba30e090c4c586050732138c0d651878736461c1cf526f9086212c16d83051d6913ce076800927d504ce27984a71a8a04cc29252618d6a1ae46e751879102539c0d64bdb8e5a2f6a86ec881035a1dde27187608d4b093c76942c191f617242ea86390582487c31686d324fa49bc8c342c18582172431c90dc858318e444a8c551de617242ea88e30582131425991f3218e54148d493090f321ddc24188b9278a005c9bd926115b62ddc5b18af3286e2dc2160c63918aa3bcc2e485d511c603246cf85ff1dbe1e6428687790a161a8c93686a51dc215249fb8f1517d2004c376801705821f143e5937b22ba078457952758eee49d293ec5c90c72487c31686d324de49c42748604a4eb142c76b526396ee2d8c5b58c73281d1e1e4768786a4c31fec0f0525d8e5e4f1292cc1a90819495e3428918a1cb1b448728626a477201ca004bbb864e2eea2bfc1e700250046008857ea46b510c5a35229a74a2aa41df8adc9ecf3d9c42a4e1183ce125c24d84390695282e33f8a0a85072ad40738b3283c32bb49148ae90f9a228420e8e111ada2b0c0f08ac315c217743e68a73146e27d40488ae7203a4ff42ab85a509e21d2442582810a4507865768ae90f9a228420e8e111ada0f9c5398a3713ea2b8c3438cd917462b9c2e886c70c4e2b8427884d503c2202c4048fc31a3e14945c18879050633c48b0522995d21f345398a3713ea18cc31d8ae315c22aa468f92451406037c64b5219a0ba181230bc5bf0d72045c30b43898cfe0e22905c67b0e1d48062b69046861f1dc4187876c8dcb18d46d543a5874a21f2371c6e30dc947ee3428b84a3bb49b45eb51d18b5e20928e7c6d511a1450610390fc90b7079c47e885b0b62341a36bc6d7228140b608c902ca32f16642c98670a31f03b43c5482591d220928c3c6a31c8d45161a3926ca0eb0f4c94d80ff228a125a330c8fd104241d4330514188ce4b22330c82100260d04436412396fa18b43138125024619825bec87f16fa3d8a548c6c1152144ce47e929b092e12540f690ff868e01e246bc6d511ad073687f81cd003943fe06881cd030543f6319850d0c4d42c60f39186902334ac1c582290e91013e65d880d009d1336032855b0aa613346c48810a0cf135443b87471a3e089c11482211f0a243c695855b0aaa17bc29480e700993a3620f8e8d1141413e6aa81dc9fff1e4ca544fc195be005c58c8af51c92504a790c3bd069e33c2610c80d184138ee3cb92429abb19043044d5b8e3621f46428371114130260f788fd137d2e6639f8fc09133169c42542c997862c4a00bc89905923c84586801716161e4458984d518122c5c43b85b91732356a164cf21161a005c44c8b0b0f222c4c1648bc291334ebc79088991619302671d8d5d002e1e541f08c089abb18e458788f7002e542c7908d5d16193ef631f8df09e432ea400b8f211f6f1e44a0e4f219de641a400b8f21162e1e5447c889318aa0edc57a8e4927363cee1d8824f18353ca61ef863f00493c865898b1b0f9a0b2444f4f03a4da1822164c8fb05913b6677a809485930b24586863f1f763b62779c63f1f753b6600b82c9161a18fc4488799112a0edc608867b15be392490c8ed921c6036c1c14ed9802e3b649ae8b1c9db32b7c57a8e59161e005c1648b0d0c7e22443cc8ac718222c4c6f889fd14f6485c450841f033241a49cd8ed90aae362276cd10f203938ee6f880169c0f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c7de88f70c7e10641a8836d22ee3d1c2898bfb0702086406d8fcf0cc6298467f8b4f180e294c7728e61089e0c1ca354cff8c7e2ff2603ce89134a2d6a183c63f22ee23dc7a38513070202e410e8c17120e258480a83070759198e20c83510a260e045fd8c17015e2b145538a3315a62b3c730844f01ba3a24a3582d503ea05744808683129a229c3eb822c8a270db49148ac507762a9a1edd01505e3021c0b4421385e2028c1b688fb04260f6c59a8c630f221c9c62d8f5887b7084c17880a306da1ce4a028b390f2a447c7668ab1180e0f14565421385e2028c289940507b623ec1a8841911261e543cc8213201a2b52289c8fb05e2028c1ed868d06da144c3ca87990cc5144e47d868d223e2adc9498afe87b710641a883b707be0f845fd8381180e08640738cff156d0bc61ed84190a263afc17883b707be2fec10c8c071d0a33fe3c8872719fe2f94010911c980f10641a8838117f60db45308f83174d0bc61ed851311f610643468e85280a3d2c20c8b3905e2286452d867f180e229a742c9f71669144e47d851307c2447c3468795169e50145a94513966610641a88ab5050640341c08acf076e536a1edc51307b62ccc5a78b511d0a2ad49498afc9d0b447c57e879b1f0e2d4a1edc51306da0f9c8138b351d0a1e6c57c911f15620eec1ed4e8591764a949cf45138832144c59b89f716a1301e3eb87d9015e10641a88f3d20461c7439e815d204a301c91e451388320d44809871b10fa39cc1788b3316a6144c8db863922ed144e1138f8907090bc62dc8b391b7a23e42dc8e730832226c1a8836d07ce193c31c83ef22ee11245d3851305e238d41e28ab0912f225c30183b71d093726397928a87b712fc5fd40af87b62a0c0578a9b1b923e4495e8bfa9f1745dc3d083df0692190c7c552bd843239ec5378227134a2a3a6e4ca77152e0f6c54180af153645743e587cd151e1ca46e48bfb04321d6c3cf87fb239f238c5514dc987720eec5378dc914d53e4647c8a771e8e0eec53540af88320d447c880aea15b25848124fd1a232473a057cfd1015d258e8708a96815f258c545805b00ae01f403f805900f602bca7283db15060d445fd92bd10fa16fc8568a86a57b1cf48ae4cdb8f2e47da4b1c3db15061064451867b12c63e3a152c729297902be20c92bd114619ec8ae87cb07b62a0c54585cb110e02bc1e383c914de29ac7ff86412a3a0a9466d8fce815f1ca405752bd87b62a0c20c8351257a16fc54388a30cf6438c7c8c0db1f2142b685690e2a57b0d4443e87191fa202be0578963898a397a1edcdbd0bba19fc54594a112c62a6c05192bd01b6039c535864507b62a3c5fe94f30ff50f6e0a58a6f14c20edc1ed52bd8bba028c03f807d00f6016c02b805908320d441c08385076e4af4535864518a65394113814b14dd4af69498a7692c710641a889630bc23e467e8838092c7258c5378351083219fc8ae87cb110e2a2c43e92bd01c20e1410c873d151e3ffc7c88762a57b0d4443e915d00fa01ec02b92bd128225840b48fe127e14af61a8887d00b210644a88c191c6a3f461de8a7698331cf460c49638cfe52848ae888700fa01ec02b841906a20f1c20a838128d6334407085e102d221f44a189631fc112962528fd0a45f1a144514f6f91ea1ab264dc34111fa07bc8b7849b23a64b4a557c07700e61ac234ac691006a004434a80a30f324d4c5578ac1167e18e49d78c73169a31ee6968af2955f00d4008864526a5297677780948d2b00d47b78aaf14ba1a545bb4aaf806a52a4917801094bb1ca463d92bd006a4e8c00c94bd14ba086412182f5155e326a63dc03518f62bcca6493a298f70db433d803527461a4c47e83470fea21b443a8db30e0631ec42d908798da004a7b7d0870e4e4e8c1218f6ea59b23ec63152c9a2ea004a843c727006a19ec9d1869516ee31ec2148019210e52f295ed3a3047e3dba917c79f2951476e0088adb078e2dd28bfcb0907822b6a89ac78f29511dfe1b9877e9d370f1c5da82272086227c6118e9b2269441e3cb94a8a1d3220c5ff8f62a10f08e45574f6f803252f2793c71f06bb0d7443e4ec192a608b274dc87b06a6444c2f34bcd91020d345e64d338322065409f4c9b95b6004458e8af326a20f1c5fd4c7d81ee181263dcc7d1639305601087372551304617a81a900f1288ea2d8fcb22fe1adc8098b5690ab084c59c8b5314462d1a41bcf6311091ff668b88848ebb036c30446e586d222122cdc4e3178d13ae081898a8287050c63743fb9b7a005a0aac6351be21b94064401195b62cbc0088b7107f63ef45b5859b02aa2b0437284ea8b372b6c0088b7107f63ef45b588f70b361ff45a6459b95b62bcc0088b7107f644143cd8b63044e3ef45b5863f0b3603242628c1e8b370fec0088b7111ee3d1a1fdc01116e223dc1fd8c9b0b362bcc0088b7116d60fec56d8bfd16c631cc3ae459ba20600445b888f7165e2b6c5b58b4d09d613ec560936d0f363be21fdcb2f15b618e43228ac107f613ac5b543fb8c8a2b0431c84ed167e00445b887952a162bcc87480e70e4e21547c88f6e802323ec1fd8b63002218fc6088b6b0b362d3456d87fd96121ff459744eb96122d34275887726251ff67a393191581166e1fd8b63002218fc6088b6b15b6175444a83b7161209648818e9b15e500461fd8b630b36) (ReplayFast.packedGroup 6 0x2af47368c710702039c59d8b051cc2113ca3581f505aa1ee4453867b01b6152c3418b55104625044b083da9047172c52f802b12a2241c116849f0e72468a3dccad70692297c47e82190f9647dc02982af240606c42c487d71d3a2d7a2c4c02b121224641838943120e21f42e2816888a31064451815d283e346c17fc351015e02f40158419114645742ad830710fa0b8c5fc89650702178480e81630c9e001c812415d817a457417184191146156c015869b015e0bfa042c0bd00561a6c057841902ba4574451855b05c6021417fd491078e346c83d4085842602145178aa702c6441c55a4163817a457417184191146156c01580af0a26495a042c0bd22ba0b8c20c88a30ab600ac05783510792178c7368451203a2464042851282bb02f40158213015e10641a88a5f157a1ee45aa816315ae1e743cb8b5f16562d9c11482211d121c6c43e8d4b1f0205748564163842602f43dc8b55015e10641a88227078a2d7c7368c710f1e208c5958b670d06229c2aa854f02c613e435d880d0b11058e10980bd0f720d4420c822716be2d5405783c518e2088c0158a5f043a1e3c5b38e89120e2584812816312062cac025903d1eea2a04a3582ff05151ee689a91070f722d7a411ca5f0056089c0188b5f0f1e3a245b3455191fa16bc41185510426027405e802b0d3602bc20c915d11461f2c2ad82e3125a2d54342907b21a6089c438834915ad15462ba80bd00561a6c10980af08324574451855b05c624b42a885dd08a228bc55a868520f62464113851288a302f48ae82e30832228c2ad802b042602bc1a883c91cda40748198453082a3d3c228830728fa28cc3cb8f788aa302f48ae82e30832228c2ad802b015e226c1a885510792178c7368a4716663d3c819492d8f963a54a5448238b5e23f48ae87cb103621aa279c1ef22de04d62d78db310e63a9c80c40bd86a210641c280290d3602bc8ae88a30ab6065c05e8739026a41ea178c36d05e104d61a88419207e11244118e3506da04d4178cf2d1812507a09ac21306a240fc6038fef16e902f61a88419070a228c0cb867b22ba156c06d80291c6a301c10980af05e2178405e84f301da0f2409a8b5f1676410c80e864921c6377a279c419114645742ad8c07015e0d444968933127a242482182d9207e2d8c1f984530c9e05a2178c35108320e14451819722ba156c0148e35042602bc43e82f10792037452f8b5f192e3672178c35108320e1471a821306da0bc49e68b5e85e31064451819722ba156c01480af06a2410c811890917f2250c499896509e6409433f82f090471a6c20c8e3504262db41de8b028d37301c10980af08320d448ae88a32172156c41185dd0d3619243428d511c6a0e1401480db174624245fc893312ca13cc1e48a5f16ea3a145a49167207a3d0a6a8c69b0832301c41c90b9114645742ad80af0d0a00ac5fc89651dca05943278953121224cc41185dd06a221f460c82770e4a299c8ed9003070212b425284f31bf62cba34dc8230bba1064451915d0ab642e4057869b1f0600ac6a883c728a1354634d8f8322ba1f3420c88a321723e4234dc3e706da084c603883922ba1f2c3e684191146208c2ee855b217202bc1a88a1d16aa2d7c9a887291ffe1a6a411c0af04263e2c50e8c0710722cec9228929127a364c5ba88230832228c8ae83510e4a3e241c285e101c20bc443e8d5107dd3e2e4118c07107245743e690b90832228c7c18f8b167e1c947c8cf89031a4fc477281f500e225827c4c02b22ba1f3420c88a30ab642e4057835112122fe4183894312a6259443e822d1dca03147c44f8b9f0600ac8ae87cd0832228c2ad90b9015e0d446c9924517f224f449489531dca0bc41c083c7045a00247c4c1f5288d0bc66c98419114645741a885e101c221f40b481bb05e13e0e20c8c07114645742ad90b9015e0d441b68e35070a0f24014819712122fe44a1893312ca13cc2f080e110fa0bc49b78d5188a2114c7f091d885e351ac66882f11fc1208e20c8213180e20e4451915d0ab642e405783510c9227dc3428823167e2814523890917f2246449989650e4a144c71a8385079213ca289c41911461a148ae855b015e0d442898d509e974054a354ee588320d441f793f1061240526a8c30710f905ee36888eb02f63542742c67b21c6208a704c8eb10523f42603cc0711d63f44893882e9aa323ac90691270025301e47591188f03239c3c0863310a2541a5c3cb350cfe2d3a2f8c5f101f91e06473878091ab239c41388d49503297c50e8b86912f21ac43687850f0616bc3328a8104dd1e861098b55159e52445a7469591ce198e40c8fd08c3f1e748fb45138c9e3e040fa93f08427238c109430785c64b2c60c42138a260c1c1098b63002245743e68b710f424412289c513042610644718b5913ee2cfa289c307042600d40088c070f32144c9a986631836187c1348d168cc7198c5b1461f806a004470487990d2a205c649919725a2418c6a885470c3d144e10980350022301c3cc869508320d442e58513112d301e1838213006a1a541f380a30b96144c93285fe8a270c1c1098b630a26198ea028b708a27190c560801121ee2fec10c8f8a860f0c1c01a8213254a0042183c307042610644718b5913ee18fc59f4307842620c44718010842723ec10983070c7e22541ef87fa860f)) (q (ReplayFast.packedGroup 6 0x2a5a2c4c72f19261e0c2c48a968f670f4c0f78dbe8f3f02a405590e08abb046409e45138fbe3722228c503153e157428984508db71354294451380b2016c03d807d00fe015c28994e5015202ac3ca89628abb02a4052855d049e0a2a327d0e1153d16264008f388abb157454d8795152e016402d807b00fa01fc02b851329ca16247eb45e18c7e18122c4ca7f0e5e02a405280ab1cbe149c3a084f10f1a2004423455d8a26221c13b80a9014a0a2c12787ab0e5e0294055881720921e32289ca7f0f1e144c54b872f015202940558fd70a52086426285519cd61d82289c79108a32a6c20ac3c114ed0fbe46088bf03860f6c1f78b831516467c54343ef949e467c52543db8d7e1aec5a043cfa1820cca1bdc607098a4fb2184c8a117e6387420e841b1e4e50d217fc8451caa4bfa0afc72902bd0b560d68068856f079c38190d326990a961e9916e846f19ec44f4213963a00cc579414b8a8a052c4e6801283eb0b1c2074169827606cc09f416387a2335a0a5c7350e6e05fc44087bf0a7e4a6420740c5868601e2008c8fb018a004473c83df0021034e47b8e4d1d9903160698163018a052c57941638022460c276863926a50316008838d0189052e0698b3f02962b0463990f4829700440a580c596c62dac38d8163169a18e40628b7101a62cfc5978d1f0a061f345bb416381a631cc59f801102c623dc7cd8e4d18f62b020b1cb6b165e034c59f80a323062d8c5b881631c162ddc6f593b715e63f64560416381a623b493140d391f6034c0b4863f165e004444a88910f3e1e641608b6b169a46b427d816282d318fc062416380220f8c5608d351611034e0b18b6301a6004434882a5046a08fc52c41639b3e172c348863f0e724294a25942b20c61ecc46d92bf169903168bb8010815f172c2ae8671035a14fc0344085997e1fd4a0640338426301c0428b75006610641a891db070202f456d8f8d292200ac34d80af22ba43b44514033980e02141098b7506da4dbc603869b010a2dc41a4821316ea02f410c841906a20e0406d8b2f00662d8c3ce80c51582014c07382af167e2c240b18fcf16b205a4a8a8603023216fc07e8d8b04d22daa0b4c79d0d4e0f3a0b1cc07010a00cc5b1841906a20e040628ac101ce2cfc34d8b71017a08640298b090f3a0d24157824f02d10316603869b010a2dc40198b630f3a106405e821906a20e0459780db11fa0d240b18277005602bc0f783dd181213cc156844911c251ac0e981f505aa054c11686410c76254c59f84ed119a2fe2019cc07010a106405e821904261a6c5b88351070208dc05c834902c602bc114822106f600cc56083dd18120ab4224824f075a2c22019c351015e084c60380bd010a1a6c5b88163044210641c08237017208a41bd821916ea2cbc47e834904ee299c015813101ce014c59f82af049e2c2454a83ad05fe04542258b4d040e031431983db114e079c3698032846f10641a8838102c6301c34d808516e2084c5ba80bd015e0fbc9f88449056e07d418482d518122b0463880e7167e08dc1bd81ed03ce11246048349005608645978053056a0abc2418b09089a0bfc5a682070c660f6c5b18d77197e0bea1edc24f14ce2a5408783db16d609a413592c50c590f6ea7a8caa86f709dc533802b220e1e743cb8b5916c60f6c59742378702302456080e7167e31c406d88fd069209dc533802b09322c2411b8b59165e0dec3ce879716c60f6e5b588ff1d12352c5ca437b869208641bd82ff16990dee47e834900a6438c35391d323ee20041bd8b63079f1ca45f3437b9862442a11bc8fd0692441c3488135046e0bfc5a686c70c66218a17fcac10232086402982af049e2a5211bc691158223f41a4821923ee014c157824f24061b3438881698c6623245a64163980e02141098b7508320db4451936f1a3505763488bd6818b1f5c2c440858d36057404280bd005602bc20c915d11460b8c2ad816302d251ac0fa907d22ba1064451855b017a0b8c01580af1232084c52f8351060e144c062887c82d302f4015915d0832228c2ad82e3015e02140ae8163121225bc499821302620d442278415060e0f3c1c0887d0bc208da0b1c2130d362db420c889b06a20db41f38187031a346c1f783b711fa07bc22486da82bb10641a888a302c605740c68d1b07de112417840c5817a457417184191146156c057802b17f22594484894306a240940628169010e06ec7a5415d817a00ac8ae84191146156c17180af1212250c6958163010a0d441b688fd03de057418382ff10fa3cb44df844928d633440fa80c50c9e40740b480811f09058e20c80bd0d360d441b68a5b0e4a058c1ed8d9305fe0deca0a43db8d360db48ae84191146156c05e82e3005602bc1a8901d032e5052042c69b042610641a8808516da296c55d872502c6178c8ae84191146156c05e82e3005602bc1a883c9203d021605e869b042602bc20c8351010a11441ed8abd0432089c5af900d078a31c473685511d3e229c3418b550fbe0a922a8c22716be088c52f802b043200c42a8901d20f6229a2a8ce891f3a2d9a1edc21308a22af458283bb08a2084c55e841906a20e040738c711cda297c0428551017a00ac0578b051cc2113ca3581f505aa1ee445383db123240744a889070c9e08b438e887c87b710641a880af042602f42a8808508a2) (ReplayFast.packedGroup 6 0x29fa0a5c09915361054537814b22ee2a5a0a5c13f150e01ec03e805900fe015c02d80a91ef2026454d88e31a1e2a8a09fc0991536473c04c8a9b00f601f402c807f00ae016c0548f79082a29bc09f8a9f0c724a948bb94e520262a5a09fc41514de026454d83df0c7230aa054c0991536105453780a9071a29ca054ca77082a29bc04c8a9b0f3250740a58a8701521054537809915361e64541813f1516043453d844f1452114209fc14b150e04fc54f841514de026454d87990cfe2e74228d11f14d5052e04c8a9b082a29bc3cc8c5a827f1054537809915361e6477b841514de02641ef8a9a81532a8c04c8a9b082a319453740a791fa126443981e7119102660548a970132016402d807b00fa01fc02b80a729ca04fc1278a7708a23de42998801029629ec7fb8f2b154611249f1414b80b2016c03d807d00fe015c05394e5013204fc12784511ef214cc4008d6301522a5c53b841514de052c224919b075a3c3c1a7842b14e641b40ce94b6829702a454b91cd153e016402d807b00fa01fc02b80a729ca026409f824f08a23de429988011e4609d404d809f1ac602a454b8a770aba104c94c842b084e2eac45187e314e621fc33d87c502960d3c8ce8a8b260a27dc541455d80b2016c03d807d00fe015c05394e5027e093c2288f790a66200438d8d6301522a5c206840919422204441834d06d21f2c3f182a70fca1f2443e84b523de1abc70e8607150511460548a97027e093c53b809908a229ec7fb8f2b154611244748c5e88a310545378797069221bc40b872f027e09ac14c807911fa07b44398d07119102a602c805b00f601f403f8057014e539405480ab10961f3445340a7827e029c54b84510aba1ca479c88011ac61f0a2aec41514de1c9c22887931a4a397a228c7cb014e2a5c05480ab1095029e20a8a6f0f3a04fc1a488fd08a22a8c05391d123ee480c23388d4814f114455180a7150617c43fa808524da29ac3c0855d150d11460538a83082a29bc3ce88fd069232dc2288a9f027e093c53b80990c9e1f2c65f81ed1142104c8fa849914e61124997464f91fa10545378349027e29dc8fb8db310ea2004901885b171629ea228c7f1185e23c2053c41514de1e7409f824f14ee026405280a7069223f465b84511fee29ec681929914e6452ca6e8a6a88a31054537879d11fa0d2465b94a112b62a7c4f789f701b6104c9cc914b14e6039c535413f882a29bc054807f00fa01ec02d8057015601642288891027e1e5c3c98a9729ca3dbc327413f88a21e24543813f14d618ec20a8a6f024613c42e78891040e29fc05280ab0a4613144df87b90f0926fe3998c7c8f731ee4228489188a229fc20a8a6f014a02ac5418891151e4134536413f88a229fc04c841514de029405380ab027e2a4c541413f94fe11443c48a8714ee026405280a70156081c319813f027a036c0878c430c5a26fc3158aa309e21434369844f0a42004c53d84c50dda1822549c891151e29b409f84f101ce148497a8a72937f310c3158c51154523262d780128ddf1a8c86b455191d64392228c07b00fa016403f805700b63de42a888c9152e114455186ef1c96010a228c8c9152e1e2420a8a6f00fe01f403d805b00ae016447e86ef08923144460880123ee1f7c22894e48ddf026472f84c514fe02ac052852709e21e245438a77082a29bc0538c09069223f45358053027e0abc15980db04320f44539913b01ce104c54184990c6615f437786088aa301ec03e805900fe015c02d8f7911922a5c53f80ab014a026429384f11cbe1e24543841514de029c2a8879d29ca22442288a830d661b443198aa30c5a043c461813d0892302453548c98f122a1c879817b15451546262841514de02a4055887f0b923d8c54184d5151e1e7411a8551152d1e2653f807f00fa01ec02d805700b2182c3c48e151ef11e2653f80a501561e24293401b90fe006a3c4c8c910fe105453784f10f1a1e244008797137d232653f860b082a29bc052807f00fa01ec02d80570156016454994e51192397ca4785270aba13142788a6b0c82335c3cb8a971d9e3ce266bcdb50f121cc463e4a9394fe02940558527082a29bc27884fb14da2a4a228ca8714fe026405280a7015622442938a8309e215f4103863708a218c2668c40b199f05cc03c4c7b8cfe35922aeca7701320294053855c98d704046bb4c3187ba3f125cac2b70931208e496882281330edc20a8a6f14ee0ef41e18a7314d607bc04c834911fa30241528449253616c43cf8aa314b22a06628871294b315c46ee88c08f3f16c447e914d08ce1b5400987130ae2209204cc099154638240bd948e813310545378a9700fe01f403d805b00ae016479c88031526140c04c872f153e4d543cf94e4937f3ce454b496f91fa2304224890b03ce434a4b1c79d196d24b670c823301f923265418a7f1123135472f48238206386411e92ac88a3043c635441590462a6c20a807b00fa016403f805700b611447bc80a9014a2242453c503153d2246145825914ed208e4118a9700f601f402c807f00ae016c2288f79015202ac4248803239d208e47c8451014e208c5398a7f1cbe523c2628ccf02aa29ac541884781ce33e2411c07b00fa016403f805700b611447bc8a7f220638522c4c50b0ba5114622880a5015641242c447b9815202ac40088171092))) (q (q (ReplayFast.packedGroup 6 0x16a09bc02124cd02f62d390bc815f3d7c8878b1081070ae4040c3ed07ea062c0dc405b9c2e4a4201fc49d05e6422201ec8eb0da21c4201dc6cf0da6004a01cd10f07463d0a003c38d14be0a7452b80af00b604dc51b80371466193c02b8a43053a295c057805b026e28dc01b8a33007e1f2c1da8a63010600f401c800700762774144828b05b60cd44b4894f045e28ec1d888791a962e8c44f8199114100fe01f8137146d00fe52180af00b60a7452b80371466015401f8a2f0c821eca01fc057071a297c01e8039010200ec4ee803f07964844959828b0a4e04f416d85a5031e0ce2057ca43071a297c02d8039007600fc05e814b1496149429386190c3613142d285b510f616fc3598a4f0d2205743208a2f05ea28dc7c780db242202bc51942f580ae0ed4531838d14be00e4040803b13ba42e41e48e6d067204f20aed3b900b5052e52180bd00b60ed453185c90c6604dc51b89e3053a295c0a5867b1b9a294c39392ba8297016c01c803f1bee17fa09bc9df071a297c1de8a3a817b296c52188fd00b600e401d803f017a292c29385250c32186c2d084c50b7e1acc52786911f1e057438980db145e076c09b40bd817a23f402d829d14ae1724319814b03ce1b4c38886ef0c5615f493686a7024a074c2858347093213a4093929b1dc218120a5c2f50296004a17ac05b0b920a7452b86cf21f9052e14e8a57148602f433087971466016c31985c9007200fc9ed85a10b62052c37585ff098a148a0a5c05b0c6617241c68a5f14a60ed4531803d007200fc2be864f218e17fc33d889f05121d0429140bd853a295c3c7841500b61c9c3ac84e31f3e086450783b514c619840f382f500f2052c0b6929b253228dc05e8a3e8297086411a823b1466052c51b416d9e1605b40d7414b871a052c52f42f583ce23f414e8a570f1e016c393838d068e0bd4a64823f093a3eb45eb83e4882b016c14e8a570e4e1e3c3ac85f50bfa17dc20a84e31f3e08645078a43076a298c1c68a5f007a110c51f8bfb146e53249aa81ad253e28cc9598a2e8887016c14e8a57141e4a6447e8442882b016c1c68a5f076e262c51b83c7079228cc20a8a2e82970f1c0a54443853a295c02d8f9f04321e3c5078727076a298c330926d03ce0d1ca64849d1a0e28dc1db8bfb147d0ed67b7805a829700f401c828880b7052c02d8a528297291c2908a4280b700ec02d8a67007a28ec9168a3f029628cc1da8d0308a1105614e8a570e4e1e5c1c68a5f14760ef451b82411b210ed60a58a3300b6299c1c68a5f007a00ec91683bd147e340c51b414b871a297c327814b14750ce648490ca829700e401e828900b6299c01d922d152a0ec451b834d043228fc213803900760e747fe855c80b7291c1c68a5f053a295c01e8039007600d452785b90296292c02d8a33067228dc2218a3b0782290c14482190bce17a41d884c509aa036c1a6835714a628fc393876113fe0e743e58e3714c50ce602d8a33071a297c1e389de80b7291c14e8a57007200fc521805b0f26105202dca47053a295c0a58a4b0dc628dc3c0850b00b621fc7b182691db61e1202dc29d14ae1e04285838d14be016c51783c90769016e368863b0c56016c7ef883504d60ce23c0c38d14be0a7452b86d1007200ec5be86270c7628bc3abc3c921f51b8e523814b1496110c01a8a4f0b72290c37185e6888700d4527829d14ae19ec33f8a630da2237487888af254e20cc22180130ad6072438946e3853a295c26284d51bce294a1c6c6e3071a41a4517438d871a28dc77986e2871b0e34525803d1d8628ea371c38d0ead052e0a58a468a43135401c8998882b3fac52943b5807200ec87d438d853a295c47d8c63146618e447d838d076a28bc64a8a37078a436a1dac29d14ae23ec01e803b0c7a369c51d8a37069e0ed451983b907610ed63cc9314871b0a7452b879118b20e341db829d14ae1e4401c803b0c6a18f44468a47145e04ec0738c4f146d0e3614e8a570c72314a14ec41514960e342908765007a00fca3e87190e36294c526877310021b8c533880314b61e6c4d2886d11260a7471c83b48dc7234c468924f0dc50ed662a87590eb64df452287c4871b297c1c68a670a4200f401d803f0ee21dcc43c880111a628ec1d3c44907690e361c683a714b50e3651d8765007a00fc3c083bd078228dc1c68a328f031e243c08a328f1300fc01e8cab14a628ec3b2803b152a051c51b47818a4200f401c803f05160e9c65587730656296c52988010fbe21c452185a10a4d0e360a3838c8a43148447583a714cd193e1e08a3a828f09041e883490f3a47a415a82ad0be24c3c8cd8053028e334a2f8c3d10f3a09041a482b523d210ec5f3872b25fa03d4029455d81b604ec517452191fa296a228c9df146d1056521803d007600fc3b888771b150e9e01e803f201d0e366558a528297182c850413f86b25272055c0571ae6046c72988c313a20e9c82040a9859e0b1c0bc816f0a7a01e2052d25b1a19026663a8b4a80ff122403ec2b3056a09a4941407b8ebe12cc5f2405b8dc64bb202cc6871e69009e02b802700722e9202bca7f02962a2c04c8a9b0152028c6cf84c5027e2a1c03d807d00b201fc02b805b1ef2029405584fb0a41052e03d807d00b201fc02b805b01523de409f8a8701322a6c4718aa30d6e052c31f8a831b0e) (ReplayFast.packedGroup 6 0x23bc5a887950e5e3ef4069889691df141c5738025159e2bf41dc8023169e089c12c828691db4d342d785b12586004a472c077068e0b1c60a936891131e1c5ab850715ce00945678023169e089c5a987cd1142107c5068b231f86221e6198c65113d141e011802508670d841ea84271a0a49ac779843287c7202441940d391f200940118795190e4682012c0d31a160092069c0d3259a2d42069c8e300222d5c0118b4f2026034c5a943d9a3ae387c7234025804a2ccc1ec863f07be22521ecc8f907b2009459983e31e522d421f1cb5300462d3c80988e500210f664778b56804b0f6455a8645004a23b47f9402587b22ad47cd8b5311c6004432283e300462d3c5ab9013004a2d421ecc50715ce0f644438b5711da2222443cb23110e008c5a786391c4e2d02443c50715ce008c5a78c2923c22d4c7058b508a0f008c5a780e71c1a2c8a1f0ceb31499069e25d8506804723ec47181a716a61e6c44983e1156a2bf472f8b51175a2b3c4438b2300464c6462a8b40834f221c0118ef3110e008c7a38e5f00222bf40d38bad159e2ad472f8b5115fa221c5918023263218fc5a080c90302166a011c0231cd62d42011cb2316aa2fbc01191031349069e00b844f034d269655a8e731682502c57e402396462d545d68acf156a008c5a0931915f9008e5aa8bad0046004462d879b0349008e5aa818116462ad45d68acf00962b9c1e282830eca18e48ea82190276043c31680b30e52008c4d28bc70a0f141ca264e6b96aa397e5d687910d1a313c1db83e115ce2ad43c88acf283a316c59182832a26483a647c361191d392e3f88c1d04c138fe43d83a89c6f1c1c384815a9c6b0efc5e041df827a1ee40c781de9c3f43546374e19813a026c288802104e93856033898c9bef15b4863927c9bd703f43034de78b92425265cc72919710f5e1eb92ee9bbf02543014ddd8e5e3772275c10309d64aac07e4ddd90561f226e7c80117c5372607e8ed69b6b138c1b4492d910624b26d3c50b1ead367e6a880fc9b3b18ac911905e9b231ca43e04d5184d236d26a3c64b13a934f6278857c9a7701a41e884e5208934d60828bdb298e01e23b3c87f0ece03f2695c101035d34960ea8bdc9a3b06b45f54d1b8c662d2a66bc80319a743044224c998c4e143493b4c978e561cb407a4c958446107c89d4c7d8466058a63ad1eb21dd31960cc88ae98bf0b1c7574c5996c614cc5b54c53a83e0dfa628c45110f927ae7968ad713d62c1261ec23b1ff930ae43c83c114e6241c32587f087530ea430c42c5858a01e25fdc88d0fe11ebe3d78b50801f003c4a14bf995ca16fc5734bf19d762cda5f2c8fb07c207bc8a5803e897f12fc7b64bd197a200425d2ce73174a2d045728ab317a719fc6914bd184ee36e49ac4bbda872005a5d2c6b71646502c55a4ba385120a2c16d825297272d146dc8b46971319543298efb14d52e0e41a861a96fb2ac4598940b163d2a8e26a8bf50e860b8c5334a9f8f72186a511cb4b165a4c6455f4309a8b61adc5118b52827f04641df83b2800f001c09f40ab800e02aa02bc05706110bfe003805705fd0c1e02b83069537015c83d4a97800e015c74d4a93800e015c8334a8f800e015c93044cd800e015c2664a8b80ae401a1c4c00700ae0e2208bc00700ae045a543c05724dd204602b8810802b001c02b801486d7015c003836a9507001c02b923a94ff001c02b8c9894f7015c0038d3a93c3001c02b89e08717015c1c54a2b80ae28aa018c057000e00c253bc00700ae53d2505c00700ae282a539c00700ae2fc2537c057000e2f424eac057000e2752125c057000e092a536c00700ae444a336c0570cd929ae02b95009273015c49c421b800e015c10d4a6780ae50d2531c00700ae431252fc00700ae486a52dc0572489295e02b932294a7015c70f4a4f800e351a526c0571d69292e02b8f7c8f7b001c3de49b380ae26ca523c05722c9094e00382529487001c77f492b80ae001c4954a3f80ae001ca294a3b80ae001c69e4a3780ae001c68e43f180ae001c1f84a3380ae001c9884a2f800e325a4ffc00700ae3e52048c057000e02424efc0572521277602b928e8b03001c02b8580937f001c02b8f309333001c7c0498b80ae471248dc05723bd24660038057230124360038057172524260038f08920f001c5e9490380ae3daa480c05721f123fe02b901a91e3001c7f148dd800e3e1246ac0071fcd234e00380572079232602b904a915f015c80e44cb800e015c26548a7800e015c79b400f800e003a448c007120522360038906906b001c4804833800e015c5c147f1800e015c6e747b980ae001c71f47b3800e015c4864789800e015c48d408d800e015c046478180ae24223a0c05717f1019e02b80668dc7015c48c464f80ae2e8a30dc0571a5517d602b8f748b0f001c47f455d800e015c61e452580ae2e2214fc427053d148e8ca85631829148693690e280df16fc0374451a8622c62221c7c90b2a3dda17ac1ad05e910560f1812502a507360e6862c876b03d47ef8152820f015c003835717163bec2278f5f190633c42c38f37011a02fc4b28106871b3f7c3154339841603d43958246862b095412f8ad282bb23a401a83d3084e0d84623846302ba248c0f18183003a0bd607a8398853b0c545de415d884e3d920a5cb530cfe2ce202dc05718ee)) (q (ReplayFast.packedGroup 6 0x238c0088bad24d6440c2c489f719b2104c17286150486056c0f680790a96071c5a38b451412200c7e388c1089219a44498016838f177400c83d511f6035434680a3004a238c00886b7038d035600c85890bba0d9406a801922062d0c2db8a1106da17744718011004a3f2c5c3908d0ca627dc7a183e914d50d9600c91030b1217741b280251ce619fc66c87cd17862ca21b2c5890032177406ac8fb0146318c0868fbb24d60f541b2861502b607b437a80d5275a272c3fe436588724a6c21d93a30a7e4ecc44283651ac2026c9a58e108c2b0e7c1cb86150359175605b83ae8ba713fc6144589803238e42ee80192a16028c01285b911ee393444d88e300220f546d58cd90f9627dc20985891dd2036ca88458980ee0d1c8998589089244e22c4c7090b6252121fdc1ab0e2d0dae00985af0d9e48fa191c7cd19b1006647d8bef11f6006447180110bba226c2e9832307be318c44a80a3244a18e40128855289e19fc1fd8d0f1e090c8e2e980190bba238c008836b0ff6005c08683230c72188c62d87a50b1249721b5c8e3002217741b585b723262b9408681e1002d0dae5708aed15d227d42ee88e300222f0c33f8025021a005c0f08c671876459c1b545d380323b342e985d507ce009433f85b9107233644fb82e50ed62e4c4fa8ae915521f5c6b38a46972717746c98b93238646aa5c9ca1114172a6c44bc5590bcd1dae2e9802519b227dc17287cb00323b3447d87190ed6445438d872314222c945058ab68ed737c43ca88170c72225a2eac0250cfe16e400b8dbd15d22f0c57045d38bba23ec051810d0f2a37c431c872f102e306c649869f1c4a48745ef4019a54a04a400c863917fa175431188e300222ef418ec63917fa238c39484ff0dca069c2e941c78cfe16e44718bd10021006600c80250b7217744718011254a30e40e38bfd0c8a0c7435b876a863b071c5fe8645254a2b9457d8acd063a2aca0e3c5dd00324a9461c8b930032177461c81c69727238c00888fb17de2bec5a285dd174a2e4a0e3cc5d038e4d6262ec055004a19fc471801118de2e748878c5d021e322a637cd0f15d531765598d0f157100662ee801898731c9c3c88f5882531c9c3c88c5b02510c9600b87fb00210c8e012867f0bba215444f87cd16862e7455b42739dda102c20782c71cad09c6138827306460c947914c298e52445c16794cb0f860c9413945ed805a00a42f64c1582123bb2605c1cf081d2ffe70a84da8033028c393801897bb02e40c4816697a3227c3e586530a5622fc4008d90944724fc41948f981ce0e22449cb8d084e0d8408493ac8033043400c8de88e971ef44cf4669883a232230ad1f100e644421b2cd170e5e1b24366866906c906068df8ac882eb140c0114129a54a1e44a0e8f58813305e420540238252191409488e316ee060431c93a1004602640ba402383022afc583802315b20efc0948639169604644718b77021a3d7c00b4023a59a04a40c08b3d11c62ddc5b480a3004616e431c8b4b1b1e026430a4129a3ca2c1c55f812907be3e9a094c12916c2060459e8ad9191a3eec578418182522cb4449906903021d2c0aac3d91bee0552449cb0702522d843a58b690e362d2c449931315b11d2e449874b15b1224e73d81808e972c1c0c0879518162bc41a79069157e0efc0c0879511f231545a581191e75060609482c120d22afc0948b6111c62ddc5a5818115b23bcc5838af1198648a408c834f0706036c673910f0045060679481808c7b13643a343c58b4e019c4d4418182522d845b488e31c560b046c78cae825306045b488e316ee04a41e28099254a2b6431e879b0e962cf48348ef317a11d2e0c088e3165a2da409483c516ee02646c38b4a8c7b4a9456c818116d204a488f8a23160d06060948b4b165a1e4458392a515b250749d7911f167a2bc49148181157d0f161e284bfa51250721e2c12916962cb459e80a30f224a9447d93af223e2b644498af1157e0edc58381818232535a094c1290f36060431e8d808303060456c81290f362afc47c8c0b160e31545788b3d063b0d3c25f41819cf604a6094879118b504a631c88310c723eec2ea8abf165a2b640258129167a2bc41e280e70302043c09d41818c7217540c0862d09e22b645b488e31c561dcc12c8b06825318d4881941d0baa23ec93f87911e2a1d2c6378bdd025230d2106c31d0419269639584b50eb10d8e1b18bfe81ab06b46f78c3901aa125a45bc8351299222607080e917051b86925883b1a3d10f61e986e0830b10f40c288b690ff3c1c00947a190fe180a283c0fd0c0509d613a8d63103a1f0a069c80318b902be599802516aa2c8c26a8acf078207bc1e98a0d168239cc9818e5b0bd619ec05580db0d662f24764810f0b5e16c4057929b22664f0c721402591c6008e06980170022008c5a78a0d0a062d5c2838ef322062ccc5a08b23004a2d4c8b38c6706d500960118b4f0a0e3bcc5998b2322062d0447d8ca3156a0094567950b22d62d42283c50316ae034c00b802500461e8457340d381a6104c2838ae7004a2b3c0118b4f15fa089c1a783b906fd034e2838ae7004a2b3c0118b4f11122bf406987cb1aea2d443ca8fbd223e4662477cc1b16a1034e47780d308be0b3465048ef911223dc869881708c2079c5a88499065623ba069c0250a0e222447b88ed0656) (q (ReplayFast.packedGroup 6 0x2d5457e83c307822ad456781ef05562d4c604834923ea17c494d8b4f0b621e7c02b42ab96460aac6378b4e855720e40128b5515fa0f0c55a8c8707822b3c1db889b04821ff46658b5126aa0aac8804ccb99962bf45888f871a0b301c5ac4cff98ce1ee452d405796b22b3c1a488fd19962c44643836d141a25bc439887116461e5c3e589c300ae2d424b7c80112dd33ce54887b89997321c6658cf31a062d3a679c02516aa33cc55a83c315f933ce6438ccb164607bc21391f516a631be3e68c6f1f85271632789c4999700945aa8acf07822bf2657c71b009e29ea643cc8715cd328e3a28c9786ee2282643c02516aa2fde1de8afc979b00cc5884b93869245ba543c36d048a0d2447e93c31a0e36cc00944cb950a0d641d644ad950a098a250c195148d05a62508ab502d22c8a250c13116661a243438a0d1142128417185eb17260dd40708937150e3b9c01884ad099641da250c6890d0e17742f2838106a60d5445082e31726186c49b883509422fdc265c6190382047a13dc7231119080e5a8834f1d1a00945aa8b59069e320c7908d930bba2834643825d040620cc5c98bb50995080e6438a0d004a2d545ac8203159e0d3c6418f211b2620340278285191221dc5e6844904f62ad46048b5322f6322e5268848990f28340128b5516b20d3c6418f211b262a544e382bb8bba1ee441987890c362e4c49d8d5f113e2ed42ac8e010241080e1a78c831e42364c01985dd192a09644e3883312ba2e4c15d8bb50406132a39fc4cf0e7e001c43e4c6f8f9a387410c8a0d119a228426a8a031a3e104c170943301b60df438f871d15ce299c48c925f073d318e3e68fc3164531766658e54905f235c858882e98732dac01a8b5092ef1e0454d8977113e1092614c11d075e070c6b94bd18bd650cc0754bcf98fe357c54f4bcd8756230c64487b90c36357c4954a55869e320c43e90b31b260ec41d7827b1566357c30c88ff1ae509ee1a780e71de217a409d827b14a90d9e1b39296977b208481c418587a20612418c2350f2648820eac1d519e51e6e07e8dde8de336d45e642378e3632ac1878e4a82ab1a0c378406b80d6238c584406b82ea08dc580879b11364fec57b8bcf0c7e2f447798a5115fa055457d91b100d51e6e11b8bcf11c61e6c57d8b09160233fc25f8b031a1e2bf23cdcbcf1de630a43cd8237179e2f4441888e30b9218d458480c90b362ef211bcbcf18722c0c4188ac517a22aac4fc8af71de62b749148c5d1f6e2bfc3e682271142107c2108c63098a134c11b861b01fa07c47bf84c91069318e4189437158908de31f82370bfd31765d48b06987320c42818b0700322be45efc79518360834649872f1be218d40ad8bde906320c43cc8c2982ea0064a0e8af897fb13243a14831979e05d4471863f22ee226c41894fa97a341a45e7caf9175b00640ba4001801600045ff4ba58ab22a6a5c9cb930d0619fc502864e9727283459986870c9d2a1e59986890d0e283443e83071141295634486870bd60e0c1c08b9903f2107c038c0710dc5289e0128b551666039c2f585e90d121a1c5068a27150e2952513c02516aa2ccc0738a0d0bd6289c543c4c71645289e07385e90d121a1c1e490b90dc626244a8864f128e186c513838118e207dc41a4a2781ce0f242f486890d0e17ac1b8887d173207e451384da94ab0f240738d99285a0e1c1a98835083e186a0b4cb3301ce00945aa83c9029617a42f584c70d1223345068a5502d221e40fc8381083e193c371894712a2289e1168cf913973d84908416996661a240128b550792283443e81f706e20d5441a866d1141052e5068b33004a2d540738a55169e0f2443d85bb0b7a39b41c1816916a6052c26889cb00621e7456749cb8432131451341699666039c0128b55079221ec1c182192a32107c73685bd0b7621dc5068a55169e45ec0a580310c9e1b8c26285df159e223444f81f30f961d8c3c98b510ee21dbc28c81691505052e0128b5507922ccc0738a0d0bd617bc43d8e730b7616f4a8c867b0d0e1a241c18413113a107c01886e3159e22340f989cb02962ccc3438689141a193c4b4861b004a2d5454385a302f62d641e7884510162e1e3dc8a6b9e422bf24e5c0e7004a2d541e483830432283452a8b4f0262014c47e83490f3a2bf465b82af075a272c22485af09320d940f3920294ab135452a85ea839316bc2d888fd1b5e4a6c02e81c903da2384a554a559c1a1a2454949cb8692039c0198b11004a2d5447e89cb14aa2d3c26a8a030bd62274a8c4a55869223f43ce8875197e07b475b8d0718da3a9c00949cb81ce38345a7879d1c5d00f631d81ef0079224e3ea8da1114121561e58fa8904b1a6c0488ae68ebf2ad458883c30e9a113c1ab86e7a19a00520c2cd030482423c93d875f0f9615bc44181ad2732138c25a84b30212014c8f993cf0cee06147758801105220943738fb311822cfa412cb0716362e2c5bb46e78dce336457e8b8b16211ff664b92fc8ff31194233801308e2474c41247a5868e341a3b5c34f1a9d1a36046896c8c2b0f7475845898ff230da1f4c34922950f567fb8251020d0d9647e879d069240c48fb41c78b8614920adce2124a90356399873101ea295200cc0d50e5e00641ea85dd014600942dc80190cfe035438c8bce81ab177400c83d511f6035434680a3004a) (ReplayFast.packedGroup 6 0x2c4485c88c1118632244058afd0e5e0d3c6788b7f075a1fc44198015021e093c60e8ee30236183c43e81ff11aa247c131849f04ee2f246f680db179e0e0c599821906ce03da15dc02516aa2d5c22480af15ce23044618c8910161acc57e834f19e22dfc00a8ee303de1c4c15d87150c822aba173c02516aa301c5ac818916ae0b9c22480af15ce4d343e5889f0cf6230446186b315fa1c4c1a78cf116fe192c0f78ee3002906260c48c0716b20c641d9447183da2e4218cc8f5089230bc23986a9150106266038b59089200945aa80af15ce0c6457e834f08ce2c441d98413185e16c45a983811cc233c46338c8916fe062451181b888cf117c72143b391ea247218cc8f50b5630bc48e42e7815e2b9c23f831908e20ecc173846308ce2c4400985af16a61bfc34d8b568dff25bc45942e796b20b9c4ad8b59004a2d541d986ff16a616841958449015e2b9c5068b5715fa0d3c85c8ded1096355c6448cf10fa62a7a37fc319015e1bfc57342e787661684238831908fe02bc57382e70dff16bc4348865002648cc2308bcd16ad0b9e5a7832b16a6212c42487cb0f9a200c5ab8b5111721cbc3e182e7186d0ece238847f065600945aa80af15ce28341d98b530dfe2d3c48e8b570f9a4694422884b08c615ec57e8b591b9a42e4790834f1bda320c2a98a9e92df455445846ff8dfe256c5ab46ff87662d4c0578ae70dfe118c34d8b108dff0ecc5a9847d063211fc22480af15ce28345ac8c2716a21c9c76383430dfe118445ac82516211bfe57e80130aea0aee1a7802516aa28346ab88c30d661c4c9368b332172364c5bf8cf105750ece18c844907661acc36a88c316b1198e2c488b487670d24567834708fa11dc23f802516aa02bc5738a0d0e2a1c4c37f867b24da2d5c59983b3113e364c3e58a9710d62d3c57e878f04050ece2318bcc817b23f42d785b100264a6ca01846506823da2057c0bd16a623f4057866316b102be0578afc82d7086c4078bcb118102be05e8b5311fa31a4057880117162c4445f86b302d6434c44f81e710b635a20edc34907a212520c7c81716a105ae057880117162c4421380bd16a6230422488fd12de2b3c869816b03ce2ad41e9849682d731a402b80bd015e20044608455117e0ecc591804b219224ac63182df04a502be1d980bd16a623f46348057004a2d541b68a0d015e063c1528ab50ebe0f9c0b585a11646014c0e48acf00963e8429384f112e61f2c47693c303b61c2437b813d021e18bca894973913e22842ab8199148e0eae17083aa82d731a402b80bd16a6063c152875f06c20f9c55a88fd10e64d343e5889f114205ac3ef8b4e82d706641b68a0d199608641708a470846520c4b9887710f21c7c38e893d106a05ac08890a3018d332e0cc802516aa28345f9874916a2155c3cb8a4716462b3c1d5c2dd1e31063e209929b114216c43e5934c815f00945aa8c6900ae02f45a988fd141a0cac1a48341159e2c8c1d5818f1682318c55a83d3055602bc7398b4f19962d443d7929513c1332e3c78d8504de40e2631c02516aa04c478c81190ebe08649088361084e428a1d5c0bd16a60d2402a8341068e31a402b88fd0b5e16c4009929b00f2079c83a875f02de11846e1418f817a2d4c1a0803b0c162c8c1a48acf065600945aa8c6900ae0ecc47e8a0d247e2ad478c804b10aa093c12a8259002a2d441d5813d242240e40ed818f169e1c4c0ee82250cf6251c44f88378fae193a1d9cc69017a2d4c22b88c30382230440081b100ae3d7c1d98b11049e20dc009845f059a3efa41bcc69017a2d4c22b88c30d66396c5a085af247e2ad404f81c100ae3d7c58884270766230440088fd1b022d4412c8acf069247d447686a583da0a9a05ecc6900ae301c5ac8ccb16a22bf46748b11106e1cbc224845f08c2230c00980bd1cb6070435240bd98d2301c5ac8ccb15fa33a441b84491622117c23080131ac22ccc05e8ab503de0f4c46186b31182200421383611aae283400a85b728f22f3c3ea889f114219ec16e82e11096318c2d08b4f0e1e5314a2f89210a72241205ec05716a245ec6448d57141a360400a87b9011a1fc45e281190b6e51e44cf8959000e0d641d98bcf04c635143ea80bc9b031cbc72d81150d4b2d0435283b29ac300945aa8c0716b231a46658b5119d220dc22488c30d662c4422f846100262bf4a348ab51ac2396c8a08b409ac3015c6448d57141a00543f88bc50232001c685cd45164533a657e8c69180e2d6402b8a0d07ce113c1ab8f5f0ebe3224678810f07a607bc6748cff166520de5888c69180e2d646658b51191e0b343978b8d084e3a2c1b08afd1aae283441b91671cb61ee44b989ab1a161f543e9861b0ea251e45994d0b86da2c441b0889f11420664211806505ba0b84345884518c620045a789e525f612f406b4837884e332c5a88b4106c23a2c397883699972bf40128b55180e2d646348c27100622fc0e19013169e28346ab8f871622340c5678a73190f0964637c9c7125506d60da81dc98d3140c5ab475f962200945aa875f06ae320a02bc02516aa0edc6438057166631a456783cb156a07bc32080551b7d31a66438057166600945aa8afd07862ad4411c1031046220c956843907ad1e7e07e8c690f35141e11983950a0d0aae0f786410dde36fc94d91f500a9015e64383b7004a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca424c849706360f7439d92af2796165c8ce8fa2828b02bc08f818916a605a45ab818f034a0ecc1738145063207bc3898499092e16441ee85b300ee1cea18cc02516aa02bc573811f03122d4c02b87cd169e06941d987d30faa283455a831916660a0c51384811b2616eca8c8067113a263426d85ee863302bc18c8ae6876711242338c2710562d4218cc7291d1603f418c83b309c64aa41b482c719a10ece3b086070432036c82e8383069a102a18cc0fd00ea139430389e720ba03342054145815e047c400818902d22d5c5a9818f0f9a2d3c39481a505ce2b9c94c842b1182112459183190b4216442af8567109246543e3942106560ffc00981e70e22126c0ec814520be2ad46f58480863305a45ab80af03122d4c0c787cd169e1ca40d2929916462b9c20988a30fa61f5402b82e7141a1c4c0f78ab50902177427288af0ec208644c341a596a6283445a416985ce00945aa80af15ce23d40b481ef156a069445c8413085a2c441a885e30d5a2cca0d2c8f505ce30dc21f88b082d323d41738189015e05a475481a482d323d408f880102d230dc21f83431ba505a647a82e703122d4c08f880111721c4c21685a102d22124460832b1b750b9e3e5818f16ae11c43e5818f16ae23d40c48b53023e2004a7c8b970e25063e0c48b53023e20040578ae7113e42e4450842105cd062608f818910a20c645ab818f0cf60ecc75b82a68767047c35983b316b2209c36a43b399de047a18cc85110a623f43fb8cb5185e1aac0f684990e260aee19381d70b3a004a0c7cdd103132c8c0c4818e854723f45d09344831f2d3c08f880105462d6445f818f1182070c38d8d7914e2013c49542a39032047a150c34912c50a5e7af90cd02221492133c34f1905062639c88fd1072047c40080af15ce28344ad88190e52434c5ab8b5903ce22fc35980331622118442d87130cf6228c2098421083e25dc24c8e8b0a9621641a38a870eb5047e0578ae70312047c5a9826716ae0a5c15083650fbe1ca40198b111d1632843e08a450152102c1b48b810ec10a860578ae704ce2d5c0c4811f16a62d3c0198b11052e015c47e82a119420a8c16688ed06560d244348acf044e0a1c57e820d04b223ba151cca11d162d3c012886b10e20cac1a48acf0f4e089c143872f049e1f04054840b06d212ec3c642a1815e2b9c0c4811f16a6099c5ab8b23052e410c47e8a0d0f960a9c450889f03da12641a48acf044e30cc7e18c64852f099c5ab811f16a602bc57382970b624a645e6429788260a843e58267052d0a86209811f16a6099c5ab805711fa06240578ae7141a21ac4388349090e0d0456788d716b2228c019867b16221c4c94c88a10d6600ec2a58b4105422d3c1139043235e0e1c4c387470bca22ba150c8c3141a1e3c5918b510f5e397484d8cbb09f621dc2e181bf0bea1dc2133c26712b62d3a133c189023e2d4c13388fd05460aec15086f710ca126215dc2a3023e2d4c47e86628547047c5a988fd004a2d540578ae7082610b46178b110b621fdc43883491e022b3a133c8fd04ce30bc35485b10fee1c4c243887084cf23f413382a1196a219475e42a18b6223f4919934510d24f1a133c8fd0b1222e475b8cb4823f047c6344169876e0f743af8afc823f06240578ae7141a301c5ac882516223c8c0b490b9023d05a602b84211142364c3e587cd16662d3c07e86f113c9047e15d8189015e2b9c506882516223c8c18c87cb0f9a2d3c39487c10f860b341d9811f1146104c054840b06d226942a18b8100261d840f3826705460a8424940a9859a0b1c05480130a72150c667411f941a1f4c30d89b5126a249c3278057015e2b9c33d889d115e177423f808b1aae274436185b7144e05a41bf8d3106a620d408f8d0a88ff02bc57388330aea2024644801307de116450f8e310c762ad21d9c02514d62d5218cc02516aa02bc573889f0cf60b9c404880b0632155c343855316662bf4790808d12da422c07e8c33169e2c8c7d08cad15690c660128b55015e2b9c5068b870c350b9e50688bf1182175c669864f1212210a15dc0af15ce140c5ab8c0716b228344128b1105761c1c38083191072062417388a1082611fc3979247076602742d9447f815e2b9c2818b57180e2d640c48a0d104a2c4415d87070e020c643978f23107201d423f809f0b16163497d8d0c8903052c513447f80ea16ca18ccb5900ae16845a8901310062d3c42187cb0e521f042c5855f0a923754599820384062bf215dc2bb16a2301c5ac850316ae02bc50688251622062439782e71142104c18c81ed03ce0ecc2d5856b25910ece03c8a49058e162c2a4818308190c662818b571142104c2d081891f490b9e39788390f964a8c3e042bb980e2d642818b57015e28344128b110b4206248098803169e210c42487cb06561ca43e087c30abe0b1c94c8ebd00f1031647a8c2f189a12540f680c4831300945aa80af15ce2fdc0578ae703122d5c15d82e716a616bc2338bcc85cf0aec2d0802516aa301c5ac818916ae11240578ae7141a20e46138b51104a2c4446088c31912119c4058afd0b1616ac397834f19e22dfc5918d0d075a1fc400a86130e72183c43e851f03fe129448f42bb8632301c0c48b5905ce0aec5a94319804a2d546038b5903122d5c22480af15ce283423d848111fa2d4c6138b51104a) (ReplayFast.packedGroup 6 0x4b40d583690dca1eec20480cb085249b2065d0610356068c06582bb0dc906ae0d1812d1dde1cd420381cb0f8e12d40d586af20b506ae0d18eef080e1cd40e587c7096a0d8431f81ab0c09072e0d18eef07fa101c09683090d5e15c403c82f30396339c47d83b30305072e09681a31dde101c18486af03950c26777836103460c2430385ff033a381a184ceef06c2137c27183090c7e06ac3014309811e068c039816f21a62ea43ff41a3811e04b41fc8eef06c2068c3d8840d23a60c2426f8eae8613181c2ff81a91c0d068e096808f07f23bbc0d184030bc2137c1848078880704b404783f903463bbc0e5c361035741a44f341a3825a023c03a8403035206ac0d1840d059a10142fd8443002619740e5941c888716742c8870e880b18fc76f44038c7e22aa1fcc3691b521b92184c88106d212d49e541cd858e1024206888106d24f2c5cd84bb039905ce2b88812811f05cc184836906c204b479182c701fa2ea431f926d283a23ec83485ff0c06279c0478b8110c24642184c12d1e4603f461a89e50612102c201863f0bfe411c1fc88fb2611100e0b982c724d90fe6241848b11290c260b982c724da04b47918c351dde032c15dc63f0f4105ce0968f2302e60aec77780cb08210aee15d8173025a3c8c07e888106c20da43e484b50bfe190c4f3905d24b10aee0b9812d0d5e0aec03c81cf05f21024206836120d241720e7d299194105ce0b981cf057715c42b187c4839f04b40b986af1e4603f45d492990812328431f8369054e023c3024173825a3c8c07e86070b364cca096c12d0806073c61a872f1dde05fc01280fd13ca05cc06880cb080a0fe42248ba908ce118c9d682bb24020c2473d82a7266623943e28de30c0d0c260088f4328b50aee5d480110892200415d881b17d20c2446341cf825a100c777840520c21cdc2e581cf00ea4aa45d4846708861f8441584ff29d1110e83085cb025a073c20184670342066c39b8eef080a2f8c221858b0e0d04b60969061059e11cc80b846688e71c040968eed0a460b3c39b842b08ea4a642398bab0ad64b3c3894523859e474c291446f8d6e2b92096c543025a11d42378dc68a87119c77787350a8610043e482bb0b2218fc47d9250825b01ac23187011752118423380fd0e760da45e386e5081e1c6439782c70f6a1efc3dd858f231a41a4900812c8b1f009478593f700f2167c2c7926d0ae617ec47d93488b3f2fa42cf9225243e516a2cfc5ad0b3d1cee1b08eef084e4eb477680948e0f18fc38747018b9641842e584672776151434c92870cf24a6416382bb081e2204a6143678e6e0d9a37fd1eb23d91bf676a80788def00a401583868de3302c20446ad802e2c62355c01116e91aa67e989d48bab1cdc55040af92020d5405740bb8176175234dcc8906ae041c00488a68cc721dc8a746138e561dda2f2c7690c31175e1aa888c8b57089c181458d88c63a5a2c4d18b0101136e397844908ce375c769449f8ede1dcc390850089030c3453f447f832a17a2238c45519490fbe20d8ba487b7109c1b0839d24d20e621d9c1c509310c6e7458db703a2067c00e431989aa2a4c87a85eb0bce038426689b285cf4bcc3134203a30a3e7a0d2c6331aed063e401916709f6304c3b987231c95062627d81698f72400451f414b8aaa3f920a2c7b32155047e16687291cdd00960a28b59023e3e5c0124145804a1d4c08f40af8b8621f202bc7d3135d0096682818916a6047c40080af15ce28340b48b57031e1f543e9814b170a193c46080af023e20040c4816916ae2d4c0c781a507660b9c0a280250faa1f4c0a580572532080c5a8882b15fa11544168013036220cc74588bf07b618ec18c420383122d4c08f8801015e2b9c5068c27117e228c0e184210c9e186c4b48afd08aa24243dc8849138e09641e7405782960b9c0b48b57031e051401281ef015e2b9c08f818916a6015c40087cd169e1ca40d283b30fa61f5445d8a0d05062ccc6c988a31182193c2098e8b07de0c6c2b1942104060c66400882b00262bf422a831887df06245a9811f100218ec1f78d5715f90c6e0578ae7023e06245a9816916ae063c40087cd169e1ca40d283b302960b9c0a2802503de0a0c59988a308263a2c50687d50fa6364c327870f0b4216442af942100262124860831987de3d8c909428380ee01d4320926d06321c3a0a5c2e702d22d5c0c78145004a07bc057818916a61f345a78729034a1f4c3ea8a0d0cf6052c2ee8641115e1c3c6ea8187050601dc18cc55f1aee465407e4283a9024aa20a5cb3303122d4c08f880102d222fc5ab88c1141a063c3ea87d30d12193c44e8057015e2b9c57e834f08aa0e0448488ff0bca4162012c02516aa02bc573811f03122d4c02b87cd169e1ca40d283b30fa61f545068ab502960c64209929911460a0c59985e310f6289a141c5dd09ca22bc3b082192285052e5a78729023e02bc573867b0dfa0ffc0a58e8b24da03f416393cb081a165c8ce9218828b02bc573811f03122d4c0b48b57031e1f345a78729034a0ecc3e987d505ce051433d831b07fe052c93686a70d460b1c9e5840d2552165c8ce818329823e8c04d81e7255e341a0a5cab5141a2ccc14185e90b76052c2f78d9317fd0ffe33d8d7c8637051433d80af023e06245a9816916ae063c3e68b4f034a0ecc17381ef1afa)) (q (ReplayFast.packedGroup 6 0x1ed674580988f63046c44847af94664ea23d5c8cb181200423d4d3e111a1119600888eb08ca0cf40f247a7823a30aa0f2c3b703ca232a0d4c3dd093a06a40a947a391c22ef2056c72701591e864228555109107ae0f586970e1d133636483cf8a8a150a0d1c8770345017e02f84cc866f0f3c19b400386a6000a061c87b01851e6643c8e3e834f142c0d3479590f22e623c8c4fb13c11e1e2dc9510811f175404746b1a70234fa323c6cf0c8d19de039949a8c931924358401d8c9200720c1c6490305176e32485da8a9319242a440258cee0092339c67300491ddea03802482ff05fc012420f841e009232fc65f004915062a080248d331a64012469d8d3a0092333c667004905c60b8802482ef05dc012417d82fa0092337c66f004914ee29d80248dbb1b7401246cd8d9a0092364c6c900491b1e36380248d2f1a5c01246938d260092348c691004915162a280248db31b6401245378a6e00922a3c547004914fe29f80248ebf345c01245d18ba200922e5c5cb00491d6e39880210a1644b20d1c879034513362ab84cc8def19fc6ed466d8ad22962242c6f70cd9000e0018a2a84cf0ef413341a78e6a069a03fc48500fd1d4e33f94248e77505420244df835a137a334c41b0cd113ce47e84f28e0f01d43db45d98bb2100a310c5c90c411c1653c84028e031e7477e46f1879633da365c0291111045e0028116806300ac01846af87a2527a33cc02d14d919d60158a6685570f4c15546718b92367a32ec7270e09194e39892d6860f00ac183429f86c20a7a323c5c921f919164408e928ac31cbc76944b98ac212e2321c3d128c118fe32095228b9b1734a8e463988be4f4a31ac72f238d18b63978f1281530b3c0544623903e40e2300cc4b086517861718c1882bf1fac0af42178e5a085a2e9c72726a916b691883fc8b3f51b4200459da79a0c922cdce8307bd16469c586ac8b1f4dbc35544b389664ca22b1cf2d086d150e33880248a4719d401245098cf200920a6c14d16dd13a62748608838b07148c644ff87862ae226fc079221a4ddc9b18246802300444f544c180223142228c01108a112fe0088c78897b004484f44b780221b2a25ac01120a1122e0088e988907004499b447380224ec221bc01115ad10ce0088a1c87cb00441f2440780222c12202c01116d9100e0088b728803004459543fd80222d221fcc0110c8d0f7e0088b3a87b3004457743b980222af21d9c0110f510ea60088b66869700443d1432580222d7a18ec0110f550c6e00887a6861317fc262912886034ea457a42af855e0f7402942f38466505a160c36908150aee0168a051aca2822061c6530cb206f406142798a5e19620e5c0fd012a1e6c9c4860482b7056c3c141c5819a22120d5cb69160e47045b041a38e3a1c7c52f419f854e4b4a0bac71b22e1050e27d83a8825300445a48aef234e2d7a064c72b096e1d82052c0db035d028e262874281330da404c408f8f8602a43e0406b837e1572023c8e70e2500662f385e901ca29b200bc0111ae22d22008c0111de60044023801711c605d4881926b00322ac40478acb00d63ecc1ab8c91077e0eba047c1750032226c00893af11c61e649528e7b28fd004600880c8804709e41804011811e3ca40478bdf00220edc5bc40118c7e011c0088129158500465d48143008e005c0118a61014a2b940518047002e238c834801100d6113c7a18a510049050e051804715d204a64718324814b028c04786351be20b02051c129011f023c05184bf20d20292047c143011e03265d68047002e05d40198ae2811f238c008863911f6011c00b8c571e8e315404783df01921a8c6fb84e3272650e20a1c02511c600440a18ae517f23afc35b8aa91ae201aa0a1c175008e00cc00b4035806a0092086c38f14b9035e3138d250c5903562e4872f20d62ee2056c88101a9029631f8a50811f18d42e4860323ae050c1ec4047811e04340ba8019008e1ca40528791033e0a4c47d8c4f18b63d9a052c04700d605d400c808f166e02940568dc10ba616d40ba80191d7e2df2056c08f02ea006402388e3021a3afc0568623063902960ba8019011e0a4a023c1750032023c14988fb02ea00640478b3503562cdc023882b105a029446d81750032023c08681a316721f343c388a10826119c0f3914709320d2c03b8aaf24a502960478175003206ac59b8047105a20ac46d8b35021a068c59c87cd053a228420980a188ce433a023c08f021a05d400c81ab166e068c3978b3511c600443c3802500d6035c16782c7059a08340508785014a491c0e287c114d2072c7b184bd1662143c2cc870d0c8a011a0e5c08f021a068c14e82cd02ea006459c87cd0e5e228420986e5110a1424200888b11b5071629c853d11b6143c09386d30c72213206bc1750032023c59a8acb021a06ac59b81a30e5e01ac3c387c30f9253a42b2925b17561ffc3c682f3163e093c06b83b9044e2f949588ab081af05d400c808f021a2b8c1b08ce320da1bc426080d683471cbc40b88f70f2a33943c181a30f0906ae0ba80190f0e238c008808f0c0223dc59a8acb00d610cc5718bef163e2ac402590808347083492d87c8833f1cbc1669175086e3c4a096c4af1119032e10692e7081902860508782811f04b404780fd1b6e172c745819f003a0714291831b0c7e23ec388408f811e) (ReplayFast.packedGroup 6 0x1ca4849882b07fa1ca40088f4306f10bc636781e510560ca20f2cc27075104d629181770d5901fe224844f09264a64356403d80fe2c0c01e8134818f1c9c675403d880e031c5838011007a01fc581834915ba232c1db916f05424a640f240c79176004403f8b030692101c56e88cb076e0bc40f7804722dd01fe20388cb03de00f456e83b700fe2c24232895b160e1b54475803315ea118c24b849b11ae0cac063880119f901fe03f8407007a232c00888c11186200440186b30e522c043c983290b5a1adc1bc442d80f20e160bb867286f3056c6a88a490ebe238c2a143298f2618ec4d68f4904d23d8c1c6407f807a256c2038b07089200f456e88cb00220edc0f7807f00662bd419484972966124c475833d0b1e1ca445f89d1100220247458a7f036206fc009836f0f6e443c57c83778b5a081c32082a286df238c3af84cc865b1b242a14329880e2c1c01e88cb0022104c94c88a10f961ca4194859b13ee00d429f91090b1d0ca694c86410522139407e82350ec10ac638785b30b16110c3e242a39aee04042904291885210ac6bb407f8386101c46581ef160e112456e89f9076e00cc85c8af500fe2c2422d803511d625f48fd84970c9e152c94c407f960e2b7485c80330386004413b807f21820cdc22c893512cd01fe45e88bb160e2b740198af503861acc20388cb03de11242cf803d076e211442487cb0b4629fc17e830d00fe124c209929911460a0c33d859b13ee14fc8ca886080ff16845838add00662bd420388cb03de167c01e80110686031c745807f16021dcc27884fb0b5a18ec7b1862680ff1ca43c9807e818f104c2448d69114501fe745807f002620ac71087c080ff0264021898311c622d2021c63b0b9d00f62cf840715ba232c1db859d008601fc915803d0b1e07bc1488449092e124c47a832b160e1f3482180c7117a21120ddc03b0c8e4e5a063cb070f9a27e442585a511f627441bc837706de10844c587450c3606ec0df8877018e28ba148c407119607bc03f922b007a163c0218011052223d48a5832b068630dc45c87cb109616845404291807a163c46186b3080e01fc915859d160e1f3401e94fb0b1e010c4658add052206c436086bd0b5a457431d85d1146a2bd4313862b1fbe14342338e8a8523101c03f922b007a163c56e859f0b3a2c1c82189f9002209dc460880b19121ee44b388330f9a0cdc42585a50c9e085621088a084171a3419b403d84162c1c46f840700fe48ac021859d119600441db81ef1c12452c24b834308c630dc724803c8417101c03f922b008616744658add076e226c0f788eb092e118c47d841915e904d634a8b0880ff101c46583b700862e4c008407d8a7e150a021c4070b3a2b744658011082601f403f8b030f2e2c0438d82f103de010c2c78047160e229447e81ef19021acc433871317ae18ec2d7847908ce392443e404791fa30bc220842d196a46f42d8932b25a63d341514043919607bc23286d5008616bc3fc804680fb104c203859d00fa04d491588fb085a39248de803d96021c6c10585ad11ea00f2105c87d0c163dbc23c403d880e232c0f7863b007a1c442c786b31b7104d62ce807d16021c6c2cf8407119600441db8839069204d482b87f7185e10fc2d085670ad23b2c196880100921db427d85ad104e0ac209ac0110692101c56e88cb160e0bc40f788fd026a119c0f2c03315e901f620388cb03de101c00883b700fa0cf413582ad2506082c148821503c90a4604d809f17650856008833d0136027c23a832880fb104c203859d00fa23d447e8b071cea48aa03ec07d0092167c203859d1196004410a87ab069204d422480130dae075c2c782910e262f5c2d082b18db6166a148d1d31bea21b20d4c349247e18ec2d8862b0e2206a46178d10842b101c915807f8826167428188fa80fb104c2ce840700220edca4c807f00fa0cac1a48343090e48ac47d842d1c9208540f88269056208642cf8add13f23dbc89083850b3603a40708fc3106a0e2a10ac59d0826101c91588fb085a2bd47248c2f11960edc8de891d0b5a0a44320859b08f2249c38985a10abe15ac42488010429249e2cf8add13f21acc36a858f1fb621f4461916701c22354469429182ae0a44388491d80763d8c31d8c9891f739d458348f78a8a1f0238bc8f5186e1c5a3fbc8f3069246ec3fb8cb5185e185215ec36d078e158a10bc09513c6085c15e8d7691df22344d147bd82fe19ca1aec35d0f79239e03b80730c911cc601087310a163d8c26148e58a22331c30986050486279a471c6930d2e01e22cbc8fd0b5e165c75b8edc854323f415048db80960efc14548d191fa05f436681e70ce6174425f48c78b5e1b2438948b582fa1b3420588830ce522ce1f2849691630f6447e840700220eec3ce8349077236cc2338c0891574f0c00948a78f3a23f41a481e7196e341a44ac4491811222e94d85b1247d22261dd83b890cb1acc339441183da1c42190c369002619ac190841090c31d7c2a142af86920abc676485982fa1422429c25d245921463968c9e8e571cac2718758909b1c9c3c98956904f17247b9441182fe1042412c5d11afd207e0c1801d01e91b7636e86d9002520667488a429027150c9ee80248fc31ccc9e247bf93321b8a2ecc5d9157d1eee3198627178e375425d867724d91ede33f85b91b05))) (q (q (ReplayFast.packedGroup 6 0x2d4270853d09863d8c237875e847f004401e83bd180e2bcc2208fed03ca104c03f8343047e0bec1638b8b15bd110600881e508260edc5c981ea874f0e8446042eb8f820a64141c53f00f107960f2803d077a301c57981eb088207bc32087ab11fa0a0c22488c31e861acc3488710850707940f585ad0c6e081c141801108820d241d3880100fe0edc0f7934d22de1bbc2d78f4500f20bac3e290a5104e1a442a48735175511061d3859d03ca00f41de922b1ede39d457843ed80764e5a1d3c283002200f41de8c0715e60e9c3ce87931fd90e9e0f28283007a0ef40088c0715e601fc0f5872b10a203f407b83a71fda213495643a780fe0044141880124850a0e0f281eb0c8207bc01e83bd180e2bcc03f83b717162b7c1d38af1117e230445286b308921c3c3d585a124562124839832b0b3a124c1419298874f23d475441e5807a0ef40f283858a062bc20f2c59b11461a2433f86870cf607ac01e83bd03de301c57981e5245627d44508d570faa193c10a85ad0c761744363870f0a8614fc54642159ca6396c41941e5802207ac1db834922de166c01e83bd13ea301c57981eb0f5623f40f78449008e2bc445089f7114619ec2ad8689118e119c7248adf118639841f6903f118232240de830b153d01fe0f5803d00220edc3e5807f0692079410a83bd15e239dc8b7422b8e861d2438f82e10ce908560f5807f054e07ac1db801100fe0f641a481e522de100c215845a83cb0d2465a88f303c907ae01e88cb11120f62062c6cf0a1a158431382691ec501fe062807f03de18ec115407f842a21dc03f81eb07b216743e58ca3080508560628c0700fe07ac1ec859d00220edc10a42f9874e004a10ac1ef0c7608ac2018483042a0f7c2e4864705f20e121d3c5f30c590be61a182f908ca124a115c7ef04550856200840309062f0c33d867f0ba21b1c313870f0a1a1102062c1eb180e163c01e83fd080a355c8b38e5b03d6301c2c7801104ee00f403f859d07b20ff410a834f080a1f2c1db87b91066259c24480c50e8a212c1148336818b09dc3f88c1d10660ff421988d51bc21fb408d83a7018912260f5807f08020f6420284330b3a1f2c00885a503de23d41d1822b0c82166c5c881871f8608a43274215880a1f2c20180391cb6355c64b840522ce1f2c3a487b91356100c20087cb096a134c10a80610d16122210ac7b90866085430d44898f960eea23ac0db1ab910fe40583328777227c201438582e61ffa079c1771dda06bc3af80f30a8e00920f5c50303d508ae61b88f50e2e1c1c2b5807883d700f41de89f50022301c579807f245616743e5827715e207ac11586411b9a166c344837884570edc008807f007a0ef46038af303de07ac11588bf11822e2c359844915be1c3c2b587ff253252ca115d1d314d2230422494b283d7167c9158011007a0ef46038af310162bc44fa807f0b3a1f2c13b889f114206640a9884b0f9600f41de8c0715e648ac578807f1142104c44f867b101220042ce81ef244a1cbca7485a103aa0b4c85d82e100f22b7c7e185650ade166c3e48be30c820b3407e8609250a1c3c07b891710fd07562a985a1033219ec0f78af115e627d43c08a471362113c77d80910d161acc0ea870e82a70b7452683371a96134c4b4871f04561d22097c2dd114101fe01e80110776232c1de8c0715e604bc3ef91010fd63fb43c9807f020219c4956407f802200f41dd83bd180e2bcc09787df1fda1e4c91588090fce2bc4465910103d21fa44fa807f0f960edc2cd815303d618ec572889f1142336472d867b082608c467f849715be1bcc1c241eb8f9601fc1dd87df0fd244043f3803d077a301c579812f02a648ac40488cb0892119c56f81d595e227d457988c30c762b943608cfe82a700f41de8af1180e232c91589f515e616cc0a9844908ce230c56f86b3012207aa0a9c03d077a2bc400888cb03d20edc2d988a119b2104c0f584930d9a0cf4009412f887e166c1dd88cb00fe0edc3ef87e922021fac0f481010b661904936812f03aa054a21fc03d07760ef44fa8011180e2bcc3e582770fbe44043f3922b030e0de4578417182e219ca1ddc7e7080600f41ec83bb077201fc3e58011076e07bc21f8013067a00cc45086ad0826117c249443f8fce100c3e58e7722020f6403f87e7080611943e5803d07b20eec1dc81ef0066227c356867b02de22d4695843e88cb119c22dc0330d5911062b585b280ff301c03f43a386860be48a5407f813a0edc03f88cb03de0e8c880812f8c8201cc0808521255a054c09780fc8747004401e807f077a256c578858f0fbe48ac4fa87cb04ee166c880818706f23fb43c9889f19b219ec36485450462150a1bcc8a122f621146ab82dd149901fe03f91008463233c3af407f807a1f7c202858f0f9600441db807500e601fc22083fd046204d41d4879306f220c41d1910f06dd04d66878f870d2e1b242a2813484630cac1548295046244bc1d442318e5208c2220c01112b6100c01e83d907760ee42c7863b05e20ea440188c10892113c35692991d160dbc7b182a3087f33642cd42f18f261434091407f807a0f641dd83b9002201fc47a81e58882185203fc3b7007a01d41ec83bb077207bc2c7807f00e61f7c202801105e246d40f242f1876e00f403a83d907760ee40f7858f00fe004417881e506f3) (ReplayFast.packedGroup 6 0x359a458c5d10a851ef63af87bc91370ecc4eb48898f26354243fc0dd022204e22ebc3530bad164e2c9854890c308843a3484fa04602ba3f0c6270c56142c3f08fde8e6b1cd429e87c0906314fc012803d807a05f486947f98f6a3d0c6138b448e2f172431986d10e2d1fde36385cb0fdf429c2a147ed8b4a210a3f3c35f112107de0fb86748f8f2acc7a18ac089ef39a45978b4d09ee1ad474347b5909e2dc22a0c56718810cb62a0832c8f571e7c03c47339dde3b641ce47178c56481c31347078b924bc236dc1ef0c821bba36bc1c314e902ee05d80ec8b2b00945ec840c833716bc01083691e1e2f8c167819b0856165487587128d9f00847878be300ea1522314c7290e6e18a21fdc079253e0e641fc83fa8ccf07b423e94488c2b1a4c471929b068e1f9415b849c8b67220439b8735254116b641e8813073d163e99e888322ad15ae4418f1b01f90ab629f87c683d7090486e8d3a83a30e5c44088830ec24df440941bb804a150c0e88e0e8353023c5c64047884e07548ba8467002605f46e1403d82ee167c787817e802306ec2b583b7002207ac5c981ef007a00d4604804708060f642d6812991fa1a4c98b88c708cd01fe2818402807b06ec15686ad002207ac2b58349076e00f41d48797181213cc233403d83760ab4356807f0ad622c40dd803d035204a2156c1bb03520ff401e856b0d2a17e42c741a9802215ac1a481bb07b201fc0f583b70a06100c0d48b93055a4d342d885ada532116a156c63b18122e4c1a490d310362eec3698461082a18bc91f93171822386442b82ac8b3f151c39a87c08b3b1f6411487448b371ccc6d241a98f2e0d240f78b9311fa302492184f310422eec36981a88b334f84476456f91021cd40bf840e80fb174403e456b8a0600e217cc1d50a7e499c012854303a20be22b4c2c72796119c3338eae8acb151423343799d220de4390888c86f33a443b7876d04be29da062ce9114ee1dca01ccc070376100c202803d07b201fc0f580110b1e0de4400880307520e9c2ce80390c76031422d855f8c7617548ba8f6307d900e620184050f9a0ff401c823f22ba1ab228bc63b07d90e9e39787930f823d549be83a7109a49b21d3c6410ce2180c4268c6a86f30de40dd8403080a0f641d390b90b1e19ec0f581ef0376100c219807f007a00441db8d57117e2e2c35986ad0abe145c2d084890e1e193c32086890b35145e359855f086609dc28b8c8a8abf19ec343868307be17342e58d410f79145e3428442874f163c0dd8403080a00f41ec859d0f9a210c20187cd080210cc2d283a71142108432784899aae22fc48488c0874f42e420143798376100c200840506f20e9c6e6859c874f163c45f81bb0b1e157c2d0803d07b2100c6de86ad03d607bc03f8011076e1acc35b83fd0c761c3c237926d0b3612241d385b90a2e1dca244c3a90f2612222afc1bb07b2100c6de86ad03d601fc00883b708850de60dd803d07b2100c2c781eb080a01fc00883b706f108d611a8269055912261d484031b7a1ab422184b5091222fa25ac23504d20d9a1c6c63b00760e32244c6b30d6e0ff431d838d9ec6010c1c643799b7a1ab413b88430f9a0c942218d57117e1af435d837888df0d0c2148e6688871ca40f783a108ce110421494b2888307bc47183e30a7e4a64079807887c750848ca80130ebe1b342a143a18a8a19dc8ca836e86f3210c3ea808d12da0ccc424408792d226dc19980870553022c3614295a2ea08fc41584670026078c092828382fa076211fd1750e5e17543e085450a8e14fc2338013253202620f2c80b07c50756397882b11ed06ee01e83bd03aa2b7c11f81e50826004460381eb076e07bc5c982830b3619041bb8493067a0a542d6820703750a561db801103d607942098b930506166c0f7803d077a301c11f81d515be0ddca59926d09260cf45798039116a004c3058641013a110c90282a9052a19c44f484f11f721664768854286ef2bcc22484670c8e2b9446186b30d6e172c34883ce850707ac0f7803d077a075456f8011180e0ddc578823f03ca104c03f827724560a0c2d6863b06521f342ce9175018a1e4c23380130b9e1ed2194ccd9113e1744363867b0c4e150c387850d23cd0a0e579917b15be104c4fa8e1700b6291c1bc8cd905a62004471872f01e60a0c3e041d5888248ac1d0859b03ca00f41de837715e2107420d8011180e2bcc4fa81eb04ee0ca4343889d06f2202c4048a4d03aa212a194c44124560e842cd81e5007a0ef41bb8af1083a106c0088c0715e6113c11f89f503d6230c6e686b30b3a45ec4608d570c9e200410a83290b590e8601e835700220ef46038af3089e08fc0f2841300fe07ac4608efb10021acc39783a115ca3d0c2e586910ce6528c3e143a18c82172432383290c4e18ac1f6850b024a3f7c19e948d0be649b43e290a5104d0dde0f28413002201fc0f588f5229622e41a18c36847f00f41de8c0715e62bac220922b1fda08fc2ce83a7194d08fe01e83bd180e2bcc2208fed15d607ac11f83a10b3e23043858376874300f41de895b15e208fc1d08079030e301c579844124563fb457581e513ea166c8bd8f8713be348452343a18e5200f41de8c0715e611049158fed15d6079420989f51d223e1c23888bf11822b7c22483a108ae3a2c3b78773138e1fc439084f1111a)) (q (ReplayFast.packedGroup 6 0xcc31d813110720bdc36385d112de1f842788b0b2496168491f455b8a062d84596950d1c5a156a352c8170f2e18d42cd838c8ab7140c56c8cc3226236245fa8fd5224241bc2ad82e50d95017e26d801100be1a945b18b4315fe357c8a988df1ca651e4859826729c91a9602f84db0022205c05286012086364c3528b4d09da2c2402c834f22a622a661481a28d4b23f435283e91152336a352cd9320862b3c716805901d216ac5668b21044e44c489086ca8b572a445e740e984ce16ac562405f8a06136c00880a502622d2c5b093a1160e0d3c596950d1aca408c43e85eb0e3a03a4070805f0d9608a483782e50e91136e2818af115e62ba44fa80a5026220e41c484db0c761b1c2e881810fc2043c0088add1ebe2b7a26dc50313ea04c45788af315ca22eca3c8a9100b21a9413b801115ba2b8426a84db0fb21cc611588a08d4b2b0c008850315e201645798ae5152251e44fa813115ba2b8426a84db0fb208943a444db8dc6068c4988a1b17a112f636385d10fc10bde300838883031b1c2e8862a814b1a5428180a50302100c19283d907be0ee43978817080e323421b88fd0f2e166c66d89ad1ec61f2c37284bc8303140c008818105ee281459a8ab1167a2be41a78b1f0066410c7368b0d05262b2c5d38c33285a4acc8908aa085ef140c0c08011014a1cbc40b82f716c22adc57f913f01ce178c20c8b1309b60a644f78f2311c61b1c2e885778a86151c3de42f7814a205c397818110720bdc2bb89ed00660e2455685d1047e1b94a6786638a8e1cc22bbc72f01ce004430089ef2086364c8be85d1110a0d346cc866310fa16f446e890d0c361a1c2f742f78a06205c5838abf2a1a039c6468ad90f2e18d42cd8c93135a00ec7b187870bde4b143bb8a688303140c00880a510722bc45748af315c62b74397881715c2270c0c087970b3626b460d8f63049e1b947fb8ade83032b8426a8aa913ea182c3b28ac3141a3e848b984f10aee267c4d0878d131e093c28292b30b760894a19864e814b02941ec83df07720ff425b8d2c815710ac17b40a58a061cbc40b80ab03022cd459f8ab1167a2cc457c8119069e23f40198b0d1452443c1498299047e11241f28acb11c61f8c15389231bf24a640f680a48303140c0558011030228445b088d116c5060605581811582331456d8c8d1611060605580110d4a18046c9904314aa039c0c04a5595662aac6af88df0346454a0c0c8fd0022410c6c98601102e060466d87cb1406227c52c8b210d0e454c79081a28d4b140c9d08503157e039c2818fdb165902ae00889f515d22bcc5718aa915ca22ec56e811911be35cc05586b30e9a2b7c39788170532238c47e823f0d4a12fa468cab716862bfc2db811914a9158e0be88d121be238a0c0c5031fba364c2b1900b159e060482180591876089c30d8a9118fe0c0c3dc4ae788ce004c0f3849695af087c1434acf99f6089c611467d864a12dc3a142f788ce1262038c5b91a461a0433e8ef11c620b8403841e987a607a407f8158841310f499e820905ed2af6271820e956b383c2844aaf89a217ba550c25117052a5e39485690a8a19da546c20d1f721e32543cb2715ee3e1c5854a798fe226644954a778d362e2a53ac5d10dba0f3a39fcf21069e355c35d88f713aa16e439f4a6d8ba21cbc535c885063a457a534c67b0ce5299e5ad880328dd298630b8a7e89ff3e1c27f45899f0e3fdc7af8357089e16221e7c3cf0ce605f40094a5f96262c3468f8b0a898717442a381a7098529767cc850894b32bfc56e8aab15ee039c5014a518ba2150c33980b32781290e059854294671cbc92e88851457142c06b4a2791aa1d0a2b1d02b0ac5288e3f88833111a193c33e8bb4943b0c3442a49dd93ba17aa427c725109e3fda506caa9158645a457049fb89aa3f6c4eec81101c228ba39fc87d10661ee43f888d510221cfc698499b945e186a4b9cb470d6e2ce44b98f4320ee35cc1888585037e051245dcae30b6e2b921f5c5b907d5183e6338cf1089e3bec5c58f5f002a079408d860f1175255e08d910e81572b8c57286b7015524de32386330b923672090c891126e20cc090876a92830974904427b9d1209ec43e47838d96198c1c144bb8e5e457c3c18785110a14341068faa82171ca4414810b0ba61f0c106909109764df44ab8fb884f316e42f384cf0bd2300c47b887d06ae27ec4a0899b17ba09e2007cbb50b72179c2679023001e27724fdc87b13f6001a075d2b301d527762dc89dc93d706b407a839a93bb17a45ee908c874b27741d2402b805a00a401591ff13e9180630089f493c331dc50449d789a2131c1ae861a93ab16e434094109363320c51b49ab82fa1b3433949a5966e2bac2f18ab893472ce457685e31575262e6918ac092ef17d43b743c59ca20f124b9d19f168d25be2e886c70c4d23ee58b8a19160637f41ab8cf113ba21f2427c1ff04c5135e3d088fa84c320cc3dc864f0716135c89441fd83fa0982306c60d109d258e2678bfa85cf220c173495b90fa4b1c5fa4957835a15e481a49278b4a156c42546e18e3635e427d86e0923b1b3400948fb878a212247bc5b91f2523d626a8bc30a5250cc2d2868e91e7237c5d78cf091bf1b0408e8d7291af0eb443e8cdf1bc209dc18e48cf859e0262465c879069e0d64a418aa29177235443e48b98d02) (q (ReplayFast.packedGroup 6 0x1d14a4182e1115d0ef61a080128633193c37189471262413c07743118b7e3d0c8cf8a91005e0c440a2400f8022003a02fc83303ca0a14839400f8a06003c192840300be10141ef83d9086645ec3e6889f1b2638741ff879513b907862dc827a801f140c02f800f15c62cd459e8b390f9a07845f8914915960a4c14ac033161907860078b3515c6017c59c8e650a062cf457187cd140a3734019904311422c3421082931c122b2c5d38b3f1866452418188af0c9e186c43b88790e3a28bc73488331a3200e66fc852f01721af432d400f980e140c02f81e1001e00e45088b61164a2d745b18b5b177e36e46c98033217245ec46086e300ce1d043c0864f0386244c4de89811296413c043845912062424a7283790a4e540c02683bd10fd021e46081c30116430418688490ede1dcc27d87db130900e6281800f03c2017c01c808684c3022c86084d6810f136c2818c2d1c562dbc5bb8b690a6623045c788bf0e364a7453881c30b0609841d28fb114fd003e281805f001e2d8c5b081e1164a364c5ae90b9142245ec3278947209e00cc58983190c162bfc6ab8f2129ca07942d18e69117e212442186c7010e1f2c4238295156d0c662818b6100be364c5ae90b914222d0c2db85ab1aae2bfa007c50300be00e402f81e100560c6426d850316de2ddc583872f069e003c2e8860f0d8e221458d83690a8e216451a43198a06017c01584db165a54345b793a1001e50cc4ad831900ca27ea1f8c5b71ca60f147a985aa801f140c60189d511ee16e45b78b77160e1cfc73482671e420d3c77d800f0f7221f43ca881083c3140c02f8af113ea2ba45798aed0f9a2b8426a8dcd0d0e1a2468f8a031f86228438f871d05c208ac327861b148e09dc48c892918ce078405c80b705722b946b98e4512060fc233ccd571142237c72985ab0f720b744cf889889b7410c33c802b09b519e643c88770e3e1c7402c87828ab7140c58340a5869e101a02fc0a5064a017c1ef83d9080212dc008850307521c6c20184330ab616f42dd867d17ea088444686a5045219e434386e28d4b1a242f7467d8a06100c2ad85bb1c9e1f643eb8e2d0d9519e62de86790bdd187620f88a088cb10847d743ff9c5a21f48218d9307fd029602f80a5166a2fc42328503107228145718b3d166e2c7c2bb8b3100662c3402790430c3a29ec7908af88c3b061c8fd8421054e1b1c2e888a3007a29a22fac0670c3626a441a85a9099213d428f457794e2013c82184fb057617042e18cab10f6136453d87b9147e17d4492890f0792013226cc6c1118606fc72e44658d2a2cfa1e3d02314e2410c4cb80330d6e47ec7a1861b14f626fc41a84a90c390d4e2e085c300ce186c4c6883509b2218215dca71009e410c43e902315220d3c1aa890114f6186411b8a53044e0f1c8a140a58d2a0292089c67f05760e22052c50300be20e4052846514222d845b18b5b00662c4c089860b06a62adc1c4863b0d8e2bfc2388f21002a23f40f7923f08921c442d8869711c64a6415382c7068e0bbc17d43538a062d8459280331626364c41c80e70f0e1b1c2e8830f06a6348c33d8673090b05dc153803c86a7140c0738b611422546420f861b11ba07c454d889f0cf615da187c68709a23802094c3c91b26233469190f510fa131c1a983550bae20d4371841f090a2282089cb2516b62d0c2818a1116c216dc7fa84fb2132044c55b89a700662c4c47e81ef061e30241f4812925310c3e5088ad10f222bfa089c5b7119a516427d8d93079243d408984c7106a045c30d90b3061d119641c805f014a1a9433e871b185a11940088e2c8cfb285459384d50cfa21dc38f871d1fb6270c82186ca8d4b140c41c8a21165a54345b4871b0cfb2fd411382210452256c43d8a9311ba018c487899f1476284c0cc85e30099156e38d895a89e720049a644db9c5a11968218d9328ea186c46e887d07ff0d5433c92c70e8d0296281805f10722bc44fa8ae915e6529457580a515c2135489487cb08ca04c431d83890d8e136c47e81ef07d20ffc38844db95ba0044098860b15863184a1183d509e2200456f862f0baa167c7ef44658a062bac57094a515e2308457484d522521f2c5fa82e313ea2aa40088add08ca09dc25e887b219a29ec34480e51c1912f65e1887d1af6232a232caa915c22baca528ac328460c6c47e8f5b1f4107de3a3912905c607da052c50315e227d457288bb1fea51e45488a7b0fb22fcc17088a080bf017c1ef83d9014a119425b8011080e0d3c25e86a5086d12f628184010c760f641928403097a16d42dc8d8d0d8e10643f086ac897b136c898887d0e3e1c742ad446580be0ff41ec80a50022101c1a784bd086e140c3cb83d908060d241ee8c0909e6119225ec503096e10041ef85b7064a100c89884bd0e3e1c7426d855b80b21b2a26dc7d91b1112f62818401064a0f7c2db84031786363444e867c80bf1a54281805f167a2cfc5718011166a2814052803320862c341498acb174e30cc4c383030c3612f4598863b00aa2be47908c4922761ee406d841311fa07bc2ba815127864baa25ec50315c62cf40088033161a0a4c0988b1f0a062cf45719043140a2b2c5d38c33130e0c0c001861b149e00bc679405f89b6004405281311072017c31d86a50ab600cc4688b1305ee12f2468c4db0022029402f86a50ab6) (ReplayFast.packedGroup 6 0x227c4508413083e10846328a8b0aae3e8455b81ef17ae231c9e1891c89971f2c16e42df9142227c8218c64805703a4078802b0a06003c07486910b9603c42ee8b6f143234dc56a8227208630cc16e87cb113e0d9c45742dd847e45d414786cd079d00ae00786910bba0b7401982df113e410c019802b11fa22841ff841318ca1c642a58c33158e205c14c807903da231c07993c307ca2b9a16fc00f0b961f2c39788170f8208fc8528ac70c0e392487342dd8a0600ac56c8cc3165a448426585a3157e176478c942d05be2a146c49083111a134c16e86e28b47140c47e869103de2f5c4638b070d661b3489d8efb0026104c9e18b1a85bf3c6416f814b1495132e2818b072276065462440e981d2132c5ae8b63001e168c5a182070a55168e28188fd16c2108c57f86b71142104c1f488ad156d132e07484cb198a2dc2295c6330f2e173c40b8c930c6a166c962803b024e18aa265c4cb01e203a4281904323f600cc007802b0a562c5c3978b0304ce3c842c085c90c8e18cc2d1889f0cf61a0c32788330d7622fc40091f90bfd168e3e587d722ea193c009803b1066189c31586bb0a16525409345818eca155628b8b468a57003c3cb834911fa108c44f88a10d06104c32786710a56191c31985550d661aec35e862b106633d417e80128aab0d243cb88bf1186200422492430b36029c70d826b055d14ae47e87650a2e2c3c3978817053219f228bc5bf0d6e467c63f8a9113a20512265c50301d22c1c265800e89d3026400944cb8a062dbc1be8f5d0a062dbc3cb8765165a19c41888b4b1a36173c8d485fe86fb140c1a4879711fa490c43a88011042216c5c58b1a81d303c400780e916c6132c2818ad116ba2d8450887650066227c58986830d0a2284209841f164a1d04327896d128e413c1888b43040e191c2748ab700961bc41be90d089d323f40f793c30a2d132e007850316c21cbc3e58b5d102e00cc589829922ea2d743b2926d11fa2c941888b430c66191c01d9227002503a628180f1001e17740748b77144a2b6c11391fb208630cc3a086e312da26242659149113e1d2473190d110f219ec262804b1bf211d623a8ac08997140c5bb8adb0e5e2dc440b87cb0f8214ac6199043144a47ec3a0896d044e17748688b2f000730cc82191fb0f02250c3718033044e448402585d7000637e41bf899904cb227450340e981e2003c07482650eca177444f867b00662284209800d158e2b5440b876511fa2b241888207159a18cc32386cf0616189c315870d0a164fdc2d884e8861723f4a44803a801b227c34291b30d06410c37189890e8225b44ac861b0c9e089c8a4800d060621dc5178f21189220cc05c86bb1c7a22fa132c50301d203c456c8cc314fa1d2443c871f0e3a13146fc90830996140c06d8ad906160992265c50309a62cb2185c00f05a6140c3b2926d0c122cb41888d1a84cb140c0ca8a210e82186c4b28979106a109405c89b907ea230418582b881d31f2c0788765001e177401582650fb21f5c01991fb01d21cbc327838715aa2b1456388171e4245d42ea808f146e20cc13784490aea004c3b28ac906222b34329803b03ce049c0ec43878fb247ec3eb874112da0cd4371898912b2193c113800d050e44ec7908251113a20cc4cc86bb0b010996281802b1986140c5838c49227606541728f2104ce2b645b787cb0eca292c59685590aaa0c4451b8fa11696205c89b8abf0c8e157a006c22706060cd41438265001a000c38f8f190c790d9e0cb8199070d03c62818765001e177457889f515d22bcc56e80f104ee0d9c02f8dcd0f9a0dbc450405f9b9a1f3445081991cd21a0c2658dcd0d06355c3e682e105ba1d14422887710f21c74678805f0fe2257c46a8c1d0a5e37841d683b1117a3d021b3c0f115e6168c1b341718d9a05c21b3caed0f2e0d2456e83670a062bc44508413113e2bb457489f50eca003c2ee88fd07fe1c6443c8cf11906205c4378a370d3e01e42248ebc8b472bb4078879704ee2b745798ae90692168c28189f515e21d9444f86830d0a23f445084cb05a635b456f88170cfb21bc43980790b5e02ae0f680aa8997193c523895506ae113c7fb8c830996098a2d1c0f108471e5c3e58817248503c656e8ae9001e1774078850315e2373456187cd114227d457984db06df355c0cc87cd07fe21e438f8cf100be24fc4ae897512f61a2c03282b90846113c0408f5e81e303c456e8af306ce140c5788ae91142104c44f867b15da27d43b2800f0bba23f41ff871910f233c46418817146e11242278adf047e0a6474588b5054e0dbc00981ed27850d9e5768add0eca1f2c40b823f15be3924126c44f19e226c2078c50315da2ba45618add15e627d45788765001e1774078889f114219ec341868515c20c4457286330b460b4c1708d6d1b420b74126874915be093c78c8367098a205c3298aa901ee18222d1c5a3148d03c62818ae915862b745798af1001e1f643eb80f11146140c57688170f9627d457887650bba2b841888ae50c8e19f420e8191032a2b7c378855f155119f64ef85a386320f52078c50315da205c3e58ac315ba27d457887650bba227434286e315c224c41888ae50c8e0c6455480f107aa157c7e0431980960c6226dcdcd0f9a22840cc8e6901221a0c523840385c20cc43a4884b051a147475543ff8332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265c38d804f11fa20e401985dd044e35d43e583c7040e2c3c18d8b212242000c348803c8007089c82191fb0c36193c68c89690a5e000c86843c79aea1f2c47e8839185a00cc19a85cb0d220c6c1e3803d935600f4869867310da1b241de43c78e360e1e2bb8b0a866b1c6c2df887d06aa0f1a16fc839208600cc2ee8ad3162a089c6198303001a172c34889ab21a62c9c890898705be193c37187cb12d224c42eb85d50b3e0cd46fc80b51e3203b2006c38700190cce2818023244a2bac1998adf08ea12b457245318d221fda256c00f0c66008c57594a511fa0c6c630942309e220046729299061615f223acac313ea2b8420bc79115b90f865308f4286672bcc0118aeb060b2b0c9ec8adc85db345403c417990f60d7c54889010f6620cc768899d112214c4258402b8a06008c5b4871b16ee2b645788a7d14e2013c0158b6f0e4a38ac6138d97117e070c53f402b8a062bc456c8b691986307c2ac88390056288449c80f1869e2c1a015c503144200ac7c68a4a80473824011402b882e3c02011c5030eca003c078802b02f22ddc5b187cd1b9a00cc85c88a108420bb42a985571866520c839884b0e9221e4182802306662c244b383ad152a24d40df845c85db140c5bb90b9144a373433d87cd0eca186c1768b09069e11d41f0884488eb1d044e9864b149a3a8c40a42ed944a089c6c49149098a21e45178df9285a11d20bcc5d91422003c0bc8691095a09dc17685cb005603c42ee803321722c4c4d582af0f96227c450842115162bfc89f88430abe212a2ecc50302f21cbc256827705da00ac41c80f1001e17743e68dcd053642e445083ff08423194545854b0aae41cc42587491002202c4048337043234344b385470a8a1ee451781b11e4202d48ac91608abf202c404833719e21a32256c50305da003c0bc85cb005620e407885dd0d221cbc2568547065a150c01286cd051e004c3e087c929d20b3474044ad8a061cbc85c88390ff6157c5088b1313560da414782af0f96227c4508c650a9612b22afc5030e5e42e441c87fb0f9a37348d988a118ca152c2a98c3310862b1c40082dd06d212b668687ff0a8a119c91c44038a063d4c5108b07069e33c489d8c4910660654327893921790bb6015817901e2003c176837d095a459c20144ad8a061a442e58b4b1a361b1c3f744038a0609dc3488b611442172c3b28b07069e355c678860f011a20cc3dc8b1b12b2243c16e87cb095a2a5408c811b009a23543a282211a9222421bec50316590bb6281800f02f21a440158b61107228842e580f10bba2b64661937913560abc3e58a7d1b12420c176887710f2346c3208df918fe2afc596819501ba134c201899a85db140c56c8b61001e29f46c48879098a1d746fc4179805603c40078179006647ec85c84cb06fa0bb45088b130c9e157c5a18207001e18cc4b4827710720e8c19b8aff10021656244884885db0df413b802b107205e426580f1217247ec0198e69001e17743e680a723660bb4327820712d20cdc422880103ca3c840078afb0c660e8c57a437d82f200ac078800f06fa00ac0bc84cb01e242e48fd8e691422186c57f913f1aae33c43dc455f8b7e1adc4e885d889971f4c341889e86fb42e48fd8e690bba1f346e680a723661a0c327861b12d200e419b884503ca3c8456240399a3246cc11391490606448443b8879145e00e43dc42ed8d6e426c17641798a0600ac41c8b2d02f22d8473480f1001e0df45a582071a36191c5838423163610fc1d1882d0ef200ec2be43a38a06003c39791f9099653a451981730fc24b841d180788997191c39791750abe1f0c01d8937058e3c0a21fc5cf0c6a0da401d80130c56049c167931e8847113c51688c286fb140c51086b71e86426c6a182ec82f3140c5968b61005620e473480f1001e0c743fd8cc326f24484281872f14420bb45a582071a36191c2e78de508ce0da4583913b0826102c2048e8b02f20b3496242ed8b7e1adc8cf8f4320461b5c4e8910f03ca1ec453f40e9933221f2053d0b923f639a43e68dcd23661a0c3a0864f0dc625b44d089890b4e398c839884b044e10fa015c503005628945b18b7116ee03a4078800f0bba1a440199043163a029c66287cb15b6221c45042af83aa4b22053c81703aa167c8ba85d5123a1ef2015c0e901e200ac0538b5d001e172c2958503001e1a445b0842311fa44fc57f83490f2e28442ee8b4311424574209841f1626452c44f8ab71b8a319408c84490a960ec445a8499049e19840f68a17055d029e01580e901e2029c1be800f0d22172c2ee8b03069e320c7908503208628640198b170996227c4508c650a96104c3b283ff146e1c6416e844929d21ffc45a8e8b0b2a0bb4147817f0b47151c3e440a786fa003c2e584230a561a441a487970b961d942ee889f006646cc82188a108260ffc632887710f2155c3a48219055e093c13580a70b46099c4e891610d660f3a053cafb075a205c22480a68b4746cc5488c7f146e20cc53f94af144d0df6281800f0b962dbc583837d0f96099c790852b0a062cb4583834f0f2e288413b87651696168c1278a85055e098c10c895512b244841c18891011a1afc80845a38a062c1c3828895075900ae00780e901e200ac2d18b5c8bb32a4463f94e48b47140c5688b611422172c2ee869111fa2c940198b130996) (ReplayFast.packedGroup 6 0x1826281888e8beb140c79f45e18a061e1a2ecc5032a19171e28193a08b3b140ca2d44478a06111a2bbc5032499159628193be8abf140c382452d8a063fa2269c50328fd0cfe281833e8907140c24144c98a0644da258c50326f512b62818d0c879f140c51043878a062afa1b8c50316790cd62818b6e8667140c5b442bb8a062d2a0aac50316c103a62e482bb090a119c36c80e881731f6441b40038a06055401a800316c22ba40118b5b01722d740198b1308c63fc45a18a1115fe44fc7448a6f164905560018ae9004602e4007850316b62d745b18bbf16c222fc3598c27089200cc58981551686343c113c5cb017d05562818b5b16ba2d8c5df8c2716c222fc0e186b3089200cc58990b90b9218cc05f84cb23f639a4a72830d1a7a1dca05fc691017e0f3c2a3853f059a089a05cc695017102fe2e586910a8502e6001833301722d0c5b1802316b601b459240b98a060ccc0018b6116c6008c5ad8ae91422003c01991fb16263f1c59283350d7a2bfc89f84711d1220cc3f8894f06ce171c43e90b329ca1a0c0aa889f017202fc1c1876924f217821b3c52506f222f41d6433591fa2c941a98b5b117e230c400844915fe073c195834106920d1c01d8ad124da2f5c12c8855156d073e47e81ce8667000c574800f0a061a445b0803316260c0e2e584850576159401242df8d2223f431980c30d8e1c443868bd703da16bc663851113ce182215dc1c7090a4a64757840b058e0da403c85470d3a0092110c34f0e361b8c3a0899912ca08844a0425f8c96097c62c41c78d321f8c41840f1890a102c87784670dba03a62a28508814f18446554003980e000a006c50301e1000e2818023001e177400180a7038e489461680e9057600345b842bb8e36410c3e68dcd1ab632144509483044206643df8c64801b140c07485dd006632cc16f85cb0d2200343638a750a860b3422f85470a7e089e1b49356801b140c616871b28b60034492887b05750036809899720860032074c5030bba30b40198cb3208609dc5b28b6b0f9a3734450819901d222bc1ff8a8b0a961c64839884b10020cdc68689670a8e151451784671e4602d2074c50316ca37343e688a103322dac8218c2d04ee132c3a0864f12da0cdc42280e903c9071e05380030046003c47e83490606071c57983330b961a445978227169a00cc58e8d791356121440083668667071c57983030006029c0078a250e3600cc58e822915820cd45a682070c662cbc6a583710b3a0cca1b8cac11cda0d3c58443338e3620e43718333204621f41aa85d70bea132427a852d09610cce43d8332866b1c6c13b85bf10fa408c6068617069e48dc11b41c78606000c1a488fd1072029c011800f185a0cd42e58691044e071c01983710e360e1c58741c78e36013c538899710722b8457284fb195613643dc899f0b52147c2648add038e050a19ac71b0a32013c1a488fd08ea12b48fd833514f606c435e8f2121a6230c2248afb15ea0d4c0e7d34d11da16c416681ce895b11d438d804f15c22b7c036822915ca081c55484d3095a29ea28cc7d911420b843a244d38c661a144518413032a06441859037027112b635e88c308ae2b7223ac3bd078f107491743bd9ada1c6c027899714f623248a8430380060d2447e80a70046003c575803306062c542e5869106e326ac24290d306cf19cc01286f90d9214fc8434303814e008c5b58aeb0006003c0198b1504522ae48fd9043142a20e45938311168a081c319830306ce227c34187810c36252c517904f10fe2c021b3c7d70e7a186ca168a2e860728546a583030dc50d4e31982a70d4e07b4215830b10c50c0e50a830310fa0cce4cc82211b590c0e1a78b00845323f41f486db2531089e2e486910d8e290c061c63312dd029e281802315e2000c007850316d22ddc1138633014e2dbc7158cb1146222fa053c5030c662cb4298850310722da438d804f14e2030c5f9874722421564181850314421ecc3f889c90bae029a061c50310722da438d8a2104420c0c3c487f10452250c4cc806309a6520c43e8f3d0186153c3a143038a063c8458342298a0608a41108b690e3628843d987f1139226643ee887d17fa175a113c50316d21c6c5bb8a7114422d2c1138b6f1c5632c461388bf03861832113c50316962da438d804f14e209dc41c8a9d1b1e2cb45c784d90f661fc40b489c9183a00ac72581fd04422a143a38559014f4a343ee402b9e3e22f45144003866600ac011800f00062dac56d8227190a2dc46ba87cb183e30cc0198b1d208630b405391fb0c9e25a48688b2f0a323be2053c5cb0d2226ac01cc31b0079000e281800f0bba008c0158333185a000c01c901315aa089c60f84c5006632cc053945b040e18cc16f86910d8e29d49428543059a117c29f935685bf140c8218c2d23f632bc074cf2129f5029e11389972026410c61685dd130e003201cd04316ca2b4c3e68dcd044e30cc1b388af0c3639a401c80a68007008c001800e801b1c6c2bb83530575000e8218c2d0bba23f4001800d0e36013c4cb82df063600f43e582a7113e2fcc4508187115e08841b880e90dc50b7e31990430362079c3698a7b0e2247ec348403d91fa434c435886d0b5e0ef2006c0030c6620e461685dd15a6089c181800d0a61000e41c8c2d05be1c6c0018acd0aee2b22001cc2d05be)) (q (ReplayFast.packedGroup 6 0xc163ce871e85431a9c65f926d11fa1ca48698ffb0b5e5024009412b88b604ac15092b4825704ac33d845b082e2bcc5758adf113e1f2c47e90d30c3e0c1220bc12b082e00ba24ac6a717cd105e01988fd0cf6116c41c8b1502d61a8c353926d114632fc1a3841305be1ca415b870106030f9424e42df91fa07bc8a58499158e11247248300825700bc09582df15e62bac1b2cae100da2b9216fc2df06ca0fa619982bb00da0df21b2c03302b72c54587806d161504ae017845b0e7220e447e815b13ea0e1456f8ae102562b8c07d8cd913ee0bae20d841d1535056e0ad82df85be4ad20adc45b02b60a861998e590e3e1e7420b415b805e20e40ad803302d727f437e8b0c82b723f422d812b8b9218cc2ff8dd5193a13942a480130e521f7ca10402f88b600bc27482eb02d6056c15081e70d9a11840be856303b204ac1b442a191fa1e3c41082a103da0d920adc8fd05d61e3c39381ef0542056c34987a511c5056e0be86cd0916148c42d815a854323f43c7882105420d9665f886b10da16c487f42a191fa1a5c21588c71155081647e82a125320fa20b5c8fd05d6283c2e58691040a05ac94c89ab08ce2084009836506820c861f2849485d71e3c39385d119d617343ad832113561a5c40b87df05d50c863c787270f460c822e6c78f0b9a1c9c67585d10d8e4724009817d1356142434b88e326fa32fca6c45cd8ba21a44319938d0bfd16a656f8e4915ba113c64186e689d300bc1f9c20308b5081634885cb11fa1e3c0f78bd7010a173465688c70d9a3e7c287820522f10b6679082670029080e3c785130fbe2314101402f805e116c14ac7290fbe12141d0846709d236dc869875f1356084e34981b9952e238a017c02f01ef084c95a402f8a6e03dc316845b03720e14199837106fa0aec2e38e590cc243647d88d87005e1b0472c83cf1d8a1c944198b9f1f1a193a0dcc839052a27d45718aeb15be2b9445d8ae128f23b146af84fb1fea2a446c5878910661ecc2d59099128626a420d81b90b52228428f82d9098e1f9c1f9429580660a546669343162a2c3c37c8af48c5b03dc22d86f515d62b7c31683048deb116c07b86f50666396420b87258fbe23f43ce91f710021c2626488c08deb116c3ef88fd0e7220e437a879d052a00cc6c98ccd162a2c2c56387090cf6238c451889f05a60d1c2098a9b056e1264466844910f60c02384c79d0fbe1ca42e886c7099a150c339937d0ec229143e1881d10ae4f4237ac7df0e52376483846d98d8e294207bc6d901ee14de356807f00660f620b8c6cd21a503de22d86d901ee4ad41998e5902e2105e5cf93d90ab50b7e0198b1c81ef0b7c22d87250a6e03dc4fa8aeb15ca2b8420b8ac281ef00cc07b8b1c8a6f23f434885cb135605ac00983410156119c65f8d41195a0f9424d849505224a6438486f509ca15cc29d87bc82d71a442e585af0d923adc2a18cbf0a6e165a07bc8fd0d22172c41c86d90fbe13340b5864117ae173430186cd279203da0b5c033162a2c2c5878ac7155a3fd427d84d9009605aa392c45b02e31e7415086910b961ca438f81710e011c7e3ef803c8e0b144c5228f9c8dfb19fc2dc8d2307110a5614a83708df32a446c9847122a642cc5e746e58cfe2e741c444e9890a36dc3e187c105d6167c1668545085613a2139c4850a12151c2a2836904e518b63ef87290f3a3ccc83842458fbe1ca445f88c3292a11244008299011e09143098f1706d210ac205461d8f3a1f7c30e872b06d118763ce87df13ca214407e445b8d2a003a1ddc2990df90e8e93681ef0db64a6403c863f263a34aa074c09f103623b2007c00301d20ff435583d9064a01fc219800f0746101424187cd0c3a116c24388a10842101c1dd86830c9e467c72d81e4890f1cbc2e5869113561334316801288b7000c03f832507b21aac07483a3090e10121d1c00308b60e8c3b288390a2e0ff236cc6910605189e019807e88b7000c1d483fd07461adc22d45cf91fa49b41a384291729116e00183fd0b7e116a298c3a907fa11ce2df86b708b7349c20043a3800601fc1ec800f0d220c0c22d40e9801e000c35583d9064a01fc21984730c3a03a424186470a62119c1d184371142104c745889f044218cc34186850c36452451780b5063a173a1d1c00f0c8e18cc2e48561087e00ec3138779074514c620283d900fe121ea0286ac844318cc29840e988e6003c31985c900060f6447e80e90db21ab41a982210c8e14ac3978817090d088619286d900fe18741d48407113e01fc21986830d0a088236cd15d00fd11ce00786330b92000c1ec832500fe1f2c3e6840511fa03a423986470a561cbc40b80330d5a121e8ba86cf011e0a6401d88ed019649b4243871088e7003c001807f064a1f3420280e90fae1f641ec86d908e6101c1f383a9064a01fc21991fb044311c41a7871b044111ce239807e8db30c941d4871b00fe1f5c3ec84330d0a00cc203834f08e20886110887c81d323f431985c90d221b1c07487110ce639fc31546a59cb61ee2316c2cd0c5a151c372456184d620b422f82cd22c5032e39780cb0f1a158432992c508ce0262281c50311cd0eee28183ba8c93140c324414d8a06053234fc503196506ae28181aa8d17140ca74467d8a06346a330c5031b1d18f62818e2a8c23140c8fc460d8a061eb206cc50301b1) (ReplayFast.packedGroup 6 0x214014830516e200d44758717168e16fc91a43058052021455d8aed00662d941828b471fea0c2c03783e1101e467a185c029162e2d942e5869113562ca426c84cd08ce004c05f82fd0d66518c53f88c2860b00a40428abb15da00cc50c8b6516060d3c2388f21165239b411483011f8e3a243c487f11066250c4a5864f036a1a0c43f889f06ce059c2a78656860318cc177c6910db102160148aed00662c5c50c813103de0f740428b71006a23ac2318389092e126c59c8429067a1b548ee408580522bb40198b170006286404282930dfa0bae1ee81ef08861fac88088e3085603ca042c13100522bb40198b17000609dc5b28b29160637b42388f21010a2d1c7fa933902d102160148aed16063c8423886410bba0f740f7813104ee0bac2e48fc705460a4404687892966254c499844901090bb6360845311850bae2e886c703de1a4415189ab0e1e150c31c858b00250a863a086e312a60a82171c7410dc6193c4a98245054308b4a16888c848b097474883b1022a2a0a114c41f11420b8c629421b8a362122102c033162d076633f8bb503c1073e6228de682571dfc2f38a07094a14ba055c64f149a1652042c02916060d3c00880030e7202ec1d6873b1892097420f822c805f00a45758add15da3e1c56f402980221a54017808501560fac01492b515e62cfc33f812b131500a6055808500521d940178839039e04ae095802908b6081438241cf8a2e0fac15d8ae515662f4c59840c79e860aea055c02908b6283c04288fd018e079c055812b114e118417541b395ea00cc56e416b997e0bb2095c45b040600a207bc983233e2e2c58740ab8156080a063c45b00521e3c38f40b3a56a13242b240858052116c04283f3114e1c12042c08511fa1e3c0638727002640843358d01239212cc7b8408591fa1e3c0638727141e1724059882100262ecc3c2834123920c5c04283e5088d02ce31985c911fa1e3c39381e70da61c44315926d092a074c17740a59b0e1002014c02f005202941fe86ab08e60ea2055c2290366015405540a580520f6403f80b3005e116c07b83df014a30041dc40a587be16e4052887d0e321f7c4e6836b08c2076207bc45b0166081c31985c901ed00a6059802f08b600a45b58a2515e604ac5a6816b114e2b6c0e78b2e82d72d342df8a25256a2dac5978c051a4e1ae40b58b3f0cfe33041028adb039f1e44584416b96d62d3459784fb107206cc30e8ac115b6052610d804b04ae42d43b9412b80522bcc95a80b3005e04ac230820703b22cfc6008ac0825700a422d802f01662cbc57992b511fa04ac59f867f0b72348c56081ef040a0dac4ea88cd176a179c5848adb2786131c1a7841300620dfa095c305054204aa014c0b3005e00a45758365070a27d41f38ae10292118410381d9039d05261c28ae113ea0f9c0a4816b039f2b8c55485b913ee336407d814b9af6277a014c0b3005e20e40a583e90052073c185824500da28043728b1e848b282437e8b30839f116c45380550156118445381e711fa1f7c12285cf060234a2055c1e711fa1b6c3d283a2805300bc0a583e9016620e4055830b039e04c4014430b942a2cdc3728b4480530fa4014883905ee2be43008b31163e1e4456540ab8166116c30e845b0e521f7c869824501560a643e086b324da14e42cb41b391fa190411481ef0db6015494c83a327861fd41a385990025052e059802f08b61ce40d981b1114e1184369820703b2052c1c383cf06fa2e7c1b880e70b72348c87a8681098e1e2c18588468297116c45381e711fa1ce441c91fb20161bf40a583011ad1052e58f8acb1562228c44f841f02962a6a180c46103ce23f42d882eba53222ca0ecc6d303ce23f431d8125247e1c440ec85b103421922103c6d303ce23f431986ef0e22451468341b3816600bc22d873905d60f3c1be820706e216e44ea8301070e039c87a84c7060a2e7c423804b0f161d5c0d9830b83ba105c2eb894886030dac04f80aa840f182c103867d01ef0a4407b42eb816600bc0a4816b039e2ae46008b36839f402c22d802911fa20e405587df01d21bf41958b1f15962be49d588db156102ae86988fd0026119c1a080ab197e073a0b5c8fd0c7607bc1b58341278631b420988a521ad00a641c82930cfe16e42f4802911f1052630588fd08b6081c3198291060a04ac353926d197e0d1c0a483010e064d3440088c108920c820a4c8fd03de45bc9e18499002600ec73e412b8c16081c319829111fa3274a8a801308ce0d040a4832081ef18cc47e87290fbe0c2c38f82a121a62734386886911d902ce29b80f7025600bc22d8739107202cc4fa838515be05ac571867f15c203ec44f82eb11450b7e33f8d5f1e863fd433488a282d72bac0f388fd08b62b840368ae50da618cc377871115ba1a9c39493d90e022b0a059c12b03ce23f40d8809d005e116c39c816b06a20b7c01983cf06660dc42dc837d00da472c15d87190e461b4c4ea87df082e0e1c31d81250e2218bc28180b3026e144220bc0e721ea36641c084d105c2193c3a0894712a60774423822c85bf079c47e803306660df403682bb0cfa1b4c37787110ab61a9c16f87290e010b7e9ec8b9e82d720e472c816b1cb22c540f388fd013a116c0ad86d30b9218cc388867b0d4e49b44518cbf068e104c16f8cf511ca18ba095c12b0a6d))) (q (q (ReplayFast.packedGroup 6 0x301c1134257980e2d320b0c833065e135a044c5bf01121ae40b09064844f2a0c35c8e29165d07668fd84cb2172200c6138d0f1cd222fc0e18a090c9e186c3a086e312fa20cc49e8d1912a6355c66b825b061a095c4cc876f045a21e4390837f070614bc1324087800202a401783e7006a021c0ec8adb169a289458494f7069e29cc08e855d275107660438001015200bc1f380030e72200c61388bf08921acc0ec834f182e089c1548a73061e2cc20ecc80307ce1ce40ec82a904c20b8e6548a0884c3200c45f81c304c2364c4928b3110f20d547fa8ea112ed098640188bf038642e402b80850c9e2cc43e98ff519ae29fa02bc803117e070c4be805708b20c34a1f8260855342e456589f1159a364c8bd8ea10435021e01a8001217202a401780030e7209dc0438b4d144a2c246f682a9167e45ec8a9872104350aa601a8b09169a0f9c2e586911a8232b45978da31582518c38581c30ab9086e3a086e312a6175c77387230d9608b41c1408784ee42e44018c27010e0d3c2388ded182e02ac3e9917b113e2a2c4214087900622fc0e1827721720f9c39c81d905262784042896912fa26dc02b833708b21afc043947909ad076640188bf0d66112411340a9800202a40ec8b01005e0c845b5820b869e132c73489252172355c7908f7883b300bc19080a90c160f9c00084cb217247ec0ec820b15b653dc5128b0904b2193c1a783ad12fa26440df845d0aba022c7598bcb0ee6086c24f420ba3f642e426588031cd222fc35e820b069e11c460b8a9e841727e4562864f12fa095a0ecd1fb2172132c19080030e7200a413b820b144a2c24371834f1d120b8c56082a903b22cfa154c63b0b920a4415442e3869e0b8a190c4631fe10aa631985c90bba09dc39c813103de09142a88449144a2c243a08781069e254c49983ad017609741168c48841709dc8fd90b909960f9c39c8803184e39a445f86b30d7a082c4fc8a7f0552193c66b80b104c207bc31d89b70f961684043870f08de49b4149420ba172082a154c9f9155629fc12d830d05421c843b742458c6617240f783dd29660a8a054c60b005e000c0008029006a17443638245142a2c045b582a915a632546ab8ded1e4200542248729017e2cdc8bd80851ef20794244857510861f2ca26853f0a8e0da494c84090152102a18bc4290ad23a2c3de42a9848a2c041a7803516d62854305800104ee0aa418089a5166e108420f82d908ae1154185d17b010a079405542a9805e0bac00142458d8e1744017803507ce000485c82450552289456d8b0929ee09641a793a91bda043c0df84490aba02fc6cb90a90ee62cfc39084f122f60214317861b128e18ec41a81b510fe2b02154c60b07ce200c61388bf08920c3c154830a861f309c40188bf038642e48bd8d93022a0d3c22a8c171256273c182430b83864eac57c89c708aa24aa154c6c70ba202fa122c001217200bc01a80030e7209dc1548a2516120d3c6f682eb06022b0459f8ef122f602143a082451d810aa613b90b90c160f9c4018c27117e0bac180829322f6364c08a820b869e305c182411593f2015c042d0b922f6364c3274057838625f44db82a908b100be02b8c07005e2bca02bc001022a015c0198ccd162a2b1c5878e4915ea01ae12c93a914e601ac54a4057822a000402b80851c9200cc7448ccd161e2bd45378b0a80af09dc08a8001010a392401a80570616249401990b9199a2c747fa8cf1060a200c6ab820b0f410c2e01990b9199a2c3c58e91671006309c45f86c114fe4304186876f0ee621e427d892509ad04560008115006642e46668b15158e0c2c8fd84cb0c9e392457a8259275205ec54a8b1d037e3f1c6ab883284af200c61388bf0d7a1164058825704c22f2c28d8772861700cc58a8ac70c1600d458e8803184e22fc0e18af504b2355c6374115800209dc08a80851c92132c49280332172333457a830502f62c72182c8031aae02aa08ac2770c16000404280579c9200d40148925006642e46668af5163a355c1898f21100624ac02b80aa810b00cc58a400180522d94576800115aa021455d8115168e27cc58142059356133400941158052021455d8b6515da000415e8ad51432045459c80e70dfa1e2c01a8b7116060d3c12c90cd08e22a544e38833022223c44ff41158c1600a40428abb16ca2bb400082bd15aa28641808b03069e096464a8e89152a043c08a811118862dc47e3847113fe1fc4129887713262154a3b408580522d945768001057a081450c8085168e0c1459c933f0dfa00d45b886f916050c160148b4716ca2bb415e800315aa28640e68c050b7e2c0c1a793a910fa1b5c61541cd8b961a446a08cac810b04c40148b6515da000415e8ad50006081450c860b0c762c0c1a78259192a4ea46f68a950892043c0df808516721bf401a86c716e218bc23889c709e21e2441987711276193c43b90970d0e17a2042c63b0b920a8c148805180e61fac0e64001802209dc0148aed16ca00cc58b8085060a0a4c0148aed14321bf401a8b711b262aec001873916060d3c2388f2104520004187830b153d00067788f2108e20d3c6c980e700a232ec4068583000221dc2de85bb0eea097445b822c8003364c0738d230bd621f434380010b0d0c2e406804f1d2221dc3908a39054101463c487f11296244c0da8050860b) (ReplayFast.packedGroup 6 0x2bd472489fd124a33c4035419186760f743c9826b0d41060631d81310002008c30585d112de0604285850d1fbe0fb40df819115e62b0c56e83d51a822b7a0c8c001032200cc0a58b1c832300a400080230c7625bc28581811fbe174428683ed037e33240f7819105fa043c0c787fb039e052c7908a9516162b1c9cf808503ca20cc45f8489219209f442441cf8ba2350457a41bf87ba1e4c19e823483231b1c31d8691104e1504387418f800200a45768b0316e2063c0c88abb18022ce431985c9006628cc58b419180522c0c5b8818f0002008c09881911a6e06fc068c63b03de191c2e482a30522015423383ed00e60afc04d840d003a060c0689270832318ec09880291606063c576800100460f741788191037f0bdc59c41918c7607bc2e482a300660fb431c8b16831f00a4576834f14320004011860b0ba21b1c0198b29162e052c55d80af1672268c16c80e71b26107c22a84571de206443c0864f129620cc090904f050a2b5409c8793021e18c4278818e83231a1c557418f84321ce428f84c5094a13443b182a10f9607e444f85df025105ee3c986b10b364e044d680992589052e36385d10c761f82097c5b913ee052c66c412da052230a090c0e71396211a070c947209e22fc4618139037e0792057c6c700521a4449b90e280e317443938637084639646a093c50fc2073c32f8da680d739a42658a9e805742e4185400384b229cc43e88050f4e0ec2000c001066601ac0018b9f01c200ac190855b04b2157a015c00100062e7c0148333070a01ac1c383cf0c7a4ad445f88c10386156c1e4834f04b2128c4e38a95001b04444ff40038052000419a8333070a01ac1c383c901c20f9c00182bb005600d42df8617001a156c2b2887d0aba04643b48e7080570004035838700060aec0148333070a0f241e7863d256a036445f81c30ab604641338e911ce21da4057400381c209dc014800106660e14035838707920f3c30583210c7a4ad445f88c10386156c1a782671d22000c1808fc71d1220cc3dc8891128a21fc6388191209d000e2ad88c1070a0e1c1e488bf0386000c39c8029066a0f3c1b886091c6201c4170892b045a0a144a8896b005503860008333070a01ac1c38e5906a2038401a817b057616fc43e855b0abe046470240e1800200a4054c63d0e124ad2035c02900020cd41998385079e038415e8b9f01520f9c0908321001a156c03582ba824300a4000838501c20af45cf8333079e18f495a88bf0d66048415d8a730ab5048631d855b04b23ae454a40e18052000419a8333070a0f3c05480e1006a0c84006855b025e0aea070c12d015200a4000863d256a038415d88bf0d6e0baa070c001256a00a431e812d015204c419a8333070a0f3c30580110ab6309c45f834f0892070c22a8e9102c20dc41758e891cd227540908a2301c234c4170838082c318ec2e48291048904b60088002815300a4000833506660e141e78e5906a202a415d812d256a00d42ad812f86fa3a24537412d800200a419a8333023f132461340a983de00a40008335066618ec2ad8f87256a23ac36887a924ed000600880008117246c32a8165106900be26c8ec5031d00aea208337109100060008029005627d46038aeb15e63fb461388bf038600bc2658e6915ba11c474888330fe226644af80870016193c6cb86850e42228c297818b0cb1002e23887b9133e259c419895f0fe23a444cc84cb060a0cdc34288491146169c0c583790cb2002c29740878faa04bc422402f80562bac0008c0715e6309c0148fed117e070c4fa802f010e1afc7508add08e23a4441987f11122001c2e1811b0113179443e4087984e22fc0e1808715862b742388c86810f309c22488bf0d662b942e880bf15c645ec0e189f5000609dc1758aa915ba11c44958285009e510443b8d7b015500ae01783e70006000401480a9010e2d1401585bf01122dac4758b01069e047c5698c9510fa132c492871903b2082c04586b51ef20c541978287108a0ecc6a9408b942a082c3c0897f12861b8c569834f0b7e0584045845d16fe0eb408d825102ce04b432d4161942a193c569834f1ef2058418a832f1a9e086e84d8287023600c2105c6b9023a3cba0ecc8011531047e043802f01122dac580846311d600ac054800104ee0d3c5a285bf142a132c43e89252172193c05d841318622ae4a228119145218646a78902817744ec18388a08113021c000802b04162c02015c0a9010e2d140178003000200a461c8b01069e24940158ad3192a355c8b38e5b1ef2357c59b85cb113500ae0008003010e2c041a78925187202a45a2802f005622fc36086bf1aae022485c8f7881131f4c3f68b2680570d3c61c8b45101620241758ab9005642e47368e5b178a13c47bc84491abe022459b8369016f151c7ab408990023c8c08f87290ebe39bc10282c711c5021e054802f07ce000c39c80012172021c26591fb03b2332430d86e3044e346412b85bf1d42175c13d887d011202dc05d8907180e260a05dc00919921b8c2eb878112661d044a9864f12fa2b14116821b0542046c05d8c48816f002466486e30bae1e04499874112a6193c4be83e70e7209dc116821b05420e0c05b8d8b01762bda12bc3e703b2095a05dc0bb1a9e1172113c087005e02a400080030e720f9c0ec825723f6132c85c864f0002)) (q (ReplayFast.packedGroup 6 0xd3c6f68b2f02c213b459f8115119a02146148833136e353c75982550d8a086a0b0c033090e2c7208ac02b169a13b40148b71000215d48c48c5d08ce043c3e582af0d9a0a0a05fc1ef00360004011802b00521fec08a90b9199205f41a78f211aae37b405f816100524dd49cf93430b5502fe014817d1bda355c7908cc9217201543fd81ef0002008c39386410b961a4430185ff195a036c08084c509ca312403c8219036626ac16180bf240906ce0149375158e2c2c8b388330c9e1f4c2d28d39109505f60148cc921721fec00080230e4e2bec57b8af5158a121c23c8af9119a2a440428d9303ca186c46082ff08921f2c1d082af088205f403b8c5e82c305848b38833124a193c2a587d32532227c33d8553108620040c7c23f01e644020b0cd571e420004011872716620054042844903ca122441988bf108615d435987cb08824f2c03b8547062d045600d8001004600ac0148d371606073403540bfa2b21b248b6406b869e00a45a38a19267e2ce4232915311be42cc6418bce804f364c1f8401b805600a4035802713ea2bb45798ae51552459c00d8f430d6e024430b806f0177274453f401b80522bb45728aa922ce27d400080230f2609dc393876515ba355c72d81190e9a02343f88adf12b22b846a28007178a0ec4224824f04c6006c75281ff117e3b9c35980bf15c5009e0358001005600a405d8b71158228945a6803321722c745848da3165e0d3c08c8e6d0ed6009c2438617099613dc54f4027969a13b459f88cd0dae46240138756817701ac01580290176180409580e7968e2aec0378b0281770004011879304ee02ec30080e702c2355c24381150526021410a4161800209dc01187930176039c85c860115f62aac2438231052611e46c98b9d0b5619ec17e820481cf42e4019860100461c9c72481b3155a2c3c9cd8c8319e228a48b38e6d152a0234419824f12da193c75283370f4102ee00080230f261c9c0148a19168e2aec0198b1716060d3c08c8f211452099c7368229152a093c75288bf0d7e20cc3278d5f090e2ce2035c02b005201ac4fa8aed15e62b9456e91671aae396c3d9899d0176132c0488f4312ae092a05dc02900d62bb4000802b00462b745798ae51aae459c72d878912861fc460e82770b120bac56f406b800200ac0118277005201ac5b88a2516122d341a78925006642e458e82eb0b7e132c27b91710176193c033861b133a24f410588330c96353c759811b108a059c44e907f0cb101ae015806b01ce1804095413d8f2619c4097c4b5195a49b43f5884c825704e42658afb0b7e42e48fd89831522193c0f240e780d600040118277013200cc30082eb02c102663c986710d222224656406b80021d940148b470a2e00a4000802300660bac58b402b8022063c095802b013227d45798add155204bc5618d5715c2012c07280e100d61a14073412f955227d400080230122132c56f813d025e0a4a09ec0010f2618cc32385c9087d0266015812b031e02645608a25165e2c24600834f167e132c49286330b9200cc85c8b1d0c9e251c0da81cf15b6012c09e41cf831e04ac01580991582300459f86330002008c2e48033163a191c3c9843e813300a404c87fb027227e45558ac515ea300457c84cb0c66172457b90b923f6012c3278947209e04f667c813d01b6043c871862b0dda00ea04cc001013204e61a78925217233240e7409980461e4c5558c0115f218cc32385c9087e06ca015c12b031e0004057860100562bcc56e8ae115522b8c6ab917b01322b0c02580e103020394327868901cf34cc45140e58faa0cc445082e11e3103866aa8a88813300a40008023025602bc305802b15e62aa42d4818f15c645ec56e8d570c021c9c13b80e7117e230407081c30892061c34480e51256228c2f78575096a15848808413098a004c261809881cf00044009381047e29d43f588e281c3355c04380aa80570004011812b015e180436385d1031e1ce43058033217200ac5608b2f16122cfc58e80e71c623bc41a78ded010a45ec20989470dc606d40908951027208b408781f103e618c41d6850b089205fc160402ba17200cc3008001004604540708f211aae37b40ec80850056251c0f28833117e26bc3e5823504260b7211acaad02422c2a0eccab115962c7c0dfc04b0302193c0c8c7d30b4a227c2ab8fa08303079441990c9117d038657c808501c1045630082770066058414980851b2603847908d57005503866c98947209e26dc0198aab01ce04e4070811503823224361416195ea2c347908d571bda00aa095c18f0002008c0c0812b13ea2bcc265809115be058457185b90cfe33644fb847f13bd04ae00080230302063c0958a2516120d3c2658925006642e458e80670f0226744a18161167e16e433f85e70bd21294503937f0ded058632380d108ce0582095c0290002008c0c881bf0ff6132c73490b923f6332409581cf9aae3c84035412ba3f6332485c87811286019c4ce8af90b7219fc4fb812b0bd106fe31d879305e206fc0e7846703b20a4a113c79325f20e320ecc9f708263a2c2b0838c839f073c33f8d93099639a44518419083e27f43278d571e4220ca0e7ca0501222c320dfc3dd0c762be42dc867f0bd2227c06d87cb082a0a3c1d341918c76000401180290c8e172415183ed05a60bf40c880d10ff6) (q (ReplayFast.packedGroup 6 0x41ec80310056007c007879300fe158425a803b1ec60e343dd83b918020f7a00fc00f006200ac24380af2532007c1d082af08ce06e445a401f815e4a643f5910111c607b40bb81af01e6007a018c02900021aac20283a900ca0ff4687800107b200a4355803100ca189c35683a909060ff4200840509f6200c031843727be101a057c693015d018e20283fd1b721acc175806307f2238c0578079080e07b409a92b8815f1ca43f4853f07420f8a00fceed019e007c0668099a1de0812032c00100620f7c01484050752120c1ec802b0106019420340838d8e1ca403880770cee1fac2a3854508ce0c5a038c5d10d8e238c03e842c80cb01fc355843300ca1aec35e8d5700cf021441940659b721aaa028c5470a8500c600086ab0052120c01883fd0a6e014421b806500020ee41d484012632101a032c029000210141d483fd1a1e0732028c00107fa14dc01484830d5610141d4880300a2343c2e58691117e1acc339817720ba181c272806300f101461d483fd0d56343c1754031800200a424183a90d5618cc2e4802b052201942e4863300521014401803100a249b2032c029000210141d485c9090618cc01582910d56200c15180519182112402840638fd611ba018c5c90c66438c6ea905d06d23bb42078f0b058e35da015c0010a6d008ea6f80ca803710ac94c8bab22021394532400180363824000401b8022006c95a8029066a0e140158b9f0ff6008c15d91670ab63c846ab883312be00c41b8837d00ce0d3c031897500e201949af8e5109a210944258529050244ea038c06312f60f3c327868f0662088c6b289392235018e70b8fae806300a400d8335256a00ac5cf80230576459c1c2855b1e42355c419895f125e1fc43fd83cf0bba0df401886b700de3d0c4ab909b04962234031918e8063006c00080290056121c25840238052006c19a802b173e4ad41c283cf0ab60d3c7908d5700620dc40388e690b72008c1c3860921ea088c10e89d5094a288a011c02900360cd40158b9f256a156c6ab83851e4201c4734883300620dc42dc87fb0002008c39383cf03de18ec1be805501f6275432783310446100c624828d050e168406d851d049e05442f38625241501c600d803106e200a419a802b173e4ad42ad8d57070a3c843fd84b10002052c1be83870c12012c7188223030234cc4ba8424806300a400d802b256a156c2588001004618cc2e4803100670344519403180e202ba015c0010046006c95a8029066a0e143b282770ab60d3c01582bb00620dc477388df1ca6355c419808d12be25644278e5900660bac1be80679e86255c07d824a806718242af81f904c500c600d82bb00024ad42ad87930ce200c40378f43070e04bc26440318036000404c8487016500ae00d8385000200a419a92b50046156c1a783cf06fa3c846ab802b06e200c473489d501f620cc3278033070e182417085e280671e4c31a82268063006c000802306fa00ac1b88029066a4ad42ad8d57070a3c84305834f0f26005422484c902960e1c30485e30432104c0bd8801117e24ac14289af0b0641e428f402b8036000401192b50ab61e4c31986470b92108c21f8e588037004400d402788a6454200dc0290036019c0138af316e22b045128adb00562cfc0428d93128e0484597402b8052009c5b88af300562d340338ac12172006c56d8033163a28940008b2f0322121c27b91fb0c2e193c4a3883303ba0cbc67c8f1901ba0dd4018813322e1009e033801b005600a401389f515da2b945548ac315c201ae072804b010634cc4518193032e1bc2013c0270056006c03380290ff604045a38abb0f6a16fc35b861700de31fc05d4027800200ac00d806701c6008c39c8115201601ac85c80ed07f2046c01380b128f237b457c40b1a016020c55885b71abe16ac548861b1016274486080b111820bfc35985a1061a1f2c14582af0a3a079c9058d648107459c02581910106193c05f4027804e2c7a08dcaa715922b2c67d81291a5a357c6c98879094e36640fc82a080d700a40358b02822b019c00d80010056121c07140eda172402c5598afb16422b341a790cd1aae37b40df40e3a01600a43fd8f1126ea2b1c5568b0b2172459c0258083032202fc327842101c6228c0c986f0817f079441988c121822872041c6c10259019e00080230e4e00ac014808300ce27d45768af315ca16fc35b88bf0122200456f94950f6e2b8c07e8cad15ba19ec5c44067810600ac01480bf16e228945a685bf0066132c85c91fb00ce1e044ce894301da2cfc33f89ef13ee35945038373094a14bc35a86f681db02fc512802916e2006c56d90b90106132c8fd878112861b8c498864f0c3600cc0158b4d0b7e04c42ee84f716120d3c43e820b1066192c6a78eb304aa0bfc08d828702ce00c407684af0702227432c40bf810600ac05f8101827227e409540bf8106000401580290b01020e0f7801b0002008c0158029017e27d45768af315ca2b0c8b38add1aae396c3dc808311762b8ca3c8a5b0b562b7c16987d5210a238c45088010826063a041c029017e2bb4579802b15ca459c000802315ba396c6ab883312ba24fc39386410b961a443018cad020207c46bb82d30472020c1bb82c281072b747248adf089e020c7af40bf83de006c000802b005202fc5b88a25169a2b6c0198b1d1612) (ReplayFast.packedGroup 6 0x17f464e857f10cd015e079804980020f441209187020a44040f5400b802e00640058b0f00922c346af805719b2016c4fb4057961e01249a18b0d152251e46af89fd162a034458b8c27003e2f3c3278d5700ad03460008b0f13fa2c540a38ac716161e4457a4049961e2c547fa815b00022c3c58a85cb0d222c2c8ab84fb09b22ab40248b171006309c38584810ee501260008b151072051c0a48ac6801727f40058b0d009219fc4fb8cd90b720b9444b80cc8093000400c860b162a034458b8803184e22fc0e18b0b15ea11c44958285138e540c8648849049e2b1c024832b1c2503460008b151072051c5638b0b017e2ab457a804b08e2096407090af138e1a32005c00113fa2c5400c85c90c66278c6bb82d315ea03447e380ed162e0c4c40186bd001609dc079c3b3197103b600080770872090c65f83470c26524c071c1ad012a4dda068c63305de030600083d30c6e13aa00fc803010d006600c801f0666396495a815505761c6c2ad8357148221f2053c87d1e4e1c6ca4b835f1522388c762896302f1019630a8000803f000400c801f16b62d8c5898b4314222bfc1ab844f2752309c5688b5d069223f43a68ab70556452c59a929b05be3bec34985b10d66122a00fc017003201945b58a25169a2c74584871b06ae3b9c6898b3f10fa2b6c28c85b50b8616fc2e080a704ba293c446894d12c249045f98c850f961f5c5b8801f0c36104c451818d2049019600c80d10182034403280190e3630b428c8a7108ea02ea068c0650032034450a8b1516022d1459b88df06ae113c30789b081a3019400c871b185a1464538804f017602cc1768a7b083a42fc451802b80562be205dcb0f15ea4d0c58688df28f22f3a032c01900ca02ec060cb15160217e45a240bb800200640328c2d08ea1a7c5878af505561adc4568aac80cb000400c85cb0d22455c0328b1516022d143a68ab880cb00042e5869122ae006438d8c2d0a3229c4027806501660bb453d87f1083a30744518197031a064c7308aab15ee13ec3788771046e07f480440b3810a2bea032c00122ae006457a8aad27362c3c58589db28c613ec6a288bd0f32295a018c0010b961a6429f881306f60e6a00cc0190062182c1998e59256a05541b8855b0e360d5c43e85b901090066305801916b62d8c5898a1115fe0194042c44f06ae02ec77d4019806200645b58b3f144a2c74584871b01660d5c3e687d716e2286c43e85b90d8e02fc5978c731582014c5fa80dd01822b6a00cc0310c16021450a8b15166e032c6b6801901220e22065cb151602113c1ab941b0177320c64480ba810b00c4305871b2026265c6168a71009e032c23a80cf010a23ec22789ba810b30b44cb8475010a1f2c3638a712026182c05f805301a2037418d803d0362038c227801481c71c6c57b84d517ea2b1410f8ff90e9645ca06ec00111fa0f441a481c90c2a342405840d19556041c12e8ff6819f2be47d9835719e20052065c0170e36146461680310d3e2c3457a8a1b019a032c44f88a10d12291a066c01713ee12844f740cb8002005c3e5871b161613545fa80bf155a014c0608ac7097a0d240e484f31031030610f8ff911de45ca05fc0010d8e23f40f783d30c76185438840bb99e224aa00cc5b90cfe27bc79380df003102ce38d9475113e19fc04240b18f96434c43840858e36146444f88a12252107463284cf0c3638741ae4031806202141998e59256a2e7c2ad84c928e1021601886330b9230b40428b6b16122c745b18adb1df2018c1ab871b04b228f45e0825f0762365c43e844d0b0a12ac06082530fe22b5c4464085806230b43058221010a024401380651602506c1ab8b8b0d76320c0a240858002088434f8b15158e2c4c0428af510720aac5388fc704b228f40d88aad04a6236c58540858002172431989e30d3e0a9c01c403180620ccc95a81550e3639641e7860b1d8a013c2ad83571df63fdc678887d04ba29e2033c001047a08cc93687aa806700041a482ab07a218cc2e48daf03b6242c2d886a302e6141c0f38c9d269a480c94040318b9218cc0198b6b16c6018c0188b7080c737343e6867b061100c60188000806730b42e4863300660884305806300cb009c23a8fc715fe4f941ab844f1fee1a6c744829680c717243198423160100ce000869f162a2c4c018c2ab069200c42ff867b24da227c21c87cb056e47d2018c00106920f4438d84c522521d1c3e58219250242941278d63040214ca015c18d1cc100a600081030e0e1a7434c8642803f00041e885b30692221477a81ad04ea151c41e843d2501005e1b680008023238c339400180220002007c4291229000660380010d5601fc018800f0e4e007c01483fd0d6e005c1ef8065117d005e00f80010d5600a400b80010037467c1fe401780c6003c01880550002007c355802907fa1adc2df802b0e4e200400d8407249249b400b80330baa3bb4880931d0c7d00ce07e8cac80530004031802b003e003c0188029080a0f64042803307be01fc3558433080e355c45f86bb0d7a019a042c0010d5600a4018800f003e00ac0318727080a0f64219807f00660f7c03286bd010a0792032c8010f6d00ce31985c90065018e015801f001e00c400086ab080e018c1fe919f00fe200403283a70f9604f4057ccd907bd01961fe86b70b7e005e00b83b880c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc76b40d7806a130c25c84ee805300041e885d1006a1cbc014811f110a4a6c16a850b098603b42fb80d6824f533c3318ed681f300d4001812702ce05ac0b687cb054e05840c382e31142227c33d80f9163a2d8c59f8b2f15b62b045a68b090836270c68f804b224a06dc0d140f987f220e407c86b311fa10420b6c127000605ac40b872f0f822a343e1414598e6533207cd37300061d9407c88c3117e274457b8ac51556114c81d814482d7331400141678002205c2e5815102ca1f8c15387e52536041434e84cd0c0e23f48d181ed266600841688e571b290596000872f023e1f0c2cf82e9035a4ddc08282c5012905460008817006e38ea093c003024e05443e5889f000219ec1538817097623f436381ed10be1c4a0b0d2730001054600080030ba2205c397859f1dad04ee1ab824c824f00042e888170e5e1e5c8e4859b192626b496281ad024e1ddc0e2412b8aaa2dc208bc8a10536227c0a580b31fee04ac8b38aab158a2bfc4258c6707fe1d2438e8281022e04ea0a5c017162e2bd41b78b12820f2cfc0838b0c82930244097413d86462cfa09ccb0d242e336209bca25163a2d345b18b7115822c242df8dcd099604641ab88ad0c321a146a783af217623fa09ac0e7025e04ce05a809116f63d7a097caad15ea01bc587412d81660bb4095916719fe2be43a68ab082572aec3a68b0282531cbc094807705f104a600083d125360e5c0768233047a137a090c0010ebe08cc248411f8b961cbc03b869905f1046e4b98b70820f024459c4101a42e1f340488b6281ef000439394c881e723f40f386cd097d032e1128a468007301c001409d94320e2459c408b93fa2c5c5868019a2f60332005c3891561001600087df0e52167c3e081ad110a1d7c9be85788007000c1998005066a047c95a40058002000c95a8e59066600640a38b9f20aa156a001c019000a2dac5128b1d013a002c5b884cb2176000c59f867f0b72296c85f8d190dc62c241ab8e8910fa0784391816501164dfc7da400396d62dc4512804915b62c241ab80b7169a16fc00140b78002172431989e301e502760028b1d144a2dac00c800b16e242ec5848357013a2cfc85f917b14b6193c05b8b4d185203265418a62816f002c0028b1d16d62dc400c809d167e42fc51290bb22f6193c5848357165e02dc56d95030f5d02de36380b7018b1a4c03e40b780024a6c9cc8dff035a151c36385d11026142434b8109242a366a04ec0010b961a448ab83010021002e0008005163a28945b58019028e2b6c584800b169a1e44597400b95b609641ab8839144a2cbc02a8bc1200a112c226810f010a2b0400592b2810b00040f783d30c76055a005c8550222012c16d8253018a16142bd8526800b002c00280b7010a02d422787f8810b02dc00c80850d2601d406540858002002c00280b70032004404283d104824a6c04e86971bfe4e645ea849101ee06b2042c0b305c602141768e5319fe2d9458193d915a90276000801900f2090c94d8005016e0044394910102be3e8c18986b307664df42738dff289a032404e8ab481ef151c40940ed8002151c2d640cb8e52045429f80cb22025132065c09d0d921ba429140b78002001400580190e7220e40a380b701960fac17180850cfe42fc66c89f707de179a065c001003203dc40080ed03da10ec08286a706c603f430384e3019605b438f40ed800223f465f80ed09ca4a6c0b580790492032a076c001197e23f43b380ed17b6181c302926d0df63fea076c001197e15e43b38761048649b403c86070b62025429e8572816f000400c8147000a002c0598011010a16dc39480b70fbe01d403981070af21d7c09040e38a8e06b205bc0010e5232fc05b80210af24df427385670ada1f040b8848a816f0004394875f022a221403c834d035a090c4ec85470cf606ea027c0010b961a4402b804f197e032c3038bdb016d032e00084e509c61d5407140b780021a442e587610c0e34d404a85b10a76241202bc0010d22172c0f6843b020a06bc30383631579013e0008cbf17da1cac440872d17b61e6c303874f17d5004600086910b961ca477a84cd1b92145405b40058c16002c02b8011004e013c18986bb016a0d5c5c58c831ebe040481787b90fe2001408885b914b609ec0a240b593f20244581404f8002004402b800b0032051c0278085217e19fc4fb8cd90b72106c41c87392016282a042cb371f66529a027c839004e182c098810113f20e2457c40118002015c305800b00321744363808501da0c4c06589f916062be47628803184e42ec8bd8a5b217e193c4648729121215d402789af10921c8439187cb065620d4a2685470a7e02d494d8363292647bc00840ed8002002c30580850d8e174402b8019028e032c5628af71d8a02fc55587290fbe03b408d929b00e61a5c09492670ce6151c107411b800232fc305811b00f24cd426284e7170237ec40090d309f222fc0d8892a82530004010823b06c606b49ce81090ce5048693385471dad046e88080ec822b01dc39491010a7e499a083d37d026e139a080c44f14ed03b600080770ba21ca429f942124ce1b74010857919aa150a070c00103a20e7a02bc0010032172431989e301a2015c00040d18002172431989e31aee01dc21c824311fa32fc1a3861305f606b46b19377042e2f6c69a803b17ce) (ReplayFast.packedGroup 6 0x2f401480030ba604a439c876512361b8c49880cf15b62cbc59f8b0909da0d5c2f385e910fa2764263891f04320024075c1ff01d5033e04a8c67019e045405940e38002174436388251c66038c0d686310a8e297208ac5b70b55038e00085d11c6618ec4b740cf98ce3ecc57c80cf1f9a1a9202dc001113a0254014800313fa2c3402d80f7104a131433181ac8057000405e80290006174c0948055012a228c33d80e305c602ec0158adb165e2cfc5848b4d217e0d5c61487811296077408a902d15810456000800301c62d3459f83d303de0454955814f0ebe043c98e88651ae5045600080db01fe53342628579266a045403c402b98ce02cc17691670f7233fc015861a817702541718b1d15ea355c05d40e380021744363882501c6150a085c10b000102560018e09000202540148165000602f432e813502a1052600086330c4104d6000802900061f2c450889f0d061a1433d900b0eca4404094810521c604d403584f715b62b045a68b090836185c2df83570c3604f66a382fe81cf039c5b840958002005c0b5802902ca000c05e865d201605442ee87270eca382409e889f114219ec3428683012a438c035812b08360524371878115b62cbc5608b091262252c025835701df06d4077416b80063824000802902ca000c05e865d2016054439387650002059409e84e309ca06b40b5926d23e61b7a0b5c00109ca138c0d684c502ca025487193770256052410c8adb165e2b047d088411e31025600084e52536138c0d681050bf6025403c823b29260e5c247848d1ea104f600085790eb21d843b3933524da181c2ff80951a6a0e4c1ca853d0279059600083d30c8213aa0a8c02900ae44040a8406ba0162c7458b8b0b158e2ab40358b0e82a300042e586910052000c02b872717da04e609c80010c0e180c3aa84e31a3904f671b8904827300042e588130a8e3b6205ec0290406000a02dc017161a016c587409b800202f43c7872711d2026c3114137800202f43c787271ec638cc896411b8892230ca1440f7802e228c25085ee817b00043c787270ba6061412085f117aa32fa04dc26f013602f4680404f8002283c94d878f01ee01e40828363009d045e33f8100820f000447e83d3054a07bc1a08347118e125c00981d30d9a053c24580ff28a90406502810681ab2c2c58694ed162500a60018e0901aa040408b800300521d9408d81388203000c704800101aa045c01481290266040444f88a10cf6104c09e858f026d04f6000813302022284209889f0cf6163c0a44133984a0a6a08dc2e3023602440a240d58006382408b802901aa04cc09c40d58002000c09e8117063a035209ec003022e09dc0a880f91c1204ce0148129026604f45b14151980e045c00180290252052c33d8dcd113e2844080414b8002172431989e300ce191c1e887070bfe014c2a08a1f002609ac96f412980061d945b88165162d045e08b80030d2a20e4014876502520fac0a28517025e2c849a08b42828b2cfc6398c7b169904be58f8b3f06222cc2094c0010006054408b8695107200a41558129163a2cbc56d8b4d16122b042df83571ae2046430b804b0d6a48446a781de8253000c3b28517025e04ec57d4117805220e40018695022e04a42dc867f028a052c5b18bc3165d052e33f85b910721d9409d8af717862bfa0a2c2c9161504a60018765167e2c3409d8af8822f000408b82a70fca04142904127800204a40a286a32535045e0018117102e049a0a2c001102e23f4319812924da0d1c7fd94930dd6072c285857c8253000408b85c9102e1cbc319864721c617fc85287c5041a1e3432990c7012a159c50f85f2824f00042e4872f27f21f0c6e4820d0ca5045e2e4852a81f3485c0944029806a03e400187650052049c3e5829b1142227c0cc8173022e05140b5841b16e22d8c59f8c73169a2c248bd8170822f00040b9803501f2049c3e588a10826227c14d85dd0412052c20d8c65022e2dc45978adb03222b0208bc00101f2049c3e5889f005205cc45084130412000c2e585dd0536052c20d8c650aae152c0cc8a8b063a19ec397876502ca210c4008611095a181c2a38fb901b602544f481f1049e045a0a5c03502962c720b9c001002e00d407c81270f96227c4508199053600a4001876504ee00dc094816b16e22d8c59f8c7322f608aa094c017113e22840cc8b1716162c34589917b09aa08aa093c029006a03e40018765024e0b8c094814502d62dc45b18b3f18e62d3458490bb22f61f3485f81718e860d5c454416b81660bb40b2916719fe2cd457c83570c1d059609d8b02828b0b8c58e8b1716162c3490b8af5161e2c4c52f8ac711e645eca3c8e03034504a6000803501f200a4001812703aa1cbc1e88165025219ec3498697113e15dc321921701b605146ac80b282cb000401a88830ebe008413482330a1e1e341cb880108264f9473a8430825300041e880030e5e04a4076c001035a151c076843b0375049e001803501f21774093816510024f942188dcd0f9a41cc043829b1142154c63241278002000c08f929b0b961cbc1e882d50d2203b2014c00101f2000c39785d1005205ac093416d8212190a0b5c001006e29b2014c0010ba2000c07c872f005229aa06bc00107a618ec0f792c1010900a600080030ba203e4397802901ae3b5a0b0c0010ba2)) (q (ReplayFast.packedGroup 6 0x52c93686a308724ffc51582d4809309dc0338003009202a40648dcb017600cc1898081217e3b1461f84ff1006007c8bd89f91182193c52689091091020604080028153019c05440c98262019c0248277020e0b8c0178b6b163a2c245a684ed167e2cbc5b8947928b2233452d90bb0c9e0474064402f80ce0b8c091802f16ca2d1459b8b0114b6319c72d91670f7100be03381231d8a04a45438f87005e2bea094cb2908624cfc5a3880d15220622091c067162a2c5c5878af51616200c38588c0820f019c0018107076e000431d82410ffa07bc09180770fd21d842b3856d09c2191438789eb00760b2c179412380024a6c09188831bfd048e0008241253637fc5ea81ad220201e435781a727de0fdc2364107809209dc033869f1376134c08a80a9020e040e61690bf022e040c5db4117802e2d945ad917b09aa1f343984103802e040c5c58efb089e42fc7628bbf002a1c6c4cb81c110a62a8a08ac5f5165d012603380030092044e4118000814f1c6c0534107802e16dca3c807b16d62d8c5b88c850e36016428c8f270ce901ee6168e5305da33fc5b2807b16b9040e33f85b901222f0c5ae4101800213342a286970d2605b428440ef96d62d8c59786e116e100ae01585d2818f0004081892d0167000401b872f023e01a4321869d01d9025e277866302c1012602489bb07861832033c0010166000c0338f1d055607bc47e805522fe038409883b7012e031a033c0010166019c00183b70f2e0d2447e80eb00a607244398875104202c401b857103ce0fe486b40eb800223f41a48797055630245c9929b0b623b2c46c882103ae122a06ec3c315ed02ce0008003076e037478e917f00aa23f40f7863b016503865cf83c10ab5037600080670f2e0d2406e88fd00a607246b740dd80060edc0464009a256002204bc0670eca20e41718389025d019e0018067012e035e1c383c30ab5033e86982a710e1025e00080671cb2000c1db855b07822e7c0a382ab011a171c0d54067800220e40018067012e033c78e917f02620aac06ac2e307122cdc598806d80da2c7a067c001012e019c47e8003076e3c748bf81ef00aa031e061916f09364a6c224866d0b622a02061c00105560d041a380bd11c6041c5d8848a817b1b2448e40978002019c0018147012e02f46e580bb23fa056c6168474817b000404b814700ce20e409882ab1812112405e8b6b163a2c245a68b6306ae05d205ec8c302261adc59840bb95720f0c58040b180024a6c6d791f526560c9c2bf4097800202ec05888fd00a607244508413012e47d2058c001069223f402981c901ba1b3405840bb8002019c47e8003076e0aac6048b9308764a6c34985b109161b340cf846c80cf000447e8003076e019c78e917f0c7607bc02a80b382ae04941b58341093a126c94d84490cda435a033c0011072000c1db8147016602346e58021006616e433f80d50bce00b400583c3078e2c041de8afe80672be41e18ab080430004046834911fa172431989e300ce00cc940932b2336238401081e70dde0b52046c0010c7607bc6048b93011a075c236929b0b62326c86b40b380060edc363808d00a603740008053039223f444f88a10cf6104c389809783b6079c23683270ccd02562e888fd0c661a440618c9d198e17fa046c00111162e4a045c00111fa18542664081955a0f0c57a407b9ada32ba035c5090a8606847864061800206b42a38881069215342d187c11492535418f87e3088e2174159405b80020f4404b402980021e4c0c2400980020aac0f78371029e036c2f040038012382400140098012396400192b500520cd4035855b0992016c06392b51912319c01387b3132a1e244a589331182200441983570e4e0df47fb8f5f19c2093c2788f49173e01541288017021e182c1e78765010a0e1c02581111bf63dec448883f098e42dc03080ee80b7156c95a807b0576459c63382ed1fee3d7c3c4808d1286259402d407b800217442ad8727256a38cc670406b801200a419a92b51cb20f3c001815518ce156c26483571df62e2c7fb8f5f19e232244008789011a1fc44a1895912ca016c46b8651133207ec1fa405b86ae02040fd82b905ae01848914029801239640018839256a1d9409d855a8013000c70480bd012a00243e5889f022e00a2028c123048201ea01fc1ef0d8e18ec06b870f2546148a014c0090f96025405e8029000644043f587e901c60b8c094802b00aa00fc035812d167e2c2456084ed169a296c1ab912518ba30a44da86c4807f00040f6869708760f4c94f81e9007e220c0d686f300a100ae000910108761c9c3c980450309002604a80bd0012040433f89f7113e0b940458001002e00a400185d3217e19fc44f89f705ca16e42f681290fa6246c0488d190dc62b6c5978b091262179c1ab89ef13b2131c4eb8753043203ac44640098002002405e80290006174c04a876501c604a4171802b00b62b6c59f8b0909da2d3452d835718ba30a409e405b800202f401480030ba60024450802b0836025407182e30252227c0cc80b318ce033c08a861b163e2b2c7d98af91516155c49390c31e5500ae00080bd0052000c2e9812901c6002444f867b1142104c04a806b01760f4c04380e1100208ec2cf82f4801302f40148003012a04a43e987d50056227402d841d01c60b8c0008017012a) (ReplayFast.packedGroup 6 0xce00083d300060d8421380090732036c8dc94c500ee0e5c19c8c3d01ea51a4019802f03de27bc59f803b800201d4001842706c20e5c88091e30e6a4abc4008db1092500ce000800907a6000ca628361084e0e6461e80f509c2036ca34813110721fcc607802f03de23f42d893c3092e2b9c230853506d615cc06a867b169a356459f402f80020024001842706c246e41e994c5073230f403b839706721d7c44240098002000ca3483d3001200cc01d802f079e2e7c0aa833506e24ad401f85b903de156c02a837d0bb203ec7ed943301b6380c6ab81590c9e18ec10a82ba807f00040019469001200cc01d802f06e205545cf83d3084e07bc1be85d9007e2a947ea403f86fa0cd41b88e03079e000c33d803f1366065ca198a030b6a171c3e582050c761b1c03e82cd056100fe3e785a51a9a249a01dc00107a6109c01a8c4708c6323c174829d073e124c07f81e3103d00be00080090066000ca348131005e02740228017140a2b2c59f8b350122136a017c017000200cc001800928d20f9c01d804d005e2d8c5ae917b007e228c44f87cb13be011c0ca8ead14cd00fe00b8001000651a4004803300761a240178aff16c62d746ab917b15a20f04592804d063a0f4c213836107ce00fc4508a4705a6421400f8da10c52200466e8b5a807f00043e587d5008e2d6c069950308ae5392017c001001200cc0019469007601340f7802f007d01360998a18805f00bc34480171386135400183e7009a1f344508fc3019608aa026c001002e270c00183e715aa2c0c0268b65008e1f2c45080cb1f85013626a82590e36307c6558a1b09ea246201fcb2f022a280457b8b291b9a1f348bd86891c3a19e4590863b065100ee5028b3f166a024459c8af91b9a1f34450801706dd00ce0008003084e0134000800328d20a4c01f837d0bb2002419a8155079e09dc1e98427256a00cc2dc80fb0bc250cc06d839f043214b47e191210eca156c3e8838b1aae193c055898f042a202441d8505249500ce95a837d02aa00cc1a583330c7a00ec6bc833e807f00040018427007e013623188eb186100fe0008009000651a41498131007e0274022c67f0b72000c1f38dcd0bce284459284d1019a1f5466c403f800200240019469052609dc098803306960454616803b0b3a16dc0778c7f28f22a44466811709f626ec2388169003e0c1201dc00107a6109c1b0863b0d8e01c4039800f058e08f41a183d708c2103c15a81411d1d00ce0008427008a011a017c8a3113e0b9400183e70fae135407b40098002000c1e98427005e057401992b500aa07bc47e82a52786125c230836b0576002406140338002000c017815d107251a41e98427026201540f788fd054a4f0c24b844908c20dac17180c3028a0e247a18b30805f000400183d3084e2e4a014c0010ba2109c1b080f08007301c001401595960f2c5584003800600a478e8015006600a40338003076e16448bf80e1005e01ec0488081217642fc8bd8c6700760b8c327803f0782013201fcac5042a2b3201dc001015a015431d803f03d21a4c01d409187222b2a040c07b01c202d404883c113e100ee000929b00f2090c1cb888322be0b9c93a803b17c20cec88082fa80f72c0c1e08ad4805f00a40338055000603848bf85910262005401983b70766010c01783c115f227e45818af715f62c048b384d919fd010e00081ef02be47a4394863b03d20ed48808cbc802b00a40018f1d00ce00a40198003026216448bf80e1008600541e08af913f22c0c026cafb22ce0bb467f40438002019c014831d00aa000c1db804d015a07bc31d915f008602140ac83b5024a01ec0008013176619947208395092501ee18e809f0a1a0a3c108405190561514524404d806600a403380030d3e134c026917f01c226ec2fa83c1020501362698ca90b6e013495a8b6b15b62d8c5b890bf0dc2321438d8a3d0f9a09fc60683c5109501362db804d02aa029c199404da17e01ea019c029000600cc78e40498b920692019c02900060edc02a800103de024a014c067000609dc0248081009a00cc39380288067005c61f803301ae47f43e68dcd11421a24343822b09aa0374234404d8102012413b8067026200ac02880c51cb24ad42ad84c902aa0dc419a837d0b8e0aec4618e530d6e1b045c58d5703ca1fc44bd8913009a23d2028c067009202040158051079e396495a855b099205541b885d9066a0df41ab88c31aae322404b85b9004e03ec5e194330f72193430d83f505ae3982015c02b0001031600b8067000603e400a8b4d16c613b459f8b2f18e62dc4a3c87cd119a1cc200ac01705c6031485d8c67012203248bd90bf0e82193c4b883cd089e3bec10a801516422d0c0de84d50f9a08ac73040c9802e024463390bb0aee2c7c59a87cd114210740a98a8b109503165948b5d167213544e18d6d217e2712028c0010102012431d80c50e4e1e4c02840c5802e020413b8067018a2c745b18b3f18e62dc43e688a11b9a1074343822a818b019c040804904ee03e406281330122025a062c08100ce04c40248a1916720e2404bc6c7012d02ee6b6889f078e1a0c3274097818a025a040c0010092019c00183b70bba00dc32e81131b96035c8fe8081187e1f346e688a10cf6104c20e841b236635ac2b58091115e152c07680688153000408985c90c66))) (q (q (ReplayFast.packedGroup 6 0x18f401e802d00ee051c03486a302b100f633e86b70299005e00580150006121c01a800302aa0ccc31e871b002e00b65cf8d970ab5005e03a85cb0d22005c4d5814702fe0cb40948012802b00240058387000601dc34a92b5007a005400ed4ff0ab601bc15d40158016032c001855b001200f434a92b5070e01bc01c82ba8017002c00780148017000c00a800b005a00d403b872f02e220a461a868b1e46045c235801c805b1a5400a401f8532007c0a9809d054d008e0cd86ce802f01dc04c401580c6008c0048017009a02040168015167e2cd40b98b388103000c005805f80be01c603a875f059e3bb4745866f1bba119a031c0090016005c001829300ce00b4090805f800604a402387cb113e19ec10240178bba008c00587650012000c03b83e729fe01c403180811e3a005c44f8adb144a2b045a68b710d0a1a0c2df88a118ba185c06a82e10d52021a00bc02300161d94004804d01ce005c0868ab6802f002478e801700be2b12040c02300161d94004800307ce53ac09587cd156e2d0c734806f233e202c1f040638006002c02cc72f00ee051c61a403d800605d407b4023801600f441c876500061cbc40b829900460094016812e804701640058817001200f40018029005a2c7c00a8b3f140a2ac456580230f960a9c450889f030e1a0c1d5816280471cbc03a808f0baa008a02cc03d00060a4c0168029023500f6001807500161cbc40b8299003e1f2c3f182a7113e03bc04e867b02a60c0c74586cf08f6066a00fc29902be17542338153013a0eea005c00b003e003e001800900ee01d408a84630212003c7458152803f03c4001800b00ee01d42318e8b001e03f412381608017002c01e801f005a134a00fc03d0012002c306800301e20f9c4dd8c2d003e1674073806f0c2e2b6c5b58a7304b2157409f401f80161724319801f16c62dac0318b70803f002c01e80f100123c7461686330b92182c4dd85dd0c1a007c5b28ad3002e2d6a00fc1771f8e11c43dc87b3129a265402c8ad116ba2efc12c801f2152127c04092b280b31ecc4ca88330e36404c051851915aa094c05c82590d0a32ac46d88a30a02062c2e284a90cb100f6005803d0b3a03c403884d328f216dc616800307ce02f456d8b6316d653ac51e805901aa228205ec00b00e200f42ce8003025201d4080867b040a1d7c7458eed089219bc6e788c080e3000c07885cb00ee01d40b6816105d205aa01ec00300ee01d40948a750cf6227c3e58071001e0b1c233816b1f91002e0ae800b007a002400183e7005a2ac459f8b3517e22cdc598949714e201bc1f0403d800600be017875f00ea04a405e8272801730b400180f102ba00a40bc889f11461f2c17280f102ba20e4004831b005a002c01e8015167e2cd459b8acb163e06c47e3804b1a6629ea0bcc0030052002433f86830d0a28145588015167e2cd459b8acb02f22c7a07bc0770b96071c242929901ee0ba40b0403986a600e20aec0f1000604a403b8eef02f6004c86988fd063600f40cd8ce50fca05720bdc075024a11844674179947a058a01cc207007104062699479185a000c1f3889f11464d7c05640f1800604a400480f10526019c03b802d0242081405e88e30202119c007402d8cfe00b444f411b8006002403380750242121413980930d66046a02ec05d06922b9c0f682a701d104a622f82cd027900b62dc867f00060f9c45185e705ca00b42ac80cc821b2d0c0378afe81e3000c0a38129021a03c2051c89f0cf6028c2ff40f181e2054a065c0030196051c094810d02a505de35e8457118505d62e5800300ee071c0344173802e2b2a0b8c0770e5e20a42ea8c3482db01dc2e5888482d71cdc2b74017802e136a02fc01700bd05a600b81f682c7005c18c400187f60002023c04700010586399800082bf06a4000415d89be00020adcdc900010436086800082b31e7c0004157839200020a9c3db000105466e08000829f0aac000414b802e2e220a3cc7d0001051661e800082834cd4000413d991e000209dc363000104d60a3800082670a94000413185aa0002096d0e9000104a60b18000824b0a7c000412382be000208ecbdb0001045e95b8000822b311c0004113a2be0002083ccb9000104160d680008207278c00040ff888a000207dcbed000103e66c2800081ef41b40004037806e000207ac5d3000101a6034800081e310bc00040ef8dfe0002070cdf3000103761a2800081b7532c00040d5802e291a069c9110001032ea398000819351a400040c5a71e000205ad29b000102b600b89de81573bd400040a79a06000202ec05d0001027e21d8000813b04140004093971a0002048c38f0001020600b822e80fb0e74000407b8732000203bc361000101d6213800080e708ec000406787a20002022c3d3000100fe00083610e5209c4a658750804b238c012403b80021a442e59156804b00041b08485005e1d7c01282050a7e31d2019c6c7116100be0008485059e3bb439b91eb0fc60ab2004c00100060d8421383d30012531461e91b9073201d407a802f006a057462384630306323c0f1829d092500be00083d300060d842138009073246e4a628077072e0ce461e80f500664ad401781ef007500be0008033256a000c00483d3298a0d842138399187a03d427087f3181e00bc0f788fd092e4f0c230836b07d1) (ReplayFast.packedGroup 6 0x1400cc407002b3e1c356400b8006101c5c586ac800b0004001840480030014000801504050016001800f000a12dc1ef913d000600d4355800b07fa00641dc8053003e10dc0178003080e0efc3a686ac803f23f400280010f2e019c1a4815701ba21cc47180f31041006600588fd000a000402280eb00aa030c099809f016a16c4349848b0d9a033a005c0010ba21b1c397881700d6151c0828884800b000c00080050f1e002c50780b50276026c3558407009e00641dc801f00de0ff200fc001000a1e3c0058a0f016a04ec09b40198006101c06480c10d5a17e41fe40058d2a001200bcf4307f90016002800111fa005c39788170046007a00bc001090e001600186ab029e0ee40008407000a0ff40378166800b1724319810300020a9c09340018d2a001403a801900ee005c09488fd00420004869881b03ce216c48b8ae70e2a01141fc400191fa04a43ef872900ea01dc3e0829902be23b4233847d08ee16bc29c80008043005c002813504e2036c7b18150800b000c00286ab00420ff400c83df00520ea2010c003002e04d421b86ad0d560ea4203845100aa000c12c844f004238d41dc4021810a043c91640198006005c00283a900320ff42df8003080205941dc940b080d00660688016800b001414a8016800b000c00288010d5a1aac5c58406800b006400280168033005c3ef87290b9602ac0ad84e30a8e05049334017802e008400180170032009435580390a6100761ef85b90cfe007200cc01700320082014c6b701490086007800307be16e433f8325003b000c1ef8bc30801006600180170d5614c4001814f07721ab41d486ab080e114422780191c6a10da00cc0670041005e0178003002e0f7c1d483250e361aac356840708a2006421b801d1dce0ff200ec0030752000c05f905307710066001801707be0ea4192871b00320ff42db84c0803323f40338065011a17443638033011619cc2a38f9922b5005e0178003012a101c1fe814f0d22172c1d483250e3602ac2008053262610dc03380171102018407687e30161005e0018067064a01a43f180308027000c219400f800601fa005c09d023a32fc07d400980ee35fc07e807302e21fa40149100800f3d8c07040038016000c053800708c604f4004829d00ea04a4475882e801b1ca403b80750039002634a80078012001c1c3855b256a0034005800f00de004c15d400f800600b4006c009000e0e1c95a83cf0016000c199855b01ae003c31e814d01b2115c0538b9f04b2128c6cb89c70ee621e40068768801f002400383870ab60ccc005800300ea029c5cf8259008204a447e837d10aa0cac47680e90142434a003c0070016002400180a71e39001e00c800b001e004c02380091582000c80583e7002a039c2658007167e27dc66c80170159001e0098b4d00122b040018b09023216fc697807700b62b6c01f8b2f0892351409f8bc504aa001c54740198032003a023c00b001e004c001800920160f9c00a801901ce132c023804900122cc4558806f15f1011e00780190016004c0018009201600540738e69099601dc02d87390bba00fc22487c71182230c7a1880b0d7a2b3459087b3009603940b1898d09ba1a1441d889e807f01d43938077003b3a2c61a401980be000a00ac07700b61c9c289878f0fbe205c1069071008e1f044f489211702164a009c00300ee40d46bf80db059e09b4092801300ea10d4776819d0275003e007800b0012000c03b8015144a2dac5608b0916e200645a689e5023216d400e80890c32462430b887906b20d6c27e89010a4a201c3b74019801e00545b880030016020c2658b0916d628941f380a715b602dc12c8b3f1126033200ac003001601dc00c89e5003a003c00480e709960f9c0538015007e0b8c024c9f719b20b94066401d8ebe036c053827080330124007800b00060f9c053804d007e19fc2dc89f719b217b41728019003900fe59c8b37140a2be48178e69184e355c22b803f0fe101360058003014e003c05b40498006020c005403f95962be40048ab12756365c74887730e4222340888768807b17243198103009100a604e80c4801f003c001883900160a5400ec0092016000c1f3867f0b7227dc1c4889f213a35ec2ac80ac801f002c001800f003a2cdc59f8029166201b414a40298016000c0538acb107200a47e38b1f00962be49d5847102ee2e8a00ec00b002b000c053803e801f000c0538009007e2ac2005c015001e002a00bc5b91171002e00e800300164ad400b8335005a156c0bb8d571cd21ee4419800b002a0dc42dc8009070e05541e785d90bc250cc06f838b144d00b6397812900ee01c402382051e4a238c0288466802f00743978003025201d400592b500120e1c40b88fd002e0094011855b04de01bc15d80ff0f1900760058333003a002c0aa83330e364ad400a8371079e000c1f38335029a18f406c876d0386160c6538a71074a29fa00ec00b003a4ad2012c8fd025201d4033805c803b002c00a80030ab60dc403a80170b72055438d887d06b200241c388f714360f3c7e3847102ee20cc13c88910d02133c0b48ff906f9005e03b848503ea009200ac0151c12002c95a8015002e00241c3800300ee007200ac0170006002c0aa83330e360054190855b057616fc0a1837c802b002c0aa83330e36005c00a8003256a)) (q (ReplayFast.packedGroup 4 0x5c355800107fa001400186ad22ce0f7c00a8406800300040058011063a1cbc2e881131109005e002800300361aac00b83fd22ce000c1fe86ab1e860014001800f00261ab435583250f9a02ec46940178002004418e80168037000c35686ab08a2000c0008011063a005c1fe8407089e10dc01d89c10771005e0058011022653fa008c00b1c120004005802b0006003c008801b015e002c02c8003001e006c192801d0016000400186ad00361aac203844f00ce02a400b401b803600b4005401b80061aac356840700362e2c0058003003e025c1fe401f800a000c404801507bd006e00585cb00ce031c01b80b300a6047c04e8069026201e4048859f0686034c3bd82b4802b001400780131cb633fa008c005001e002c00187cb0f9a03d419240078e5201d42318e8b000d002e6038005000600441d486ab1006006c00080050006120c1d480150766048c203843704b201543558803007a002c03b8075003e36c4049401f803e01ec0218108803f000c20083b7008a0ee4084804b00fa08641444015800a000c20386ab014e005200cc02719fd004600080030752120c35580190766048c01088e3002203e400f875f02520812010c0030002120c041800b800600141d486ab1006002a00cc001000a000c1d486ab0906029c00c401f8006) (q (ReplayFast.packedGroup 3 0x16342ed816f0ef9000e00186ab0026003c001801507fa101c00b86b70b7e00341ef867f029500360018017002a0ff400280011e8611240064017801600b400240158016001403a8077000240d46bf94ff025a051460a4005980e000c35586ad080e113c00a801707be001400780131912006200bc003001600040b283b900de05241fe40158016001400184070d561ab400080e307fa005c1ef91670029005e00085cb0d22015c09c81068003002c7048003001e0c9420080170036002c001800100ee53fc1fe8407002e1aac064806f0771006ea7683de802f002c01680018006003c00283250f9a005c1ef8cd90006) (ReplayFast.packedGroup 0 0x5800100060014004810b220201dc6bf803500221cbc0948007022a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h64 h91 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),(R Z3915 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,Z2165⟩,⟨⟨(R u7 Z292 7),(R u121 Z2943 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z963,(R Z3992 u100 100),Z963,Z963⟩,(R u96 Z1623 96),Z2336⟩,⟨⟨Z460,Z3318,Z460,Z460⟩,⟨(R u7 Z1116 7),(R Z4071 u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1768,(R u112 Z2475 112)⟩,⟨⟨(R Z627 u69 69),Z3611,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1974 7),Z2639⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2838,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3935,Z854,Z854⟩,Z1500,Z2205⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z4012,Z990,Z990⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z496,Z3382,Z496,Z496⟩,⟨(R u71 Z1152 71),(R Z4103 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1821 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3690,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1327,Z2011,Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3952,Z886,Z886⟩,(R u96 Z1523 96),(R u112 Z2262 112)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1034 117),Z4031,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1684 65),Z2401⟩,⟨⟨Z555,Z3445,Z555,Z555⟩,⟨(R u96 Z1198 96),Z4123,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1889,Z2560⟩,⟨⟨(R u7 Z704 7),Z3769,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1384,(R u57 Z2078 57),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2898,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z919,Z3974,Z919,Z919⟩,(R u96 Z1563 96),Z2306⟩,⟨⟨Z431,Z3295,Z431,Z431⟩,⟨(R u6 Z1074 6),(R Z4051 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2424⟩,⟨⟨Z593,Z3521,Z593,Z593⟩,⟨(R u121 Z1249 121),Z4151,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u112 Z769 112),Z3897,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u96 Z1420 96),Z2124,(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3919,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u7 Z296 7),Z3095,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z3996,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1628 96),Z2348⟩,⟨⟨Z469,Z3323,Z469,Z469⟩,⟨(R u7 Z1124 7),(R Z4076 u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,(R u112 Z2479 112)⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1297,(R Z1979 u167 167),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2843 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3940,Z863,Z863⟩,(R u96 Z1509 96),Z2218⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z996,Z4016,Z996,Z996⟩,(R u1 Z1653 1),(R u112 Z2369 112)⟩,⟨⟨(R Z521 u91 91),Z3388,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1158,(R Z4109 u100 100),Z1158,Z1158⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1336,(R Z2035 u48 48),(R Z2698 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z2884 u52 52) u64 64) u184 184),Z141,Z141⟩,⟨Z895,Z3958,Z895,Z895⟩,Z1534,Z2276⟩,⟨⟨(R u65 Z396 65),Z3245,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,(R Z4036 u100 100),Z1041,Z1041⟩,Z1696,(R u112 Z2410 112)⟩,⟨⟨Z565,Z3471,Z565,Z565⟩,⟨(R u96 Z1207 96),Z4129,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1900 u69 69),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R u121 Z2093 121),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2904,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3978,Z928,Z928⟩,Z1575,Z2313⟩,⟨⟨Z440,(R u96 Z3299 96),Z440,Z440⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1742 u100 100),(R u112 Z2462 112)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z4156,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),Z2610⟩,⟨⟨(R u96 Z777 96),Z3901,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1431,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2829 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3925,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),Z2185⟩,⟨⟨(R u71 Z302 71),(R (R Z3099 u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z4002,Z981,Z981⟩,(R u96 Z1633 96),(R u112 Z2356 112)⟩,⟨⟨Z477,Z3352,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4081,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u100 100),(R u112 Z2484 112)⟩,⟨⟨(R u6 Z647 6),Z3644,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1307,(R u71 Z1994 71),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2847 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3944,Z872,Z872⟩,Z1513,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z4021,Z1001,Z1001⟩,(R Z1661 u161 161),Z2380⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨Z1176,Z4113,Z1176,Z1176⟩,(R (R Z1876 u5 5) u53 53),(R u121 Z2528 121)⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,(R (R Z1346 u59 59) u155 155),(R u112 Z2051 112),(R u117 Z2730 117)⟩⟩,⟨⟨⟨Z164,Z2888,Z164,Z164⟩,⟨Z900,Z3962,Z900,Z900⟩,Z1549,Z2289⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z4041,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,(R u112 Z2414 112)⟩,⟨⟨Z575,Z3491,Z575,Z575⟩,⟨(R u57 Z1223 57),Z4134,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1412 96),(R u121 Z2102 121),Z2766⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2909,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z948 u91 91),Z3982,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1615 96),(R Z2323 u125 125)⟩,⟨⟨Z447,(R u112 Z3304 112),Z447,Z447⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,(R u112 Z2466 112)⟩,⟨⟨Z610,Z3586,Z610,Z610⟩,⟨Z1274,Z4164,Z1274,Z1274⟩,(R u70 Z1951 70),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z792,Z3905,Z792,Z792⟩,(R (R Z1452 u61 61) u157 157),Z2145,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2834 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3931,Z845,Z845⟩,Z1488,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),(R Z3104 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z4008,Z986,Z986⟩,(R u96 Z1637 96),Z2360⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,Z2488⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3948,Z878,Z878⟩,(R u96 Z1518 96),(R u112 Z2255 112)⟩,⟨⟨(R u1 Z373 1),(R Z3210 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4026,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1676 65),Z2395⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3425,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1190,Z4119,Z1190,Z1190⟩,(R u117 Z1881 117),Z2541⟩,⟨⟨(R u7 Z697 7),Z3754,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1377,(R u57 Z2070 57),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2892,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z907,Z3968,Z907,Z907⟩,(R Z1555 u32 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z417,(R (R Z3263 u123 123) u125 125),Z417,Z417⟩,⟨(R u6 Z1067 6),Z4046,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,Z2419⟩,⟨⟨Z579,Z3505,Z579,Z579⟩,⟨(R u57 Z1231 57),Z4139,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1416,(R u121 Z2109 121),Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2927 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,(R Z3986 u91 91),Z952,Z952⟩,(R u96 Z1619 96),(R Z2328 u125 125)⟩,⟨⟨Z453,(R u96 Z3308 96),Z453,Z453⟩,⟨(R u70 Z1103 70),(R Z4066 u91 91),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R u112 Z2471 112)⟩,⟨⟨Z618,Z3603,Z618,Z618⟩,Z1281,(R u7 Z1967 7),Z2626⟩,⟨⟨(R u1 Z802 1),(R Z3909 u91 91),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,Z2156,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),(R Z3916 u100 100),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1466,(R Z2166 u122 122)⟩,⟨⟨(R u7 Z293 7),(R u121 Z2944 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z965,Z3993,Z965,Z965⟩,(R u96 Z1625 96),Z2337⟩,⟨⟨Z463,Z3319,Z463,Z463⟩,⟨(R u7 Z1118 7),(R Z4073 u91 91),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,(R u112 Z2476 112)⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3936,Z856,Z856⟩,(R Z1502 u32 32),Z2207⟩,⟨⟨Z315,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z992,Z4013,Z992,Z992⟩,(R u1 Z1647 1),(R u112 Z2366 112)⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,⟨(R u71 Z1153 71),(R Z4104 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1822 u52 52) u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3691,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1328,Z2017,(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,(R Z3955 u100 100),Z889,Z889⟩,Z1525,Z2265⟩,⟨⟨(R u1 Z385 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1687,(R Z2404 u48 48)⟩,⟨⟨Z556,Z3446,Z556,Z556⟩,⟨(R u96 Z1200 96),Z4125,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u117 Z1890 117),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3810,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1385,(R u57 Z2080 57),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2899,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3975,Z921,Z921⟩,(R u96 Z1564 96),Z2307⟩,⟨⟨Z433,(R u112 Z3296 112),Z433,Z433⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2425⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨(R u121 Z1251 121),Z4152,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u96 Z771 96),Z3898,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1421,Z2126,(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2815,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3920,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),Z2170⟩,⟨⟨(R u7 Z297 7),Z3096,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z3997,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1629 96),(R Z2351 u48 48)⟩,⟨⟨Z471,Z3324,Z471,Z471⟩,⟨(R u7 Z1126 7),(R Z4078 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,(R u112 Z2480 112)⟩,⟨⟨(R u6 Z641 6),Z3639,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1300,(R u71 Z1988 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2844 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z3941,Z866,Z866⟩,(R u96 Z1510 96),(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3198,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,(R Z4017 u91 91),Z998,Z998⟩,(R u1 Z1655 1),(R u112 Z2371 112)⟩,⟨⟨(R Z524 u91 91),Z3390,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1163,(R Z4110 u100 100),Z1163,Z1163⟩,Z1852,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z677 70),Z3742,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1339,(R u112 Z2039 112),(R Z2699 u100 100)⟩⟩,⟨⟨⟨Z161,(R (R (R Z2885 u52 52) u64 64) u184 184),Z161,Z161⟩,⟨Z896,Z3959,Z896,Z896⟩,Z1545,Z2277⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1043 117),Z4037,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1698,(R u112 Z2411 112)⟩,⟨⟨Z568,Z3472,Z568,Z568⟩,⟨Z1212,Z4130,Z1212,Z1212⟩,Z1905,Z2570⟩,⟨⟨(R u71 Z721 71),Z3818,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u121 Z2096 121),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2906,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z3979,Z931,Z931⟩,Z1576,Z2315⟩,⟨⟨Z442,(R u112 (R u96 Z3300 96) 112),Z442,Z442⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1743 u100 100),(R u112 Z2463 112)⟩,⟨⟨(R Z604 u5 5),Z3547,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1263 u91 91),Z4157,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1947 70),Z2613⟩,⟨⟨(R u112 Z778 112),Z3902,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1440,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2830 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,Z2188⟩,⟨⟨(R u71 Z303 71),(R (R Z3100 u122 122) u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z4003,Z982,Z982⟩,(R u96 Z1634 96),(R u112 Z2357 112)⟩,⟨⟨Z478,Z3353,Z478,Z478⟩,⟨(R Z1132 u151 151),Z4083,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1796 u100 100),(R u112 Z2485 112)⟩,⟨⟨(R u6 Z648 6),Z3645,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1309,(R u71 Z1997 71),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2849,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3945,Z873,Z873⟩,Z1514,(R u112 Z2250 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z4022,Z1002,Z1002⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,⟨(R Z1184 u32 32),Z4114,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R Z1878 u5 5) u53 53),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1347 u59 59) u155 155),(R Z2060 u100 100),(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2889,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z902,Z3965,Z902,Z902⟩,Z1550,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z408 65),(R (R Z3259 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1705,(R u112 Z2415 112)⟩,⟨⟨Z576,Z3495,Z576,Z576⟩,⟨(R u57 Z1225 57),Z4136,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2580⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1413 96),(R u121 Z2104 121),Z2767⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2910,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z949 u91 91),Z3983,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1616 96),(R Z2325 u125 125)⟩,⟨⟨Z448,(R u96 Z3305 96),Z448,Z448⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,(R u112 Z2467 112)⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,⟨Z1275,Z4165,Z1275,Z1275⟩,Z1952,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1453 u61 61) u157 157),Z2147,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2835 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z846,Z3932,Z846,Z846⟩,Z1490,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z987,Z4009,Z987,Z987⟩,(R u96 Z1638 96),Z2361⟩,⟨⟨Z490,Z3376,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2684⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,(R Z3949 u91 91),Z880,Z880⟩,(R u96 Z1519 96),(R u112 Z2256 112)⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4028,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3427,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u96 Z1191 96),Z4120,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1883,Z2547⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1378,(R u57 Z2072 57),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2895,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z911,Z3971,Z911,Z911⟩,(R Z1557 u32 32),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z421,Z3292,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4047,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,Z2420⟩,⟨⟨Z580,Z3506,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4147,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1417,Z2112,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2928 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z954,Z3987,Z954,Z954⟩,(R u96 Z1620 96),Z2329⟩,⟨⟨Z454,(R u112 (R u96 Z3309 96) 112),Z454,Z454⟩,⟨Z1105,(R Z4067 u91 91),Z1105,Z1105⟩,Z1754,(R u112 Z2472 112)⟩,⟨⟨Z619,Z3606,Z619,Z619⟩,Z1283,(R u7 Z1968 7),Z2627⟩,⟨⟨(R u1 Z804 1),(R Z3910 u91 91),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1459,Z2158,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2812,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R Z2167 u122 122)⟩,⟨⟨(R u7 Z294 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z972 u148 148),Z3994,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1626 96),Z2339⟩,⟨⟨Z466,Z3320,Z466,Z466⟩,⟨(R u7 Z1120 7),(R Z4074 u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1772,(R u112 Z2477 112)⟩,⟨⟨(R Z632 u69 69),Z3632,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1977 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨Z35,Z2840,Z35,Z35⟩,⟨Z858,Z3937,Z858,Z858⟩,(R Z1505 u32 32),Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z993,Z4014,Z993,Z993⟩,(R u1 Z1649 1),(R u112 Z2367 112)⟩,⟨⟨Z507,Z3385,Z507,Z507⟩,⟨(R u71 Z1155 71),(R Z4106 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2511 u53 53)⟩,⟨⟨(R u70 Z673 70),Z3692,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1333,Z2023,(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,(R Z3956 u100 100),Z892,Z892⟩,Z1526,(R u112 Z2268 112)⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1037 117),(R Z4033 u91 91),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1693,(R Z2406 u48 48)⟩,⟨⟨Z563,Z3469,Z563,Z563⟩,⟨Z1202,Z4126,Z1202,Z1202⟩,(R u117 Z1892 117),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3813,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R u57 Z2081 57),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2901,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3976,Z924,Z924⟩,(R u96 Z1569 96),Z2309⟩,⟨⟨Z434,(R u96 Z3297 96),Z434,Z434⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2427⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨(R u121 Z1252 121),Z4154,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u112 Z772 112),Z3899,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1425 u91 91),Z2135,(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),Z2181⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3097,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z3998,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1630 96),(R Z2352 u48 48)⟩,⟨⟨Z472,Z3328,Z472,Z472⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,(R u112 Z2482 112)⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1301,(R u71 Z1991 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2845 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z3942,Z868,Z868⟩,(R u96 Z1511 96),(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3204,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z4018,Z999,Z999⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨(R Z525 u91 91),Z3412,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1167,(R Z4111 u100 100),Z1167,Z1167⟩,Z1863,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z679 70),Z3743,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1344 u59 59) u155 155),Z2040,(R u117 Z2727 117)⟩⟩,⟨⟨⟨Z162,Z2886,Z162,Z162⟩,⟨Z897,Z3960,Z897,Z897⟩,Z1546,Z2280⟩,⟨⟨(R u65 Z402 65),Z3247,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u117 Z1045 117),Z4038,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1699,(R u112 Z2412 112)⟩,⟨⟨Z569,Z3488,Z569,Z569⟩,⟨Z1216,Z4131,Z1216,Z1216⟩,(R u6 Z1912 6),Z2573⟩,⟨⟨(R u71 Z723 71),Z3820,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1396 u32 32),(R u121 Z2098 121),Z2764⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2907,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3980,Z937,Z937⟩,(R Z1586 u91 91),Z2317⟩,⟨⟨Z443,(R u112 Z3302 112),Z443,Z443⟩,⟨(R u70 Z1093 70),Z4059,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,(R u112 Z2464 112)⟩,⟨⟨Z607,Z3550,Z607,Z607⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u70 Z1949 70),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3903,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2832 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3927,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1486,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z308 71),(R (R Z3101 u122 122) u123 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z983,Z4004,Z983,Z983⟩,(R u96 Z1635 96),(R u112 Z2358 112)⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u100 100),(R u112 Z2486 112)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R u71 Z1999 71),Z2678⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2850,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3946,Z875,Z875⟩,Z1516,Z2252⟩,⟨⟨Z368,(R Z3208 u125 125),Z368,Z368⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨Z530,Z3422,Z530,Z530⟩,⟨(R Z1187 u32 32),Z4116,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1879,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1348 u59 59) u155 155),Z2064,(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2890,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z903,Z3966,Z903,Z903⟩,Z1552,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z411 65),(R (R Z3260 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4044,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R u112 Z2416 112)⟩,⟨⟨Z577,Z3500,Z577,Z577⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1414 96),(R u121 Z2106 121),Z2768⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2911,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z950 u91 91),Z3984,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1617 96),(R Z2326 u125 125)⟩,⟨⟨Z450,(R u112 (R u96 Z3306 96) 112),Z450,Z450⟩,⟨(R u70 Z1100 70),(R Z4063 u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R u112 Z2468 112)⟩,⟨⟨Z613,Z3599,Z613,Z613⟩,⟨Z1277,Z4166,Z1277,Z1277⟩,Z1958,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1454 u61 61) u157 157),Z2148,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2836 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3933,Z847,Z847⟩,Z1491,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z3178,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z988,Z4010,Z988,Z988⟩,(R u96 Z1639 96),Z2362⟩,⟨⟨Z493,Z3378,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1320 u122 122),(R u71 Z2004 71),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R Z3950 u91 91),Z882,Z882⟩,(R u96 Z1520 96),Z2259⟩,⟨⟨(R u1 Z377 1),Z3231,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z4029,Z1031,Z1031⟩,(R u65 Z1681 65),Z2398⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3441,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u96 Z1194 96),Z4121,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u117 Z1884 117),Z2548⟩,⟨⟨(R u7 Z701 7),Z3757,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1379,(R u57 Z2074 57),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2896,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z913,Z3972,Z913,Z913⟩,(R Z1558 u32 32),Z2303⟩,⟨⟨Z424,(R u112 Z3293 112),Z424,Z424⟩,⟨(R u6 Z1071 6),(R Z4048 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1718,Z2421⟩,⟨⟨Z590,Z3517,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4149,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1926 u166 166),Z2590⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3895,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1418 96),Z2117,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z957,Z3988,Z957,Z957⟩,(R u96 Z1621 96),Z2334⟩,⟨⟨Z457,(R u112 (R u96 Z3310 96) 112),Z457,Z457⟩,⟨Z1110,(R Z4068 u91 91),Z1110,Z1110⟩,Z1760,(R u112 Z2473 112)⟩,⟨⟨Z622,Z3608,Z622,Z622⟩,Z1286,(R u7 Z1971 7),Z2630⟩,⟨⟨(R u1 Z806 1),Z3911,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,Z2161,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,(R Z2168 u122 122)⟩,⟨⟨(R u7 Z295 7),Z3052,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z3995,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1627 96),Z2346⟩,⟨⟨Z468,Z3321,Z468,Z468⟩,⟨(R u7 Z1122 7),(R Z4075 u91 91),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,(R u112 Z2478 112)⟩,⟨⟨Z633,Z3633,Z633,Z633⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1978 7),Z2643⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2841,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3938,Z860,Z860⟩,(R u96 Z1508 96),(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z995,Z4015,Z995,Z995⟩,(R u1 Z1650 1),(R u112 Z2368 112)⟩,⟨⟨Z513,Z3386,Z513,Z513⟩,⟨(R u71 Z1156 71),(R Z4107 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z674 70),Z3694,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1334,(R Z2033 u48 48),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2882 u52 52) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3957,Z894,Z894⟩,Z1532,(R Z2273 u100 100)⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u117 Z1039 117),Z4034,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1695,(R u112 Z2409 112)⟩,⟨⟨Z564,Z3470,Z564,Z564⟩,⟨(R u96 Z1204 96),Z4128,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u117 Z1895 117),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R u57 Z2083 57),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3977,Z925,Z925⟩,(R u96 Z1570 96),Z2311⟩,⟨⟨Z437,(R u112 Z3298 112),Z437,Z437⟩,⟨(R u70 Z1086 70),Z4054,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1741 u100 100),Z2434⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4155,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),Z2607⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3900,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1428,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),Z2183⟩,⟨⟨(R u71 Z301 71),Z3098,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z4001,Z978,Z978⟩,(R u96 Z1631 96),(R Z2353 u48 48)⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4080,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1794 u100 100),(R u112 Z2483 112)⟩,⟨⟨(R u6 Z644 6),Z3642,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1303,(R u71 Z1993 71),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2846 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z870,Z3943,Z870,Z870⟩,Z1512,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,(R Z4020 u100 100),Z1000,Z1000⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨(R Z526 u91 91),Z3413,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1170,(R Z4112 u100 100),Z1170,Z1170⟩,(R (R Z1875 u5 5) u53 53),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z682,Z3745,Z682,Z682⟩,(R (R Z1345 u59 59) u155 155),(R u112 Z2045 112),(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z163,Z2887,Z163,Z163⟩,⟨Z898,Z3961,Z898,Z898⟩,Z1547,Z2283⟩,⟨⟨(R u65 Z403 65),Z3257,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u117 Z1048 117),Z4039,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1701,(R u112 Z2413 112)⟩,⟨⟨Z574,Z3489,Z574,Z574⟩,⟨(R u57 Z1220 57),Z4133,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1915 6),Z2577⟩,⟨⟨(R u71 Z726 71),Z3821,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1400 u32 32),(R u121 Z2100 121),Z2765⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2908,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z945 u91 91),Z3981,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1614 96),Z2320⟩,⟨⟨Z446,(R u96 Z3303 96),Z446,Z446⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1745 u100 100),(R u112 Z2465 112)⟩,⟨⟨Z609,Z3585,Z609,Z609⟩,⟨Z1270,Z4163,Z1270,Z1270⟩,(R u70 Z1950 70),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3904,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2833 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3928,Z840,Z840⟩,Z1487,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),(R (R Z3102 u122 122) u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z984,Z4007,Z984,Z984⟩,(R u96 Z1636 96),(R u112 Z2359 112)⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4086,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R u112 Z2487 112)⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2680⟩⟩,⟨⟨⟨Z88,Z2857,Z88,Z88⟩,⟨Z876,Z3947,Z876,Z876⟩,Z1517,Z2253⟩,⟨⟨(R u1 Z370 1),(R (R Z3209 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,(R u65 Z1675 65),Z2394⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3424,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨(R Z1189 u32 32),Z4117,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1880,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u7 Z695 7),Z3752,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1375,(R u57 Z2067 57),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2891,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z905,Z3967,Z905,Z905⟩,Z1553,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z412 65),(R Z3261 u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1065 6),Z4045,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,(R u112 Z2418 112)⟩,⟨⟨Z578,Z3501,Z578,Z578⟩,⟨(R u57 Z1229 57),Z4138,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,(R u121 Z2107 121),Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2926 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,(R Z3985 u91 91),Z951,Z951⟩,(R u96 Z1618 96),(R Z2327 u125 125)⟩,⟨⟨Z451,(R u112 Z3307 112),Z451,Z451⟩,⟨(R u70 Z1102 70),(R (R Z4065 u91 91) u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,(R u112 Z2470 112)⟩,⟨⟨Z616,Z3602,Z616,Z616⟩,⟨Z1280,Z4167,Z1280,Z1280⟩,(R u7 Z1965 7),Z2623⟩,⟨⟨(R u1 Z800 1),Z3908,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1456,Z2154,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3934,Z849,Z849⟩,Z1499,Z2201⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z989,Z4011,Z989,Z989⟩,Z1640,Z2363⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,⟨(R u71 Z1150 71),(R Z4102 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3689,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),Z2005,Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2869,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3951,Z884,Z884⟩,(R u96 Z1522 96),(R u112 Z2261 112)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,(R u65 Z1682 65),Z2399⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3443,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1196,Z4122,Z1196,Z1196⟩,(R u117 Z1886 117),Z2551⟩,⟨⟨(R u7 Z703 7),Z3767,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1383,(R u57 Z2076 57),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2897,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z916,Z3973,Z916,Z916⟩,(R u96 Z1562 96),Z2304⟩,⟨⟨Z425,(R u96 Z3294 96),Z425,Z425⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2422⟩,⟨⟨Z592,Z3519,Z592,Z592⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u96 Z768 96),Z3896,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1419 96),Z2122,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z962,(R Z3991 u100 100),Z962,Z962⟩,(R u96 Z1622 96),Z2335⟩,⟨⟨Z459,Z3317,Z459,Z459⟩,⟨(R u7 Z1113 7),(R Z4070 u91 91),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,(R u112 Z2474 112)⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),Z2632⟩,⟨⟨(R u1 Z808 1),Z3912,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R Z2164 u122 122),Z2805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
