import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 14630838362) (lf 1351717) (lf 1351717)) (lf 141300197744829) (lf 139103322218701)) (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 1603340847750594628)) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 126458870415456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6375989323) (lf 130307900350669)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 5570617367) (lf 811059))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 11275477032) (lf 125905692598437) (lf 125905692598437)) (lf 7121298999747529801888) (lf 6376087631)) (node (node (lf 927837191354318982) (lf 3277113) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 1477220814650114056) (lf 61029808365607)) (node (node (lf 31338296188951) (lf 3375457) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538930286613) (lf 16913350780) (lf 33538930286613) (lf 33538930286613)) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 52233044189211) (lf 136904768684216))) (node (node (node (lf 1122439) (lf 3162391) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 15302008932) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 53332555735073)) (node (node (lf 3422740499) (lf 3457347) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 15033958496) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 128108608659625)) (node (node (lf 119309428072601) (lf 3424615) (lf 119309428072601) (lf 119309428072601)) (lf 846777897163456660) (lf 1080987069898653840) (lf 1080995317913600174)) (node (node (lf 1318945) (lf 14630821978) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 53332555817045) (lf 1711436585126035516))) (node (node (node (lf 368669) (lf 3211553) (lf 368669) (lf 368669)) (node (lf 10920724719606218145828) (lf 116558433779736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926681115941660810297348) (lf 8302034753247350751392)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 1941613)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 1405154423310975000) (lf 1531274456545771540) (lf 132507192074449)) (node (node (lf 8264866511433774596240) (lf 1187847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 105180088500219139439820828) (lf 141304224686273)))) (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 106115691323553) (lf 8265136760400524181660)) (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 136350717116456) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 98531217785703672605851654) (lf 1603340847750348836)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 132507057823917)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 188021991850006) (lf 3080313))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 12483436602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 50032947060803) (lf 1612345298024710182)) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782372) (lf 53331750395977) (lf 7449927759)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 12765570287955625000986) (lf 2072763))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 1917073) (lf 11745419427) (lf 11745419427)) (lf 42336097181763) (lf 1585320401457250336)) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 16107700336) (lf 7449468971) (lf 7449468971)) (lf 5436448843) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 3244397) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819161239) (lf 5704933395) (lf 62129856946257)) (node (node (lf 10625756950164884652048) (lf 15301910628) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399665309) (lf 51133398294605) (lf 16980353213))) (node (node (node (lf 1286289) (lf 3227941) (lf 1286289) (lf 1286289)) (node (lf 10920724719606218129416) (lf 126454038577176) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377182403) (lf 9445746396616225063072)) (node (node (lf 83418980732527781374738436) (lf 3457357) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 15705210964) (lf 62125695688745) (lf 62125695688745)) (lf 14832771277) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 3473779) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 121510599237829) (lf 132507057856689)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 1432179320012783646) (lf 123709890978005) (lf 141303956119745)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557171361) (lf 1826911)) (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 12080185396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 126457663250566) (lf 130307497435301)) (node (node (lf 10268893331) (lf 3391835) (lf 10268893331) (lf 10268893331)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 139104127590573)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 34638710399027) (lf 123709622493337) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 1187912) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 1450129) (lf 3309885) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 1486237360156401730) (lf 128108608413863)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608667668) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 14967087323) (lf 138554170359994))) (node (node (node (lf 684626317392527492) (lf 3490073) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 16644186232) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 123709890961617)) (node (node (lf 84672462880915) (lf 3342663) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702699) (lf 14630469704) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 1117024664621465828)) (node (node (lf 32437673631771) (lf 3211631) (lf 32437673631771) (lf 32437673631771)) (lf 12349390998) (lf 6107586627) (lf 1657386792662171728)) (node (node (lf 106113677910169) (lf 1917061) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472877) (lf 68725718605853) (lf 901182))) (node (node (node (lf 1417349) (lf 3309863) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276495052932) (lf 6913024067)) (node (node (lf 117108257235091) (lf 3211601) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914660876304) (lf 123159932829786) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906611405) (lf 13429788193594314358828)) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (lf 16711688377) (lf 120960776315076) (lf 132506789224625)) (node (node (lf 3422871587) (lf 12482723847) (lf 3422871587) (lf 3422871587)) (lf 12953575599) (lf 121510733455565) (lf 1157563659344150720)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 16912539772) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728417) (lf 794719)) (node (node (lf 1695879) (lf 3522869) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 129757741613220)) (node (node (lf 1253401) (lf 3195229) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 136354877866086) (lf 33538661834789) (lf 33538661834789)) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 8117414157133615939732) (lf 1106053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115739) (lf 123159866671256) (lf 136904835801273))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 14630920282) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6644359235) (lf 122610177917086)) (node (node (lf 1812111379) (lf 3277119) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 119307817394327) (lf 3457381) (lf 119307817394327) (lf 119307817394327)) (lf 103366442524836) (lf 132506252353743) (lf 131407411994831)) (node (node (lf 12819095707) (lf 1089608) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 14967070875) (lf 208915598770236))) (node (node (node (lf 630801) (lf 3244315) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 98966247473176) (lf 31339370061861) (lf 31339370061861)) (lf 55531042054213) (lf 141302345474209)) (node (node (lf 29139004465171) (lf 3457353) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 1917000) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 1117024664621449384)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 51132995624981) (lf 1657386792527724592)) (node (node (lf 123705863938201) (lf 16644087928) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 68725987057741) (lf 141304224751857))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 11274879016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 43435608825923) (lf 59930162520133)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 131956025983066) (lf 106114751766697) (lf 106114751766697)) (lf 5436465223) (lf 139104396091627)) (node (node (lf 2214830101) (lf 3473785) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 120960574849172) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 589831) (lf 11208532131) (lf 11208532131)) (lf 864796144299262110) (lf 139103053766813) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 15033171975) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389105) (lf 139103322218653)) (node (node (lf 253959) (lf 3244331) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 6912811079) (lf 1603340847750594596)) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855234388183685070992) (lf 15705309280) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731147) (lf 130307900350637)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 6375923735) (lf 679987))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 12080021521) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 778331)) (node (node (lf 1187857) (lf 3309881) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 31337759301641) (lf 3408225) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638464533) (lf 136355548954736) (lf 31339638464533) (lf 31339638464533)) (lf 1712209) (lf 62129856897071)) (node (node (lf 2080595991) (lf 10200743941) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 51133398278171) (lf 1153058409375531192))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 15435874321) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 1585320401457348688)) (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 15302393956) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308711) (lf 696403) (lf 1080995317645164718)) (node (node (lf 53328528793625) (lf 15033171973) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187741) (lf 53332555817037) (lf 17249050861))) (node (node (node (lf 630813) (lf 3277089) (lf 630813) (lf 630813)) (node (lf 10920688686960707141640) (lf 119856968712216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926681115943859833552900) (lf 9445746397716005191840)) (node (node (lf 46732801155093) (lf 3244363) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 68727060930661)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 1405189058262794264) (lf 1531270608053633044) (lf 132507192074417)) (node (node (lf 8265006124671624773776) (lf 1187975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 105181121531399715726983196) (lf 141304224555201)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1916935) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744817) (lf 9298167940976811278492)) (node (node (lf 647199) (lf 3211569) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 138549740404776) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 1677910035) (lf 3490135) (lf 1677910035) (lf 1677910035)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 139104396091597)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 188022797156374) (lf 25233924152))) (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 1572881) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602263833815416992) (lf 778319)) (node (node (lf 663569) (lf 3506491) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 50033081278531) (lf 1612349146650951718)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608782356) (lf 62127843418185) (lf 7449927727)) (node (node (lf 6375596055) (lf 12080021509) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 12765570287955624935450) (lf 1925339))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515811) (lf 16107044881) (lf 15503515811) (lf 15503515811)) (lf 46734143692867) (lf 1585320401323032608)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 16644571256) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954029718) (lf 745555) (lf 62129856946225)) (node (node (lf 88521357631641) (lf 15435874309) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138605) (lf 68725718605909) (lf 1153060608667254972))) (node (node (node (lf 1417361) (lf 3309861) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 15704719384) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 83418980840616371454885892) (lf 3359055) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 121510599237781) (lf 141303419347121)) (node (node (lf 3422855203) (lf 11275395112) (lf 3422855203) (lf 3422855203)) (lf 12953575611) (lf 123709890977997) (lf 141303419248833)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728441) (lf 6510338139)) (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 116560312827956) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 129757943210180)) (node (node (lf 10671562903) (lf 3440987) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 136903762026649) (lf 141303956185305))) (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 14227767313) (lf 25841275035683) (lf 25841275035683)) (lf 5570601027) (lf 123160269373646)) (node (node (lf 1712273) (lf 3162431) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 15704997946) (lf 12684992677) (lf 12684992677)) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 84122774184073) (lf 3375461) (lf 84122774184073) (lf 84122774184073)) (lf 101716973625493) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 12819112095) (lf 1572869) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 14832853195) (lf 2072701))) (node (node (node (lf 756683911430455428) (lf 3522841) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174565) (lf 16912449553) (lf 31338833174565) (lf 31338833174565)) (lf 55531042021443) (lf 141302345474265)) (node (node (lf 1220629) (lf 3375433) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 15033172040) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 1080992019110461608)) (node (node (lf 32437539397651) (lf 3285391) (lf 32437539397651) (lf 32437539397651)) (lf 104465954029718) (lf 6107586579) (lf 1657386792662171696)) (node (node (lf 123705863954585) (lf 16107044869) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472861) (lf 53332555767885) (lf 770110))) (node (node (node (lf 1679493) (lf 3375401) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 98967321215016) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3293521) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 125358956118106) (lf 106114751783081) (lf 106114751783081)) (lf 8707854109071898132676) (lf 13429734148748914294828)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 6644097059) (lf 12483354682) (lf 6644097059) (lf 6644097059)) (lf 12953575583) (lf 139103053766869) (lf 1157563658807279808)))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 10200743953) (lf 125905692565667) (lf 125905692565667)) (lf 106115288670369) (lf 6510338079)) (node (node (lf 1433759) (lf 3178809) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 126455917625396) (lf 7315234859) (lf 7315234859)) (lf 1477224663142154308) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3277149) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 136354006204568) (lf 140754200363224))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 15033171985) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6644392003) (lf 1843297)) (node (node (lf 3422724115) (lf 3309887) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 1572936) (lf 1433647) (lf 1433647)) (lf 129206375243971) (lf 130857387475110)) (node (node (lf 119307280507017) (lf 3506533) (lf 119307280507017) (lf 119307280507017)) (lf 103366442524820) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 12819095703) (lf 14227767301) (lf 12819095703) (lf 12819095703)) (lf 11658617006051033448476) (lf 14698504347) (lf 208915598639164))) (node (node (node (lf 237573) (lf 3277083) (lf 237573) (lf 237573)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 55531042086981) (lf 141302345441489)) (node (node (lf 46731190509587) (lf 3490121) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 16107044936) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 16040960235)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 46734814781461) (lf 141303419363565)) (node (node (lf 123708011454621) (lf 16912449541) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 68725987057693) (lf 141304224751841))) (node (node (node (lf 918828892453732484) (lf 3506473) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4899528771) (lf 59930162520101)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (lf 6376005711) (lf 132507057873101)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 990910679573102740) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 14227767303) (lf 11476967587) (lf 11476967587)) (lf 106115691421881) (lf 123709890928845) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 15301640199) (lf 55528088969251) (lf 55528088969251)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 385031) (lf 3260715) (lf 385031) (lf 385031)) (node (lf 32438613270563) (lf 15704850472) (lf 32438613270563) (lf 32438613270563)) (lf 6912794691) (lf 1603336999258325028)) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 131956428636256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319) (lf 139104396091621)) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288604825) (lf 188022797254726) (lf 203416228479026))) (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 12080783412) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 6376087583)) (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 12886425658) (lf 7315234853) (lf 7315234853)) (lf 1477224663142137864) (lf 1612349146651181126)) (node (node (lf 31338296188949) (lf 3440993) (lf 31338296188949) (lf 31338296188949)) (node (lf 33538661720085) (lf 138554572243056) (lf 33538661720085) (lf 33538661720085)) (lf 53331750412361) (lf 7584211023)) (node (node (lf 4228112411) (lf 10201636888) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 52232909905947) (lf 2072811))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 1585320401457348640)) (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 15436611686) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 7969714099905612644488) (lf 3506535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308695) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 53328528777241) (lf 15033475168) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 68725987057755) (lf 17249050845))) (node (node (node (lf 630829) (lf 3293473) (lf 630829) (lf 630829)) (node (lf 10920724715757726105608) (lf 123155503644696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111747289283) (lf 9445746397716005126304)) (node (node (lf 46732801187861) (lf 3260747) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 62129722662989)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 12953526453) (lf 12544200348022960848916) (lf 132507191877809)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 105181121531399715726917660) (lf 141303956250849)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1917063) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744801) (lf 9298154428528259072156)) (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 113263053914246) (lf 130307766132901)) (node (node (lf 2080579607) (lf 3539287) (lf 2080579607) (lf 2080579607)) (node (lf 3557187603) (lf 15705342052) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 139104396091565)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 9150449853405299277976) (lf 1540282755110715414) (lf 25233924152))) (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 1573009) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 778271)) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 1486230763086635074) (lf 131407277777095)) (node (node (lf 10330428900450345598984) (lf 3195235) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363446580124630417428) (lf 62128917192781) (lf 13503521126143398363182)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 12765561280206010400794) (lf 1925307))) (node (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503581351) (lf 16107315312) (lf 15503581351) (lf 15503581351)) (lf 55530236715075) (lf 141302345490649)) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 16913006716) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12752191654) (lf 680003) (lf 62129856716849)) (node (node (lf 106113677910173) (lf 15436128358) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 51133398294557) (lf 7449862207))) (node (node (node (lf 1679505) (lf 3211559) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 131951596797976) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 6778806339)) (node (node (lf 86321931657363) (lf 3457359) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 136353669906516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832738501) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526441) (lf 119311307415701) (lf 132507057660081)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 106115691405487) (lf 139103322218715) (lf 1157563659344281824)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 106115557105825) (lf 6510338139)) (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 119858847760436) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 129757943210148)) (node (node (lf 10671546515) (lf 3490139) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579237) (lf 15705358438) (lf 31339638579237) (lf 31339638579237)) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 136904298930329) (lf 141303956185273))) (node (node (node (lf 1351813) (lf 3358995) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 14228267092) (lf 56627600613411) (lf 56627600613411)) (lf 6644342851) (lf 123160269373598)) (node (node (lf 1204243) (lf 3211583) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 101715094462613) (lf 3391845) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 101553901350691461298487312) (lf 132507192058063)) (node (node (lf 14966595743) (lf 1572997) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 14832853147) (lf 68726792364093))) (node (node (node (lf 237585) (lf 3162395) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 16912621692) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 123709890961569)) (node (node (lf 29138736029715) (lf 3408201) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 15301640264) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 1117020816129425576)) (node (node (lf 50031738724379) (lf 3309935) (lf 50031738724379) (lf 50031738724379)) (lf 12752044182) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 123708011454623) (lf 16107217008) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 68725987057749) (lf 7382745150))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 102265856147496) (lf 128104984289445) (lf 128104984289445)) (lf 1026937276964839556) (lf 13060754226330580041762)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (lf 1695823) (lf 13429788193594314162220)) (node (node (lf 4093878299) (lf 3424633) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 120960776315028) (lf 9445818464107210014896)) (node (node (lf 3422904355) (lf 1572871) (lf 3422904355) (lf 3422904355)) (lf 12819325103) (lf 121510733455517) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 10201735192) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695665) (lf 6510338127)) (node (node (lf 1695903) (lf 3211577) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 15704948788) (lf 3288703013) (lf 3288703013)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 13745439023113) (lf 3342685) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140480991253) (lf 16108044400) (lf 29140480991253) (lf 29140480991253)) (lf 16040714439) (lf 1957999)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 32439015923739) (lf 136354476007576) (lf 140754200363192))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 15033573472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 97322144410151951708749891) (lf 53332690051153)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 14228652116) (lf 3288719403) (lf 3288719403)) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 101715631349909) (lf 3359079) (lf 101715631349909) (lf 101715631349909)) (lf 101167217803412) (lf 1008921229322190992) (lf 1080995317913796814)) (node (node (lf 14966579351) (lf 14228168788) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 999920078253801626) (lf 1711436585126035516))) (node (node (node (lf 368645) (lf 3490077) (lf 368645) (lf 368645)) (node (lf 31338833158153) (lf 12886147096) (lf 31338833158153) (lf 31338833158153)) (lf 97926090784102505085681668) (lf 123709622460577)) (node (node (lf 46732801122323) (lf 3539273) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 16643981384) (lf 16040452267) (lf 16040452267)) (lf 100344827939109294114947140) (lf 15906726059)) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 123708011454617) (lf 16912523388) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 68725718556749) (lf 141304224751809))) (node (node (node (lf 253969) (lf 3522857) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 55531981545509)) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 138553095848026) (lf 132504104607917) (lf 132504104607917)) (lf 7449747535) (lf 132507057873069)) (node (node (lf 6241394717) (lf 3539321) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 6376022087) (lf 9445818463007429755056)) (node (node (lf 11476983971) (lf 14228185172) (lf 11476983971) (lf 11476983971)) (lf 106115691421873) (lf 139103322218709) (lf 3227907))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 15435874311) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 647175) (lf 3309867) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6912860231) (lf 13134568224772871192612)) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855301943827497287824) (lf 136354475212896) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449731143) (lf 132507057823949)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 188022797254678) (lf 2039929))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 6376087631)) (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 12482838586) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 1612349146651181094)) (node (node (lf 10330320810210796666888) (lf 3473761) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 93089501971846011145191444) (lf 138555109113976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 62128917192783) (lf 7584210991)) (node (node (lf 6375596059) (lf 11274616837) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 2072795))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 1916945) (lf 15503532199) (lf 15503532199)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 5570256915) (lf 3227973) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 1917120) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 136904835915945)) (node (node (lf 7969822190145161576596) (lf 3539303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416508055) (lf 5704933443) (lf 1974385)) (node (node (lf 10625473221738958618640) (lf 15301640197) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 53332555816989) (lf 16980484285))) (node (node (node (lf 9887797121271134814212) (lf 3195173) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145800) (lf 125354526933016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 62129722662957)) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 1531274456545656852) (lf 132507057856721)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 105181121517887267174711324) (lf 141303956250817)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171377) (lf 9298167940976408625308)) (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 12886376500) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 126457193447558) (lf 128108474179749)) (node (node (lf 10256524826167014998022) (lf 3359067) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 139104127590605)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 136904298930389) (lf 25233924152))) (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 589841) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 1319057) (lf 3277117) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 1486237360290627659) (lf 131407277777063)) (node (node (lf 10330428900450345582600) (lf 3228003) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464594523139899412) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 12765570287405265141786) (lf 1794235))) (node (node (node (lf 79791760533807327459983364) (lf 3473689) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 16643981329) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 14227767368) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 136905372803241)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 12752191638) (lf 679955) (lf 62129722499121)) (node (node (lf 123705863954589) (lf 1916933) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 68725718605901) (lf 901214))) (node (node (node (lf 1286277) (lf 3227943) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 136349643374616) (lf 128104984289447) (lf 128104984289447)) (lf 1026932878448541828) (lf 6778806307)) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 138552693194836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 121510330671253) (lf 141303419314385)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 123709890977949) (lf 1157563659344281792)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 16912449543) (lf 125905424130211) (lf 125905424130211)) (lf 141300197728433) (lf 6510338127)) (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 127558718357668)) (node (node (lf 711652314142883974) (lf 3178845) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579221) (lf 131956831289446) (lf 31339638579221) (lf 31339638579221)) (lf 14966972619) (lf 8855504637150434525356)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 33539064422427) (lf 136354476007636) (lf 141303956054201))) (node (node (node (lf 1613957) (lf 3522835) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 14630469649) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 123160269275294)) (node (node (lf 1543675923) (lf 3244351) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 119307280507029) (lf 3424613) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 10671579287) (lf 589829) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 14967070923) (lf 208915598770268))) (node (node (node (lf 368657) (lf 3195163) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 92369177608216) (lf 31338833174537) (lf 31338833174537)) (lf 55530505183301) (lf 123709890896033)) (node (node (lf 46730922074131) (lf 3424585) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 15435874376) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 1117024664621465768)) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 51132995625029) (lf 1657386792661942320)) (node (node (lf 106113677893785) (lf 16643981317) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 53332555767837) (lf 7382745150))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 12886278184) (lf 128104447385737) (lf 128104447385737)) (lf 1630279) (lf 1876069)) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 15705260122) (lf 132504104607919) (lf 132504104607919)) (lf 5436465227) (lf 132507057873125)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 6644129827) (lf 1572999) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 139103053766861) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 141300197695649) (lf 6510338079)) (node (node (lf 1695919) (lf 3227961) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 12101424440460528091144) (lf 61029808365639)) (node (node (lf 18143619768329) (lf 3318163) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538930286629) (lf 16644915320) (lf 33538930286629) (lf 33538930286629)) (lf 16040845519) (lf 7584211047)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 1794139) (lf 140754200232120))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 15301640209) (lf 11342766243) (lf 11342766243)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 14631305306) (lf 3288719399) (lf 3288719399)) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 119307817394325) (lf 3408231) (lf 119307817394325) (lf 119307817394325)) (lf 103366241058964) (lf 1080978823360118928) (lf 1080995317913796782)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 630789) (lf 3178785) (lf 630789) (lf 630789)) (node (lf 89462576903014139050622984) (lf 10201137176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681079912863791333380) (lf 9445746397716005191888)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 16912449608) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 3457393) (lf 87421711769747) (lf 87421711769747)) (lf 66524279021593) (lf 1531274456545771588) (lf 132507192107185)) (node (node (lf 7084274890716363292816) (lf 139271) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 68725718556701) (lf 141304224686305))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302198343) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607913) (lf 125359358771296) (lf 132504104607913) (lf 132504104607913)) (lf 5302214727) (lf 139104127639781)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 6376022039) (lf 811091)) (node (node (lf 93469629776035) (lf 14630469639) (lf 93469629776035) (lf 93469629776035)) (lf 106115691421857) (lf 123709890928797) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x311616f80a0988720344924c418d861e6a61fc36b0f3d30f630e8c3b8c9230e627e87ce986f0df43cf4c35825e30ce428881112f61e32618c987112130be29789d2985b2354615c987126930a6386807a984f25ec612c92b10a1308e3c58c21901a25d242ac97f10a92fee3e985090fa1215e047815d10560e464c08856800b068c0848121000a07045fd89c30722307e1f18c18983b00bc016802904ca26dc4d384a109062fcc4e54c1b8dc62dba60cc6190fa5305e23484b308890e464d9839113ae2ffe1b8834e872326cc4e1839100b600045ff815b10ae1fec45a86190fa61f3c16783e897ff276c3c68973101622440168b7517ae26aa1c8c391182226ac5ff8bca8723016c4cd802d005600044c987e10f1a274c4b98619101622443e987cf059e1c94047882b17ae1fec4d58857065a0cc41c8815a97f7070402d899b000218ec0e4885f0fee21540ad815d17f630563118c0d87c61f4a5fdc9b3005a00ac60689d706e21fa45fc842513560eac5fd833098271c943e74c0d981a26ca608c3cf06ca1092607c2ff08513036016802b17ae26ac1848bc89817097c4d34c098c461f4a603c7270fa13016017802b17f92ffe1848bfe980712844d38483048e272a600c46b00f52ffe3d489ae97f700bc0158897102223fc5fd89a706ea1e7c2c789bb17fb150c2b14bfb9122202c43a802d005209925fcc36b069d2fde407887897eb11942b847118e2201ea5f9c6c717e30e1c3ce4bef8baa159a5f6c72917d718743e74be983f60a3a5f3c6110f9d2f963dd8be392e62f864c3898497bf202c4c287ba97bb1fa43cd4b89805e00ac5c44bdb86fa1e725ecc6150fa52f5e1b2834e97ab269c5c3c02d00522e0e5c382648e431c8443c48859336264c3e987d10a122f5a1a5c6110fa508ee17f842a800b04240d18121000a269c118823b13ae0dd41a8423b8476269c118805b000600044c983e3059608e443687fb10ae056c1cc8393170626ac1b3834a8477269c118805b000600044c98bd5110a08ec43687fb178e215c4d5830902b522165ea87830f1e25c440a893d12061e04442805b133600044c98bc713560c240ad88570ff61f444158bd78e56023a44cc81311312f565e58bc713552f4e1c382ff04fd2f4647c880b179f25cc3c64bcd87a201ea5e5c02d00562f263c78973130e22441964bc786ce0d425e2c5631787204447f4bc1926a1a125dfc7dd0f3d2ef63428bbb8ac62ee649c896111f92ede2b18bb5865a2ece47f8bb19256225a5d7c8d5175b261c47c4bab87021e825d4cb5111292e9e38f87d0974b1b8c4e34b9b96e625c25cbcb5b0f1d2e164ba897712b92ca62e287ba90df120435248038cd61a123ffc8d90e4325844bc432792de21ba143c7dd00bb0dc43ce4005850e08c409081a30212016c4cd802d005200044c9800513ae0c9c13488751016224439089af02b6017442b835509ea1fec1f1882b011e0b343e8472196f62e844d544b186120cb2193c23117360afc5bd89ab00b6266c00089930962023c41587fb10ae056c1848b99064e1a8e1cf8621902a229202ec05d06a912c627a89b3133a26541b8835307e60fc40504005824200b40148005172d01764ce899507ee0fd40504005857e04840d1805b1336000c0008993000a023c414882b105a1fdc3fd87ff10be215c437879102ba08f44b888151206152c02d899b0392184c2c286a30f9d00160d18621170a0afc0d1805f00ba016c4cd8005000223ac4818b7d02ba215442d87f71006217c44488e503920bbc39084b11651188615f805b000600044c9823d10da1fec42b879102ba25c42a58621102a240c5d1c5850a0e1f3a5d0c309173f00b4015832c973b0dc43cf4b9b87c60d4c1b889b297330b9c0e083ab076226cc4ed83710fba10aa5cbc269170f2e1c43c4b958942233c43d4b938d7e1e6a5c5c4a1119f204446d4885890e161428486a4873b1c743e8439b86fa0e5e3f3879c858b20b44b788ce850f068c1628287072e0e741cd82310242042402e805b1336000c0008993110a05745c58327102a240c5be8b91811e20ac3fd888105112e3e4db8b8d890612825bec54b0c42121c2c24327805a00ac4478971064e2df44d54b8b858a266c0018993047a21bc3ff882d011e18843e94b898a8a158a5c3c80f12f21e3a5c2c81512e21e3a5c1c02d00560c9c5c0c78f16b32d644484b7f879e10aa442c2c500ba000c42d8803110a0a225becb7b0f22275a5bdc36b06a12de63f2879a850f017402d80030002056c143885b16ef254c4424b7586120ec41944b73932224f25b8c4590d092dbe335868296db1ba4375806696d711ac2b6833f079a2da61e5807a96cf15143c24b6591be25fc4614b638d2e1a54277870900f52d8634b869509de11b25aec51d16b92d7e12086c70d712d7617180a096b724d45acc98712e52d5e4b08942966f2cdc0084b5581a615825a9c2010d312d46407893896972d2c4814b4f89062b4a5a6c7f900212d2e40a88f6967f00441078b3e8bef17dc03d4b49930221825a3c82b168b019c5a1c7fb103d1fd63fa80109683004459fc0670fea25fc40e4b3d905225fc4774b3b88b22b4a59cc4bd08892cde04787f9130220aa59ac82b011d2cce3db8b31901a2622597c963132225c2596c2470d712cae07e85769653121c30b85270a15) (q (ReplayFast.packedGroup 6 0x33561f187d099a702c4057835719a30fac2104ccf997a1eea599cb3312e933362a18ccb81c61582664c4590d01331e1ae878c8fef2eec34047f58fee1fd2662c3e30756109a661c4830b09330659988fa997f25ec5e18560997b308c4c44cbb8f6e324e64989849973038c1954cb788b232d63408cb3966624da658c4590d022ee42af4caf811e1cb4418891f12a9237e071820d06b20cb2239c97f11bd0f7622084e108e50f6e1ee807507b532b60fc83470679317629d8c5c99570db4654c24704fd2f361e98bcc994f13ac2738692994b0db41a64ca389da11b2650c4ed08e5327e1ac8c9d809604ba2fbc5f90bed326e1c281dd0295321e1e7833a9123321c4484c998e3a1f3a64bc2ff084532565ad87889927202c648c9730f11323e610878891b3258446c4c8d8916322e1ce86ba901f236440789790f113216370869298e310fc2b8499584621aea49ccbad12e522961c1879e8963275c45284b10002268c4ca893906ae1e7a617c23106a124e601780291271302e40a89030b0926561ab879c896322944eb84b106ae0424017802d005600a44d987e90fba1f9c4e189db13a6314c4d7830907620cbc448880b11aa31c2258c9ab114a0d5c4eb8001134604244ce8995004e302c3c989b317f22dec258840d00a6052a452c9d7114a30ba639c815127a1aa2617c00113460ddc01780290f3a1e7c49cc59518e626dc4e188f911fa202c40788d5127230bc2524c738b263152452c9d7190a31cc45289ab021226cc3ee87e713b6274c017802d005226dc29784a518a623544d7880b11222dd2644c9890f6d321e4c38874985f2d246174c7380020ddc4d14c4d92ee241a452c9b3189a30dc00089a30212164c2ca89bb138622946394c7996961612630c991120531364d981090fd2270c30c8c7c914b23f440788a4981700044d18383021231e43d0859518992e1e5b9893296931b0c3648851970e272a000c1090002275c428835f06ba269c4d58b4913652e1e63489c696932f1c5eb824707c6318245cc08f07d220bc4a988b8910b088c365869490a300044eb810d0212214243ccb49123121464d9802b00521e344b9897b101620444488851025e21e45c389aa90f31e344bc880f10f226cc02d899b005a00a44c98bd706ca0f8c1a887d30fa23064118862b0392217c3fb8829110a023c4e582c3048e302a640c4830d492e1e5d089af18a60fac1b68355134e08c45c34c6193961e244b9880b126a1f44634871f138e274c4e782230d96315e37b8694987321044bf885e97ab13ec61c4885910a0f8c1aa834f04620d9c5ea4c4f86f2303a11dc3790475300e179842097df00bc0158bee97830efc19c483386f20bfc2104809811e202441948a590f223646014001821200041ab8121114a26cc62789ab06b2269c017802d0f3a315c5f986cd11aa272c4e3880b0cd62f02627c10900020d5c09088a50f3e30744e189b70b1e26ec5fc83e3005e00a460288f9101623546434c1d983e2fe25ccc3b1074122961ab802d005622944d589b30fd21f743f38c531386276c4e989af0c320c241d8832f1122202c4db8923171714bc32448a597f20f8c627474f8c32312a258c02f00521b1c5c54001805200ac0848001190226cc1b88c53135e12c4097874f114a26aa46dc543176d22961b88c53135e0c24016802b00520cb44478891102a202c452887511aa307462b8231134e0d4c13483e317320e823a7c109000232044d98371005200b45eb8b7b0e9e0f8c1188815127a31844d3826511b626da258c02d0056212c427880b101e224443c88d9180612c246dc02f005221ec40888db190f1f4c2c184a099033204642c9c30fd226ca641cc1f069d32064d987dd06e2276c6298619135e320463e89aa990300b418483b116ea223c40a88a5074231fe1f1834e98fb30345eb4c7b90e6099263cc3e317f131de47c8987124531d662188d698e700bc01585670baa17044ed87a7137d31c64db852f094931be1b587a090fb1c1c03d4813902621f2636c6f70eed318e39487ce90ef25dc43b4c35971e1eea002cbbb16e1000600281090002275c63183e3186a0d744d58bd7136531ae37087b898d300bc016880298cf08c41324c658e161c340c6807a98c71f4c31189cf0f5626fa62ec7070ef930a63858c288003042400083e317fe26ca5c7cb3111252e2e4e589b718ba120c5c58944872b2cc447d4001821200141ca8357189e26cc5c78815127a00044d58359134e31863ce8bf30d9e1b344e589b713a6271c2418c5f8e3e2e5633586a4800304245bd82310f3a31744d389b7034600bc01680290fa600042c18b9504c5317611882470d9a272c4db89c718b7120c62cc66b0d512e3e1ab88d30e9e26ac1ac8c57134d1d3e49988d310e600bc016802916f608c43ce8c57134e098c5c789cb0d7e1b0c4db89c713a612943a78688971f00bc0148b8e98af00bc0148bf3171e272a62acc0513753126335871f0d4d0e56014802b025e213c407887911b2300c4d58c491096202c448802d13660dc462989af072a0cb2629c3eb069d314612386b4980700bc016802916f608c41328c03136d313e4d987e9189b30644e1400180b6266c00089930fa61f4431586230586215a61ac02b005230d2258c4b11355312e38f87ce989300b40158029025e0cc4623cc311095) (ReplayFast.packedGroup 6 0x19ac57247f98ff20042464c91f1191388e1768b4380ce2d0c44548c792de231a462c9811189241e4bb89070b0d388623b86b29c3f17143db4985930e26143dc4b3d8a662cf40474e1784462f02708c1af030e07826b5ce110d49240e1b6890315da35ac70d8e1715d63876367879c9c371b343ce4e1786da0d34118824715ce240c5768d6b15ca312449f8987130a385c3ce4e1987561ee270bcae506da0d34137842307560f145778e078dc61ee26b5c36d1c0d24f66b5893c9c2b312c5754e13897e11124a1c54b15c1240e1b6834d048e2b9c1188c5302121e244bc897112c226444a18903159e120c3548e118efe1622707c7530f722f844ad4e0d846204241a94e0b877e108243ec6e10eb11c56384887c8e271c4c03c8714919b25fc4664e098d061a24336845c9c0f1f9c3f48aeb15c6341c60c871f07c62b9c702c2470699380e12583549c03120c6fecdfd0f1137fe3c68dfd9a5e162a6e0c989124a176c6e087ba9bf718b43e94df9891a143c28e87769bef181c302807a9beb1804301807a8827104c200834c87b301dc03c83d89be706fc1fc4b9b8f162e6c3544df1867a0ce40c981029bdf0fcc089834e96c32d846f6c0370d2d32c63358cb09bd71b3c68f496592ca1e126f4c45915a1379e10b8694975f2ebc2504c2d985a1282622c0451889379601980370aed378e5548aa7155634ae2a28d2a96cf11645b3868116a225a26efc20d1bbe35526f0c66b162920a64bf88289bbf2ea41944ddd888213125c3c6a5170e1a0269ec7851a7a16126edc033006e15e240ec0670e5a20744a7c97f129d376618483289773157c5dc86849baf36bc2c24dd588b2126c5d7855e9ba7046c68d4dd184621aa26e7c7ab149134fe3cd8d3f0f3931b605980b10e5e31b26e6c6e31b9923ee4bb88fa9b9b1164660855e9b9729243d5860c9b371d446cd895a9b93160c251480d901a1eda49bc977126d21364bb884c9b8f1f9c61b4d518cd635426b6c6e318be35b43db4dc59312370e4bb88d69b4b02cc05886e11b4a1de26e0c17b0c8936fe1f584269b7b19ac3718cc89b771b8c3db4db988b2159a6dbc3850841366e4c38d9a9b6b08341964db3890636c62c286a51b5f2d5c4844d85816602c438e8d849ae702c405783e31ae536b63718cba9b57188c2c64da9828a28726d3c0b301621b843bb8da58e5e29225f2c3ab17c9368e1f1834c9b3b1afc35a460d9a7602cc30680af00d201b46c1860b0cce36746d0ca510fd228b26cfc7ad145136766c18a3914aa152c31185bf0f1229244b98987130a24443dd85a90fa61eb41c98a289b3726143db4d998a96330a6cbcd2f0f2135f605980b11af936564b0895e9b27120c297849a9b13111c6b2c7891272157a5d8c705016602c43ec8b7f8d921df25b6c6150f9d23fe11188f98d821a5a405c8ff17620caa306cd8900d201b44058a510b1e360c306482d816202bc1be8b7e901728e4311880a905720b4047481f89061622405cd891472152c32989e1014626742df8d650f1a25cc4b88987132223e44c289111206169c2d487cf0fa616142c382cf0a0e06a421b808f1056260440f88e11b2628d42fe8a5510161edc3dd8a4d02ea2db26c9c55f1b23132c2564d8f8d7a1a4a6c6c7a9145135961ab8d890ca635945164d8b8212050a6c4c06900da360c3054d87811e20bc4a98847021d36163bc86f91491360e3d28a489b031b2c5104d7f811e20bc4a98863038d35f638287789a2f0d7c68b8a209af725ec3258929925624a2356c4690d261ab42224d798212162a6bbcd6f0c8935d637086949ae70dc42144d7187621eea6b7cc611241202e05980b10f1625cc40589850f9e1edc38e86e10ef12cce3c586e3166535b65b989829ad726444ac4d69875610826b3c0fd0299359605880af1ac730342144d6196661e2a6afc3b1199d35761f58a289ab719143dd8d5997c2248a6abc0d3088e15da6aac20d16dd354e64c87789aa308343424d4f8dc21a02162c2c5011d35366a38d4b92ea1e226a4c0e30659351e2978642928325dc4a04d45841a0ca45d48b709a87038c6a0ccbf0f1d34fe1bb85989a7b24144c389649697150c24184590b0a2d2c2af4d3b812a02442d886389a73052c50e4c4381a62f4468d4975988625d269bc3ab0f7520461968897102223fc68d4c7998f2346a69ac20d066134ce2418a309a630d7c3c74d2f98c225c2696c0d301c60cec51248158296205408489030b0d34ae22c855e9a531c743bb4d2787560ca2692c5430abd348e1ba8ca89a430dd405880ad1951325664a8b709a3f0e043ce4d1d8c32190a68dc5430ac1346664a86829a2f02c40568d1586ae32a2597c785165e1e3a689c78914a1344612586ba9a1f092c35c4d0d8fc628b249ac78d12e6202c49a86829a17332422c8bba901b262440689370d05342638e8d078c321f3a598cb31126d34161d58d0386d60ce2680c52f0ea133fe297875899fb120c3544cfb816202b4123827899f30f145144cf786ca10aa67ac5bf0af133ce22b868099e3113423d84a099df15343fa4ced8baa1eda675c7df0f9533a6223857899cf151c2a48b4099cb1b0c3ec879c99c7034c19e4ce18f9e337e38e86b2969b0f8c1aa47f993021fe23fdc7fb08a62d325a3cb47011d33761c0828099b7037c1954cd981c62ff266bc81d00cd))) (q (q (ReplayFast.packedGroup 6 0x190c05c84f7166d39f61ad8a93152e2a542e085450f122db44b9897112f62eb44858c61125216a43e9815707ca39e273ace6f0f1a25cc4b8897b175a30c44858c6112521f4c3e783e707ca39e41848ba11cea29fc5408a7b143e27a453e854b0b0a17042d38587121e141c2af8561086202dc73dc66f166d39e65498a9713da288c54a85c10a8a16142b086450b52161c28381790172046c59a883b01cd39d63c689710fa60f941f387cf12f624a4630897312160c2473a8ae5140a28fc57f8af30a9616142e0890f0b4e141c321843b09922cd447084ac9ceb1e344b98c3117420c244b887d307ca0f9c4bd892918c225e45fb820d06520eac1d783ad084a108c0e082e704c209a4118803d014a0d4c0848e7515c239de2a585869ceb39cc57885450b0d39ce3228c3d0ba62d1a737ce6f1ce329dc1ad8a8e9cdf1e344b98c3112161f4c55e8a77151e2b045618abf0a860c2410683290b8239b61c985a89cd718643118af09cd32c1c2e28afa9ccf275c5838a13149e2c8c53786450c8607140e185278a5a149c5a34ded81fe0f3419d4a1986be012c1344a158e2a01ec235869894230b7417081fe941b16742ba4a099606171457b49e793ce2c72500c0351bd927f604d86368c6b00d4019833c8c6718d404e863293ef026404b863693e706f408b4041815a01024f7c0410299279e3718b0c92d325a44f387b693d715dc0ca857093cf1ee41d88a970b8a2a524b7c01f12dd278e6b887b70dc62a624d0c3b10dc625fc4cccb8f0f712646021804506a5261e03b816a9303011c02286ba92d707ec4b5497f841a2dd24bbc941189a120c2c2858b0efe0424354823106a525be07b896d867a0cec159822892d325a43db44c188d21304222496b8556089a4b4caad0b8a2aaa4b3c20b16dd00964ea802492cb26f44b24963936a258a4b0c9dd12c1254e4ec895292632744498492f935a24ba496c9a5125924ae4e6892a923f26a448f49199362246248ac9c1122902864d080a0917b268445e404180620102028c03100a1013e052804e809b0294026404f8072013a026c039009902864cc80a0803b0074050401b8036028200cc01901410096508802492cb27f4012496393ee00924b0ca190049254e50a802492632834012492f93de0092496c9e7004924ae5048024923f27ac012491993e6009248aca01004922f64f18024812f025c0124047808e0092022c0450049026604c80248087010c0124067917a019a008c8bd0021023e48f808e900b247c40248f3923e23ca432c91f10c9206e48f881a9047254c411480792a6201a400c953100123964a988e4906b25bc41a47fd92de1ff244fc96f113d21a64b78868908b25bc422483d92de20f233ac9810ce924464c0891891c32604470488193022202433c98110cd20ee4c0883a916725fc459487f92fe21fa420c97f108123064bb88c0921f261c4b2490b930e2442453c987114d21764c8885c905f264441748279322209a45fc991121d032645f80c8915b22fc4564853917e214a0c2c92b030923b6495891491d724ac485450b92c2142a26ec96109b910f64b0843c8f0b25b43c248e992d61e12460c9670f0921764b18784906f25a43c24675925a19d241ac92f0ce920c649886748a1723b4285482f91d6142a26ec8e909b910f6460843c830b21740c240c9906e0322413c8350191023e418808e904720bc0474067904e019a410c82100cd201e41180668023201c0084805900a0042400c80100211ff63fe801096d700dc5b5480d8dc620325c3c66b170d37e60238df89a870d746a14b9b8cd62e6a5f8c6cd17e137be1b78dee85df02a417742f181520bc20e3c0a7038d072605381c881d300ac07440eb805603aa176c0a905d908460168210842700b4109410f8076043a11cc03d047108f601e823c891300fc244445f805e117a22ec02f08b9118e017846288c300bc2304531815614c2027c029009d0136014804c8a6b02ac29a4533815614ca073c02b01cd385e1be8bc09a430de470b482d8fba20b2636c6bd18d9328e01b8ca299431b1c6904491806e3282246c0470919123e023848e88e3011c2484053806e11c2020c04100a5150605985408a7b02cc29e453f816614fa080c0330201040e0198102820b00cc082430381620c0a180c0b106010c1e058830683bf02bc0ef4051808201420f0c0af03c12d760238b5c822f010c08b446d806e11b2083c033020d0c160588304845f00d411741e3815e078a127c045049d11be01b846e88eb00dc23a422d806a08b2114c035045108ae01a822a844f00d41134e11815e38426eec4e11bb90f7601b83dc9ccb1b343d04e639a8e2b3a730c6650cbe07742cd4e5f83b610aa72ec51f0a221dea72dc7750a261df2481c3eb1205394e729878c9cb30884140489392ee224a72bc62315c139560c384249ca726144b94e518a761992727c6fb0dfa01ea726c1810f7520a6414808e9c97128c252842f08c539262ed8e4787721eea722c61f0fa5390e06f83b9065539060c0832a904b019c48f88249c7f188c71ec54b0b0938ee3bf86809c73323c4ae4e378dc21a6271ac5c515c138ce32e877c9c631dd4275877a92bf108c21282e703821d64324895f12c2249a717c1b5085138b646c84a29c571eec714cbe11209235e4bb88d70945389e2ec87b69c4b) (ReplayFast.packedGroup 6 0x1f4c58f89cf06b61e344b9897112f630c44858c611252161475dcbff0b0d257e735895f1cf13ae60748801107d3ade361879c9d6b1e7c1b8837714b9257e73f8c1f12bd3ace2c98eb186ee1e7a4afc95f1d5f3aac5514ead82120d3a755c7a515393aa60ac8b4092bf257c753ca8b1d4b1e94542495f92be3062750c7f91086043a408c59310213a763d28a6a92bf0834184854b0f0e15544af885d11d234f4490888f11d623b42c384b117fd3a6641e882097ff06a474d803f07ca1f3c2838823105220fc4318bff0b5219140aa8e9c97ff0c242e385c319ae0eb41978dd9016e0d64074495f841a0c242a5866b0cda19bc5ff8a1714a6276c58d8acd06e21e7c3ce85930d862b7c5388b250a5e0d640258e991862242c6ec832d07560eb41c980d512be1fd41d785a909b6335a74cc875124609a432482e7038210a25ffc66f0cda0834184854b0aaa3a64618890b17fe16a40aa815907260cbc6ec802b06ae0d643cf80e90b2620e44f287f497ff19ac2a58bff0b0a242446c8ea11d471e945634ea186e21e7c3ce85930f4a2c5456c8a6b0d86012c58e8e9f8a5e128a5ffc3e507ce19b4335820d0a963a7c5ff85869d3f00fc1f283e70b86171c63089210f9e3a6c28382c5011e2024411895511ce218c39684ad0a5e16bc3248e9d8726071c1ac8dd897ff170c3e787870962042401f866f0cda141c5ff8a2b10122cd447387f9095a02fc2d74e998cda19ac2a58905124616142c381a91d363a6432184f9007e0f943e782c5011e351c4aa872c9d33152c48285870b0a171c4918e9b035219b43358e99058b00fc1f287cf0a0e0b142444e9b8156029c3244e9988ee00fc491847f0cde19b41f287cf0e3a3a643d28de09d3306a43c384b102121acc3618bff14562b244118b350a5e218c3fc86490216071a74bc3710f3a2b4c24186c3160113de27b83e31bc53a5657f861315e528e651c801d0032006c48a4e9391c612b2466c43909f215842af80dd092613444664e878612243a6f1ce6b0fa520461c4879e89ef204473584f7155a2aa45578aab0b823a1c5d68de29cfb39f40ad4e8795522ab455585450b82289c4f88905124616142c386430c8a1f4c3e784f9033a0b3c411885b1d0e16a448988fb1bc53a1e0ce80bf02e2056a27bce6b09ee2a4c54b8a99135627b45118a950b8215147438bad1216157c2d485a708a6055c0ac87d30f9e0f941cc8503166a243c33787f89d0f2a4c54b85450b82288c4f689051246161c32287d3033a0f947418e87151d13de27b8e9195de3a2e3d28ae89d0313fc74084ad08ae133c34444f79cd613dc5408a05147e2bfc57985c10a963a2c5d6890b1a3616a42d380e301ba055c7488e8e919b117c46188cd0fea19cc2444e9198c224843e983e51d053a3e2c2858709fe1f4c746c3e51b0d3a2e2a585c1147e281443a89051246161c32287d3021207040ce83e515863a0c1b8842906b2047c1a982e70462099a27bce6b1cf2151427b8a7f0b823a2c5d6855f08b229e2745ca7f0b8227a450f8545120a248c2c386450fa606741f28e8314ee3a1e1b881190b321e7a27bce6b0f0e13dc73fcb090f0b1e9458144f78a8a0c242e084f7120a248c2c285870c86191427c84b1033a1e141ac8c390b52244c47d8e7f118130e60ce815502b2071c61c810e8f0b02ac27c803f041a15143c2866d0cde39fc47b8901117e22642d485a71bb205540ac84c91d0d39fe337866d0cd600fc2af8d1b08b2037473f4785815608342a28309118223a43c28913178622642d485a71a3637640aa84c901c60eb4744c1c7100e218a27bc5c10a8a0c245d6890b121e2e242af8d1b0b52169c335866d0cde116422d80e501c603740ab8e810b0a318449086430c8a13dc472c1c7095a23944314e81807e13fc73fc4890022234273ccafd1ceb1e9457b4e6f8ba639b622d855e902339ac7378aed160e2a245888afb164e2a8455b8acb061217041068a4f142629444ec89d71cda0d5c1b78a6f01c62042737ce6b1cde2ab455489f1144e2a3455585c10a8a1e245b6897312e225ec5d6890b18c224a468d85a90b4e161c3e9864301ca03747404e6f9cd639bc73a835706de1e344b9897112f62eb4618890b18c224a43e987cf07ce0f9473c830917423a2453f8a8114f6287c4f48a7d0a9639fa744c7cf18622eb47448ae5146627ec5708a61041a152c2c2832d121e141c06a8e7b8cda39ea744ce8901c60cb41068aff15e6170468d4e8993ca286c5328e8314c53a1e1d68b409ceb39d457689d713b229445838a891426293c5888afb156e2c9c5508e6d15953a1642f81c69cdb0c242a285c1041a1f4c3e783e707ca39b41ac8e83124a248c47d8c4d1182242c2b085850cda19bc2d480b90a0e2cda741c5450b82190c3228bd51046218c0e3817102f216a42b088fb122539b63e98e83124a248c449890b1cda3762741c7d307ca0f9c18486430c8a2f540e08b35084a23841d58bcd1bb2131c44788bf10ba169c33684ac9ceb39d45568aa913e2289c55585c10a8a1e245b6897312e225ec5d6890b18c224a42b085a90b4e161c3e986430c8a05e405c8e818346056c27b82cf1cfb0e4459a4e759cea39f453f8a8114f629cc53e83090a9627a44d38a1f0fa60f9c1f287891cff17044b9897b175a242c48789290ac216a42d3866d0cde)) (q (ReplayFast.packedGroup 6 0x113c7afc61d1ebd113e414844f16693e4e29386429f232a7c38f8a9a9f1f396c29e4f8d8c322a5a7c5c45908ee126a7c4c45909413e1e3358b709f0b20a459a8f271f0a3de46a04f8581c2035c227ccd7089e1fe27c1c29b07491fee7c0885d0d0a0c3c3fd4f818cde19b43fc4f7f8c323d4a7bec4d70ac53dee7938ccb1ef3151c2a487f89eef327c56f4f75964a2e9c58d4f6983fa0a32746c3e71d193d9e3c6897318623bb47a7897b1252080c7b28f6907ce0f943e685289ec3202441588d1108a043c06e84891ce711642b145299ec2071c739404f86121e344b98c31065a038c06e8eed1e9e2e7c4bd892912f22fdc45387d10fa6187c30e8f6f1ece20a459a881710be222466b83911e4e071c0ae864b074e14a429681ef009e0bbc12f4f73814a02a41344f7188b2157c3bf8b709edf0b0c16682609edb0b245a34f6b921e158c21a88309ecf1e344b98bad1ecd3d963c687d30c3a187c3e8897318623d3c4538bad040600b41848f65114e2eb41048203041a00b418485d31e4e339c4128b35121e1cac1648831086a0e7c19285629ecb3d947b585470abe10d44874f6b90021ff442d882b02ba0b241d34f698f1a25cc6188f4f175a1f3c3e8861f0c3a0f947b3c82910562cd466b8f27089e1ff47b2c54901ba3502227c547089e157a7b1c4470d313d8642f886110523c9c7afcbd50c853d76361805c9eb711643444f598e3e2b127abcac31e2a1b2438f8ac89eab1b243ce4f538a86161a7a8cd4714f13d3e18483af01ca0caa27bc4f70f4e3cf27a6c01d003201127a5c32b02e60e827a4c04b04cd26564ca82649def1a5c34981f91ded3d1e1c8888105120e9405c815c9e8b1bdc79f4f438e061a627a0c04b09493cfe35e86949e7b1eac5904f0f841a19ac6aa872b1e1d3cee0e386469e7308345c08dd89e6f08343444f35964a1c7c58d45e793b6294c322864909a6019c48e85e69e670b2442b4ec58a8a1e344b98bad1216157c2d485a70fa61f3c0ab84cb0a063b12798c72f0d653cbe57f8ee99dd21f3c796c6bf0d923cae580871f16093ca622385629e4f175c2e98b449e4b0d6c776c3091dd93c8e196855b8efe156c3424f218b862d1278fc43508bd251e0958853128d339e101820919cd213e46c884e9e3b17042a2830906b2038c66588f7120222fc44c85a907260caa5dac35901c62ed46654f1b8a8e15243fa4f198ba63bea78bc6c914d93c5656186bf1589398e7318aea9e27038c52b4f118aa61ff2787c685166a13645a24f0598620cb4069890b0aea3c142df877f0b513c3637a806712993c2e1f387d29e13290c5038b469e0f124c3214f05985630c43428d5706593c0e2a8890e9e03071c3254eff846e08d459b4efd8b863bee29486429df31a5c3498ef7856a089a77acca70a793bb61d6820906513b7e134826703ce08f2747c5530aa2055c59b4bb1963a14bc56c44f79cd613dc5d88edf15de2bf45848aa3142e294c54585430b821f4c1f383e5159a3a3c593835b0f1a25cc4bd8bad125215840718e829d1f3a3c02e4edf8f4a2a747358edf0f4a2bdc7768b0299bf11dc66f4eed8a961f4c1f383e515d2282c5238b1f1dda2a147618b1e9de731dc2af4ef1981625c2777c9290c853bb62e0897b1a8624a47414edf9cd63b7c69f4eeb80ba2a3a774c05d15813b9622382010d2d3b7e3648ee515262a5c54a8edf153e2a442a185c10b0a35be6b78d469dcb1afc3648ee515f2312c57a4ee58d7e1b247478ec1960a312c5804e8f8a961b247478ec11dca1612760c905175a1f3c38f8ec115d63b9e07185c10ac13b962418c4b15b53b0663089210fa61f3c74d83e707ca1c7c5758a0f1d053a3e2a586bf0d922b9c76e8b171486281c2e08d47124a248c47d8c4d121615842d485a701c603740ab8e8e976313dc7358ec117623b8e771805d15993b8e36486bf1dc32c946258b1a9dbf1afc54d848315212ec65d887849dbb1afc56b4edb87121e8a5d8ce6b1cea2ec47524ed98d7e017276bc1f91a1e1ad4768c51d091938b664c8ec89763152c7168ed30e0a2ec43648693140211ac7688c410ad21f2c3d28bcd158d3b4636487050d26111c7688ed50906161448488d909361f3c291871d0ee538b62a58e2c9dab1e9456c4e2d8f9e1c7438f8ed10d7e3b243ce847706e20ddc2c28abb14ba2424297804b1c593b4e3d28b1c9da31e9458a4ec98d7e1aca760c55509ee19dc7358ec115fa2c245518b271516152c184835b0f1a25cc618890b17fe243a760ceab1d4a39ac7608ec89d9f11a42224ec19d82242c61886771d7e39d42aa878517ff0d6c5d087d307ca0f9c3e7877f0f1a25c44bd8c61125216142c38e9b007e10e434f850717fe20ac10188349d930c247648a8914fa3b362a58ecb921e3242764c3091d82243c2a58e749d8325cc7618ebe89ef13dc75ec95f16253aee174875692bf1e9458644f7871e13dc2aa8e6b12be3aec57e8b0915462c9c4ed8a8b0a963b0c1068ec09d773aac73587851d7a3aec73a4ec787ce3b161f28b469d770c242a5885d12e23aec3c48a889d770c242a5885d12e215541068ec313ae0c242a587d311d223b4475885d111e248475d8d3c9d870d6c3c64ebd8f0a39ac73a8ebd1d493b064b9897112f630c44858c61125216142c38bff0fa53afe3d28b1e9d7b08343bf85550f4a) (ReplayFast.packedGroup 6 0x13dc4668ff104bd3fde06985749fe30d6c7ef4fef84120cba706c861166a071c292864898770834377832f168a201c59a883f0a0e03a405b858a84bf11e41f1825f014e02940548a2b14660dc44088a1b0c323a6c492884d10ee04b4706826684bf0f8c2cf825f109a21dc61d8fd9007600e401e89f5025a0dc40e0842905ce099a7ecc3b10612224c1958e431bb2080c7768b9f07ca0f9c7f88983131a18844948fd907ca0f9c18483b10bb23fba7f8c3b10612224c721897f1dda2e7c1f283e71ae21ee42ec8cd7104a20a44a5861d1f8b1f3c39286f29877224c1d883090656167c61d898d12523f447f88c3b131a24a44c1862111263bb41848b9f07ca0f9c7e28ff58c3a3d7c5ea85d91d1219227e2c3b111263764101830906563bb47f34c3b8762224c6ec820306120cac7768b9f07ca0f9c6b88e490bb23f2466b8b45100e21fc430883f038e03a400388290c3a0a241d288ab125230ea12fc59f115224944c48d711fae2254447889717ee31846128fc504be00fc01d8039025a18fc2c5425f9fe6186412f4ff3805600a4000812a84bf1f3c63083b10f7235c42ec8e490b3e1a845ea85070e4a19241f283e70762097c10482a10b16047c134425f8612335c412882110aa22344a582ef0de608342c585850216047c2a6815d04be1ff40f783a49fb71eac57446a187ca0f9c4118b3510b61a8226fc4df0a793f167e28fd193ea27ec40889e49f8b167c7eb889517ee223c4c48d710bb20ec43dc8e4911520f941f38fc50c323f0c3e78fd10d42268c40889b28d4335c42ec83b10f7239241f38309168a082414d86ef05420e940ae80c70016003442e86750d4209827e8c59f13763f427ebc9891ae217641d88e4911520f941f38309173e3f6a23ccfd71312308423c878d149d11e67eb89891126263449489830c4230846268dc307620c2419584791fe3176c0bc86190c8911e63c683b11bb2080c184832b1dda167c7f885bf0bb211e27f8ca1307ca0f9c18483b11fdf3d7c7f3cf4716693f5e6b88e490b7e17647f38fd71126370c6268c2108f13fb62ba8aec88f33f9c1848b9f1dda201c41f83b10656034c5a283e507ce1e345768a13166a18742bc844715ba14947f580d500963f5423c849c9fd703a47f4c0bd016e161a7f3c3090762293c5198fe5814a02ac3c6897312f230c446c832b01a615e42238fe1894a28ba7ebc3091fae3f84015802900022e7c7f1c897184a04aa7eccfc91fb13f862cf8fdd113225f43c68fdf8f562c7a7eec8a91ae2176472483e507ce0c241d88fdb9bb23bb47e482031fb320941d2888705113f361f283e71f993f5e18486191bfe3f5c5e589d69bff00fc01d8dff14253f5e6b885d907621ee4724859f1fa13f566ec8eed1fa7080c5a04fd18c3222a41f283e706123f147e18b451dda0a6c44783a518c205747e7c54f017e161a7e6c78d12e630c47768b45166a18747e14fcb88d215c27e4c3091dda0cac40380b910b605727e1c92510c23f0c59a4fc797023c927e2c92510b62154411885f0c3a3f0e5ea81c70c913f060cf8644919b233460c8fb49f7f0c241d887270e560b245828b01073e1b0c45488ad1126263c6ec897f0f7208046ba8afe9f7b0c244c489831126230431083a1073e07dc1448061041205747ddc0dd065d3ee65fd8fb786120ec4411882910b63edc6b887b90bba177c66b86a39dda0a6c351888e9f6f0c244c48983112618847d883a09f6b1eac5814fb381ca0cba7d8c3091e9e0cac06e815c9f5f03947d4c32f0ac23e8e1018f789f37152406e8560919b13dc1f383e51f36233453f8fa906b23e8a7d6cb57106d3e8e2a18ac11476270c501830907623e8c57f820d1f5a17742ef8faf1312224c62688c1065e19bc33680dd0ff2210c59a810f0c56161a7d7ca3b1386280c3dc86ef0dc6335c5828829158201743618fa516013eb61068d71131224dc47d8f7115a53eae3358d449f532b0453f8a3b1386280c1d88fa315fe25fc447889918c2263c6b887b90bba177c3778cd71052150c5d1c62b17453e9e28385849f4728ec4e18a03076201745698f2d0d921afc5828b0109063e8c2ee85df1f4a20a466b86eb05d6383a7d2c62b18c53e8e2a183091ae2262447d8c4d1282230468d855f0b0a1aac21a80dd0c563bfa466c3e507ce0ec42ea8d711312260c4c688fb112631344948fa3119a27a450f87871ebe20a444d8ccd06c523364f489a7143e0f941f383091bb23d3c19580dd119a081c1078f949f473e8c1ac85d51ae2262447d83b117de260c4c689291ebe2624626889311f60c24466820d065e037430c85430b0e3a6c01d8e8c919b18642a185870c86161442e803b11993e8e2ea8d71131a24a44c48c4d112623ec1f283e706120ec45cf8dd91e9e3bb4195820301ba18642a185871d3600ec7ca4f9b9f3629fc54485d51f43324c6b84f9b87ca0f9c2cf8f9b138628ec583835b0f1a3e7e1ad8309076225cc5f08c31114e35c43dc8f251bb23d3c19584db0406037466b885510fe05747cec28907493e6e1f283e707c61ecc1c785d51ae226344948f9706ae0d6c1ac8a13149e2b2c30c8f998c8a1f3c32181c109fa109421488290562217c1f0816f038d3e5e2ea8d71131a24a44c48c21112623ec1f283e706120ec46ec8f4f1dda2e7c195820301ba1e345098a4f1f2b)))) (q (q (q (ReplayFast.packedGroup 6 0x1eec15383b520820d7c3c589751fb141065508a2313da26ac6658a96a07f0ecc3dc829b073d3aee3938ebaa07b0f9c1f28b34a06f2f5428384a2a05b288c4f689ab0dde1b8c81649678dde259a816cb45153e2cd43618c631535409e12f8c0a9fb31f4c1f283e70f761edc3218f5f076613545a34e7b9312260c45f85a90b4e05641cc85031cf62302665cc8f124a332a7ccc05d0d921afc7c84f2f944a006400e801b125d3c0637686e915323ff454f4de38a0e3a32665cf5f10523fd442f84d51e01302e3d58a9c91cb12a42d3425f84be0e3c27b87b31816239453f8a1f13d229f42e2861517b235c41f183e707ca26244c68a7711f631344948ccb14f6378c5448eb314ae19140908e769bc729dc53f8a7d0c2a27a450f835706ba3e62665c61506ae15146658f9891cb097c4728de298772f846b848e598160d641ad825f061213dc1f383e511ca280c4e18a3b15e22c1c5328eb31cd62b8c2e585451ae226244c188c1117e169c2d487cf0a06056459a8f811e5d2396605835906ae097c27b88e51fb2155461d4fd998160d5c1ad835909ee097c30c83e507ce0f8c1c787b31cd2284c5278acb1ae226344948f9891cb0f941f383e3071e1ecc71a8d711312260c4c688bf12523f6430a87cf11ca28cc4fd8f991579239630a88fb07ce0c242a288c10b4e16a4281843b02aa157c322864309a223927ecc9ff146e2afc7358f989c6b175471a4c0b84be0c2427b83b1181629fc50f89a713d229f42e2861517b235c41f383e51312260c4c68893189a308445f89291bb20cac3e7878d15123f6453d8eb314ae191408d8e769fb3151406e88c10b4e07b48134c0b84be13dc7ec8c0b1bc53ba65788b07197a0ec41848d710f1a3a5e4b988a7074216843e94c0b95e22b047e28e6b0a963ba457f89a112fe2c144478e9718153f165838b81160e32f41d88eed160e3ce457883e507ce28ec4e18a03071e25a46b884db0ba22d144128b351296189c7e248cd914e23327ecc25f09ee3064816838f07ce0f9481b8fd9112a226446c898f12d235c472484db0b8a26fc4ff8a371d66298c568804b11222d148124fd9a05a40dc1f283e706120ec45cf8dd91dda0cac1018fd90b8a18546b889891306263462688bf125240f480780d50c2a3a6c3229039023600fc2c5503d9ae2263449485551fa23a1674d8f5f0c8a20a40bc8e849fb327fc51b8fd71d663f64531503787ca0f9c1f1830907621ecc1c790330b8a35c44c48983131a224c61088bf12522e7c6ec8eed0656080c3c68a13149e40dc81dd00f01aa40e630a8f5f0c862cd45a287f9099215442d350379596293c509861514de40d61b78f98a0672bec65e8a37137e2e046118fdca05b0c241d8902d17b226fc4ff8a3715c217546b889830c420e7c3e887d317f60b2430f8fb6a05b40ac8168ae1157a171430a8d711312224c4bf87cf15ca017435f86c920632b9c38f8aeaa05b0c241d885d51ae226244c1898d112622fc4948b9f1bb23d3c776832b0406037481686150a8a1f3c2d388c10a0610ec8178011895a239c03389df002140be2648642a05b03742ea8d71131a24a44c488fb07ca0f9c4ff8a371f2940ae7cb8ae115da40a62e28d5ea04f140c21d8b36817f068c05f815ca04b2cd4811c52508fe128a810c1a9033e04b280ec52508fe127280dc1ad0c2e2cd280bc1a51f91233605c83a510af0b1c144425f919a167c27b825f14fe2b8c80d885706b60d645838fbfa03a2b0242bca3b1386280c18483b1202e2c1c80f89891306224c310832b07421f443e98bfb02e602e47df81a710ad407e18483b11ae21ee426d86a3123605dc0c083a10656224c454501b95c62b0480d835b06b22c1c80ec81114c9406e56083e507ce2b8c51d89c314060c2480b8b0700ba20445328ad3009640644c488931b863bb44bf8e4315fe3ba435f86c90c562c045828b3509062d1429584a2a0330c241d88d710f72136c448891b02fa06047218c47025d246e2f08807123522461048eed054222441345017997a0ec451d89c3061235c43dc9011202b0604809cb810655404626d85e1123a3f1c033425f84be30627b6c30912e630c44538dd9073e1f441528f6c9e970c241d88e491312260c44986211e95403e7248b8f1c851a8e18486a29d333a64074500d946626ec2cf8aed06b61e34805c309076225cc5f08c31114e35c472483a10fa6176430f8fc884bf097c8025009931a24a43224efb8bb23bea803c1e905320a22802c7ab1509400e2838ff98b161614061810e9f8727a44d38a1f07ca0f9c18483b11f861e344b98be11862229c6b88e490f72376419585d9054a035430c8b45100e335c41287cf166a216c43f894b0e4a057437983a5040e0a227e1c9e9134e287c1d8878d12e625ec5f08c31125235c472487b91bb217641528ff484bf233427b825f1ff23f6c1ac835718773f441f283e707c60c241d887b3071e3ad43ce8593143629744d18a5f0c3230ec4c4898d112631344948f990bb2176c7fa8e0d041220ec78bcfeb065d30ee30c89a314360f941f38309076235c472487b90bb23c5c5a28fc3112631343e7882512962d1459a86190e4a30ec3794f178dde1bac78b8a66a0032cc43dc4ff5968a3fd459a4fff8dde1bac5728aeb1ffb1b2402e4ffb8dc638227f3c8231fce20fc00580e89ff3) (ReplayFast.packedGroup 6 0x1f3c392882310c6071c2a5903d11c220ec18482c5204e01941d68209065e03a400681591fd212b4482890b0b5d0b162a583e707ca208c431903d205a2d1449289230b86313448585a90b0e0564746404f8c32013c2aa84c9142e294c4ed8a8b058a3c741ad8a53142e1f4c1f283e70f9e1e3427b897312e225ec6188c6112523c842f381c710be21048018828858b1324545835b13b6294c50b8619009e155466384f712e625e44bd8c3111b224a466d8f3d15fa0b143e787d300963bf47994bff80961282264cea50c32097c2648d9117fd3cee2938f3a97ff097c30c84c917fd3c761ad87d307ca0f9c761897312f6308461889291e423f342e186451ebe35fa5ffc7d31e3a0d6c1f283e71d8625cc4b8897b184230c4630892917423c8474d8fcd17fe208c43181c71d071924269864497ff1f3c2838c3d038e217c4208ff889930d6c3e983e5198e13dc4b9897912f630c448588d912522e8466d8e9b1f0a3c743d38bff1d0640f45a285c30c8613242d385ab07263a3c1018dd89d071f3c7419041809640da7e3c24d0d753e161ad8cc712e630c466d8ba112f624a44bc88d909ee1f3c3e987250f4e3e127d8c109025537fe08587f90a9a243c21c85849b230d6c6ff878b12e625ec618892917423c9474d8d909f2709241a64bff957e1f8457c42c5998e25ec4948e9b12e231844b9890b18621f4c1f387cf0612152c487858517fe19b434f82c49f0b3a7c74d83e507ce149c81e8643168a170c73a4f6b823216727b3c189019a0402799d0371d8d36463e787250fa60f941f38d909e431f4c1f283e706120ebc5da8e85065536466c88823176a218c8164f1d941e1f844fa4e9f807e00e474f89f89d072aec3f08ada9ccf080c720c0e906592ed61848e40809f013c73f45299ec2002c33a42998cde19b426d8b40850b0c2419583a1073e03740d38f32809f0c2412f8299009e1f4c3e783e707ca0a145458a1f13d229f45448a7b14ee15142e087e1150e1c9481e88e11a862ed2142c7d307ca0f9c3e7852906b20a1457789bb146627ec5768ae1157a331c3f084f712e625ec5758c3112521c9466d903d168a149c2e18642850b1f4c78e828515f6175c2e98f6a8a531f4c3e7852915de26ec51989fb15da2b8455e835b0fc22bac392878b207a25cc6188f251cce171c7904e679f8e2bb26c8c7d307ca0f9c3e787251046218c184902d1d0a0ebc19545298fa614a42e085d70ba626fc4ff8a3715f60d6c7618c211f9914a63e983e507ce1f3c1848529164e2bec5098a4f15961f845918725207a23845dac5451d06249449188fb1182242c2af85a7086a3642294cec31ece25ec4948e9a809f185430f861d137e27fc51b8a7d15fa2b8457d8e6709ee3b0c775804f12f60f9481e892910462afc79388630fc2071c57c85270c950a66184825f0b3e2ed430c87d30f9e0f9c1f285291516287c4d389e9151229ec53b85d70fc22a1c3928b3507223c9c7c2835d198e2d6414c4f858f9e287c3e983e507ce27a4392882310c6071c2a187890f9e1c7c3e983e712e625c44bd890f18c23e4a14cc3ad06121e346ec8fb112e60a6445383a48a5314a47c287a715dd3e162eb85d31fbe3dae07183590fa60f941f38309198e13dc4b9897b175a30c44948ba1065a3a6c10682031f0a20940438c6319ce3daa294c7d307ca0f9c3e783090a522bbc4dd8a3313f62bb455e835b0fc22bac392878b104625cc4bd8863186224a4792902d1c830ebc720502d838e149c32445298bae14a47ef50278f9e1c7c3e983e7111e225c630885d1f2724a42c28649087214bc16245298fa60f941f3835b09ee3b0c4b9897b186224a45d08e9b1bfe14a27bdcf2716693d9623b84a29e0311dc2518a2e9ccf187430f8f8507ca3d92027c35b1d8625cc6188ba1009d2ed62cf830904be3c0430c87d307ce0f945da8a8b143e269c4f48a8914f629dc1ae8cc701c61f844b9897b150e30c44948f4f0656190c1d68526976b1f4c1f283e706b20a1457789bb146627ec5768abd198e13dc3f0897312f62bac618892919b63e4a142c3590fa60f941f387cf0612038c813902d164e275c5098acb0fc22c8c392903d0722399c1d682091dda2ed444785491ef2188414283a500c20572733ca1313ae0d6407190270232399c49288fb11263dec81ac203065940b61ac80e3204e331c7c2897b12523d7a66dc309075e336a7b2c0e306b2187430f8309198e3e144b9808518623d9419650278156029c052864b025e21344924f9586122eb46188f9b1dda0cb41018f949f0b038c1ac8309198e13dc4b9897b175a30c46128ba1065a080c7c2803b007204aa780d00504be18647808aef15da2af43f08aeb1f8f35345674f019f8e293c7808e9a9f8f3d9c7ef4f999d1a3d4a7b3c7d307ca0f9c1ad84f71dd63b0c4b9897b186224a45d085290c8a190c50b89f5038e1f844308a0f0a5a2d12780c9751d85013e1ad8f67009d3bae1ad878d16b23d3a27bc35b1f8d097e27b825f204e40d454b8a950c2a171451189ed13560e3c3e987cf1dd60f9c1f28a8f1f322a642a58e7b12d21eec78083b5205940d65398aa1152e2a5430a85c50f660e3c3e983e707ca41044c4898d184224a46988a8f0fa60f8c51189ed152e40d452c5041952e2a5430a87d307ca0f9c55085c5144627b44d5838f12d2)) (q (ReplayFast.packedGroup 6 0x1b0c5618ac5041a19ac63188291fde262449b88930d0a1a866ab832e8a531f4c1848359201e0ec41f383e5136628ac4fa8529157e17143508d708a53167c3e789f5145626cc1848359201e0ec455d8529131226344498c4d12520cac7768efb01aa3b1c7ea85071faf15342c24529809627d451589b306b23f5c44985289faf35c42ec804b07ca0f9c1ac8fd71f9a370c812405b8c32016a7eec2590ead3bbe17586eb0ea525de015802d065d25a605487568a4f120c2c5405b858a016c293803f007627fc2e28d710a962624626858c8a4f25dc3e787250fa60f941f3804f058a016c12f8527076225a44c48983131a224c31089291dde3e5481e88810c8a05c46bf4f958156029c3234eef92d2263449483e507ce171451b882315a2218c7ca4969871e35c472489690bb2171437589bf146e3b1a4bbc25f009e0b1402d85270fce283c4e98a4b14da2be42c983890b8a2f646b883e307ce0f944c487cf0f42152c73d8adb161e25dc7ee45278fce40ac3e987cf0e4a149c4ff89f90b8a3ba66a38d591ae1149e1f283e706120d648078ee9109a224c7f98eed0a4e3bbc2e2902d9ae235643214eef946e3bba774c9891dd217146b8502b86120d6480783b1141e274c5258af90b8a2f646b883e707ca1a864c48983131a224c45f892906562dd477680d5040640e202dc04f04be0b14350805aa0531c9c1448887104a40763d58a468a4f02ac2934fdd8d7e2c5a02dc7e71fba016a7fdcc6111a505c6030830902f205c41978f17874a080c144405b86e21f9c80587d30f9e1c9438f901d189a224c49b871d07ca0f9c02d85930f26286c5348823108e1acc76ec4771ff1016e2aa83b10f4240a481e8f17118a016c03185db1c9226344948d471dba2b541068ffaa053290c35f8a3f1d361b8c4c289229e2f0ec4184903d10761554814820d1e2d40a681487ab161940a63d086bf204f1eac58a501d8f9e1c943e983e507ce0ec449289891c921ee43a4900d9d3635fc324500b8f562c727f7c3b11ae239243dc85d90dde335a350c59f009e097c3f382c506e21a847eec03f0076283c7b2c58b1212236474f46a186b21f4c3e7871d0d422684392871f1dd221344498dc31fe63bbc05580a5148628bc51f8f651d913bbe1ac8b7504063bb41d8830906560f941f3900f207a149c7e68f470bb23bbc4554ee987ca0f9c1848359201e0ec449289891d3635c43dc88291fae1764375889719ae30947f946a186b20c243e987cf0e3a0f8c1d889d314962b6c02586a11dd2224c6e18c4d12ee2dd44bf832b162e08041018b0f01aa3b2434b8477088e161480e854d1e953ba652589d30a511a8652589d30fa60f8c3e78529112625dc4bf8b170d7e2c3a294c8a913123f7444a888f17ee236481b86a0858b0b1412f804f15161f7453b42c5809e097c1628ee915de14a45664fc58a86161279dc52f132b1c7c3a845298c321f9c59289db14a6285c18487d30f9e0f9c1f287250e3e2cd4411886315be26542a18f95124a23ec62688c11ea6161474684390a513ba63ee87d91dd23f12793cb3510463c9c4318f3a9f8b2b2430c83090fa61f3c1f383e50e4a1c7c55e8a2b13ea2aec414882b10be21142a18f95124a23ec62688c11ea63fe4087843900163d8441a4f958a5e192479981c69dd32b2460c83e707ca2af44d98a2b13ea2aec29789950c3a1f3481e8fc50a5e038c1ac892512ba1d5c1758f270c9607147ca8b4511aa3ba24cac52f00960d643e78725207a26547e2c8931b863f34774c4551e812656297892512ba351c79382eb11221d62162cfc5159a013c7748fc504be2bf44ca87e7164a18544ed8a53142e15542a58adf058a142c7998efd917e24824cac3590fce2c9430a89db14a6285c2aa87d30f9e0f9c1f2871d0e4a1c7c404903d1636232c56f804b0a5e3bf47e6889517ee236425189951c953f361ac8cdb1dda2d1277ec04b1dfa24946e18f410946115c23b8ec916253f1612f804f0fba3a8a7e1c6491dfa3e8e0e18b46932b11dc10689949dd3013c774825e9f0b0c241d68fee9dd33ba47b6c7a715993ba63ee8f3c88f318647428f5f065e15847d1903c809f3ba4544804f08f20d6458383b10c323db47348f849f431bdc3494f859ae226244c1898d1126188449487d307ca0f9c5278a1306123a147af8645065e40f441482030412220442f81c702e23e727b6cee91fbd11e65838a891eda11e460c4f6d949e284c4eb8b0715120ec41848fcd15f639a430a8bd91ae20f9c1f289891306263444988bf12522dd41958eed040640ec7424f4b8ff240f2774c04f1e9629fc1ad8fb51f8a3ba27a5cf4b06b6013c7b68a7d0b8a3e827b6c35b20093d2e0278f851e9640a453e4f4b93d2269c50f859f1f861f4c5fd861f0f1a3d2c1d8897317c235c43dc85d91ed93e1602790031f0a11e45ec900d15c1400e2ea8d5e9f2f2f8c6b84479a0563e5c23c4f85809e3e1430a8fcd20661e344df8a3720153f362aa847918313e162aa87d308f240a48194f1d8a8616142418adc8a17171c78e44ab968a335c59a87f50e4a12ac2854f338a5e351c0be8648809f013c73f4f218bce243a78ec1550b5136462d484cd0b5d179e1f383e51056211481e8ff90b0e11dc21c8e8d0d66002c33a86770db1013e02785c39d7e2c9a264c4ad0b5d0b163e983e707ca) (ReplayFast.packedGroup 6 0x14ac3a884d91e81384e78c897b184a25c4630897911b22fdc4b98adf164a2c9c4ed8a53142e0c2431d87d30f9e0f9c1f2871d0e3e1c944118b3510c607cc53881dd06de29c458d8a5307ca285c1f38823108e2c840208ff908ee1aec359824d04961b647098aef0a863c82709ca5513ba16440a6814b01e2044c4b08f4d08d2384a0f9cc3106b60c240258cdb1f9a0724295812d094637fc2c08203121e07cc132506386b62b2a830c1ef05113c667618b2684bf097c02790251e321f9c547505f89064176352877f0b09416e36187a09e33013c54b86191e314166826905519ae415e2ec86e90f6d41562ed9051876a1eea78ccf190fa53e8e2978d471df619242ed8fa29e331f3c0278a73152e3c648128a9f15221c942978a2313da26ac828898b131a36544948f331df63b1c375905385d61d62828c3e507ce27b4511872510562114414871f15361c744d5904d209e370c62690531ff211dc76489e30bb24142829d04d0e3e2a6c392871d0a5e288c4f689ab00963d0425184771d922a644f1845720a3176c763504f924a370477d8cd6a09b0ecc825c6eb0f71374e62688fb1ba63d4a824cd590f6d409678c804f2049411e16182cd04cd4116414882b11120c9c81c8edea04b2a5c30c9024a0870a943dc503985de0a841d987b8a04b2a8451189ed13562a5c3c4897312f630845f089291b823f642e28c0b98162a52807c3e507ce32ba806c9570e593c66027825f15463c643ee8a8e9e33013c551825f201e40e45478aa1152e2a4c5398a2313da26ac3f08a9f0c3214bc3c4897b125225e45fb8d951e32351c3e987cf0bae40343928ec705d628641528758a02f19cc11a86a6a01f013c5508a73202e2a5c81c878912f2236412f8a8f0fc22a7c36c852f204a2a5c297804b094611dc80787cf0e3a1c7c3598a9aa0771104270846ea073013c548502b918a2d141058e08a02f013c5508a9714e6097c80b8e7106be1f8454f8a910a5e4096819804f0f1225ec49489ed152e40ac8065017809e2a8454b825f204a2a4480b8a9f206718646a65025809e2a844f68a9714e6097c8128a910f1a25ec494902b151e1f8454f852f201940ae0278f8ca01b1f4c3e7864907ce0f94392817d201940962df86770aaa288c4f68a970f1a25e44bd88d9184a2a440258a8f0fc22a7c29784a31e8210bc22384d708c623142bc80d3025e18fc3e987cf208240f280bc7e1151d403e3d38615152940268048d70a00b120c24d4ffb9ff6126a7f5c32d0ace3d8e1008f629f7b15142af4fbb88f63f5a7a8c8410fea11ec7fc4eb99fd23ae278fc0d30af11a861608266858b17cc2ba404f84be013c02d82c50fce2b02162c05b058a1a826bcc1f705111a866bc87d2858b097c027805b058a2c145848a7f0d422b8c78f87cd1ea226244c58d950c56224c50189c314762b8c7cc88fb07623bbc57185431476280c81e89c306122b4c7d4855f01ca11547634f998bba177c7778ec69ea30ec451d89c3140635c43dc85dd0bbe1bac3158ec69e3f016c571804f07ca0f9c12f82c516120ec453f8a3b1386280c1848f271e3e26243e7871d0e4a1c7c81e882b160221146268ae31972270c501854311823d4457f8f95841a3eec7c04f519dba3b22796c309076232e42ee85df1d8e3e1406e8f989e3f0ec45718a03138628ec78f4529904a221c1d883090a513c9e1d88899131e3c7e3e78d710f721c942ee85df0dd63b1a350c05b1af21a8278bcf47207935e67da8e6a8d43013c12f805b058a1fcc1b88b0516120f8c1d88a7f06121f3c6bc8a650b261e847968aff041a1b8c3dc8989126e224c3508f369af329fc3e7871f16022b4c38e83590096268457f8f2d1d921ad423b824b1df2111c25088d318c235e41a742c58fba2b0202dc05b009e097c53b87e7058a18645438f171ae226344948f509e2f171412ed00514f9016e162804f04be016c12e8c189d0b0c244c18621073e0b241d08989112625dc0478823166a221c42d8fbd0a923de40ae82031f652e3e236869888f32e3c6b8425d87620c241f383e504ba2af44d98a2b13ea17546b88989131a23ec449892908f232e61ac8cb884bb1f9c30c825c9cc710d42af4647971e0caa12ed00f0c8e3c5c4c6892920563c5c4c689291f2a1f3c4c48c4d11260f941f3825d00c23e1474285d515d61c9481e883b1fd5097678b898d12523e543e783090762262444989771b8623ec80b8e631e4e018c072832f04ba080c10690331e3e409481e4f1f91f623147bc88c11e3e1592819d0370ac23de481e4f278f9e0c241d8889312ee0f941f39033204a3c9c56d50339df63fd280bc5db202d191e78b898d12523e544c488931dda191c815c9fb141e17546a389f89f2b28cc2ea8f948c8f0ec41848893065640ac2ed80e502f22bac567852f0c8d40ae3e783090762224c4bb83e507ce405c74250258e4a2b6a80bc5d90baa3b1c3928aea9e2f0ec46b88e491e2d403e1f283e707620c241ac900f202e26244c1898d1126188445f892912ee2dd41958eed0f9e080c07180d5146627ec5758725207a3b1c7a385cf2071405e1848359201e0ec46b88f178f7217642ea89bb146627ec57586eb1aaf304c763452996ea405c78b405b858a1ecc027825f00b61fcc30c85290fa60ec418483e707ca26cc51589f514ba164c1bb87a10d92))) (q (q (ReplayFast.packedGroup 6 0xec41848621074242345fd81a71f6d22ae31190c311563f7c57d4f2d9d8e3f747d94dc5a07a0c247d78ec680c70e44184806309a2159406e8f4702ba07dc1d249078dc61d42455c3b106120d6c3c5897312f22f8461888a71b2a35c43dc904d12ee0ca48468bb50dd2080c455839f07421f4474b81a71f9240a451b48ab976a0c241d889770f9a25a466b852910fe16847ce44ab92e62f846b883b10f72136c618835b176a0f9c1f28ec70c4e3e7c8084449909e097c85e88ab21861f4c2558a4f1426275c224835914de164457684a99e4e150c3e7871f0e4a3e1485c80dd13123a34483444989560ec418490b516ea0cac10184a918260f941f38a4f142640f44158a4f1426275c1d8859115ba29bc06a8fcd0ffa1ba429584490f7237147a044ab87620c241ad878b216a25cc5f08d710fa61f3c84685bf07ce1c7c7cb8f2d1fca12aa861c3b11646274c525835b1e723b0c27b897317c230c46b887b9176a430626d90bf904a252c37950bda0c62b2485a8acb14561f4c7cb87ce9d8b0f941f3835b09ee3b0c7758f9f0b963b1285dc5bf1ae13e5e392871f1dda0c245cf83e507621e2c4b9897917c22fdc6b887b9176a1ba43a588211d8e378e19380391dbd22ae12f884f1bc622ac1ad835914de07743e988ab06b6293c50989d71f2e22644c787cf1ae241343928b1f115a42ba85ccd71209a3fc27c2d03d07620c247c2832f040608347f88d71131223ec4608565086a19d27f8c5df0bba3b1a7cbc8ab06b60d645378a4f142629444eb83571fe22bec2a587cf0e3e1c947cb80d313dd3e5e81e83b106123e141978203041a22b46b889891306230445f86750876169a456c5cf0ba23b1a455d0b511561f4c254d0b9115a152c25484ab949e28cc3c585cb1f2d12a63e7872516ea080c776830907620cac5cf89a1207a12ac3c58aed1e9e03742e58ec70ff235c425488cd930622fc2d344ab8f9e1c9481e88810e3e0f941f3830907620cac5cf897312f22f844878d710f7219d421c8bb50b9e1d2446684aa915b0f941f390b90f9e22b438f8f2ca17300fc50989fb1de31e2c2a18ef09e5b2dd41018eed149e42e43c5823d12e642ec43648ad8f9e1c941f283e716ea080c776830907620cac5cf903d217624144b9878b15da3d3c7968f471ae222b44c750bb86120ec41958be1114e35c45da8f46a16b0ec444c898f12fa1f4c3e78d710f7241343c58725163e1ba44eb8a13149e3b1c2e890af8f562bea455c3b106120cac06990a50fa60f945ba82031dda0c241d8832b0aaa26843e7871f0e4a42d4857854b115621b411e90b9207a00fc01d8a131b2e163285cc0a50152293c3c5872104cd22ae41d8881051242dc1d288a9115623044768675087616ba85bc15902aa03a2857cb7504063bb418483b106562bec857878b176a3e5a85ac7cf0e4a0f941f38b7504063bb418483b106562e7c72180d5215e152c85989891306308445f878b1426293c4158ec70ffa173c47250b386120ec419580d31ae216fc2ba50b1813a045a857c3e507ce2bec4ff8a370f1640f44b988a71e8d378e6f18b229abf16fc6af4de386b6292c50783b1061242bc57585431d8625cc4b88c3118c20cac65c8f531fd216143e98de30f9d42be85890af0fa542c61ad8b80a15f0d6c1d88a4b141e0c2419580d3214a2be456d90ad8a960d6c3c5897118c216143e78483201f11fc807484f909e3a9a855c56321532f0c474506783ba198a771c54314f5213e0f9825f1dc6213c8338acca10b0d6475a484fa10a2c94427909aa14f10fc23750a58bd215d2427c9db14a6285c31d85950b1e29c45778adf01c618b4315908d166a208c431884f112e2f0c6128ccd193e05f40e4484f81c60d647a78fcd039214ac22a8c9f109e3d02851cae915b2150c739c0e31ce542861d58dd89dc73b8c709509f8096150c0718359061223ec42688931182158c095832d19b63bb422a843502163f4a84ec6630cd2144429f50979282313482f4ee383e60c2412f907d212e3b8c589820d213616542c78a7115de236c56f4bb788b22eda84dc7e917393b8e3f48ee2a12f425c3d2909a91bf2c3453588df15d1426e3f48309161a2b645ce820d0b2a163c5358ae911b70d64071845911b542665d98562a12f1fa43d28ed9212b1f3c38f8b1483e73a9c0f98e139d462b320f9c25f20fa384c84281f2a1272cd481e8c06a1232d4441b508f807200f4502820d04c925a60558968a11b0f9460347118e1e1c42845cf73041a28fa844ca61210f07741b78424a10b188c841c7a50f4e2bda840c18d0cd107ce12f81f31d7d41fe22a849aa0f71bfc01a80370d313b764228edc8bcf179c83d4d3b806600dc4de85fd0af5179e05780b31a7619a20f9c35b0f1625c43e787250e3e1c743e983e507ce0c244b98c31173e25ec6128c6112f223645fb863b0f4a1e9c56c8af71416291c58a854b166a20a4487885f03e6179a83eced3164941ee05780b30ccd41e62fe8574a0ef00fc01d8588a0eb1e9c51b507389a23b1a838c26920df099415f82eea0db16bc2d3815902aa17245a04fb386120ebc7d9506b88b61b9479b50698f4e2be2833c6230f4e2afa709ce130c46419679e8afc9e432f5428284a29e33336c0258eed0c5a18ac78c87d10e4e208c59a88631f9a07242958dc99b9204b278cc7cd1d8e) (ReplayFast.packedGroup 6 0x69c3118e8483ef0ec41848d711b8a172c4478cb913ca3e5a0c2d0b5218606141ab8359089e0ec418481f7041a1b8c3dc8989130624dc44986210d121a0c1d0908d17f611640d389f90b433e5459a41f7830a0d5c1ac844f07620c248148b931312260c47d8621073e0e8484687d117f6069c38f8e85166a16842a288c103ee398c33a4b93830a40a41ab8359089e2e466b8904d0bba177c5a2862d0c56424a227cb91208a113a5c8c9bb136623944d1444f9fa20ec4184908d0fa22fec227820d0dc61ee44c48983126e224c3108683065e0e7c1d081f70cda069c05c8b36889f1c7c7a3844f1bc521361d8830917c2229c6b887b9209a3e7c1d086e902ee246a227c8e51eae1e820c2c84d089e42d41d883091726061422790b51b8a223c5c84dc59ae2177c82685dd104a221c1d885cb061218847c2839f211a00241444b91889e26841d887b90dc20c2465c8b7504021f445c88ac31eae1a525c9c08b010e02343138fb8889f42d4227884d934228fc5d38a43172612c63f48a2a889f0ec4184863b17f612c40c2c9891306224c3108b751dda0e7c1d0908d0406069c14488872052023a031c4a901b20ec4184863b0f9a018c2ca858f188e06141ac8a6113ca268c31590b9207a26244c5898311f6224c6ca86211f323bbc6e28fa90dd23eda0c2c3090762311c3c3802902e218ac0c28897113230944c790b9007600e44f280e3025506161f283e707620c2465c8f4f16ea0cac77689e5040603747f890b9072a113a0b8c3090762311c53089fb159e188c02590191312262c42688931b86365478c406381b212a47ee830907623ebc4c4889312ee260c310898b1b2a263480f83e52052430c6e286e90dd6427c0318627207a3b1c44080e502e205540c24063a03e3ebc4c4898b1b2a260c31090292186371437586e906120ec444989770f9a18ac0318f2ca13f430c81487cd0c563e626e2c3090762224c4bb88fb0f9a1d445ea903d1f32018c2a28dc51c1e3bbc12c8fb316893716268855e80c70f9c1f283090762224c4bb87cd1f3240f447d85431182018c18483b112ee3e647778dc480c70194031501f8f9a0f941d88309216a40a48618faf1312262c4c188931b2a18847a78b7506563bb410180dd203e427c3a886e91d8e189c294509f91f60f941f38bd5089d407e4498eed1e9e172c2ee85289f5f430c81490b51f5d3f7625480d91fba0d6480f90459456286c4728a32a03f0d647e887cd0c220ec41848f471156407c4c4898b112636543118fe3214a17a4069832f04b21d5c2918fe70fd2197a80fd0b50c220ec431d8d710f7241342df86e90d4617447f18fe70fd2419a7f3c7ab158d3f7606c84a907620c244d088ab1fba2624449832b01a642943118fe3a1362afa7eec8ab218640a485a83e507620c2431d8d710f7241342df86e90d462ed40c0817d02ee223c44b8621184a0e94315903d11020a240f281f710ba15fc2ba857102523d1c07888e5158611a44b14f4794ba2e463f48eb49157426c55e46a39236189c76344a981b2283c4e98a4b095222ac2ca858f14da2bac1ac83b106121a8c4c48983112618845ba8eed073e0e843e88bfb0406069c1648b908d470ec41848d710f7217742ef86a3104a2d144a586f312fe223c310839f07421f445fd81a705922cd2472c7e91d6512c6311901e8953292c4e98a0f01b20ec4184863b07ce0f9445585950b1e29b45758adb1972038c315909f112e20a44c48c2510be35c464f85df0391036606c85950b1e23943e983090762311c258835913ca268c2548a6089630c241d88c470f0e18ec4d080290962262444987cf0e3e378c65c89e50951378e5728abd15ce355e3f48ed8988f029c50d8a33188e28ba258c3b10f721ba48268d711bc63d1c6ab4029805600a42588b9f1fc6268a7a3cd7107621ee48268de30dd20f9c4038fdd10c600ec01c89e503923d4c0968e7b90a624326abc9fb1376355a472c3b10612283c4e98a4b14da2bac56d83591972150c84f804b112a223c42e898917ee31843e987cf0b0a0f9c1f2869f0a0e411206cc7d321860362264c6e30eb103664559029218a03643e7872506120ec44c4889312ee24dc1f283e7166a42f410686e31f2a1a0a06cc7cf0e4a1c7c4c58d9511ca0d641f283e707623d1c3718fd101b202ac054875881b3262449b820d0d0619b43bf8f3711260c241978977130622fc310898b1b2a2cd406c883b11c239ec85b84d709913f464fa87e91fa1036649b820d0d0619b43378f3711260c24197897710ee2cd441588c51f020c9c06c823d1fce0194175845d0eb2126413150c587621ee437190bd91ca312c7a3c35906ae3ad43d087e91e2923961f283e707620c2481490b5218642f44c489831126188445f8b7506563bb43e782030e4a2cd44408289074a05cc05c8b451e8e1fe42e78e8f11c9430e84d8a2aa17b0ec43dc86e91ae2413485a90291bc6355a85ad09b136540a684d89f49fbb35c48268c131fe1378e1f283e706122ed40bb8895111e2fdc31083a50f9e1c7c392874b1fba0a2444388831bc6023a7eec20303de0982455d09b1591112642788ab08913f267ce8e850fa13e766b8904d0bbe17747ce4fb781ca3b1a7d7c62b2171311e0718cb9188e327a7cfc6290c4e35c482685cf0ba23e765a290929f2f18b48468fb89f0b)) (q (ReplayFast.packedGroup 6 0x7b42e183e306120e3c1ad84a9075609742f18a55159a29c43f5894983ba0dbc21482b107c2064c4f745e386120d6c1d5825d1e72178c3ef85e71586272453383d1129207746fa87c98a7619a22f1c7c90bc525265e6803100662694461c1dd06de05322f1c30906b61e94563878b0fbe1c142f383ab12e630c419482010d3200dc5e6853b0cbe19a430884151aa512a61ad83e3061212a479c825d10621f7c2f1884d9586421c53345e38fbe179c184835b04ba0f8c38287cb109a15142f1486d9e7e2b122f1c7df0e0a1f2c2df878b12e630c419482011b121a62254c35b07ca0f8c3a383af075a0a742548b1310623b0c4b9897b175a30c46128ccd0b7e178a3fdc7cf18c61c7458d86bd0d661dcc34d853b087e11b22f1c3e31062038c184832d0406080456687eb14aa27742308f3f1636178c3e786110cc607047bb45e393b6294c50b83090e523b1c81e8f791efa3faa230c7eb08c21c52254c74707ca0eb414e84a888c3076c230429d86b60c2433b820d0f1625cc4bc8971185630c45fb8b9f065a423c06e855b0ff6243c436888b0cde19ac14e44a98fbe179c254895f06b6178c454c9731d85178e3ef87050f9616fc1f183090bc6188c426484f8fbe1c143e58a011bea0bf421386570ef921362f687df157e27045318df503ba0bf421345e398622eb40718fea89533b0c3ef839307c625cc48584490b7e17b426e8af30e0a12a226ec5450b5112a655f89c10bc511263e587a50e0a2c320f6c3e302e2097c0f689d914a22c9c5768acb0fbe17f42ba8449179a0f4c29d8669082207741a780cb020111263ef87cb095230a20f6c17104be07b4748835b0612112426e878b06b60c244b98c310656034c85285538c462bf226ec35b0aa511261f283e707c60ebc1d683ab09ba18441ad87470c761124529883115be012c3c5897912f62fdc46c8c251e42208c0478863111a0724177812f064a2862224c7df0bfa34ec83c85e70cc631943e541ed86b605c4184825f03da294c51987df0bfa1e9c51b855306b60c241d583930f961c1451f820d1e0a2f3a0f6c35b07c605c412f81ed1e7211245778a35137a2af457287df0e0a1e942f183d1179a37d429d86690cbe104420a834d18ba1de435782e10a3e1d122f1c7df0f9637d417e84270cae354a224c35b07c605c4184825f071e11242a98acd0fd6178c53881dd06de10a415883e10bfe03ec3348663214a051c29c81130c71178e1ad89db142e0c243c5897312e230c4630832b06521f3c0698203214a19d457e45538bfa15d4069901288930d6c79c83e3061213742a98449106217f42f14831959a29c43f5908688933b0c1ad830912e625c46188c6106560ca43e780d3040619d422446f185fa1de233ac54b0b0e16146ff8507207907b61ad83e306120eac26e8553184607b22f1c7df1a76179c3e58705185215d407d8a668aa70d6c5e544dd932e278450b89fb13ea1f7c2fe87cb185215d4254c18d08c3109c3b6866883db3b0c0f687cf12260e4c1d683af06b60c244b98c3108c212a481e8ec7107636442a9855101d240d43fc44a98a06152c2d7446183da118425444cd95de298455e87df210d12a61f283e71046211c404895712e231843e787470e5a420c56f84831ff111863e783e70a0e0ebc1ad830912e231844b98c311ff2161442188470a9e153441d8e67100107b676187cf12260e4c1d683af12e231840f6844f8a9616142d785a90a0e1334763429d847a0bbc13041ed875a0ebc1ad83e507ce0c2431d81ed207a208c43181c9089e034c224829c889f25ec612897118c225cc618832d0252080c6ff41ed92e231844bc88d90f9e1d1c27e85030a0e41042c58585021615340f6829d95de1e9c57041ed92e630c44bc835b0c7607b414e832d01a611262ba85fd0bd22bf214ec203041a1ff43fa89491042230c378846109b907b64b98c310b7e178c48b87f504063fdc19641718612097c42783b10052287c4d389e9150e05c40f68449053a1e2454485950fa642345fd8a570c5a038c0478f9d110e26244c188930c420cbc803839e853b0ec4184897318422f846b8904d0fa617742ef8b45053911264f489a7143e18ec53d85910b1e295c5448cc712e621343e941ed83da27a450f83b106121f4c22489891306224c310839f074242345fd81a7166a0e444409007065e3ecc06e862302b911264f489a7143e2e4214ec8a9074242345fd81a7166909760718cc716b20caa0f6c9e9143e0ec418481ed15121f4c8468bfb150a09744c48983112618841cf83a1034e023c443900716ea0d5c3cf87e914ed09764f489a7143e3e7c06c41ed93d2269c50f863b0fa621346484171950e27a44d38a1f07620c2453b8171213616542c78a5714f629e407181ed0f9a18ac85c898911f6224c666832f1fe21bac14e8e0e83db150c07183e507ce0ec41848f27065e304c04790b9131223ec62688c10ac616140f68459086a120c418417182e2188c12e41f799261ee20c2c1ed042505c65448c93150e35c48268a850f9e27a44d38a1f0e4a22b406cc7ab14f9018e2a18d970b0d00a6427830904be18ec224878701b212a403181850b2a163c0b889a306b200a20b8c3090762311c0b8835913ca2984315862d0c463f220b8c3090762311c0b8862b03ee26244c188930c4232e41d087d113ca) (ReplayFast.packedGroup 6 0x213651789f915ae3b1c3518c62850707b41d8817104be18ec1419063145627d456589b31e722b0c3c7897317c230c46b887b916ea3bb45da9011115a1b8410084ab18c621b2141c17104be1fac0f683b107c60a0c266884d11563ce446d44cd84be05c40f683e50e8e13344bec35907620c2444a888f11322fdc310898f12fa35c43dc84db0f1e275c5278add1622012c10686ef04ca09a481c8889111621fc5a2817720c20e92266c3b106b2237c184863b12fe25dc776832b1622281451f8ad501a61e3c02590a5099a270625590ac91bf2bb479c8ae4850705c412f87eb03da0f8c14190891156236c3c7897317c230c485948dba10e29ba455c35706b610940ee8a6e909729bc4f28a1b14c6188c856444f806600dc2bd428383da0d641418033006e27644de8d5f0af50a0e1ac8283113225f4227878d15d9113e12f81ed050622644be8359089e0ec444c898f0f72212c6b8484f96fa22b2425c5bf07ce18ec7fb8831913225f47618a4f06b2225c6128ff30096136c64f817d039221844488b448ff7012c44b8c2506b2327c09581c10212109c70182fd044d113e3c58adc8507097c0b8835903da0ec41f183090c76390c5ba89771dda0cac100820301a6035414e90a50506113c79f846186b20ec4230898312e235c43dc878b09b6284c527876796323e9476344618612318442e8461009613342f1c6230b0a00fc241847b08fe290c7a544cd86b22bec51b8cbd203111865688a2f13f22b5c3388b7d1e95113e3f585e70e2a17fc230429d86b22bb451989fb159e012c3c6897312f212ac5f088d90f9e35c480c904111590a0e3f585e707620c2485285750b7e17fc2fd8d710e2a01ec4c4898305fa308431084270572195c1418779074a1c743c587cf0b4a2bea0f6c1710612097c0f687e5053a2b342088aef089e0eac2f1859514e22b7c0718cb90a86225c5e1856308b23ff4589444f853a1f94566841115de0dc452a89db13ba294c50b83e3061220c4212842306b207040ed82fd00f6131c0718adf0a86327c4258bad1862158c7e6832d08b240f41008b13099a18ac3fd44118b1e2e7214ec309053a0eac20887670b2a113c52e8abb01c632e42a188971786158c223845915861c143648692889f16541d587e507c635cc22789a500ba32e42a186c90d86223c42e89c90cd62732227c595179a1e94227884f112e2f0c6128a6b0aaa0d6407190a315aa0dc40258fb1069d213e2aa88de889f1f94364879d081e3172208c29d089e27bc1d587e51a7631044558411158a3ad43cd83590d922b0c1068dd9112a2d4440184a9888e15c2208c7e50bce2f3429d866908221e7a14ec309053a1d9c2ca84a9136a28b452e8abb06b2038c2a1884f158608345db484f8fca1c1436487cb0ca237d43be82af0d2912a62ca87e507c635cc42784a9139226944dc820d11b512a63f289c109521f2a4e0c7e51852076c1b88424909f1b2442747678fca0c2462085e3158a3ad43cd835901c61b245618abb041a11641968ba91005178e3f28b9c853b0a74227c58f1d150a763f285e71a7622ac83c85fd0f9630a43cd818d0ece19a20f6c1710e8e0c2412f81ed053a0eac2f18a1714a6276c5668b2706b63b0c4b9897118623184194832b0406034c2278aef04ba037453881dd06de010456f81430a8604247a985890c5611ec7a5444f9d8625e446c8bf712e630c427b835b0b22113c53845e38bc63afa33ac46b1b1d178e3ef83ab07ce0c241ad8ec309ee3ce44b98971186231845cf83290656080c2f18eeb01c6037433a8ac3140a272451f8a4114ce0f445e681dd1bea131c29d8ad50cca335c3088f508ceb0d6c18483ab1d8625cc618832b0bc603740718329040225c463087051e7e19d451589f5158a2aec2a184831f4a3a342c4467586b60c241d58ec312e630c4775832912f223644b887df04021c1479f83ab0f4a1a644e08447006e2f342638b910cea00fc01c84a113f12e4605580a51fc119d6184832b01ba2e7c6738fd510ba19c458a45e387560d6c1848ec312e630c41948203173e25c46308f390cea2b945028a3f0b221e9c5338af30b86178a33ac3ab06b60c24761897318620ca410087df0ce92d6631387ce93df17f430085ed0c1a26f45e68abc8ceb1c1479f87a5138219d475149c1812a024c3a28d7c8ceb0f4c1e887050d3200dc3d28a1515d10a761f18747053a2c9c418835b1d8613dc4b9897918622fdc46c844f99b6113a266c6f71641113e4ed8a53142e0f941f38adf00961124241847f1056023c193888d05de3b7a224c4a309422f54839429d9d7e113c1f1829d0caa3a8c2f6860d0b7e1f7c21382fd1bea270484385451a86269214ec74707ca13dc14e87df089112a632a84cc889f1f7c2548abd0b2217f43d38a5d0f4a1f2c3708705089d12a63ef83e3095217f432a85ed0c1a26f4266c42705fa37d2254c4a90fbe0f8c3e587a70f4a1b8422784cd0b223a72227c35b06123b0c4b98c31173e25c4630844f1e720ca45028a3f15e6170c10185e38cea1f3a227c35b1d8625cc6188c2b06120e4c22785c3041a1a24745832d088e3c7a2e1c62315e5113e1ad8ec312e630c466d8309173e25c4630890b185613dc3e7844f041a1a24196844701a615e4574444f940a28fc2278af289531f7c38287cb0bfa3a2a0f6c17104be))))) (q (q (q (ReplayFast.packedGroup 6 0xc66337830b121d0966371866b0e3e1f443e781ad0eca0c643528b871ada24fc4a28941005e135c6158be1184a25745b787b912d21d443a9818305462094410806719ae2f5431e888d107a23d441482ed0a62001c01d8039007a280c6aa825908b203ac5cd812b1fa2284a18cc71f0fa21d941f187cf0cd61b8c3fd895d12b624dc4a08c2117c22dbc3408c6918921edc3dc823109ae060c15187670afa1e244608a4f0632288c425c36b06991d9e01f87668ff71c7c3e78505090600fc3e88765035a19ac37189690ea220a447787fb0d022d444c587b709a618f429847fb8a0a134430c85308ecf2d1429447658e3e1b8c16582c1189224f43a946a38762172c2f1c32b176615822d0c37b178114a628281ad166913de2a6847b0b111336123837504f912ae06a830d065511863f38ffc889315d42bb819718010a766f68b6885071a3434784f283db07b41d887b307ca0f9c1f181710e8e0c2412f838f05060f6c3f58449053a11844eb89d914a2284c5278b11041a12ac4ee859103ba0dbc0208add15da10a422c82b105ee0f840cb81930286042408981110a521574499888f09ea168434244ab8e8e118458883e506b225f44bf4461876218ec4a58ec309ee271c5028a3f09563b144558460853b0e3c3d983db0fd60f8c14e89d914a21334537859103ba0dbc0208aed08520ac417b83e1032e064c0a181090226044429489831ae2172c57d855d0a7218bc730455d80360074021452995da150c56e87eb18c2161c2c4861108ee120c7308b190ee21d9435944cd949e275c1d883e7061218ec1ac84cd01c632e4447889711321884612898f1ae21ee42e585dd0bbe2b740258c9f0256072442f886110aa2d1405f8f82899b0d645278a1313ae0ec41f283e7061218ec5768add009613344c489831126370c626862116ea3bb41958cdb0406034c06a85e315f617a42bc84470a5212745ea8f168a5311ec23f8f4a899b012c1ac8a4f1426275c1d883e507ce1d1c1848d710f72136c266888f112e18846308c250a52327c09680df01aa15742a585e30c4621742c28673201e1f3a2aec4db0bc2246c48b829b10aa02fc1d2452982fa072442f886110522444315847f1c7a1782266c3b10f7235c41ac8b7519b608043b3429d8e8e0a7429484619d8625cc618835b17c235c45da8309076225dc3dc84f70c7611842c88a3313f62b3c4e0901088c33b0c4b98be11ae20ec43dc84db18620d6c5da830912ee13dc31d89e51436297c35187fa853b0ec4184835b0c76097414e444988c205c412f838f03da1ecc14183db0fd6179c1d883e3089225244ee444988c207b40b88449099911860b8825f071e07b43d9828307b61fac2f383e308c215744a48a6e8abb07b4294835b08c205c412f838f03da1ecc14183db0fd60f8c020884b197a1572426c1dd0299212e1ed8a6106de0774214814d0562212a2aec35b071e1ecc1ed8b810ab9212e0c983e08abb35c41d887b909b61b841ad8747061218ec4bb8b751dda0cac5da820101a63cfc852884d1186212a230c17104be0e3c0f687b305060f6c3f583b107ca0f9c184863b06b2118412e80e31972284c527888f112e22646308c25131e35c42df85df15ba327c0e081c90cc6217c308882908fe3f12230c17104be07b4141835907620c242ae8aed15ba11844c48893189a2dd4195820301a60354427486d8c4e318a427d0a515f6275c2f1c54b0c46178c3e7858510631af466f4461949e284c4eb863b08c2223c63083b10f721b846b885bf071e1ecc08c8add0096293c50989d706b20f8c31d883116322244427483187b61fac79f82b3044e0f8400f8e03031e27cc33144619ae20ec43dc84db0dc20d641848cdb16ea3bb41958cd70402080c48d80d50fea3cfc2cf855108c115760b8825f03da18ec14ec86d053911261d883e50e8e0c244be8cb885070a0c1f1817104be11242ae8acb0fd6236a2aec1ed0a530d6c1d883e506121e3c4b9897909ee3bac5f08c31114e23646b889770656172c2ee855d172214a2224c28303da0ec41f3830904be18ec1ac825d01c632e444c898f1ae21ee44188adc850707b41d881710e8e097c1418449115627742c88aed06b6237a4eeca6f14ce252e1ad8f3891570ec41f283090c760d644be897f12ee3bb45888a05147e2b54761804b12e612ac5f090ad2031112631d844915962af42c8886d14b911261d883e30e8e18ec3f58449211222ac46d85911d8613dc4f289a31436297c4b984ab17c230c46b887b9176a1fee8569010889318ec2248aed053b26ec27b829c88930d643f583b10c7621b456e804b089222644c787b911221fea464c72f0d691fee44c898f1ae20ec43dc86e1111e31845278a1313ae19dc1f18747109e2c6479f87fb01be4302427cd7100960d6442790188893012c5278a1313ae0d6466d8b751dda080446484491ae123261d88b7504023bb45278a1313ae1d9c3dc84499312370c4648f3f1632120c22448c98dee2c7a3b3ceed149e284c4eb86e109b63cfc3b3486d86b219dc1d8874706123b0c27b897312f22f8461888d91ae21ee44bb8cdb16ea1b8426d82011e7e2134025886d0f9e3c8418483b11d8625cc618832b01a62f846b887b909b616fc4bb897911b213dc2bc8fe5088e3b1c01f84a090db012c82086f31296232447985351c95) (q (ReplayFast.packedGroup 6 0x30644e25011983e27127fbc357069e04247bf89c51e8e26d278fc5d51a4936264da8d89002a004c00b835713aa276431a892f07d626c478f89611ae2172c49887ab12293c7e00a8013002e0d5c31a892f0fba1e7478f891f06b226947a3804e9b130054009801706ae27544ec8635125e00dc4e48d89123e0d641068963134a3d1c4e2805b12323fdc3d489609fef3d1c4e28bad185600dc4e485d51ee226e26c4c9d513b20d5c01b89c9002e00540098e051e3e24ac7fb80251b1209644b0900f8fba1e727fbc3571bc626d27f8cc4900493c7e01b89c9002e004c00a8dc5125630ac3678025137236f66de8eeb92c21e944984dc5806200d4266c6c7099927563c48973136a27544e28dc506ae00540098017006a00cc19b892f06b626a45d68c2b006e27244cf8997004e307c7028ff112561e043c1830d06160c5418b8b6f0d0a158426d84530baa175c3fe896110423d4437380249b8b37144d28357002e00540098eeb125e0d6c4d48d8b12c20f144d883091fe200c401a83fd1e3e0d2413c4ff1806e272400b801500263814495866b0a86243a775c3ab002e00540098f05175225826e2c3570066005c00a8013006a0d744b189ad1e0a0cdc4b08d8b87562ea24eac97118c21e1c2aa83570066005c00a8013006a362c4ea8dc51256258c500892d06ba381a6e2c9b506ae3bac4d486c51bc5362e630803713920d5c0198017002a004c01a8dc5139a26d47f88e05123e0d6c6c54ff1936a31841ab8033002e0054009803507c61f4438e8ff10692091c48f835b06be26b44d28f1f066d3fc61a886bb021211dc7f5c5430b1137166e289b49c0f0cf44d64dc58f0e00dc4e4855506ae00cc00b8015002600d4500892d06ba362e4d68f05066e25841d58e069403362c42641a1833e06843e9494985aa0c1247cc2df049d01ce09c8116806f0054009801711f227644a4892f006e00d46e28a010d9a247c014891900e61a627f2c2e1049d2526019803506d60cf247cc037006a25244e686990d2e1af447c8787006601cc4d88fe50f661f1c19f81f29fcb005c00a801312c23f9401b80350d321b8400b8015002623e448f8eeb1ca501ce03880730f5a1ea438c4fe5806a005c00a801300660eac19f892f126241ec4b083b10f5a24627eec36f03ba10827eac1b7022d25264a489b49c6f093c1aa4949929227546e2cdc513a1252600b8015002623e448f8eeb1fba24bc3c589791b2a1d1c01b80350e3e00a47f28fd51c6e25227f2c017002a004c47c891f006e00d41748e370ea53f76019803506ca0cf2775c35706b63baa7eac99f132e1f445ea87cf035a22e247cc037002e0054009803511f224ac4b18fdd004a1e244bc8d9516ae26e424186990dc23f527f0c5bf0f6d3f561b68031006a3f5413c82310e3e1aaa6c5c9bd137200cc018859b0b2e150c24181dd1b1616227eec36d0d96378a7eac2e70e3e1d4a7e9c36706793f4616587d09f9b07c40f3832891f300dc01a88f89f9313e429a4f179e2e0cfa6afc4591abe33226e2c037006a37127e0c5cb0f753ee62a285cb0ac131063f28c409f6f302448a4fb18baa35c27d7c86904253ea61048fd29f3f18ac23f85849f3b19b43fe4299933e265c0138d250d120a643424f998d8e1e827cbc7a912313d1e2ca8f469a771b3c6f14435841a265c0138c2b18623cdc341832d086a19bc3fa80d501ba34ec4d24f958dda3cdc7c2c4d70f6d3e0e1db904a9efb0e144264d2f9a5e1622731ce6313893dde01b80330be615e27abc3bd100e22ba7a8c7e1192d07ce00b8015002607cc4974d3b8026005c00a89650b2234ea7a5c4830cd634f27a3c38910993ce622c880a9e5b17743db4285850a246a426c03300622132793c59510993c8619e83fb067d3c7e019803107fe0fec0a14f198c363f021ddc807115e0eea78bc3ab1ca53c160198035079e0cfa775c63513593b9e68389c49c8b0f9c722425d86ba0972762c5450ac13b0e26884d31a493a760c1817f1a352fae3928bea9d1b18ac6094e858c26351a73dc3b11ca5399e12183f106a5383e7af87cf0fa6267c4cb80270f9a0b3c6e08e0f0c89398e00b8015002616fc2ea8ddb12c919e65f087b7175a243c33c855e9c1f067c5a34dff83ba10a26f1c031006a378a49ac20d1269378e17f82809b8b1bdc34c4daf8fd230da6d1c3770f41354e106899f132e009c8358d5316e1365e336866f0fe936260388031006a09f414082d3060935be1068d6e9afb15242a387fa9adf11645b8832d0efe42626a8c017002a004c36186cf1256354448f4d6d87161e7a6afc77f0ac5354e336866f1681339e73d812a99bf19943c98660933326641954cbd84b22582632c14d029206c40f14c478a8635bc6614c2388b208345dc4c01891a1aea5e5d0491a8d2ede354810d1dfd2ece22d845316812ea62ea87ba972721744c14b81838219125bec7030e0201ea5b4c383167f03f419d49ef80ee01d438d49dd8b1227066d786a8931f12142438b3687af0f541eb807a92fb1514773497793121ee2405c54301c6202c2b149498ea22e143c5493d84461a52488c531205623c246fc9371126236e34188ab8f020ca20dac1b503bd2246848868090bf088c381870106720cf40c9807a909f19bc18588c08ff7081c59f476798921f441188da28ecb0edc31ec6ef0f71) (ReplayFast.packedGroup 6 0xa6201ac1f3137a00dc4e489b908b2005c00a8013004a254c3b3879112e62eb42a18563006600d449680e31c0d009e01b89c908b21d9c3c88973175a30ac4da899f132e005c00a802700260cdc4b08f05125e038c6af85670ac6136c2eb877f1afa2dc219bcbe1175a00dc4e48033002e005400980350baa362c6dc833701c624ba227c5cb1ac907ce4da81f30df2113c0849011069d113e0f98017002a004c01289530c6a24bc3b3879112f624a44b88c6112e630c45f08c21089e26e237cc5911099113e27b81190aaa1d9c01b89c9133e265c00b8015004e004c21a89151eee25843b286f9089e16444e286191c92161c8278efb100e1e0c2a787f5107e081c72046f98026005400b8f7712c200dc4e485bf0bd21edc4e286ed0c32383a2d6ccf50f7507ce00b8015002600944a987670f2225c4630897317c224b40f981090b5a10d43d789148b5b005400980170c6a24bc4d88017002a004c21a89151eee376c85d8960886b152c6e841f3802e0054009802512a618d449785550ece1e444b98c3117c200dc4e489b5133e009c629834f13620f8c66d8c09122a30647bb89610eca0ec43dd8f7d1cf5009603989b9136a1d9c00b8015002618d449781f3086a25944ea8de50f2600942d686f918a6013c4d846f980e2005400981170692026c0d8824f08521b0c18145ad80260d341a8849587e6045a012c017002a004c6e28d3b125636240124435938a00dc4e480150026005c31a892f08b210d448f8543092a24ec5e1855f0b82175448a87a712c1125601b89c908b2005c00a80131aa2028479b802501ca03743738d52886b00dc4e489c5002a004c00b8dc51a7624ac012852f1b7a00dc4e484591276233c80241f3806e272400a8013002e18d449789b91e8e1fa44968411137a116407181f312762f0c5fe41f3802e004c00a8f47125a18d449787e9082226f40718037139211646a88025014226a46e28dbd125502861068d6f0f022dc2039c9b5014227641cb8013002a005c4da900f12c218d44978037139210d448f8767004a268448c8c5307d601c40f989cd069a093418180730fd2125408486e3041a398c40687b70efe26243598c4d08ee162224ac71d069e01cc3f48ee680e7004c3d18429036201ca21ac017002a004c6e28d3b125600940f9ccbd0f3902864da8767006e27240188017002a004c01a879112f22d5c05089a904fa091c6f182311fe224aa050c033006a381c4dc81f30ece00dc4e4879112e231844bc88d917ee25cc6188be1185626d400b801500260834280843508ae02845b78683139a16b44988765115e1be44b040a1806e272410683130dc227440098017002a00dc4e489b904a222bc49580a1069a08c45cd849504c902863c383eb07e20fcc4d880a1204a1cc43f5902a915f005c3978f310d6a08c413082e71bf116b601b89c9133e265c00b8015004e004c3bf87810cde19ac194832d139a24c40bf8f3119ae11dc3fa80b70b1110d601b89c9041a005c00a80131e6e200c37089cd12621cbc79886b508ee08c424d82610a460b9c3bb41f384a21d9c01b89c90f2225cc4858c311856005c00a8013004a41144b28635125e083421a86e50dc61b9c4b08f7703e61406226866d0d0907ce0098017002a24544b0892f132e009c0f988af065a0cc43c1830d061605d40c185a90b5a1ff42808e92915f005c00a801302fe37647cb41f38026005400b892f0f0e267c0138cd7100e22bc82481f3065141264cb8027061a0c2c3fa41f383e60ef221ac017002a004c01b89c9004a1d9c3c88973185641144b28635125e0834128897118c225e45fb8d9518622f844da899f004e1a245b78683089a115c4e687810cde0ca4196817f209225847bb8915086a335c14f826909321d6221ac037139208346188c2b0d061e04196866f132e009c21a87f5138a184c7f4504982fe0eac00a8013002e18d44978025006e27244cf899700e2009c1d887651666246466b85bf07d6314c3fa844f069a035412689a5060604e421050458ece00dc4e4879112e62f845d68c2b136a00cc00b8015002600d422c90451e6e26b478283371c322582822c0371392116400b801500261b8c37389611e0a24bc1068b710efe158c06e80e51aa540e60848f7e985f0424617502b8a721dca814cbd50a69407e23e84a0a0331e9c48a4ff7821231fa7bec6ed1235374631185869b63152c30985868ecf26d400b801500261d9c6e8892a8ecf0d5c00b801500261d9c4b28db112a618d4497835b13520d744d28f7d202238126e8c017002a004c3b389651b62254c1ab8635125e0d6c4d48037139200c401a866b0f1225e45ab8ff713720bfc2418dd104f13fde01b89c90cd61a74018803513721b442418dd104f93df62c88f7c9b630d5c00b8015002618d449789d5125a0d644d489631b8a34ec4958025197a10446c4c037139219ac00a8013002e27144dc84831b1225847bb89150a96184c38f8db09b1300dc12c89c8997b00dc4e48017002a004c3ee8cbc93ab164c6f2476793aa26246268c210f1227647fb80150026005c1ab89d5131230843c489d90c6a24bc4a080370ece27224eac357006e272400b8015002627544ec8635125e362449f90190ecf24b41ac89a912c6371469d892b004a1c7c3b350199b1224144ea89d91fef3fdc1f189b51e8e))) (q (q (ReplayFast.packedGroup 6 0x2c4051899d0b7e1edc3dd86e1054e160c3e987cf03521c741678777149a1c947e886e9166a28d474e8b448b070b1452a82cd148a3e5c08484a90f1a25c44b98be10b7e1edc370860d18c218642c18a3d0bd228d468b84470d250b1616286ff14910b161668a451f2e0424254878d12f22fdc4b98c31175a024c04880950d261a54223820120223cbc6d48a35058a034c19683091b1936a605780ad0a86158c06980e31b51404634a82010d26111c08484a9146202bc056806d127a08745109011146a11b42a18563087e034c0a28a1d0096099411886b8a02311a445e80f7058b15d4162860c895302bc05684a8990b111c64287b6a00b23ac4bd87889fa316fc30685e9206628f27cbc093012202543c4897118c210d47a6cdcf147136d61ad8db49a730d5c1af8d389b0302cc05786110c32198451e4d178a860b3452280b3015e02b42c285890c2218640848a3d0cc216fc2af8bad12e61e34254c3570296345c50e42cd89521e244bc897116ae0b345188d3398c2278405980b1014626742418cc30b1637943bf854f0a9a1c7438f87290fa61aa45268a4903521bdc77f8d810eed0b366e582cc89531e244b88b730c3228f40488093012a188c51c80af0c2202cc33085e9146a150c2f68a550b7e18ac31689e1014626743c48d6512e62eb45f08d330ac21edc3dd817f09b20a9c5a28b350e563f4435542cd94823d3451e861914823d3451e878912e231844bc8b5712e630c404a80910cd602bc0568093095228747cb857501a603f479790050212052c1ab892f059940163c4897118c234cc2c542cd9a6631844f080a3133a16142c586a91bca153c2a682cd0e5230643fe8fd7835220aa7a6cf4d0bcd12a6520878912e2318451e8f9709521e244bd892912e630ac610866b13c2028c0498091133a02543408685054a3f5c51c87a714aa341c12c8dc10dda3e9460c872b00ce2d1447a8b35035206847008ff18a6619227ebc78912e231844b9866b13c2028c4ce854b181210d45b6890f0b0a0b3c086810b03d6263a7cbca350a8634cc2c24f7d81fa15d27bbc6850f020cb27a6ca2d0fc61fac7a3ca5504b229325cdcd331735382e05880af1c152fa61f5836500ea3c440c4818d075210843d682d117d20ce2788c36506753c1617f87749dd71b3c773c3750f393a4e1a888f9069d39f60ca8ca31cc700840814e07867a0ce40c98e069c9f0ce4720c3c7079201ea707c33d06721a5434b819309de381e15b807a9bef0b3c30c8f7f0a8606a42c28507195d301e1608c069beb1b1c5d54df18f6e1eec37483b519ad2ede5b98c611bca16142c587290efe15342a78bb69bcb2dcc630905c9bc713c40cb807a9bb7154478841878b7a1ebc0d7818702d5056e48585a709ba1f4c28181a5017205cc167882310562cd442d87fd1f02056c187890e967b18543c4897312f62db46b2890b1252116c22c84dd0fa63d7c32181a5059e2cf26e8c5af0b4e06940bb8e7c9b8b1f2c2bc8691067d36f649b889311561a12122c6c5048a1ad2679c6ed19e507363f38dbd084a073403d4dbd8fce0bf42114d8b87620edc459c3e91166335a6c4cefb0c861914292817b168d35f63f082ff0ef935be017802d0d11354e33d88aa8a5b14b42e98d1c9aa306ec08b429d885e3f5a009c01305390f5e00983d68abb004c2ae471180261c425bec01316f9217e009885e8893004c2244d3b80263d3250ac013142927de00989f6812f004c04b40438026010a4c8c013132102660098098808b004c02240478026011a4c0c013130133d60098df68e2b004c38a4cbd802637d2614c0131c9d2ff60098df0979b004c6144b6380262f322fbc0130bed28060098b6280f7004c03d49d989de11ba4eac46f0af1274627084c2939b062c0b549c98e3a1aea4e2c295057126f6155828c935311646b24405879e10144d449b98c461f3a4dac18d084d26c60c881e0935b004c022804306a126a60c6833a934b0cec19f83810451268660f83528ff7116c22987fa933f04343168586932f1cac3534963841608145a0496186da0fac702492f840e0c2c196492d86da0d4a495c78f123f24e42b149158a8622be07186f8909b1b3c3d144118fd2104223cc6cf16f1009623c8b748027009400989ad06ca26d2406c04b1e823f24250476792e21d76630843480671d7433240178d8a314200ac3011bf1004e00b80150026258c0198013002a005c77540338ece005c00a8013004a0dc44a9836d123e1e444b98c3100651be622c8bbb014118d624183378a96184c2c242998a96188c66141f3821a18947a94073890601c622c8bfe80df012c80f40378ba21eea01ac6290fa500ce01b89c9002e0054009897f12321eb449840318772037c198402785a610a2012c767006600c400b8015002626e401289530f2225c463081f3137a00d44e28597004e269481c8148806b07cc4de8017002a004c01289530ece01cc3c8897118c226d40198031006a28040ee89cd028604240378961086a4062037c0150026005c4da8037139226e44a987670f2225cc4b88635125e150c618806f00e226c41848b751cf619ec42e4071806e0fac70290870fd61b62037c7b3006e27243b3879112e62eb422c85430ac600540098017125e0374692818117c230ac4da807100de0eac1f087b907d63814377891f041a) (ReplayFast.packedGroup 6 0x361638f8a4d0fb236126d2c597023935ae39387569ac716446b34d0d8f5e28e2662c5d10b9e2d122f3c091012602542f386231e99304e2418d6a8c1b278405188b88bcf179c51a860d145a1fa4528811d0b2228743f58a4d1a1a29543c4897118c225cc5f089e10146024c048899d012a1f3c3e98c130e4e373c51c854b133e20a404788bb07d241344568df09083007c0b5460d9b9e02cc05790250bce28d42f4860c8bcf150c6b185e70b2a29443c48973175a424c6b185e70b2a29446868a55145a28c43c48971174631844bc8bf71b2a25cc5f090730aaa278405180930122267404a8cc50b7e177c6d28a4d06de41ec66b8841210e28a41f58e0b1e5e20a43938c070fa21d5c16590990b12120c24b8a451c0a28841ad8266a133046405780ad00d204240878143016a0412849cd630bce1654528878912e23184848c62d0fa642260d48586a10f26740518b4513c23b1c84687d30c5a2cd283dcf83209a28945148e0b87d6382a6d2cd0d14aa28b46b185e70b2a2944518878912e231842aa80b3016202bc3f58e610c221f4c66183e3148a109c2148da5075634b61ab8e52998b358c2f3859514a228b46868a55198a18ac3168d2d149a1fac3c480b3016202bc4b98be10f6e1eec37083ab0ef240d42134d2d9ac616545289073145a343452a89e10162028c4ce878912e62f843db87bb054e0eac74e8cd71052423451483eb1fb933166868a551ac6179c2ca8a5120e62784051899d198a29343c48e8d12e625c45f08c610f6e1eec3e787d30b0e0a9c74e872703522d1a662cd630b2a29445168d0d14aa1fac3c480b1015e25cc5f087bb198a1f4a2f3ca2d0bce1fa469650739a1a29542ee90730f6e262447d8d0d14aa150c22a8a30a0e7343452a85dd145a358c37484d9149a1fac2f3859514a2418e2a18d64a0c3177c3dd44558bba11542af4da18d7e1e726b1cda10bce155405980b1015e358c5268dcb0cca18443e7871d0ef6166c50e89e10146267436486cf0d8628c45208a21148a01cc82ec483176e234a81ac3e30739358e6d085e70aaa166c3a38da1016602c40578dcb0cca18446258a45145a35741be8d629abb025404980911e5e02c40578ca106e205c46ae84289b4336843c385552069412e37587b9053e1d4a824c36d1c093e9e2848fa6974731845d15045843a0cfa81ac59b0239407e1ca8fb8996f32dc4b944fb89f614243a84d0d9a1a407a7b0c727166910e62a18c610b0a161c4f080a3133a19ac21c87cf0fa61c9c39281a9166a3e040858f60965b1b04596480b86b2202a80fc7a7203e02cc05790258cca024404a8638a03f17b43065019867a032c5fe501186aa09c41a74b5b8f122d6c3424f97975a3242726c111028536d637687b69b0308d43fe4d3998622f841dc8e4d066134b608e8a509a2f23c42994cb58dc632d265bcbe1106b172c3db457b8a8636ca2b9c483170d13f66308cc28953175465b42cd86123572162c4771e6108ce05880ad048e0dcc13f411d859a29145188f970212047425486c10d7a28845268d390f2225cc4bd8bad11d608cc7dd8d81106a13f2119c11d1f2e04241668a4509521b045108d390f2225e446c8bf70d7a293451889e1015e02b405180930122267404a857301a602dc0a28a1d021a012c41a8c131a2e0c9c16287fd1e5e08cc06f80e310523b7c51a82eb1fa215ec66b84470a563d0268bc5731a2e20d67cb8109015a02bc0698145143a04741668a4509521b045108d390f2225cc5f08bad0d7a29345188093012202543c386230c32360451c8a3d0b7e3f442f385ed146a29543f78ccd0f7628941d583651a5915ce08e8f9702120b3452284a90d82288469c879112e225cc5d686bd149a28c42b9811d1f2e04241668a4509521b045108d390f2225cc618867713c2024c048899d012a345c1628f2f1b521ff441a854f01822172119c2e90466099a6d4c30b2069345e7cb8109059a291408e84a90d82288468b8d39815e02b469c4d1794620b34522811d09521af45268c130d8228847cb89e101461e444bc8bf71a2e0434025882b0e4e0ba43ea82cb04cd345e08480af015a28740a58c7186de28b22b9cd8109fb16fc7e88d1b146912a67cb8d170b0215342a787830efe0b34522811d14821e244b88dcb1b0225cc6158a31175a25e446c8c61095228d43e987cf059e06a46188093012202546388f2f1b5213f4392849b149a111c36285731442034c6da4da993c2028c4ce8b3510561fe442282071ff21a141ae8447125e034c2b94d17859a2914520878912e2372c6c0897314623e5c63087d30f9e0b3c38e81a91862278405180930122267404a8f9f0b0a20ac23b847b18e21aec7978247063228843fe835b041a02dc186832c98e3372c6c08f97058b1f4c1f18109058912a608484591b5228943e983e3058b2f5c516411d94620b345228f97021212a43c6897118c225e446c8bf712e62eb404a82c51482372c6c0811d146a1f3c38e86b318e2123208ec10913c202bc05680a3133a150c22c85850abe158c23b847b01a606047f48145143a047425284d30d7208c41238a2112c60992162c2cd148a3e5c08484a90f1a25c463082c51b021f3c38e8d17146a150c71085849a2f3f2c04a8583891a1aca162c2c514aa28c41668a451f2e0424254878d12e62f845d689e10166)) (q (ReplayFast.packedGroup 6 0x294260ec59307161e824cac5e7147a024c04880950b8a343246bc8d714a2373c2f38a3d0126024404a8a390b8a32ea46bc2cd1482288446b8a450d7e265423b86b30e3a41ca4cac9951a2629324caca2111ae29141668a410d7e179c51e8a3119aa28740258091012a14bc2518dc312ba1d4438e8ec9091a00840118469022e307477c48d78bce28f45188cd5143a012c2418d13149a14bc46b89949a270b345208461145926562f38a3d0a5e265267ec6bf0f4126564ae899499ab0b34520859319aa29343648da299f71f9c76d4cd58b260b3452085e7147a28b41c487a10d7e2f963a78a44973707ec11448db81fa15e2459cbad185635ca416cc2b1862236a413c01f03f22ff221cc4590baa32d2219c66f03ce1a0a166c82d12f22fdc4b98c31012a024c0488be51e5e0b3452880a3133a10e450e835d104e288410688b30efe1e0c49a8b5b06520cb46a482a709b210cc06f8067104a360c465888d14aa1174371804b20de2862459c095012602445f28f2f104e288410685e7147a20b44b98be118562784051899d1166295472487651f2a0c644108b9b061a1ff42808a309737267405182cd14a20254049809117ca3cbc2f38a3d087228741ae882d12e62f844598a550eca3924615882714423e544108319041a30c44f0832d121e03547ce48b3812a024c0488be51e5e179c413804f1b19209e416897916ae25cc5f08095012602445f28f2f0bce28f451689e1014626744138e4511662e6c66a8a551fde33444144cd586da02c40578c710fa61f3c1f1871f08521f845264c718bce186451e4b9b948a28b42f38a3d059a294441688271166391404a809301222f947978309087228741ae8973186230ac33b89e1016202b4051806b133a0db46558cfb0d8a08041168a31149a0cb428081e5211a035459b48b38bce28f405880ad0c3a318c3e78a450e4a32ac3628a4c904f0254049809117ca3cbc2f38a3d105a25ec494897317c2028c4ce8a29104e295472487651736022c0468bfb1ebe17644594b9b859a294404a809301222f9479785e7147a10e450e835d105a25cc5f0882714aa1d94724825112f624a4612897916ae30c451689e1014626746388b9b0dda019c4128b4511ea21c41b683eb0c1a38141d58a451aa6334459a81c30c3e19243e985332042126424b8b5b0d52081c11c4cd18e561f44165908697370d745cd4c71859a294404a809301222f94797835d14aa28b43718b9b9ca60eac3064827945a0f14306c0b1015e0db46684439904e28d4416897118c20254049809117ca3cbc2f38a3d0c32150c7a98c190f9e2e8c21c81a9059e0c2430644398a86179c51e8619105a25c46308973175a0254049809117ca3cbc4f080a318321f3c487866b087237da413c82d12e231844bc8b57012a024c0488be51e5e0b3452885e7147a19dc05880ad00d628c430c8fbb19aa2e6c1ab835b1442209c63881e50cde08b467d8279148a08c467e482798c2153c7f48fcf1986209c522810919f3091c1a84c71859a294404a809301222f947978b9b06b60d5c2f38a3d0c3220b44b88c6114623eec08c897911b228b44f0899d0fea1fe440b804d204631c452a8c1913c202c405780a307c640f467c842098e320b44b98be118420254049809117ca3cbc2f38a3d014626743b2904e9737179c51e8095012602445f28f2f105a25c430c8c6114623eec66a8555023231c45cd4cd58bce28f430c8c6113c2028c4ce8783061a0c2c60c87cf1746161c3fe82cf1fad2e6e2f38a3d0c3220b44b88c6112e630c404a809301222f947978a2d0cee02c40578cd517362884027820d14520ca41f58d6899ab025404980911e5e2784035899d040208b4194832d03ca05fc75c4b9b859a294405880ad19f609e4522823117352f961668a511922360c52a85e7147a024c048809519aa2f9231ec3b30c792f965f08a2d1b0629543dd83ab06ca28b405880af0842179c60f8a3c97972f943c4482d859a344a254c37b167d0b3651684a906fa0b342f38a3d016202bc7ae42cd94920b3451684a9105a29546d385e7147a18645188093012202543f38a4d17961eac2e28a388953179c51e8619059a28c451680930122025425487dd0fce29545268da7179633562e28f4c89530b345168a491aba02cc05886c30e5e1dea166c4a9146a372c5168677016202bc035806900da29143358cd51e8e2924166802108de15e407b87ad0f4a0f841b8842a859b0b342f38a3d016202bc1be8f5d983e10a2166c5930122045c52285e7147a18645188483012a18dc6e580b1015e024c034806d1e5e04042bc846f08820dc4629842902d60b342de8d3d0a9628e27a3ca2d19aa2e7271dc811186e04026c2c0210201335651687dd0fce3d1a254c5e7147a12a45228cd514aa369c2ea87b7131224dc47d8a3108b235ce71d855e99ab12a45228a2d0fba3d742548a45145a1f745f98095012602444168f2f016202bc1b8842b078a05c451444a9945a335452a87dd1ae612a43e84cd5895228b412c8a4d0fce0dc405880af19aa10a2254c66b145a179c51e80b301621c7438f8d85149a29543f387790dc212a451850a3822e3a4a84fc59320b5426622d8d64a127136c26a864aa10f19ac353507b96da28e2839c5e71a0e28f26d3c6e3149a1b0c6d3502583f208a2705c6e719ad) (ReplayFast.packedGroup 6 0x24f434b84ef1c0d35a602d8e409abb0acc6a1c19707bd34ee15b82b5068134ce07c837b067534563c4897b125225cc5f086190a8617546838e490c8a350c7af87d303420b3c4ca40338eb600ca510c05b06a21ae451086b48a4b120429284a29a27016c2fd85ff00f5343600f8b7b06d6032c4b6491980b6006c00c801d1231213616d828c89870a9c5a24153870e1f9c42640db8a2a110c26140c9968a1fe406d815301912db60108116967b2db42e085450e3e2cf251cc1b7147133a60c681de99bb1af435a4a4d837e2932669c1dd0ccd330643f8cd6995f0bf42154ca18dc2148c3b944df8a1a137a644c5431b9931c612f8a8c98db096454f4c45848632925d7c04b175d2f96120827c975711645c34b7f849a1ad252ac7e9152d07d60fa828894a318b43e981a90b1929363178f2e949322fc3e987cf0b4e0b3c2818cae948b09341b8834c9483184c3214a3d956a1b8c5574a39819e05aa51ac05b00321572518c66b0d0128b671a8ae30b962bc2514c6131a7928962a1848308b214bc7fd8cc2944306ec5ae4a1d85c2025602d80948e7f38d43db41ed862607b2014c25100511a8e2a286a2809f0c4c027473d8e7a027c39f4911815624424f0c54520d926f621b8e80933b0ee46c541ed84a207b24b1c02d12c51fee01687fa931f00fc4c746a386121a8a0b8c31302e1266601e8efe926b0d6c49a4995814e35fa45ec9cb1e1119d63838674848b1cdc1224529807e14a23a1c36d1ccd179e14d8d78859b0b647b4411d83f626f2059c0cf1fa902c602d8019003a006c4c040a380b6311204ac01b1a75024e11386988123214c480406d8756034c19d405b80b628c2035c01f043a2ff202dc05b145901a630c848309363794469405b814601a41668a41016602c402d86c90fce1df202dca49012a024c02d8a45149a1c7c2f38a3d01221eac83d405b80da016c1668a4100d2024c03580950d7e1a5408e801f0f5a41cc14687ab0e3a130c36f411d859a290435f811d1179016e05185e7147a0b34520805b08d228d403484470126024404a87430fce1f745268a550a5e175452487ab1472151477980ac8e87008c1668a4100d2016c049806b012a265452489990e861afc3ce869506fa2fcc11349998882008c049806b0dbe1eb41464995859a290405980b116fd01a60348a4892b34154763406994a20b345208069149a31b4522878912e225e45ab8c711a6502b630a85c50c8501a652885e7147a14bc3c48c211b06295403486e90dd6186405642e9975a34920bccc071ad5047604a802303f2123435c405b859a290402d8693014705e4524405b859a290402d8a510d921b3435f8a4d1442291424185e7147a14bc4f080a3133a186438f8de5124225644698f330c921d5c3a884a309360ba417584d900962d14706819f0fa9016e2f38a3d059a29040498091012a1e1c4ca86c10d7a2934524811d0b2e16747e888db1e5e016c6cf4179859a290437086ff02f126562f38a3d148a0b34520878912f225c45ab86191a65040600f81008e471c8c7bd47c197fa406400f8e9282f301a452a40ad8bce28f45f5892513c2028c4ce8dc10c921f3c5a281a11ec101a62f380ad14a201a46d240ad945a0b3452080ad08c22932056ca310bce28f40348a350baa14bc05689251a3902b62f38a3d0a5e02b45128a21145a0df40348a350a8617544f080a3133a23ec626856108aa034c19d83ab0f82262c4c68d95125233fc3a88d470c960bac1618fa70c3605e45a340af8d920e6a056c0ad145a01a451a85e7147a17543db80af00d228d44c48c4d06ae179c51e899504be28a481c8c52932b0b345208461149a179c51e8ca117c902be04a809301223cbc5288c93145a179c51e8069146a17546b887c114520eac66940ad815a01a451a85e7147a175466040ad80d228d42f38a3d0baa32244ca8a51012a024c0488f2f00d228d42f38a3d0baa31346668d1b143a034c51a85e7147a02bc05683772072050a4cac069146a179c51e88d78baa3582238c3b1133101a62f38a3d08e2294451888d7012a024c0488a251e5e01a452284830c320dd45d581090b1626544824c838d9a30725d5c5e7190628f24cacbe10f6e2d7c4ca8a28944b0b3452086cd016202b45d5460d8c223032238c471143a02540498091144a3cbc663897317c2235c3dc8b5f075628a43068a2c88e3235c67482cd148211c446b8cdd042e22f407880af015a393266ec47111ae02c40568cdd01e222f41b9823f04f1337646b8cdd19d30e145164cdd80d229142f38a3d11ae0b3452080b1015a0a043658a310f122934241897312f214bc5f088d909363f846744cd581fa0dfc19e4a25859a290446b82230f1225cc5f087b9075613061b38338894f03f42ce4471859a29042f38a3d00d2024c048809508e23b3c3c484a712e6242c52484c1147217142a586130b4d01a646b8069145228946864bab844633725afc3b10f71289646b82cd14821b0405880ad1a2a235c1668a411ca639ec1d58a25145a088c119c379067101a62f388d7059a29043608cd500d2294408e82330b3901a61668a41012a372c034857908d222f42468b5e80d30b3452080691756164c2b688ff02012eae1668a410d8201a467e8bab07160402686cca114a1335601085e7147a0b345208095091a18644ca8cbb1c5a)))) (q (q (q (ReplayFast.packedGroup 6 0xfc488f83e3191640ec2de9135225e025435886af0a42139c2a04c8ba07616f436c82471fde28d40678099087e322a89ad1350b7944e61f1834b07ba100c89c841107e21fac88f83e3088e40ec2de90dd214a164402891410daa0bfc1b687d121e21c74100877904f214e404a51418fd6450433281870812006439a9116a2831d8429c80b0a27f0d944b6513988060f7409983e3069644e289ec7e7173944e688f91390d9e1b0c3f3903b11f22e7489785bca273447c1f1844722722c7c89e85750b3a1e24878903b06de25cc10085bd114e053c19e8ab316422e6454e513da1ba44ee81d85bca273447c362903b0b7a43742ba859d06de25b46b9513786ea1e7a89ad0dd0ae9100e88f83f90c1a100a88fc09d223d100e1ee809f01360b8c16f8ddd0b7a43742ba8403225e1b44899c6bb226310fc246512f8b261e64896c351171b033c08b440387ba026c86e857505aa0b7c171809f0aaa111c2cf8ac7080618ec2c791170fd6139c32e846f004210fc0b586bb02de062c36a823b1bc22c7c3c4897312f230ac5f088d917222c348788681005a0a9459086ed15662a7448d8d7088070f8c223853d0ef2100c3c98401067635cc3628b1f0f1225e446c87d321e2080413c804921ce2e3456c453d89ce14f287bc22b05710f763d783dd0372261a1eec3dd21ed44ae3f08778a1bb033486e5129819e045c86e814ca24f279c3dc512596320964591498780a611d40108986a247139c23a512180ee01e41ef41338f5e04ca87cc219057104ce099911f00360b6c05190f90d1e07fa88fc1bf037216f43d58ddca1f31eac0998ddd0136008c00f90f908dd44764f38b20a2371f4c3e890e50e3e439a88cca89156e00a455051178fd61de2887c1bf037216f287ad10501fe086403d50dd831205aa099c09d0f5e027c1fc90dd21ea1a3c23591050522443c31787ab0266445636486cd222504ce09986cb1ae5443e3d5809d013e0a441fc801f221e04cc36684112227097c5588aad0e9e2ad2888ca9b152e1d3c54f41338dae38b4836836d06a20144099813b0ae9443e04f809d07f21b2c6b985390fd619940c38409221b14643bc510b84be2ae2836c6d71c5a0db40ff906d04f135ce12f8ab28523027c04e801f0f56092c0ff8d73052201d40b585bd21f7145428c8d10a1eb02743d78023003e0f8c237807709c205ac87a4b9986122e6286ec02321ba43ea884c65f081a198248fc91f0f11441e2a18aeaa20b399c881c365067144062a18aa8a1fb008c2368e2d21f943fe5d38b24a1fb07fc03c8290a1f71ebc011846d013a007c87cc07702d643de1f190f5869616f286ad0d515c943ce6f08685080f2a741068a848807101c2018778a1e337845868b5b163d43be7388790a1c343845925095a12a2c72876c381067143ae30c8b08a1d3439c12c90d6a1cf186458050e58c322c12871c6ab09062b62870cb090e9e2c6a86fcb1709062b6a6f0cde11619437625a846ca1b7186458350d984b22c0286bc61915fd43562ea8afea1a7139c23650d1808601141aa83e312623ede3d58fb6a19f134c48d50cd99d21982865cb1b0b962bd2864c4830a86126c46788e8a18f01dc03c83e099a71fac66950c5835604b23e4c7eb0f91430e27384ed0cd143063718d1885e70bcc85ec3f1085142ee398873314693a0603d8e671d012f9610a8be4a1731b2c6b550b78622217285ac6c10d693aa60aa8ea8a1670d2435d50ad8af204dc2b8507f82260d4a83dc0e3154a1a8c566507386e601040a24e4b8096392a837c1c112f624a43244fef86da33e2687c24706da1b1451090489423092c68786bb0a3e41bc70181bd146a3fbc508821d0db141be28f81bf05c6006a836c2f9052140e61f980a306ca0fc451a83509ff71cec39c8a349fdf1cd439b8a349fc321a44104fd787562ca27eac3671c093f461b38cf89f9312cc29084e708893e762508fc909490c1613f827d055e0c127bdc07b08d615c27b4cbfd020601d41144c2786be012c3c88c2702553d861af804b17053d7615783029e9b143c2464f478b22344c2ba4f2f843a0cf2784c2251bee1a6277fcabd15522b9c4b08a7a9de7150c69e4ed185a60c0a761cec320fd3ae61b78c529a5f150c69787889d0303e419d4e67879a0f2c03d4e4f81f601ea726c3671bed06d633481b50cbd331611f80449483170422c8ef314812d061d383a3061e0c441da83b3168122b64b98be1211a33144568b598e4a2d62456c3e7209a22b44148df0998b42344b98be1209a1f4c5fd862910522cd46628df09c8317445a34e35813e28446004e2d849608fc36b4e0f8ede198a706c3c3078201ea703c6b51da21ae20e6c3eb0699016e02d81cc9bc7016c6f14df780b6381a6e7c05b1c9d372e02d8e0e8027016c00943d780b60f5a2aec05b0ab91c4602d871096fb016c5be485f80b6217a224c05b0891285602d8a148037016c00d401980b6006200ec05b003933d602d8cf48e2b016c38a4cbd80b632f2614c05b18512f3602d8bcc96c7016c5b145f780b617da5b5c05b16d5280602d8a0080a3016c0284b5d80b62d7203dc05b00f5369e15383ba9b4b150c5974d9f841e2dbc15383289b1b302457e4d8b80b617d42f8807a9b07063c59f4151904205444154d7f856608b26bcc05b00a209e26b9c51b0a3e34426b5c05b0446) (ReplayFast.packedGroup 6 0x45f457742718f5609c2696c6e316bd09c613880b11a5a45ea8c0c21f067134b6368911d156634b45904cc5a02232940658cc4a2ff09645644d2da09238147ea853d1a5a2b2a8becaeb04b22b9a86ccaff21b22c128bdc2710db145e628c8ddc930334444c042718f5609c2899c3b1074916c66838ac08527437419f4249869e0d340218249146909c63d382710b6202c423780790525157639b82f7222d0a4e31786310aba1b543089011146a0bd4121834d06e627cc00f829319320b922aed1330032157404a8354a2671cdc12691328b6309c4058844708de131c2d886c50c2227de58f8de10f1225cc4bc8c21185623645c887d3161a2d6c340802d054a2c845058ab3162a2c0c7d28dc11d8d16c636a80530b6215b42ce8d7306d223e41a681f912d916c62d885751ae63df407b89f31c0627da138d16d04e10b7e6b982df04324522138c0b104e145de2de8661035e44d2138d03b08de16f403b84e714720d541a782710daa380c35886af049a01142908169003145d62de8a39202145ce1068aa2892317a42485171803e08a2058c7af016145be3178520a2d31b242375167950a2b647a08a6aa2c71864581512f837628d2058c7ab016144962b48ca292a72adc6b88aa088072b3c5718d4715d50ab62f7807a8267150c57740b181621a3c09985bf088e0ab401084690f4e254c89286cd0806450c8538d2511f626248b08ab2880716fc1a1836b1eea0cf41d580d30806262447d8ae90a861592892c7a70d1e16fc223912f163e324c878912522c335c454e514da23243c40b89063152544be2df83431eea455469b898911f630848b14f75867e0ce41b4810292a70ab409987a7016211a434784ed088e1b2c3648952938b040c1bd833892a7254c2f7807b004216fc7ba8023163e324c87891250f760eac29e82fd07e227127bacb1f1eea040c1b48339192634dc892d06315dd3dd619e833f06ae1e2c897897292a7183c6b98343832a065c19f42ad816204cc27691250bd215a42f99161055a1a3c1a185b58d9a35ca1a1c01305b50ab62f9856f0d1e16fc1f182ad0dae3f4c7ba8b1e855b1b042f4856f0d1e13b46b980131b160cf42da833f06860d1406882ad03fe45344a9516182664494058868f0d961b242f48d7309da004c2f4856f163e35cc8a6c5f30b7e0cfc1d59168a24b328c09950f784be43c655491011ac9429e554817115253dd67ba878912e61f445f08a9d1ae245325e8cbd11a4923e61b4833c81631eac058453d87622a3a1fdce67068102c630680b085b71fcc61f40b181620b6c09984ed214e459c2b485f31b1615bc2f485bf088e11bc01183fb0a7a449414a86c7173a44fc205840121ed14f61fc87f3013a1e7c3a0834306ea1aec36943fb852a1b3c36188f90a7a0bf43f3879f186e0fec87b453d87f206ec5bd8d72816304cc27690a722ce111c2f985e905b6362c2b785bf207611bc0118295016214f42a0809d0ee20fe416f86c5163e43c43c4820112e60ae4897cbe10756100e3dd8b2085bf44fc6b940b1852a0f8c3e985bf05be02c4872861916122bfc6d68b0681630f8c17e839d080614841f980b085bf0f8c1fc87f1013a0b7c36886d90e8217d612386ba85bf0e743bc82af05620bec19f8d7285b704cc27690a722ce17d42b485f31b1615bc2f485bf088e027c04d82e305be0b6c16a853d22de008401186bb080644bc8b09125a23a449487051618fce1bc2897c1e3225e1b4c3f99136a25f1b3c3bc80410f2a44bc85144038da2100c87886f1040245828b7c13322db13b4237516b8d7637828b4c78912e62f843dd8acca2cf04cc2768474a2cb0bf489551638f12349457651259bc244928aacaef20c62c9a892c7b7131224dc3408b0c949b35a419f41338f5604ca1eecb11224a2c9a099c7af0f4e2b1c1ee868f149a11ac8aa8132a2bf163c88a51558d7e004c859c411222904ce1ee8ac7149a04cc8af83e306960f8c85991398fa2442658a871f163942ce347846b00260fc4234913907c61b048ab80991ae644242b69155029e16f406885190a2a42ca8afc3e30696457a009c36500260ce28b0c4010571457e1ee86bd0d96293456391390d1e111c8a58d732212164458f915d8f12456e4bc88d917ff2b645428b1517fe29aa8a7c7bb225b17545744a4d958e0fc489c83dd0d1e04cc8a786c90d7e1b341279153225a456c5269114a2b70dc45bd83390f820cf420081371d6144b635f86cd049e0dc434785bd21ba0cf488a87e9173a165489651598a821482526c62f149a05c448c51578e8202c28a7c60d158e0fc489c83dd0d1e0f8c8a5915722b2454c2de814f229e2c828acc6cb1ae61fac73084e70a72007423651578d7a1b048a985bd029e45568a18b1f0f1225cc4538a9d17322aca8a9c4e1088211b28a7d14f22a31e2458f514f92e61f444538a9d17324536558871f1569452e882836509c20cf486e85bca293399c19f5147956e2a8418483a0a28b03dc07a83db057201ea8a1cab902e22a8a8a0c0f301a12ffe2418bfe93473fcc4d15139813a3774887512f828a0d140a64c8b953a05c45594ba1974226ba1eec7af07b9100e3f887790da10f763d383dd0266100c89c8c8aa23f1b1c84a4c8b8c1a447c64584112212164436c903b0b7a2e347f786d0a213447c89a8ddd0a1a4422645c3e32236)) (q (ReplayFast.packedGroup 6 0x1b3c65187e706fa1e7c2b68b8f971e0cf2651c0792242328c2b687990675328e61f879506722e3e812884a8e7b0c1c09a85b78f5616d68708b1d21d24252248c259155d0c1e0348053026a02c4248858f060e1b0c81d846f00ee139c3d591770c5e18c48ab841107f514360b88a9887f7328c1edc24d06990c1e03480530b1e429409a8491060e45a43f2807709ce19a43cf813d082206d2183c06900a6163c09a86d3060e1fa41c3879e860f1eac5618acd158a092612c8b1c80a7014c09ac7a700d21b24347830708d604d4892856f049217a43d585b4849309241be83fa849317a416d4135860e01a45c7824902690ae62de865f0a1a3772124c6bf216504d65c7830700d204d435f915e826b01a436486cd060e2e3c347846b0f560f6c0588575026a1b2435f873d222a123c124413581f603c41bb813500f601147c981fd057109262ba846b0d923d9c2db90330b7a45bc3188ce90cd21e541a780cb049116de6ee85b7013a14348664b8f860e01a434780b1171d40ce29f809d0a2244d25c7cbf906d60cf407e80f7171e3f764c08116971f1eac8588ddc860f01a43478b8f0f560c1c3648f598d9a322a651c79506ee06d2183cca30d9a1afc364868f1eb20df418387c09eb344846814e7b8b2a36ba183cdef2296184484a42b9860e0ae2716c09715cd09c659285d51609025e8be8b1a80d3025c03485f3194501a604b84ed04e21a3c03486c1194615bc2f48e7b04e201a435e8097194617a42b786c109da16fc3478fe72292097c5538aad20662ad2034c09709da09c4347844700d21b2c651856f0bd238b473dcab704be45245654e2d8b7e362c2f482970f1225cc4bc897b17c223644948b911c5a441412f89af13e22a9c55c8aad15621eec6838c190c321cac71acf191b1138b63c4897317c22b346c98d37067d01a604b84471c5a2c64591871f19462b742f48b070a5e2c1c0348adc9c5b025c2df82710d1e02c42238ca30dae362c2f48e2c9927324c3dd4e2d8fda1e24716897312f20be45f088d9198a34dc1b684229c5b1e244b9897917c223646628d370982364a701d0631579364e5c687ba998b2c6c5928b091b262b7a5c6c53d154928360898a34812f1e9c04b49919eb21f3a04cc171151d025e13880990d961eac347809708d6264456391051ae5264658f84470d7a1b2c2cf868f08d6264431d85550f1225e446c8b9112e630c45f089cf15662c8458a8a8515b22a74792835b090639ec6b8849b09aa465a09ac34d026a0d524c8d105159645742ddc5911ef9025e3d58447012e16e68a88973175a0bce5908b031e3e2ba204bc09908da139c04b87ab158e1fac73086110c5e0bcc17b8c99222d0bce00d801912610a5604a8a3506a505063c487ff1e8104e6674866281331eac138868f01620264360814108d62b1c1b680130b7233142ba82950fda167409c811102760bcc8368990852b111c2cf8b1f0f1225cc5f08b21153a2acc5af83b1052a1bac58e45b98162404404c42958aaa18ec2c8878912e625e44bd8be1186223646128b9116422a743dd87b909b62acc14a854186ba29aa14ac9a3232d05068a9846d00ee44243e7861122e9026604b87ab04e21a3c058814108d602640098c8a85232ad40b88a9e813309c4058868f0f56025c0a0846b0dae2e342a082950b720a4404c9183022228322dccddd0c6e455c2de824d1c6a033e0678042852b380c8ad830722ae0a5404c8355228a1ac435780d10b7616e42904b8d84e202c434787ab012e050423586d71fba2e3431782910132460c06785bd22f2145435d8347067a322a5c6c7ef02821b5c6ee913122ae14fc1268e2d0d76164438e8b8d17ce16f27eec27101621a3c3d58097028211ac36b84471c06456c1839157052a18bc04c834f06aa45141ab86b10d5e15d406885910b7614842918a110f222b2a508c97911b2459a0a0c6d7088e2b1c0a08fdd06ca2f5c8a5833d0c6e146c50891829fbb429c8a1914d04be1754556414188da139c03b91530dae050451c85bd0c2218bc8989157049a107e64c86ba828301e48ad814117ae455c18190c70c5e3f741a7859b083e19820a0d15b22ae18bc32f8665069e05042cd515b849a0d5204bc7ab04e2025c04e8ddd0d7a1b2c4c080b1088e0d3c1ab8ac71bde2c7c8ad8790a1ef43dc87ecab9155a175455441078fd6041a04bc7ab013a37744c080b12022025a4c0c1bd21f9025e3d580b104e2025c235868f232a004c36b809d01361d046ee9131130205a42de86311ae5465613880b10f56025c36b809d08d6026c3a0868f060e0274246809b1a22260414a8169022a451406850fd836e16f2083c631233e16f204bc09b0d1e465423690fd00ee025c6f78169022a03445eb8106a32b02746ee809b0d1e111c87e809702d204542de834f0c620d5c58f879112e62eb48ca45b18e3a16c28cfc1af0cc9467607d8f46a33718645564f599eb22b22716c5750cd233a409e80f102620d4c7168044a3330ac41f05197976a246a8cacabd159a3c7c5605193873e06940ae47518eae0a843a84857874a215c1d0519189061aaa8c7cb9f135526461b689909cab062c72a426f84de10828c6cae719862b3a4dac1931369462e071891ea3133a6c51d51879fc208428c2c91f03023592138c7a704e1460e0658042a2fb1754580517b95ca) (ReplayFast.packedGroup 6 0x7da444cacf0baa2b4a2f9c48315bd16e629b8778894f362c2bc44078b7e324a1a5c37b1d010d0e2a1881e855b17ac15642df87da16e216dc3b70f750a4e2b884a70af104f6414888905dd04d639586a4820f2e8c45e4053820e13b405880530d7e1b0c363834b08de15a42b785f30bd2008c3d587af026a322c1be896c826b1ebc3d582db1915014e3d380b1020e13b42df87ab0f5e014c09a84750ade362c2f4813d0d8a0b7c5634135804213b42df84470d1e1af43608469229a2c7c1a18e031cce27148a440b1880e041c27684750f4e27dc366810709da101c14987af026a008c34780b10f5629143078ac70fd20dc45ce834d0caa009c1274a4586863d624fbc7a70f5e1a3c203810709da16fc22387ab163e45548788e030f1244144b98be122c1261e1b684288cc32b8c2978ace8b6f14e48b74407820e17a42f98661080e16da330c661020e15a43d58981a27a2b1a3cac66b1901198608385e90be616fc22384070f561ebc58f8b210f1225cc5f087b7161a1bb48b189f6880f11a45ff434b8d7e11d2149c6c908e9077e0ef8b0c84df2a9c5568aa9188e2ac20efc407177104f688e8b2119762c7a083c0b117fe00840118441020e1eac3d3813d0b7a1ebc0ef826f06960a4c4c389811b6e2fe46454293888200843478f59052626045fc434b830e337c273853f2246027c35f86cd049e0d541a683771fb909be0ef84410f5e00840c3846908ca09bc6db834a87f705ac86e89cd00ea26921a5c34b13020d3c5fc837119450d2e2de816b21ba273489a87930f3239548bb426f8b1e40cc33041df8882008c3d785bd0d921b3c36181df1c6e261a0efc6c30d9e110401187af0042061c0ef8e3704dd0bce2c98f7c84df1b3c36485bd02d643744e68075134a3e4a0efc58f1c1d04f63d781df17fe1eac08380b104de027c04d8637027a09bc3089145224611d488f86d300ee29141fd879907b504f6137809b013e18dc137809f08ca14fc234809b0c2200842c78575027a1e543f4911f0da6163c1fd80fb069504f62c7813d0cd109be308917504de447c88a80230042111c590911d08ea322c03b807904523dd41d587b9131223ec179511580461b3435f824f10964452137d1750c221104010846904de447c3f98eb313e62fe4651426f9b6e0dc4137834f0f263f747be8c8aa2ef0cec65151758c5e18c400e4e3ba25a2c0a6dbc6c70b69284654e8f371509245656c8a85153a2ba448a8a6a8b730bdc213426f86e23acc1a541df820e02c45ff802308821eac0ef8ac70d861b3c3f38b9d0f320d3c1a6898122ee093a0efcbff0f5602c408387e5004209bc3278b9d158d04f601085750f3e063471d813d03bd09be3f286c904de448c33487990b2a0d2e4f9834e84df1f942c785750cd21dc456389b51c75041e5ff80b10696041c3d5919504de1e9c3d5844708d216e2137c4410b7a1ebc010826f0db2467c36c90dd130e15d42c88fdd202109be22087a70f561ebc2de8021030e11a4233826f1422027429f86650cc21fbc6f7859a94231a3c14986c1191509be2de81870dae467c4e68ac70dae0db41378ca4820f2ffc1a580b1020e110401187ab0f5e16f40108a111b6e1b148ba89811ae62f5c563517582d601d411482931ae536de2de81870daa467c4e690dd130e36dc2ba50f786ce0cea6dbc59d158e0bfc6db4a1188821e9c01187af0b7a008434784690d7a1b2c5088e37052727341494a11888e097c87b8ab6820f0d2c5ff80210882061c8cb80230f5602c48ba91a10d8a2b1c7078447020e148c8918591163e28443c44e0f9c1e19828d0c6d5233f260480851758b7a1ebc0c389cd21ba05ac4c3917500ea3d1c7ee919f0d8a08a419f838d069d467e80886d4a32f02c45ff8021004611041a587ab0f5e1af436585bd030e38dc4e68ac722eb1fac21387710cc938de04d89811c6d0d2e3d387af17fe02c43d5834b22ea465636886d920922b1a8bac7ab0c221a3c23390950d822b1c8828c8a9c6b0804882434ba2ea2ffc3d787ab232a02c4563844706961eac2dc434b8f560084232834b0d8a35cc73384a913e62f5a1a5c7ab088e18441a58b1f13ee2c843c48e3512e62f843dd84db0f7145d63d58ac717fe1eac8ca80b10c5e18c400e843f22ea311436a519588d21af43088b1f0f1245f64b88c6122bd45de04f8636a2eb18bc00e87371f8d45ce17f836d084145a6549820d14f5457e8af8ad8a2cf1cb44a7904ea2bf2ba458a915d8a86330a8adc20d1511455e288851f0ef14546587874f15fd452e8588b14a28b184435f9094a1d331848744e359bc21e244b9897912f630ac46c892917222c343e7868116b60b3c37787b5005a282c56c8e35160543a6661877f0d5143363e686aa9b03360441050b38a36147c35d50b1963a1d3c581506da2e62a2a82ec7eb1cc140ee1388aea97ff1ebc0294b8f948e282c56c8b15139e29ac542905d17fd1cf61df84a8860f17546d6406999a22d1a029c7a7026a01a40588053060e1cf436186c708de01dc03c84ed171e431c81d87930b261e646518423084a0c0c04d81e0a07715d46518371069e0d3412591829947097c5524b8fa07611bc27680790d8e328c2b68799171d328e2ba80f71efa3f745fc473d860e01a4029813501621cf43678ca31f271eac6b949fd813e27f2651d16900f2))) (q (q (ReplayFast.packedGroup 6 0x4c2f885bd1fba05ac0dc8bf88b6f2c5414286c9030e0bee5748ad9161a2c0c8e382b98c322d2a0c3c187158d077e5d682fb1a49061e14281870bd2163c47285751b5e15c47b382b8830f0a143648ead0fee2c841f187d10a720a1438e81df0bd612d466f81870b6e00842474ead962a2b641b884831bc22ba42a18e359d5a24c64ee823106990bee17d85628fef0fc41f984098036006400e893083bf0a1420885390d9237843678ae90a862c3456c845903be16fc32f86650b2a076c1ff840900f6445c8d886e121e622443fb8b5113162a7418d87b883bf11645dc8e3503bd478e15782b3084d0bee0c082fa8ff703943fd51e1844a1a628efc51909893f4e1118fd2a3bb0acc0c5807aa2ab135c8aa51db953219ac54d501b8ce219cc3fc898f203616128ecc37910bd475e51383baa3ab06cc0dd814aa3a72b0c3db86e3159147461ad897ea39f290c8e6c959145d472e8e28ad4a39315e44b6833d0432362a8e3ce3b16414716585915d15c9470e5588aa72202330a8e0c1db0cc946fe29e87b8894f01d425347fb81ba1fea8deca8d06ba296a13cc2b3056209e248ec0fb2149179669d8d8a85f7019c48e85e4850b0bec14286d0a37706340c7833aa3732bac12c8aeea36f02f407451b58fc21f2c21581d7179942de78d90b70fe946ce1f187d6a3630d9403c833b220a040c06582191d2546be38683d10f953c8e6158c311e46243a8d6c01f020546ae1bc821f04f1467e51984591721206640c919ea3530c7448f42fb8f4e0bea8d3caad06122a5a8cac61915a543e605580a70c950bee3d58b1f050a43e417d87ab161a2c5456c84831c021e24084897916ae31643e9823107c624b45634fcd85461ee2423c5bf1b160a5c241866b18c61f3c3e98e450e563f3441189051246211c77d86451ff207147634fcd98562f8467983c69bff06a470049598156029424184a28edf081c42b471b99e61dfc22a4505863a158a1e3c63d12b108ce1df823285f73f7c14287ab161a1eac59085050f560a1487c82fb0f110f061e3918085f73784308897318562f8405882fb0dc227bc3db85bf07821c6c27285bd0f5e28e42bc90dd037240421e0c97317c21b843dc8c2b0d0608043b783c1178f2a741d88ab28edf01e472642fb92e630ac058859f0f5e0bec5e3897317c22acc31e8dff0edd2f1e6c584a700f625cc5f08ab30c7a2f1c6ffc2ff158d2f1e8198611232a08541368931097216f451c8bc685f71ebc2cf829705f646a43b7c97916ae25cc5f08a471416273c58a8ad915662a747c28cd11f9a25cc5f08d7106120ec47c289cf148e229c61885550c76469c48d876f158e2ed40bb835706ba0e8453583e31bfd46a614b821f232b25e45ab897317c2291c50589cf162a2acc7c28cd1232a2c0c30e861f20aa2d1a8cacad9162a25e45ab8a4500a2120c62c82312329469e4bc8b57158e445c8d2c71d190146561b3827887830a5c4bc8b5712e630c45f08a471416273c58a8ad9153a3e1466883c11f9b2c0c30e861f23290f0654e89cf1416291c17d829704a22b1c1e087eb21e229ac1ae862b0c5a120c415882918b20c9c66b83b91f9a08e2282c7ab050a2c343d582851bc21e245908ae912e630ac22d897916ae2f845d68a471416273c58a8ad919a2325466482a50a09468e3b28cd6a3431fac11d519f809a1292878c38503ba10aa282d0f10a0a2fea243c729090e1a928cbc24f06a5069e61588a712ce20945a28887166a069c1d181f5074143e614286d485170a2c87c51959c922d1a8bbc3e3084545d612f8aaea2c31a7c2c2453391de14ca828c3b51d8d3dbe2ef905085833dbc3e882c105960982843c2370e56421a8aac4db0d0145362f584f29f0b2f8461586ed1f0a28c2634c03f007a1aa2282c66b12e630ac22d897916ae33446348be1175a1f3484386a5007a1414878506189b21eda6dac3b920c1353e2ec8db48163111c6a780b097370aac5cd50f18c5a2cd45a28f0f8bbe3a743dd445b88b61bb43404ccb8e523c3a50ac10917ad0a163d58b1f050a28547f3836d0f121eac884897916ae43c489c4a158dae0a163658fe70f4e1eac4fb828506ca3c245908ccb1bda362c03d8a150af240cc10e80fd1d26460c89ac4b91fb9332e3d589f71fce1b2c1428ccb162944563f583650a761dc429c8e672072108a665c7ab0f5e1d1c1b28f090f124454559897118c225e45fb897317c21ca43958a471416273c5428ad915d2332c581913522bd45161188f609997175467690551c8a1eec370808f07661a644468ccb04020bbc50c51358c221eac5748ad906ca1fac1568e61068614e40849123a0720d3a88fc35f14d53c2603c8f08a22b0d943e887ab12f22d5c878c3e3162a0d3411887ab21c50a163d387af0f560a1459050c59c9a4484260503381ee15e27c9c61915813dd62ef85dd19ad217e111885f0d313d6608880429d031a343808df69cab19c43524b5398622f845af8b750dc22d4a253c0ff094d2e7e40488f5173d38de06a89989c1f04246974e0387620c241cf4db786de2962651c1a121892ffe1ad835f14b11a8611b86a0973f128425184d10a6929162f485ba93ef1a2c0584285953a1e242cf897317c230c44538ab304be35c45af863b09b62a141d8830903da3c941ad87d10fa62fec5cf8bb5148e282c14249c58756) (ReplayFast.packedGroup 6 0x18440c38a0716022b9c4e58ab10a860c2474388c111d2248c4c48bc323561e9c04b8e9b1635061e8d7853d030e18445a787a704dd2d3e7b687a70c222d3a7b6c1871c2b184470a41878f4e46e42308186969f0c245a78f6ca3730c4c5c94f6d8be63bca5c9c7e71dd6097a4b2c019003a006c4b2453d8a7a3db2137cab521fa09ba29ec7b3062614f455e854317262b025a7c3090a862e4c5a78d3ca36315342428d3ca35f1eac0098b1ea35703942eb856082b715140ad501b8efe406a6f8d04d1be13f6631d804e9a670f346994be987922fa274dce9b1fb1056e015815a9b133a6c6c449119ade24426bfc7eb1afd29062a18a409c1335bc704427186ca09c2894c9af23ad04f6054813ca0e706dc8944029862600a20a3d073028d11c61848470923b164448e516585f246aa8a8c70d22c944ce18491329b530d6c6d451358fc246ba622c3f1188939f61b28c869bc7146c24649d18ade39f2220c44113a1369615b8de297270c242ea8b931ae11a7e3e7869f1b4943ce05c885680271e9c0094f8f9f1e1df2716c459154d09c611184c1082e0a02009c0131fce09c471690e18fd22f6a716ce2d21b31eac8a54fff9a0e2c0a69bcd371ffd42c611184c099df153c6774ee9843a372a716c0131fce0e6c1384a2589da1a4a138cfe704e2004c230805d0fd243847f3801304e201743f4846122223f9c009827100ba1fa42308e2d155a43f45128ab49c5b42c47168b01162e439c7748ad6a1631eac85850d78612150c6b889892236341c7d288fb1182270c5018a3b207a3e6c33886730ff106ae1d8830913a6283c81d8adb1ae206ac4c443959ae20e546664fad8b2a3b6a772c7e5106d368e2ca8da29db70e2c3d14ea184020d020d5c8fb03563b94692490d8fe63b9a29ecaad21fa364c30c8989189a470a0d5c4830a86224c62688c1065e45742c486710ce603740d58ea0872f08745b04271872e2bbc58d8ab904e218ec009859f121a2c4c58d87e515be14f41848837154514f62a1866b0a790e5e0098271072e38ce3f4805c92631fa42ca8eda872f2b141cb87ab126120de1b5879c872f20dc1b888371c660dac1ba8377072e2abc8808a8d14ea296c4578aa69e732c2c54d8a8314d2150c4578ad6872f2b0c41b836b06ee38cc1ab8397151d38ce1b88abc915f0d6445742b9959e120c15c4d7f85fe09fc14081f91afe08b421582b51c6520de13880130fca1e7229ecfad106d0e5e184853d14ba3ce455d4271872e09c4864d0d9161109c6138839716362b9c5858e2d162e2b5c21cc4390efe3732138c39704e242a68759051894e1f3a138c39704e1405e8dc8ae4872f0e5c7f34ca1819a0cec19e912123b90e5e1b88396906f150c335883716a211643ca90c90d021c74650439780260e5a066c0cd0312040a7ffc7831ecf2d5419d4ead8cd611646c04187830e2aba6efc8d90949004e3d380129bab097c5584d81a152157a6a2c459177134ee3a78aac99c71d3c5604cc595d23dfc5814bab8f5615ce8848d068027409c0b58013050a15cc36687ab19152e3e36681709693109421583f10605289630c826e8ae705ac14285730f561c4c0298723229527de22c8ada926344748848b0d04b246e456d90df175524364ed8a53164a2c4c56f81df094f1c7c59242498e3e2c3a064c2251a761a62009c0c9050a0dac12489f70d9a129c7848d8b00f640cc2b887930b26004c1ef8339043a3a4c89a804280270dac7848d8b0ae2164c81984a700f6243410e869909ca004a486c36b1d26243408b4249850a03240b58248921b026c1f98847849e212a124c7ab0e26014c391824921c11c8e2f4858f0ae10926124915081931eac59087ab050a15cc36689f702d62b648a58b1d22120dac0648ab309061c8c08489cf1416291c57485431d1a16244828909175a2f8446c8ec3209a1ee482887d08e470dac749806b1cf62b1a064d1090dc21bac37486991566273c5058a47150a2ba410e854309063a3474981090b1224244868b57202e32043e887810ce2032481e4617a30625b22b9c6170e462bbc589816b164a294c4ed863b0b3e1c7c56f81df8a8611643ca8573127e1b9c37281de8e471eac58687ab02d6092230dcbf9021224c230bc16b108e2c4c5778b090a8619ac5928a53142e276c56f8459090614bc5128cc51baa185c30d88d511a630ac5b98b710d021e541528722912f0804671484782d609c2248c491156909c61388ad5161e2b9457f90d521ae311a138d1b904b209c456d90e5169505ae3d5816a8fef120c0258359176e24cc439888f11a635541328eed19b6128c26a8d808b6f165475842f386b235120d3c66b0d9e120c15c84590a863e9417981a714e615fe18490a919b1069e2a184590cd601cc46a88d318562eb47438b7318c22d2467986811a4a27b45118795210e330c2ef87b50f9a069a179ca5914ae0c24106885d12662dc215cc66b137628cc4fd8a7b152645a4530830907620d646ef8dd9004a3ffc376888f112e246c5db885d184a037c0be857f0251001622c833b0672034c1008004837307e4022418795522a9c55690fd057105ae0b582850fce2b1a0b5cb1516420a1436486cf030e16dc5868ad91566273c5058a4716061864631884704be0bcc30c8483150a291c50589cf14d62e3c5db845713060f1c60c40139d66)) (q (ReplayFast.packedGroup 6 0xcb2289c5130a3e199a92cc37d1bd9360e07f83830b26360c0a652579c6a027c16b8ef50ee538d672d8e34a4ab2adc2388aa0a47748ec576525382ba215a928c6c11279493e53b835f14b93cb63748f2ca49b007490e524b8d8e347a924c7090eed491e35e86b2a48b1b6435950fd956a2abc55c90fd1b593dd60ae81e9074937c68268f751be132ee88e8cbaa48705741d242ab85560a3a920c22306fe0ce285ac247216948ae089922a9fd700fc01d8feaa47f00fc01d8d2ea47b116448f523b95ba11645884b3b95c62cec57f48679402088403d421190ce084250ec6bf1439482601d8d8689f317542a1897312e225ec6108bad18c224a46e08d1b1f8a3d4c83b86430c8a13e49045239884610a47068e67056e063c1f05209833a046c4ca4f0795b63c1c90446618cc22baa91bcb0115c64574569523585fa1dd2845ca232116287a5cacb13172a2c6a919c21d0d31134626b84d10c8548c6168811c98b72b7c62d8b129e8708947a1522f99de243a916c82920b146c633891b0a4570da41a750678b22419a72cc2f91cb134a62918d28a45301040a1421b84361a52913c0fd0681472e73391caa33310948cc8428a3cb2c4c5518935151537768f78ddd0d2638ac8f252258d16014a59ccb390039488e22186b2a443091c18245e58b263df407e83830bca164c1c18b2b00a61e826b6c5931ad9487e3898052a43b123450e521b96c23be4113807908d948661238375242f2884702521599122b62909d1ef088628727b4cf6912d9484637086932239483e8dd81e2a41b31d46a3520b8a36147c3595209a20e1612903c2d905ba1ad25a3c5df168d48165878a6d150e22bc56d520388b248061068a78a3ff24dc343831d118147f6328879aa3f7122c22251f9943a028c5ae86b4a3e712348f94047808a011c35c4b3989162ce28fbc7dd17e547d67ad8ad8a3e71ae435982e10e8147c61ba8e04943b1ae450e86b2a3df146428a86b28a3b1ad428e86b89f5b1f943678faca17742ec61486de922b2454586426f8fca1b3c1378fad00a147b65778b1315be2a8c5458a710a8622ba0c3c7e51dd5041615a822c804f008c77c401383561e1c3d7818700263f9c3178631004e04128f5caaf15622ad412c8ab8820b0414546418d831a10aa8f4c5951ada1b4c3cd51e780a20a028f2d1d70d26139403d51dd94d229b412c8a6685730ae456251d78d2e0ad434951cb844a0cfa8dcc38b1cc946be071832e9edb0bdc1f88f6ca357273c5058a47168d45fe4e38a05147e2d1a70ec3870fce387217ac2f5048609fa8b0cb1b1f0e2c4a86cc77d0ee60b5c18050d78f0622ba828d1c70f7540b65bd80a317f1405e6258ae69c370dd470d4fdf86ea39927b6c4290846063c0f046478c8e1eea78ec66b00093b6e3f3805c9cab09246834e359dea1df23ead1090fa938be1fb811517f131e62a18c789c5701dc03a87189c2b01d41128a009be71b341c08d6a9a6f35a46e7833b044a03e403d4c858d32014c34a4c6d890a39525a7c1c50c89193e54d8a9918da2a8a0d5c7870f5e06aa14acd371249009e1be87e9213640e41a6864f004e0a52082c0130c2204140d3861b9f221f3a0d3c4611fcd04160098a931536288c4d58fe70c5e18c431d859f1532041454f8f9104b2077c548410595322a6c3f4863b0b3e1e9c0828aa31522069c02e42fb8d9220da15cd17f158506ae17d8aed16322c1c2a1828521b606ac3358b110f4e2c9c4fe890522c21f3a0d5c2fb03562a8430d90db160e1e9c576854316322c9c2ea8365169e0ae24fec5d5175a2f846428f1e8c372b2c17dc61b204e43643d384610f560bea30dcac50c3606ac86c866b002627f46f98a8f15861b241b5884b1dd235ac127461b8c362b126bfcb4f1209186e0d5861b157934de6268f7e969f2eb45f08d37121d26d66ac8d468c37004c4fe8df3151e0dac2a18abb0906186a1cac7eb05ee1bdc39987748573241478e41ab9fbe061e8d78187035614f431786310c223f9c81387a70f020c4c33582b9072a26d43f48bf102e10e56189810508c201441898b1315aa299c1d8915d120a30c465c8395150126d63358c4b161d06ae8d781870c5e18c430881ab158a26d43d38b1a936b1fa4573854315620c2442e888f11d22f0c18983b1136a04145348ad701c6336465c832b08b22a0c1ab8e1b161526d655883b1061221744c18a431396281c58b8b5f0f9e1eec6da8f830fa6136c3928ec692331b3c76d41aba35e061c317863103562a9448c9101154e120c1b883f11c6906ae3d391af030e18c43178611062606ac15c83090a8634f424189658f562b62082c7e9126207741c485950d9e01040a6814b022228d408282f707e226d215cc96515de1fa415c901717e2429a15cc59f0572118457242b985ee1fa415c81dd071242f215cc6770fd218ec02882b9072b1b3c137c3871afe054a0d5cabd0a860c2447488eb22ba2aea0c3d1af030e1e9c0d58ae716022ac43bf8611012e2c6c8168d7113122b5c47d8c4d1e3e124c2c241ab8f4e14f47f3866b169e0c4c12f8e150c220e5408c8e2b0d9a414413785d521ae1c7c0d543959f6a41442ea839521ae1c7c5364b4f8f4e18441898e2b0d922d3c12f4e2b962643548e583b11c552d3e3f3838705fe397431b81bf1c5d14f63d58ab284df312c5824187a35e) (ReplayFast.packedGroup 6 0x3902942c72b07ca1f42941c5c5119a387a8e0c7eb23814a063d580db0dbd3c0e3388f029ef7344c7bd527f8d2a1a4c112846b00f549f615a8228a4f71b046b552798c2a2b4a819c4011fa91f0e6b789c68e771ce439d801887df0fbc00c41318f8604c236ec9b915f504c61bc86dd079e091c7e88fd51cfa13040988a2104ea10aa36ecfd11faa39f424ac0cb092907fe1bc918109de1394278903303fe0f3c19c821524f109ee3ee8bda83ff460427784f1206623fc1bc927b048208540ff827b0dba1c4a13dc6c505fe09ea93dd18109de139493cd0d1088a122c93bd0391fa946061bc8ded1cce460293ace0d07de109a938c2470d8a2322934caed0b962bea39bc7370e6a0062331c59b0cc50c0e1548302a10303fc03d41b5a10206d274cc705110924be103800b125e0ca40bf8e98885f1fe47bc842f0ac547f61ba86cd24b947263e782cf0fa545e62e583e3034a10942d483ab11da26347e04c0f870a303a8a0c15910ad366e29785c51b35443e311857a8ec31f6c3b091fca0b70df45df4fb789de15c27abcae118ef16c45754b4d86d60cea51acd47081331dc69540958dc6387a00ec32d065205fc1538f56803328d404a8b4d0031006e268855e8033007400d80191f6e10227eec04b173d265e3c0830b061a1ff44cc89971055378e36086b89baf3d7c4ca86449a37401414c4ce586da09fa633cdd70d552f4e3678bd296631b0c798414581f607640a2497792ee1e7a4e6c381008925de3d086cf0fe525be27384ed0cc91bce2c88fca8cf30df44258bd704963da20adc15b0f9d117e5708af115fa483c21c43c186f20f02006cbe1175a15147e087b70abe0a9c0bf84d919ae201c033883f11962534379800d01ce0c6c68d890e801b003405d867908bd1bce5d685450abe136422c86f28b63188c6254583a44a1c8a246c7b716623cda221c8df12ed0fee2c790a487370dac02242e98c2a2bf2022c6c3073605a466e905b008a2b0460c83e317f23814934404785d22412022c04520b633742cc4045a49a1b0c66e839b15821b0c189839b02d233740228ce5213e011c7358a2b13ea26cc5668a5d158629dc55d8abf00960fec77d854b0c8a171c22188771b86313467884350212042c090835112c6319a221c9131312169c2d48e9b24dd0fee4928c4d0fa60f8c5fc8109037310d455f4047a0b6427c3618cdd02d2110c0dc87350e6e011c011801d12de25b42b58fdc808f25bc8bc8046837325bc1fd86b50d6606e46f1848d0672027419e87af139a15ac2de43fb80461acc21f848b0b0618dc4b791c90ad61ebc1fd85bc8b0725bc7ee856b2391110e3618443244647bc2c144438d8633741cd85b0808b33740b486c3073616fc1b59141213e49344b7927124ea3f742d886b50d66092c22180449fbb3f748878bf8a4eb0dac3618ce519ba0e6c55f8ac124e71714566527186d605a48a0924d12de1b0c84f8117205a0d4439a824b008a122c359524d8d8648628a0c36b19ca33748a051798496381a8a0d20f0f56471a7b4c96d01963da2772c7d90f961c345e6870b01fe15e44d2802308dd350e5718b3b0abd33763618ee48f2f188c7e2475b9f72158c356cadf08b22c4a0e5c103032a1f2a0b4c1690d860dac77441698d8605a46a187e50f2e31bc1b592190d5a3b2466e843f091609342cc80410d2649340e587148d5b350c3f281690eb61ab24a1c54312851e5e6a181690d86385433a846900f61a4c4f580ff0f2e38be2bc8da50675350e3618836927b2b342e58abc82d31b0c0b488368317166467e41698d86011c0c58169022a24f20b4c18b013a1f6436180471c2a1c5403d869309c212347988e2f02d21ec20c5c6c31be638541cd8a1d03161c5434991311bf2027c1804a1da48e1cd450e418b8d86011c1b580f300ee1f646f986c31c2a0e6c19d8d690316350c2468de3013e47bc2de83010f621bdc6fc493d82be4502356c72f0d861a4c8bc87370e6a24f470a8467003a010403d8c6f06d646ec356811324e1072e08981cb24e303e40a146ad8d5a16620b4c11502d22fe4068910f01e613b403d516da2da15da937c7b70f76133c0ba8da6a303460403d4e0b8dca382a936c22500f52d3e3ec92571f1e1f2c3ce82af04e6103c18045c78b8e2d3a907ca2d15fa2c242e08aee9a37365c37949ad8d8e1e72468c5c10c262c5c5a58ada89ff0ddc309863b1da62c942e284ff15b609dc5758b4b162e210e363925c84ef0ddc5b48eb301fa164c66a87a104da09dc1a6841311a2053227fced30cee0ddc31d84ff003e008c4218b691d6603f419e81b908261fca421c023003e2c942e283770c262bac42180d3067a06e4606834c9087346c60c88f707c6318490744ff8cee3b4c59285c506ee04642a5861313a6283c4b680d301fa03bc57589ad1a3610b447b88bf0b4e16a468d88fd16a223dc6308c791ea63f3c27f81a3021e210c4708f8108b612b2907c37717f2212c0848f7f15d603f4907526b8d8e4862934c1371096483e656896ca3ab1f7456448d1a3aa483a44bc8970ac513168f784c48913202446885431ea616146c3800d091109f613f827d05f208b25aecc51165a0fcc5ae52678cd63462932c25915f149862a192610ac1498e57c8db11609498651685c115f9497e10a823f04f9497670282471441496e1ae830d01aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c361826b0f4a1ea408a87d90fee1e9c367848f079e09567358de10aaa2b6454e8ab30f8e095474385c1120a48da247c7d9081e04541b88769217a0ffc5ce85550f4e1f2c212842b07e61dc43b18019195e065430484e30b320ffc08a83710fb22e743d3840f0d861b3c09b86331d261484011848e995f04541b887d9081e1da43e585bf0f4a1ea43fb86c304d639f43e3cde115b22a745598b0d08b20c246c047698f8e4a821ffc11506e2103c3ec83ff179a1f1c3b48e5e87ff1f6408a8b9d06e213f43ea87a7081e1b0c36787cb16c614ec1ff90bd19be27cc1f992ad0c7127ce1a7834d195e27ca1ffc41507fe075488b834f069a045c1708caf803e093a27ec65507a1045655d87a7022a2afa0d1cc1915e104560d1811509fa15543fb840f0d861b3c135836b0f821e946f0800507aa40946868d50914b165445241a38fb2046427e87f70f4e16dc73587850b8227d451581a289fb09ac4af41158fee1e9c20786c30d9e09ac3ec811504ab2bcc53e8af5152a1164457820d14c6200c2db89331cd613f208ac7a90229068e22c855f11ee22fc26e8c611f3e10d47e781a3195d045620786c30fee1b3c13587d90c4609542db9175022a2b1212acf3915860456661890916ae23644828c2b090611643358f4b18b212845b8825502291fde3d387f712853db657a854515cd2ff603c80750c1244d20e5ce7d031a072c5fe47f784d61f647b68b9d0fee39f41e78e988fef1e9c7b684110fb239ac75987a9081e1b0c367826b0a9615342a78af315a229f44df8a9514c627fc51b8aab15ea08343fb4f6d8f4e152c55f4ee5821a266274cc56b1dc938d653c8cc31505103e3ec879d06e23a8a08aca75061229ca068c0d121a1010e08a804284e7188c57a426b8d921f643cd8e3504d61b243828695055e1a4c3ec8e990f3a09cc1138f6d0046103c89287ca9c6b09ac36487050d2a0abc34987d90b1e32f43e58e990f3a09cc207822721b2008c869426b8e0a1b243ec877d0eea09ac04d82e305c21a4c3cd8e350b1e16548698021022e0d52135c7050fb21b2472d87750efa1e9474c879b0e8a38d42c7865104d50b4e17082d30ee93db671a92570d293a960ee87eb0855304604d8f6c87c30d3c60881b1250d0e761ce8ea507c130e62a586130b8a40246b889891306313445f8db1187216a2752c39d14fe39c4539835d14ae3a9453e8eb9021240146d84ea5873a097c3d78a74882f1ddc20b8772991f11a434c49758f1225d45c543e184be29d21ceca731ce20d5c1ae839d0fd605c453a87ad15090aa621083e100ea0aa41d487af1bde3ae4088816c87c33b441a6439d94ae0774539839d07c210a421282b11da20d341f0c3eb02e229d21ceca5703ba42f41f0839d0b22344c17e842b085236941f980190a72455c333439d94ae07741f083d1073a29ea1e8c3d119790e7652b81dd07c20e74212842b07c60bf41568c0914f90e7652b81dd217a323c00c853907c2369475283e307fa0e7488b4ea587562a2c52b81dd14e6287c4f4842905620ab453e85451f36188c8bc8c08991f37bc52b43e183ba42f45398ea5191e00641f98113084a10a415880410286064c75c83e09f37188c2a585cb1f8226244c188fb189a2e8c7cd8f53195f47246c34c8f951607744d38a1f0a7219a433285910c2218bc7718a7b14fa172c6478913131216a42d387bb0f6e30248e484cf034a26721e8c3d1195d4ab63e583fd22ad42f617b90bca553217449988f716e20c8e19185629ffb07743f0837b079e10ac69982fd179a32f46234de38ce6243c0f886a89aa3212c6a88b7a99d717f46754c47879e2d3e3f187ca87b311dc1ec47618c26311a1cbc023072d072e19a81ca87b31c74764418d879e2f343b4818d067509ae7fe87d90d921e7438286930d2a1ea43e583d9169e11b43b0843f04d6378a7fec7d91ff9495e92b8301855e0c0274cce990e0a02bc3ec86c91c2a4aa4955ce3524ae0c02953c0f9254d4aa63ef8cbd21b21f2c29d83d6a54f0da419d521b81e643423b0c6c30e0a1a5434987d919ba009c125921b044e10fc15982af248e1f2c3b0877ca54b033419d52a38c2a425271bc359025a04ac0e18e36a5431da4215529f8fba2fc2918d26d0671485e28d81bd003141fe12386c5242d0dce1b9907e919b008c70346b99ab23a12220c7730eea14e422092310dbd009e28e86b91c0e44c401347338e621ccc00c47d58fb616da24ac8cd0f6d11463fc845116890fe604e809f07f109b62c785950c760e0494f901904da1f5424a529f8d8e1b342c780130c761b3c3d98bf907c61e9488487d70c4644244df8a3715c22be494f8ad08fab1b1c009863b0d9e1b343d9884b07c61e943ea8623221226fc51b8ae115f24a7e57a81df15e512563c98ad30b2a2aec1c083cf1cfa0ce413a826d084612545bd406d924a248c47d8be10eb601b47e0529d95b62b7c56a825915ad117e57c845f15e528d658b8ad7146a2c2a94dc3e31c094a667359094a52f1c744dc529586ea26b2949cae30c2a2b82948d15d152103d607a90d0a45b187c916528f99ce3d4a946c7ad21294a2e62688fb128648dc930918ca5132b8c57086610159428e1b58ee90446211c851501fa03e20d2423c36b1d26026c0dd8846a50f46ec0f04e4192e625e45f08f8516ae1ee43dd8cd10dde) (q (ReplayFast.packedGroup 6 0x2bf20dccdf306d61e743f987a10b2a3ba48518e9301e6042419d83ab0f72262462681b89bf7188c71a4d91a1962b9a3fbc42b0fee109269dcd3b1561361e4dd8f97180936067638cdf9bf620a20b2c16521a132be774921b067531f62a18ba2970316bc6c884ac8aaf1dfc3db85570d011fde16a8f5c89f3472427c47c795b609dc591863b0232292c50787f7162e437c3e347f78c320dbc13b8b230f1225c46308b8102121f3c2c587f70e3a11dc9224b8198a631f414847f784ee2c8c3c4897118c218641b7863b0f9e162c931871d08ee1acc7e387d31a2248941f1811118a62f5c1484111822604443fb48d183fe49423eccadb21be09dc5918b170c7604645258a0f0f8f4394802863b1986162c2a78c63223647240d48d8684ef046427f8b1715b609dc0098af90f8e16545828483066e24147698cae8f8f13fc13b801315f22bac3ec87c717023f7c4688b0e97031f641bb84ff04ee004c57c87c70c2a2bac2e08adb162e0104241829918f231340698925170205323ecc4ff04ee004c57c8adb162e1f6461cc90505311f665d684ff04ee004c57c8aeb164a172c2a281191496283c4e987d893ef010479347d9801a158213bc5930fb209dc5958a9e84ef0c4c2c983770f422b244fb82768fb3164c1bb87a10fb21a3c47c89f7953e1b340b88ab50f5a2c7247cc0fd11f11f6656482778ae609dc32cc3890bcb164c3d045738b261f74758427789fe1b4c2b982770fd247a22b9ca9f08222c1427f8119164a15cc3d587ad15f230e455a44ff8fb2196458285e509fe3a643f983891b01179632c8b050bca23dc6308aeb1efe441c8728bad124623ec08c8a0f15b63e7c74c8b252076370460c91c90c8a06a44ca46598fb21fa456445e58fb2397c54f83830bca16547cc804113ee359c32c8f7c8bcb397c3ec8b0509fe2bac2f28b0f1d322c943f98cdf1e3d3a668ea87d89ce7042421a45e58fb2397c58284ff15d62b6c22c8d2523aa40ea27fca9f0706164c2f28cfd15f213fc5874e5f8fb22b241c487dd0fd227dc6c0c59319fa2c3c4218adb00822c941898291150e1e848728b050d3a292c4e98e731b0224944918e99126e2f84044808b1f2a1d94724881d1a0d360667e8b0f21ca2c1434e81191df619146c081c11cbd3a664928923126e2f847ca87bb183247244ce4e73960a2c942df85c515f215c43d5921e9cbf052c08487af24c535460448d509b03292c50789d3120a31345f089251b821d9468391c919ae3fd44a78d5181161cb24fbc7d915921f7459287e9160a2bac78f8cdf13ee2c3a66fc7d90fba1fa481d8aeb21ca2c1459286bf13fa24144918f068fb3292c4e983771d6636845758b0f15b611643ec8b2519be2a7c68685b71609343630c85d51e3e2eb447d892313121f4c8e48efb0f763c644ce4cdf8fb22c941bb8da1161e2b6c7598aeb08b2283c4e98c3f0b2a2c1481d90e51e3e13fc5d688fb15f2248c4c48dc10f5e3a6c55a47d986ee368458787c70fb213fc83447d98fb21ea41484cdb8b261e7a657caeb15f22c9458285c51496283c4e98bad001a498261acc35065132861e68420837f06fc8fc4c658b6a1b4a5f2c0130b0628a43f286d2968703f46324a298196163c23c85b59452032c3d387131686014c3d387230b692d0e1ba87a7168628a42da4b438196163c3d04a2981961e9c36388430e82163c0288a29139a347c1c0840b0fe52ce68008688881732a42058fd484fb233413e4a298196194e42189a4845b1b1c3294105820a08b403c8f8e8c9b1b1c1ba864c9087164c1c58f988197004c065838b10851936266864d1951032e0658013134b1b1c028865386ea091c2668ca9119a1936157822c898b1fa45f942b18b321d02065c01301960ac42cc8df485630e040098df50d8e347c4e687af0f4e193432987e900a22f9486882b1194216f2158c4b90989032e1c080131bea1b1c68f89cd0f5e1e9c01080cb0c9a194c3f48ca10b7a47bc8f940cb80260ac400f8a29134a032c7e84a298f4e004c4e686c71a3e40cc3f942b18702004c363821f21da0ac48f349b18856108c0d989b08fef2ce4868474186ea3e6228cc2470d6d131628c92230989146628c874123be026c90947d9871626b23e3c1030faa2c12246c4590dc612323b8c7270ea11da653f88af15fd09565388aef04aa2b7a27eca9b02e22ac2207c2b9159909ae52e8a8f06b229da12acaa3151622bc58941cb9ab23f020c6cabd14ba2a3c83d8abe8207103c36187a5162a1e9c3ec8ea3173a040c2c78e6b081e1ea43d2826b031a1fdc76a86c31bc22a74559848f11d6330a081c7a9031a1f6408187f70f4e103c361826b15ca2b3c5708ae7152619ac5548309039616dc57184831451072e08187a9155206341358ae5081e1b3c8b48a930d862b9c53d8acf146626ec3fb874714c20d6402583090cd63a1c42e8875127e24cc4478269210e1a147768cdb05de115c5a1418d9d460dc43ec8b9d0f4e103c367826b1cfa09541e7818d0f96340c27e8bfd204a2dec68681370395123e18488e887ff120c4e08cc284ab1f64135837d079e321c74c8c36822b39cc52b4103822a15543d3840f0d9e09ac3ec8b9d06e20ffc5fe848f04aa0f3c73e8339237604fc8b8810284ab0ffc3d287a90fb21fdc3d3840f0d861b3c13582548c1346cc1a7448f87fe) (ReplayFast.packedGroup 6 0x3b962a58af69c83104442590250f8107f65428a6b06be2c7c42590251a0506de3f58e67084a108c0ed82fd00f5033e1df8be906ca0fac629834d019e0ea416c81fd05562f02067c0cf036e007a067c0cf036e0082705ccd71c16083c344486d90da39026bbca210699206603284db09a6114479b881899f71b041424c4197c236d25eec78917c636d2437c72910dd2efe0ee87eb181d065e0d487d281872a9c6bb8ab5032e2aa467d80c3177e2ab430c8d47124a23ec6268d251f8a116423b8aaf1a123b225dfcbbf0fd22a925dfcb79032e2aa455391011aee2ad467d80c31b9a2abc35f805d15492da64fe8922936b27f44918d1c832f065c55249778b1e31022d9c58f0e81065e4bb80c30b661afc4f88aad032e1f1668490b4832f26d455a80c30b661afc4f88aad0f8a296c0cb8cfb14ea2a9c025852f004e347412589251df2370c22384a493e3163c5ee49b588c216ce06185b3156a25263618eda8b671d1c20885b28f8b33ec061859306ee427c67e8ab5154e2a942088bbf155a2ae430c89b51f3516ce5538ab5155a14bc67d8ab91f3610664c689291a39065e67d80c306d6011455a8197088e078c20c856d1bea29d455987ab15563b9452d8aa7155a14bc30a920d1e811066061836b03c601440cb804506760cf4159860b08321b1c9258fd51952102c4a44419856608a42358e671549078e1b588430b263acc07e88f916d201040a482b31b06359c089807b0832078c3ed9120832f065c2c98b2a832f030c1b58045156a289c4f885b30b1e2ab40cb860b0af203dc60f8bf916da066c30c8e8d1832472445c460b86d6182a0cbc0c306d62a9c0228ab50b1e2ab42978cfb0ad60cec19e83ab032e0acc6c58cf515562ae4309864312462f843de8a3d15661afc7ab45b381860dac2bb85b301ee182e1258f7a8b67030c61f857118de1f144f5907b0d6211142d984e31dca182a83dc36b069a2dec0dd8b6c9ef70d345bd8d3b8376045a67dccfb155234ec772c411154935de06186c31db62a9269dcb79155a171429e4cfb96f2172c29ec53d155516d63d585b48123042c06b8563012204aa5bccab912ef1e9455940c3954a030c4bb8461156925de5588b79002625da5bcc0c3154a118455a84111a7525de2d88aaa928304242c6457b8d922de229fc59319f5049e2e280eb8c2635dc31a40c3955e12440818ab9156214fc2aa866b135e289c4f88aa508221f9c70e881106e22ab453a8a5b154e186402584831a0e318c5db872b126621244698cf312ce33c40618dc1209e3064410882907c6067c41e819b021a40841a7812706b22db408b80b501d5030e62689410b0a162c62c80c31dc914461ba897689232ac42488ab90a221e9c55545118a222ac229fcab100262aa45558aaf154e188c3358b4b0af6172c38f8f7b157114462d88ab4827314fc04e8511027141e61038f23063141a60ee836f085141868aa9098a0671b9c1058f5aa02f15146b250098f96088465e50018bbe35060708d409fc71e344b98be10bba41845e840699f0a01a27cdca3d0f6d3e6630f81a10c893e3e3608b5d209100365d6800d1f713df60848db09e471dfc3c18f229ef7040c55a44519f021a0c340820708a13d5e5be927e9e9741e42fe80fb1f961c4410dcf7b043603c20afc04302be034279dc5910aea3f2c07844938926157a1ffc66b07fd3ce6584852f16493ac62aa926098cb1e1c0f6416d98ca0a1207bc0f721a1058e0b190d082bf057c868416782ce4342076c0ed21a103c607890d081df03bc86840b5816a4342010c02102d9007e00f816c822f007c08b4d0195163d8456f476194c2298c7e08a708dff29c45458c2715bd186e49e8abe83b338e468041b98dfe2c6c37f86f70f560762079c7ab0dfe1bdc37080f303723c7c3b08e350d9a368c70d87e91cbe186c78c8a690b62298a30dcabf0c46407c071861a9cbf3d5c5734dd395fa184c5844761a41e374c78c8eb10ec22bba6e9ce6b241e3b843db8dd3202e2baa6e9ce6b1312374c72f4f1f83723c7c793c58f1fbd3c7e3d586ff0dee1b8471a8eb19d622c5c57c8adb160a0a647148e1e9d6339ac6cd8a550b8a387c4c689290c8614bc74ccc4b15ad366e57885b11601295657c87038e9e2bd20dcc6f70f561eb40dc80f31322188c253ca9502e22aaa0dcc6f7037203cc20887ad222506e637f87ab0dee06e471a41d995fa129c4dc41b98dfe1eac07987010dee1b840dc8a9f152a3e4454988350fa2262c1f18d950ea61f3c54782e70c2a0dc452a923883731eac079870316fa1c0437b86e103722bac57390a715c22b3c38f8d9b157a2b8c1b887e903b638345a441b98dee010437f87ab16fa1b8474c81b91d6220d44c48c4d03b216c478cc27714d9076653483770b2a0764739ce7302953c1e2ca909a9d63298c2ca8fe283731b843d580f301c6407c53e83590f5a06e274cd20f0f6e26244c588fb1b2a3ac40718fb91d322be2758d20f1d621eda74ccaf51d322bc2758d20f02de3ac2776c0d31f713ac64c689291312313488d8e6b246e3fac3e782cf1cbe3d7c78c89949d333cec5684e5f931a24a43228ec08ec32c6c57e8b090ec22b7a6fbc0d3021205220dcca9508e22aaa079c6ff0f561c0c5be87010dee1b841b58e811bee06e4733834b067603cc85141b9837238d65928b1b0b62))) (q (q (ReplayFast.packedGroup 6 0xa1429d853915ee01ec00c80a30c520fb48b28bc710d90ab64f382ff028a29ac3f5878707fa01846f08edf0dc20ab41ab835d08462a741d58e67077e14ec55991170efa1c741428af715b21e244b9897917c22d5c3dd886f250a1f442e883e708010ab613e81d513ce05143f582ad0a722b6402880190f2201843c389e705a60a1423f8af685a70bfc37082d319c911fe4b88c6105320ff2227c5d11c8d0ff60308b14855b279c17f87eb0f0e018437091170efa1c7414289b915ed09f64f382ff0fd6261c1f189e705fe1b843e8871d222e14e44ee414593ce1fac0ee82ad15d216440a2827d20ce334c17e85bf0a720ff44ee8c0e87fb01843c389e70dc21ecc08886d5199e1dd43a283ab05c6109a0a2c6e113ce01843f581dd0c220ab457485910f0e0ff43e7871d028a19a43788d12828b16443f5853b0a721b54020877505fa0bdc03d8019037a05121fec9e70fd607743088c0d181d0ab615683fd0c22279c3f5878700c21b8414286310c5e006417b8c990ee90ab60ee89e70fd61e1c03086e107fa0a1415682fd0e8a1dd41719068855b0ff4030878912e231844bc8b5712e6273c4f382ad0cca14ec03d923f161a05bc2a18c7d2122336a1fecad915ee172c2a28d6508b22c3213ecd1320cd06ae2a58b2e8117151422c844e80c3279c37087b315b209f456380170222252458f878f011601844b8819b0c5a31843e990910352152c2c58af708ee06ac7e3801880c30ff43d989e715b209f4563801702222a1476f878f011625cc4bc897112f630c45fb8c61184a018454e908b211e327c23f8401077237246678611176a22e43e9447f8f0e11fc3158bfb1ff207b41f48845116d327e3c7897b184a25e446c8edf00961454200847f17aa128a28ac3b901be333c0be8c9e80c3279c56c827d158e005c54287b302221e3c4bd8c2512f223645fb897101160ff476f874706ca374c20080610a2a29ac0258f21040228645c1803d0279145656383650dc2279c56c827d002e1ecc088878f12e231844b98bad01161fac6f781dd021e42f488a80190a2a184431787d315ee21861f18a15086914560ee89e70fd6334c33285910b7e2ba474e8cce87fb1ecc37089e715b209f4563801702222a1415d8949163e21843c7808b12f225ec5fb8c2523920b04308862304022bdc6e48a9d06ca3c845358def0032043c0d585390a2a014c1fe4f2180960ce419e83ab01a6333c720c17d025d37264f387eb07722f746678ae90b7e05f40c09067193e29aa4a4cac71292279a430c78f10c225e454e8bf70582083458648618f1a47243118af712f630944bc88d9011618ec15d807f1dbe279c3a389cf161a1bbc5a2886111e207248148e4114d6012c6e44e4193ce1b846f78a4500322ba47c581aa9ba7318423f8e411ba53b7e3768b0c9c8311fc63e8bd509462ba40258a4514d51466362851884fb09f438e8ffe84fb279c13e839b153a1cdc56c87e512ee2ba42a1929500823904089859506ee074c0a5427d93ce1cdc0cd871d15b21a7458686ef1416291c3e889b90f9e0f8c57b862b0f5e2acc1f2882b064e3b7c56386c5048e0dcc7ea836d00a209f276fc3e507c61ecc58f878912f22fdc0cd89e70e8e2a1408881ed153a04f49158a6b00963b7a720cae9150a29ac4578b0c9ba738fc57b4c2382ce0ea23a2c7751cb61d122dccfd90c76458c4f386cf0dc21f3c38e8ac70fce3c12206c25f0185043e3f587372056043a08fc37118a5043e39b801905ee1dd2045d16316061e344bd8c21125246246e08efb01163d7c206408ba2c61e3426d897b125246244b88c6112f223642ed840d01162e8c61e847f139e2c342a7858b0dde20848118845023e043a206c78d0f9e47243e98c2113ce1d1c20081a91c022c3437789cf22cd100658686ef235506ae3f5853922de18bc37884b503550ff63f5914d0de206ae03d82ad2381044688e86e106ae016c5638c2303562c7c6e98def0e6e0ff45eb83db069a042400c824b1eb2122c359878912e2318421a8af700a604421fec6e1223a2b1c6118dd300b606ac58f8def0e6e40e420083fd07c60d5c60487d318322bdc308840d03ba2c0a1fece6707fa16e2206cb3f19ee390417e8539055a3982200cac703562c7c61183e3223a016c1ab87eb0802103459f8e4195d2150c0208597029a034c60c8b3b123d374e59081ab163e1e244b9897912e22eb45ab8c611c822ba46c3923f0a8631f48488f211d3a374a790cae9247e361c5f087bb0bbe374a720cb2103562c7c1ab805b184623e459f8201075603f46f0878912e62f843dd85bf0af22c342238b5a9ba72c3466dc6ef148e01a458a41ab98462b1c02d8357223a1f9c02285b71d6606ac06787b098472a145638357223a2a741ad8b1f0fce3adc590805b158e44745428a9d06b62c7c3f3835719b62ba456c8de100262bdc4a185cb1823308c58649dd87e20fcc00c421995de22940fecdd3241e2d2a02dcac714d62a141ac8a9d06be2c7c1ab911d0dc21f9c02e8eb71bc227cc4258bf90462042402d8e4103fa30441df8b1513ba2b6202dc0790796016c10c49f387e20fcc00c87e71d6e44f410c89f31a063c8488287c107fa14dc2b5856d221a13ca4f9c229204a045c5bd42198fce011403c83cb05fa441467b8219250e3a4c2088f6893bb27cc241816b13ba) (ReplayFast.packedGroup 6 0x1236884874d091a09f456387dd10221b1c1b884110f520f846454793982a0d323a6c27d0f4e3b92246cae9091a09f43c98a9d0f02442435f8b0d0e9a2b623cccc2b175a225c342474d86d600141e78ac6891b2ba488486bf161a1b1c13e87a70f262a742468b1d1416273c5238af7150a2b6453584590e9a30ac5d6890f2066158c336866f01ae1ff42af80e10b9220823a6d1090d8e2a1456c848d14d6012c35f8b0d08b209f43d38af7163a1c7443a88d5094a12843a6874908ee2d9c8b5823104c62b1c10083cf1a051236563910915b209f43d38af70d7e2c3473d848c8f270c4c3c991090d8e322a3c9c7a904f912365818bb114810f861f0883707e64a1a20cc93b16a224a44c58c191df60f1a13ed1090d7e1234586911d0e261b1c58e8b210e4e1c9420c8b0304fa2ba43c98a6b1e0e2b1a3c9c7af01862b645428a47139e282c29fc4591912150c2ee85df0f26262449b853f2066335a3c9cdf1209a360220ccb1d091a1c9439391090d7e2c843638a8515b2291c4e78a0b0e26014c88e863b176210642df8e3b0ae218643cc87930b2629ac56389f30f720eac52289271b2a33fc60c82e722ed29163248fa303820a5c5a449f3931626346ca892919fe0bac7d1441988321eda246d1090d7e44743638ac716422a1458e8b0d15ee2b644f98a9d0d722c0c595848d14892cae2e58a4588222ba24f9cb1d15ee2b6435c8b031b5e163c57485cb24291ae62e286b90f6d184e3098f331f85279e2c78dae93c749cc55f49c18706164c6c18b429303163c13e87a092931afc34947d981a61f6245bcb65095921b64ee83db00311f661d58b4c8f8f0edc82188aa883f1f1c20f8b050fb220561238c1f1949107e3e38adb04ee2c8c5258a0f06de18ec2c8841f0212326c024878912f223643e791c90fa640dc1f181a906a62e7c12390de883f2b6c5918e01162e107c23b8dfc883f091c20f47c7902a2be413b8b2306de2a1c02087c7160a1e240ee8591148a25c40a5814d05222a7c630810901a60fac154835b0b0e0eac3c19012902b09dc591836f0a9621b402087c7160a1e240ee8591102a25c2436c27716462b6c2a5886d162e3054824486da00a330a41bc3cf0fee0ce2224c33d044a112419d456f81d2002c87943d599ea0f542b7477d984e30bc7b0456f99ea089419f8cf5044a181c388856f0d310b6e2e282da812701e438780928e8b2be478c897d153d192e2e8882085c70b8c897462591e214d2247c66b08b22f1424745b994c6038c57045278522030c8a1850d0dc605c44d589ed1446097c293863d237e1ee44f18411076a2a4c2ee8df11d1a3b1c8468cde8a7f24dc47d86810ac6035c6cb452781860a44286817114e6262449b8c4d211a026451189ed1356426c2088595152629645488543191217748198f9f133e2d1a28ac6c718a1142670e8b0d150a14242088edb0d8637840518a0b148e273c58a8ad9160629ac30c8483176e24cc4c186831aaa1ee41008d05153914262c9898088ff1ebc06144018a9618940868586801b172c00643fd8bb6333a0a4c0ef1eb20522156c369167d09f6029872281472b1c1fe80611bc2028c58f814504fa0ab454e8ad90802163c58184830b72030c1b883eb069e0d3408482311382162a200c0a3163e44f44f342ad95b2279c0518b1f0fce0ab44848b57106e279c0518b1f04fa0b4c1fe848306fa01846f086e10d9e1aa411889f310950b4e3f38eb2855b279c0518b1f04fa05141fe86e119860ab42a58a6b15ee14fc2c9805316550ab608c80a3163e0df40a289e70fce0ff43708eeb13e60d3c084852684fb2b641568ae901462c7c13e837d00c2004c57b85450b9605146f08d7f23890ab60518b1f15d201840098af70b9605145a583fc84fb2a7457480a3163e01840098af70a8a172c0a28de113ce1b8413e8a8518222b6213ec7e70d9e3264782414581462c7c03081450026188c57b414581462c7c30c84111605028e13e82ad0a12051453583fd01462c0c56c878912f22d5c4b98be1175a3b7c5868cd10c3e10042ed8e4920aa1eec54e8ab302fe1cf46dc8ae8855b09f40308de107fa028c5818ad90f1225e45ab8c6912e62f8476f86a509022c34668861f0fa210045239055117109f61fe8ad90f1225e45ab80611bc221bc1fe80a316061e246108dc1161a01846f0897916ae31a44b989cf19b60ff456c81c59bfe1f4a0a2c0611bc20ff40518b0315b21e244bc8b5718d225cc61089cf161a05140e28dc10fa637fc66d41c587fa1ecc0518b0315b21e244bc8b57161a33444bd8929028a291c0308de118d230944b98be10f0e273c4f386e10c2a187c57b8cdb050a176c0e290550f76192c0bf852304fa1c743bb82ff150a044464e427d98d222e43e8414587fa01846f0886e8147028c56c80610f6604443c5897916ae37841fe848711b22fdc542814514d6279c3f587871dbe1b8402586d504fa0b9c17e82f71432099c11b82ad234a1dca156c2a50a4614ec29c8f4100f6006433f816f033645fa13ec14514d61e2c4bc8b5700c237841fe848712f630944f387eb1dbe1b843be87750e8a14ec38e82bb05c61f3c3e881ad0802145454e8365036d028e13e81d503b60ab41f189e705fe05143f5878707fa01846f089cf0dc201443c4897916ae31a43e887d30e3a2c345238f05222e)) (q (ReplayFast.packedGroup 6 0x3665f087b307621eec06c8ac11fce278a06ccbe107621eec5af84db0dc213342aa821b18620c2406c8c3b1602270c57f8b051f06013c366869504020cbc0c085b1123530ee06c83b117c22ca461d8cb3a0162be261dc3b117c22ca43a7861ba04e2bd206ccbe10762133430d8b2901b22bcc3d5912681b30e3c18986bf01b2486414840d9899a0ec46188be116be1b8435f869504023764184832f00561eec2ed8b2909b6155410d88a71f064164403887f107e15bc1ac80d924322a1206cc6bf129211a4703824701b1186e5f08b5f0dc230c41d88aff0d7e1a5432c820114ca37641ac926b14fd133630d8be1099a0ec43d987ab20a1133661d861b00261fa42668cb31db22b92659c4cd1876186c0098c3117c20c4c33b8d2d15d61b0c498826f14c232cc1ac8a7a899b30ec30d801317c213346968c3106e21fa418483b10f3a1b0c3638f1919722a1a266cc3b0fd2186c0098c3106e2368418984cd0d861b1c28644cd8fd236841d883091262299c8d78cb900a208042668a8098773f9c30dcbe10f6630ec30d8d7098772f846608371187532ce1d8830906562dd4189897f1e2645a261dcbe1187632d43f483b11b42336c6968eb717c20ec4575894313a6283c2e58cb299b72f847e08ae4996b1fa46188be1196a0e244988da10d862bcc6968af8996b2b841d8830914c616e465c832b14fa0d5c4d64c3b98622f841d88309187632d45708af3157e33043f48f0714c632e470d8a7c99831ecc9078d70996b30ec65a8abd15ca118472f4cb597c20ec47e04c3b97c20ec43d98c3b13962b9c5038af51b223db4659c7bf0dda1bbc10d88a718620ec41848e87063219b433d8ea910ae3ecc6604c3b861219ac4a1890e948f084c0c286e3141e48ba10dc21b145513fe0a986cf070e0bfc2c991e6843713fc519821b149e2f841d8841114762ca480e8a36843730c402c805500fe020402b807d043645fc8e88a1f015202ac1848c3b146e152c487866b1486291c9388a4b18eb1b8c5c24c3b84362d4e5f08b5f13371eac051491d901e256210dc21b1476013c040807f00fa016405380550156015c5158a2f1f1e186445e864918ea2562379c0d3065e0804642421b97c20ec44cd87bb0b7e2d7c37084ff146628dc3c38b5306b60d7450f8a1b19f61644379891d043642924cdcbe113362d7a5bbc7ff239d266e3708c3b0b8a28ec4cd8b5316ee28aa5a9cb53088e1e2c64fc97911b22e425bbca4b010201fc03e805900aa015c1ad8a1f1f1e277e2d888bc9337266c1ad835d143e28ac50d86cb05fe1fac8348e5b13b9266e51780a5010201fc03e805900aa015c6188b7516a608042238f3f117a1e2c241897911b2128227fcbe11ae2155461885d50b9628ec51b899b149e004c4ef80d301c6286c2ca84ff147e15ec8dc817089ff30c45f0831309fe287c4bf835713ee28aa27fc6c71f5a24c427f86e3237d277e2aa8013010201fc03e805900aa015c1d8830906560cbc1ab8b771436165467e917f041a277a5bbc55500260d644efd26b143d266e2a18b77143e0c241d885cb17c22d7c3708787146e30c45d6890f1336037419782010cf628fc67d8f290d35266e184890f17c22d7c03f807d00aa229c4cd8859110605742f3913293370c244878a1f13be266c5158cb30ffa19cc18c8c9e996719b43388c9f947e3e3c52141858cf606125bbcbe10b962d7c3c3807f00fa01544538c3107620c241ad81ed0656380c5cc80dd0ab20574487885b16ee179a64dc4d909ae1efa269c04b1e823e7426a84d30f7d32662e88cce985f0eac6674c2d8d7a0a12608c6c505092f6e1d78856970b1e245c287588e331a4c8eb871891b70f5446d4bc78f96371407f8710978b19bc5d8c30f10b928361ed8a0d069d05ee0bd817f025d2d9e3768cb308b52d9612c8afc84e7170c139862324ca2bf25a3c5a90dc61edc4c488fb0f9e1f4c8e48725034a2cd44708b470996114c2564b47996a159405c8f80965f432474a8b2f0c2a0ba412c8af496870f8c33c4b2f95f218545824b2b8d862322522c2bf0dda1bbc412888d05dd290677b8026889303f422447d99f821f647dc4a09985a200a44bc7e904bd1d763f48bf08e970e047324405821a042c59b41e18fba0df41e78423085606cc20281e08e93145465482d7244117962238477008d123604f9130808f011c7e244398eba23da143cb1d091a0a1c3a4843915d217942c9879b07121d2c3f94439891a10e43d083770e911d2e3a4848d1b4510e62aa8749050e2c84246859515b22c0c8e3852f087234745b48b0c8e932b1c3a48b030fd2123402e4749850e2c8431d8897153a1d2c49289231b862f843a487b716be11fc5044749850e2c84884871d0dc201843a489491d92111c23b849b15b11d2e44b8a9d14d60a1c5908a41150a0d643a5911d161a083422183b715b2291c4e78a0b0e4a1c9c522474b953a2a141ac82871642291c4e78a0b0e4a1c9c884871d1d9211dc6ce8ad9176208c402584a311aa23745f088131c923e0c1338fa30e96187c3db85d923552906884848d2431225e5639109091a01445ed837d112e102c542489794d60a1c5908a47139e282c392872715b2012c44b88d91b8625745208927148b18647d14a4185d61bac67f489797622b6424691090e3a3884251474d86ee1792143cac7050e) (ReplayFast.packedGroup 6 0x136c01680d9043630c4184835d1c861e2c48d89791d2e2d5c1f381ed1d8e0f942668c6913d21b1445e456f812e2f845af82a507621eec26d802d043630c43d983090ec20d7412e8e430f1627ec5708ec71d2d147e616899a842f14e43f58097040203645f083b116be1eec37085bf0ee61cc428f80a31cc214e43f582171cb61a6c17e846b1a26470403d441f85fe0db48f342178e121c5468991c0829f077405e8ea481d30bfc4ee842903aa006402882f4817b14e472d877b1cba3694019409798620c241d8832f0056061410d8be116be1eec26d81810ade19dc85f8c3106120ec41978be10f7606045af8dd901b2229c14d903f074a069405c80bd0b9646bc0ae8859113e19c4618830907620cbc5f087bb0302229c5af829b074a02e481f81a5017a172c0ae8391235e155420f8dd904361ecc189835b073a025c53587ab0ec1025e1f18097177e2b1c4fa9271207a3e9456240978baa1ecc5818a0324e240f47d28096817b30c418483b1065e229c5f08b5f05360e9405c814f207e06941f1856f0f760604370841f01a637643d98313017a0d6c1ae839d01d220e442a815d0b3e2ca410b8a61157a2efc90744418fd641a210bc6cb071e1a54349821708d203447ac804314ca29ac52e87330fd6110205ecc3106120ec419788a717c22d7c14d83a5017240fc3dd81811bb2036457680bd01d220ec44e867183da0d8a05ec41f17c22d7c370856f01b22c7c18488a7207e2b2c1f28c3107620cbc14d83a50172053c0d280bd01a637641ab821b02320d640288a89196a1b2c93882170d260bd458c8469121e19cc3388b3701a213d40218018817b15bc618830907620cbc5f087bb030216fc5af84db01a637640c280d90436229c2ac80bd0dba0a6c81f83a5034a168c0ae885910aa20f448b80e90bc204641ae863b0b3a3fb236ec6770302136c01590be8adf30c418483b1065e2f843dd818116be136c20f802b1bb2036410d88a7014615bc2ac80bd187603a41ae835914262c44544876524e22c6466f83a11d8e1ca4672859f0db933965f6891a99bf168c8574c3b97c20ec43dd8b5f09b6086c4538309107220fc42a8807053640fc1d283e70b4605722b7cc3106120ec41978be10f7606045af84db0056376406c821b121e15bc1ae80d514262c446cb91a28adf0c244878be116be028c61883b1065e1eec0c084db083e00ac6ec818501b2086c45383130ade2c4450290bf06b60a6c81f839d24e20e9458580b90ce619c4400880510b620fc4438d7f1f8203a22b7cbe107621eec0c08b5f09b600ac10d88a706121d9418c8807104a216c41f88870ade215c2e58c3a883f06141d88c311bb20364591835d14da2b24184832f17c21eec2df80d3083e0ec45f0818519ca0614805441f8aea1644163d0e5083d061606c821b114e30c45f083b106122d7c3dd8f8309b6337c2aa8d810ba206146ec832f00562d144038825107e221c2b7835d14263a3481e8c08830b36044538be107621d1c7c187bb16be136c10d85d1005a209444382c70b4621ac184890f005206126c0ccdf0aaa2f841d887bb16be136c7c1821b18620c4c6c08d83005a3644128835b04be2ed431d891a9b2336046c18be116be1b8c1d887bb1f06229c6ce4d81871e0c4c5f080d90e8e2d7c37086e307621eec2df8cdf0aaa136c7c1821b114e30c418489d715f62c4488c8cfb0d2a1bcc1008fed065e06044038825123620fc443863b1ed615ba66fcbe1043603646dc89d70e8e2bb46f8887f10aa36d466f83b10f762d7c4538c31061200a46c88d81065d36e666f8be10e8e2d7c3718f8307621eec4538d83005236766c8817722660b1c0f48faf110536460168be116be1b8c1d887bb09b63e0c10d88a70612201c41284cd10b621ac443890f04260b1c06381e9232530ee5f08db507621eec5af88a70612156406e890f02ba069461d4d8397c20ec43dd8b5f09b63e0c10d88a718620c246ec832f06ba00ac0c08807104a216c41f88870ade36062ac80dd121e30ec6bfc3e507ce179c9214c3b9c062e6461d85e699bf2f841d880d90e8e1eec5af84db1f06086c4538c310612167c7e085d124d226ec4fd8807104a208441f8887005213fc6ec832f06ba15ba27fcbe107621eec2e88b5f09b6086c453830909fe337a682d0071c05339657c8fc115d50b1e1d88309074244cc163900699bf13344874cdb95ca172c5794b379426275c59b4cb58d960bfc1b6828089ff168c6ed81e9226513361528fe1030906fe90581be81b3036427f8cb5099a03642c78be115922d7c3718ac31fbe05c265ac4cd01b232d466d81a71585336e06c84cd196a1f942c78c31030e29dc842897e996b036427fc4110999069e2c7857a81b3133461883b101b2069c56087e7196a2bfc27f8dd919b63bac53f4cdb86b23efa27fc201041a13fc53f4cb581b2069c2308ac0834f036465a83b117c22ca40d38cc188c22afa65acbe107621eec2df8b5f09b61b847248b2901b21d1c266821b18620c2465a8ac315e6271c3f390bf054a0cbc069857900a6017265acbe116be0ec43dd84db1c922ca406c84cd04361d945a989bf157e209440387e7110e20fc65a8201041a13fc53e4cb58aaa229c61883b106123764197856f06b23bac53e40d997c20ec406c86771a5a449c5828b290f562be261dc08902b9)))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc1338231073f27244b4432b8d7e28bc35e839f0d7e293c1af832b14350e7e5258a4f01520294055878f12f236545fb88d91ee61294100844710fa1a62195c21706ae28ac7408def05021abc125824d04ba006419e833b044a0efc73382bd851a12dc36f42818d763fec1a8425d8d5e092c12680ef003212fc36f87ad059a047403c9104842f1ac423b8a2f0d7a1afc3d58217146e0d5c3c942179496293c05480a501561e3c4bc8d9517ee23643ac8f73093e1b847b14213814a02ac3c787ff094508263e887cf035a18ac1048b35137228da104c9b913fd080e60382ec83d338fc57c41859c7e2bf20b7c7b916de155c1da83b3178a461a0aec66b2181041600488a881d3075432b80c78e66445a04bc37b1d490226071848e80930e1c3f382ff0d9e2f4c6f5828103f20412005c7150e124672004cbe1009209440058db5001101260448be1076201243dd8c31062639c402782bd0c4d002e0448be1076201243dd8b5f0dc2025c4538c310612094400485db02ee2ed42e8913306ba2afc0f48a5d157a27d456085910412085c561400997c201245af83b10f76136c04b82a5005a086c4538309100e133442d890f018e0f9c4fa84810012002c7ba40c797c20ec43dd8097114e380c5cc81e90b460022044c0d9159601260c2800701d2025c016821b114e2f841d88b5f0f760a9426d80490112380c0f480c7041a42fa063cbe116be0ec43dd84db012e0a94016821b104203645098309099a13fc004890e8113025c0168be116be0ec43dd84db054a086c07480070092201c450883f01b20464618830903da13341b1832b121e15648db404981b2061459188a718620ec43d9830906260e3c0b785db02ee2ed458383a106ae1fac0ee83e32331001e07480970402061406c88a718622f841d8830906262d7c3dd86e1054a136c10180070bb617440bb8bb5057a0e848998357073a0f8c0f482ff0882280c5788c110502012456982090f122bfc10989790d3621ac46c844711e63e72003cbe116be0ec43dd84db012e0a94016821b114e0c24403882510b6221c12e804f04a2133448780070902002400581e9073e0e941f3815c8013025c5f08b5f054a0ec43dd84db043600b44128887100e216c453830910ae031c0ae8089034a3412003c007010600245018b2924a5097604b802d17c22d7c1d887bb09b60a9410d880710b6335c10180e9114e0c24189863b0fd6077415e84cd09a6243c1ce8c0f07c6380c5cc81e9018e168c48d815d01063c6a101cbe116be0ec43dd84db01d2025c016818504360c2450780290902080c12e85551b6a1334883890e84bb06145828af9141e2f845af83b10f76136c04b82a50dc200b410d88a718620c24575891b0b2205dc89981e904122c3c10bc6f321490826152802d114e19ec42b890f110e153c2a68804840706140148a0f090203641c7831305222f845af83b10f76136c04b82a5005a086c1848e491042335c4348203040e291a101caf90dc208045878cfb0d2903a60c280d918620ec418480e91646283c536802909020d7412e820881d32f841d880e90406013c1288217083e2ca45018480883f2f841d887b30f76483c2aa8c3114c60d74104c4ab0411085e074804f012e08045a98051196908265f08b5f07621eec26d8097054a00b40c2821b114e30c4184835d1c86201c412891b217e216c443820710ae39140ae420397c2036407483b10f76025c1008e690ade080c20f8a8884070c4c128825e81d3025c0c280d904360ec418482030a3e03a45378be1040208345888c3119720d642558e43041235d43df85cf15f62c7c37b8c84841308345888209142618ec016820117c23ea410b891b217e1efa10bcf0316323d1458f40e981b2147c101821715121fac1b680e88a3f080c10b8c3117c20ec43dd82bd0a3e189e5da84d28a3f1fac189835701d20e72269c3090436025c0168be107621eec5af84db099a243c1528825110e18ec4538c310656156448d84810b46002442b42bd812e2f845af82a507621eec26d802d030a086c61884d2840718ec04b802d030a086c6188be10762080c5af87bb09b60a9415e84d3a3a20d6c5da90be857b036415e89e514ae12046088a628903025c5f08b5f054a0ec43dd84db005a086c27f864a857b025c5f08b5f054a0ec43dd84db005a086c618830906ba097472186711236208404384fe8407025c01680d90436229c61583b10612284c537856f15f6080c54486cb0d8a2c4456e8b19041e081c781866b121e33cc6ed8ea91106215a101c0d9012e15bc57d821b18622f841d88309041a0d645888e4309561af428f8add1632326c2e7804b0f7e135426782030902189c394882f11a6127a101c0d9012e15bc6188309076208345888be115f6086c1ac8e430956147c104802d1426080c35e8b191e061ff444188a710ae055c3fa88ef0ff22b740258c9b0c76061481e8999166e380c15e826710f6233c269456f985a30448ad8b108a3f284c016820d1f522c4435e8f031631085e3f58539042e18ec2b780d9013a025c016818504362f841d88b5f0f761b8426d82a50a3e2bec2e88b1f217e1ccc106877905fe2a222b7c4f5012e00b40c280d904362f841d88b5f0f76136c152851f0ade155433889e514c6174485f8821041a13fa338c09717c22d7c15283b10f76) (ReplayFast.packedGroup 6 0x3ac5174153800e293c2c98137143e0e2c1cf8a5300fa01fc02b808100aa016416b88bd02a61e8c48c86cd05b1054e0038a4f0b2604dc50f807d00fe015c040805500b20b5c45e822f02a61fa41338a4a845f0b5c0038a4f026e287c2c9839f0a221f94517822f14950e7e83a8007149e040c195ca4b060b01f403f80570102015402c82d713bd0b668bf825914950b5e09b8a1f000e293c36383750e82091c4d682d90b2a1fa43f280511a460b5c18242d9800e293c09b8a1f147630641f191f085af0b5c28a422b97ce00ca109c70516c633aa0a7c2ff0e0a31745b190090d2904b629c8018818f17ec3e440a98b223d2a003ca2b000e02a409b8a1f145e24745218b2d08ee084a003c0a90f1e053c51d82d9144604dc50f897312f225c446c8c61000e0fac513800914a647345218fef021210d483a400792f630944b9805700b201f403f808100aa45fc09b8a1f06da0b6451180c714a608ac00387eb1495031e0548413026e287c1b680a5014e2efc7a88a1b16c604b429d870b021240446be400780ae016403e807f010201548bf80a9026e287c11580071496289c17f842308520eac70681d51ca614ec37080c701450b6609b8a1f06ce0b641cf832a85b3286c0548137143e029405382d91fa20424619812c815302a4195ca3b029f029c0558619029d087e1118280829f352c32440a986ae02a4055814f14360d745118a2b0656087c5258e390ead107e3878c46843f0cac09b8a1f043e294c20f8789028b1fac17f897317c21f443e783e3189e06dc21181d507561ccc3dc814508831b2c62e441f8fd604dc50f821f14a60bfc195878912e62f843e883e3036e108c29d83ab18d61de2195c137143e0cac525871d145e0294055878912f2236425184770a32473a10fc7eb05fe0a041e7821f19ee32f40ed8bcd188d0cae407832a829f053c209ca4b0f1225e46ca88d912d20cae38e8137143e0294055871f1486091c195414f86ae0e7c5118a2b0f0e04dc50f808100fe01f402c805500ae0bfc3f58bbf1d4a0f8c1f589dd0756289c0a783090d961b14608878922fe22f451b89730cd6229c74383a10b4a1f4a1cfc137143e05ac1cf8a3f1ad604dc50f86c105b10e7e5198a2f0f12116464f416b81fa335410f8f46826f05ac527813705b32ddc3c44281879e440a0b5c16b14a6040c140416b82d60a06525807d00fe015c040805500b204dc45e8a2f045e099e3a78a3a845f01f403f80570102015402c88bd09060294055871f12d226e44ae8a371b86004c3918447093d05ae09b91cf00fa01fc02b808100aa0164515816b1446235446e80091026289c1b8846107d60d348bf8231045d05ae51587e70f6601f403f80570102015402c8137117a0174230917f145e19ac14083eb12b2099c24188d3046231845bd8e3f021228dc2c5861102d501b62a2806c850301f403f80570102015402c8137117a11848bf866b145e212c118826792b2120c63988d28313340c5a6884b17f207e4127884723060b641d487af03120082131c36b1b9509763f38eb6826f015c040805900fe015403e81372355086e3c485c10a8a32fa10bd1e3044d04de3d28a53026e085c515821b149e0294055878912f2365446c8f011e621acc2098a4a845702a40558c74843702a4055839b21c2292c10d8925124e370c6ca87590dc21b8c51f8949088e2e4210dca3b0c32462210bc21704ba288a10bc21704363d1451f421b94461e94529822b046208bc43a821b04cd08be10680a9014a098a115c1371191085e511813704a2020403f807d00b2015402b820112d60a048bf822b045e07e403c82b5042e292c39792810d6d085e3d28a53026e02a405586e3042e293c35a871d0eaa256c06c826681b71bdc06d8fa08503288c128896b0502080409b8217149e252477b86db0d690a06348813701b6097612887ad02e2289a06dc72f0f561b7c27080db1e61085e1ad878b0e423dca09bc7a500ae016403e807f0102015410b917f0152294c09b8a3b04ba293c3618a4b145e1b8c67f895b17c202541cf425d94a628ec3c4897b125243e42e2839e826f294c09b835700ae016403e807f0102015410b917f04a202940558281149e0d7c1ad8a2b1436288c699825d0b221e245178a3312f211646ef425d9bde077420f86e10dc6292c3f59115217a0104669801911860974859441f9bde02a405584411312262c6e18d950eb2292c20f8c290082097446144418f721edc1d582ad1466172c1cfc7ab146d0a0602b805900fa01fc0408055042e45fc09b8357015202ac3618a4b0dc61d644ae8dc3050212c43cf4281945e163c8cf42678f5a289a09bc441149e1b0c525805700b201f403f808100aa085c8bf8251026e422c43b895d05021e9452941378882293c3618a4b00ae016403e807f0102015410b917f0152029405581370462099c43b895d0f4a132452941378882293c51786c314960294055813710f621dc467895d094611dc1cf44138e3a25a209bc441149e28bc7b98201026d0a0605480ab099104de05280a70156340c425836b16f606ec19e8109050211dc25188dd10a604b450d8a2b026e104c5ce4441842e094405480a50f0e1e2c4bc8bf711b2099c11886d9083f0294055872f06573c0435d4217842e1af452586bf149e02a4052832b14460d6c3c789791b2a)) (q (ReplayFast.packedGroup 6 0x26561e781310f9618148c0499391c2127234dc46b0d35233638e90b484e3320c028827117e1090612088cc868f0d1c068498f80ea49241578a0093171b2c1b38d6a930349b48824279847e09e24b4c0ff23c201ea4b1c2b5004608a24aec4ef0d224412231c4cb08c5256e1438b1e92b3027c1b689dd18051a6e383869a846708541194945830613fa497c0a30f6d168610e85a081072494041491d8962125248dce2515cd24666448b0a922f12ac18148f3961e040c58948eb88b22dc434082a51045077e4df81df15e523761398c4a9193120418148bd85322a4245ccce7086905be5438a7d0b622a0a003c00702dd22b60038b369153001c85f4819800e3a2201cc039000e2062450c007219d003601c80070019101601c80070809227e0038e0a8833001c01c84188a7f001c01c853e90fb001c522486b8072001c4f946138072001c3094451800e00e422848698072001c45c4069800e00e40344859800e3432217c039085d21560038e369077001c49748398072001c916415b8072001c0ad482f800e00e44cb44898072001c244482b8072001c5d94829800e49ba00ec0070039209601c80071fb9208e00391869043001c6f8481d800e4822409c03919dd203e0038e229013001c78641df800e077a403c039216d0f1e0038039078d1fee00380390ff50eee00383ba900b001c01c901a827b00e409e4801800e00e45cf47ff800e00e45a047fd8072001c75447f98072365a3fac007007222b20a8c007007205423dfc0071b4d1e4e01c800714911d8601c8d148eab001c01c8b3c8e6300e40038dd08e4300e46ed470f800e2672379c00700722eda36ec0391b111b6e01c800712c514a600385288d63001c8274671800e416232bc039000e2782325c007131d189e01c80071f45169601c8f788b4700e478d458d80723e022b7c0070072332a28fc039000e40f228ac00700723b1a27fc0071235138601c80071fe9134e01c8994899f00e474d44cd80722002264c0390ff1130e01c80071d1d12c601c87fc895700e43fa449d8072001c59a44958072001c4154481800e00e441444138072001c40443fb8072001c411408f8072001c047439f800e201a1c5c0071049019e00380668657001c4104305800e2d12181c00719ad0b66003899885af2a0c5408259150d0b46364871524fd099e2418c7880c301846b0422f86a234ec1a641759a2642044ea415396f6212c2db8d3a8163398c8c1408781de0cea042c2d10605020e01c91c91b82375a01fc007180a3a746d3403b800e00e42e585450dc612543db8983117e2d1a01cc039142600ec01f878912e231842c4854b016227fa01ece15069500e64fc8083007600fc01c8a030c323d9201cc03913ca054c47289f48073020c3a38153007a281c01c803b007e0214311861913fe280c39183fb0b1e111c06984a111ba214c0958357130233f43d387ab0e2502160a98085140610444fa4085807e00ec2c5890911b23a7c041c00702a600f45038a0f12ee280c0818a17010e021401d8993007e18642c58c19120a31345f089251df6341c0418a05073637044f687651039020e0038be10206285c01e8a07010a020c4c9816913da0364061899d0f761ebc2e289fe82a700e401f89fb02ea054c502417582ea279401e8a070d7e27d41c4825d1262283c501852f007a281c35f89fb201e285c2ea89b48317248c3214175807a281c08c818b06ae05d467e8da10b321fa44fa417582ea28120c5c9fb0a8600e401f89f50316281422c84a1045e234a0c5c11913f600f450386bf04ce27b41be90e10315099e2a180390076038c0958849045f318483b417593f600e401f815388b212844698c611fd504de07180a081e7088c26086cb04460f3450040ab844623e2008c175002100f605889ff0a9602ac34e803d007200ec4c9803f026e284c0a98a170c461634482890917c2242c46c8b5718b21aac502871d141603cc34984470e3e283c0c38a030fca1dcc291849f13f1061e00385c51c3e1eec2d385a9054e133c0ba90be82a704dc5098103141e02c42d889fe826f27e401e803b007e1e244bc897116ae3184354877f103d02c63d58a0a81571a7401e803b007e02ac5098153140a19ac62c893f128a30ac4758feb13f604dc4ff80b10e46280c30c858a826f00fc01e8153140a31644a288eb007604da0a9c0ab142600f401f86c9141e054c5018e9f11a62dcc63086a90efe41da0a9c0ab14261b24507803d007600fc38f86ab128a23ac7f589fb0b0627fc09bc54b1b5502ae34e8787050a27fc2a5900520ed029e2d483930fa502961238fd506ce2882040caf902062bea03fc26f009101f637186b880b31a5c21f8b6080af001c71f8905175a2f847e088351e5a3a7426140558bba39b2003ca2f030e28dc0038a4f05ae004c1178723088e0fec069858f02a601f403f80570102015402c88bd026e287c05280a70156120c24e88d511ba30ac429812f06ae3f7c3d0917f0cd602c2117c2d7147618648c489251b86473a0c3c39f14a601f403f80570102015402c82d7117a029c0c38a3b0b8a08ba0c3c007149e04dc50f8305030e292a0a9c2d7000e293c09b8a1f1436054c0098a3704ce28ec7d6832a84cf001c52782d71436054c0098a3714660e7c52985cb00fa01fc02b808100aa016445e80a7045f) (ReplayFast.packedGroup 6 0x1afc4a4857916fa03fc52045698d7e15a42b589491b4a2d34520484788c242a2422c58313e10ba6584920f05d2351a3cecbaf0ac5093e0fc824e8e071c1c512467180f6399c0ca833a8c0f2fc412f45878b0e458a2dcc45917763d6a2d9c0dd01ca245a26fc4df0dbd161e3d58e6a8adf0dec913453f835221a2262cf911371129e3038bcc83bf0d6c0ef445f85de0e061c5888c8413211424a41df841a2f2209bcabf06f602044b9897118c22eb40398afb157e077457090bd15a2116469289430b7e247c06992290212044c2c380190c2214e4730408180e61e2457d4073957e117c57c807303122bc41048af30b662b840408a9506fa33744a18af51e3a2b42040c45f0b662b8457c818915e2077c53e820915e6020457a86c3070224c444a8ad114c62d441ac8136810316e4061878708be020457e83b10612077c53e820915e616cc570818915e22b447d583591e0e298a22fc74703122bc425384c508be279c55f44c584122bcc3718e78894f16e40ef84a688bf1d1c2dc818915e2077c253845f14c639ec55f445f8b72030c846820915e62b8456885b90186077c53e89bf1d1a14fc73c40738b72030c0c48af103be29f41048af3137e2afc3f48e7515fa117c45289e714c62b84568807315f21b8c746908d0a7d01ce1048af303122bc455f845f13ce2b84568845912861fa44528a6306fa077c53e8cdd15ea19ac039879911a9117e0c48af1157e077c53e820915e62a54106845f15f2131444a8b510ade298c1ac85b315c204dc56845b383121044578456f84122bcc472893115c21b0c5688f8715e9131673a8afd0b72030c18481df14fa0824579820d157e0eac0c48af116ea0cbc1ab835901a627dc531445f8b72030c0ef874702e110661b587e519ba277c45287c08703077c53e820915e608344bb86c315a22b844988a6306b2435c6a441898c76077c0c480c304be0e0457c826f15c218ec0ef841914c6164c4e0441984122bcc3c3838101022bf457c839b15ea077c53e866b0312030c31d89bf15a239ac2418c630de610644c1896719e6415428a87d283130e0457c81df157e117c54a839b077e0fac0c4445f84de2b841c08af915a2077c53e87e71022298c025820915e61e1c0408afd137e08341ac845f098a24dc43b889304ca09a4018823110fa35545958af4898b09bc570838115f21f9c4088a6303be29f41ac820915e60834568804b0f0e020457e863b137e26243b28e491a9e0c14445895120e221d443d8c2b184a233c7358c191a0e408c8e490210ade1cb222fcaf904121e1c040850915f90e060ef87470f3a2bdc3d68ad103be08245798e7515fa096457a86e304de2b8431d8a7d137e030c7358d07211a1c940f18a6310d619c4722848085ab1c9424e426f8c7639ac5688e7504122bcc22c85550c7626fc57e920f1696216422f8af507362a520efd26b0f0e09bc04087b305aa2b841048af5070218ec0ef8ad087032bc43c3826f0e0602020efc71f03bd09be16a85b3241e09bc57a84c5157d09be16a85b3241e2bf41048af304b22be43f286cf1a3e09bc55f42d584122bcc16a8a631ada210c60e8af50d9e2be41c08af10fb62d921c0c2d514c630743678af910861c0a16ac38115ea0b54775894687030b5408c82092496269216ac11913da2a541c08051108e27343638fd5081632a416a9220908f27a452a884693db0464104831313da269457a49ed93d2251e57c874f108f08245798af10b1e27b43f287db15f22bf412c874115e916ce4a38ae10b66211c57889ed8b1e44da423c9f30d8e2bd442389ec93e716cc77348479dd616ce4f48af90b662bf43ed8af10e9e49ac57a45b3928e2b844f98af5108e16cc5784847908e26344948af90c762b447358d4693e72be4104825915e527b63a78af893d31f9c55f49479cf22b444f4894715f127a61048c8915e5251e70e8abe908f08245798dbb15f108261048abf0fd239ac3ee8847241e2b8457887e715f22bf45688a551a8e1afc5b4484784122afc3f48af10fce211c35f8a54908f2afc4238af724b23d5a423c209157e1fa457887e714aa39ac42388cd0f9d211e1048abf0fce1e7625385b98f5a2bda113c7ad018505a636481691e7e25ac06d87b10cba05a479f896b044e0acc15785b907ee308a2dcc6c91bf22872104cabf0412330457c42098b721e1c20882088b731d1c2dc8a5515e116e63c389e8841308244f48af484132b4457d8bf10f3a16e40578af90e3e0df40358ae10d3a26fc4a18483108e3a4c5b681092306162419d8c87120a0efc7338afd175a2f8406184c71e1e4134846830504111e761c4879f0f3a16543648e6b18962be22dcca9515a22bec5f88a7d14c616e41ac804b090633041b88af90e3e129c0e68c53046204244a386aa93d33b6457d49e5892a0c9c11c465d9dae1a5206dc6bd01b5196e32d865d0fed1abe8ec846b2301040616686df0d5e3f92049c07708d6024c080857893c3060472048b78a163bf42e344cb96c62d3a231cce9036606c41a744318c2216f473543e18862132c45b846284eb1eac5f241e182060dac14087dd03c209d41f049df8b1e1f9461f49c981ee211c5b643838b260e0c22449c19b8e01044e04993932612b24dac1a50b51267607b85749337027c04d921c93330cd42bc4997979a1f2c67a82fd1361))) (q (q (ReplayFast.packedGroup 6 0x1b1c123851d13b903ae07581250d8e0292092c5550f6603ac1b58587009204943e987cf07c61c741438bf91096283412587ab1eb201cc31984bf09161484764852300da02b2092c36b0fa6182c2cc83e319fa3da45fc40eb86d6161c02485550baa004c03982b122360a541f18adb13a62c5c13b8f19150e437c42580eb04ce1f0402586f3046204941008c7a852b446c3e783e30e3e2fe456b8109052a351a158c36b05621b346b542b18aaa004c0398587009217543d9929d146a2d2c72a427596861f42105ca9101c6297a037cc4b1615015e14387ce8093155456080490712082c02b825d0025015e2aa8a2d0416155402b8b3b15fe2c0c569858700de1b0c162804684172c141748b050aaa1ebc061805715fe1b8c5698b3b138632242c38e8d0bbe17743e9851501960ecc53f820b1671015e5818ac100920e241028b0500ae1eac03942058fce3d52037c55500262c045168376809301247da80728093012402b8b0480932b040248a9706fa15545328ad313861d1c05780451c3a2bfc59d8013160229fc0398a2d0cd6012c2a28d43177232c447b88fd0402081437688d91c2e3e7403780c3100e23ba024c55514ca2b04569831304ea102c03980130f5e030c8d383b108c20ac457f804914fe1dfc179440b958209d42a28461009109d6582855500ae09d403987af01860ac40b8404980a2299456980490ed10dde2c38b4a85d301cc02bc5cb0a8a2b4c02b8dcd15fd015e2e585451386161c2d88e8d160226e460491c90e3a3b2423b879700ae241424e890b136909d62aa80131b3506d61da8514827306d42738138822b045453c426d8212182212ac7a900b907f62d88b0a830b01743d4805d1d4606140fe87a70f4a1f540818371082209543ae8073050e2ba454e8ad9150a29ac1ac86230fae038c31183e3069e0424947804b150909564af805c83fb1e94586837d1b5e1f6c081875d106e19540ed8711188d06160c290e11b5e0df433b87d50fb6040c140826d0da620dc305865524fa311a0c2c41101863a2c3d287d514d61e9456c87a700e6151433b87a50fb611640c28bf31bc215fc54e41858f4e01cc3d28545153a22bc542415b920a2eb4692856108a6056a03fc2311aed01760c2805d16262b7c79e807300fe09540fe82e904e908667f487f883fb095403f8f3d15be0614577805d16260e6c58d82190fca07f212acb2106ee102c93882551635102e1bb8f3d00ba2c9493588dd16350dde551805d16260104836848f16423cf402e818515de1ab456f8b130aa60ddc9078b4b008e2c6c23b8b3086ef2b7c0c28aef00fe0ddc79e807300ba1ab42ca87e508161e8c3619160891f01745898adf1516010403f8377030a2bbc79e80730a8a1ab44ed8b2504ea1654205906b0d0a1404819866f0b66158c47b8acd18c20774739440b8a8a24cc205893a84ab01fc79e8adf030a2bbc02e8b131f5a07f203fc18515de3cf4039854500ba1ab456f8b1314e201442518aa304aa038c2b188f716e649ac58d848f157214cc1188c49164a01fc566453386ea073456644a38a66080459084a324d62a2c02e869d06d62b7c0c28aef14e23cf403985450d5a2c4c4ed85530c1625b411487ad01a60cd414b80750186158c3ce80051cc623dc47e847b0cde02d445f8b510962195c47189bc8a67061479e836b203221ec5fc44a386d62b7c0c28aef1e7a01cc2a2805d0d5a2c4c58d866b0f3230e2205cc61178610d46fb856288132bbc9078d2a81971eac06542e99cf62b3213acb2515de483c20482e88483163424e418580ba2c4c1208b1b0cd606143a3827514e2276c2058b090fca277c7758aa320da2b7c545804b0be62824223844d08ae1c8c03985530a961bcc69e8db311a60c2c186872909461324312440b80ba2c4c1208b1b030a09d453889db0c322b7c2f98c63159a38741b88a8b00961bcc42488d319e230641f1834f0212162c4848b5718b208c442a884b154509f65ea84810a6509060c286c31db62b320c2c18508222b320c2c27d04ea01740c28a8b0d8e24345f9805104820e1c363840b0c99061656690eb0f0e1f3c4ad87ab04fa1e1c87587cf12b62c9439287270e3a094413a8a711612017458989db00e618cc1b88adf1e72184c0c28db108ee04246888c53081a44fc89180f7112b12fc7e491588c2724246268d95124a184c373905290fb117434246cf8a62019c47a427d9c6a01745898b1b1e6a09f486487230be6111c5c387ab223909f658d863b215109d613e88431636307436790a904fa210c6b68c1d0d9e09d471a487b87c6363213ecacd0e9a164c02e913d10f621f429387af0f5a01cc13e89b890fb1cf40f1487b9636164c89e8b250b62419243bc7af10d71eb4423c0730ad70a1c4dc45698f56129614387d080bb2b3402e8b1b108e12942088aee894b017471986c91e6a2b7c58d875d15161fa42f98f3d0aa645744848b570fae1aac1f1823106e216dc425835314e22a8c02580e306b2042494743d9924a313471f83d91371017635f8f3d00e60dc402e84610fd2129494b8c50894b2c2459286bf0f422b7c039854b1d1a3ce454584a50232164c577920f05d2249449388fb189a36542b08db121223aec05b881c894b2b7c5458b090d7e1e8479c8a710b32012c59085690ad6111c25288d318c230247fb8db08ad7) (ReplayFast.packedGroup 6 0x2c7c3f0871d06ee1c2c29d8c472256199454e82ff0c222a141ad917d0f1d0dde8848103163e1f845b184cb0dc21c145868de11ffa2a7417982fb926a2a12179c2ff21e10ba60ee85fd0b22031c89a8e4f0ae90b6e210876b08490b168848103163e1c145e684a7161a17e43018b03162a2ba43aa8af6849f1f8414292350bed06263b2830281b32b1411a83131576161c24181890186097c06c89050b161f4c084837518fd062611a8ac1049e1ebc0c4424f846a00ec55e824f0b0e164c52e8abb158a2b0431a812718323e9448281c301b209d68e48868849f09d453b8abb049e1d1c56289b3046a2b043d982c500e6278c30a854b0c6a049c60c8905121231340cf8be112162d5c49282db0f76061c84386dc858b09d411a804f08fd09d611a87b30a21093e5648ac519c608d611a824f0b1e1ecc2078fdf02e2030c132c7ad158d08d656289b3049e163c0d387e51dd62b0c75a8a771576012c13a8ac70b1e1f943cf8357041a19ac3d587ad00e6030c06c830912fe21d449f888f04ca21bc843862110ba08d42618b9884eb163c3f2879f06ae3bac53b81a715860834189827508862b1c3d68b8c84eb1f947758abb14ee163c75a804b0f3e0d5c0d38ac3041a19ac3a380a30dde1eb406180d907ca0f9c43a893f04d221bc09e427388f228a41399094849f00ec55e41f38a0220ba0cacae705322b3a0adcf692245032e54e80e314d50126311866b16e6318445f86f3210e121c4cf85a7090a264a01dc0cb00921554127837d0fd200ec6d08013058a01ca01dc0490196093c3f48e7b032a155401d815b00261eac5f9828704e9056e06580490a8639ec0ca8b0f138e1fa418987b30aaa01cc2e18cdb0b622c2c5f9815b1226262426e85a71f8230241c9882882b701cc2a188fb0eb6034c305913e80770124065824f1cf60df40ca855505d201cc4a185cb02b6262447d81a51a4a116456d86230075056e2e58fc1106a0eac3718a6d15b6116400286230abe19ac0ad88f703e61e4a174c24f032a1eac1438555019601243f4801317e639ec13a424f81960dac17483e3069e04241278fe700e5093e21a824f12090ba660480730f56065425242c5849e188c48287d3052b3fdc21a426b8f5a29aa127c0cb175a2f843ec42279312082e6268434832b032c02487e505f6065402480cb0fca22946f58cdd0aaa10641b5824f16f6054c7b441958136027c02480cb0fca22946f5855506d640b408b8f6882df0654334411f83a6044c0a540cb80921ecc0b7826b01961f94775820b00e61514113829515aa299c540804b01c60d64351875b01862404429812b0212047c5614295844e082c03985cb0a8a032c02487e51dd609ac0b78295131224dc47d8115058a333452f42c5841a3dc214ac0730b960a544974227841601cc2e58545019601243f28eeb0e8e09ac0b7863b13562a645488a5914e61164025855f11fa23ec46c89891e8224bc41a8fc109aa1bbc7ce88f1060a0ed4113420b819601243f28eeb04d605bc2aa80131d6e0d5c3d58914819705bc3d980cb04161ebc293420b82de09ac03982c515b6082c56a86e3203d0b1603985cb0a8a032c135816f05d248146e68a670a1a170c16242e98b96151454c8dcd153d032e135805102de15543d980cb045a01cc8ee864f0a8a172c071901f0eb6028c47d8989052b35c4113426b82de1ecc2aa80490b2a16dc3f2827704d6032c3a08073253a172c2d8891884d701242db87e502de1ecc43b852682df0a54039826b0d7e1b240b784c4831b16c454d416f809209ac35f86cd0d920a540398b8f018605bc78c818d0b2a426c174418d8b6229a20b7c0730b96151408c80e302de0d640c6837118a6042421c856084d701247198da3052a01cc1358e1b0fca2b248fe82e98b622b12135c29504d62a3c0c6c0730b9615140c68a5d0c460b16666812511ed06362aa87b3071e063214ac5550092004c3d786bf01860a546ab8b8d1b46009c77b844714ee2a3c184880b14b90a562aa91fd0025072e3d68056834b00bc015856481d722fc26e406d8baa072c6a3404981d601242aa85d5034a3b6c2308e1d0d86004c03985450c2a01b412f80c3024a260c14a406d8092155407581a51db61b0c00980730c2a38743f3846106e21ecc2ea806d0c8a070485e82c5049e303442542c5809215540758edb0d86004c039861506e21ecc681833d0756034c7e0928b13110ac65f082958f5a24ba137c7ad1539069607580490aaa069413780130f5e0e6c061825f23fa032a0d2c9b301d61d1c02485d50a8a18540d2838f052a22fc3e987cf239239142d385a90a0605641cc849d10ba10ec3c9867309910a5602485d511ee260c3dd8d9307560a520d2c0490c2a15142ea812511ee260c3dd83ab034a2a3c14ac36b1ecd069602485d513061edc3dd82a7124223dc30a8545136625f47248abb08aa19140d08818824b22fc3e987cf2392169c2d481a50a0621a2075c0490b0e03ac09285d5212a1f3c7c882951f62089a14ac555002626244c688fb12521d146a3871f15ad049609283e318320122092c0eb024a1ecc14a86bf0a4e1ebc039856b052a1ecc07581250d7e1eb429342958aaa1ecc14a87f31a7d0a562aa80eb0b0e04941b8834d04961e842cc825f01863ae45068f5909163382092c7b306ea091c4d687f3194a)) (q (ReplayFast.packedGroup 6 0x359a0f5c53302ba001c5708abf0c760d5c0398afb137e1e244b98be12302131c0f587b70f720eac4a282a306720ecc1118aab15e6499c4b08af483d707ac57c8533000e2b8455f86e30afd07ae299815d000e2b8455f835700e62bec3f5803d14c60d7c53e828505fe46043c481450ef21bec57b408197ea267201ec1dd0b22031c6b38e6723420102003c5550a6601cc57d8abf000e2bcc01e835f14fa1e244b98bad08762bdc22391d8807b298c2aa894315a22afc0ae81dd0a66001c57982c3155626fc040897312e22eb45f08c6118fa11547879091026e2be43f58285007a1204209830312ae0ecc3dd85bf0cca18448ae872d0f9d00f6039928523922bd430886bd20ba1c0c01e4137a11a12044104007957e0b0c555815d0a6601cc57d813706be07ac57c828514fa0bfc0ae87eb05862aac299831306ae01cc57d89bf0f1225cc4b88c2b175a2f840a2877b0ef22b4436286e10e36001c57a41458e3a05120f5c31300e62bec4df86e31b5a1e242ee85df12e625c46158be1209a155c5e288230a2104de55f855502ba14cc0398afb14c611e43c4897318562f8409b8af90dc61ee40f585108983424424041378fd604da23cc2c315561554299831300e62bec128836112862b4444e845920c646143c4847912e61bbc1d98984858715540ae853306ae01cc57d82c309822bcc111833d01a6250c48f844710be2bda260c53302ba0b0c1c7831306ae01cc57d89bf157e0efc1f5896115ea130457c87eb192d1306335878912e630ac22d8be10dc636b460d87b90bbe0a8c1dd42c380e62bec53e835f14c6102c55f415d89822bcc299815d00e62bec53e835f0ab62b841ab87b3241e2bc43c4897318562eb416185538756154a2adc07315f62bcc55f8a6315e226fc39e84a91556399c2638e6b0f1225cc4bd8c2117c224a46e0863d1c8a472427044c180e62bec0ae8a7d157e0d7c5318af10a6613041d58e670aa62b8404080fd08d625cc5f085ac8aa7175464944c18a6601cc57d815d14fa0d7c5318af106ae1ecc19d82ad01a62b84758893901010576299855315e6088c0398afb02ba1ecc9078bcb0981154e039815d15c22bec3c4897317c22eb461587b3241e14cc1ab87bb07560b0e6f4855f0ace034c750855a82bb2b44299825100e62bc457d89bf0aa62be43c4897312f22f846ca815d157e2aac8c09055209a131c1c5888d058615fe57985778d5e2bda161c52f0dc6241c67f82c305d9154e299898b15e62bdc2a9856f8f5a2aaa2b2ce1122e5154e0398af115f626fc3c4897312f22f845ab90550c7a2bdc722927115ea14fe335848700d10576299835700e62bec55f8d2117820fac7028af30402057457a453380e62bec54a835b14fa154c54a8073157e2bec2998af100e62bec568878912e600247358c1917da38048e4853e8aa701cc57d835d14c60d6c53e8abf06ae154c0048aab07d638145df8af515f22b44241878912f22d5c746871f18961f4464086ab0c5a19cc16589e4863f0c7c3dc455392e60202299caf512c22aac266c00919210e7e17f8ea4864b05fc1dd41eb84020eac192856f15c1039e2668862817701cc57d8e53054a26fc1cf883f060a23c43c6897911b225cc5d6863b0a86154c299867b0ac63b2c0f580bb1046039c4068ad08aa70a94454453380e62bec4df8e53054a19fc454452780e61e3457d432580e62bec3c4897315a21b8c0398afb18562f842ab8bad040226fc22a87b908b2357c66483ab0546461406983250cde19b454a88230db60d0406b8abf06f6298a288cf5b15a1039e2b1918501cd14363c6897117463f8c46444e98752139e903828e898b3ba407b8e2e86930d2451044c386f235aa253c97b12520b147af8868894b3084162808284770bfc211823b1e0a06cc39b412382462002251c66b18b204d44f2448f924a26246e086430f6e1eec26784d50f7d11fe23588da88f311e42e785cb13760c1223cc9bf15c21774182443b9fa6034c4a18562887302cc1d4441986be3d22205c1dd06d20efc1f584250fd60aa21e9c23d064e0caa1ccc7ad16290e16176808f11190dde38880fb0aed0b164bd89291f310a161b2853b0a7227740db424fa2121f84142824f03ba0e62127c28506ee0b142df910902062c7c3f0871d1606093c17f83850ef210ac29181c11af61e22127d10902060a141bb871d058a093c20583d306f619c42548bfc881744240818b1f050a0ddc38e82c5049e16fc3028ae90f1225cc5d683d306f60cec06985610a8a2bda1e9c25f0f522aca1bbc2c522121c741e78b63078a2a742748601156644ac58182ff1fb10a168848103163e1f8438e83d30f962d8c1bb82ff1e0a1de414285230a762bdc58184190c2a41bc3c443d3a212040c58f87e1179a075c1e9841905d20bcc7fe8ae9150a2a741ad840a86ef44243f0870b0f960f3c1e28a9d15663f6458181dd06ee1f2220cd10902062c0c3f0871d08322a1417f8385181e46d41f18b631c620a145ec8af6883344240818b1f0fc2094420c870b0f960f3c1e28d72883344d43f08b6300f61f2c3708705161a378449a8d331539102e8848103163e07741bb8ad90f1e25cc615840b0f92132c3708705161a3784664440b83ba44243f0839986de0f421c4d15119790dde884871d06ee32f4328915086ef442417481dd0206) (ReplayFast.packedGroup 6 0x1b7a092c7af04aa04941b88169040a21aa0b4c1250afe05a43d6850882d305a413987b3165e072a092c26f02490b465f08e1e84172624084820a84df1eb41398169253205a4168898b04dd0b462bf86c90e9a05a41a3836b1dd23a4c4e4833b07920b421a3c16904df0364137416984e61ecc003857f0bc21afc90c87ad0ad6211c1cd802704963bdc23481690dc21c2438a80f502c62b041a380d10b8a04241a484e90756089c3de456b8f5a0dc412e856a8bc304941b8825d10d5049600382730b6e170c4c1838f1f262b042e2854b0249170e70f8ac084e7001c2bf878704e625dc2d6c9b90af71eb44ad427384e615fc2c7857b10d509ce2bf8411046a09cc0038a9913be07f458742738afe163c3d980070cee1eb42e182730f5a15fc00385c3082208d42d689df153916b62bf84110f5a170c11a86770b1e1ecc2d645c392ee15aa2dbc7ad014516b632786d318dd15fe3d6857e8b2b260c3dd457f8f5215fa2c9c19f10d115fe02e803b15d115be0618ab68a670d444138e9289a30c1468b43fd8c960c341fe44a7a126389a1ebc36907ae4a9c9184007800e2afa0f3c77f0cfa247a0f2c4d108b9068e18684b0800f001c57b419b8c3e35443e74007800e2a5473a81e4825f0f8c8244117a39242445d1886880ff0b2c4344073a392129a003ce7515fa045c003812f0a663f52003ce7500fe2bc40398afb15fa001c3c58c21062626fc9078e6b091d045e1b28e7515fa0c4c03f8af1137e2bd408b897318422f8473581a31f4a079c625848f23920f8c0978af90bb203cc57983c7155621a41df856f03364a1c4194577816e13222b7c3bf000e1ecc03f807315f60dec39e833b15c2483c621455b8b7e24ba2a9c365069914ce1f181a380fe068a293c78d12e630c45f08765041a0c0c92d87f92181144611188ff0d821a542778e4c888311044bc4479823a3cfa22fcd6908d6266434c444196ae1c7c746848319021aac33989e4887716441b48448883f135426c814080ff01fc55f43fd8a9e243a1f7c36f14190fb63f58e510995051617f844080ff01fc54a908315fa051457b42a5835a21a20f2cafd028b045c4b980090add045e0038526819f00245e740bb87da0fba03fc0cf15f239e4003807315f60a143c5897317c201fc17f8145222e045c8d081db18522bda03fc07315f639e4003878b12e231844bc88d917ee033c31d8a7d025e02ec5708a6300fe2bd44a1899f18fa2b440258483104a1cac35087d080ff39e40398afb000e1e2c4bc88d912e62eb461580cf0c7601fc5798ad1025e2b8405d8a6314fa01cc57d89bf08b2079438d8563230a203406b88ef11e21fe41828cc9054a2d6a03fce790176298c53e807315f60d940678af90d7a372c1008ad100fe3d821e9c2ff06f2108a0a2c3790289045e1d58e670f7214ec3709116821b1bb418240cf821a033c555410d9cf20f4c57a83fd0fa618b473c807315f60f4c57a83fd000e1e2c3e88af70e3a2fec1c7897317c226fc09b8ae1021a3f5493b81ff1fa246040b583f3096e045c03c884d0dbd0ff60398afb000e26fc1f183e71faa04bc3c58ae112e62f84746813687a739e40398afb000e26fc3c58259174e1c7c4b98af30f9e2f840d680cf155618ac09b8ae10aee0432161d27d204a0d9411741eb80f632f420f41e780e62bec003878d18421ecc4df8af1241e123a067c7ad019d0796003807315f6079c1f1804b00e62bec003878d12f630944bc8bf712e6229c5f081e519461f4a0f3c365069a2f5c11881091ec2309c10080d30ab230bc1a041e5809601cc57d85490a8e1e0c00389bf07c60fac5fd87d1155604dc823903f092a04f42588a1903ce106205dc12f128601cc57d8007025e2b843c68973175a02ec0f280bb00e62bec003812f15c21e344b88c6112e62f841b287b3137e16fc90781dd08162aac63e9091026e2be43f5828520ba183421240bb80e62bec003812f15c21e344b98bad15a2115453e897118c225e45fb8be1062626fc1d583bf0aa62aac3dd8af10b7e177c63e9091026e2be405d828520ba0b0430884130f9e457480641e58ac2034c788415d98fa424409b412f86ca001c0398afb1bda04340978a630ab612a44c083ab07a504be0868af114fa2b44097820103ca399c78880d302b907960398afb000e04345788a7d15a2012c0978201170607ac3c6897917ee286415f8119137e131c0f282c307a7333c2df846b05250b0e173831307560a7c0d883bb060a13d4722849c83cb131c03c82bf040201cc57d80070f1a25cc61589bf15e608a40f282c31ca62dbc14f83d285870a84371845e83d71e344bd8c2502f60ff2097c04b00e62bec003878d12f630944bc88d912e62f841b289bf06722f0419e910507562aac06984c70f721eec09786e10c8218fc7a084470fa61f3c82083c70d322bca0d8c36513ba108494381b1224504361b28a7d021a2cfc788833914c6034c1008ad102bb01cc57d83650ef904361b28a7d0756399c1618a6302ba034c263863b0aaa001c0398afb15a234c4025897b184a04bc095810d199e05f42f088790391057653184c70c7615541b2800700e62bec4df833d04022b44698804b12e625e44bd8be117ee309450c87b9199e0a844f084fe800f01cc57d83570a6605740038ae1157e07ac53e835f14c60b0e0ee85910082))))) (q (q (q (ReplayFast.packedGroup 6 0x340c4c18fd68077001c04c804f0026279c081805d0b0e0df4022804905a61f9c6f580af0e8e0a644828be112160aac117823107fe271c0c38afe80270264027837d024a030c029806f0206011402e80130076161c003920f128626ec571918d120a31345f0890b124a142c267406f80a60264027837d0092054c0b687a704f60f3c003894303c239ac04486c700de0014335820480df0264027816d04f6022436380530f4e39ac0f0815300dd022604c804f02da0f3c82d87dd01120df409f41e19d1605b602e803b00a62b8c68382870f56014c044827700ba054c01d8ae50dc62b8c39f8d592511054e044827702a6017401d80530cc22b8c3a78ae702da06167ed800682a70264027837d0fba416c1e7929f027f04fc41b408980a602640278089007601742cc905a811301240298099009e0df41898125018626ec5718a610112040c3f380af1bd6011402e891b15ca29ec0098ae7145a001c9498c63091e24dc679896702a6263449487d30b8e14520a9c12501860f1c3e9408980a6013c04c808900ba03660f0827a8113014c024866115d6298457189bb009e04940618089000e4a2435c892512461b8c37586e91b862f845729055065637cc4638e4b14f5022600980530132013c1be85870b321f4c6fa8cfd1685014e0c2803b00a6013c04c8e7b0fd20df404480451b4219e41f1856904a90226044804f00a6061401d80991cf643841be801315ce14cc0038f690d9231da044c04f013239ec3f4837d104e054a029c18500761ecc04c804f21c21b1c3ae8e1d22f5013e09280d9030a022401d804f01321fa40298bf3214d03660298099024a030c131804f01120494061805d00762a4c00489231fb64a22027c09900a61b0c71980890206017401d8a9300a6026412e8099024a013c06140898112014c32980d8834f26c43e540d9824a03642064089813202240298125018649ac44b416d87b202b2044c0531db20262029c099024a030c044801302da387402981a704bd014e0b680990fce014c11a879a80a70264044816d0026387409280c3046a014c2f4825e846b0264044801302da387409280c30b1e097a029c089002602640b687e710221e9c2ba857100a627643d589ef1b0905b604487ab0112452c0098099108a05b44f84089846a022408187a52546001a11ac099011218ec09280c300ba2e4c0448007046a1d3c024812501862a7c0048272846b001c04485c5009204940618a9b162e00244918e848113022411a82b9153908d658180898112026411a82b908222a4a15cc08901320ae42088ae68573001c09280c3030a00244828299009108d60038049024a030c54b8b010f4a152c02e8587001224146614089807601740c28785000e026401d805d0fba061409280c30c2a0224303806e8113185402485c1007601740818545024a030c6958bad1246351c58b8f1901122a7a037c03b00de23ca024c049159e00ec02e818502061e9c56d800724f23a6409280c3046a0124567803b030a017404c8263a3ee097a11ac09900922b3c01d805d020606143ee837d04f630dc1e7823515ae1b1c41b8599027f04fc19d423580922b3c01d805d030a040c56d87a7000e49e4625422d8c3a20e2027c387009d0366208809880930264024841115a5012676a804924d6012406c805d01320dc412e8adb0c7604940618171152204ec56a86e3045a241460c8ad907c61eac5fc8f7d000d08b616881b192ca001a09dc09906e237b412e86bf05722604131927f049a11ac7ae8e2f09ca131419a8ecf091606c206cc099024a030c40881e3112d012604c81250186036402488110fce05c494e83831521012606c8a7915ae01744db809906e218ec09280c314be04ec56a929d0a12097c15587ab045e07e400391051a06152c2e284c7075601242ca413b8132118456d874f15ad036656b80991c3a1d3c56d40998792026409d801301b239ac4c8413b86d608d42bf874123fa08b409d8374846b0f2404c85990e8208d21bac37519f10f262bf858301b20f222c1c84300a20dd406c86c70e91036609280c306d6026412f924d02060dac02e80d9151d15fe04c8235846a0dae563857f02060dac1e4c3c90c3226422bfc05d0132161c1b5831307922b143d580070b8a26cc55d863509e33134247439b8b823a121b5c39b06d61eac278436b8afe001c1e4809906d60e6c3d2805d0fe636845618ac900fa2aea2bfc39b09e30a1c68383c981322b0215cc6bf1c0e41ec01342ab92da27247494235824a103204cc18500762af404c89df013206144bb8235151d02660c287b30b1e0264155874b1bea103a155c0990572194c15542b99e4e026656482b90132001a15cc2b90b1e0494061858302e231bc54740998572163c33b8125018602642d88f1518dd0ae60c2812501860f2455d8a77057202640f18a5d0096118c1b58c090c160f8c4b68bf901a6042445c44639fce001a1e4cac90b1e0d5c3d086d300820494061818513662b0c371809903c6182c4b680f708c60f241f18bf9021241cc5b681bd09e2001c21a8e8d120a2f848e987b9209a15ae2e781b489e317a489d872287931f443c387d312b6188c1a3c7ab000d0aae0c287b3046a193a0fdc1fb055509ce482863484df190c2978aba84ab395c3e942059602170451a41cb89e23eda0b4c4f109c6) (q (ReplayFast.packedGroup 6 0x1de22d9c5390b2e1992287c3e3177d05860b0838c88ff1b2c6f341678cea1af41fa8e0d1e7e1af41f5899b0ad607ec1d4816702c61cdc90e807b248e143c4c743f588d21a4a1ebc6150afd0d3623f83d6849b185424740eb81d623da122c24507ea0934139834c8b3f0d6407045618ac229c226accb70f110f76189835d07ba002453842f1849635da0e2c75309aa1d5a02fc62d038900e602f80388407080c17840038616000a11dc6c5047513e630c84f885530fac15443498a8a1d6a1a2c345069116762cf863882cb167c3d8401f8b3e007a010c59f0041001e0b28006897b12f4003459b8be2001a0b0c161000d12e625c80068b3318c400345978c5e001a2cac5ef000d163e2f680068b0f17ac00345838bd2001a25ac4b5000d15fe3d780068073135c01c407d8bb201f2001c003107515ce3d98cba84770de411d413993a204e22b5c0230cb911466b7845085530dbc15445698f6641421e3cd4f078d10262cf8408836b0ecc0da40918a9202422b0cd0102d9149637f816c8a171f849564509a1fa15ba278d1e502d913963658866899f0d7c64e4405805616ca000c00108090f463f183d0898b00bc41544a1805a208a230c78902d90fbe4ee83ee807b0dec01e441186ca448a206c36724bd0ffe3608b5c87c3361c12a43dda37a15ba1cec39d04c50f2654783c9158d0f6639b801687931e244b983c90f5a2a921e4c0090f4a2b321c3ce7106ae0e1c1ae8a5d07922b143c4897118c23e4c1238ac707b204240898ffb0b1611dc35d43d9848e30341a943d58f1235344ba897312f6176c2ec8be112523e0c8e481a109c10f267c98abb0f1225c4630897916ae417c3948f93070e2aec3c4897118c225e45ab835d09063804661877f0a9e04d40cb881c871b16f4003438795220e1c54b83571f1a0e3454d8e7106ae4a6c3e9438d9c0204244d043879f1a39c41188247158a2a44241878912f225c45ab90e884131e24241897118c237947fc87290e560822009c01321b50e0e00988ac86fb004c3314375802649521b8c01324750a4e009829286d7004c82e42d380260f7215cc013228d0aae0098952850f004c88c41ed802607b213dc0131d7d09de009859684e7004c1c6427180261fba131c013151109760098b0684ab004c4eb423580262c7a102c013164507a600987ec83c7004c3f8416d80262c9a0a9c01315b904fe009859c8277004c2cd412580262bb2081c013154103860098a6e8193004c36b40c380262c62060c0130da102be0098b10814f004c36c409980261b52044c7ad0add01f637682d12506248c817406f9cee152c0608fcf11d223b42d4405d81ee45b44ce405780262b2a029c41312ad013e61487728093004c59390eb200a161201dc55f0ac20384415401380ae001c02987a500ba02242e2812500de030c2a58013120a2f8448580a71651004e0278013024a01240f1807d0e3a182c04c837d00a649ac4f3813b12da03dc02b8633000e00ec71f843508ee042444a9122811301f4009804f009204940f1860b01320df493589e7027625b407b842d00ae001c01d89c3160a299457f87250e4e02bc6268089086a19bc20240af80760264027801313ce2c1402987a500ba012409281e324d604ec57f86e300fa1c944e18057000e030c4c487b70c7a1ee42b58c0881130124009804f024a078c305809913ce015c003854b14ca01f401d8b050e4e1c94935813b13860df44b680f7085a030c62688c1086a0c3c202407d80de1f3a02bc7ab00a700ec037805680930124064800680930264009804900ba15cc044404980a602bc585803b162e0264027801313ce2c0403e8048815f014c2a58099009e004c4f38b01009200ec58b852f00de155433b8383015e08145348a8300ba012c2e28e85124a248c6e1890b1e82408c1f085a68193014c01d80990026013c4f38bab1601014e04c804f0026279c01d804900a6094434e81530da6161c241813f0096040c1be816d0e9e274c37988d30942111c064911b212a0f8c78f834f0d3208744e440c9809204fc029804b09060264027801313ce00ec128869d02a61b4c102805d0b0e05b43a789d30de6234c250844706fa0c4c06485790b7e362c27881e8840b004c02780990fba07861e7818787aa2f1a0b6c69d0132013c00989e700763cac2c387ce82a71a7401d8099009e004c4f385871d8201242418099009e004c4f3827b00ba161c34e8053027e012c01d812501861d3c4e986f31306234c2928153212a39148e484810f561ac400383b31651054e02484830132013c00989e70b0e00ec626909703d21eac143413f80763c6404c804f0026279c06c810380a6094434e803b0026013c04c865907061b4a06cc74f14c9014e029803b150e01bc625405380a6013c04c8013015e00ec2a585b5000d02be366827080df0264027801313ce161a029c099009e004c4f3805307c6212c118858700760264027801313ce01246258b0507fe01ba044c099009e004c4f380d880df1a7401d8099009e004c3a78e55212a1abc543405380760264027801313ce306458285871895011660c8a7e807700ec081805d0132013c05780130f56142201dc0070a960264009804f06fa011400389e7020601742c382d30fce37ac0578747062600ec5348b011396171424782ab189a08bc20081f90f26) (ReplayFast.packedGroup 6 0x3a8c2e9836d030e069c3d281ab1bc20844841854b15d208545858ab115ae188c0028a9d078a0c241278426800b00147514215830e09ec3d285d303563a8c8418ae90a9637841b6850f161a093c56c8215000b0f3c002450f830e1e942e981ab21062ba46f0910f15b10f165748a9d0612109c28787d68423174c0d5818704f6420c2a5821116162c0457385c113522b5a108c27b030e1e948418b03161a1d5457441ab9a1e3a8a0d3cea306da0f141f58f50830f3a8c13d85d30f4a1ea48418d0f034e0ba40d58ea3079e061a0d5cde1153a2acc1bb83090355069e75185d30f4a343c841836d0f5209ec1088ea305fe1f841e784a923021c2c0d345f98d8249722e9c03904f5150675187e10e0a396c77a414f9d461f84365814e842b2a7410a8ad8884f15146f0890f12e61e3c1bbc54115390d360ea83f3085109b605d8426842b116430e41d786f6075c07c814c800f11a4003403980723a8c136821506ee0d3410dce7d01a61e9410d9082842b0854769421b9606086c57445a598fa15de2bb851e84db3b4c3d28b0d1d460ddc1e78215055a1e9414082011cfa034c1368ae8842b3a8c1bb828104021e9410a8e7d01a60d94296ca6b150a1df456c42159d460ddc14082150f4a39f401c852d16061d3c58a452d9faa3f4493b824707c632348c1450793ba2832217c961156504be09787d286ef1ea43d28c8b00721e9458183772546420a1bbc0390f4a2c0c60c83e320923a8a136cad90cb21dfc91e421f880221a20f5cb0d15b2032c6af41c997fe0e7201cc0390f4a07ac3d481c919163a8c3d2910921060db43c4897118c2188c13684348393072410f8ea2856b301c165841883d73a8c01c87a90f4a3e3c64581c99d461f8c1e7828106ca08943fb81db03d504c6098856280e329645398071152104c644f80dd0ff100e63d28039221217e2095c1c90d0500e63d28b0d025604c458e90830a9600e454e42af8c46424460491c907c621a4824817083fb188c57589b918123bc403182cf0a0e06a402940398f1225e446c8973175a30ac5748c05007107862a18a92807307847658ad908b226a491e8cd9230a03743fc803883c31e0432b41c98dc219fc69387ca82633a8c1e787e305020d948418131188e32f41578c15084504c67518365050204c405382f124f904ae75181fd21061e940958f8f0c6904ae75181fd0fc607843d287a91915039e02584cf0256072408580e68423378454e8ab306123b320fec78903fa420c75185fd0f521e9464582110996181415a4211856a164410842b592e22a74630864112e507f68418ea30f4a1f8c2fe8c4705021b8410082b506ee378458e8d1903f90dde75183650502265405382f1045102a6751852d0b220ddc05441e183c23a8a0f3c40503ce0cb208dc66b0f1a25cc5f690791d96169424e401b8ba6006a016d1c918c22eb42a190911efe3f144878e6f093a21a4188830f0aee2074217827d02361922015c02f005600b47bb89aa8a0b0c3426285050d091a8e3c78bd112e616fc61890a10f951976311915e802f4a5c00b41c5838a1972062c64b093a03144708b808473136426d8d2483e307c411c46438afa190a345c453123919ee33684048cf330ac5d6890f0a0a2dc201cc039113d198e29584db0eb115de63085431f763d4c91e8bc50aed19862cc80188cbb1b3c3ab405380a61cb22e6c5cd1a81196664a8ad88caf3b2c56c8c95063a48f232acd9915b1068e18581a28ca71e2c4b88c610531194618487210ffa220c5ed832a8c9b081c5ad464386320ff21bbc68b06ed190631189b9086a38fc2a591c9161a2b647d3847b06320004535463f8622132231ccb970d1118d688489b88b6316c406141878fbe33ac0c3870d179a1c2c07f8175067e43dc4b14633827e020411fc23f045d18c625c80f6818f07742c880c68c5f06b48444625849608ba30eca6b01960d74495460b8d32274419f46058c0a1f8c0ee860a803f0efc1d4801f0afd10ae0b6821b161105be03d834b067604ec0b740e98b0e171c73382fd0dfa03a42154613a3761c52306c7eb0b0e431c2d980ba8c1716448618570870b36541c242d58e4e0b52296c5fd0b2215c423584ca89d71f3c694864289431a04344866f05461282191c5cb0b650c7e6158be1063e1a22176cc2b175a0b461918f5a856f1c9c176418b82da054c102825d002614bc2e282d1031508460ee87130fc60adc38b84eb0a59080e14f880f040633cc22b888b0cde084434446098a5e07643c48b850e4e36b44b985db0bb22f84407829f0f710be638a81d707860b6a15bc2f9056e43c2173c52f0c762a8c0f48789170a25cc1738be11c3210aa1c2c61f0c3a1f343ab8751180e0e12303c6150b8a1292296c7e3197a19a20cec52d0c321e242978f3312ea25e44b883e11b2a31847468f53033a20643b884d28c030c4c1ad839c81b30d7453480d914d9055659686c122621a4a075c5cd02aa03ac2af45f99372420a2c7c5bf1d8a163a2fbcc4d22ba054a2f8c9b90afd0c0639b801716fe006429c83010eed005635e8737002e491c5bf9131091600522f7c62322b917b61b48d368bd72ec440345e98afe15ba2f0c28506d5171e2c3859500f516f60288e5900f516d6123892c870300c41c09070828b1fac0a242e185ee0b843bc410f8d7a043a16ec2f705ba))) (q (q (ReplayFast.packedGroup 6 0x856002830d06161e0c335812502da095431d80e5063a0c6c6a28dbd0bba26243b281a6842717745b34211876e083c22141eb8772177c07285e2835730ac5d68be120f2243c3b28db50a0901c6008807115ca246c00287470c7626ec5498aef15ce062456741a780ce0c0c47a84ab0a6a113423e849a83131e244bc8b5719a2121c4b98be10eca236424180310a9a153c62c878300be01a4240880105b2055c40b835d0099061e32584a282eb0c646688be10eca3e14004890b0c46113c604830300d21cc4255843714a104d62a6854f0269055e1dc9015199d04d60338303119612ac22e864c80631e244bc8b5712e23344243897317c21d946308c311d960c64848830d0c9601a42c484a3103a08341ad803080e30044038817515aa2c2c5618005138e2c4c2a18fa50f1225cc4bc8b570906378c0c48a6712e231842f78009155e1fac0ee8135177e0bcc3068e0c826b00144e38b130a863e943c4897312f22d5c2418de30312299c0ee87eb12e231848488135175a11540048aaf18622f845ee87470c021f1c454813d1ac2394c15d836f02ae0eac0d54135826a061a0c4c78912e62eb42a1845512e231841a1848312f22d5c6188be117ba0d748c5810b089612ac00083030f8e04d20c3c5431d960c34185878912e60ff440e8d2e82eb0044038812d82ea061c335878912e630ac428812d0a860c620c3c9cb15ae150c22c878917ba26a491e89730bba03745f086790ff206220bac00502662b7c3568b1b0cd619e44b9846082b325cc83c812d8f1225cc5f0876518562f7422d83030b463b2c18684c523522d6a038c011153201c454d41158fd60bfc1b6834d1af21ccc121812d222d044e08a878881cf0d3439940a9a0421f4a038c005154626ac0f087891f4a25cc4bc8971175a2f845ab8c611e1e424403486ef1f9a499a008c0a9024a040c057807101ce0dc400281530a8605b412a927104c6083402b811301a6158c2dc88f711fa240437786ed18c222fc5a88899068e3e7c5b885010b96188c3c0866f0b52169c1978fcf0021044e93880410a861fac0ee836f217a050c08481130032055c2af88f718c210d41a341578b7e0c8a073c2350153039c572807115d22a4c054878d12e649c44b88c6112f22fdc08c8acf000a2bbc5498be10eca30c461589bb14f645a47ca8d390582000c18188131f3e1302050c00518622eb46158b1315be1ab483c8005151641b40508f3716e23dc428088ab09b60a9c202413d8f1a25c463090910a19039e0ab81590152039c038878f12e62eb460281190e8e04f20acc00502ae02a40738133000a2c4c4ed874724e22a2c836878f12e630ac5d68c3115be1be45b88f5b01ca354c11c82a71011055e07380710f1225cc0028aa30e8e26ac08c813d801a0d1a073ca9d0152039a08ac00d12e502a605483c881cf2c3407180a3153a01c4073824701960f64729837307ee2e32073c0a30f1e25cc61591f524062842071c005164102a606586008127032c1314091878609b2038c63b0126015c55e8ac700e249c404840718e5e49c403840938126040c05480cb8fd60bfc1b6834d07b102a6092854301c2038c057826306b21be40a94093800a18ec3a3809324e21cbc0e491ed0f1225cc4bc897b18562f846188bf7184a268c038809115ca29ec5309169159e1d947ca804b0701024600281c923da1e244bd8c25134625c4630897318622eb45ee80911502299c56a80e319b2150c8488da90896039a048c00523da2f740e4878912f630944d1897118c225e45fb897317c22eb40ac81150eca0154106830321222e8c160848080e300143c4897911b225cc5f08bad185647b40e48a99152629645488a7300e21c6c0258f0f08b211dc23d80910d761b6c8a24093800a014404991ed15d2028c3c4897318562eb40f5409385fe1b1465540398e0619c2002c5d31d4600141e7815700721c146238cbd05fa089404b860a800b3a8c0ab80390f4a032c0028213042100160ab8039019602a42fe80050125032e2e987a5046a001401c81571d461c1484187e3019607741b78def217a0f4400c83ed0a1618441a781091d5618043c7897118c239da065c157000a07243d2813d0f1e25cc5d68ae90196163a09ec03902ae3a8c38290830fc61f2c265812b8a7604ec1b587c903aa10548ab859c807309ec0ab812b007205d409e8ea3188e44d47fe800505860a020bacea3079e00142fe8ceb226a2f3438580ff02ea258c19f413d8c063a8c7fe8005030e39f41b2828513ba46b4731861707121cd4749412b84f6257c7558005034e1e9454280051d46055c01c82e9039217f43f1820d027a1dfc3c1812b179d04f60028ea302ae00e417481c90f521e94559820d21063a8c0ab82e90e8e1e943c5897312f225c45358ad918622fdc6308a191ec23c9415f84011f3e04f2108c0390469069e3d281a7046904ae6158c3102561a120d5c0bb0032075421241a7800a2a1458687a902ae3a8c3f1800515d22a745598601041a2b6422c878f0d4625cc3708c2b14210566771820d1e45055e13d85d302ae3a8c1b281590435061e751836505020f3c3f080050aa6108c17e902482b33a8c1e787e1095237b44cb41578f521e940028d72829f05640ab8382800b174c002814f1d46174c00287050d9635f417f854080e701cc604400584f6) (ReplayFast.packedGroup 6 0x2a2c0bf80b88427001422b8ade82ff00141d687ad157102e6002817f13b60e2c1818887116212ac1de80b918ca0e9c3e882c9051107ae377878b12e62f8422786ed0716223419588c710e225e45fb8c311856000a007c0550d3a00442aa878b12e625e44b88c2b17c230c45fb802b03d6113c37786ed07160cac438888d118e080c001c20d05820bbc130823d001e000c3378a1910f9080e34e802d14f107ae002878b12e21a740168ade816f001406980df14e2164446140918302060c198406583b6024202ac00515322a8c008855500aa1b8c599878b12e625e46158be11b2a1ee403280b7035615fc5c641ab800a2a8c37187b913562584546908d035608b45f583c70fa506ae0028961151a423455183b304a2060c37189ab11421d641018a90816f00144d58aa30fea2a344b08a8e80cb00140088555154626ac54c805514e604b4032857f18e1019600280110aaa2a8c4d58a9914e604b459986e30f1625cc5f087b9030625e46ca87470c762a4405381ab00ca3bbc39280b683572ccc0c1878b12f223646ca86e3128a228426b8663120e18e412d871d1c42127a096cb330dc61e2c4b98be10f72060c5ac87f5012a173c1dd80b78f1625e45fb8d9512e630ac15182eb0d121d641348499122101565478a9f1a1e00143c5897317c22a8c02a8a9718e202dc70f857e816f00142db8aa280ab0014539878b12f223645fb897317c230ac4b88a9f153226ac551869d0022155431d80551ac21ee42df81831522010405b81150262296409686891432115c14f84fe82631fac1b781dd0b2242f42d9811f003104b60c182a30cfa22847a0411583061a0c8aa82a309fd02de548878b005a25c2050c2f7003101560028aa30d3a028c5488347005b31842a58c09137242447cf82cf00a5004602a8005005a02bc0b68011040a1b8c09281030142262449b88fb016e1dfc1b88680816f0494057815306e20b42050c00502da1b8c41a80a080ab00b4057812500220814002816d02061b8c02a82550142262447d88930afe15bc1ba8b75016e1fec69240b78bbe177444988fb126e1b8c5ba84710ff6156409891fe814300140b68d2d0bd101562a285cb106a407c4c4893711f601542af84530ff6237c34183b70cde1012016c00500220284016917a814300140d58005002204b40508b1315322b0c08a80051626435457f8b0f0f1a400c4b9850917c231047c18f2d17d60b148bf83d7239102860028011025a07ac05080b7070e04563008961099a142205bc0a1002204b408a81ea8143004409681eb016e00140508acc83d700145518a97060e2a7a096c005002200b48bd8005005a2bbc5728a9300222bac34e812d06b6133477f412d800a2bbc5498abd0dc626ec31d8b330f1625cc4bc8c2b17c2242c0048bf70eca1ee455483b9120629ec8b48f95126a0b0427f830506061dfc3c0866d0ff22d6424e847301bb077c25680b90c5216ba016c3c9000a004401680dd025a271c5898ad5161e2c2c3c4824918962f744b9897917c200245ab8f831e5a1f441c581ad11760fa43e881e785964642096c0dd025a00b2046c08d180e071206ec0dd005a0014589801117ba2c3c3c4897317c23e0c4e38f2d060a0024557897118c2150c84882d50be103760168011014218044b0878912e602dc0048a3d1c5a0c7a05bc0050f1225cc56f86ad164a04cc176923d0cf20c6437286e70cf50286016800500221e2c4b98c2b186200ac4b88c61175a045456f86ad164a028409980710ac619e463e9091211a0374120402d800a004455189ab15322a7c3718a910f1211646d6897312e217742ef8c2b175a2f844538c611992357c7ad87b90cde19b415184a1060a0c0c1dd86db10fe423405c80b705123d4c69785290ffd0046008802d024a0dc4002825d02a605b4081825510b100b6002802d03572a4c577878912e600240d3caa902b31eb4574402d802200b40d38a98805b0044016838702b21804687812c82b3001455189ab152e2a442ea84590f1226a44b9897912f60b143bf8a9d175a2f844598b571252084c2b387bb0dde3d7c0bf83bb00d2097c9388a9a805b0014008802d1626435457f8a990f1a400c4b982b1155d00b600881ab005a00440d581e7022b1e344b98bad18622f843b28115185600ac0ac41158f0204520f3c0110f1a25cc0d580a124e2038a0d5c005154626ac54b8a910baa1e3446b8459135225cc4bc897b058a028c37786ed199e1dfc2a48547175a2d5c4948c950ace3d7c0bf80690db62a6c9388a72834f001457f87611625046e8488868805b1d1c3c68973175a2f84618802d0eca046c8c7811502b305643c6411b8f1a25cc3c08783035500b6002878d12f624a44bc8b5712e630c461589db16362c24335907919a200b408d890f1b3e187c0d082c50b463a0c2eb8302822b1dfc337866d00aa079a038c00512c22ae2016c0050f1a25cc5d68c050f061e044bd892912e206ac8758b090fa631f4016401180e202bc00880c30cd60494081815306e204540d385432551069e06180050e8e18ec12a816d0a8619ac33c8ead03d6217444890ab11aa24fc2ee89330dde03744378b71040e069a08ac66b024a04543c18315062e2ef208ac66b024a1e0c33c893f10de2354184856f0e8e085437c8d0b177a098c37082350402015c1f58bbf0229)) (q (ReplayFast.packedGroup 6 0xc3c589731856003c428897b125225e45ab8c210e8e04c633584871f0a2a5c6158be101ba3e346e0853f00cf019c0d0805f11ea3fc2083c01d0022155400780030e8e2a6c4e58b0121ce1e344b9897118422f846e08d4f0eca472402487830f1a25cc6188c211b822f843b28d4f0606204c10383290a961dfc1c58955239225ec49481350346066c3da86dc809331848488106803b0014001800f15462c6c002878b12f22d5c4b88cd118c225cc590801d0a960d1a00ec66b121e0c64186800513b60124848864a8007001400780110006007432781310aaa1e2c4b9863b185621440bac66b02ea055c3c1803082eb09643c589731f0a2f843b28188826300143c5897300120e648f5402b8f1a077c4b8401d80560074001800f0f1625cc6158851068e19ac3c5897312e225e45ab848718c205d43c5897118c222f206ec6ef0f720a8c34140918f1625e45ab897300d20ed464c406997c218f433584871f0a01a428a8034805700741a3800f0e8e1e2c4b88029805a2b5a00ec0030146003c6f0863b0022155400e8d610f1625cc4bc897118562f845ab8c6110a22dbc8aa87b9054625142438175153900760078b14800700140078aa30006001458d866b0f1625e45ab8cd112e6276c00e8b251e6a317c5d387cf035a190a00ec005163619ac3c5897916ae121c6688973186230ac128874718b62b7c02f8413092a253419389e503e2081c219868509b2367c37a400380221554007863b003a00a4098878b12e630ac5f08c3110a2000c0158259150e08347c2825917c21d9461588510c76155410c402b8eca2c5c54186e3166608347ca809109fe0c0c5ac80dd0055000e00780030021086669c81898cd6062409a803083d71fac39987730eea14e405040038f1625cc4bc8c2b10a2000c3358b57090e25cc615885112e231844bc8b57068e05d6335854b121e0c340ba40038e8e1554541834703d6000a0f9c7ad1519076610f8c08826300140078a9b23b6193c0088a8f14e61e2c4b8897916ae121c6688c6111b21d1c31d80411522120c14c805f0b060416412813114b102de3c183112122192c209849d1c7e239c26484af087900a600e800f153a028c6f082fa803b00140078b1b0cd62a2c551878b09e225cc4bc8971185630c45ab8c6119a2121c00e8b2500523cd45d382a50f9d00760028aa315162c6c836880309b21d1c05b89db003a00143c18b1b0cd6121c54589db0be62b7c52881f2816f00144ed80b71e4a202205bc3af129501563c58973001208e2007c105068e003c11e80550f1625cc004842f158d003e082800f0e8e01540b8823904820154007823d0f1625cc5f08f831856041400885550dc62ccc10c8d6f0f7225141dc832b060a231c05b860903b2149c16a861f07a9090611e8105001e015431d8347000a1e2c4b98be11f0630ac3a380110aaa4474893892f0f86251426b8a11161908f608281b0845b001456f42138dd2173c6b040dd88e61e2c4b98c2b1ade25e45fb890b041a24d416085010efe1e043fc80dd090104163c58971020a31842a586231372161438e84770be905fe604843507c604242da4105801e1d1c3c5897118c22d6402a81710173152c3118c090c5e09d2015c78b12e62f847c1844f12f236546158b590dc62ccc6b785cf07160c14195888d11e2231c2988e09120e1d6410682b6801f003c0158ac8801f02e4015800f045a15fc5c6927102fd02e60158ac30056004400780550d3a1554116821b0f1602e46b0897312f225ec72985d90bb630ac6188bf712520edc6b78a77060608341608935129e1fe40cd925b09c102e63c58d6112e630ac5f08d6f0eca1ee453b8f95128900ae01580551a1e02e43c589730012084a015c00f00aa00ac0028a811626041411cc57f155d02de9008e08805702dc0078055002215543c6897318562f84618822d043608e401581a30433353c7ca8a7e83471e344b98be10f721edc0c1876512e231846188c2b128a0c0c19586191f76068c11e868304320cb211ecd0718320b3c103881321221c3a11cc78d12e630c4615802b0f1a25cc5f087b90f6e1d944bd892912e2318461582391e6e1a0453f877f1a9e30646839091059e1c3a11cc18309ae25141958619118e0a740f2422d801e06c60029064816f003c02a80b7001e15fc14840b7802215543c5897317c202dc10d87b70f1625cc5f08765185630c4015863b0362394c4a28457068e284210dc347014502de002878b12e630ac618802b12f630944bc8bf700822a2c8368adf0a0202dc1168a710ac2286492d821b08663cdc41684b108ae0a7c195422d8b0604c210dca190542107c40440b7800a160c09880b714e234d4025817a82ff028c729400f8f1a003c0bf8ac924e22b1a0bfc17f00aa25cc004800f1a1e084a10ac97b125225cc5f08e1f0b8a1b84275421392c22ad2101c02d15b5077e630854b0c4626e45d190912392014a0bfc00f0f160014592897118c2152c31189b918121c741f182470a320d5423b8940817300146878b24801f003c3c589710d3a00b456a400f80aa004400780b90d3a15543c589710406000e6b085d10f1625cc6158d6f0b9e2f843b2832b118e0e2c446887112f22fdc6188002817300140078055151641b4278878b0c721e04590866f0cda25cc0ef882d042600143c58973114e) (ReplayFast.packedGroup 6 0xa6c225863f07490aae37b87eb0d960bfc78280250e3a07543e883e3130d041608280570afe0414132c78d151e384c108c21112e504160828145868e08d2082c1b1003a160c31d8747028a01043c6897911b215fc10a8a9b151a2a4453992851f4a120c02f8104842b1e341a381f0828b00740a2800283e325cc0f5c0091565051617f86cb028a160c1b681eb03ba076c2de41eb8fd616cc4ee8428804b1bdc0f5401d83e200740128ac083f723344dc401d804a00743a382151c261a740fd4215804a384c012857f0f1a25cc547821180122a92012c0250006007468781a71605009601286150006007435e878d12e231843e7871d1c420cda012c025003a343c12f857f16f1009600e869d0e8e00940fdc0530f1900962bf802480a717144bd89290c2a1f3c8e482c51ebe014a012c003003a00946b981a781b625ac7a240259a1e0076012825f05ce009412f801d04ca2ab200ec025003a054410a401d803a009412f8211034d009600e81fb024a0b6412e816d0baa040c00186cb0ade00941008c57046907ee0fd8ac1003a07ec55e8e13042313e43c641fb83f60844132c7ad1605084600e81fb12061e343d684f901c507ee00e81fb0f1a08341088a9309f23aba108c78d12e2318418480cf021a087c748869f1f89083655484f916f107ee54b8e7f019e2ab200ec01d03e3000c08181f103f3097c17341f180ae02b616c82ff0d9609740b6856f0012248c68382350e3a1bdc3bb8523015a0d1a0a8c7ad01c5007600e825f0f1a01cc4b88c6102a22c0456981ed853215fa0a8c0730f5a1e344b88b15150a273c56c848300be1864379820880e7466c55887d32392318c553805f10d100c630a85c500e5007600e8a8f003a384c3c6897317c200740048265171a2ab45638b29068d007600186cb05fe00c47578a970f1a0074605403185fe000c3658031021a087c3c6897911b21f3c071871d0dee3e843bb84470a4608b415f849a8063000c01880930f5a0fac1b682ff0d96014409f827f05ea32d40fc81fb02a211ac2348e0d09ca058c1d441518d9627ac38a869281270fac1b686cb05f2379c1fa8f5901e20344349816308d61392018c2ff0d961e2c4b98009155a2acc00e83468007000c02b8003046a1eb4001816d015e040c01882050dc6084412a856f061234b41d889891306110c3108e8d040e0d1c2a58c091182147c2c68881228100c6001803102a20d1c311808902061f4c0f6809282a3000c0578103018607c4044816d042219ac12a830900120ec45af893f088626244c1848719a2081c49b88c10c421a042a6854f02a6115c258888302a2215a0f8c003015e030c0b686ef0dda08343d686230cd605b412a856f03e21f3c2e88c090e521452106c00302da02bc37686ef0cd600c431d8103002215542bf856f0612002449f848719a20ae4131820d12fe07b4012888f0fa60aac42e857d0d510ae600180af02da040c00880310afe15bc004893f19a219ac24388d50dda1bbc370863b0aaa0bfc0a9879509061c7435491170a460aac012867f09350aae0b681030ade0ec4184825509fe2ed40bb888f0c42217489982b90a9a153c0f783e7070507c6081816d04aa15bc1558309004a26244c18207118218842a88650806300c40018056812b1d946a78e49060900c600180af012a07c416c820500260974081816d0ade0a1c00489051c8a42343e78e8d048e127424a871d0d7600c476e4095800609740578011012a0b4e16982e785b215ba04ac5550186025416cc7ad04690b4e687825e800b0014173418b800a062a168c005085505960028164859f00141ee42c9800a3b82161c00521510b060028408857f00142f942bb800a1c62088c0050221016e002805a856f00146ae42b1800a3cd2152c0050a490a8600290fe853b001479c4289800a103a140c005253909ee002893c84e300141a4426d800a1ab2099c005026509a60028c5a84c300145ca425b800a458212cc0051bb9093e0029210849300147154243800a45ea120c005219108f600291c684730014862421f800a43aa10cc00520750856002910a841f001423041f1800a0b4a0f4c0052239078e0029120835300148a141a3800a431a0cdc00513b50626002827082eb00140f44173800a078a0b6c00502d904d60028a70821b001458d4107800a183a06ac00507bd0256002866b020605b412a856f061200241d8893f090e33447228495011e127441e8887006202543dc8375088626244c19007118218848998173236d02561d883090dde015472485db1306191c61a862102e61dba018c00502da040c2b783b104aa00c402a87b906ea110c4c480d5041e24dc22840558dde0432018c3b10612176c06f86468007000c018800f161601263c5897118c20a6456a403180062a6400280551625007630a821480070014001800f0022155400e90c90c9e1e2c4b9897118562f84428803116362c5c0cd87651c921b8c04a90e72392068c024877f026900c60028003001e007400885550c9e42a4002878b12f22d5c3358973185621445f090c91f0a1d94724853f0062017c09a401d803a041c0ba818883371bb42ec8d6082eb1e2c4b9866b18562f8406e800f10a225e45ab80111f0a121c0ba8e490a7e187c0d087d3035225ec49487470c92380426841758aaa05d20c4c01d020e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5828a6d198e033c0188cb280d3002c0198069001602b43009110815b002c034825f015a2a5c4e18f2b16022c1453f87cf0f162e9c316897312f218ac4348be11b2a2fdc5ab8ebb046e1a847c18c6d0d56125c4178157011902b606880ac81cb002c10c90e50949034600580c70e9e032e873928c818f002c872928c815b002c03482910e9e3752034c00b222202b4034800b04a21e2400a87ad221102b6128822d021a002c83e8e7f0f120a7415082c9070a25e2034c1190f1225cc0048069156100ce10f82c8802b446c4bc8b570f9e439c0d690e5232a079c220400b8016015c1e4800b815a00cc00580cb073a005405ecbff0b3e040a00ac00b006602b406587eb06ae00540ee8011217a16440638041029a047c07d8737003201ec29c82fd0de219a46d28ea4815b002c056838700ad02b605682d3006502b600580331a1e180454b8eaf073a0d7c12f8a8d0f120256303857e806700cc044c0c302a608d4081816d012a00240444095920a0a641a340338066002c1ab809503920f2405e8033012a02b452c8a9b1532476c3c4897911b22d5c668848701a2188c60540d18c76002c3a38a910906017c0918e00812b0f2408c80ad1d5e2a6c4d580330c76002c3a38095073a03440f08a930f12044c7d2897312f225c45d68be1114e23645ab8c611e1e15fc8488a8d250a12741c880e51522120c22a834310020c1440e80bf04ae0ecc18890cd074103960569291153503463f581191522019430886230b06419a056c0ad006502f610a8376815b002c30083c9012a32441ae826b059d02563f582ff177e0bcc0ee89dd017a14e436580110b22144c3348da5222d00ce00580d102060974009803301c20d641318057015a040c005805706b2098c061825502da004405780e50906341c631872b01ea2f8400480950ade12742bf81c3024d03d6482893f0b1631643e9810904620f8c49640e5815e155412a816d05ce19ac1848009076246c449187d318c6147c1e388c51312079449b88931182153c26482070d0e0cbc06f80548067034402b80f501a2004c081800b02a607e40618235023209740b68033024a175413387ad18323e9419080e50ade0f9c1f284d31ab503d608c80d100260974061810304aa05b4057815309062fb4683872b01ea09740b6800b06c6094412f856f0afe049c2c98c0881eb226c44e8481012a262462681970b15034600583570e8e0e1c06889ab152e2a6c30c80f5153204140e48a5905fe1b2c0288a9104fe120c3c4805f1c0208c43e9897912e2042c5ab8c610d5247244024105952e186408c8065152103d675789ab0f1225cc4bc897b18422d5c494813081e30834556409383e21e22019c0930d960bfc37b8fa107ea1a5423f846b1eb203c411084e50e860a340af873309be00ca068c00b06ba0344076c21f021a019411640d18f1225c44b98747001203445588ad7005a15fa068c78912e23184034857f0062027614c8ad280d3466c553806580be082202cc069006f0ed401b40338dee1ccc3bb402780621e22012c2cf192100765f090551c8a14fa00bc5c515c5002e10881050016005c02b800321de25c463089b9106238fa005c00b0006084400e80330fd6005401283f303aa027406586bd004e092c10b8f3f14020164032875f0d6500ce001801d042204141328164804b1af439b8b7f248e04ec00c848b0a363d3432f86670ee6064438a401581961fac0ee836f217a005404e83ee802b1af439b80190d6a491c29c824b09161dcc7ac871501da48a2005c0250006084435e801d0016051c00a83f7006609cc178834f1df211a40214033813a19d435e84e518a2091c0aa85ff039e0d540de8032802b00940018211003a002c0a382450d7a1eb433a81050e6e006435a90b5248e14e4125848b131e3be4273807b002a058c07a86e101a204241a283a90756059c0b682270f71059e3b390ee828f000c108801d0d7a19d4082814709ca31442ff871d0e6a1cdc0aa81cf0455051e0d3816480171af42c8800b07ea3cfc2b58f59060203c40e98146804b08440018105003a00940ea809d0fd619d435e80cb004e069c0b2824b24ea059c77c875f22621aca012c01d0fd6000c10886750d7a00941628e0d02ce1c542ff81db05be36fc00c876d24164702162c0030422007408286bd004a0592108c2c505b20842176cac50ca62aea174c825009608dc82386aa858b0414108878d12e231843d68b150c46195215cc3b3076a22a2155c5cb1fc61e346048fa512e606d45ef4211842215bc082810302a605b400489050532030a108c10504222a6c68d8a908423084414dc10d0ca608b2108c0cf03d72ac468d8aa6820b15fc0f58003020a007402b8265046907ae2bf8105003a07ac547800304ca2a720f5c105003a07ac709801d020a07ac108878c83d7000c13280e3179e000c0f582658d7a036c37b839508f104162bf8105028908563f586cb05fe0d340124105820a00741328003042a3abc0868e91045a04cc5bc82bf0f1e25cc4bc8971175a30c446c8c611d863d3c071915d1f3e18b45bc819b250a0aac24e8ea71e4a0c1210ac63b0e8e1e344b9897912e22eb45f088a711b22d5c630821513562a4c54d8a8d03c22a4478792851fc6120c7d29091103e0fec24e8413027a378c42d88f5076602fc29a8e530936) (ReplayFast.packedGroup 6 0xc7e083251f7100ee2a285cb1f722f1406b803a8023000414287eb06ca0d3437080a30e661de2007c78b12e630ac3358be101ba25c46b087b914620ed44a284530606155c2f5400b8b8a0932004c53d185621441a38de1161a2f846158b151606037400e4005958a26cc5618aa515821e244b9897917c22d5c31e801c80070c4c000c0030002015a001c3c90003018c00180050002002405e8f8f04c5002600080050016018c00781dd01a20a1c044857e80030014005806300060814081816d015e004407080bd04c625842b78153001234b474689051312423404983470c46152c21a8fbb109e0002049c00504690046008800b0006018c0078357000a04640ee8093050e0aa41f781cd18a638341258f5908ca12cc8fd4093800a002c1028063000609444b083630ade226c7468033a11a01a4240400f8126003c002825d00161f140194093800a05b40058205015e1b8c0c581448113001400585ac800702244dc80050006002c2bd40038112000c031800b000a07ec143408980c6000c2bf800b000a3e3c1434063800a0222019c2350f5a0a1a007c00504ba002c102874f0185001601980051d5e003c300878912e231840bf81b0801f002c00280d9035241f43c589711d1a02e47574005801e002c03189ab153e024c0028a930f1225cc5d68be11e5a039441a8fc10fea00fa002c005039216440ee83570082052c3c4810912e2318421a8c0a812700cc049801115260ffc59685b508ee383a049c0331f1e15540198961151a002c54f89ab15321e244b989790fea36b46158be11b2a06aa031c00f006618044b08093068e152c3c4897312e22e8c00480ca806b0f9c01a400f801e0364005806313562a7c52c8a73152200c63c6897b184a25e45fb897317c202b4025803102f61eec0be8181099d018e06f80d9001e002c0b8878d12e2018c5ac809480c731845368c090a96188c2008ba304e900c6746804b0062018c18280a881bf003c06c857f0f1a25ec61289a312e62f840058171052229d452d8aa71f063a340258063006202a418283b901be1eec0be84ce815325e45fb82d5093a0ad43e840638f1a25ec612862d0151003e00580f5001e26ac54f878b0fea07cc54e400f801e002c06c80f5000a0774031878d12e62f847c180fb05520eac7e0815881f7002c3c6897317c2113c0b889af0c46472407d406386de00140ee85910082052c3c581090ecd003e07a800503ba0364019800f00160a44311836f18a60fbc15481cd0212383412580631eb22bac2458c1681f7002c8539101027903d606c80e58afe002c1a38c8a81b300cc7c7800e81a31b040058961048e42d41ff8b2d06e6381c28e843f0e76006415d81a312b1033e787813c815b1bac17587b905462862018c6e90a56358426b8140800b002c0028e7f1d5e00c409a8cc712e23184019907d17d6087c8e4812f0352097c0ec857e8063001473f800b20fa08b43c4897b125225e46ca829d02322fac0bc821f1e6630645c5819f09a5009670f80ce800b00cc0188025152e001440a81c8800b00947c6800b153e2a5c4d5803106ae04645488d4d12ea1f4c2ec85db0382067c40c86eb0009009601880330c02258401280ad099a2ab2056c789006600c4300896106ba25cc072800901b100c6005878d12e625e44bd8c2117c23654494803113562a5c54f8f8d1b8247245488b8b034202b437587b9053e33fa018c00b0f1a25cc004897100622c145568e8d017315fc04acc610066002c2a582ae80630254019800b001e1e344b9800901a225ec61289a3125225e446c8d9517c200c407a857f017103d65368adb150e439402587d32392408c8108868812b1e344b9800912e231841b78095155a314c08484350afd02563c6811912e60024072809501b326bc06c40958f1a046404a40e58232002c16380e481b3466c1ea8aa681a3258485a8d09155902e65f58f8314b629d4553852f1d7602e430f8626819f20d457140b99f063924056cbeb093a415c1824033815a00cc0a840ad801600cc0d4803302a200cc5bc800b20fa043412880c7045900ce0198a9b015a1e244b98971001231847468ab1017215fa065cc61017100ce01980ad153a06341a340c78f12017c9428440806700cc0658601015a031c3c440cb815a1c7c625862d0c561e244b9897900122d5c3e88aa703ce21a2019c0cb0c461f3c05680cb00660e3c39287270a961e244b88c6102363022065c57f0065023638f87cf035a22d41f482cb23220232063cba704a21c7c3e781ad12f22d5c3d68ad921c60b2c2204033815a002c0198a9b151a1e2c7c88ba712f225c43e783e307ca2d5c630862b18da2a442418c8118261aac3398109000208c46db8352806702b4019863b018e1e2c4b9897917c230c40048d9516ae3e0c5d08e8d0e3e2e9c3e7862d10d2301c16586a70d561e0424181570389031e0678ab0815b002c54f8b1715b61e244b98971001231840f68ab480d318b47854033801600cc0059111001601a405681c904be031c3c6897312f225ec5f08d9517ee2d5c6128f832236268c0658f2b160229fc53287cf0c5631b4316882f10d2055c06840cb80161d3c06584fc81a3301c16584190119031e00580c7052102b6005806901b2094400580ad0f1a0344795801481a3002c067874f21ce4a3455840ad80d2)) (q (ReplayFast.packedGroup 6 0x944097c00301462c345748ad90e3604ba0abc00100c200ac06c83ab001e12a41b28149047e3c447ea8fef01ee0fcc5b6411fa3020002030c06100562b1a030c11f0e8e00ac007869d00c21e2c4b881570b9600b20abc11f0056003c03085bf047a05460008365050a0dac2cc859710d9047e08f802b0146394c1d5814980020ab4068411f801e029636280a481a300041b291031e220804069852c805705240158347001e1e2c4b98be123a6172c61589710d3a080c0aa87f501a2054453a40d18002003c015878b12e62f84615869d068e25c40a480d123a616fc2e5814b0406055408f87b90756091c7ea83671fa2039411781bb16da460c87b414b9376048a045caa71552022c5574149829200ac007878b12e62f841a3869d029604a20aacba50f85054600189af025a2aba0a4c001000600ac0a480a7001e1e2c4bd8c2512e62f844b883470d3a0d94178913f01fa268c1018213023e35843dc85d107560ce411482970fea0eea0a4c02b001e1e2c4b98be118560d1c34e8251029204c40a5c973175a31543fa81fc8293003c0a3c00103fe49dc62291810e7201e425b86df023a0a3447c80de805b00b4567402b801e1d1c1a3869d0055050600083651bda1cbc3f5803d050a18942ae86f1227e0a3403d80f709761b7a029c05315c5005e2e58016827b03fc7884131947a000c3db87b903062ad45538aa9155e3cb4097c4590941048e0918aa8825738ec4974129955228f441a41279842002c55687f51609048e3fa8aea823f1fd451e411b9c2a0002082c5c70b320582081c7eb03aa16641be402597c60092052c0a5000103ee021841081eb29946768a6081cb16ec00040df80020d9c11f40d98f162f8c89340d7800203f4656913e81a3474c2e28ac0815300041b488f9055a03f410e82b71d2602562bc84691eb1019685c8000801f019400782ec80cb118c007c00f0536003c0d8401d81520232007c09500ca007400780d10f1a25cc5d68c550fea2c5c1558aea81a300041b28ded130218d4062c46b0e0202e204ac001012a019400780c503b60f348588347000201d41b2913907c632847688552818b0004007801d00ca02540628981098e1e2c4b98971175a2f8462a834701972c745749139209a3dbc63e8514818b000431d85550876001c4c0878b098e11ac4b9897b17c230944d180b90dc21edc3dc83b3128902e6000927f0d32088c064409580ca1e344bd8c21184a02544dc8f2b0c0e3fcc0054065803a003c05c80c50196000406287eb06ca0a1403280cf800201dc03a81db079a05ba032c0010f1625cc5d680c5050a0d943f587151302033c276836b0c221f3c38e87730d1e0cf419c80d302563ee408c8ae700ca2b3a067c00113021c543c58973175a31544b88c61018a03cc33b92330cba131c3a3809b0b7e333c15c8d6081370004142836506d613cc25d851713ba167404d8043232d032e00780a180021fac1b282851bda1c544c0846b0bf648cc2bc84f301ee12cc34c89dd066a109421181d5014103163c6897312e230845d68c61181226e43e680c50a9648dc8c68bef00150316000878d137230243e6897b184a25cc48583651bda2604263846b052616fc66783ab07260ab42d589a30a0606d205ec00108d611a43478090800f00042c181db079a03fc0cc8579208a001a05cc001001e02543f58285015202dc38a89810b0e0dac30885970b321f3c4ee80190e3a0bdc17082dd05c902de00087eb06ca01dc0ed8595036e16cc4ee40a980020a141b28ded0b061c544c0846b246613cc3188578812b003c046878b068e2ba427c8b02812700041b28ee903ae1c544c0869308ce0522046c00106ca37b44c0846b0113166c149407f9f820eac7768f1080e712e41c6405f80020d9403a83cd237642c45a4400b8006002a00ec003001e1e2c4b98bad17c2017c5548fe3003a135401f8fc0803b1e2c02f8aa912e62f845d68f0f1fc608344bc8b571b2a26bc558801d156a2e9c0448305011900760008aa912e62f845d68f0f041a2ab44b88c61003a0a5c2e391c30c22178202fcab11f4a25e45ab88d917ee01cc0f580010c762ac42c18aa70b76120c02f8a5b01262ad438f8ba700fe1aaa049c00115621d1c07982e914e9024607b914881131c7c825401d800625cc5f089af07761ee433b87471151003e0078e13001e2b0c0078ac5001e19ac3c5897312f230ac5f08b5710a2037400e8aa500d214fc7b78abc803b0004007878b12e219ac4bc8b57090e33444b98c2b17c20374428897b184a229c044801d00d2127429f8881076a333c2df818102ee05f456085bb14ba04a408580910f06160442b83a503de3162048cc61114e19ac4878bc503ea192c1d186a50f9a1612044c00f1549019e5e2866b16ae121c188909120c24a1434580b6801f003c14d800f036101265bc8069021a4a146308ebd0cd6066c10f80e3068e152c71f8ecb178a1214062400f801e2c2c024800f068e2c32007c067001e186c4e5878b12e21fd4014400f8f1625cc615885100ce1e2c4b98be1185619ac06e897916ae00747c280910436003a033c491156226bc3a3866b0f1625cc4bc897112f630846158bad17c23e145ab8c61125203745598cd1090e019c0449101019e2aa2044c001007a296c0ec834680cf26bc556919b18323704033886880c7) (ReplayFast.packedGroup 6 0x161c2e38e6705fa025a0b3c5970cc1058e0f5878912e625e46158be116ae214402c4127813a049c00080f305fe00443f5878912e62f843dc83ab182a0f4a093c09d000203cc17f8011050a1fac093878912e62f843db87b90b7e0eac1b5816307a5035e4b98be10f720eac06b41638b2e2772093c00101e60bfc008863b0aaa46043c484c712e630ac5f088510f6e1ee44a283b305462ac49338aae81af1dec81a8422813b001c06b81270f1225c46308161013a2c020b0cc210c0e002c1af89a6824f000406b80f304a2049c5808aff155a270c33587890a96188c765897912e21f4c7d28bc506222d5c1f383e5030d049e00080d701e61e244b98c211856214400540d781ae001c093808d0f12058c056834702c20d7c5424163824e02343c48119068e2c0c0b0c619225a129209ec63d0a7d049e3c4800992e625e45ab800881af0004003835701e604f45808aff155a270c3c4897312f22f845ab863d00d214fc7b78ae301ae049a09ec00101e6001c1ab810f024e1e241a3897317c204aa093c0012302166c319410f80060944003811906c2226c44e88a30f1221944b9897b18562f84494885101ae08347229055038e30f42538481060a4a1431e8b0a81af000415683ab04361ee2056ca7f06be2992007c001007a0774748814301a609c2003c007001e384c00086230f2225c463088610fa5021e1f18a14810739fc75e819b043e169460c4045981206c2018c00107c641241b2855317ae092c08480d712da034c152400f8362001e00780830f1a25cc022814b0b96001c5648bad0a8a0694056402b82e64aaa007c007158e000402280070056021c3c58d6112e616fc5f085c30f720eac00780fd208a3cea007c007010e020c007802b021e1e2c564804512f630944d18030821f000436082231eae03fc78b40ad8fea2a92043c001010600ac00786e124a21e2c4bd8c25010e10ec4d18971008a1a7410180318fea00c2043c0830f1625ec4948045000e021c3da8ac915821854137408792e62f845948ac081070114015800f00c20592022c347158e001e02280070f1a25cc5f080ad0dc21edc0b180ad00021b840418007008a003c015836512ba3c243c585c712e62f843dc83ab1e22021c19c80cd00d61a341a3824904b2398c1c69183037e2f5a056c001008a00ac00792510f1625cc5f08083000e0d9403f8347015a1ee43db83ab0b7e3c4419c80d3040214b4043c00106ca0ce410e82250a0e05841a580870d1e12d48fd40ad808a001c5598b1d0f1625cc5f086eb211a273c5748f6f0a8601a4286407f800225cc5f08bad00fe052a041c045000e1e344b98be1005605d404186e10f6e08f402f8b7c81070114015800f000e1e34048897317c230841a380831c763582041c00102ea017c4c08079068e0d949288083160601ac8a783ab1e222d2473192870366460c5eb409192e62eb40a58b89024d020e08c834716062acc8a78e450f6a1864041405380062a9c53a80ad2251001e029802b000e00041b28ded16fa0592029c0010056014c048800f008a23443c7897b184a268c003810f15661fd458e410f8002024407d846b021e344c4e891ca821f00042358e671e2200042358e6708d203fc2b680f700f608741458339083a106c84e40fb800248cc34986991e86344c2bc857101ee25a41998335097603ea048c00106f616442244007800200ac087895d00020114015800f11a2043c3708d610f1625cc5f087b90756014c0038b7d0b0616ec4bd8c25134625e45fb863b0aaa024409e40318f1625ec61289a3156a2a9c53a803114b504f634b82bb0402131c4a283b3053e2a9c53a8a1914b5043e00080530b0600ac007804511a2001c93f810f000215e42ba868f16d5043e087923308d643d2087c0010b0603dc05e8c8f1f9625a41998335097203ee32d828280a7014c022878b01f60464082c1270c0e270a07dc97b184a01144d1812681231a3488140538002014c022802b0f1603ec4b98be10f720eac087800101b213bc23486910121014e000804500561e2c07d8d6112e62f843dc83ab0b7e014c082810f843a440a082c001017a0a4a07dc0010dc2014c07d821d246611ac87a914881f702f406cc00102ea017c4c0859b010215e407e813e80a700040ba805f24fd011606c800f0056018402280531ac2172c57440538002003c01580450d7a03641cb87470d3a1b84349844700a61fac07ac10f03aa00041b280fb07e61092029c78b002e405c02940458f16003c06c81051ac216fc0a8802b001e25cc5f0800111121ee41d586bd027a0d940498f110072372c30980f501a6080416d877d07c60112082c0d9001e00ac35e86e10d26454c082803980021af408d83650072000435e869322a60e5c04980fb1e2203341c6920b0c6e055e0de841081f7000435e86931cce329c23384170e6a03ec39b4093827a010435e82770125041635e869302361fac087859903aa04144b7807a827b000435e84c281b3000400780d90055036e00080d98cea399c35e811b027a01ea030c6bd02361cbc06d8f451f420b3408e848d0d6d00ae0158ac70056028c0308d610f16055c06c81638b96052a06cc0610056055c3c5897317c204ac06c8c2b01462eb46b085bf03060eac007815f014e03440b0c00106ca141c6f791ef0b2e0e3486e833a82bf))) (q (q (ReplayFast.packedGroup 6 0x3f541f98fef0a220044006800706ae01240a3823f16da07a48c1833b075607dc071404982d6000200ac251001a0124000805d002a42c47338061898e00343c4897312e201fc5d68be1068e31540658ab280bb000400a90b11cce0f341d58251001a11ac05c86e103ee01260868b79045a031c83e4015801a124400a802384861e244b9897912e230ac63088510a86008c0868ebd0cd60122011c78912f22d5c4b98be1175a25c47878c2b10a22f8463e8069026e2c5c09e8b0e802b00343c4897916ae0054006801109221e244b98c2b10a22f842aa863b0502008c8848de103d22c342b9912713720452011c97118c20d1c14c87f503bd005608682b1057e0982008c0010022001c1ab85111faa3fbc1f183f3021200543c4897118c2189409f8b6d181201741a38cc4802b0004001800d002249dc27a8fd507c60944003811906c2228c3e9919b21ca4234034808e80230004008800d02ea094401190b100be399c09f80610f120054158910901220d1a030c46b039602e2011c00300020044006805104a209040608789081a25cc6108c2b10a2005409f86190562123c27c85bf048602048c040118002003408c8251002242c405583ab0f1203b44b9801517c23cac5d490308023003408c82410f1203b4303810e801f1cd429b8776801b001c0078357002241fc011924f0136384c08c800d08c5008e0008011000e003c1ab907f249e008c35e811b1b96010401587150c261a4407c814d1c5e09da011c001000e003c1ab801120fe384c92780a901fa0ab447c896d03c60adc011846f052500c627c8788801f0004008800706ae00c43f5828500c2003c35e811b019e01ec38a87030ee60dac39a81570e6d003e0308011000e00c4687800f017e05c43c4897312e22eb45f08c5501260034045835f0c7a00ec53d409381ce0542007c00100c2004400383570062343c14287eb0232141c0ee80970e6a00347488623001e24147e2843508ee04243598d110d7648a407c80ef01c630a425f86f10201003e0008e9104da001c1ab80970a96141c39a809f1a1e01041428bad001e158c69280d30b7e0dac90b8d11227d020e3c487d30aee25c2006c0110d3a1d1c3c4897312e22eb462a800d005901860008011000e0d5c0188d0f014200f46f6878912e62f8401c80599852050201cc0bf0222386406840318022001c1ab803100b201840b2800101261af408d80390e2a1c1c30983cd0ce232bc78882db019a0fcc0df921307190166018805916f23a443c48971010608b202cc0310022343c0038059015a1e244b9816117c20d1c0954059806200443a3800706ae04643c4897318422eb45f08c5501ae01643e980011a1e010413b81d70a0e1cd46f780e521f6210421880e7868e156a072c00103ae37bc283913f0002184407790dd091612f47e4810708610166000800706ae141c1f1855317ae092c02c8f5881af00340058ae280b3122c5f084f5097a111423a8347098e2acc0da856880630004008800706ae37b40188675130100c6008800700b2087c01887d280b3343c06b80590159035e0008d0f06ae37b42838def01fa0ab447c913f07562e6c3c4824b21f625cc1a88be1217604443dc40bf9d4e0d7c09a40598f120584014c347223e2a12008c011000e00a402c924f0136384c0038ac50f1225c47d28c6112f22d5c46c8973114e2f845d683e1249e046431d8747154a2af453b928500d2044c2a18f0f011e0fec24e888710b62aec241834308aa200440e80bf060a095c18883b30d521ee42f383a48137000415688f9056e039202cc0111c2600040088ac51316118c3c4897312f230ac5f08b5710a22a9402c8ac28053004470980110052026c054c789158213e455e409b800e493c054809a812b02540a1409b8002001c033d24f055a23e415b81e301fa0d5c4b6802313a900a600880291c2501260338eca80530004008898b000900460008003000e0d5c008819b021a2de4014813506be3a9c0798ebd0cd608b4024809b1d2209b409982bf01ae0a64311890516963bcc0758c2b0b920c3c47540d780020bfc3f5834d050a02dc071809d8e6630a43bc409b80020bfc3f5834d050a460407187330df61de2024c0010022001c014813506be3a9c0868e7f0f1225cc4b880f312162fb4024402980020044086800706ae2de411680290fd600f40ee8285012e3a4485e8133057e0a6431189051212038c6158bad11b22d5c7618de3013a3a9c06b81b9019e260403c81271f4248cc04d828d02d21d8c07341278002111c233856301a648a47978f5881370004919809a81af08b4086825b04a609a204ec001000608b4086819b04a203cc75e826d0cd603ac47540298022046407640118022049c3a380070f1225c463080290a96016c1af8dfa8053035c09380070f1225c4008809d0e8e02840b881630051035e000809d00221d1c08c803d00b71e244b98971175a318462a8113032900460008127013a001c1ab8285016e1e244b98c2b17c2016c0b780110e2a260488b85870e3a2f9c1b5401180020a143f580990022035a02dc00706ae025c0508171014221442aa8357012e18ec1a3805b1bc224bc08a87b882e32a041af8a6682df000404b80b70fd60bdc17e81670b8e01ec1be8103082a006425a92a50719025e00082850fd6077485e81670cca) (ReplayFast.packedGroup 6 0x4064000407197d20002034cdcf0001019e6f6800080c73484000406197ae000202ec3650001016e07f800080ab0cec0004053877e0002028c3cb000101261128000808b0874000403b8446000201bc379000100ae1b38000803f0da40004007806e00140038011008a00ac00086bd06d217b46e58707003e0c02015c001000e011435e8e15000a00ec008802b0e0e17b2022c00d000e00040028747023217b4383805b055a0eac203845e807700041bf8064806f004470940078022384c0038747001a002400080fd11f20ab41598f468013004408c827b0011001e002800d004a16dc00340258002001415683ab0f5a028c0fb401f87ee48aa004cabd0a8a0022008c001003e001439e8e9100220dec1df833b01a64904006840b05a1007e0008005077e0044920840b0002009400283bf0022490400f4025800200441bd80051a6e0efc19d85a101de119c39e81190e8e1c1c6c7805b001900460008025000a102c008403182aa274a008c011004a001400fc17500020dec1df83eb17d20aa421181d1010a0ea400f857f0676008407740258002001439e8903004a08b41bd83bf071e1e244b98c2b175a15fc13880d306820804038825a80532eb45f08062804b000400880050e7a240c128878912e630ac5d68be1004624bc89385df025d008e3d6800480230004002873d071e008c008840b0266087c10787d312e2318408b401180020014011873d0232102c00840238002001439e837b077e0e7c0118ebd045a1e244b98bad05820032011c001000a0efc08c873d06f60e7c008c78912e630845d68747001a035c5c489ba801b15fc00240099aca00bc0894007804a1e22002c00d0012384c0028ac9157a001c2a1878907c225cc4b88be118c20572003c00915490016000800700120014927835701fa23e415682b3056e03540c780111e5e010404a40118002001c0048067000b0004004800706ae001401180111fa642c40f181931cc611b442f8ac6804700040038009000a0d5c00882231fa642c411c8c8f01fe014407b827901a900460008009000a003414482471faa3f441fc82e303762db460040058002002400282471faa3f441fc82e30d7644c40088e1300020034003835724f61e244b98be100122b1c8e9827b068d004600088f9055a0adc856400580020024002801104463f4c11c80d30d32111c55e8543123d004601180058002046400480ab02d600140764009801a001c0088009006200ec01b8789017e25cc5d68c550fea00a201cca7b06be298201bc00714b60d7c53a4031800200dc0048011001a001c1ab803900ee00c45bc8e91008a141c6f7805503ba0124107805312e2188c63087d3010e3d4a02ac3570a0e13d434e907d1d22046473f820f12e225ec10f8c61125206748e480690911011600680310592188c0d84031806e00e403b8009002200340038357008a141c6f7803103ba0124029807f0f11014e2c38597096a0e32024d0dd147248a2018c00706ae011428384f5023200240068031001a00243c48973020a03c45d68be118aa0122022c0370072002403040398002260403a834a80632bac0188b04806f00040048011001a001c1ab8037017e05c402280390c4a14f401d815b0f1225cc5d68c5517c213d4024c053030900ee536835f150d00e6006878912e62f845d689710252052c41a863d17121b8c01d8112806f00e400383570a0e13d434e8119001a002401b819b16f23af4748907d041e25c463080e3211a01a41a386230106122201bc039000e0d5c28384f502320034004878912e62eb45f08c55009204a4091803702250126004878912e62eb462a8be10072001c1ab850709ea0614024853d00a701a409b4049801a32ca01bc037211a00d409b849d15ca015400a40398012008e0068023092100260008011001a001c1ab8009017e37b401c898108d601242fd878912e625e45f08d9500a601740b28b7d01f5017600086251bda2604235857901ee12e4767848b13ba10441ed80b3242e0e32029c00d08d6131c06480c5156644e484a8b1d07ce0f94826824f03ee13ec1da91aa8093000401c800706ae00440048ded130211ac05f80ad0f12058404440398022001c00480bf001a05c4022869d0f1225cc4bc897118562f845fb8039068e080c3718dad02aa07dc2e885cf0fea014c52d4045817e47741af82d680130004008800d000e0d5c07e80410066002419e8f2f044a0124161810d06960114283846b02ca38bc026c09f0e720af2024c001000e0d5c008800d008200cc00480fd067a089479781190f120414022c00101b211ac1a54033800207746b1400980020034008800706ae029c07e8009058600cc086400980020034008800706ae029c07e800900670004178913e801304640068789020a002200ac63d0f6e00dc2e783048023000400a8fd507c601140008033000e0d5c00a800d002214443c48973185625c411f8fd507e63fbc5b680b5175a31541288be10262042402487f5068e24bc8938ae90bbe057a024cc5518c22b6c5878aeb220e18f438d8bc51ede13dc48b40338002000c008801524ee13d47ea83e3048e1444128800d000e04641b0889b1146206c026804900662de2024c00d0f1225cc5f08c2b026200ce3c4897911b21f4438e86bb08ee00cc56d8b0f1f122baa008c001002a)) (q (ReplayFast.packedGroup 6 0x12ec04140158026027c00a80d5010e020c08e80d10dbe12fc0604007801a003c00280070d6600d423b81371c5238fa008c00d001601740098009006600443128095017a03ea00dc00b000605d402b800b00060014007815304ba004c02f83470b8a185400d81250a8a0e6c0368925075623ec5aa80d08037004c06a807916fa0024062846b000200544ee809101d6138c0804015801a01e402640138f5a000c02b800f068e3a34604800f00060014003856f015e1b8c1f1851f00c2082c00a4009868e0024006c003001e16c4006401180ba019c062400f8016000c102400b8006015c00987eb001e004435e800b00ba039405a80cf0e2a03d2009c003000e0014005812504ba175400780110d7a1d1c009854313fa039c482892311f647248488fc51a3a006c249827c80230014001800b001e0dc4092800d0b961a743a38d2503be23da005c00300ae003c06d80030016015c00780111a1e00a2005c00300ae00740058011001e01740338625011602fc00f805902c9007e072800f0b06007c1f889dd02ce1cd424584bd0a41007e02e8061019202cc5b681bd00e5002e001805700060014003801d04c609742b7801101c202bc007869d0e8e01743128013011602fc0a9842d0096005c1a385c50a96077c005807d116e260c4908873189a18f43228e77060a0484085888b0db641c200ec0a5001d00460018057000600f412e800f019602e46878051204a307c075400f800608d43d6800300ae000c0078623002204942a2856f018600740a9848318ce08c43eb83e301d5007600280030c46172c2a287290e56054c2f78483120a2424023890b16ae112c26e8de3029d004600180570006004400780c30142000c00280070c46152c0a9825d003e330a007c00300ae000c11a8003003a030c0078007000a000c092825d002617542fb80e6803b0074008c00300ae000c061800d0022000c0028623024a172c0578b4b02a50046008800d0a96188c0108003018602bc3f5866b00ba03940338153013236cc38e804f04690086008800305fe00dc3f580e5069a019c04e82348023005c3d68010803f31340054011800600340618003002215ba00bc003046900460018005000e097430a85c5015e19ac2a5800b1f4a31344608e3d00de0c3c24284c90a3e3062007c05d012e039405b87eb01d2040c0b7809c801b000c0a2400780060952002c16d0007003c001800700220d5c00f80050bf200bc9274005803e00441ab8003000e0014927800d00420624563800301e20eac0538007011e04ec09c8017192500860018357000e0194927400586ae001c035800500a6018c02a80711cc6460c077401f80220d5c0018007000a007c00680250bf2493c0118020804b003400f80230c69007e0088003000e00141c78025249e0284056802701190046016800d0046001c3c5897b184a268c015801f0f1625cc5f08007000a0e3c58e8a6b15d2084c7e08011106900be0028053000e017403880d100d602c4629402b800600bc002800d004600c4010cf8f00a601741f5807101a203340158c5307b601147ae9183051e10841d481af004100c600286bd0cea046c038807a8023004403f402f805e008c00291090be100be011801f158d00ae03c804900d1009601d86cb01e61a6c38a805b0111007e002801f0e8e15fc003878b12f630944d1897317c22eb4002838f0b9615147e081131ac23ef480084d900fd007e001802315d200740508b03000e1e2c4bd8c251346308400540118a8a1732001c003001f008c0714009803e3022001c011001e001c012878912e630ac018800d001200e4572800315d50046008800f0f1225cc5f08007000a021404080df07ee2db48c18023224e0eac0494025804a00ac016c023158d00ae00380050053014c02e80cd07d6314c5cd8438804b008c0518011000e001401580850102037c1fb8b6d017e271402a401f87c60202007c023158e0044007878912e21d1c34e80050afe0024016400f800a014c00880230292001402980070d8a035c08f80a905fe02ac00780ed01761fac2b284e8802300340118de1014600141c7878903ee25cc6158be110a224bc2e785d1002100263c4897317c2172c00487b68023026c06e8b0c801315142e58005071e1e246498d6512e60a9c01784d90051001e00f8007001a083c31189710fa6318414a4007800a001c004800d09aa0562001c00314f5002600380090dd200340088005071e09ec55e8c931f2e00fa004c00d0012001e00380d90049001e03b800d002e001c00f8789192625cc4bd83ab175a24a402a8c091372034c3e68fb9080501de00280cb075601dc012846b080e0242001c00302590006919800081e7221400040e981d20002078d0b1000103be299800081db08ec00040eb8aa60002073c003091d0396142800081b310ec000403d807a000206bc233000103564c0800081a33c44000403f800600fa066d1030001032e1568000819306dc00040c788220002062cf570001030690d8000817f03dc00040b991f2000205ac397000102ae0ff800081530f0400040a79fa6000204dc003077502567408000812743dc000409185260002047c85f0001022e89f8000811329340004087a20a0002042cfd10001020e733800081033f54000406b80d6000203fc0030f7d01de6b4800080eb) (ReplayFast.packedGroup 2 0x2e1eb40018057001e002400d804100223a341a39297000a000c00683470c4604942e5805d0ade004c0038095001600042f28d1080170034005805d00260254004801513ba141c06380eb07b601d400c80491eba075402181010842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h52 h53 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3962,Z845,Z845⟩,Z1617,Z2369⟩,⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,Z1752,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z468,Z3715,Z468,Z468⟩,⟨Z1210,Z4141,Z1210,Z1210⟩,(R u7 Z1973 7),Z2785⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u43 Z2185 43),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3982,Z884,Z884⟩,Z1634,(R u43 Z2393 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3585,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1823 u44 44) u52 52),Z2607⟩,⟨⟨Z533,Z3758,Z533,Z533⟩,⟨Z1281,(R Z4160 u53 53),Z1281,Z1281⟩,Z2005,Z2812⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),Z2280,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4002,Z928,Z928⟩,(R u65 Z1673 65),Z2450⟩,⟨⟨(R u1 Z382 1),Z3627,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),(R Z4094 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,Z2677⟩,⟨⟨Z572,Z3787,Z572,Z572⟩,(R Z1321 u122 122),(R Z2063 u100 100),(R Z2856 u127 127)⟩,⟨⟨Z739,Z3922,Z739,Z739⟩,Z1509,Z2330,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3470,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u52 52),Z4021,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1717,Z2483⟩,⟨⟨Z434,Z3663,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4114,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,(R (R Z1396 u27 27) u32 32),(R (R Z2140 u44 44) u58 58),Z2891⟩,⟨⟨Z787,Z3940,Z787,Z787⟩,Z1532,Z2351,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3968,Z856,Z856⟩,Z1621,Z2377⟩,⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4045,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1769,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4145,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2792⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3988,Z894,Z894⟩,Z1638,(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1857,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3762,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1291 u58 58),Z2022,(R u63 Z2823 63)⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1475 u89 89),(R Z2299 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨(R u91 Z935 91),(R Z4006 u53 53),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1694,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z391,Z3639,Z391,Z391⟩,⟨(R u7 Z1126 7),(R Z4098 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1909 6),Z2684⟩,⟨⟨Z577,Z3813,Z577,Z577⟩,(R u91 Z1365 91),(R u57 Z2074 57),Z2862⟩,⟨⟨(R Z763 u32 32),Z3926,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1513,Z2334,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3491,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z977 u52 52),Z4026,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1727,Z2487⟩,⟨⟨Z443,Z3675,Z443,Z443⟩,⟨Z1170,(R Z4118 u53 53),Z1170,Z1170⟩,(R u70 Z1946 70),Z2767⟩,⟨⟨Z619,Z3839,Z619,Z619⟩,(R u91 Z1404 91),Z2154,Z2898⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1555 u27 27) u32 32),Z2356,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3972,Z866,Z866⟩,Z1625,Z2382⟩,⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),(R Z4051 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1797 u100 100) u107 107),Z2586⟩,⟨⟨(R u91 Z503 91),Z3735,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2797⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1429,Z2262,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,(R Z3992 u100 100),Z898,Z898⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3603,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1877 u5 5) u53 53),Z2630⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,(R Z1295 u58 58),Z2033,Z2835⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R u125 Z2305 125),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3437,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z951,Z4010,Z951,Z951⟩,Z1699,Z2472⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3651,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1139 71),(R Z4104 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),(R Z2694 u100 100)⟩,⟨⟨Z583,Z3820,Z583,Z583⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2081 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z771,(R Z3930 u53 53),Z771,Z771⟩,Z1522,Z2339,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3505,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z4030,Z986,Z986⟩,(R Z1743 u100 100),(R u57 Z2502 57)⟩,⟨⟨Z451,Z3690,Z451,Z451⟩,⟨(R Z1189 u32 32),Z4132,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1951 70),(R Z2775 u53 53)⟩,⟨⟨(R u6 Z635 6),Z3858,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1408 91),(R (R Z2164 u105 105) u122 122),Z2904⟩,⟨⟨(R u1 Z806 1),Z3951,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1565 91),Z2360,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3976,Z876,Z876⟩,Z1629,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨(R u71 Z310 71),Z3570,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z527,Z3743,Z527,Z527⟩,⟨Z1274,Z4155,Z1274,Z1274⟩,(R u71 Z2000 71),Z2803⟩,⟨⟨Z682,Z3898,Z682,Z682⟩,Z1440,(R (R Z2271 u100 100) u107 107),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3998,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1656 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u1 Z373 1),Z3610,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1883,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,(R (R Z1317 u89 89) u122 122),Z2045,Z2844⟩,⟨⟨(R u71 Z726 71),(R Z3916 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R u125 Z2318 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3445,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z4016,Z962,Z962⟩,Z1707,Z2477⟩,⟨⟨Z427,Z3656,Z427,Z427⟩,⟨(R u71 Z1148 71),(R (R Z4108 u53 53) u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),(R Z2699 u100 100)⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,Z1389,Z2124,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z778,Z3934,Z778,Z778⟩,Z1528,Z2343,Z3301⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,(R Z4036 u100 100),Z998,Z998⟩,Z1747,Z2547⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1200,Z4136,Z1200,Z1200⟩,(R u7 Z1965 7),Z2781⟩,⟨⟨(R u6 Z644 6),Z3862,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,(R (R Z2168 u105 105) u122 122),Z2909⟩,⟨⟨(R u65 Z821 65),(R Z3955 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1584 u127 127),Z2365,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3963,Z847,Z847⟩,Z1618,Z2371⟩,⟨⟨(R u7 Z292 7),Z3521,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,(R u43 Z1754 43),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨Z1212,(R Z4142 u53 53),Z1212,Z1212⟩,(R u7 Z1974 7),Z2786⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u43 Z2188 43),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3983,Z886,Z886⟩,Z1635,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z315,Z3586,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨Z535,Z3759,Z535,Z535⟩,⟨Z1283,Z4162,Z1283,Z1283⟩,Z2011,Z2813⟩,⟨⟨(R u7 Z697 7),Z3903,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),Z2283,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),Z4003,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1679 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),(R Z4095 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),Z2678⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,(R u91 Z1353 91),(R u57 (R u43 Z2067 43) 57),(R Z2857 u127 127)⟩,⟨⟨Z746,Z3923,Z746,Z746⟩,Z1510,Z2331,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3472,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z974 u52 52),Z4023,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1718,Z2484⟩,⟨⟨Z437,Z3665,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4115,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),Z2764⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,(R (R Z1400 u27 27) u32 32),(R (R Z2141 u44 44) u58 58),Z2892⟩,⟨⟨Z789,Z3942,Z789,Z789⟩,Z1534,Z2352,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,(R Z3969 u53 53),Z858,Z858⟩,Z1622,Z2379⟩,⟨⟨(R u7 Z296 7),Z3546,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z4046,Z1037,Z1037⟩,Z1784,Z2579⟩,⟨⟨(R u43 Z478 43),Z3722,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,Z2793⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,(R Z3989 u32 32),Z895,Z895⟩,Z1639,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3595,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1863,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3763,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1292 u58 58),Z2023,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z704 7),Z3907,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R Z2300 u61 61),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨Z161,Z3433,Z161,Z161⟩,⟨(R u91 Z939 91),Z4007,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1695,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z4099 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,(R u91 (R Z1369 u89 89) 91),(R u57 (R u43 Z2076 43) 57),Z2863⟩,⟨⟨Z766,Z3927,Z766,Z766⟩,Z1518,Z2335,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3495,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,(R Z4027 u53 53),Z979,Z979⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨Z446,Z3680,Z446,Z446⟩,⟨Z1176,Z4119,Z1176,Z1176⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1405 91),Z2156,Z2900⟩,⟨⟨(R u1 Z800 1),Z3946,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1561 91),Z2357,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3973,Z868,Z868⟩,Z1626,(R u43 Z2383 43)⟩,⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4052,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u91 Z506 91),Z3737,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,(R u71 Z1994 71),Z2800⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,Z2265,Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3390,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,Z3993,Z899,Z899⟩,(R u1 Z1649 1),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3606,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4085 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z555,Z3775,Z555,Z555⟩,Z1309,Z2034,Z2836⟩,⟨⟨(R u71 Z720 71),(R Z3913 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u125 Z2310 125),Z3158⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3439,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z953,Z4011,Z953,Z953⟩,Z1701,Z2473⟩,⟨⟨Z421,Z3652,Z421,Z421⟩,⟨(R u71 Z1142 71),(R Z4105 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),(R Z2696 u100 100)⟩,⟨⟨Z586,Z3823,Z586,Z586⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2083 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z772,Z3931,Z772,Z772⟩,Z1523,Z2340,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3508,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z4032,Z988,Z988⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨Z453,Z3694,Z453,Z453⟩,⟨Z1194,Z4133,Z1194,Z1194⟩,Z1952,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),(R Z2165 u105 105),Z2906⟩,⟨⟨(R u1 Z808 1),Z3952,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u91 Z1566 91),Z2361,(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3979,Z878,Z878⟩,Z1630,(R u43 Z2389 43)⟩,⟨⟨(R u71 Z311 71),Z3581,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4057,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3746,Z528,Z528⟩,⟨Z1275,Z4156,Z1275,Z1275⟩,(R u71 Z2002 71),Z2804⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1442,(R (R Z2273 u100 100) u107 107),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z922 u27 27),Z3999,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u1 Z1659 1),Z2435⟩,⟨⟨(R u1 Z376 1),Z3611,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,(R (R Z4090 u32 32) u100 100),Z1110,Z1110⟩,Z1884,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z562,Z3782,Z562,Z562⟩,(R (R Z1318 u89 89) u122 122),Z2051,Z2845⟩,⟨⟨(R u71 Z729 71),Z3917,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u32 32),(R u125 Z2322 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3446,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z963,Z4018,Z963,Z963⟩,Z1710,Z2478⟩,⟨⟨Z428,Z3658,Z428,Z428⟩,⟨(R u71 Z1150 71),(R Z4109 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),(R u125 Z2728 125)⟩,⟨⟨(R Z601 u5 5),Z3827,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,Z2126,Z2887⟩,⟨⟨Z781,Z3935,Z781,Z781⟩,Z1529,Z2345,Z3302⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3514,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4037,Z999,Z999⟩,(R u43 Z1748 43),Z2548⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨Z1202,Z4137,Z1202,Z1202⟩,(R u7 Z1967 7),Z2782⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R Z2169 u122 122),Z2910⟩,⟨⟨(R u65 Z824 65),Z3957,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1614,Z2366,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3965,Z849,Z849⟩,Z1619,Z2372⟩,⟨⟨(R u7 Z293 7),Z3522,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1009,(R Z4043 u53 53),Z1009,Z1009⟩,(R u43 Z1760 43),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z472,Z3718,Z472,Z472⟩,⟨Z1213,Z4143,Z1213,Z1213⟩,(R u7 Z1976 7),Z2790⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,Z1418,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3984,Z889,Z889⟩,Z1636,(R u43 Z2395 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4077 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z539,Z3760,Z539,Z539⟩,⟨Z1286,Z4163,Z1286,Z1286⟩,Z2016,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z700 7),Z3904,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),Z2289,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4004,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3633,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),(R Z4096 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2680⟩,⟨⟨Z575,Z3791,Z575,Z575⟩,(R u91 Z1354 91),(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨Z752,Z3924,Z752,Z752⟩,Z1511,Z2332,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3473,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z975 u52 52),Z4024,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1724,Z2485⟩,⟨⟨Z440,Z3666,Z440,Z440⟩,⟨Z1158,Z4116,Z1158,Z1158⟩,(R u70 Z1941 70),Z2765⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,(R u91 Z1402 91),(R Z2142 u58 58),Z2895⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,(R u63 Z1549 63),Z2353,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,(R Z3970 u53 53),Z860,Z860⟩,Z1623,Z2380⟩,⟨⟨(R u7 Z297 7),Z3550,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1794 u100 100) u107 107),Z2580⟩,⟨⟨(R u43 Z481 43),Z3724,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u57 Z1226 57),(R Z4148 u53 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2794⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1427,(R (R u43 Z2196 43) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,(R Z3990 u32 32),Z896,Z896⟩,Z1640,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3596,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1875 u5 5) u53 53),Z2626⟩,⟨⟨(R Z552 u44 44),Z3767,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1293 u58 58),Z2025,(R Z2829 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R Z2301 u61 61),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨Z162,Z3434,Z162,Z162⟩,⟨(R u91 Z942 91),Z4008,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1696,Z2467⟩,⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),(R Z4100 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 (R u43 Z2078 43) 57),Z2869⟩,⟨⟨Z768,Z3928,Z768,Z768⟩,Z1519,Z2336,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3500,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z4028,Z981,Z981⟩,(R Z1741 u100 100),(R u57 Z2496 57)⟩,⟨⟨Z448,Z3684,Z448,Z448⟩,⟨(R Z1184 u32 32),Z4120,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1949 70),Z2770⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1406 91),Z2158,Z2901⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1562,Z2358,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3974,Z873,Z873⟩,Z1627,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4054,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u91 Z512 91),Z3739,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1271,(R Z4153 u53 53),Z1271,Z1271⟩,(R u71 Z1997 71),Z2801⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,Z2268,Z3096⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3401,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3994,Z902,Z902⟩,(R u1 Z1650 1),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z368,Z3608,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4086,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z556,Z3776,Z556,Z556⟩,Z1312,Z2035,Z2838⟩,⟨⟨(R u71 Z721 71),(R Z3914 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R u125 Z2312 125),Z3178⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3441,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z4012,Z954,Z954⟩,Z1704,Z2474⟩,⟨⟨Z424,Z3653,Z424,Z424⟩,⟨(R u71 Z1144 71),(R Z4106 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),(R Z2697 u100 100)⟩,⟨⟨Z590,Z3824,Z590,Z590⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2117,(R Z2882 u52 52)⟩,⟨⟨Z775,Z3932,Z775,Z775⟩,Z1525,Z2341,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4034,Z990,Z990⟩,(R Z1745 u100 100),(R Z2511 u53 53)⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,Z1958,(R Z2777 u53 53)⟩,⟨⟨(R u6 Z641 6),Z3860,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1410 91),(R (R Z2166 u105 105) u122 122),Z2907⟩,⟨⟨(R u1 Z809 1),(R Z3953 u32 32),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1571 91),Z2362,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3980,Z880,Z880⟩,Z1631,(R u63 Z2390 63)⟩,⟨⟨(R u71 Z312 71),Z3582,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),(R Z4058 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨Z529,Z3749,Z529,Z529⟩,⟨Z1277,(R Z4158 u53 53),Z1277,Z1277⟩,(R u71 Z2003 71),Z2806⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1445,(R (R Z2274 u100 100) u107 107),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z924 u27 27),Z4000,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1661,Z2437⟩,⟨⟨(R u1 Z377 1),Z3613,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),(R Z4091 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1889,Z2674⟩,⟨⟨Z565,Z3784,Z565,Z565⟩,(R (R Z1319 u89 89) u122 122),(R Z2059 u100 100),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3918,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),(R Z2324 u105 105),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3456,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z965,(R Z4019 u32 32),Z965,Z965⟩,Z1715,Z2479⟩,⟨⟨Z431,Z3660,Z431,Z431⟩,⟨(R u71 Z1152 71),(R Z4110 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1926,(R u125 Z2735 125)⟩,⟨⟨(R Z602 u5 5),Z3828,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,Z2135,Z2888⟩,⟨⟨Z784,Z3936,Z784,Z784⟩,Z1530,Z2346,Z3303⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3515,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1749,Z2551⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨Z1204,Z4138,Z1204,Z1204⟩,(R u7 Z1968 7),Z2783⟩,⟨⟨(R u6 Z648 6),Z3864,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,(R u43 Z2181 43),Z2911⟩,⟨⟨(R u65 Z830 65),Z3958,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1615,Z2367,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,Z3967,Z854,Z854⟩,Z1620,Z2374⟩,⟨⟨(R u7 Z294 7),Z3524,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u43 Z1763 43),(R Z2566 u58 58)⟩,⟨⟨Z473,Z3719,Z473,Z473⟩,⟨Z1214,Z4144,Z1214,Z1214⟩,(R u7 Z1977 7),Z2791⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3052⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z892,Z3987,Z892,Z892⟩,Z1637,(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4078 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3761,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1290,Z4165,Z1290,Z1290⟩,Z2019,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z701 7),Z3905,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R Z2297 u61 61),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z933 91),(R Z4005 u53 53),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z386 1),Z3635,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),(R (R Z4097 u32 32) u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,Z2682⟩,⟨⟨Z576,Z3792,Z576,Z576⟩,(R u91 Z1356 91),(R u57 Z2072 57),Z2859⟩,⟨⟨(R Z760 u32 32),Z3925,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1512,Z2333,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3489,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z976 u52 52),Z4025,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1725,Z2486⟩,⟨⟨Z442,Z3670,Z442,Z442⟩,⟨Z1163,Z4117,Z1163,Z1163⟩,(R u70 Z1944 70),Z2766⟩,⟨⟨Z618,Z3837,Z618,Z618⟩,(R u91 Z1403 91),(R (R Z2143 u44 44) u58 58),Z2897⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1550 63),Z2354,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3971,Z863,Z863⟩,Z1624,Z2381⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),(R Z4050 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1796 u100 100) u107 107),Z2583⟩,⟨⟨(R Z495 u27 27),Z3733,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1234 57),Z4149,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),Z2796⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2261,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,(R Z3991 u100 100),Z897,Z897⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3602,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1876 u5 5) u53 53),Z2627⟩,⟨⟨(R Z553 u44 44),Z3769,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1294 u58 58),Z2028,Z2833⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R Z2302 u61 61),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z163,Z3436,Z163,Z163⟩,⟨Z947,Z4009,Z947,Z947⟩,Z1698,Z2468⟩,⟨⟨(R u65 Z405 65),Z3645,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),(R Z4102 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2691⟩,⟨⟨Z580,Z3818,Z580,Z580⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 (R u43 Z2080 43) 57),Z2875⟩,⟨⟨Z769,(R Z3929 u53 53),Z769,Z769⟩,Z1520,Z2337,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3501,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z4029,Z984,Z984⟩,(R Z1742 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z450,Z3689,Z450,Z450⟩,⟨(R Z1187 u32 32),Z4121,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,(R u91 Z1407 91),Z2161,Z2902⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2359,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3975,Z875,Z875⟩,Z1628,(R u43 Z2387 43)⟩,⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4055,Z1057,Z1057⟩,Z1806,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z522 u107 107),Z3742,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1272,Z4154,Z1272,Z1272⟩,(R u71 Z1999 71),Z2802⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1436,(R (R Z2270 u100 100) u107 107),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3410,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3997,Z905,Z905⟩,(R u1 Z1653 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u1 Z370 1),Z3609,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1881,(R Z2643 u113 113)⟩,⟨⟨Z557,Z3778,Z557,Z557⟩,(R Z1316 u89 89),Z2040,Z2839⟩,⟨⟨(R u71 Z723 71),(R Z3915 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R u125 Z2316 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3443,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z4015,Z959,Z959⟩,Z1705,Z2476⟩,⟨⟨Z425,Z3654,Z425,Z425⟩,⟨(R u71 Z1146 71),(R Z4107 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),(R Z2698 u100 100)⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,Z1375,Z2122,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z777,Z3933,Z777,Z777⟩,Z1526,Z2342,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,(R Z4035 u32 32),Z993,Z993⟩,Z1746,Z2541⟩,⟨⟨Z457,Z3707,Z457,Z457⟩,⟨Z1198,(R Z4135 u53 53),Z1198,Z1198⟩,(R u7 Z1962 7),Z2780⟩,⟨⟨(R u6 Z642 6),Z3861,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1411 91),(R (R Z2167 u105 105) u122 122),Z2908⟩,⟨⟨(R u1 Z811 1),(R Z3954 u32 32),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1572 91),Z2363,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3981,Z882,Z882⟩,Z1632,(R u63 Z2392 63)⟩,⟨⟨(R u71 Z313 71),Z3583,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1822 u52 52),Z2606⟩,⟨⟨Z532,Z3756,Z532,Z532⟩,⟨Z1280,(R Z4159 u53 53),Z1280,Z1280⟩,(R u71 Z2004 71),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),Z2276,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z926 91),Z4001,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨(R u1 Z379 1),Z3620,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),(R Z4093 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1890,Z2675⟩,⟨⟨Z566,Z3786,Z566,Z566⟩,(R (R Z1320 u89 89) u122 122),(R Z2060 u100 100),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,Z2329,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3469,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z972,(R Z4020 u100 100),Z972,Z972⟩,Z1716,Z2482⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,⟨(R u71 Z1153 71),(R Z4111 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),(R Z2749 u113 113)⟩,⟨⟨Z607,Z3829,Z607,Z607⟩,Z1395,(R (R Z2138 u44 44) u58 58),Z2889⟩,⟨⟨Z786,Z3939,Z786,Z786⟩,Z1531,Z2348,Z3304⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,(R u43 Z1751 43),Z2560⟩,⟨⟨Z466,Z3713,Z466,Z466⟩,⟨Z1207,Z4140,Z1207,Z1207⟩,(R u7 Z1971 7),Z2784⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u43 Z2183 43),(R u57 Z2926 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3961,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1616,Z2368,Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
