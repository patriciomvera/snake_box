import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175177901) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 3227973) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 68723570860085) (lf 125358553464916) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446259734)) (node (node (lf 385055) (lf 9445818464107210014928) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 3457393) (lf 26940786647049) (lf 26940786647049)) (lf 140750240579760) (lf 139103322218701)) (node (node (lf 6641530511650192507012) (lf 141304224751841) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 17046741118) (lf 11879702699) (lf 11879702699)) (lf 15638143175) (lf 141302345474257)) (node (node (lf 50031738707987) (lf 3440925) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 17046839422) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 128108608643271))) (node (node (node (lf 1089541) (lf 62129856897103) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 3375445) (lf 6644097059) (lf 6644097059)) (node (lf 12685058221) (lf 126458467762266) (lf 12685058221) (lf 12685058221)) (lf 136904298930391)) (node (node (lf 270353) (lf 17181909224) (lf 270353) (lf 270353)) (node (lf 792726454291169416) (lf 3441021) (lf 792726454291169416) (lf 792726454291169416)) (lf 14161584323) (lf 69825498701911)) (node (node (lf 84023517546404981246148614) (lf 3260675) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124826914660876304) (lf 14228185172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1486230763086635074) (lf 6913024035)) (node (node (lf 981886983952621714) (lf 3309863) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835849238) (lf 100066832859176) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16175079633) (lf 132506789404901))) (node (node (node (lf 1368199) (lf 17114718439) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3539291) (lf 125906229502117) (lf 125906229502117)) (node (lf 11732412989545260630046) (lf 131956831289446) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1794139)) (node (node (lf 82814444134824463330082835) (lf 140754468700348) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 1187845) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 140202833862871)) (node (node (lf 7896026205551422750854) (lf 3244301) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 16912539772) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (node (lf 1405154423310975000) (lf 119858847760436) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 14295916691) (lf 16712081641))) (node (node (node (lf 9887797121271134814212) (lf 13577312605488510992464) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811084653856798556166) (lf 3539301) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 999920078253867162)) (node (node (lf 29139004497941) (lf 140754603065534) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 14362386518) (lf 15906250925) (lf 15906250925)) (lf 14430036163) (lf 9371950412022486253726)) (node (node (lf 119307280507029) (lf 3227925) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638579221) (lf 14362484822) (lf 31339638579221) (lf 31339638579221)) (lf 5436465223) (lf 1044961022799544484)) (node (node (lf 10805829787) (lf 3309881) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559963) (lf 16644489270) (lf 105016045559963) (lf 105016045559963)) (lf 121510330671253) (lf 130857723052202)))) (node (node (node (node (lf 286727) (lf 16980484301) (lf 286727) (lf 286727)) (node (lf 123705863954585) (lf 3211591) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 138552693194836) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943)) (node (node (lf 1302673) (lf 9445818464106941382832) (lf 1302673) (lf 1302673)) (node (lf 89462576903014139050622984) (lf 3391859) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140750106263712) (lf 9298167940976811344076)) (node (node (lf 7822230220957885309060) (lf 17249050849) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 1187975) (lf 11745452199) (lf 11745452199)) (lf 15638143173) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3178785) (lf 102815008792731) (lf 102815008792731)) (node (lf 846776247694688404) (lf 102264782405656) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712209) (lf 1071984270166999238))) (node (node (node (lf 565253) (lf 69826438291535) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 3490133) (lf 29139809902627) (lf 29139809902627)) (node (lf 16980091037) (lf 139652607492186) (lf 16980091037) (lf 16980091037)) (lf 136903762043033)) (node (node (lf 1319057) (lf 140754200363224) (lf 1319057) (lf 1319057)) (node (lf 1044931881915941000) (lf 3359103) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15235342531) (lf 52232909938767)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 14630838362) (lf 132503030849705) (lf 132503030849705)) (lf 120410282221763) (lf 15369789635)) (node (node (lf 4093878299) (lf 3457321) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 119858042454056) (lf 105015642742935) (lf 105015642742935)) (lf 6107603027) (lf 136905372803303))) (node (node (node (lf 9740061023700435124228) (lf 17114718383) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026919682631049348) (lf 3408225) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819325111) (lf 16644964464) (lf 12819325111) (lf 12819325111)) (lf 1558297154224209946)) (node (node (lf 14161191059) (lf 69826438225983) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 10201636888) (lf 4094042157) (lf 4094042157)) (lf 14295867589) (lf 122610245099727)) (node (node (lf 31337759301653) (lf 3162383) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840787) (lf 10201735192) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 13134550210374361710628)) (node (node (lf 1302559) (lf 3424565) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 131953475846196) (lf 33539064487963) (lf 33539064487963)) (lf 14698569923) (lf 9150666052579048063144))) (node (node (node (lf 1286277) (lf 13577312604388730732592) (lf 1286277) (lf 1286277)) (node (lf 127005875314855) (lf 3457383) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 123709890978005)) (node (node (lf 83417800140907063963435012) (lf 140203706269886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 15033475168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503909063) (lf 193520556818464)) (node (node (lf 720660063086346376) (lf 3227927) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33538930286629) (lf 15033573472) (lf 33538930286629) (lf 33538930286629)) (lf 6375989323) (lf 61029942616163)) (node (node (lf 10671579287) (lf 3506491) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 117660227125306) (lf 105015911276715) (lf 105015911276715)) (lf 972894631594852500) (lf 68727060930661)))) (node (node (node (node (lf 548899) (lf 132507057823917) (lf 548899) (lf 548899)) (node (lf 15100813465) (lf 3195211) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 125358687682646) (lf 12685107373) (lf 12685107373)) (lf 972895731106496662)) (node (node (lf 1433735) (lf 679987) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678582280) (lf 3539315) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570601027) (lf 9298154428528259072156)) (node (node (lf 30238650343447) (lf 17248952545) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 11275395112) (lf 16040452263) (lf 16040452263)) (lf 1044953874766020804) (lf 9445746397716005126304)) (node (node (lf 120409073885339) (lf 3391779) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930775) (lf 123155503644696) (lf 34638441930775) (lf 34638441930775)) (lf 12396716465226540220432) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 17114734831) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 3424599) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 16644833376) (lf 1564735) (lf 1564735)) (lf 16711885013)) (node (node (lf 1543675923) (lf 25502392380) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 3473791) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 15301927012) (lf 16174686381) (lf 16174686381)) (lf 13893198019) (lf 1876069)) (node (node (lf 10478020867438799962132) (lf 3244331) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104465886920854) (lf 131952670539816) (lf 104465886920854) (lf 104465886920854)) (lf 5839151171) (lf 136904835915945))) (node (node (node (lf 368657) (lf 1974385) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3514795) (lf 56627600613411) (lf 56627600613411)) (node (lf 12819292335) (lf 17047683198) (lf 12819292335) (lf 12819292335)) (lf 122610379350219)) (node (node (lf 12013756563) (lf 1720444884026638398) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 12080685108) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 140202699612319)) (node (node (lf 84626873552489231146975240) (lf 3293455) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170899) (lf 12080783412) (lf 12148170899) (lf 12148170899)) (lf 14832771277) (lf 128108474425541)) (node (node (lf 6375612447) (lf 3359031) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 102266795671606) (lf 32439015923739) (lf 32439015923739)) (lf 186922681647172) (lf 15906660523))) (node (node (node (lf 1679517) (lf 141303419363561) (lf 1679517) (lf 1679517)) (node (lf 1035927981531652230) (lf 3342701) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12819243169) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 17249067261) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 15436128358) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 123710025212121)) (node (node (lf 972865490711134344) (lf 3424537) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11363464596172608782372) (lf 15436226662) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449862223) (lf 61029808365639)) (node (node (lf 14966579351) (lf 3162431) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844221098) (lf 126456320278586) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232641470535) (lf 68727060930605)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 3178833) (lf 3422855203) (lf 3422855203)) (node (lf 103916399665309) (lf 138552827412566) (lf 103916399665309) (lf 103916399665309)) (lf 14564384981)) (node (node (lf 1695919) (lf 1728691) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 3219847) (lf 128104447402149) (lf 128104447402149)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 12214919222) (lf 62125695688745) (lf 62125695688745)) (lf 1044953874766020744) (lf 6913040483)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 16644243480) (lf 34638307581975) (lf 34638307581975)) (lf 132506252353743) (lf 57731273498665))) (node (node (node (lf 319495) (lf 132507192058063) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 3359067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 131956697071716) (lf 69823216705583) (lf 69823216705583)) (lf 15101272217)) (node (node (lf 1812127763) (lf 141304224522429) (lf 1812127763) (lf 1812127763)) (node (lf 12550774955) (lf 1105925) (lf 12550774955) (lf 12550774955)) (lf 11953868503918561476612) (lf 123710025195727)) (node (node (lf 6715326495144419672198) (lf 3211529) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 16107233392) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 59930162520101)) (node (node (lf 14832345243) (lf 3522863) (lf 14832345243) (lf 14832345243)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (lf 102157552558725185994768402) (lf 132506789388457))) (node (node (node (lf 630789) (lf 62129856913489) (lf 630789) (lf 630789)) (node (lf 56628003266595) (lf 3391845) (lf 56628003266595) (lf 56628003266595)) (lf 17114325151) (lf 122610245066955)) (node (node (lf 29138736029715) (lf 141304358887615) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 10330428900450345598984) (lf 3490067) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 837769598330101906) (lf 12483436602) (lf 837769598330101906) (lf 837769598330101906)) (lf 15906611405) (lf 128108474179749)) (node (node (lf 4228112407) (lf 3506487) (lf 4228112407) (lf 4228112407)) (node (lf 11584825526706189451290) (lf 123157516910646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 186922681532436) (lf 16040681643))) (node (node (node (lf 385041) (lf 141303419347153) (lf 385041) (lf 385041)) (node (lf 31339370061863) (lf 3342703) (lf 31339370061863) (lf 31339370061863)) (lf 17248526513) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 141304358904033) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 2031749) (lf 4228243495) (lf 4228243495)) (lf 15637995717) (lf 141302345490641)) (node (node (lf 32437539397651) (lf 3162395) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608667668) (lf 2031761) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 13208364209916567371814)) (node (node (lf 53328528793629) (lf 3350935) (lf 53328528793629) (lf 53328528793629)) (node (lf 855786745484361882) (lf 139650460008506) (lf 855786745484361882) (lf 855786745484361882)) (lf 1540282755446358086) (lf 13429788193594314162220))))) (node (node (node (node (node (lf 286725) (lf 16980484325) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 3293509) (lf 10805829789) (lf 10805829789)) (node (lf 68723570860077) (lf 126458065109076) (lf 68723570860077) (lf 68723570860077)) (lf 12617996332616565440534)) (node (node (lf 647199) (lf 9445818464107210014896) (lf 647199) (lf 647199)) (node (lf 31338833158153) (lf 3482023) (lf 31338833158153) (lf 31338833158153)) (lf 140750240579744) (lf 139103322218653)) (node (node (lf 7822122132367603810436) (lf 17249050873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 139271) (lf 11879702695) (lf 11879702695)) (lf 14564253833) (lf 123709890896033)) (node (node (lf 10404224882845128286226) (lf 3522845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241173668) (lf 92369177608216) (lf 103366241173668) (lf 103366241173668)) (lf 16040714439) (lf 131407277777095))) (node (node (node (lf 73733) (lf 62129856897071) (lf 73733) (lf 73733)) (node (lf 6644129827) (lf 3391829) (lf 6644129827) (lf 6644129827)) (node (lf 12685058205) (lf 131956025983066) (lf 12685058205) (lf 12685058205)) (lf 123709622509721)) (node (node (lf 401425) (lf 17181909208) (lf 401425) (lf 401425)) (node (lf 1044931881915957412) (lf 3473789) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15235326147) (lf 53332690001951)) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 14362001415) (lf 11879702701) (lf 11879702701)) (lf 113813212455107) (lf 13060754226330580041762)) (node (node (lf 1286173) (lf 3375401) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 102265856147496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8855446076609906966672) (lf 136904835916005))) (node (node (node (lf 1630343) (lf 16040911055) (lf 1630343) (lf 1630343)) (node (lf 810742502202318980) (lf 3318163) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11732696719070832541742) (lf 16644882534) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 52232909905947)) (node (node (lf 10134659219) (lf 139104060407996) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 1089553) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 123710025162911)) (node (node (lf 1253401) (lf 3260685) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 17046683655) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3277107) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (lf 14698602707) (lf 136905372803241))) (node (node (node (lf 1286289) (lf 13577312605488510992432) (lf 1286289) (lf 1286289)) (node (lf 88859811120685952352403462) (lf 3359079) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866527) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 140754602934462) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 14630469637) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 1843297)) (node (node (lf 88520954929289) (lf 3277077) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661834789) (lf 14630469649) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 1062975421309026468)) (node (node (lf 10805829783) (lf 3359035) (lf 10805829783) (lf 10805829783)) (node (lf 103916399648939) (lf 138550679928886) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573217476) (lf 129757540335786)))) (node (node (node (node (lf 548871) (lf 16980484269) (lf 548871) (lf 548871)) (node (lf 15100813471) (lf 3227975) (lf 15100813471) (lf 15100813471)) (node (lf 11658617006051033448476) (lf 139652204838996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122609976533143)) (node (node (lf 1433745) (lf 9445818463007429755056) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582308) (lf 3424627) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 141303956250849) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 10200743943) (lf 12819226795) (lf 12819226795)) (lf 14564237449) (lf 9445746397716005191888)) (node (node (lf 120407194837147) (lf 3211553) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366241058964) (lf 116558433779736) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192783) (lf 1071984270166999206))) (node (node (node (lf 1122437) (lf 69826438291503) (lf 1122437) (lf 1122437)) (node (lf 55528088969251) (lf 3539285) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971885) (lf 125359358771296) (lf 139100905971885) (lf 139100905971885)) (lf 15101272277)) (node (node (lf 1450129) (lf 2072701) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 69825364451415)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686383) (lf 15033171975) (lf 16174686383) (lf 16174686383)) (lf 13758980291) (lf 1892579)) (node (node (lf 2214830101) (lf 3522857) (lf 2214830101) (lf 2214830101)) (node (lf 104465887019174) (lf 123156577386536) (lf 104465887019174) (lf 104465887019174)) (lf 5704933443) (lf 16175145191))) (node (node (node (lf 11342651529) (lf 140203773452495) (lf 11342651529) (lf 11342651529)) (node (lf 1368103) (lf 3440993) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 138554572243056) (lf 12819325103) (lf 12819325103)) (lf 1558295504352788506)) (node (node (lf 10403111059) (lf 210015244632158) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 11274616837) (lf 7315267629) (lf 7315267629)) (lf 15369609413) (lf 140202699612375)) (node (node (lf 18143619768329) (lf 3211535) (lf 18143619768329) (lf 18143619768329)) (node (lf 92484965266054652776169490) (lf 11274616849) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832738507) (lf 13134568224772871192612)) (node (node (lf 2214846491) (lf 3473717) (lf 2214846491) (lf 2214846491)) (node (lf 33539064422427) (lf 16644472884) (lf 33539064422427) (lf 33539064422427)) (lf 14698569875) (lf 16040960227))) (node (node (node (lf 1417349) (lf 132507192107241) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 3539303) (lf 127005875364007) (lf 127005875364007)) (lf 12819341489) (lf 123709890977997)) (node (node (lf 83418980732527781374738436) (lf 141304359002361) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 15301640197) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 1585320401457250336)) (node (node (lf 7969714099905612644488) (lf 3277079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286613) (lf 15301640209) (lf 33538930286613) (lf 33538930286613)) (lf 7449731147) (lf 61029942616135)) (node (node (lf 12819095707) (lf 3522875) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (lf 990909030104334484) (lf 62129722662989)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104396091597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8264866511433774596240) (lf 3244363) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12685107357) (lf 126458199326806) (lf 12685107357) (lf 12685107357)) (lf 999917878962077846)) (node (node (lf 1695879) (lf 203416228479026) (lf 1695879) (lf 1695879)) (node (lf 89464347826477860678565896) (lf 3252619) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 47830836387863) (lf 9482770506747171700960) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 12080021511) (lf 16040583343) (lf 16040583343)) (lf 972891882010476680) (lf 9445746397715736690848)) (node (node (lf 102815008776339) (lf 3424547) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 125354526933016) (lf 31339772698647) (lf 31339772698647)) (lf 14027448525) (lf 1071983720075411622))) (node (node (node (lf 1105927) (lf 16175194319) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 3473751) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148527) (lf 138553498501216) (lf 34638576148527) (lf 34638576148527)) (lf 14564368537)) (node (node (lf 1812111379) (lf 208915598770236) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 3506559) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530505150531) (lf 69825364418591)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686377) (lf 15435874311) (lf 16174686377) (lf 16174686377)) (lf 14698537163) (lf 57731139264581)) (node (node (lf 10805813403) (lf 3260715) (lf 10805813403) (lf 10805813403)) (node (lf 855784546461073558) (lf 16644374568) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839151123) (lf 15638257833))) (node (node (node (lf 630801) (lf 62129856946281) (lf 630801) (lf 630801)) (node (lf 30239724216359) (lf 3195235) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 139654889193596) (lf 12819292319) (lf 12819292319)) (lf 122610379350171)) (node (node (lf 14161240211) (lf 1720444884026638398) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651620) (lf 12214255621) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 140202699579599)) (node (node (lf 10330320810210796666888) (lf 3326223) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550856883) (lf 12214255633) (lf 12550856883) (lf 12550856883)) (lf 15906513101) (lf 128108474425509)) (node (node (lf 2080595991) (lf 3408183) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051498) (lf 116560447045686) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 186922681647124) (lf 15906463915))) (node (node (node (lf 1679533) (lf 132507192074417) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 3211631) (lf 1384489) (lf 1384489)) (lf 17248542897) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 141304358969585) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 16107044869) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 141302345490653)) (node (node (lf 972865490711117960) (lf 3473689) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11363464596172608782356) (lf 16107044881) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 56631493189671)) (node (node (lf 14966841503) (lf 3277119) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844221082) (lf 131953878499386) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641470487) (lf 68726792429645)))) (node (node (node (node (lf 1597575) (lf 9298240007367613317292) (lf 1597575) (lf 1597575)) (node (lf 6644080675) (lf 3211601) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043093)) (node (node (lf 927837191354318982) (lf 15168323762) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 3375485) (lf 128104984289447) (lf 128104984289447)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 12482723847) (lf 62125695672361) (lf 62125695672361)) (lf 1044953874766004360) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 138548666662936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15101206733) (lf 62129454243881))) (node (node (node (lf 581639) (lf 132507192058031) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 3391835) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 16644866148) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930329)) (node (node (lf 3422740499) (lf 139104127525053) (lf 3422740499) (lf 3422740499)) (node (lf 12550791339) (lf 1089543) (lf 12550791339) (lf 12550791339)) (lf 11953940561512599404548) (lf 140202833862875)) (node (node (lf 7895918115861830975622) (lf 3227913) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 2031623) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 55531981545509)) (node (node (lf 10805813397) (lf 3178801) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 102266661453876) (lf 31339638497305) (lf 31339638497305)) (lf 14430150867) (lf 16712016101))) (node (node (node (lf 368669) (lf 62129856913457) (lf 368669) (lf 368669)) (node (lf 56628540137507) (lf 3424613) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 46730922074131) (lf 141304358756543) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 14227767301) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 9371954918371161194654)) (node (node (lf 10330428900450345582600) (lf 3522835) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 14227767313) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 130307497435301)) (node (node (lf 6375596055) (lf 3522871) (lf 6375596055) (lf 6375596055)) (node (lf 11584834533905444192282) (lf 125356540198966) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510599237829) (lf 15235375275))) (node (node (node (lf 647185) (lf 141303419347121) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 3375473) (lf 26940786663433) (lf 26940786663433)) (lf 17248526497) (lf 123709890928845)) (node (node (lf 117108525703317) (lf 17249067249) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 16912449541) (lf 7449468967) (lf 7449468967)) (lf 14564335815) (lf 123710025113761)) (node (node (lf 50031738724379) (lf 3195163) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 16912449553) (lf 103915996995749) (lf 103915996995749)) (lf 13893198023) (lf 13208337187768711561254)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (lf 12617996332616565440534) (lf 16175177957))))) (node (node (node (node (node (lf 548869) (lf 15906676941) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 3342661) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860061) (lf 131955623329876) (lf 68723570860061) (lf 68723570860061)) (lf 119311441748119)) (node (node (lf 647215) (lf 8892402629997261095088) (lf 647215) (lf 647215)) (node (lf 57728185999397) (lf 3506545) (lf 57728185999397) (lf 57728185999397)) (lf 1153025970829394080) (lf 139103053717709)) (node (node (lf 7822230218758660702340) (lf 141304224686305) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 1187847) (lf 12819243183) (lf 12819243183)) (lf 14564335813) (lf 141302345474209)) (node (node (lf 10404368998033204142098) (lf 3440927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366241173652) (lf 98966247473176) (lf 103366241173652) (lf 103366241173652)) (lf 16040845519) (lf 127008828350631))) (node (node (node (lf 172037) (lf 69826572574799) (lf 172037) (lf 172037)) (node (lf 87650737709102135901454371) (lf 3424597) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091061) (lf 16644784218) (lf 16980091061) (lf 16980091061)) (lf 16711885015)) (node (node (lf 663569) (lf 16712007896) (lf 663569) (lf 663569)) (node (lf 1044928033423917192) (lf 3506557) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 87421443301523) (lf 3293443) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 14362402902) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 15504023779)) (node (node (lf 2214830107) (lf 3408169) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841255) (lf 116559507521576) (lf 105015642841255) (lf 105015642841255)) (lf 1728595) (lf 15638257893))) (node (node (node (lf 1122313) (lf 16040911023) (lf 1122313) (lf 1122313)) (node (lf 1026915284316102788) (lf 3342687) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11732696719070832476190) (lf 138553901154406) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1558297154224275530)) (node (node (lf 10403094675) (lf 1153060608667254972) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 1187973) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 140202833862863)) (node (node (lf 18143619768341) (lf 3293453) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 17046757502) (lf 3691405331) (lf 3691405331)) (lf 7315497029) (lf 13134568226422340206660)) (node (node (lf 14832607389) (lf 3375413) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399027) (lf 125356405981236) (lf 34638710399027) (lf 34638710399027)) (lf 14430134467) (lf 16175145129))) (node (node (node (lf 1417361) (lf 13577312605488510795824) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3408231) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 990912328639266970)) (node (node (lf 46732801155093) (lf 1153061708313116862) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 14630821978) (lf 15906218149) (lf 15906218149)) (lf 14430101703) (lf 193520556818512)) (node (node (lf 119307817394327) (lf 3162391) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834773) (lf 14630920282) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3391803) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648923) (lf 139650191573046) (lf 103916399648923) (lf 103916399648923)) (lf 8117540287063797563540) (lf 130857051963562)))) (node (node (node (node (lf 286739) (lf 139104396091621) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 3342663) (lf 10805813401) (lf 10805813401)) (node (lf 11658900734477227884572) (lf 119861129461846) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 999917878962176198)) (node (node (lf 1695889) (lf 811091) (lf 1695889) (lf 1695889)) (node (lf 89464347790445215167578120) (lf 3473779) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4765294659) (lf 9298167940976811344028)) (node (node (lf 30238247673875) (lf 17249018097) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 10201653272) (lf 16040452267) (lf 16040452267)) (lf 15637979273) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (lf 62128917192781) (lf 8781695141208057757862))) (node (node (node (lf 1220741) (lf 13503521126143398363182) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 3359063) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 126458870415456) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930389)) (node (node (lf 1712273) (lf 25502392428) (lf 1712273) (lf 1712273)) (node (lf 32438747504683) (lf 3408255) (lf 32438747504683) (lf 32438747504683)) (lf 8338874188302428700867) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686313) (lf 15033491552) (lf 11879686313) (lf 11879686313)) (lf 14698520779) (lf 15504007363)) (node (node (lf 4093911069) (lf 3162411) (lf 4093911069) (lf 4093911069)) (node (lf 104465887019158) (lf 125355600674856) (lf 104465887019158) (lf 104465887019158)) (lf 5704933395) (lf 132506789404841))) (node (node (node (lf 6198790635083801870468) (lf 140203773452463) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841275035683) (lf 3473761) (lf 25841275035683) (lf 25841275035683)) (node (lf 12819325087) (lf 139654083887216) (lf 12819325087) (lf 12819325087)) (lf 12765570287405265141786)) (node (node (lf 12013723795) (lf 210015244632126) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 11275378728) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 122610245099679)) (node (node (lf 31338296188951) (lf 3244303) (lf 31338296188951) (lf 31338296188951)) (node (lf 12282405043) (lf 11275477032) (lf 12282405043) (lf 12282405043)) (lf 15906480331) (lf 13134568226422339960868)) (node (node (lf 2214846487) (lf 3506485) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (lf 1744981) (lf 16040960203))) (node (node (node (lf 1679493) (lf 141303419363565) (lf 1679493) (lf 1679493)) (node (lf 819750800968704134) (lf 3178857) (lf 819750800968704134) (lf 819750800968704134)) (lf 12819341473) (lf 139103322218715)) (node (node (lf 86321931657363) (lf 141304359002353) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 15301910628) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 1585320401457250336)) (node (node (lf 972865490711134356) (lf 3375385) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 31339638464533) (lf 15302008932) (lf 31339638464533) (lf 31339638464533)) (lf 6375989319) (lf 61029942616103)) (node (node (lf 14966579355) (lf 3178813) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573102740) (lf 62129722662957)))) (node (node (node (node (lf 1204357) (lf 139104396091565) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 3260747) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 131955757547606) (lf 16980091067) (lf 16980091067)) (lf 999917328870719638)) (node (node (lf 1433759) (lf 1859795) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 1826911)) (node (node (lf 47832447000599) (lf 3162371) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 12080701492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 9445746396616225063072)) (node (node (lf 120407194820755) (lf 3457315) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307680279) (lf 126454038577176) (lf 34638307680279) (lf 34638307680279)) (lf 15101206735) (lf 1908841))) (node (node (node (lf 73735) (lf 16175194287) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 3490135) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148511) (lf 139653010145376) (lf 34638576148511) (lf 34638576148511)) (lf 136903762026649)) (node (node (lf 3422724115) (lf 208915598770236) (lf 3422724115) (lf 3422724115)) (node (lf 1342104577880981547) (lf 3539327) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55531042021443) (lf 105784551419033653416149022)) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 15436144742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698504387) (lf 57731139264549)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (lf 6107586627) (lf 136905372803301))) (node (node (node (lf 237573) (lf 62129856946257) (lf 237573) (lf 237573)) (node (lf 56628003282983) (lf 3309923) (lf 56628003282983) (lf 56628003282983)) (lf 17114325175) (lf 121510733439179)) (node (node (lf 7748434236364146507923) (lf 1720444884026638398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 12214902838) (lf 11879686315) (lf 11879686315)) (lf 56630151012419) (lf 140202699579551)) (node (node (lf 10330428900450345598996) (lf 3358995) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12282388627) (lf 12215001142) (lf 12282388627) (lf 12282388627)) (lf 14832738501) (lf 130307766132933)) (node (node (lf 4228112411) (lf 3424567) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051482) (lf 117659958689846) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531270608053633044) (lf 16040878283))) (node (node (node (lf 918828892453732484) (lf 141303419347177) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 3285391) (lf 26940786663461) (lf 26940786663461)) (lf 17248542881) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 141304358969569) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 16107217008) (lf 4228243499) (lf 4228243499)) (lf 14027382981) (lf 141302345490649)) (node (node (lf 1269787) (lf 3490073) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 16107315312) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3309887) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844155546) (lf 16644522042) (lf 855787295844155546) (lf 855787295844155546)) (lf 47834326425623) (lf 68726792429613)))) (node (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 3342673) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021037) (lf 123159932829786) (lf 139100906021037) (lf 139100906021037)) (lf 119311441764505)) (node (node (lf 1187857) (lf 141303956185305) (lf 1187857) (lf 1187857)) (node (lf 97318121808009) (lf 3391869) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 84022336846697872777953286) (lf 3227907) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215841098488869093392) (lf 12483354682) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1663051) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 3211559) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 139648178307096) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16174948557) (lf 62129454227497))) (node (node (node (lf 1122439) (lf 140203907735759) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 3440987) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (lf 16711884953)) (node (node (lf 5570224147) (lf 140754468831452) (lf 5570224147) (lf 5570224147)) (node (lf 102266259734699) (lf 1106053) (lf 102266259734699) (lf 102266259734699)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 7896026202252887867526) (lf 3178765) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187619) (lf 2031751) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 59930430971973)) (node (node (lf 12684894365) (lf 3211569) (lf 12684894365) (lf 12684894365)) (node (lf 1405154423445291032) (lf 116560312827956) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14698586323) (lf 136904835899561))) (node (node (node (lf 630813) (lf 62129856716849) (lf 630813) (lf 630813)) (node (lf 56628540203047) (lf 3457381) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 120410684874907)) (node (node (lf 46731190509587) (lf 140203773386943) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 14228168788) (lf 11879686309) (lf 11879686309)) (lf 12027736546106338197510) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3178773) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 14228267092) (lf 33538930286643) (lf 33538930286643)) (lf 1695823) (lf 1062977070778040516)) (node (node (lf 6375858207) (lf 3178809) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559987) (lf 126456051843126) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237781) (lf 130857723248842))) (node (node (node (lf 253959) (lf 132507057660081) (lf 253959) (lf 253959)) (node (lf 31338833174537) (lf 3408241) (lf 31338833174537) (lf 31338833174537)) (lf 17248428193) (lf 139103322218709)) (node (node (lf 117110136316053) (lf 17249067233) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 16912523388) (lf 7449600047) (lf 7449600047)) (lf 15638077639) (lf 141302345490593)) (node (node (lf 32437673615379) (lf 3244315) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995733) (lf 16912621692) (lf 103915996995733) (lf 103915996995733)) (lf 14966972619) (lf 13208364209916567142438)) (node (node (lf 53328528777241) (lf 3178821) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 119860995244116) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358038) (lf 16980517101))))) (node (node (node (node (node (lf 155655) (lf 15906676909) (lf 155655) (lf 155655)) (node (lf 10805829785) (lf 3162439) (lf 10805829785) (lf 10805829785)) (node (lf 68723570810925) (lf 16644735060) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991)) (node (node (lf 9961593105864873607174) (lf 9445818464107209818288) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57728186064937) (lf 3359091) (lf 57728186064937) (lf 57728186064937)) (lf 140750240481440) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 17249050865) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 1105937) (lf 16040468655) (lf 16040468655)) (lf 15638077637) (lf 141302345441489)) (node (node (lf 10404369013426501156891) (lf 3490079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 99517749035156) (lf 100065759117336) (lf 99517749035156) (lf 99517749035156)) (lf 8781650092566125297862) (lf 131407143297191))) (node (node (node (lf 303109) (lf 69826572574767) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 3473749) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 138553095848026) (lf 16980091053) (lf 16980091053)) (lf 14564384921)) (node (node (lf 1187977) (lf 140754200363224) (lf 1187977) (lf 1187977)) (node (lf 1044931881915957384) (lf 3539325) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14161600707) (lf 69825498701855)) (node (node (lf 100615582834835) (lf 3326211) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702697) (lf 14630469639) (lf 11879702697) (lf 11879702697)) (lf 13893214411) (lf 1876195)) (node (node (lf 1946378261) (lf 3424553) (lf 1946378261) (lf 1946378261)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (lf 5839167571) (lf 128108608659625))) (node (node (node (lf 9739988966106397196292) (lf 17114718415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026919682362613892) (lf 3375457) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11732696719070564040734) (lf 139653412798566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1558297154224275482)) (node (node (lf 12013707411) (lf 2089087) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 10200743941) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 140202833862815)) (node (node (lf 13745439023113) (lf 3326221) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 10200743953) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 13134568226422340206628)) (node (node (lf 8117414157133615939732) (lf 3391797) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399003) (lf 126455917625396) (lf 34638710399003) (lf 34638710399003)) (lf 14430134419) (lf 16712016041))) (node (node (node (lf 1679505) (lf 13577312605488242360368) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 3424615) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 999919527894007962)) (node (node (lf 46732801187861) (lf 1153061708313116862) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 15033171973) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 1585320401457250336)) (node (node (lf 119307817394325) (lf 3211543) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 15033171985) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 1892455)) (node (node (lf 14966595743) (lf 3440955) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573217428) (lf 1941613)))) (node (node (node (node (lf 548883) (lf 132507057823949) (lf 548883) (lf 548883)) (node (lf 15100813469) (lf 3162443) (lf 15100813469) (lf 15100813469)) (node (lf 12685107381) (lf 123159664394326) (lf 12685107381) (lf 12685107381)) (lf 999917878962176150)) (node (node (lf 1302663) (lf 811059) (lf 1302663) (lf 1302663)) (node (lf 89464347826474012186542088) (lf 3506547) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 47830433718291) (lf 17249018081) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 11274616839) (lf 12819226791) (lf 12819226791)) (lf 15638143185) (lf 9445746397716005191840)) (node (node (lf 120407060603027) (lf 3293473) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772796951) (lf 119856968712216) (lf 31339772796951) (lf 31339772796951)) (lf 12396644407632502292496) (lf 1044962122311188646))) (node (node (node (lf 1351813) (lf 16175194343) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 3408215) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 131956428636256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622493337)) (node (node (lf 1204243) (lf 208915598770236) (lf 1204243) (lf 1204243)) (node (lf 32438613270563) (lf 3441023) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 69825364451359)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 15301640199) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 1859779)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 100617260679318) (lf 126455112319016) (lf 100617260679318) (lf 100617260679318)) (lf 6107619411) (lf 16712016103))) (node (node (node (lf 237585) (lf 9372026984762097385646) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 3490145) (lf 30239321546787) (lf 30239321546787)) (node (lf 17114325179) (lf 16913465468) (lf 17114325179) (lf 17114325179)) (lf 122610379350227)) (node (node (lf 14161207443) (lf 210015244501054) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 12080021509) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 31338296188949) (lf 3260687) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550840499) (lf 12080021521) (lf 12550840499) (lf 12550840499)) (lf 14027432133) (lf 130307766132963)) (node (node (lf 4228128799) (lf 3522869) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (lf 46734814781461) (lf 16040960171))) (node (node (node (lf 1417373) (lf 132507192107217) (lf 1417373) (lf 1417373)) (node (lf 1035923583082487942) (lf 3309933) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 17248542909) (lf 123709890977949)) (node (node (lf 99516071190675) (lf 141304359002337) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 15435874309) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 193520556703776)) (node (node (lf 972861642219094152) (lf 3408153) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93089501971846011145191444) (lf 15435874321) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449731143) (lf 57731273252903)) (node (node (lf 12819095703) (lf 3277117) (lf 12819095703) (lf 12819095703)) (node (lf 102816351084699) (lf 125356808634426) (lf 102816351084699) (lf 102816351084699)) (lf 1761367) (lf 68727060930637)))) (node (node (node (node (lf 1597573) (lf 139104127590605) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 3342667) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 16644751446) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509781)) (node (node (lf 1695903) (lf 1859763) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 3187075) (lf 92919941079177) (lf 92919941079177)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 12214255623) (lf 1450033) (lf 1450033)) (lf 1044953874094915720) (lf 1859683)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 30239992635415) (lf 131951596797976) (lf 30239992635415) (lf 30239992635415)) (lf 16174948559) (lf 62129454243941))) (node (node (node (lf 188423) (lf 140203907735783) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 3539287) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (lf 16711950553)) (node (node (lf 5570207763) (lf 141304224653533) (lf 5570207763) (lf 5570207763)) (node (lf 11745468587) (lf 57349) (lf 11745468587) (lf 11745468587)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3178761) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 16107044871) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 59930162520133)) (node (node (lf 12684861595) (lf 3457325) (lf 12684861595) (lf 12684861595)) (node (lf 31339772813337) (lf 139649252048936) (lf 31339772813337) (lf 31339772813337)) (lf 6107586579) (lf 16175145189))) (node (node (node (lf 368645) (lf 62129856946225) (lf 368645) (lf 368645)) (node (lf 56628540153895) (lf 3375461) (lf 56628540153895) (lf 56628540153895)) (lf 17114325167) (lf 121510733373595)) (node (node (lf 1220629) (lf 141304358887647) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 10330428896601853558792) (lf 3391763) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 12482723857) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 130307766132901)) (node (node (lf 6375596059) (lf 3473719) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455803985946) (lf 119858981978166) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531270608053633044) (lf 16040878251))) (node (node (node (lf 253969) (lf 132507057856689) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 3309935) (lf 31338833174565) (lf 31338833174565)) (lf 12685025441) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 17249067257) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 2031621) (lf 7449468971) (lf 7449468971)) (lf 14564253893) (lf 123710025179297)) (node (node (lf 50029859676187) (lf 3522841) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464594523139899412) (lf 2031633) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 13208364209916567371846)) (node (node (lf 1318945) (lf 3326271) (lf 1318945) (lf 1318945)) (node (lf 846779546229620890) (lf 138550948364346) (lf 846779546229620890) (lf 846779546229620890)) (lf 52232641372183) (lf 13429734148748914294828)))) (node (node (node (node (lf 106662426886276) (lf 69826572574823) (lf 106662426886276) (lf 106662426886276)) (node (lf 3422871587) (lf 3342675) (lf 3422871587) (lf 3422871587)) (node (lf 139100906021021) (lf 125358956118106) (lf 139100906021021) (lf 139100906021021)) (lf 15101272279)) (node (node (lf 139273) (lf 140754200363224) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 3416479) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 14227767303) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50032947060803) (lf 6913024067)) (node (node (lf 981886983818403986) (lf 3227943) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437233557518980268054) (lf 98967321215016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132506252353741) (lf 1621353597059760168))) (node (node (node (lf 1237127) (lf 140203907735727) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 3490139) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216672799) (lf 139653278580836) (lf 69823216672799) (lf 69823216672799)) (lf 9150593986187843240088)) (node (node (lf 3422773267) (lf 140754468831420) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 139269) (lf 1417261) (lf 1417261)) (lf 14295802051) (lf 123710025162959)) (node (node (lf 7896026205551489900678) (lf 3195149) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187603) (lf 16912449543) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 59930430971941)) (node (node (lf 14832378013) (lf 3244337) (lf 14832378013) (lf 14832378013)) (node (lf 1405154423445192728) (lf 117659824472116) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 14295916739) (lf 15638241449))) (node (node (node (lf 630829) (lf 62129722695761) (lf 630829) (lf 630829)) (node (lf 88858040197222780681601030) (lf 3506533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 999920078253867210)) (node (node (lf 46732801122323) (lf 140754603065566) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 14362001413) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 9371954918370892693662)) (node (node (lf 84122774184073) (lf 3195157) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579237) (lf 14362001425) (lf 31339638579237) (lf 31339638579237)) (lf 5436465227) (lf 1062977070778040484)) (node (node (lf 86441664369572614550798358) (lf 3211577) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559979) (lf 131953610063926) (lf 105016045559979) (lf 105016045559979)) (lf 119311307415701) (lf 130857723248810))) (node (node (node (lf 647175) (lf 141303419314353) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 3441009) (lf 31339370061861) (lf 31339370061861)) (lf 104466222547104) (lf 123709890928797)) (node (node (lf 117110136348821) (lf 141304224751857) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169894) (lf 17046683653) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14027382921) (lf 141302345474265)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 17046683665) (lf 99517816152213) (lf 99517816152213)) (lf 16040714443) (lf 13208364209366475784230)) (node (node (lf 10625473221738958618640) (lf 3195205) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064504349) (lf 123159530176596) (lf 33539064504349) (lf 33539064504349)) (lf 1540278906820018198) (lf 16175177933))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x288c52c85d50e922b6c575861b1b0f1e8c4524d858d2a233a6bbc027004627444ea8935125a268c5578289051e1e54466885b114224345794cd59aee2b3c5608ab9005200946c189a3134a24d449589d114460e6c44883410baa2b5c56d8ce90da6335463b4d83804e008c14787951b0323dc4504d7f9afe1e543cd8af30c4a243444f4d7f8052009c0128023051e268c4d28935125627445318a230736223c448877b0baa134c56d861b1afb16ec3084d7b8f2a1e6c57988f31af3189444f4d77804e009419c8375073635d663e89c49ae7113c63b4d7194b21de46b7c92b14c935b63e388a49ad71f1c44f4d698d2a183a6b3c34d0759358e36686149ab30ccc24448e795822ae447386d30daa026a473cac1157218542788787013611644734d4f903a1e2a4cfc5bd1ab10ac608581d3029a0ac46a78115133d357e41888de933f2b4c565824b15ee340c1d783b1159e0cdc1a9843115ae357c6b1899f15dd359629a86669ac734d43d88d6189c631d26afc40115f635764818d5b8f8e22824cfc055157e009c012800300022adc1bc89c5126a278c51683d305e6097c4ce899f1236247c4bd894d030a1aa40434d598cd219826abc82b010d355649989ce9aa71e5469c4d51884e01d26a7cadf05622b2c57b8d4d8f8e34e26a5c9311451352648188a29a8f1d246a2c5d51a8729745418a269a830dd469fca291a7b29444e64d3b953e288a69cc625114934de66289ca9a5f2aac5544d238d961852684c9b303090dbe38c87488563053408582b106de1e54684811515a62bdc1258d2315ae0d4c1d74d239a46271449a89e31a062b3c19d83b1086234ba69acab9004234ce1aa801e9a4b2a4c4cf4d0986de1e54158824b029a074c0858055157e000455b8adf15ee342456981231a06259c4b48acf1236247c4bd894d03060cec69489c5126a278c692808705f234be1e9840115f634ae48188a09a4b2b4c1258d2e9a13092c57b810b04ae3422685c82f0f150dbe158824b029a074c0858055157e009c0118001156e342c08a8ad315ee0dbc14989a3134a24d44958aa9138e348c56b818306a634ac4bd83b30aba246c218845f12962bfc04382fb1199348e6818d29159d0dbe1258ad31a4a0bb46818acf00aa2afc0008ab71a5e021c4a5891b12f6060c19d8d2306de0f4c698c93513c534be2ae8d2c9a570d4c69583b29a5b2b0455c83b108a6114404d4d2b95822ae422e845b0135346e47888bc9a170ac4125814d03a6042c02a80270046000455b8d0b15a6048c4b389691236247c4bd894d03062bdc6818acf1a52271c49589a51a360a4a694c33b1a4f009c01283749a37092c6818acf06762afc55b82ed010e348c1b789351a36349621883b09a470c5c0fb83fb08022bec48184889a370c5c0fb89e315520f4c1fd8d1b091134862748d0c9a3f1edc68ec4cd0a35346e47b890d15fe2bcc41288cc9a17042c1258d0a9a33200c45f4d178c62227a68ac4d90bf215c43bb4d1194622a545574d05921a2282505c4e90f1d0f464a683cb9526282a158c1d305e60ac41e583d104960534085805700aa2afc0018001156e34140c28d1115a6345456f8d1706de24d451686a91a27021c689894a8d5316bc35484d90bf10dbe0138025138a0dbc6818ace9a2f0bcc02b8003156e098c689899c9a2b0bcc02b800300022adc2f7812312ce344e48d89af05653446125810b022a342e12b8d0b15ed343e2d485d49a1b16ec30c86109a172b7c684ccfd15dd341e21284889a0b0bcc02b8003136725fc49189b30565340e1a683ae9a03242c44f4cff884a22fa67ec4e90f5e18943c788950c21318627487af0c4a3182158c05700aa000c0008183056225fc67dca75136533e619d840106e133de38f85b1112533d619c83b504ae0dd43bd89c519e72aac5314cf18aaa01d2677c7190e8d33b60e2868f0a9615643f14ceb8fde1fc40304cd98a963362674c5bb0c36183a673c7610ebe155c408807499c3160c6704ce5909a160c04d4ce3905e1f92670c3130135337e47988de99bb15343324cdb9556268a66cc54d1179335e44c83e50cc1335623184610135334e41e88ed11bd334608d811918d9333e5c880e5178529a65418a68999b035c2e94ccb88c61b544744cc987e607cc3304cc783321982662c92f14b9330e08a839c9983095c1cd4cbf8c7a2e4265ecb911977045407285fd0ba632e66528a2c996f15643ee4cb591e22302659c8f1117d32c63e788d7117d32be49589c706e532b6395889a9957246c06f8ca99232004a653c0df0ba5329649a8a2099471d8c3ae87bd048532060098235190132862e585c9003d327e33b8074993b107c63d4c9b86ae007a64cc7df0fca0b9c2a68074992f189c3084c959092211c04d4c93929632460308c8f923624fa646c91701be322e48a801299131cbc29a87e2990f1cbc00f4c8581ce320e0098c8180c2245454b893c98ff2a5c48a4c7d9556274263dc80b101201d263cc5330d9e197a63bc34f081e0fca63ac89718b531ce21b88cc98e313a43064c6f8a5e12b2636c25b04ba31ae009808712322a644a54c699236319e4a5808698cb24b45504c638946127c3ee4c618a32145c2a785a298bf17142e3801e98bb04bc3084c5b84d21e3a62cc0fd0bd1315e61d8c430f2e312262ac02d018a06d40cd808900e9) (ReplayFast.packedGroup 6 0x1ba448fc8cb0dcf34bc5234059804e0094011815b06f2360c4b7400595ee01540e98001156e0e4c1c6812312ce246c4bd8185030625a448f894d14222b7c158810b0052009c0128d29157e228c310861b15ce2b6c2d485d91442288c5148935125624c451c8a49139a001457f84551ace0eb41d88acf066e0eec1bb88a115960fec14d8480800b0164002869b0c8a1b9c6f0c55f0a41377e187809a957f2afc55b890f11ee24345738aff15e61a6c3748a47126a2aa44688825104e021a6edca29116224c45524ca5994a2aa2694c029004a008c0ad896f12e224ac49689c71446292c6948acf1ace376c451861b0bb22b6a6edc455121e2bfc573869b0dd136e63d4889e9297134c3bb439395be0ac40e98ad307260e441cc894b1b722bda6e7c565119536e6012802302b625cc49789a913db368c450440d93da10326d1c02700461e543e38da29297252c57b4d83953e271a4a5c055157e00940118001156e243c47b8ae715fe10f421b818312f6246c4a580870d4a360c554893512da056a1c9c10b072636e457b86251b9d36e61c982b102ea042c6dc83b91596356c57b4a59953e29626dcc0250046056c4b6893513a20e6c19c8341159e2b5c6dc8d7315fd375e40a807487270ac40e980250046375c1c9815b12da24d45548ddf15ce376c02a8abf00022adc46788cd0d4a1a6c17d8ac09bbf243c57b4ddd99fa22926ebc2b10216375c6edcaff11ee2bda6ecca5112e9375e01480251b720ee45658af7121e240c4868ae715f62bcc6eb8adb0bb228845118a25126a24ac4968aa914922a8446686ef10aa22b26ebc61b1ad936e601480250046056c4b6896f126a24ac4e88aa9144636e26eac7c1113d374e1cd888f0efd374626485e29b9f227c67ec24b19fa373a4bcca9712f1373e57787c704ae2b2a6e6c25715dd36ee4678571119936e6467839b0d2a224457b85d519d22b6a560c087030a252c1caca9912f50ac6085814d05620e5408a8ac09b6b0d4c6dc4ac195a607dc6da8ae71b7610c422a845108922bfc56b86a115ee2b0457d88cf155224d44d189c51442295c6e18dcb9b42228c6e4c63115b5370e2248ad7121a11bc5798027004633e46d08acf15b60d3468183831b862b2c1478dc78f2a371631888a49b87009c134823f15de2bac6e0c7e90f2e33ba560c027004a2b04567833b06ea36b44e24ac1920622845608021084a0d34681838309120a6416e83350f6a09126ddcad3004e009457b8d67075a0ec4567833706a62b5c6dd8afb08020dd46dfc9c9125a2a844584dbd8a6a19926ddcac11572240c24184871142109c181829b066a1ea41374db9882a0fca6dbc83111c136d657b8db3921e367a6d8c5f90ade232a6d7c825119536b649a8aa9119d36ae19984869b53106c1f94da786a60eb26d2c62d1145368e1478aca9b4300a40128d969b3f18dc4514d9d847e1efc3af4d9b908e237a6ccc4cf00e9365e2d385d49b2b24bc4d44d7b8d9234d62998666992b130c2f1485b903201d21cac85b08622b7c0a681d302160154013802500022adc57b839515a6048c6b38967075a2b3c48d8337113234d41ba897b139a06144988a291a1e2b6c30d8c6189c218421cac431056205340e981750286042c5608ab900ae015455f8027004a008c0108001156e0e546bd8aef192a2bfc21b843d15ae060c63b897912f62b3c48b891b06ea26244dd894b138a271c1008087126a24ac371855d0d4a2aa44d28d831b222b2c0268289063e21446304d83921a232c4128af2992b07dc64a8ae31b262b2c47b8d831146269430d892b15b6288c6874d9391ee36463d888a09af710c40ba8055157e009c0128001156e35ec57f8437087a2b5c0c1897912f6245c48d89891296080404388290d4a31dc5678375138a363e49a8aa9119535ee0fb88f7192a2b8c6ad8acb11ee009c01188a31af6186c1478adb1356343c4998a2a9b1b25ec54c89669b131a544654d578d0a22f264acac115721b2c0fa8c9511d1336e54f8a9c99ab243c44f485b95be2bdc158814d03a605d4085805500022adc66a8ad3024625944b38969122e246c48f8989137625ec4a6818310b60612473c61b1149216e02b8055157e009c01280231aae2b2c66d8aef0402239c57f869b1b122b3c19d8375138a271c49a892b1552269446a8289051e216c178831e9b13239c57f8ac115722afc013802300422adc6818d6704d6114c62f809b0aba13c404386110c362b6c6878a21144624d44958aa9134a2354178828891cf23dc22a83ad0762226413588e699b72b2c02b8abf004e009401187671b122bfc66d8ae70d36362c567833b06ea27144e3893512562aa44d288d50512207c415831e9b172ae46818d67061e09ba6bfc61b1145336e31080270046229445187951afe0a3c66d8aa89b1307dc55c88f708aa0ec4243830304dd355e6ab8aef1aef09a43d883af1a6a13bc63a4d5780aa2afc0138025156e35dc57f82010d363624567833b06ea271449a8aa911aa20a46ab4d8995822ae455f8021156e340c6b3826508a6317c04d855d010e20ac46a8aa9126a28846878adb19d2186c2c086109a1f00a40128d0e9aff242c466881f15e535de0fb88f708aa0ec46a9c4870536228266acd4d159635fc5778cd515fe35dc1cd888f1122354c0148027004a008c14789a51256)) (q (ReplayFast.packedGroup 6 0x2a6c49a8aa918e5397e1bb8e5d87f6122272dc0cd0271396613482a69aa310a46a84e559caa1a0440b88bc9cab216c72a4e57841e1a0c3874e55917a22fc3418d509ca7336429b4e5191be238c22c8ce09c9f1e6c2748c429c9b13bc3c4878f107609b2725c6250c6e303a724c55509a1390e05480ad16c22da431087129c7f38fc40b88191c85391e39287609c8b38fc40a88131c87327c03a8e418852230271fc8bd117e109c64f4e3d8d36309271dc5c30cce197c30a80cb0cf2066a71cc60f09f6185264fc679193d38de41e8597111138d622a88e29c6718e43894e31884a0e12717c4e70f1138b644a85e89afb18746be4e2b8d7e1c2a714c82f0f11389e19984809c4b13043b04e23925629243744e2191320eb270fc6bf1c3b13943094e1b842205c2708c7e70eb9383e12587929be71a5c3744dcb89f217a26b8c4cd0bd92b4e21b897a94bb0b8c03a492f84961e2a1c9c72b0f11000657b8e1107262bdc000810b004e00946e5890311ee243457d8aff15e635c45698da715ae0cec2008377139624bc52e8df29ae30ed46b88aca9c1b22b467ecd2f1535048631488a480032bdc6e58001121e23dc4868ae715fe2bcc3508cfc80032bdc1c98dcb000a000455b8e0d02420ef44b28a9713b938364868af311ee2bfc1c887af1be6383c5774df38f2a1eec3d78e0c9b9700145638dc38c7a22921c9caf707263842696c63d1145337e4188cde87272bdc1c98dc3000a2b1c47b890d15fe2bcc31e86a1114a33f63ca87bb0f5e2bac6e58aee87272bdc6968acf000a2b1c0858adf0c5222943ca8027004a1eec3d7839315d62bbc1258cfd1be62b4c52e83af125e0cdc4e583749c332aac52b4e179a2217e270aca951461384e11f82a49a5b34b4708c8a3000a18f45634e01997217e26d1caab145934b66968005158e042c48788f715ce2bfc350863d114a38045698d6d1b462b2a6e6cca51195368e3d78dcd072534b656f8005158e18a445188a50216240c47b890d15f62bfc5798d2d0862359c5698399072535c63ca87bd0f6238445758aef07321c6440f8d711be50e4e3ca87bb0f5e0e4c6d14e0d9c1a2bba708c7950f7a1ec45758aef1be6383e40f8a5d119a24bc558439395de0e4c5754e0d9be62baa705c087088238264a78a7513e5381e3fe88bc9bef1c9c44d4005800a2bda6f4c7270ff61d7a6f3c965152e26226e7c5631b9d378e193847e9bb700a401285d89b170d3c2078382948b0ccc23f49e38c32183a4a9ca451253021c4948952800b042c6c5811515a600140a689e31bd13726218897a93c7278c6f18acf1206369c57d8ad70802376c6e44de39ace10c448788f715ce378c57f49e3914a1e544f18acf07762b2c48788f7121a1ec43de8ae715fe2bcc5778aeb0d42372e40f8df31bee232a4f1c8a51572359c681830f1ada1ebc13740058216362c08a8ad3000a278c6f38acf1b4e2b5c19d8027004a0dd44e689311452372a6f3cd8b022a2b4c085800513c6379a702c5af0d2e191a4f1c9e31b87243c57349e395a6240c47b8da715f62bfc56b86a113c62b3c6b38d030862092c4bd8aa9126a268c4e28a2114ae370a4f1c0270676100467c89c5139224d449689e315522a841ea83d9119622bc21882ab103a1f9c1d68e03912e1f7a700c79511ee2bfc01380231ace340c1a6843108de092c467838315520a6449a8acb13460a3a6eec1990ccd362e56f810b1bba189445287af0f8e2b2c1dc83bb15a6362c5674ddd95be18944518adf0c4a38042188adf021600a401380250046240c4868afb15e6377456d85d914462894495892d12de2694550815b116222b40fb83fb0fd22bac452847f0f2a1ef418b8293159537764868af311ee2bfc67485bb0c22160434a84e91bba2bba700cadf0216240c47b890d15f62bfc57986251a5b00a40128d2d15b61764512892d154222b43f48aeb1ba71eec4524d2d99d2343434a858109d22bbc40f88cf15522abc49a892d134627545338d2d1ba62b4a6ffc41b11850e4e1c98df29bfb06641fc4dfb901e01d24d5c425118124ce49989aa9bbb207c4658aa9126a268c6968ad31bba368c4524d2d9a5a22941258da29ba734342698ddd1ba537e641488ca934f2a544d34df79a5e295a6fac625114500160028af69be700a4013836e9baf13343ae49739026222a158c8131bad016622a8d66800b0ac4002811515a6042c4b984311ace2b3c6d383ad15ae0cdc6f983c71bd201626f9c027004a240c57d84011b7e0dda6f2cc65139125ce002811515a60ac408589731bca2bfc47b8de89bb7376c6d04df198ca28926f2c10b0562001408a8ad312e637946f44def903e37b638c87769bd71c643bd4de99bce2b3c1dd8d5b1595379e6818d6708a222843e38de70f5e2bba6f3cab90ece09ba6f2c90f15ce378e35088cf157f2aa44f6c935148e1ba24d4c719103e1e5c3bc4973804600940ad8973125e26a44b6893515522afc4f68acf00b225bc49589c7004e369c56b83c906e9369e2248da69aef09a43c549ed9a06092c4f64d2986a6117c1f94abf921e23dc5738aff12f71a84467439394b2269202ac4e90f11001602a81d300022adc1c9838d0246259c48d897b030a060c56f82b102162bdc0028431078e359c567805907762b2c6bb8aef1ab6243c47b890d15ce2bfc579869b103e) (ReplayFast.packedGroup 6 0x3dae5348a329eaf02b40538b09011a146428d84bf09e53cce7998f5711453c2605580a91e113a6e05680ab1d353d5e4818f569ed31e5c6f78ecf119d3d5e79984ab015a02a403180671ead3d9e05680ab0fce20bc4424f65869a226a7b1c46f07053d8648787129ebf10c41d54f5d869e37da7adc3531bed3d663d1878a9eaf1a3c3898f55921e2de268ec7bb015a029c68e4f539562219c7a8ca8315013d3e1a7889a9e9b326c15e4f4b86a2226a7a4c7b71bad3d1e2dd860c9a7b1c9411f87a70ec128a65148d3d06e53d1625785d09e673ccc31b8b789e873af41ce4f41876e045407283391d1e0e7463e8a209e7f1edc4454f3d8f4e1d7279dc39d19a20e6a4a6c94d010d3ce641888e49e6f14f4290493d80c224f4507ca97141e148279ac84111bd3cce03180671e661a2a74dc81d1d353cce3188b789daf20bc76b4f31901a3a22797c4950a413cb6043894f14ea26340ff4f2b919e3b4c1ce4f2991e238d2527ca51149d3c9e0448b0901fa03dc09c4f258b7631c2791c8f716f127ce44c853519120fbc33346f38152029c31a89f289571bcc5bc88f709563c8631888a29e3f1f9c3af4e6991ee02ac0548e689e3b10044584f1b8b7a226a77dc0ad01563bea78ccda3148d3bf63f38831110d24ae4958a9d11593bee418888898ff004c63f89888de71bcc255808d01121b7c33486e08de71bcc77d8efd16fa2e0434a8e5c9e1f207c4654935815a02ac787492d8f2a2aa45578935125a2a6c53388ad0fd22dd43e187a9169a2dc473dc7191cf53c0e6798a9a9247223c3bc46f392463bec77e84ab0b761a5404680890de61b74328865316f2186c7814f1795523c565558a7a9e072d544868b7517022df44528f15115a2a6c49a8aa9119e3c0c218843718ee2d6278acb75011a022c3f387e916da1e8c3938f13909e1f72783c79511493c161a783f293e703f40b949239df62e0477e8b7d095616ec34a80ab01522c245628e5d0de62da449188b107f611fc2248b5908022d441a683851e0a226a491c38d160a02ac054809d161201940318ac515362a7449a892b1552292446588cf0dca1ba417e84311b9e073c23f8087129e248c4f98441078610bc1a68d671e0e226a788ccfd11613c3e44588890fce2074786c8ad1e1733f44654e5d815602a472e8a9b126a2aa44678f098862121a72ec0ab015239744584f07826a321a782c0f7190d3c0e05580a900ca018c46588cf103a207c2188b7108fe1cac3f2842f07c6226a780c6e911623bfe66d8a489dfb12ac04680890ce619f436e4efb80c6019c36086cb0d1e12ac5bc861b1d4d3be63dd8b6c9def05d43234ef586a60fc2759c0d71d653bce07b83889dd704bc6be4eb3895e17a270cc23319dd1bc670c89d08957019c03184ab0de21b04365868a8de33acc3788b751dd61f045bc4ef184661d22777c7d707f13bb631488a29dd71ff405680ab120e222a770c23f05513b5e05680ab11fe1ea444446f189563acc378806700c61a2c2e186511dae2d547708b789dc720744654ee19702214434a80ad014e02340458067158a189476e8b71109e207c7718b6d0f2e1c6477084d10a26134c3bb8a67125a3ba655788ca9dc3022c032872f1dc21f92773c27510c53b963958b709dc7022c03288030e4e1f8c770c89b06a60af276bcb810d2a3b5a76fc7e70e890f461e880869daf2de476b8b711dbb02b40538edb89d21ebc31285189daf207c4658aaf125a299c5bc8ed71a713b6607283749daf1e543dd87c716da2d3438c8ea184ae1de2378c6f10de63a826b7c25711261de46b78a889dab0e6c769caaf1da32a544ea4ecf955e3b3654a8a669d971ebc44f4ec9815a02ac3fe888a9d8f1cac3ee4ec58ffa22fa761c12f02e1341e05580a91a0d3ace255806700c61a4c35b86908957023404484ab1d661b7a255c06700c612ac34986bb0d213b060d586e89d7f019456282429d7b28d452889d8895723c405580a9090e122446e844f117612aa711ca2f153e2a22511ce2314453aee25484a30a293ae605680a7011a2c240338ac509e6134428a4eb38de23aca75bc34d1d6b1c9444d4eb396f20234044806700c6228c37986df11d61a4a758c3fb11613abe1ba89cd126324c45148e8e9c0338047474ead84660de2755c23306dd3aa6269851293db27b45164ea791d6228a752c84111c13a8e08a85fc9d43228c5bc4e9f9442045449a8a2d0bf93a4e7498372895722f40458065057a12aa74ec08b00ca238446f88bf117a12ac1ef82bc8957023403387e10fbe194425585369d371ff44434e99903a221274bc5a70ba13a5605580a71cb13a4e6d189c49d23172c0cd4e8f8b4e174a746c1fb0dd93a2e33688c09d1323b445f4e879a062d52742c6a111953a0e1a0839c98cb319452d4e81869a0e0a73fc5b1122d39f63f388c29cf7095c3bd4e798b5616b46414e7786a2007a654c3fb0705246654c89189237246c25a8ca89927324c0434e7581c20dca6cbc0e51b2d39ce3d987889ce324f40304e6f8c4a18f45b08b491a8b169c634c0e50ba524fe634893e991735143a24917922e322a736caa51cd7352c2e94e6988aa121a733c0e506e535ee2e18d7a94ef021c4168951148629da732ca97141d398e24f854909a1355e2de86609027241c7318d511026355a731c8c1117e1a1c1584e619162))) (q (q (ReplayFast.packedGroup 6 0x2c841328ffd1816317c5fd900318023f8c5328a9f153a2284600835307560a6c24083fb082a30247f0c7e9115d354e62f8bfb06a6369c6038b5d16420eac1328ffd181609a46018add03c604c400f8d530f2a22844b8cda702160d4c5908add121a243c7f08c0517fe2abc3cb86a1152a300451887290bfa25c47fc4d5398be2fec1a98da7180e2d7459083ab04ca3ff460582691806092c0858d53200724344878fe1180a2ffc557881f0d422a545188a670bfa3c56446877894c73c545315001890e12040de82129ffb23dc7fe4fff9bee3002643c5310959317e59083531b4e04d456e8c5f190d3ff647088e30b0a07c404d4ffb8f7e1d727fcc5af17f93fde48885a111113fd626085169fe7218c4578ff199b629f27f7c4cb0eb93fb6125810b07613fae1fc83f1036e32627f4c0871f3224da6fdc8111bf5281e54b8a069fcf21046014fe58e8e1d3438d84b89fc71c6440f87789fc3243448788f7180a2ffc6058e8512f6207c2188c031fbf09a41d54fdd868210dc1ea4fdb8b7a19cc4608d571fb3197c17381b719b201d27ebc4e70f1d06b65508a4b035a22c27eac43f0d66233a7e9c6870d0a01d27e8c6810d0601d27e7c69f0dda15842fc4fcd88de0eaa7e5c387070607040814fc988a604ac1d64fc78f862282544ca891125377e0208dde9f8b0ca441f88889f8700b401885e89f8318946ea4fbf8f6a1d927dec33b06722f427ddc5bb0c36179a7dcc55111793ebe23386d511c534de1198d371c313eae59e809a9f332a5c4a44d379a6e0dc2799c6311849388e4498e230bf13aa601680310bd53a9e420844f11d139de3798b7892d7021c08e894f14ea25aa699c33b06e128b62e88a259a861d2249ac45f07651bce73b8b75145a2dc46998b6d0f2e1c6451286f31e6624d43398b5d0b4e19b45b4808b158a02340338ea71702213c350881f1eda3aa42688c63116e228a7a0cf6b0bf134ce51286f3145a17bc05680a7161202346994a258de63ccc49a867316ba12ac51288eb11c610c46838e6916a22d547a0863d16913d863f68746944b24d44818a2d16e239dc5ba8b81103e3ccc49a866d16d21bcc350867316ba341c4658b51155e2a545128e6e9d9323ac46f4e77926a23fc3e08ec89cbb2a8445949359cee2dd47998f610cd22da45be86f309563e6449a889d19be2e043508e5c926b2df466f8b81121a1a8449a4fa991e6227a7ccce7716ea1bcc5168f610bde3d5e3e08f569cef28b45b884ab1f32207c7d48e769f331bcc5168b7116fa3d847d585ef1f5e34745b687190fd23e6475484af1f6f1d147daca5b152a3ece55088ac9f6339a45c04f99945a2dc438c86f31ec23eac2f78faf0eee299454f8a9d1f313ebe3ca8f569d5302b40538ea89f5b1e5c3a24f9996fa3d847d588ad0fd23e627d5c6311ec13ea647b8b809f4b0d341c24f61895602b4054806300ce3d843494f4d9cd22d52498c0e512622a9273bc81d103e237c5c04d338f76146c28c84c109e528b67998a2d19432b145848ca0945b3ccc7d286731e9a1ebc39586f30956226c51685350cce3e144f988b7114128b65ae8ac500ce13446998b551cee2d442d380ad014e146c28a863d1cde134c5a48a21022a2aac51685fe9cef2b145848e769f4b3e943d7806300ce37143494f4d8f5e3e945b4872b1e661bcc0458065158a2c247d48b7d0ce6200c5ae875d0b4e12bc2e88a2115562aa47a6881d10823a145c04f4d8e5632847a64fa99f4a018c03388ab1a3a1a4a7d3c8411f4134763188d1c9f4b12ac05680a91ec318dc7b04fa3952a28927c5c3ef11353c9e6a187449c872a5452d49719942226a379cb6116f21894379492d952a25c2379cb791a921bcc5bc8b6100c6019c30d86210d251bce7218b7900ca018c379892d1e4e10bc7c58f9b17013e7647b88e29f3723dc4514f8b815602a40458089118e11a423f4f279e6612ac5b085c30c1a02ac0548ac51612326c252866707ca0fac23f492d9e662de45be8e4309562d842e1860f0de62b14584892d0252321a496cb5516a20ce42e1860f0216022c0448065158a2c245a48139076e032c4968b811f360e744e989db153e27ec54e8ab51e3a22b445888cd16b21f9c1fd881d1f163d32496c5c30c1e032c7d146f39e663e745bc84ab16c2170c3078e4301122c243798f270272396c2f480cb125a2e047d1c89b0cce1f547d0c8f711bd24b62e1860f01962d544968f9b886210dc7cd8b58925b170c3068b55125a3e7e48688a29f370fe444d87db0ccd24b65be84d31f3623344528387125a1d645b64f9d89562de405680a900c6019c7b086929f372dd42e1881f1f0e2dc42778f7c9c872de42558f9b0dc6243c7214f9b96fa2d845bc8f330b8612ac03180670d26186c7cd860c9de31c643cc8ef09f37186c451890d1e0e39a45c08edd16ea134c5b88f971f3334745b64f978fd237bc7cacf0311593c9630c8f249f27187c38941ad835a1ba27c8c9fb13b53e3e393875c9e9b226c3ee87df0a6a3d327c6c8fb11bd3e2e33387db07ed3e263ed83f89f0f207c7724f858112018c7c1c0d1033534ce5628b091a653e062e1889a9eff0d4c44d4f7d958a2c2473b889a9ef70cdc6564f7991fa1c4a7bbc7bf054d3dd65328f738fd224aa7b8c0cb07e53cce7998b78990f321c44d4f6f84660dd27b6c5f90eee) (ReplayFast.packedGroup 6 0x2abc54a8a310d42229431e8b8b1d4616946568897069e41445de5053809605ca828c3390c4a18f45fd8b8b0d423a1408a83b7155e2a544ea8a31073e180412584d30f1d1dbe09e8b5d15ba300c3b790530826104403a8c070f2a414460283330b3a1ffc44550518f2e4142829c76f09020ccc829476f980e25c45e98c030f3e04f43ca88f7121a243c6058c0517fe1e5c6008d39200a2fec5de86a11d0a2abc54a89d514621dbc45250598f9e1d7a3b7c3390c7a2e2c1db81150c021dbc1cf5057900a1d9282acd91180d414e602813d18061e5c6039051a00e3002815c4cb1c8d409e3e9866493932a544e450198d562ff2536c1b309051e7e3cf8d5b180d1e7e3cf8c05121a301a3cfc81d027a1e7c19384792032302c40f8c030e5629b2554c4c1095929b63ca8b2116ba2b743c484e709c640aa4a4c80509961d923cfd051082a302409e8853081e2ef41fd9019181622bc54d8aab15522094413897117a62d6c58f8c07121e2ffc81d808712922a5c536879e9e2f20143ee85490eb91e7e40f8c07027a1e54139879f1e2e1cc48138bfaa0a3207480c8c0b103e300c395813d0f2a2c845ae8add08fe1e2c3c4826709ce138c04d8c9b03c20fca827c1ed07e541363ff880100e9412e63d88bea0930ae41f8493f904a209c49f88ac9f333e64043493fa07640fc49f50478a4e1f72822c6bb11c5410e34a88e2a0831b04471503f881222c281ec2fd05f60e6a81dc43f19d71a9c467493f927e33aa81cc72b0f2540de070840906e540d611e82b905d140ae04d8c9b20560fca4a2c06114862512819c6ab206316bc2fc502f911a1d12816c1c30e1940ae0c9801ea03f220c2a98888a02b2a045418a4ca01b079c2434fff99b628ba7fec62111453fa63de88a494071c6460049c1891a27021c9c4e90f660e4a48cc919002527064318861063a15044e084b91486280a18ac2bb0629323e18e8061191e26f2701ce0307e128065498a009e2f207440f8c0309d20e4a4ffca9913fd35d620a88be827b301c09e8d5a99ef2a5451885fc93a31f1c4e7c63d114d25d63e38dc28eeb03140da81068a17012c0b4413d827a25c45e98fff0eea27446008727180e40145de87bf0666301423e831711ee240c4878791114a302c6048bff171625d44e7829d0a161d824bac29512ea1f9c393875e939f1efc5ad8adb163e0a941138cf718061c943c5878f103a13dc70889ce99ef0edc08a86a10672207c7428aaf152a27244ea8a3115160dd41cf839d0c0233dc06c843f09b231b24e8c775027a25c45e98fff202a274460349db89a61e224e8c333180a11f418b827311ee240c4878c0b18122ffc7fe87e918061e445c58975139e2074395878a939f3a144e3cf1710c525d608a824b052a362c5de8339076e0e7c49589d28f23012c31e81708eeb25c45e98fff16ba2b748069005177a25d41fd84150826104460480750996301c19c87bf11ee243c4528c0b17fe18f45c58115076e2744281877504960a5c1cf876513a61f9c80f47758d420ce4151822706e2273c4e389fb153e28dc55a89d30c023a141cf8775103a1e424e8c33905520a9c113824b06e235d41cf497592e22f4c8069005177a3ffc23f81f7180e0ce43df827316b62b6c58f88f7121a243c4528c0b180a2ffc31e8b8b022a0edc4e8839f04960a9c022850302b225d45288ab31d0a207440f87918f22300a4e8c1150d4227444ed8aab13f6291c4b68ab50dda05647428fd50b1601244138fe8a01b3ffc80a900d07f6103c20a8bbd1812409c6035029822a2e2a813c97117a60ce4600890d1b8630145c587e9022a0edc4578aa1152a27244ea8371073e089c12582a2a01b4034603502390861e22806c47f180240544b88bd31ffe09cc5908b5d15ba23dc486890f1b86302c6028d531ffa300c8069022a04b3444751500d88fe354c80683f5112e226464d88a509c6142c3c487d90959408e56e82a907ea31dc15c8248a03b012c28d413d92e240743df8fff180e2c842f788a50c7a04f41ab80cf1bed407680e847916423ffc2f789711ee204f480a8dc3180d407680a8fff0bde4074603502187f6407e54f8a9d115d4076600810b12e22f4c5908add121a240c6028c090fd2370c5c5813d027e032c0f18c7708fe2ef41fd841106720edc457824915420a8c54a824b13aa0e7a80dc2d707e13ff640f8b5b15b6240c4878c0917fe1fa47428aaf155a2ac47fe8a95153e2a0c5008a5b14ce2a745408a9319de3f8c4578863137e0974166831ca03323dc6035017908223a280ac7c7180d404e40e8392a023096c39087789c13166c38644459042208c0438e090889403e3e38d78a01b0fcc6a9847ea0170d3c1f8500989821d72802c23f1b153dc61ab8f709fff3ffc603500389c21832800c6cb11d13ffe6a68bfa9ffb207c38c8aaf15622a545418a5b14ce2a043a28def10c2150424684b89aa707840d9821298bf12bc2c4851292e30d4c5ae83ab04d2300c6038d5320061e544b89007114e30043cb8c050c6e18f4199900092e3400c62f8bfb06a60eac1348c0316ba2c846d38265180e3ff46058add121a25c4602801f0f2e033c7ff500398be2fec1a98da7180e2d7459083ab04ca3ff460582691806092c0859003200e40147e38c04a00f1ef4450500586a6369c08583ab049609a46018c0716ba)) (q (ReplayFast.packedGroup 6 0x42262648512a10f12fc289508583e20502841c72d0f1142063ce8c3aa0ff09141c5507d8bd2179c2aa868f037e41ee2868172a0f32be45bc807498ab16f439384c70a6a17ac3ee8abd0cca201462a5077802a0d6283acbb317ea2f2c72a8c3aa0e71cbc00f5071a0da1a3c2f1506f8062131c6f7506d8bd2070c2f1506b86a2170444d4b1d895619c458e5069826a0eb2833c33505c2419616a87dea0c7127c2618b3896330d4458c50619e3a22b43f48bc4a02b1e2c28087929cab10043f48b251c9b37944574def86b200fc02083b09b6b199459c8d3780e2066a5a2c02f005a0e2a5a0c04300821e4a59ec5f5073d2ce63ee8abd10352cd655c876296631c9c596c7df16532ae43af4b25846633e2590c5bd0bd2179c2aa8b1d8ca219d455e8074963303dc58ac387070a0b8c1224b118c622c363d788a4961314d42564b078c62374a55ec7dd05b61f9255cc2d704852aae1188cee953f1bac80a886895331e6469b4a979212395254ac72d1c992a4e47a8ffc95231e5c6f7401f95ea007a546cae115192a2e56e8a8a95132b545444a8795fa2a1a541cae9150529d657c8a7494ab2c0452a4a5395a2294a528cac914a1290e5788a42947f2bb451f4a3b959a28ea51ccad9147128d65728a34951f11246da409b958a026a50fcac5143d28565618a14807b00ac01e4033957600ca4fcc02113f109260178248809b00ac0264047813e011a024c09f0091011e01a8046809300d4024409b957a026a00dc01b0135006600c809a803f2ce400f4a8d964a007a545cb21003d2a2658c801e950f2d0400f4a83965a007a53acb3d003d29565a2801e94a72c5400f4a51961a007a521cb35003d28fe598801e94772c4400f4a39963a007a51acb29003d287e584801e942b2c1c00f40918122007a047c08f003d010e021801e8083010400f403d807a007a019c033003d27e655c801e8127024c00f403f807e007a030c9f900c1004e4fc801293ef27e44fb40879486021a492ca431249263e521898e928729d44a1492794ea249a490ca751241284653a8a14923b2a4c48e4999952626624b4ca9312d12586549896092772a4c49d472395321c8a4fdca99142126be54c89ae92bf2a644af49f1952e27c24d6ca971359259654b8964930f2a544c34959952a25624f5ca9f1511256e54f895a81832a7c06049e5953e28ea4e1ca9f13c926165558984928f2aac4a349b9955628e217fc9fb05fd06c64fd81b092a327ec4a849b793f627aa4bbc9fb12ed077e52881de929f29444a7499594a228fa4c9ca5114690b4e54182d2844b2a0c11248939522224a4c8ca8f1125261e5458892930b2a1c4494983951a224a391ca530e45260652a87228b73287c2dc434b93860d2a17fc9b905fd0b4e4db82d2844b2654112495b932208924acc9930449077e4c381de92af26140ef41b1930606c24aac981036103064ab80c092a3256c060494f92b203024a3c9550181021e4a880869287253c0434061928e01824a0c94100c1249e4a180608027249c0094925924a004a490c9210025247648e80129f2f1e5c7cb4445903e1112726c01b1c99334601b8cd098db00e46364e5180863942722c9071c89245601389149e2f1c9c78b4f578c623d5a74ec8eb1d3936a61a78da89c331e6470c4e579212395a672c04319c9047e01b811e863f028c18f4ce38e56338a190c0a3064107fe05081fe8403028410040eb804a03aa18ec0a3063908de01382368473009c11c4123806e048a08ec0370239098601c826084bf00e412f42638072098a26dc03b09b5137601d84dc897700a425d44b9805212e22c7c0a50b1d011e01180468b2302942c8404980460122074c02501d1417e3dd8d3884930b5c1244d75920635d2683c9031a0d3a563d88e949c9300c47244e5b807e396a279c04309e5168e05685a2820300b40804105805a0412081c02d0205041e0168106866b02ac19a404d807a0132109c0a9042533860218ce0827300fc09c413b807e04ea09fc03f027d09b6020826c828300fc0a04109805a0422138c04104e109be020826e89a300c4268505d805e0922122c02f0489091e0178246848700bc1214d538152354a3bac02d0ee9398e0188e62922b1c6438f8721002608e448a8a97132d416e34b85af1d4618f45c5505586a63f7a828c04b02e1408e299865e9937164c2894a9d882a3a2a540c4f10f25299e29987dc946316142bb88889383220c2bc888a827b301c6ad813d180d24fe299872b10861f7209ec9c1027a11245e9844f18162c845ae844b089a026c2188b5b15b62c7c56e890d1206243c6028c0917fe299c3929005177a24fc54a8a311502134c27884ed17f6326c350889b0b4a17e2540c7b1204524fe5508aaf127e2332533c90f17fe04f42278c0b121a30144818c09138230043f487b1086234e45fd8e0d12f527064e08c0694b714cc2c349d58b8618324e0cc03027a11245e9844f181610c41398b5b15b624344818c051812207c4668aaf155a2ac454a8a9f1506296c4ea8a67153a2a044e08c010f7a40144528bbd067234e431e8bfb17163f8e1db8cc29383207c3cb8fe30e321fa46778def04ba1d1445782cd13811dbe37386ec827b1dbc09e905492e306fc345479f8c3e183209ecc0711ee243c605879f17fe25c45e9813d0f2a1dbc69c8bfb1d0a) (q (ReplayFast.packedGroup 6 0x12d407380df2229434e86590d31816300456d8bfd17f62ef446785af06762abc5568e15130e279438c871b0e3a191c322818121f217e2869d0cb21a6304460d8c0d177e233c2d490f51559434e2d390d31852307c5718b2716c62ea45e088cf04662ab487890eea1a7169c8698aeb165e2f1461f833b119e2abc5568fa31c2a261c4f285d11d1e17e424c86450a7a037c88850d38b4e434c5e78acf1626233c5578aad1f4638544f285d11d1e17e42fe8645096e12d40589112a1a7434c4678c3521b62eda869c33b0b4e2abc5568fa31c2a261c4f28d0f0bf219142b391028297435c47190cb02962fb45f38bf915ae2c6c5ab8bef17762fac5f485a91bce34ec4f285d11d1e191c32284b501ce037c88a89931b462acc52388cf11961ba40e7856b05fa434c0c151158bf217f488481d313d6060c19e891d12f9379e5f38bed17d616a45ab8b1b145e292455685f90bfa1b9437488cf119615840e682fd1252250c5068a1d12fe3cbc3238a3d1f4617446f384b7103e1642797c1cd017206940c14de797ce2fac2d485d1096a137242ec17b02fe28bc52486e50dd214ec2af81ff1bce26242fd8e651e5d052e865814b179e2ef45e28acf16262d3c5e08bbf0b52217469d89e50ba2191c32284b7096a05fc0c091130bf2264c55988cf119610e41e6856b18ce27ac38e8918a227159c88489eb221b0d1c87451098e321c7487c485d977a2f0c5df85a9145e292455685fd0dd2426c08581f722122ee20a5c33b2196052c6058c0117f630245fe85af163e2d6c56d885d13ca27ac38c871b0e3a191c322817f0302246487c85f913262acc46788cb087215ac6334971917a23042148c7a90bb2ff42d78add16ba28bc55685f90bfa426c269810b12e22f4a0a5c33b219621745758bad165e2dac6158c3f1822307c2d7814b1a7627944f585d11d1e191c322849301ca037c0bf853d221a17e4888c567221f12ec4fe8a07122e1c8426e510d9326368c5598a47119e10e486a510b887225aa866c9691299052e2d78b6b165e26945178a49155a17f437488cf2136042c0fb81cd08722f6c86a84870776052c45083b1062e1e54125829090bb0cec865885d0b5243345db910b13d61c648798baea2172eac5d385a9145e292455685fd0dd2426c08581f71742442624388a107620c0c3d7826ea20f426c882c9eb155943362d490cb219a436c61a8c3315d22da487d8a2f155a17e42fe909b09a6042c5ec8971875a225c44c83551bde44046a888c112e2120a880ccd9095a155c2aa88bca1f70cec4f5871921e630b2876c33b06ea43b469950db8b520cec87d8a2f149217e42fe86e50dd2158400081cd21b60ed41dd8de70c8e28f47d19103130d379e0e6817b030207fc6f3811ca1b702942b0803b046616a4880871b0e3a440c5108a2b1372355432386451a6605ec0c0853b21b5440e38e871b0e3200ec74780df21ed440605282330b520cec4c38991112628f46a58d550c8e19147478d3302f614ec07283fd21ff07fc87ec927131943ee2d4833b1a7627944f58d0f0ba23a3c32386450e321c6c38e84b701ce039406f817f21f217e46d18a470dca1ba42af8a1183fe1484508898ca1f300ec2b390f789ba004c50650cd846616a45708c1b18322d845af8b23181e43d45248aad119e10ec21c90d50776433287ac33b13d61c6460990f38f5e228242ed0cb185230745d48c27181a2174878c3bb1a5a2e3a42ec5a704662d945728b63164e2b8c87789a5145e292455685f90bfa426c46788cb02162f5c21d84390ade24a445083b1143a1e54125828b062e121c24081f71aa21bb429c885d0b2143be19d8d3b1b0627ac1ba8d330e361c74876c0e701be0ff448b8e7121d712dc2e850e98a42247450950d791c6435a873cbc321cb2f0434b8bbea1c72ffc5fe869717f5438638c90dd0d2e437e4208c2ca1bb21046094eaf81ca3aba86bcc512196435a868c71b21a1436e1fe8c82a1af301c57b8af916f230c45d98b3b16ee30ec6128bf5189e305c5e585a90676435c5578aad15663e8c4c389e5149e174c38d871d0c8e1ba405981a701ca245c0bf90d9931207fa86bc33b0b5208cc46788cb087610e486683bb21aa292c5248fa31c2a261c4f285d30bf21c6c38e8647016615bc63550d58b521b943748dcf128626340ff81a50356191c2e98fa31479433646790d5149629244e489e5219a34ca86ac8cf087210ec19d86e50dd2373c0fb8c67090627ec1fd8d511a6614e44e289b9130a191438d8520a1a70e5463350d18e3a31aa867c5af0bf943361e38646a197432c8668c1d0d56303a866c69b0d423032865cc3518361a5c61450c986820e6a863c2b70fc1431636986d50035430e2bb85810a31430685384a90c2142fe57b8c3116762ddc6248b990dd21b940fe81fb217b16342c58c92a17703fc85cc423070942de08a8600a16b079c10950b397c22fd484d8c50a16341343ee50af897e17aa856c0990afa42ae3f28abd057942a63d58788a14f010c01f8610a14b2e2484d8b86a147160427950a183da066a84fc72d2125427604680890dbd426e21b88ce9cf730fc5db8c471cf62f9284cc585109e425e04a86de8db700bc01683868daf1b6c04b86d6a12b07c430850938126023c36f509190e221d43ee508f8b7e1cbc44d508d83e204ea845cebd073d) (ReplayFast.packedGroup 6 0x30928b3c3751a7e17628b2c8cf08620f0c6fa8c0715f242cc8b08b99025e0eb41d8889906aa010431391638c22183c27784eb0dba025413751618b520cec1dd80e518d2288451589b91aaa191c1e38372a2bf0eec6a0c0e51a8231a2898cab3149e2ab44f28aaf1f460cec1e18df5180e2bdc59d8c250b521a6c4c38c690c8e191438b817b030205fc28e8de1187644c440188bf0fc60b648aec30d0579378624d871d1232004c4c58a1703fe1bac29d8de09af31eec6bc515b8b5616b448b4c7f98fe07fa8acc7951af145565da91551765455e097816ca2ab2ea434d8ba50b522c3c5658b4b0676455451089b91a5e26143238645119e232c0c0817f093610e440e856b226225345d6871d1239455645186290ba603945c151538b6e24728a8c68718f51fe63fc806114e1453e5b78b3319254536119914b94b2360c3a48eb306e945262dd861d228f04bc30751458b6a27aa8a1c1ff0ddd44be12a825118d544568979114a2831c9c3fd8f48a27f3c9469080550b0a07c436e513d895e44ee3b091398eba0b941215137825e0eb289ac3fd045e0dc2899ca0713f944be6bf814aa1bb200c86e8fd3117944962db85b502fe31aa86ec8190e4e22fc17182d90ec61f7c3f184c70afe394a49ec9870c8a191c38f853b0abe05ec49e414b8296449486e9123189d437e2d38aaf15663e8c70a90df130d43768978c51225e305c89790cb17963094618833b0e6244cc2d78aaf15663e8c70a8987149e17e42fe803b00024374603513391962074898c72710061f7445e88bf19b244a2897c7bb225544b62ea8375095e089c723512b8e4e200c45e88bf0eba1554894c1c50d15449e68888caa24b052c88a91238f762282890d09b086e0ed412b8ed32191447e21b839ca23b27ac88dcaad119544667518bdea22f200c3ae485d8e4a1e8c3c4414b8dae0f0c0a5885d187a2bb45b68de690bb1b5c1e1814b10ba445687d8c4ea22710ec21c8c92a21f225c1d650fb95f22de46f3485da19621745708c1916c2379a5b2c1450dd1217642e8ae516ca379c61350f58f5222827f3c341220921767f3885d21ea2f3287cc10b075943d65a88ad11bcd438e0c08c8290bb21745da8acd169a379a42ec33b0b5e21748718c5312f62abc87a8986a1c70cec2d790f913d62ab487150f9a1ea438e46790e2a1eb1c7438d87190b5e2abc5568e1513ca17e42fe86470c8a00040c090f892bb18d4451485d867616bc4ae8985132227ac52389c5132626542fe8233067616bc32386450dd20f1c1bb8d33028a0ed442e50ed92c225024aec71912ba439e5888c4492bb1c7438d8233067616bc2e690e71b062794323817b03020f1c1bb8d33004a0eec45180eb0c6a25745858916a1cf1c6c38c85af145e292455685f90bfa076486983d121c72c045c08de687a300ec21c88cb0ade0f4426e50d3814a02843764fe798662ba45b48de792e21a1c3428d0f98f6337e6a888be8297052c2188d0f1bce2e8c5f78bbb17ee2fd45f58bed17d21a5c5f385a91d9220741898fe719be21044238bf317e21e748698f6d09ae13645ab8b1b15ae2d645178a4914ca17f43748779039a095412b825118ce2f4448c8467015e438600d8a38a1a734ec2e980e51a5a2e227f3c71910822fc26f3cfe721c6434c6f38c2518621a5c60b50d39856304434b8c1e9bcf439c19d8de71832303476485a921c2261451090f49bcf0cec21885a71bce1a5c5718b2716c62ea4613823321d9379e19d8431165630cc5738b67175643ec764823313a6379c4c28a21138a174422a84b521a5436e5b2801b003228d27f3cfe721b630ea86fca4f0bf2437682d86e4a1b7301c60b8c311796309486d8bb29fcf3f9c6008c3d15d62cbc6158bc51822307c764833b0b4e437c69d89e513d6174c2e886450936037c29e910f0bf2368c52386e50abe4372888c4bb00262812887c5d10a7a174c06f849b165e2bac2b390dca1bf169c19d8a2f149217e4372856121be26144c88a21132a1744322848d0a82443625d8a0f941e27f286fc6e50ac22cbc575849920b628844dc86470c8a060429d90dda1ba1c8487450dd908230da82dc4990ac2174c2e880df0a82443a7f3d0dd17fe2ff45fd8bbd181216bc19d8ec91fce26444c9845517a6416c4514fe78e323f9a86ed0df183230345df8ec90b520cec87a8a21130a1c6486e50f58ba603946968b8ca1bf10c42d390df15c62c9c5b18ba91782309c119833b21db3b2487a8985112628844e285d108aa12d45eb83b521da093c7c8839aa1eb1c644208c20a1bf169c86f90f5179a3b24889910d13d60d047948bb8a21b2c4c56785a7145e29242fc85fd0dca1ba42b091111442352c4dc86470c8a060424a853b221a2642889c71910822f1a888c5d3028a34b45c250f58b4e0cec86d8bb51d9244444c88d4b21e9444638c8841175d43d62d385d321e303946968b82a1bf169c2188b2b18662b9c5b38bab17863b24119833b21f6274c51785f91bce26444498d4b132a35543228455092a434e5ec83b50736093c8764de78e32437a687d0cb1bce434c62888cf155e2ab47d18e15184a30ec60b85af0bf217f460389e51a1e174c32285d10162125429e803b2225435e19d89ea9bcf432c5f38bf915ae2c6c5f78bbb17d62fa44678de70b522abc69d89e51c2a3a5c74786470c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc7df8f0913a53efe1ce903d219a047a784c9c307aa45f41e94e9b9b9e1b9203ec07d23360eec74d8d2d16913a6e8cd83bb1e123a6a7c3c49907a13a6e45f88bd084e3a6a7c2c63d17253c267208db918f53a6e64f8db99a5a2b2203ed19b078601f47df8db90d2a1a8478490ef0de63a6c5b08b750b863e1c3308f85113543be19d91850fce46ec5708eed159203948af8375111a272c66287470f3a3f0457a4f09917a1bcc8d54db9a33646b48c28db90de63c2446088cf07f62abc4e48d329b73466c8d687e7067636e446083fb153243cc4b84db9a33646b46dc88cf086222ec87785a7090612040fb82e10dd2327c524802115762b0c8aa50ef919e10c445091b7114536e63f38e4106762abc5568ab31c8627245278d2706ea03946dc8747111a434c8778abb18f546b645f88bd07f6109c3798d33193e272c4e289cd1b2a368c6978a4f119e426c2188ad511421e5437481f7090e0c5c145824b0762042c8cf91aaa34f1cac3ef51a38c4a3b2a7dfc2270466461445f88bd084e1bcc64f803115da1d947df87a315ea207c5785185a36246148dd407da33601f434a86a70d42469c8d188cd08623c248d688a1114646e445f88bd236a109c0178c9ea35b46ac3f391ad1396331470c91bd21e743cc57851bda35646ee7208c7aa35b0cec699837507f60394460848105c246bc64f51ab917e22f42138c9f1bea2b828d1c33b155e2ac44e48f511a4e445489a8d3307f6230445f86f30cf246ac8d691a2a3572abc4e48d3307f622fc3f388c10de6390c33c833b06ea349c5568c7b15762b0c8d551a780fa1a8434a919b044e08cc8d388cd08623c2445088a3236a46e68db91b90f762bb28dcce3f1fb2170c60851b79c8222ec241848105c221dc19a8c9f012a2b843148212a36b22fc45e8427193e00c457691b38e4e1d8a8d3d19b045e08cc013807d0d421a9c34a833b155e2ab455889c913863d4488a91a7235a39048d186f316c223042e183fb0cc205d478483d49c8319e472051ad8fce2aec5618aed15c2203457a91592341468e71f91a322b230428d3c8bf117a0fec21386f306e6327c4e7c0e5235d01f68cd833b11962abc5568e431392349c89a89cf00ee01f48d38d3306ea0fec07288c1117e1bcc3f391ab21be46b471f91af95c23bb456451ad97263bb460851ab81ca36e43a3888d21dd469e21d88cb00fa0cec5598a4f155a270c1138233235a469c46083fb07aa072e0e586e8a34f08cc19d88cb155e27246938ab11ea21bcc33c90df23561f9c8d78e3f101a00ac01891a6a35f2bb463d51ad917a1bcc8d651a98b1a1baa4e7d19b11962abc4e491150676349c4e78f09235234cc1ba83fb118222fc33c91aea353232c55789c91a4e2ac47a88227046646b445087952352230421491a32363200c57651a98cf246a28d6c8bf117a109c64f803115da1eec3b249cf8c82466c4658aaf155a270c4e49115067646c41fd8d3306e60f5411980df01ca06144be84270852273c3798b6d100622f24e7c233155e272488a833b1a4e2ac47a891ad139e46ca8d6c2290466089c55789c90676349c0188abb15da24742d58987235a1c5c3b151b3a346327c45e51b1a336232c55789c9222a0cec69388c1117e1bcc33c91ad06ea46be8d591ae939f1e5471f89cf172536e63ce8799236239145648af10c7a36e28d8cb97188218f476551af81ca1f9c5598a4f155e390c8d4874d096e434c87f86e8a35b2abc4e491150676349c11991a923571e5445051a98fce2ac47a891a3005600c455d8aed21be20348d3cae115ea21842c487bb234b189428d51a38fce0ac471f8b2f16d630e48d0c86310c20c6485e519f8b4e17f28cec5a7130d466e5668b4d1a1d445619d83ff01ce0dca84ec14b213a4454627519983ce12128cbc01b003201028cac373034e0f528c9c395135e0acc1ec9191816606128c5c7250ff6462a8c7c727100e1d8a8c6c72523171e843af51899e4a311288ad0fb2229461e3f5858d10c146164018b6ca2ff08cc3a6509d829642748bf5183a24630f28bfcf21181142761e1909d17023f6c605509da13a44528bec2f715813f6646088bd1fb2198288acadd16ba343e4b886770cf2343a84ec33b07863f6c6bf867311820fec5b0909d1aae3c240ba897b23060f527edc673118222f417385bd1d523f6c88a81c100ea336433280c5214144562de86731af318c42f3414b829635e46fa8bca9af335e488a8c30a2631c7c3908c6aa22b44546bc8bff183a16a45d58c33029645fc8be8c2b1dda2e4407291311cd739ac4e65131867644c28c1c9b7156945f65d59183139a352c634917ca30708cc8bf833b06ea4606072917ca2ff0eec8bec8a30c522e428bdc8a1119645e63d187b522ef30b440f8c2ea26345dc1b94d79a22a052c8988c291af231428bbc3fb1a3145d64018762a2ab08cc8774d79981616a45db91551af230fa8b4c5a9067635046348229045e288469d89b9130a292432386450dca05ec0c0849b0a76320a8aac33b0466457c7768b9ca26344540a5913122a944d619d9134a2cb0dd42e7c88d0b9e1d22898d1311812309c627869b22d2233c8b09164a2d316a45578fa318d245967768b9aa26344c48b2869b22d145ce40f8c72a2e3124c25d516f845208bc73c516d8f76227a8b5c4d3152145968b291699bea) (ReplayFast.packedGroup 6 0x94011800502ad48d658f895d161548ce7768bfaa4632f4c5c5920b17f548be5508f1ca44f2ddc78e8aa113922a945278a9b1a5e34c4913522d899a1d92915c12f02dd48a621c843b067610043529222a44f100419d8373086e2f84913903703562e648da86e8a44f1004699822906760dcc89a86411676489621c843b067610042589223a326319a910c4cd0bd5487e4e68dd902ad487626685e2a43708a464152198b6602e42fe5217898e178a4fac22104c526ce131828a888f0cec89a8373124e02cc4bf81848397190419d807d080226cc61a8aff16862dfc5db8f1d15422a6c5528fa31c2a34c45279215076a0eec6288b9d1dda306c2d38e971d1e329c4c3849301ce111c1ea83d3044624744be81850d46072a223c44703ba263e0e786e8888f3a3c0738e970926329c2d3833b088e0bd41ec818512fa25e44b4891d1312047438e81ff0bfe416c3774447888e27d44c780871f9f07fc7e752159e3a2a844e48fa3067610046998373164a314411380e5187e2e747768c1b0b4e3a5c904c987095e460638b90f18f761d824d9c07d21e226cc5d58c31241246041dd8b911dda303c3599212a3034604909d207119d460619d840103ae1acc1ea8c0f13ce27248c08372a41330c49049213104e20ac61790f51859484e90388cc9e3f0cec200882710560bdc6178c2d07a61cac3d489e7136e27245538d33164a22bc1138f1f185548266188bab16ce2cac320920907762e447768c0f0b4e481c5958b67080236ec4a1808712fe26d478e921186762a8454d89c9130e34c41ea83d304460acc02d822f030a483e06f8376a41348046dd9207955a481666d8f1ca40310044a1897f1e3a0cec5508a9b139234c490283d493670cec2008f1d153634c469783d507a6233446782f7240e3c7454d8d2f119e1a9435388cd08020cec69883d305ee0f5455089c91f4619046ed8ca713662d2c587894318ce25fc0c280e706ee174c10b91da93673e8c65388cf0d4a1a9c34a88cd05ee25ec4e48641067626cc1da83bb24122d1c5859200a41348247768bd4a41b039c1bb5209994e1904904920b16be48064a18c6712fe4802905c5c30c52451a904ceed164526ce46786a7119a0bdc4e486411a6644d490282291365481e35286a71766480e3209202a40b0cec88a837301be0612901cf1d154227247d1833b0802376c59d8b7718ce0e546539201830a47f607391fb86ee174c8f8c22923b5329e2d68ca6a1e301f48f890f1175647ec1dd91fca3ff29a44c151fd9a5a2e428fdcbab067610048fd8b9101ca0dcc4e289cd1aaa352c55388af0fce47f42d389850baa1c5c257873718561eec3ae51fd981e417c6158e55185e392c6ea51fb9756473461591f9964a47de6aa8aa71e3936c63588db0a2b315bc2fc4e178d62385c6fc50f1887210dc21d84011e3a2a8454d8aa51f4627246978a4f22b243c48facb0f15962d2c19d84b11f32319c4ee83bf01ca31a41bb8e8f23b62e9c116905f175943c619d90f106e545668fa83bb1e3a2a945278a9b1a5e2a844e48fa31c8610e421d833b0802376c2588d2d168e2c2c7cc8c671312448c5c9823306ee039c06f81ff23c61ba44c386a10b9e45645c651f59e3a2a945278a9b1a5e2a8470a89c91f4610e421d833b0802349c6999115226a0dcc11480df01ca47d435085a70bfa434c01b8e9aa3eb47d47768b2316be3a6a8facb4716163a6a8f8cbb323e230c28f9c2b307b147c621c8437087610c445583c31e3a2a6c5528d2f149e474c1dd8b3b16ee2f845cc91b50acb1ba446586e503ee159424184871f320b7c4c4842f034607fa8dac6950d4246d460b51d39e3a2a945278a9b1a5e2a844e48fa3087210ec19d84011a66445489a8d2706e608a406f8b3b16ee3a6e0a584b18d4a3a6a0a5cf990962319a03ec14b00fa474a8f7d0bd0dc947b65e4881f178d206646088bf1032327a8f5c7ab00a9474e8e98bcca3d3038c06d84b19ce212c448c51e789d218528f2c2c507b1246e8f189850e920d1c48d51e38e3a1c6c48c51d396a22b44687509d8d42467a03ec14b00fa427461951cf8e4e473a8c1c7b7110542765b48ae91a1d01f684e807d176a314c8e991831735478663491db8b5616b448c518381ca0cec1dd8c4f23060dcc4e28d2f23b5477e0eb81fd030a16b48af51dd8172048a8edc8a1114618943d787c11832311462591d58d423c3a8c1d18323a94766812897aa3af12bc3b051d58776039419d8375139a37644e28d2f139636541fd91d512f637d460c51d5886210dc5f188a10902120c3ca831703ee0a2c7f68154a21710ec88551d39a5a313a8e8c9c51b0634bc4bd88cf18321a542e186290c1e47140978be2a30708cc8c151c593a62ab41ce88cf1ad3042c6b4407da13a052c03e91c4a39f200c3af51cd8c7a45b28e5c5a7183547265148e8ea38f261452b8746a38b2e045808d0ea3870d5452a51bb825e46fa03ec07d237547062e191bd0c2a1b248cb51bf8c4e13a430851bd89e2465a8ddcb7915f2343a8dcc09f01460a4a8dbc2af07b146d62e190eea35b05d433051ab87a6466e15587de85e30bc417d828aa30b17648ad84b71ce143ce7cc8e71096e1762877c12f219b189c30744b18b5612c42e84f0986762cec5bb8f09138a31f4698839d1f7e02e41ea4f09867644541b980df1676)) (q (ReplayFast.packedGroup 6 0x47a48f1822b0e9515965a78b13170a3bb45df86a10ac945ee21c843b08622d3c5898acf078622c445683fb080610143f38483090207dc5658c9118ce1a943748a471a5e232c6fc881d104a2f1c5e4872b0fbe0cc419582bc95971fcc3f78bc524922f220e5c07d03962b2c8bd52258a3e191290ac583109d45ee5db917b181649745db8f1d154227245928c3f224631428bdcf1d154a293c54d89b915423e8c6148c35067648542d483bb130e31445ce922514231914323817b02fe126c372855f14212b2e0e583c300fa22ac565917b17562d2c5878ba90d36498478e8431087610e45508a9b154a3e8c70a8d2f149e48d45d28bb312ba2e0c451861b0dd22e9c0a690cea46b1a6c2d48c690ac945ee56581cb00fa0eec8bd923b186248d45c8523ba4c230945c79235a44a484a8bdcacb0776072c19d807d087610e491a8b2b15ce2d9c60e8c31172225749128bff0b523c745508a9b130e26e469786450c8e232c2b5818118ce478c8bd8c2aa46b2b2c1dd83b5039601f493185cd2476490491a8f1d154a293c54d8d2f087210ec21888ab0786434c2b2524195960ed41dd807d0396498c91d8439087610c41e188ab16762ddc92051638b7604bc1d883ad06aa458c6f75263887210ec21883c31156474c78e8aa115362a944dc8d2f149e498c34d88cb24da2d6c58f8564a4db1a6c7d1843b067616a44c386450c8e15ac24d817b1423174437486e50a822842931cb2716c62e3c2b292259dda432a8e9c43908760cec6038c2516762ddc2d4869b1e3a2a8454d8aa5130e26e46978a4f0c8a191c465856b093605ec4948943142e263429081ff0a761baa565c1cb067601f420091d317562d2c5658b0f17521a6c9308f1d087610e45508a9b154a272470a89b91a5e293c699837311962ecc9128ba512ba228c5c1861b0dd22e9c0a290cea44b16a406f89870c8a086c14851d380fa474c61892251e422ffa912c33b08023c7455089c906e62c940728c2b239a2e428e9c1cb00fa48949308c2524c22d8c593919523a625745c7917d242548968fb91d324c610e421d833b0802349c699913506e608a4912869b1e3a2a8454d8aa51c2a26e46978a4f24da495406c869b21a61ba49328145007618046bf8b22a4db3c745528a4f153634bc2e6923524d7434c25886e921b33e640d590d8a44b2c9c5b1922f12ba48945c75263887210ec218833b080222ac1e18c251e3a2a8454d8aa5139226e46978a4f1a4e34cc89a837304522cec5bb926324d3495406c9264a4cf16ec2f452658d3612c43728c671922246429d85b50c89498e5bb8b3b0d3615928e9c33b0802474c9308b2716c62ff478e8a9b1a6234bc1e988cd119e36ec17b86a72401498634d9212a4a733f446751d3a3a6494c5fe869b1e3a2a8454d89c91a5e2c944658c0111421e8c3da8c03103e3012929c33b08023c745508a9b154a27244dc8d2f149e349c6999115226a0dcc11480df24a61a6c2d488cb0c8a261c2b5849b24be2c0e2908a1700c22c0c009525f8a761b92929c0df1e3a2a945278a9b1a5e2a847d1843908762c9c5b18e9aa3a7474c60342918ad6126c63541cb83960a445db8c0b24a649761dd8c5112ba2e7292bc1d301720612929c1cb0522302c2de8bb7067601f42008c511e3a2a844e48373164a30fc06b8c0b0c6248ce26685e89e3f1c643cc874885eb0bd4159429183960a449194ac196ce2cac19d840118623c745508a9b139234c4697837307aa23344678dbb034e02cc78f81d7158148ce5ff8f2118610a460e5807d0522494c9199257076a0eec91d9212a4b71b3436484511f5548ee350923b24472f849118b98a4af34248cac33b08024652684c6410676100478e8aa1153627246988d2f1a6644d41b983d507a62334467822901660bdc3538d08a467301c92b83bb2465465681f8aa1153627246989194a4b3484c58f8b5b0c820cec3508f1d22fa2fec66d8b8b0b8618a48e25257963e2d6c320833b246649548be88cf155e272459291231801495681f8de5206d45f635286a70676100478e8aa1153627246988d2f06e60f541e988cd01b245f2919d233240e25ea876d0ed01d548ce9198b8a8523072c1489253974a3c845d9524f954a293c3744217842e0b041594d7d8c3a35f205ec6010bf202f408e52438d2a1a848a48ba68523072c03e92431e420a441dd8b8b1dda493c5fd525198ca22ba927c6a116b648d421c843b086222ac1e19240a49b02c42d985fca49732442588c66a4931ed445052478662222a922c12f075a225c58e524380fa0f0c0e58291180e10dc5f083bb1732488c5bb8b3b087210ec21888ab24833c7454d8aa51a5e293c2b2523f845e0dda6bec12f075a35f41d883550bc6127402052238d2a1a848a48c1685230a449134fed960e2cba148c4370862488c050809f01462d6c5a988a1114625743ca861b168e2d7c35090d3149624b44d381591fda0a42911c4310c8248bc49689a72446489401b8035007205640fb848711420c5c3ca8290a44b100419d89c906e640dc6998229226a3c7454d8aa51a6234bc5279224a47b08a415952239392100419d8373086e190478e8aa5149e48d491181ab0dd21a5435092312477228c91cc61b0c6a2e32911cf1d154a293c54d8d2f1a6210e421d84b108022724699822906760dcc89a9222a46f) (ReplayFast.packedGroup 6 0xed46398f0907fe0ff44838c49104e25567cc90bd131207fc3778a4b1f463b446538fbe84f7190403e8b3104f62ecc60383bb119e10e421d88cb0676039471d8c4f15ee2cec4838c49104a072c1ca895507fa08bc89a915f138a16b48ed8d31055e0f6402d818492ab2cec57b83bb01ca050c85f8955149509ee5d9827b180d39d619d83ff1ce909ee1dd86a50d4e0cec0728e3b04f623346278af716760a064838c49104e0a047d189c9194e44d488a83750452052a140c6950776039471d8af715f22de459d89e70d42305c2e186a70d4a319c140881d0676207c621872b1d36068c1ff8c7b23553a6e621872b16760eec0728e3b18ce0e5452589e715ee190419d90bd0dde3a6c1ba91df139a0f6c6a582ab21e61f7c4018c3a9d3726bc1ca833b046608a415991db23c20f6c5108185130a003c3914e3b814a028404f86ef02b624b4525427b81ca0eec352833b189e2bdc59d81cb120e312413d89559f46272463491f106e909ee35286a708722cec4a6896901ca0eec350838d04f60ffc0fe911512aa27348ee8dd902a909ee34a86a70d4a10e457b8af916f22cec0e586a1182e170c4f3828114fe292c46480e507760cec1e18e9b12de299413d428186760afc1fe822f193e457c33091db02ea46da13dc5c316762bdc07283bb192242f4790810b026e055c13d8e3b21a2219c8d082810a8a459a868cb7915f21e54840879b18861c943c4878f062215fc8cb427b89a6393c2748867188609ec3be4f2196762bdc307861509ee140472791a1230e1f9c7c78c3a9d370cec69d8d83194e44d41ba82291d352cc603e89b3180e2ddc465881d119e10e421d8431071a0f0c6278af916f22cec5cc89071892209440f8f99188626243958b311f463854653910b1ac6467c60b4d638b8604bc1d683b106aa09ac6f791c109de358a598c33b13ce292c37481ff03460ffc0d28c7b23360f62565c5c3228d26ce3508c170b861a548778b98914f42f48a143bd880622bc16283d284fb20a480841cb887610e4633407d839601f45e783bd04fa3c845de45658fea2aaa1e7c341223d0ef60e58bca85a7233c21c843b116222b437284b10806150c64942838c66487213ecb4f159e2f0c13e8bc10d3616a45e58283155e2ab45598cdb13ca293c45688b10c8e1914168853f080a0f240308987142e126c290855f0dc90a0e5e085a917861a6c5a78b13159e233c465843b087247a45e28283115a22c41688acb080a0f1c648864718ce26e452384b085072a8454d89b90c8e19140c083cd0ad643444c3427d97862e7c4d98bcb077a0ee45dc827d155a2acc66d8a4f116222b493983fb0806101493b427d97962e7c4d983bd17862d3c5898acf0aca2a845518aa5154e390c7d18a4f096209f44bd88cd119e2efc8f486950d4e170c87a8bc5114e319c7cc8b311432017407181fd0ba61bbc44691db045616443ce87e90e8d09f62588f511f462d3c5898acf086210ec21c8c6704fa49bc89186e908062f140fb814f04621fd424385d3062e476c15782d284fb2c4c21d8b4f087225344b48c67125a3e8c72183b9159e1a5435088c9177e170c9209235080a038c0fe85d30362223444891db079e47740a9828304fa25622b2cbc3179645ec93988ce877b2f2c4d98bc3169e2b3c5c283bd177215945578aad15663e8c70a8cdb149e22c44568403080a3bb45df86a10b4e3a5c2fe86e90a8a046c87f456593662f0c1de8bb9086e2e145e5897b1dda2efa1decb8517962d3c567838d0aca49745568cdb116222b42018405077a2b2c64889dea4bb25ec4678bbf0d2a482a2b2c8ab078610c421d843922f62a6c5528d2f149e15924d9cbc3179626cc9318aa115362a9c66d8e431f4624b4697897b119a233c6dd8bbf0d2a170c9388b8524ba2ee41a08625238949765e18bbf0b861a9c34a8b4f16262e7c1c690f5129a25a48f48bc5114e497459851e991421ed43d191ec96632f0c3538b9f16622d3c5898acf21ea47a491d50f59056209c5e390f5179149c62e1920b0c522ee41a091c4a4c72f0c5cf8bcb13662d3c5898acf116222b41fd8403080a498c93888cf155e2acc7d18ed1149e1ba437285431ce249dc5dc8341073a43240a2824f22b6174a93bcacf169e1b942a18c9114361ba40fb848308a2114c93a855d224641842c8527596a2006400d8a52a4e349cc5e54b3197861a845df86a50d4e1f9c5a78b13159e20749388c6719221fcc3f78bc517921ed4598527397861a845df905f20c23f045e45271903a20ac4138bc717921cac3d48054a4c72e144588405080622b44d98b4f159e3bb45df86a10b4e25ec5578ab31f4638545278e970bfa1ba42a28927131a07340ff49b3969e2c4c5cf88ab078610c421d8437087245ec5508aa315362a945538e431f4624b44d38f511a5e293c2b284b1129a3e646928a1924c61ba446586e503ee120c24383fb062e49bc4d99123178926ce02f82310fea0b4c2c882af0f3a207c4d9526f8dd207f43728b13169e2b3c85e8bc924db1f044505263962610e421d8b4f129a25a421b86950d4223245df85c3248248d492ec40501c607f40d891dd02a94906453923ba0be2f12453c2310fea189430688a709d21e546778bc6a46b2c4c5a78c67159e324456591e9178a22843ca87b523422f228f4cc6719223e6487984b701b6))) (q (q (ReplayFast.packedGroup 6 0x3b44556833b13c6305c2d3915521bd278e2e18ec0927b2abc4e48fa301ca0dd4113823318761c942ec84af22e9111e2e583551135093613d8aaf13920cec03e83c3049a1a5434d86a11766313c6128c1713c6393c1dd90f4849b09ec5588f51155e272419d807d088e2ecc6278af916f230941268b991642310c8908be1120e312449e879b103e0afc1fe822f06363f4c1bb886301ae1fb461d86331ae124f65cc8b7716762bdc5578ecd18921e6c40f893d111a16bc3bb8c1709a63baa49ecab3149e2ab44f28aaf13d60aac323893d0e421c7c0c0817f18fe1baa590c07d120e09345cc8bb3155e3b4419d8c491642305c2dd8ec10b762ecc1da91bb17c13b068df91bb1d812c866128aad067616bc4f5871717322ddc5bc8af915ee2abc70a85fd16420ed45f08f6f1e2a18cc8e04f159566293c55689e505563c527b7c5c10b7e29d278acfd3057e2902590caaf1c2a16bc2fe8ab3149e272489a8b2114813aae4c58a0909ba2acc5278aaf1c2a020c7e74a418dd21b940e681ff0b1a43f2126cc25176601f4483824d18860cec55789c9077644d4624881f0f36050c5bb8af71566293c55689e51d9a42fc37282551e2a24f2126cc4917662abc1dd8b79028601346128ed106761d9c520824d1a423aac760c10b223e2f82755cd2109d23c9430c81f1026a1b742bb908714e909366248aaf13920eec89a8b3b15ee38544d38aad0676305c2d785fd13d617e408784991d56021418c90f7045209341454eab82862acc52790be94831e548408725099a445a223cc4f0b7a09ec55789c9067619cc5d98447173229045f083b51d81290603e827b1766241c6248447173219cc2de8aaf1c862904621879b0c66178c90e84af1d5630ea760c6330bce487406b8f6f1875290680a8b790b7a19cc7548a411d5218cc2f391c101e2427a590cab3149e2abc4e4833b07fe3b041b9444780fa09ec5d98ab3149e2ac47a88aaf1da22724556833b0776241c590844717c210dc890839d188636f60858d20888f31245d985bd0ce63aa432089c31b7a310c3cd881f088d36f66248bb3028616f43398ea90c82270c1e190d52272111e62483bb226a39d40a18b7716762de457b833b1b7a111a89ccb790b7a19cc754915f14812c8603e827b0c822ecc1dd8907155e272489a8e75028616f43398ea91566293c5588f51155a270c768833b182e36f489c8c4316422f848dbc437198544e6624913516ee2cec5bc8af706761e6c40f8447a27246843f388c307f635441ea8539088d2c865bc85bd0ce63aa452083c3164136f60a18081217d2c865bc85bd0ce63aa43958b211136210c1aa86df14ea07b46de515f96f216f43398ea9103a2c8289cc439217d43565d98795210242ce39284cd2272391a80ac6730b7a18742f380f10bc63aa40978611093a010a13dc27b1861290633985bd0cbe46dc29687cd22bd0aae0bd86468503126426e427b84f6173403e83c321aa233c4658431103a2ecc6278af715f22de459d8b772166241c624881f18861cac1408b99202a30948cd8c170b5e0aac52051c19136178c1aa8b31897e29d2520c8cf119620942d781cb13f6257c84d833b23822cc402f83fd045e0ddc075800f030249342908a2f13ca1932155c33b03460ffc0bd8c7b0c8e1f7c52082ab136e0f628e0c5af087610e44a1898d1d36292c5248e1513ca191c2fe81812215405639585bd0ce6358c8db889b06aa477c5a04281878642cc465807d120e312440f8c430e562de457c8bb3103a050c80a91b7184a0a042dd889b06aa47045a04281877631245bb833b182e16bc1408b3122690a0660b85af0286233c5bb88cb1892207c21c843b217e292c70a8281130d46de39585bd0ce6226c32f83550a6a2d0280ac72b16421b5c2dd889b06aa46dc5a04b218e5616f4339889b06aa2d0429a87e5157a199415e914304d640545904f878e563e1a8efd0ad0a6a1b7c8eec1ed0cc947062778615074e1e4a8dbd0ad09de1b740f88d0ca3572aec5858b17233718748b1517b84661c648a5516784d61e4a8a1c1b5018a040286ac27b00fa1a543508bb3189e305c4f188cd120e312440f8f25188539f60da85ea9c9f1a6c61285bd0d42305c34a922317320ed430e90d51bb3360c8e249e38d2a1a6c61286731aae05d43508c1716ee2cec35286a7086e23240e592230776241c6248e4f13c60cec1fe831b226a272c4e28f511a62479443149e39c9e0eec33985bd16ee2cec5bc8af915ee450c4e589cd1ea2376473e80e103fa055408589e29cfb32448d085391cf9457e6a888c29c9f393c30c8f46a2870eec19d83c321eb186486a50ef90c2219c165831ca1ab16f43398ea90bce355c06b81b5018a066c1b9808907f631ec46150d1a47a0f6273ecd511cf93efe5ef9149182909ee13d8c309f0f1e9402a4f37886210dc5ec8e21825e38848a3427b80fa09ec71e8bb31e6e301c467916118493cde60388cf087210ec465833b189e309459d8b77120e312441281cb1e4327ec2d490d5149629247d1898713ca174432284931e6d3c2640188c29d3707fc85e86ec9663232c40f88cf087627146d1898505033e1c2fc427b80fa0f0c13d90b317662cc460383bb0d4a1a9c19d80e51c76313c57b8b3b17c210dc1408c729663301c5bb86a10d4a1a9c320833b189e2bdc59d8be1086e) (ReplayFast.packedGroup 6 0x3062790d05f025e30f41d8824b13513aae2d389870e32374c61e4c7f89a62bf62d385f893172acc5278aaf13923e8c57d8b7b167e0cec1dd80e51cea0dd411382330bb230f42578c7f2302261a4aac90d18962bec5bd8b3f06762bf435386a50d4230642e18eab1736262c5f18437076a31cc8e88827226a44544aa4f158f5e0152755c0e507761a8460c8695121a312c19d905f0c4a30f4306823309a613a41ba8c45139629a45484afd921a312c467909b119610c45f1881d103e31143958b7d15fa1ebc3c4878b09c6139c1358a871c9f465c1aa81310759372e19d88cf119610ec21c9161104a3c846334db59412136a699c63d161928463128c7086df372c5588f51155e3b347218aad049a0dbc508807d184e36d45cd8635121a312c34d833b1c9e2c44622879b160e30f41198719130e207c7558d329c9f309c57e83c3086210dc5f1919b16222c1c60c8c451c9e30f26e5c24d06de284403e8dcb184d38f64dc8a469b6b372c5578aad067618c46e38b11160e36d46228c3d0b4a38f26e5c90d18961a6c6e588ca9d830eec73a91351921393e2d78e3d8e32261a699c5a5229534262ba85a286df093419d807d06de28446848aaf155a2ac47218ed11d9a3d444868e3d173634cc5f183b50736095c8734d3398960cec6e3898b1a66393c7608eab95f62cfc2e68b11160e311461e87191ed2461c4d489eb0e92123413c82510972219c4fe858b140e245c2d984da9c9f372c6254d338c6a371c2de833b1a6538f62de833b1b8e18c46dac3bb1a672c445838c4522f630f2684c97b1832233c34a88cd1a1224346254d09903e4622508c24d120601f21b7c24d00fa10ec21b843914222abc5588ab31c8627247a88a4f1a120eec4818be3173624346258dc71b960dbc4c5c6950d4236d21b7cec107762e6c31a85bd0676262c1ff837701ae17a42578b11160e31141b78c3c9317262c18d88630fda3aaa4c5c3bb15f62dec59f8e9b131632448c38eaa87fb0cec1fe923e9a1301f41268a111566293c5588f51155a270c55789c9086e240c5f1890d1896371c69986950d4230646849149173534ce5bd8b3f087210ec21886411c7a372c72783ff1a663b061198eab960e30f2727d1350676349c85e8e9b10ce1bac4c5831703ee11fc1fd83731a6608a48c94e3d96f62cfc89a833b1a4e10e421d8e7523dd372e40f90e69ac718c490e4a11886e0f0c6b18a110d2a1a844818be3173636d69058c189ac710dc1e18a110d2a1a84684c1430b7a240c5f18c191957186c6748f4718ab229409a8c550cea04046e54c559f76450c6ab4a118b7a232c40e8a110ce21bcc33a867315fa2f8c03a890d1896207c622872b11362af41aa8535150d2846465881d0b7a24344818c4b17c6207c622872b11360d545438c550a6a36d449ed1dd0cbd09ee4818be2849b09345d98c3104f60eec1da8be1127a301c5088c2523a64982508cc311e3a2a945278a9b1a5e34c455089c91f46100419d8a11119e23341ea83d31b761a9c17b920294232e645bb8b3b15ee30c419d843b087246d493584b106ee174c8f881ca93671fec3ae493d849a481c5d9824d04f60ed461883bb2446100478e8aa115362a944e48d31149e233c21c843b16ee2cec19d926b09621ba41bb81cb1f3208a411789af131207fc0d291f284f72ddc59d8af718622ecc200833b04f6309434d92611e3a10ec21c8aa115362a944e489b91a5e293c67c8373226a08a4934926a84f7489c8ca92271a110936618827b00fa09345d98c4f127a0ed41dd8be11732241c4d991b51c7926ce6248c0713662e645598a4f155a27945578fa3067632ac61285a9142227aa655cc491886207c59d8af7155e3b345568f15182e169c4f5871921bd278e3b18ab90fc526ce6038b3b15ee2acc5278aad13ca0cec4d98c250b5227ac15586450c8e1c5c28e818102fe378461d88030fc61e9459449b38ece2e641e1864113c6305c6038aaf1f4626cc0738e8e93c72de457c8e4f24b6358a4d9cc0716ee2cec57b8bb31566293c55689c3155e38544e4833b182e169c2fc919f13d61264755839524ae29041fe822f07b20ddc1578caa927b093413d8c0716ee2cec57b8c4f17662acc5278aad13ca2abc4e48fa30676445449e8e3d184a16a48b489eb0c8a191c38b851d030205fc6f08c3b10061f8c55c8f450ec524f603e827b049a0cec5d98c4f180e2abc4e49135222a241c62489e30d4e1a9449e8b7716762bdc76089b317c1393e09785c316f22be47278d630c2a3f241d7845123793b0635286a71392445489a8ed11f460cec21b839b049e094c653814a9c9f04bc1aa861509de29d249ecb7716762bdc5588f51155e3b344e48fa301ca24f41ba8c43044e08cc11485d90f36207c61d91e1095e468463387e704aa1d8c38b877893c72ecc603890718922abc4e491151d9a0cec4f18c432242207c5f08e4f17323c547608c169e2b31245d98c430f36170c0978f150e2e1c6461d880311360d5453a8c89157213043b14f158b862de43bb877909a6092c30a83af07621b34364835508a22c82760c33b155e272488a8e4f226a2ddc57b8ab3149e3854520919e9c9f2ddc59d8af71566293c55789c91f4603941ba8c6918ff45bc2c686e493c72ecc603833b127a301c4f18bb29643006c53a49e397322abc5bb8b3b15ee)) (q (ReplayFast.packedGroup 6 0x1a5434d86a113162ea46558ba6914f2ec4157cf1d153634bc465881f16222eba08fc36f049a01f408f82af24c2100419d8b3524261a5435386a50d42363478e8aa11536336c7688d2f119a2c5c6e58b63168e2d7c45385c30c520ed48e24b17806e00e45938b0b16460e8c9058b169b970cec54d8d3107a60bdc1ea8aa113923da4043894318ce26d44bf92110b5a476c0c282292419363659a92130d421a549308bfd1b1a0ed48ca92589b8f1eec3af4b3588020cec90388cf166a31568fb83fc966b0eec62a833b24aa498458f917c87fb0eec73342af886e24341fe86950d361a8459a8d8d114e0abc5938b0b162e482c59148a796c62d1c5a9920b16bd0abe21b86950d361a846e5833b08023c7455089c91ed22a6c6988fa30d4a10e421d81cb129a0e546e380df01ce06141ec88a7055e476c48e898709261742453c33b1e3a100421d80e70d4a10e44a1898d154227247b48aa5149e229a6e5cbdf172e308c9058c149b8f3da48fd4d8da4622ff259ac40106760eec62a8b35163e039478e8d7d9bca0dca62acb5b01ca38ea59ac33b0776495434d84011e3a2a8454d89c91a6233e41b9913518a90ff659a8f1d153634bc4658dcb1e3a2a945278a9b1a5e2a844e48439087635f493583fc9afb3c745528a4f21a62a6c697833b08022a844e48f691a62390c6be8d8d00ba039c1bb82290466371c25881ca9b8f3e8c4ff91db130e45c42eb4d8d887210ec2588f2d0dd135f6465833b1ed210e421d8c05171620940e58943135e27fc4c68e9b00ba371c375863d10b221546e98c0104663f9267dd19303952cd621c843b08020cec1dd92551e3a2a8454d8aa5139234c44dc8d2f149e3da467c8373226a232c11480e501b22d6c58f8c05104a072c9329192931716ec2de90ca92ab16c42fc411f849a0dbc20088ab067601f448689550d2a1a6c08f90cb184616ec30d898b171e22948a4907d17ae035c21b83b51bb20dca4c5c69b16c62c9c57186a50d4e0cec1dd925522fa232478e81cb15422a8c4e48f511e0e3b0489a87ef2341047e35086a70d362434200833b0b7a262c59a8cfb1afa0ed478e919515422a6c4e48ed11a620dcc1ce83d50166047c6c692569afb1a8435286a70d361a54200833b1afa3c8478e8aa1153627246988d2f07aa0f4c4668827010e250c4da897f1f7e061402d81a7056608a41bb4fbf801a02cc1fe82b284ff09fc4334cfb8d4248e434a833b182a33ec1da8f1d19b6471259ac6a10d2a0f0c218843719f63c745508e431f9e1f9c3f48b351f7e2c1c5ed4fbf99d204bc7df4b358b7a2f54608872711360d54546906f166a32227e7c6a124721a547df8fcf22922c4482f8bdd1c322f6a7e7cb111ba6304c70c8c109f7f48e45c68f471622417c2698b951f2e2e4a7b7c31b0fe2218a7b4c025004e0dda790cb0b162e45245914d7d968e2d4c8a48b5e99f73efc5cb498b8d4e1a6c486840106760eec92a898b1afa3c745508a9b139234c41b98cf9226a0f541e980d9045206144bf8cfb1a5e233441382b29afb0eec72a833b24aa100478e8aa115462a6c4e48f511a62349c1b98cf9226a08a47f688c908721a84353869b1bc248a40518b5f10ce186c7834c55845248a24c5c33b077649540a185bd0d421a6c34a8b3716e630548be861b1e8e33a421b8c5517bd25561b7824d131625545568cdb160e41824aac07d049a0dbc4aa8d7d0786233c84d84311e4200ec01b8b2723562c8c78e85af154238543014f219316232c41288cf087210ec126836f12aa01f46be84011e3a2a8454d8aa5139234c452790d3039626bc3748dc71e590f46467843b21360f448858602931701f4126836f12aa35f448683c3166e2bd45cb8c230c6a498478e8431086e2a6c5ef8d2f22c6262c60a4d7d921a35f490383bb1caa233c7f6843908760cec1dd9255245e24b44e49237226a3784755cf1d1dfe1b926bec33b077649542008b3715e62dcc61192611e3a10ec21c8aa115362a944e489b91a5e293c1b98cf9226a0364114926492ab093403e836f12aa481c6be4de1814a42f2537ca6f0fed35f648688cb1afa372e5858b37103e34cc5994dc780b60cec0d581a521a20dda6bec90d1afa233c4658825103e371a05ec4d30179371e320843908761734200833b0c622c445778b6f0396374c4ff8dc7186e08cc3f48f1d15422a6c72189c91a623f943a3837700be017438e91929afb232c40e88cf0862426c2de8af517be2e5c6e58c15229249146be4dcb972e262e31a88a50f2a2dcc46785cd067634cc6e98c41187237e41198719039627fc78e8aa11c86261c70c87490b621fcc25c495586de481c126836f00fa243446588cf06760eec92a86311622374c4c58b3712a9262e72a881f186d2556200833b15e62dcc6208c391bf22a640e587f30fea32421b7c24d00fa0dbc4818bb486df093403e836f1206302457d8b3f067624346258955184e1a6c2d48dcb155e2ab4559898b130e279452782ab0c8a191c0c0817f1bc230f486f905f1831372e34d890d18962dec59f8dca92ab24346258955155e3b3475586950d4230642e1890d1896189430684d309d23114548905f18793aae5568aaf13162e6c19d863d1d5634cc622912117c6374c61e8f690e32134c4f585a50b4e317460c4eab8c7a3b34218843717c634cc6228f211d56) (q (ReplayFast.packedGroup 6 0x397c1bb831707f60a342418263086202142c78f52a17b0afc18d87ed1fa221a42c48714a13f0cec1ff920c991b0cec89a911506ea32347384de5896e1fac8bf4a9780fa08445bb8b3b15ee0cec46788cb086210ec21c881d103e20946338c4309062cb41fd8de5187527d668c8429152d246e19d83bb123627d4467491b87760cec48d88cb13eb2abc4e490fb180e03941fe837507f608cc68c8c3a923710dc21c843b16ee2cec57b83bb0676207440f882521f6310c0e5894d180e1cac59689af1a4a039461d908104660dd44e589c5198a365469889f51236305c274879304960a2c42b917f0e8e12dc38e91e322260acc0bc83ff07b1246e6d185a7233e043c48d485390a601f279bc62b1e2b19a42de921c98e3187c63848539212313a03ec07d1e6e243479b892f179e2f0c5e488530d2a1a6c3508bc1177e170c78a4f53904e0c647a9507d9dce41be7b48e711fdb1fbc4564f69880a22c278ac6250c1a183c26984e909c22f1c40f8f15119a2abc7668a9124753c5621b8bb9026a294a429cf69125e2f2479b8bcf1786214c5cf4ee78806393e3f888ae90a7214c72788cf155e385478a8ab3149e2ac47a88aad19b63b347d18e431fda2f1c7738bc5160e262c5de8b850dd2405482f8bbea02b38547d1919f028a3a3a773c9a90fd23b9c6774fed8f5e2c445de88ad20c21f9c392905f0eba2efc2578e969e2b207440f8bc70e561ebc78a8789177e134c5888afd1779393e5a78b13159e10c421d843708722ee44298e4f11962ab45588ab319b63d445278f6f116210148f74e4f96a22b4440e881f178e1cac3d7878b0f1209ac27184e71c9e0102429c79b0f3a2f1c5e28b111316417c5de8b85177e214c7e7c8cb16cb2abc55988599f4638545278e8f16ca467a429c85910a63efe3728eff115929e653c882c9ed324bc03e8bcd12063cda7a9cf5311993cde4978bca9ccf1c84128877893eb0c6c3f68231051627d43a34b2d8e56200c3d28b2c958319848a185ea925f01f419d811f15fe2d0c5bf8bb71cce10046288ac1077624346268f37187e08cc3ce87e9115e2a845518e43134e27247a88e1922fe1d1c1bb8c470e2e1c6c38e8b11181612dc6f280e701be24e448e87af008e25047b7831b103a24bc1464f37976e314456083bb1e43262c5ce4eb39dfe1baa6b1d1c311352b065db8c51158230fc72a8f36958347dc5604b298b7a358a560cc51186a3acc6058f1d154a293c550833b08022edc1fe911519f2089c5bf8b4315fe2b047908b291e6f24346264f219f460cec90485d095832edc78e8aa11f46445489a840106762a945278e151da20ff45bf8aff121a31345608a41233e306a783d24f1e393b0652786ea9d67314467c822708020cec1b980d71c5b18c43dd84cd1c5a1d82733c11f00fa314c4818e669d3724ec4a04e67823e314271dc6e503a21bba6c6c58d0a8a2182594c22922de456c2c689890dde07440ff4b178b521742560cb9d16fe2d0c57f8a410dd21b940fb858d0c4e249c4c681ff039e0e745f2812f02da035c1ba916f0ba50abe2dd86190bc5093630c85e6823f01f4126890d023e01f41268903186610045d58b6715ce2cac19d8c2f055e2b045ff9207119e36ec46688271bb22e445948aa11536272469883d503ae319c6e586410b52432c4c386291bca2c5c6154b29903e30b4395881d080222bc3f387e918561f7c8bc8b28958310045b38ae716560cec909869515820eec1da8b9117b218d471d9149114a3c1c60786b31e3a2a8454d8e43139234c469783d507a62334413917918ce30ac4d782330fd23efc8f187469583484c72a8ac118561904865861b1e3a2a6c69788cd162f45e445242af80fa093408f8903185e30cc5d5843717b20abc5ff8d8d0d2a37645c88f1d154238ec73389c9162e303a733c6291e6d2c5e5958ae716ce2ffc0e584010676169c4c38de5162d38ee34a86ad0d6230749058c0e9bb3100419d8c549b1b047c1268437087210ec03e8903186610045d58b6716560cec8fb8d8d15422a6c69788cb103a209440f81cb129a30b44b4872b1bb23c546074dd99c2a2ffc1fe8ae71656169c4c38dd918563796119920f23c5376605e885c9b1b0cec2008bab17fe47dc1fe8b91115e1fa458bcc2b131718f46e942af80fa093408f8903185e30cc2008bab06760abc4c58f1d1542390c4e48b17172218d47838b07185608cc3f4917f1d660dda655c7ef10c131fe21c843b19f52c5e1dd8e55162d0abe126807d023e240c6178c3308020abc5568cdb115e1fa458bcb0718550dbe39385bd0bce178c44d80f120dd0abe465881f162230b208fc24d067601f41b788ab0802047c5a58b0f055e2e9478e8aa115362a947d189c91c2a34c46978a4f162e49841ea83d3119e25ec6dd88cd03ae0bdc34a8ba718ce0e545d485c302ea2e9433086670a961a4c0d18ca703092c5e19d843b086e10e45d0890d17622c5c34a869b0d422ea45d3920b170603948fa8372962f232c40e881f175e1cac78a87af174e31fc3c442af823e0dbc126807d055e2c5c4868bb0966b15243324b17a4c22ea42de9207119e25ec4668695174e207c30d8f4719d22ebc277872b1136033451d48a799b6274a157c24d023e0dbc03e8437174224345d888a71706490c15748a7823e093403e890d086e2e841b78143114e) (ReplayFast.packedGroup 6 0x24144558499122210c428f8cfb99f62e6228fc90508020cec62a836f00fa24442558143009a147c6034b258d5a37e224cc43106de01f424c89111c55126624c8dd91209126603e827f06de01f44888431093238ac572c905245e0eec4e48b25187512661b7807d122210c46e5849915c938ae24182111731388601680310bd912663db85a1122212ac28f802b009a1264108888b0e2a0cc433f867b00e9372e48291f71b9537562cc8e2a9b970dbc1dd890519f2089c6e54499922212ac6fd867f0931372e3db8de8920b0dbc03e89051a4f18dc4858dd49a3f1eac4404d138d563042482c36f00fa313c4828b7915f242f267dc211090e0b7c21781c50b421c5263fc59f0e292b2e1088172893324446fd820f093127a62d4864690fb0cc4443451f8b42347a24cc48510fa1c521b7c07d030a36cc5d94287843608e20c2c07d1b6606120abc0e502ad0a16487895c84c7009401180011a4e487c56342298e3e261a111c2df06690616131807d06de31240c2822913d2088a114c40106761aac78e8c171542188c30b89c917320ff4603422384522ddc59d8f1d1536088c13f4229850a27a411442858d560a12114cb771676100419d8f1d15422a6c4e48d3119f20dcc89a82290c56301c1fe91151732188c60b86b118fd0a1630f8c1684ff18ac60341858d2a061413f83bb076a2e645f082850d56305c8a385c70b8a29d2142c3b517c20eec5cc8b7716761a54200833b184a2b2c60b86b30d623c7454d8d311a5e0f5446681751b96267c603427f830a31245bb8b3b08020cec13f86ad0d5e3c745508a9b139234c46978cf9226a0f4c72f82291a2509fe6248b771676100419d8c251e3a2a8454d89c904460dcc60380d712a5088e200833b1a6234bc1ea8e5f1b76075c90041858d2a10c421b8be109320eec5cc8f1d154238844e48c170d5631241dd8b991e3a2a6c6988aa31ea22a84108843717c223245bb8b3b15ee1a54200833b184a2b2c60b86b10a3e169c4c28185050e1fbc3f89113213e0a1413f41858b4e2cec5bb81cb184a3e8c21c843b15ee1624386866f0cd641e415f818503960cec8fe9112830b0e5419d805d0a82175c06f9193030a088c1ec428790c20a1c432451f980e19a438685890a3e30ec8408a6f8fd2218224ccc49078641d48fb84988a3f3c546034499886e2f84200833b19f20dcc11480d71e3a2a6c28f86ab182e29bc60383fd093129be2dd92328a3f34c419d837301ae44d421b8be1087210ec5bb8b3b184a254c60383fd222a2e641089157182e1ac467d436f84c601f41b78c492426147c4f4c3bb12bf18e45cc451fa3ee18ac200833b180e147c1fe8c170c462e62391c94514dd12665cc83d18422455a1b7c26318920dbc9098431086e0f441dd8af9182e2f845cc812f075a0ec444c83550c22138402043d1a40e232c40f881d078641d460b8f8718850dbe03e82631892257c1dd8b990422484c8fb895f07762ddc59d83b506de301c90385a70676232c40f88250e46037c8858f1d154238544c3860309320f42391c1cb08020cec1bb822904663c745508fa3130e175c249872286df10c44af83bb17322ddc59d840106760f0c1b78c25240e16bc465881f104a27a406b816d021617f49028a2e93d3072c200833b06ee08a41198f1d15422a6c4c389b90e46126c322436f87762e644a9866901ae0ddc119836f1875257e8fb895f2426147e59d89e90b5e2ddc90388cb104a33e41149135067610041b98d270396301c88a80df2226246478e851f206f2a6c4dc864493d3481c59d8b771196209421c843b19f208a489a833b08020dcc0e58c07222a464c78e89b7936e2a9a4afc40106760dcc06b89532426481c21c8cf9045244d419d840106e6173472a88cb103e209481b8c250b5e257c5bb8b3b0395257e4af89af0566447c1ec89e713d2261c4ca87230936193288fc18102f603aa81bc8cb104a10e421d8cf9045244d419d840106e6349c81b80d9184a16bc78e8a9b13722cec5bb894d2226489448e51178baa43f66a58990a1f7084438749538b7a19a42f346b592a61ad2131c26321ef36cc03e50f5921e228a873c90f13ea200c37988bca1ab243c31b916c84c7098c5da807d12122b345a690bd92e21a0c85e4035806a00e459790d184660a3a85fc0a50146219a72fc43910b7209c4664817902e216a72bd1b904662daa572cb8b0422120a4fac9f512d31c9c72f40bd92d202f2255c4ab15c919f6016803115ba19f42f644ab815202b4255871490a716ec2f3426390a601f4131869515f22de462790bf1cae305a85fcb7915f21aac6878c249caf187c72b90bd92e2412c2138fd09cbf00bc018917495cb02a40568712952f395c00a8ae50cda170c7a986610416066a48dcf99126e011a149c293051e0bb418f426390a63124627833b00fa246c57c8b791732084431c8e5f155e2ab45588e43134e272454b8f51182e43ec6038f53184a16a413189869ea719b435b870e9cbf2de457c88cf119610c440e881f0906310c3958487085232641809066952f01f419d90fb180e169c5cc863916f22be452c8d8313d62a5c5578ab1134e3d44131c9f504c532360308a1c84c72e641088b7716762de457c8af706761b8c61d908104661c6c38c871d1bca32341da909f217a32447388939133a286c48b804701be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c4c751e9823617f28e9cad523d249fc00b801523a629d24f7cc7d073d102e49389ef08154a2622c88fd0d8e238a8e9c459002e005447b88e30d2a1b540f881e715c24a1c5288ea3146e3e4408a802b002e005401786db14a60ce41db839f0496474c56687c70549474e12b91d2a50f00b401592029cd7039473546db939e1b6a93fd1e924fe116494288e2a4ff005c00a86d10daa49fa942c017002a23dc53a51e9909247a2941c41507e14a064e783b50db62b4293fca350b5e2b8293ec40f07e149ee1838334a4f31a544744ceb887633aa93bc017002a19b451a92738b52174a938c1af1d1d49be1f182bca4d718e4387504591fa41124e7c017002a273c53a5269909a026a932c26508a20ec2905c031005e482a931c7d307e949665618abb0042232417e81ad24b21ba292ec2bb0fbd1cde66d8737115947ae41791ea8e6f34ec4f587370ba1496e1ba87430bb149660e78c92a4ab08442435243805600bc921524983e607b41fa524583de05a2921c3330551477e3fd87629d53115c47049cf9d52273c5808b4591ee37d24e7c9cf15a20d3c56c8015002e2d142128a8707f63aa48ef924115d222c454d8d311a5e01b40348693069a2b5444c909b1fba1a5434d81750cc228d2920c62121e941d638d871d122d273e00a8017139e2a1c4819074a45728a42ec50759bea3aa24e7cea923be2b742f78337002e0054920879520ea1eec3e387af0f822bb451d8a43003e08cc53187e919de2c045308d5506ea23dc4e74ff3903e3fca912c8e10daa1b4c22b809aa0eb3aa431292411d52005c00a88a324862b249158ad5076a2b3483a890d0f7a1ec45809225003d490e1dd9243159a1ef4576522b805a00ac9155243802e00541dd8acd11ee24343d88b01241f483c00f52419a723aa291fc7c1247148f6388889d0e1948ee48792398c6e227a90fd21f06e948d63d78af0a4631e24917c78f108a09b2754cdb31d5148a631d8acaa44f1ec4912caed241f298c5215077921e356a749c5a701ca3a4c7514ea9802e00547548a871a922b8400a80171d522a1c318907715e246c63d78d2aa0ef2ba400b801515ba41dc44b863d14a246c45768719241d484e018802b00da342628b8d090a35483e2d38337002e00544f58991145e352c7518d4515120d3456851b1805e1cc48d88dc6a40718f40b551ef84ae28ea8f4c847013541de34a86a1160223ac471844f08aa41da754cea9113201a403688ab0d2618c47e150f1889e3e72754cae11132225c0188017002a00bc7548add23d22a1c8f7920321e22bb2901c015002e0d34529835315b210042d39203241d48463f4801ea4070cdc901520f86a62b6400a8017069a294c015802f114223dc4868b01003e0dbc5318dcb15e1483625b9209896a320a8f7cad511323aa456e8015002e47a45438ae915c2225c55d8031005e47bc47b890d1602007c90488ad24171f9c3f4876315d9482635085a715422a6c5528fa31c2a34bc5278e8f1d463f54742882724d547be57088991d522b7400a801723d22a1c57485a7066e47bc1fd88a12407005c00a87bb0f5e2bb45218719240322c48fec985153547be56a8ae1005a00ac00b8015168a294c1ac91ef1602113c47188e10d2a42142c28cbb159205a42408207060e026a8f7cae10d422b546dc8cbb8b4e32ea8f4d1ef120647a28f7c015002e0d34529835315b247bc580890311421f1c08f51fb908624128f9c57d0cc947c6016802b040e04ac0b451ef91d622f48f78f2908aa228445188e110d616148f891f30256059404d91f5860e121a8f9c02d00560ec40b48311040e026a8f8c06b00d2005484690b50762121c3e38311066947be47591e991820054212841506b1479642488e0a3bf226430d8fc2a0ef41dc8eec425168927665628017002a04541ce89d913263a8c8cf85af15163f6c51a51d390822bc2429c61710a5474650484dca383201c4028074a37f095c38f839f023224728dec0fd070946e62ff8f6b0ef546d6253857509e546ae26b84d918d5466e215842d00e933c645f88bd085610b46784a5d917e22f43af81c514b946567c88892a3273f6c33988c1117a107420f855700e946262d48c68a3030644332517d893a13ca8bdc69f216d45e65328778a2e30e74657ccaf13a545be1f982d907f1111619c87970e32386412b8a5719e631f43bc839f07360764222516d847e1d7a8b4c89b018e010a8b1ca5914f9458672189c90e8e457e4478370a2ab14f425c5139847e201c4028383070e070403a513596d2006454151218e3a0cf44c34c81845a32027afc9a9119a092c7af4e298e5638a288fc4070fea22ba7cbc71d067a27aa531cf970fd2298c885c92b14f9298e40f90ab119615b401d88cd14c607743cb87190fd242fc4308f99125228645068fb70ada12342a084db0d42163a855c7e91c19298e40f87970fd20be417789a914c6218a83ccc7d130a0e741cd871f021a04446364e6b880239ac1b9507591ee3bb2820c8fd20813c560f481389c5707746334dd9873a0be41cf4dcb84d20a926ccc90d249133ee2f385e9038a366262ac7bf15cb012c28b495f8eae1d642ad4905912e42aa24cc4c9055d09fe482807d093209fc4af451f803600fa13fc4010676315413f449986de01f41e1890511561264488843119f62b941b7807d0786) (ReplayFast.packedGroup 6 0x25ec34d8a8d1af628d26dbc8fb1b6d482e2d385fea3bf197c8d9c5850fb9439e42386cf11d140860e781d1119d3f0e137831121cd25a6474887111c519760978da6806325a40184621861e09ba036c165027618841094031802a005c57c86db14a600844e7806d150e00c458091df003e3f0c90587950f7a1e8c51d8a43103e061451c84490756092c137809906220c248108df70fca0fe432e8536a0431c5c3bc83f120422992018d29515f200c4017929323654a66188826ea5273f0c3d192970042273c3a7889b0756005c036826f01320c4418488e925261f9294bc8f7200d4a5622a8020a527196429b5291842211fa8efc72723bd4a3e47d928aa51b16ec6fb528b88aa23827e1c031005e3f0a8bac72722e94a1e1a285ad13d549fe37785630b21477e018802f23bd49a608a919ea4cf106c1c4520b8fd2482c3938aec8f1b1cac3c652358c3a499a90dc60b0a25474e2b68776a35f212c93450e786121f7a7fecd2504c13a7e15d846107f138b6117921a95ab1ec44524a29896a247235ac8cf1b761ad24ecc2bb07f119f634b8ea2843703945148d4480432b5400b8015005e474c580821b15f2362c5298021150e105448189d90cfa3a2c5618a3514a22b447fe8a8c95a316a46a286ab1d3d276610d8015002e00845438af91206474c5808ad511462ba400a801721ce105400a8017005e362c52991af0d420ce44e78017002a0edc08a8cf515162b4451a85af0bfa28bc51b8f91073a27944ec4021802a005c57c91d31602008454588ab1c5a18c48c2c069006200b403685e91c4216f43474e2d8c5a243c44f802d005e38b45768acb802e00543e087af241d008657c802115da2b2c86a8ae8a2f3095c8bc4acb802a005c017821b15f2362c5298acb14a22b540108aed23a62c04018802b0dc633d454687bb0c4a1d9428d889f10f2484a67ac6a119752b2e0108aed15f218f457c8015005a00ac0b78173040e417c0a04021802a005c017821b15f2362c52991d316022b5419c802114c233146aa8aa319ea28ec1da823306ea03945654cf5802e005492c801f15eb1fa4456402195f2474c580802115972aec5644ac38c762b2a55dc017002a18f45658f9f003e484c531923480432b5400a8017005e086c57c8d8b14a6474c5808cf515e2008451d87af15761f9c3f48af5105e1cac93f87de95770ce41db80e504664a1c1ba402181ca0edc19c8ac31576005c01080150f62490c00f87e9250a1024203928706ea08b44568aa11f4646142e9528793923eca942cd7d115d33d65318af519ea2b3492cc7c3248533d65318af50e3203941db8339006200ac11982570f32386467a83750fea1fcc26989cb138a27344e487c114d231f44c28a4f0a2e1de41cd85a71c9620a492c527f857648a6417826d0f15076e21f839d03b6233a913c7f3115945c605981829c9f101c7274fdb887e04441ce4fc38e4e1d82762c9071d892b46018802d0ce62b162de85ea952f1a6c46789d98c8e10c4148c17507e5086e10d8017002a29d210dc015002e2b445438ad923a62c0456a890323ba294c54b8ae9158a3f6c1db89d9151a086c545861b0b763f0a10dc3b70d3610dc1a08ac3157600842d48c691a8228846978c7d1372261446a839d0c8a086c81e8111021a0a427edc015002e2b445438903159218f49134ac595aa005400b8ad1150e47745298903158a0edc1da8ac913a22b32562c015002e2b44543890315aa474c5628a351fb62b7456c9171245149de38c8e22a453005400b8ad11a922a1a4eccad9086e0d0435089d8a44f00b401580151dda05cc912c16f040e05028b8cb0122e246be31e8ac8a2e3005400b91dd14a628d421b8341139e45c46348a2118fa26141ce8717022a3e045465171802e00542d390e78c4a2a3254bc015002e4774529890315b210dc1a092250cfa2a5c87386210c7645c45708a51146a04540728e8b073a0fec65750e7802a005c8ee8a530cfa48944818acb14a203948738991130a352c4e2837307f649dc46050e79206439c57687191d962bc28b8cad9086e0d0400b80150c4218ec5708a510d56276254bc67d1206005c00a85a70b522a3451a86210d6e2a5a33ec017002a2a2c316867c95a32b648e98ad5235e45c436d8ad0a2e3005c00a8a75244a100458084370682005c00a90f50c4218b431d8ae115ba294408a80e522e12b2e016802b15954896016802b076e2b249148af8a35f474c5808ad915aa10dc1a08ac31576005c00a8ae90db6294c9308401125e3c747308aa1153627247688d2f1a6240ec4bd8dbb07aa0f4c54682f718ce0e5457c9225076e2b248d78629121a22947f49227003d48961b9839d034e495a8e9cad5139e01ac0168017002a00bc8e9927f244a2a1c942844f08ae116415e809b250e0e1c5685287802a005c3678a350da62b842d7857d15b20d0420090ad0fc21c5c3f389871cb94a1600a801723a629d4940c8f711c148968e988f111c249fc00a91d3244a421456a928515f2005c8ee8a53076e2b2494388f125022b346c8802b005e115c138847105414a1656a91d324fe489400a9085002e29d400a801723ba294c19c922515c223c434a806900da2384218844f08ae116404d86cf0d8a2764564895d250e1a2c23688c0a44b23c4912527fa3a649fa735c5a91cd549fe94288de931f)) (q (ReplayFast.packedGroup 6 0x1d2294ac5a10c561c2a949c7ad24ef099c3c549f1921a27c4241820300e927c64868331090111062008407088227c4738526f89c61e3a92cc8f124872134754521396aa006400d8a88a41f241c199888aa3ef0d443958b41069a0d3c482854d093e12943c4879304da34f48f9c7ad103547c62d089110e2947be01480270e99383e21b8c730736207470751dd8b7a47cc6ab51c19692006c00c8a50a36b0ce493b51af8b1a2b82036c89900d9466e28d91b50a2d465e0648104a3270e1c0648f5e99e3092c1508b4c92ab12344aa4015802a33c28c2c015232545a600a919a8a3f005428f4817802a205a8a8c0152381412e00a904a9bcf00546f35139802a44e252ec01514b933ee00a8cfaa1bb00548b44fd9802a3f6240cc0151031343e00a8d0ea18300548cb4971802a25c285ec01521b9024600a8090a127005484950b1802a42c258ec0151639023e00a808e807f005401f4def802a37ba049c0150125010600a8040a14f00548534043802a010a5a0c0151681413600a90c09fa700547e94dfb802a37ea7e8c0151fa13fae00a8fea9f9700548264f5f802a3f2a158c0150561204e00a88129c7f005471f4d51802a3542722c0151c89327e00a8c9e99cf00546734ca3802a328a03ac01500e9326600a8c9898f7005463d4c9d802a32726dcc1c503720fd2222c3b50889337e66f863114e9337e00a8cdf143e31ec44c8f5f0bce07046dc88c0a11b1aac4654f5f802a337c50f915099bf29d47af8a1f0d0a00544818cde9ebf22f47af88c2a087152429b500f85b249ba7afc015084a11bc20a8dee9d9720743c94e538fd233ba715c1c30d1617842ee85129c430b5c15e4af995f236e64818a749b4b10940df88c0960306ec2424af9884a2ba445f4af1837e084a576c5631c552ba653a8015143e31ec21687fd003e200c51f88091016010401f8043012200f40498d0315122ba447588c10d0e3f4464f81c3151613442d18a351ca616a41c28337069e241440e884114861c643cb89eb14ca14543bc87c723dd2ba600a8a1f18f60054216808f008200fc0488a751a06240c46081bf0386120c1c2834f08d12b7600a8adc843b08741304ae18d421b9256cc4b7096a3202178c71915b22aac0e882f0959b17fc2b685fc955733bc5558acc85e344bc633828b059632420e8c25505e21de20aac1130bfa07440aa4add921242f256cc231159b08ac6414acb88924152564c015008200fc19b833906762a2449a8a38957708b419e8374939f11541d8492f8c6e3b2a3e1c7c3115121be4878da48db747dc67c409b8e56211492e406b83d204ea017c86f0e2100ae09b83b2804310240708378802f1ac46fc4015802e00540158b01005e29d401089cf08aa0eac47b8d810f5e09bc018c31111c100be4e7802100562c0422a83ad002a2be447b89d1201e24ba015c09b002e00540158a7500622bb400b8015005e4964907406994c6007a015c09b00622bb40158021139e01ac00b801514762aec00f87e914c62bc457c86db15962c445298add1caa28e42248da70756042c135833500d2243c57492130c4a22b45708ac39542385484e4abb80622bb404d8017002a2b0c55d8a749587008400b801514a22b0c51c8da7021629d400b80150db63e7c52986310c6e189456e8ae915c2427465c8d449587026c0158017002a2be436d8f9f14a618c4312833b08022b7410d8ae08137005c00a8a87013634ac53a409b81362c0400a801723ba294c0108af90f821f1c4818a3b1146189431e8185158628e45648da6813700844e784551e52026c0f883ac813700844e784551e5223c41d588e10622026a43fc48308fe21fc4894a938b5e2a4a564c02100d6005409d83a9012a078c13784870f520cd2561c021139e0054036c3ab075e114c09d406980d20054454848703c601b2549c6ab0bf924be84688e28e0b042c21883ac85371aac467402d8b5e1a5c2fe402b802e005414d8a8b14ea005c00a86db14a600ac52883bb159a00bc92c8a43003e1c146d2863100591c160188aed002e005448188f7150e298c580402d925e228a015c02d0056257431a81731c421c14497c90323090a6e4978aa1153638546978af905362a4c5618ac895272a4c8218b01159a1f1c6c0429b802a005c4978aa115f21b6c5298021153634bc766803115da273c52883bb159a00bc92c829b1486007c580881f1ebd2b269498ae8952700844e783ad021604bc570909d15862ba214dc021139e11541d583ad11ee005400b86db14a601a452883bb159a360414d848703c604ec5498212925f005400b8af90db6294c01089cf125e2c0422a88f7075a2b6452883bb159a2b240f888e295b300844e78455075623dc8f88ac911c246bc94c4ac98042273c22a83ab11ee099447188e10137161404d492f9b72005400b8af90db6294c010844915b224bc78e8a86925f231c00a80170db6294c48188a10f8e28ec1dd8ac9158624ba6dcc015002e2be436d8a53248628ec1dd8ac9252a2a1c4818db8a52b00c455d8aeca487008457c89cf00622bb400b80151fbe1f1c5219243003e298c6958a86a087273c01083ad0216005400b86db14a60eec5648ac3025e2ba4570909d160223dc821919e805f0084015802f1b971ec46e55293804247c40348017002a10c422a844908a22c040cd809b119e) (ReplayFast.packedGroup 6 0x2a45a483a781ca0edc1b940a98152029c9014063813a2db43dd83a7069e2d644568a9b1a5e0d345aa8063011609b40338d0516ea228447b8b8118e6207440f878b16e10e9e03380631d7e02745b683a70ec2130450f43a7813a3be2031cf6716ba018c04e8b6d015602a4053808b011202343de8ee124ea041c15482a7044e22b455089c925de2d241d38628a5df0cdc0728ed906ee0edc2008b5506a62d621d3c3a702d118a60318ee1020e02a4053808925de18a40b44f67813a3d9c5b64ee1813a2db43de80ab014e3b8298dc6a51bf14c6620088aea61f18d4452527986ae226a7b3cd1d16f10b3616682c905153bf63d2878a9d3b2cf47514d4f8496353a5a6c8f712b9027604e8b8116f23e6c5a68b490c7a2de2314c62902813a56085802c9cef252c28944d5923a13543bb4d238b86348a729cd3b14b23a72678c63301fa414a5a6ce53169a2df473b8fb519e139de04e8b810fd23bf45ba44458fd211125a6cb79013a2e047298e77117a23047b383fb0fce3a545b8808b0112023421284151cd249d47de8a99169940be93c86e89f6320c4791c8fb1df7113c4704cf199e22dd404e8b8116f223cc3e0809d1df62e02678ccf11ca702747918b8099e32de474a8b71205e2df43f4808b011202347d88e9516e240bc5be87e90f2e394c04e8b81044e02ac05480a71cd2362c451848716aa12245ac862508620d041fd8b61115e04545508ed1073a0e8c13b8cf0a05f02745c08e7716f223ac45e8cb50fce3a545b8808b011202347d8d2751c322d366ad8b4c9ecf022c044808d1cd210945aa83b724e932d62128cb49d2b3a545bc4edd8b8e171450f4e9da05e174274ac09d170221043d780670f123a5474e809d1f613a763d780670f16022c1364e95813a2e0474e8f6716ba3b745b085a70f5e3a545aa88a1022a23ac987930516f94bde19c839ea1bb27943224f6796f239dc03380ad014e1ebc318851b0a3212fc97b90dd0bcd3a7604e8b810fce3d9c5be88411d394c5e47b8ea4a62b0d3465653138e3a08543a3531188aa0eaa987c4d309d217fc5b05309940a12e286cc41511853f8e05580a70f66396204ec09d16f13b5e063889a960b0ce47f14101803a040204ec09d16ba18c45828b711dae2dd45318d4916f93d5e76788d29daf24347e08f56960b02745888b5c813b12ac5b48b05013a4c245b88ed716fa3d9c4568aa115362a947d18d2f149e3b745b086a112f63a1474786e90962263c17e901521b13b5e9848b711dae4c245b889031b22023404580891a0e49d446380ab0152122420a836f16b14c2698788c7011a022c044930916fa341c93a8903015602a4244841516b222843e3836ea61f4c245be930d920649b2984d30914c62dd448680ab0152121c244843107f64c2e78888cca61302b4055881d103e2dd448687c111114c1e35085a70bf24c167ff88aca60709141c153018e321de297fc34d07553d9e3f48b750f523d9a97ec7ed1ce14bee08a8aaf1c2a467a97cd05d05514bde2e085bf143d418e2639062a5eb213c3ef52f3919e4bc60ec85fca5df02a4053806302e605c40618106a5db09bc1d852eb8c8a22b428e87e70fb93d5639b84ba89573d5425552e98216359a973c5c91135456608986b30bf915c62b891589b63368c6978db0998f172c66352e5955e2ab47d18cdb1c22174296dcdf124e53df6033865f0a6a3df22b1c5630ae221827dbc5350cbd12ae2558b7898b71e9c62d44ab8c6e12aa033c06716f13d361c380c31ebd3b960fd86e89d7312a42794e6f83320fda646cc8d0b2132a650d859096a31fa47db406780ce4b6a52fcecd0eed019e97286310e56297c5ba873125ca02b4053806725c618943e08ca894bf297c3cb8ee494bf39bc3958b7114be2df43f48a6317022d8439892e5015a029c033863125c62d44654ceb9095214525a8d2e50c622d7431b8b690b4e18f45a48b710de622540458089011a22743e38b4d19522d4434a869711be436c3ea865e96a328bc7518f4c94bf297c6838b509cdf18949724a5fa5ca1cac3128a5f0e5e2dc439892e50de618c475c87c7113a2d3470c87e70fd222f45be4a5fa5ca297c6a586311cde2d72972c72b0e4e2db47cf8b7511462dc447b8b8114c64b82654c8970e2e296466d87471c3222d41138ca8a5c7128c26852e192062df296fc1990cc932a66548b50a5bb3b3c4664efd815a02ac77e52db8e4e2db296cc3b515314b5e52c8a2ea5ab0cec1dd8a98a5a727ac4e98cc2a5a316bc882829aa59f10f441388d285ff10f4413831904a60bfa1a5c92106954b362df9216a59712bc3ae52c984961e3a963c17302e2030c0a04e11895e384445652c581fa179a961c749111e0dd28bec51922fa146a960c805098a1f742c184aca57f11241c281b518ed4af61998882a3e71e9c8f952bb885231ea805c41b20152cf64488b3ca5730ebc31083aca56f007408152b1870e0e0c0e092b0a56b0d3c1c192b3882e106403a52b185ce01d2957c35715114ab623092ab909223a2177c2ef10b54aa62098191038d4a9e4ca8ab2a54b16ec30d85e2a54715640e28074a2a716d48a952a1869e46f294fc9e50c8a27a4467856b03aa02cc0d382fd12862534633897f123a478c0c1834713d54a7620e88bea537230445e841f05614a6663d842d1181457e72189c922be))) (q (q (ReplayFast.packedGroup 6 0x4efe168840aa77b16ac2d68c6ca7770b441b853b98f5620e49dbc4e70f194ed60318e870032006c021878ca767018c33a867100e94ec62df85c1007d4ebe171905c9643018c5904fab80c61b3c3688faaa75b155c2ac85eaa757018c11f916d0ec2155c95853a98b8e04e2959c06325654e9e17382e507154e9607c907ea747018c3d785150a2218f402653a180c631ec3ef486d8c1a18543138138805f21b4017539f80c6006c51d504d80c60ebc3c7904d0f153fc67f888609a47170c3338d230cbe413e0dc9330881b07cc82742c9876a095c3cc871904661d2452b8a6119e631f44998d5526021dec1cd839f03a20a2c1b883750ade076416481af1f3210329cec8970f1e420c188826ca7370074268807320b94e66031867b0cfe01d29cbc8d3272b3b3c9805393903e3d5c4d45389869e4e22754c8491d5145763f1915d0fb94386031801921c14e463f0938f86160af29c6cd5b20fd4e2e03186770cf245a4825538980c6106c82588c103860e129c3c0631206343a9c2c063101a3fbc52e538380c6133490e875d0ec241b42ac82e500e94dbe56a8bc71f362f3c3e18bc911463fa4481936e8f8724343e149518af6129429b417980c614b403a866f0316198206ecc91123203740bc895094171ecc5055381826a0eca9bfc35714a54df600e813aa6f72134474533183d24cc29bcc66726ef0fb43f1537586260c2c3ef537383220fda9b8c4e50c193b863e28ee0a6df2f145318bcca6db244495e536b84221c4a8b8c64b0c8a075c8b85369907a237a9b3c7c511154d9622c845724e94d8e099808ea6c307bc06a4c8d8d42169c5578aad15663e8c70a8cdb149e3a5c74785f9115a22c457084b7035e13643fa8c8c9f7f222444185890fce3efa7a1c43706823d0a9afc7d90ccd4d7621b834107454d6e092808ea6b3298c5e4535780c61bec1078fcb110d4d5605f8182a6a740543745351834e2c0a9a7c26b0f154d3621b934b93d62ab446a5349921e2f0a9a3c6b3119e07643014a779a5e26e446788cb0c8a0bf42b58a76a68b1ebc3c5534397760d045dc53418d2e1b9299fc719267b1fa499dc5a7267347f44564ba397e62fbc5d18bf116ae2f4458d8444a66f199c32f81b903354cd60378692a6672fcc3f48beea663032c0cd532980c6238c82688dea5c3018c00c851ea5271c6494952c18e323eb2949c7770f321e5c5d851ab8252041c0b951558aa21a4a8a7c5730a8e168a897ce630cce197c884c1b90aaa1a4a860c265075542b60f88edca0d311948f24d9b8da6366a657ccaf1985418e031801b00322a1a82dc5170a32153c268504d83de33827f1c2271b813cb61198d409e2b012c1544ee180960a9a76ec3111d0d3a4e09b860e9d0f018c8604e6b80c61b548628019242639a6020803f0765383e1a08e0e9c5f223482d427f86b609fa0c2c27303090dbe463836e823f0d6c08f4ca18e5e32825bec33916f937961aa90688d1b018c0da80748d131a24038868c9483434c52044418812110213fc27304fd0616463818495b3009c56c4ddf807646aa1b7c35b06dd047e463811e9a3b00e48974ca18a464b025c0c33b1cd52df61db8e9296f302847964b758946418a5b8caef229d2db63ce8de496d3126c8844b618b0a42b25aec895209915963cc856496b320ec9494aed814a2bb25aac84120712d2624791548c530c2415e44ab81963c52056c4af0a2102ae28b85750a35029e03180190036290a04ece2f011901ae065806a811b018c00c801b1681022e5d98269188502260318dde80cf3024629909d1831018e04e8b6d16f21eec45092e116f202340458089015a49d4031806716920edc5aa8e69170202745b6905f16c234745ae87bb09562da49948a211f46368c5508f1d0c522d62033c09d16da262c5bc4065882a2302031c0a7013a2db45bc87bb00c634ac5be4063815a02745b687bb00ce019403187e704861d7a053c09d16da2de468e8b5d0f7612ac5b4806720be2d842d38ca11702029c6cc88a11fc62dd44818b7116fa207c76e40a7813a2db45bc8d1d16ba417c5b085a701561eec05382a9044e02340458089015a49d45aa8339131635045a44ca196f239a46c98ca09a0f089c2578764994302745b687bf0156029c04586f384e20a9a056cb79013a2db437987bb20be2d846838b7d265228846d18ca1013a2db468e8b5d20be2d842d38ee10f7602b4053808b266217e48cf84d30216146431e8b491d4609bc7435331813a2db468e8b5d20be2d842d387bb00ce34cc4508b491d462d5468388f716fa467c5c0810b25ca233c2188d66a65f0d041cf532d869a4c42995c43721914ca603187e7013a2db4033875d265213345ae5329813a2db403380630fce4b2c74b53278b76226a992c69b0dc94c8e69d8e969efb0dfc44d4ca189562da40458089011a1a5434b90db19423df2990c35308be0eaa98fc6011a2225ea98ec34d25df04bc1d75203825e4bb27d0c34d1e9a4ae27b3c6270a353be655c87de80c7018c5bc4edda5ca3a12031c06316c23d9c5ae84ab16d202745b6898b0f762d2445088f7170222b43508ebf954221645524a1f903a3e82031c06300ce3b7444d46299b4e042c84e406380c62de2054c4012509018e19b8f6716ba022c044808d00c6031c1ab80cd06a20d545ac927516aa10044598aa11392) (ReplayFast.packedGroup 6 0x52ac2de94dd29820064a6d91dca98352dc69b94ab29c216f428484bf2982024c849886f1641538669b94ab296e16f463c801b0032537446d8509114629d2a6fc87d00e953762de866129b75264a6cc5090bcd52de69b94ab0b7a0264189830b060a4dd4a6a8c630e5614b4048850909f2141c2f3949901ee030c07a8d571a1a01d422b86df29b21f1c12382e9121e52daa6cd491060a0c4ca5094af9876314462794af188534de731949f29aa34dca5c865f16c216149718073272134de7318d3700361994268889529af01cc8ae54d58626431c9c854d3803215f496fc5cb25bd53469f48ef386a23bcaa67c33b289d528e5fa8c5129462ecaa66d48f0a92530ca4c8662a9972fdc6298bb5030a2f32a64d3e9071148de91b8ac6a98f52345f48ea317115316a1f8610a9870d341c354c18d92006c00c90a6a97f091c17454bd869a38c2a5dc6cf0cbe52e62e485cb012534de00d80191a6e1342a5bc46d0e2952d64838886a9330314a4c54b3819612aca4c8172a96317242e58090a95f298c62454ad9c861d12a55c1f303d6355aa54c20f00e9529e03e8bf4a94b233c466947d103e5202a51c185179552864888886a93f07cc0f58662a93b526c03e8bf6a93701f45fc8bef17e2298c5f95499836a066a8d9c57d2365525e0b781710376041aa4ac5a7182d524e60285a7182952466a888c2a91f4fa41c1548d97d2169c5f3548b92261222a44c5c30a1213e430654878d9e198aa42cc3d167e2dec6228bb517c62f34164c3390591520e6298c190d4230caa3ad4751821520661686a1182551fe5bf8b43176e30fc6238bcf088a2f92a3ecc4d182a1a84617547b98363a5c6055479982e1a846185477865a0ba2a3ac6a1185551ce20f8074a2630d3c8a15079a0f2261421e913080d3418c0348a3ea6e74acc9b9547183d2032c0a0546f8cea3eeaa36c07100e610baa35c91126d53ede2e48fb6a8d310cc21a8c66a8cf08fc1c54c7f922231faa32c32728c71144243546186661eb41535267869e499a74eca2f13a63a72a2fc4bd0a2a151c256545d80ea516e9f493eea8b315549f44e338b4238ca28fc62b0a3d515e44d83510085515644b8386a8a7171c0998614a8a31874962544384760e2a975ccdb13ca4baaa1ec0fd24694f2e39287a70f15438e0bd90e2a5170c3c13650c59cc61452735cf251a421b5436992e091b31c949e5451f8e4a1e949c1402b8a3e1b54369878111b6235c0158e6b112e0232015c6d50da62364135802b112e50fc3c9402b84d600aa46cc355003209ac9c0478190824a2a28fc7810a3e38d23c0d4270f021194233941a8f03509c1aa88e90f0e4e0228fc51f11d24deca1e943f0c2a431444c80410765147e232846711b2506c28f80930e5a510c1d487928a3f147c3c0544f88024c644db83d4a89b05d4694544b9a3623042148816a89304bc1d853718c324dc2a23c2650765511613283b09ac31ecc6b05443803613ac86253b790964edaa20c12b076150fe2778042a87b04dc9ff402b80560ecc9c093ff281250e401f402b88ce00aaa1dcedd0f1d316e3928c5aa87313bc3c9543788920fcaa1acd21286704d4a045431a09a3f7aa17c137284550b679286190aee421aa15c305110d50a600c801b14a9509e09a85c70c2950962298089069a114497083aea847211442192e0a84320e441d92e0933326644a0541f8a6a4572a0ec34d1fbd506e27784f12833006402154178036006454653b5869a4fb23c0d3b5011a1e0444a8614a82b122c29054138e524eaaa08c1c30205503e42388e8a81b0d34860540b80ea133c2f154098e5a00faa03cf5f020650160378244a8071e2c135809ca8030b7419a53ff9096213497053fd84824ac43b150c5a18a171430a41798d7a05e248fc91f0dd54fee1a88a54a7f3169c711430386060cd29fbc9030902156417080751b720c043fe8334a7eb1204241832d037e01d29f9c2bd0fc14fc622c88e0a7df03e41c253ed84d20eba9f5c639069a4c7409791371f92387c04453e98846108403a53e5a7ca19829f3c5bd1aae4f9632f81910a5a01d279dced1130e1c7c79d53e3912a1f949f0cabd0c514f7e2e485cb14853f064868fc0a7bb186c7a353db883a41229ecc7c71b8901b6020806c99cb18c43e08fa8939f09a422a89cf075604ac44b8c7519ca35da9ebc67f1f954f564818de6a7a7013428953d191e2379a9e7c3f703d606729e6c413082201d29e5c7a501394f2620f93c7883a01d29e2c44907554a8620792a0a78731ec46153c187da4e3a95dc833106a0062031c063257527c603189f0a547018c95152b180c64ac295ac06325694a660319298a537018c94d4add80c62b7200ac063002946160319184a2d3018c8b4451f80c6147a40bc063102d45460319150a097018c8254de780c6379a4fac06313e944e6031913894bb018c52e4cfb80c633ea7ecc0631fb1206603188189a1f018c687497180c625c285ec063217942c603190b08033018c00c401b80c6006a862c06321893f4e0318fd29bf7018c6fd4fd180c63f427f5c0631fd53f2e0318fca8563018c158481380c6204a71fc0631c7d39460318e509aa3018c6a84e4580c6391264fc063193d33960318ce499cf018c673404d80c60132670c06319c101d603180749933018c64c4c7b80c631ea64ec0631939)) (q (ReplayFast.packedGroup 6 0x32c15e861101320caca5086deaa6f065404755358c2254ce09a803eaa63197ca948664aa5f20c41ee88fb11c14d0e7de9342aa5b22641d5552b886e2f4aa94c1ed2931549e6978ee2aa4b2fdc21b8be2a44b05cc58c9224a9fb08cc5e654d18ce6392259ac32b110d23763348e4887bb2374a6883dd166a37763a887591b8d2cd659a855507ba1f0446e83c3086212bc27c84d10b7a19a433993b30f8e1ebc15c844f2a1a225c6ee85330ca2195c9ee83f707f64acca7e845d08b601a6a1480a7003201a2a7ed48528fe3c44a524ddd8fc20c4ca7385851bba024a1eec8dd29a20f72a74c66703721a4aa68c4a3093e17243f1937518c60fb433381f329d134de15c87e287bb2cd469b866929a219cc1ee87c512264ecc2f0850911ba14343d9844d0892104419694fd0572543444b83f7091251c40b78af0a9fb4ecc20885bd0572543444b8e6f214d0f7669b84cd11ba113422583dd0f9224fca7e552391360d5c85355218ea2226a1eecb351a6e2374a9087590ea24ecc2de83dcaa432cd469b93b30bc223742aa8411066252fc1a7937705ae0fdca8fc19914e952fe15c94be90e712ac30943dd8572226c3ef887307b9547660c8bcd17c62c145cd551b8d9e211c52d551990621f7aa87c6cb13a94dde1a793769a6f2cd446e8e490ea21e943db94d11a6d54369ba82b90fbe1f8c299884e9a6f392469b85cb0caa4dd43ee8093109d34de9ba95171a6e14cc9bc4d37a6ea34da40ccc9f083a2062a68c44f11b90f761f483dd05d15226365948891bb2cd4a68875126ea54343dd88dcaa1b408c5b081f30035237646e94d10ea24dd43ac8b350aaa543c32a87dd0f4a1efc3db884f2a1a53aaa8bc6510fba1614427550f91ba53443a89375166a1d643a885550f7e1edca8684692a12528aa86d4ef29452376a6887510eb22cd446e8dc72a19237632888dd0fb95436a6887590ea22cd42aa90232a1a19bc33485090a0e543ca89c5cb14e9543ea89845508b2543aa8acbf51e3a2f2aa87d3752a1d544e9b593e92a230e0c1c5835102055436a6884cd2a19543e44d835986b23e0c69acd350031408e2e49022aa1b53443a89375166a54342e586550fba211c22c8b20aa1b4dd42aa845929aa1a4c0dc86670a665382a85c35114e9542644d8351011d408e00e8535204538fe4818e3eaa0f01f45fc55058cde01d2a81cc090b4e3062a7fc351214d53ee04894e0a9f32f9c605836f177948ae5fa8bcb0802301c5fa8bb317322f2c07283bb067648aaa7bd4f71162313aa7bca9b1a5e233462854f5838607141c454eb812e53aaa79cbe9022a2e22a78d3e928cd53be1a6948ea9ab23c471f536b91fa4daaa68cb3529e207cc32894d529a2318ca74c5850035534659a94f10ca253540f994f3276619cc2f086690ca6193ca778555095e1e54286850729ea53dc36f8469212624fc2c294e90fc2035471082d507525344150949ca9ef19cc0f988dd0d9e2c7400c90630e2e28fc5a8801ea9eb07cc3e087c529ea1b7c23494e9162a529aa7ac8db11ba21f2a79c5551c924b8c5b0801aa9e353bc59a84f9095e1424286850729e616f433486750bc219cc9d984bf29e253dca7a94f90f8e1ebca7d81ef03d6023c06a8351293953ee2de94fb12ba11d496354f98ce616f43ca94f903de07ac04780d506a2536c3d994a2a9b730ec621871929b553e633987952a0611a2a7ad4f529f21f1c3d794ff0626539c29994e90c42199c99883aea9ff296c2289063284a526aa7cc9130f2a53fc1898a75003224fc29987c90cce0cb4998816f1aa6122416c94f90fc553fe3ca94ff2a074dd4a7cc71729b553de9d986690b7a1f043e294f72a0620d423481eb0cce1f54a7c94a6aa0719a49d985bd10fa11d40b994fb011e2c64a5354fba9f611a2a7bd4f7106a20cc22990e100fa54061a68b14a9ef296ca7a845110fa43842378fa500f953d60f781eb011e0d5406a54f1966a53cc25f86730a0e13e4257879529e2116422b95010f5e53dc42394f4aa0353fc42394fca9ff296ca7ec01914e953ee9ba94d5012204fc44b865701a953e6835808ea9ef296ca7ad0630032029c00f8a3f0e322d42a79ce631c9200742e49022a9e32cd428385551062318c26893b311f621f2a77cb350aaa13e4a4481f30ca21b24a6a801b25c2343426854eda7d20e12a15c313285553ae04c8468a9d30d540495023a046199aa6dcc3b189e2d44624549f980e3a5c60b5023837207ac0cd4d37909e527c3ef4b35966a1d449ba8d37204607cca6987bb098229d2811d0231669527e1f48df6a6ef4acc1c44b359a6e4ddc2de949f1186107420f83e1166a01d2a4fd49f26ee52ac69b94db29d2534c25f8a3f0126295454394eb0f821ebc00f8a63014d53ae0498b20a9d3112c69b547fa8fe3132a6dd377295634dc7db8cc727ce355c0488a3f01260ae41f088c320c6527c52a94db0fbe1cac0538a63003e1f0459054db8122024ca74549f889e34da9bbcd371cc6527c96f937729b6539446e858529d3006c0498a7529cf1f043d7884ea9cb1f743f0889507da1992a6dc31318c602429bbc65f0cc622549bb4d379a6e1d449ba94db16c21eeca71c1f329c3006459054db9a6e408e3a893751f6e1eeca608a750b96408c00c54c183d6023c2e58660a96f3edc3ac87511b8e29d269bd4b71a6e) (q (ReplayFast.packedGroup 6 0x196c3328f8b112e0fc43eb92809a530fbc3f1465b947e285401983c30cb60fcc69487c7255e56062228a3aa9fb535c1ee80cd1b6e0b24a7e958125be1994abe872b1f173e2c3f155818cb60fcc3d783572af953f63dd8db6a9af1f046dbd581059203341ee95911b6e53f4acf8b190a92535caca54fd819a56241ee80cd2b3256426dbcdb707ba0334ac882c929fa567eac48f89912e196c7c454fd9632152458c865b2b2e0fe415c841300e936dea7e84f90a12564416480cd07ba36dcac485490cb6398c1f983f50bce0d5c15c9539212601d410791f0ab2b2c6432d91df2b3a0fe415c82bb00ea070453a959529a556761ab83e301224bd2acdd5832b33196c1f9959786ae29d258ccb190cc953f63a882c929fa0332acac1f101a9535e36894d72b271b441ab81991d3e534aac8c0cd198e29d2ac7c83f11f62cd2ac6c2c9019a4f9420e88c2ab03033439582c929fb49e453a53df8b0216143c942c9819a0f0c3ac83dd095e225444c85bd0b96544c3d794fd1cc61f043e3955914a6010401f8a3f00662854049808f27be007c51d83b32426111416454fd8f76544a80dd4fd17691d6606683dd069e1d64ac085550bc24ecc959901b26ed56062849580ab17429c849558187ba03343ac85bd0bce03fc1a784c92566533682480748eb303341ee94cd0eb23922a66c509019a0f74a6692df1bfe12bc3ca958109f2562c3e087af2afa543c793ca8b148628fc00f8a87151a1c643f48f271d2d235e27c83dd11ad562e06683dd299a562696f8a74ab0f024cac155858d72560e3ee9559109d560606683dd0eb153463318b1987ce1f8a3acc759069e132c9598b18a99b0d3c2a48e6325661d6458cc3f11e0a4ddc15c868c819b03348228b1929a2240c45e4b19819a1ebc06687c11631425e04c90969ebf16f4a9885e69633533482290a1019a1f1ca4e8f5f019a1f1c82290a1163255f60488093011e01a2abcca6317dd554613583aaa99b03344378f5e9f43556c95c4f5fa08a428406687c10f8e1ebc7af957d29393d7e06690450f5e1f1c3e0850d0a12134427c8e631c9242841ee957d1ebe2254aa8865e9ebf01cc0388e631f423e0c9818f132ab21f8c2e185cb1c4255e47af4fa19cc6359c1a69567048a53347d0957fa1321f72abec0cd0a1243d2abdc4371daa31ca789d55923be3c4aabcc8a308f64b1cab38170aaef18ec87a4ba397462eeaa44c7d51135428606685091f3541163dd80cc9f072264332893d1f05033685087510eb20334284904509f21e943df87b72912528c6248c511886207c3398c0717662fd464f8555095e10aca778be104ae10dc1a08c73056e2abca8b8fa31da20e8c0858e970c26305aa44d0a129aa411685087a521421edc82280cd0a1215548508c4318a2312440f8bf50eb212bc26687bf180e528c9f494ef17c231cc5578fa31d2e0e0c60b889929fd411606690a1208a13342aa8759095e1a4ca448c4f180e305c74b8fa315425454a8594f4a08b0f74822557582564b82ab9c5c30d6e197a8ffc5a723fd3e861a691371f4155c674392e1076155be5f9836f179155b6065803eaad75204aa9556783e2559aab4d47918a1559e0f48662a397472c6055565aaaa232a066d0a10f6e0332ab1c6bd0cc60784388556181f6179a8efc53323bd0c8e094803e856f0adc19182e8819b42843df80cd0ea2544c44d8a752abf0d44a51555d807e01041d842df85be10baaa4c5330d72197aa7dc8991cd105ae6098ea31729033685094d5019a05ac1ecc5cb011d0bd61ec82f507a948ae78e8be882d703343688661032a062c85081e903c21d44a8484cd095e041c284850d0f7e05ac9158c4e819b428426680cc960300640c7954900e929b60db8a6c819b0f7406685cb21ce52c459040d183822c02066d0a10ea231e426587bf0a1a1424257889b01a2535c063801906a20334aa48075189e48ac106816aa96f434c5b340d18ea2226c33080d1296d535e36794fa846f266411b50a1a9ae4282aa1c34117c14286aa194d1214224f4aa0c52d2921531e08c8ddea143428456e9542a94f531c5e850a1aa86534485094a70a1213e4aa084c92921556e061803eaa835344731865f1a365542a53d54329a20f7449f94a729ba142427c954111ae1b7aaacc7dd061a1f8aaabcbef18e62f6aaaad553103e2f7c84d8bf2aaa72fc484d8bdcaaa339242688e6300e201cc332893d2662184484c86df0fc2026415e554f9092431aaa6c095109d550e85095430f6612bc3ca94daaa972fcc78e8bc8aa93212415b87deaa8f0d5404755458fd24c62aa1d0a107ba1f2427c94a72a86235e46b9016aa871f2439594a320d629d246bc72b127e3a9436888d716aa1f7c184808caa831cac49f860d1a421b3497094230fbe1e4c15b8628a94f1caca53553f98ca4c62a9ec23b070554be5ed8a6317bd428685094d7912a16f4a53c4d11cc6535a850d52f214223743e294a70aaa4fa472493b306621f141ee953d10e21202a9ec5551c924ecc2f0953d0fbe225c58a553da7d20b5c1c5553b841647c2850d0a1127a14243e28e632a5e54dc6ab85e70d7a529c07b808ea95310041ec50a1a1424aec53a50a18a0e13e4284952f21421324a6e85e72a6214cca9c86df122247c443e94a8aa73184406190a6a1431344731807100e6197c33287e12142) (ReplayFast.packedGroup 6 0x207c96f8cb3115a3c346188aa30d4e3d447b791a0a5bf4f3496f87d30a6a527e7378a74a5bf4b7c33285c914e950de9f2866311321f4c1fb42db88220b6c1f853c78ff6107a9b4c353286d3be69d98d569bff534c66348198d9e4da232cc3eb0a5e199a20fc0cd0cb21c9c3b18dff10323be482293c7193e3c2420f80750a5a4b7cac353c78e4e0b8ca8693c71e113be639387b910e23be240cc819117939be1ab8e6e9bff37fc1208c9e8cb303343db87270cb141162e4935e8cb341148d9865926ea538a822d04526ff1724a895045a6be411453a4659a366560c29a86590ca214b4aca959aa08b0d5c0cc925d198e199ca8693750a5a14cc03a904500314d7e29a84ad0fba160cac153358b92172c52a52e39c1a2332957d3b30bd54ab627084aca4bb0664663916f07e6199c9d98cb3038a152c34950a199664246388850f0e1d0f7655c83dd048541160f7904487b317241ec5045838603527c5c353255d3de641a925c996719aca824b218a6620cc3ee475988961d62521c6690bc50b26a1382c88ea345bc9d9464f9f3226ec18f45db80e64cd2164c2c90c290f7617183f485931ca401f40cd80661ebc01985db07ba405c066419b8b92006c0cb8666819b00cc164864f0aaa1ecc3d58751019a19e42e485db093e199c00e819b03c2327c1ee94a3191245a4a7e47518592193c3398c9f0aaa1d44590464f8bb60b242aa83dd0c9e033400e85c9093e199c0dc819b00ea0784a908c888c9f0b241ee8a43276632cc24f865722de225c3274cb3948600cc16493b30e5634da521c751059215547c5464f8572193a3a8c7a5006700cc3a882c90aaa13447bc8c9f1486322416c8cb2948700cc3a88e630592155426885c90bb63de43338679003a4b8c521819b012e560c01987511cc60b242aa84d11ef2327c9718c8905b2535a521c0330ea2398c16485551ef2290c64f4ef198862ecc61d8ef117953de601987510592155426885c9003a14242838e630bb644bc333866f212241140cd81e11ef14246164855500661d4426885c90bb644bc3378e630cce0074284850725c641140cd809703c21c4c8489582a08b0b242aa80330ea23e2e26885c90bb644bc33780751643398c521d2e31a6d1d463a884c120891d463dd8a4329aa290c3a880330bb60b242aa83dd09f2141c260951b16421a4c0c881c51b720fcc474889926bd2c86956866f00ea34dc32b916f06ae2c82521c7bb0bb60b242aa83dd148601d40c881c51b720fcc44c83570cce14d429982bb1643023c5904a438f6e1d4416483dd09824f1a4b4cba504ae2f4a019d49f006612fc8504033ab12176c16485552b1a13e4a4f83dd12d219cc9d985e10b7a12bc5308507097e1f1c5218657032e06641e192ad2a363e2cab8939f20c6029c93a9073147e00cc50a84451511290e1e1916f26fe0d4c1ab92af290a28fc00f8a4300662854ac0549f8bb60b24ac886750b7a527c066801d093e128c333819b012e560aa4fc2c9293e56441ee93b32b0a0ae4644549f85925644a4f4a61a6ee0d3c16b8a60ab231f04ac4c2c90aaa0f7425f80cd2766562444b951f22dd5636164855507ba1d4426380cd2b134ecc15c8d370cae2372ac2c67327664f1c44b916f033255f2a4fd3b307ba1d4426380cd278f34dc15c86570a6645bcace83f48cb7010c01f861285d30ae412382e88c9f4ecc3f186572b2e45ba174c331279a0ba22edd3c7059219442aa949f0cb61b2c36485db0f761ebc97195828bb7196c36586b70592194c32783dd0bb64ecc25f80cd22de0d5cac54ddd9762312c61c8bf317922e5c11983bb0db523769e683f48cb7237436886cf059219442aa95851bba4b8c32d84d09bbb37749e3558591ba0b249d986d10d9e0f7432986512b0a4284aa7801aab0b45bc44b8d3691bb527c9e382c90aaa561446e90972b124b8c3d79516ab13237416493b3097e0b2432983dd2b112376ac282c90ca22374251955921e15616a4f93c7059219443a887a32b0a55faac4c0cd22de0d5c8495585a78e1e8c3a8949f05921944ac2549f8f824f1aa44c30d06121e4a9e3d3c709460b2432884af18c646ccaac881d2502006ca44949eaa430b64a7ec2d508fd535e84888bea93f1b4434a8c5111962abc7d1949ea91312fc9e3c2c907ba0334acb86530c9e0fe4a9082b927663922940c6c90d9a006a8efc23b291d43c635c86bd00353c9e1a7840f1b6f0fc418084808eb30cac24242c98592128c24f875896332ef41198ba49593230c26193c694c34acc1f84a5394961ba246bc5770b0a221a3acc5c9127a477c32dd55900350f9e5e48c15180a2f7c65d8b96859336dc16480cd07ba196c3ac8cc70cbe1984ac68cd707ce235ca4488e891af1f04299809129ce1f7c3a894fc8eb3196c6db82c9019a1d6420f841d117a01d4475889d1202152496f958a8eb30334a6b865b07f636dc1648759095e1e5458c88d70d96564c521801f14a62a1c3dd8ac91e4e28fc38c87e90e8a29846aa85090f8e179c51d80d704660dda58cc0cd059243c494092df163253f6395957ca5030f740668db7059215f47c487af2b3a226a878c0cd1b6e0b243a887a323be56746fb465b9b6e0b2406683dd1186196c66393e50122024c15c8e0321e2539a32dd4d707ba03346db82c90eb253f446b95931486007c5298a870f76))))) (q (q (q (ReplayFast.packedGroup 6 0x57847da8aa115362a946488ecd1a5e293c50d95bb1bf24822464c1cf0dd5179665992de89ab06440d187e70e322ddc59d8af70f2a1a5477c8c0709aa30c435286a7115a57847da8aa119223b34add8c6689ab064465990a1037a50da174ce45189e107c0668bb3187613545e5823305d216f44648a5b17ea01f4200833b0c5619a459a85e5155e035c4e4837694b7107c26a8bb318762f2c17488c92bb6173462780cd18861c645bb8af72bba4f34aeb8aaf155a390c66d8ef10aca40fc9138061140a12e42488987066e0ce4adf844917c1232606686952baa2322174c4d51796313c20f80cd1876310c38c8bb316ee2cec57b88510f2a301c1748a5b186201f4af08fb517ea579c96e8fa31c2a3b34add951f182e169c646909d0bf2329c89088cf03b2377aa8fc5c3255a29d4a7bc5c303320d5c92e8d7b07f21b3415d8018a5bb292c5508aaf207e37e44658061192220ac50e920998ce1644746d0210dd5296e26a841f18860ba46038bcb189e30ec38c8bb30f2a296c60b85a7166a2abc72185652b423a3259ac8cf166a09fc5fa4e8d979630ec621871916ee2cec57b8aaf155a390c890898719b63bc419f903f24112cd62d095b1279a232c467881d08625284adc95bf065643c4acb4a5b9222168435b861f2b36296c389883504165382174c0cd0d2a0ba4464c07d2ad22fd42e192ad14b6578c53a887f86ae4972174c6951796313c5d985a12b622444adc95b5103a0ba45fa840104fe53da26acc4f083e033461d8c430e322ecc5bb8b3b15ee21443ca84d52bb6564c5218b99186223245fa8b3525ba305c43f8aaf155a2acc7218ecd19b6293c2b295bb1ed2539491380611922287474654e5905213643bb4e8d98ce1644746487fa7d2233c84d843117c20d3485d887f0426078c04a92eca5bb16f430c92ad0bd203dc53a4b35948616f434a95690c324ab42f480f70cb52326aed834f25665704af1853310665744a7244d5989e107c0668c3b18861c645d98b7716762bdc4288795180e2cd461895e12a3e2fd47da88c909aa305c646897b1bf2232c17e95a289ab3ed438c95e116ee2cec57b88510b864ab453a80af2bca2abc5568ab31d9a336c5278f6900c2250450e92dd1052399c26a55e5919e426c2188de517c1568eae48aa1154a390c52795cea5bb164437248c99886107c61d8bb3189e301c38c8b3518623ed4066951f17ea1e54af08b7716762bdc34a95690d421a9435385c311920f5c038852d0cce4cc4a9048c98d4a2ddc59d8af708622324ae4843715422f84766834d2602092c1d543d78e320f5c41592dd2b750f5e633894d07960f5a7dac5650fea3ed21ebc9af1922068c7b484050d262a8454d86611d9a34c40ba95a305660f5aa8fc34f081e5794af38c7707e2547c0cb82bb0e5e2c8400d55e79862301c6278b7715ee214421895e3119e14cc4198c8d29ca1f8460b85db278235eaaf2c6952ad2170c9568a5b2bc6547c63b55e388961134a704a5b9066165c2728a5a966b168448895e30d7a1ae4a7088351669578e2d095b127d22444ada95b9066220cc41a94e10416122222ec45d08b65382af0c7f31f6a5682aefd3b327cd4ab6397853525594b7e0c892dea9b34ecc2de92af01fe5362aebc8cb119e207421895db279a56fcaeb82e9112e0d5c15793e70fba14d484955dd819a290aaedc7ff0a5a167426486710ab557661a48ddeabaf0ba49d955d1a7660ae4ae887e0abab19a44889294aba715843bb55d18cae0fdaae7c6e90dca40847cc8a190b2212dc2a18744a8e756fc9ed9472ab9b45a446155cb8ee217e2ae4cf692225571e50c8590ab8b4fa424155c3906a0cac225935709095706959834f2b7f0fcc1f881912b6556c63ff80cd2b6156f61a684e509c250946f28e6896131cbc58455bb84aa20ac98055b98b422444ada95b7900221f2adac075041e4282a66d3e9069a112495f94ccab670ae403a55b18ffe14b4335855aab5f00ec01c877aab5b327c9f255ab8a5a156a521c5bd0c56290a76fc795095e3b7c01955a985ae0912ad3c10b0c25569693888b0ab47004412884db0ef5568625b87f30e8917c62b685f1092e136aacfc9111c670844719559d8b42187c385559b9222168430f86b710fa32cc385559989c2010a9fed42507594f1e03993fca17303dc5624c97a1724f1a20fcc9729c6107c39388030ec656645fa8add2b2a01f2accc23d22ba327caa05595884a4f1e1208c9f1e1142e617188030e4e45a4296915c883f325c401841e992f31443df8c96a0df199c0dc9150992f325c3db93c717ea0dbc5e5834d0e4e538cac490451f4209048ae8a750a5a01d407990b8992f1efc5f08c430f6e312440f8795278e2fd46398aaf1d9a40445588f51155a336c7688437189e2ddc59d8af71766095c7b7935d0ef243243be810b0e3e0ee42698b99192e305c08c891720dd325e2e18c96ab2718cc62c5591847e1c9c89c8762ab1b049c01f4fa1869a1d8c1c387291f4156263ab88052561561607c838aab031c7c3bb4c598b7a3162a90c6150a02183aa8dd06d22a1544e3938f64aa1b170c7b252af8b7a03fc95755058b963d2aa7ec40106760f4a8dfc721237d538e3aa8032a9af100473054d3a79a4da29e3c41f22a206440d18807100a4f1c3f387950f7e2bdc59d8b77188631246288c4f1766) (ReplayFast.packedGroup 6 0x322452a42e98182314215bc0df15b104d6a988ac48183107c61d8c4305d2312440f87191ea62e6415b8bcb16ee2cec57b95e70f2a4aa461881350fce31ec40581a30cf2018c0608c071bfe2fd426a9479182e446c46585b30b622abc5588e431ea233bc8c38c8089ab16f440f8619055e179c286914309aa36246ab4dff8b7a19e49f381911bfe5754332853519bd03060d187e7103e1c645bb8b3b01822fd492d85ad2122295c69788cb0d2a3edc2d29262a1231c6484852638d2a19840c78a74a4b70cec1ebc985144231a2060c0e503461f9c38c8b7716762bdc3208191286e4da434a8be107ae305c2d38c8b1d46030451743d78b8635ec33295e324c504d6af380cd026a16f43398ac521b252442969530826b4aa462182e91892207c38c82b71796579c603813521b22fd41eb95f6a12333bc56c874487af04d4af390d907ae01c4a4843d78b860334af390911aa214b4ad5866509fa143ca3241359ea62e649548c07019a310c1748c49103e1c6415b8bcb2bce19e492d83d702122fd4afb833b16ee2cec3ca85c3255a04d453a8be1015e0edc6398aaf155a27248b28e531cea2b6292dcf5317324aa460380cd18860ba4624881f0e320adc5e595e70cf204241eb8bf524b62f8409a95f7a8f2305c998c5a7223504d62e192ad026a29d292dc33b01ca0edc6398aaf1f46272492d41358b860d5409a95210ca60352954cadd2bcd49768a785a30af21f72737c2b91cdd486e18482709ea7310c1748c49103e1c6415b8bcb16ee2cec57b841f0f92579c7a98c310f2a190490d9479182e49743f3880918f6068c33c820d266218cc60385a71eda446c26b84d917ea064495494d301ae2f8464580c1145e29948cf8cd11351030625b83390e32169c88d8a5919de08d456c8927023203044bf909d030e38540ea95f3955e234a998d5e7056e2f2c6218719243649743f3841f05d21f247a994791892207c02584d51195497660b841f05d21f24af38f5328f2310c624881f00961e5406693310c66301c2d3911b17ea43641ebc415193e0f5c92e872f26bd4cc660b94791886312440f93312412301c2d390d917ea446e86b911aa663305ca3c8c49103e30c43398677193e301c2d38f6d09a6144c2c4914f0b462b842bc8a490fc2435c15c8bf4a437107c17487c92bce3d4c02585c30c4e486c20f82e90c4e170c62187c92bce3d4c02582b7019a4cc42e192ad0c4e312440f804b0ce619dc64f8d5124ba29d45fa812902de05c43ba82071af600642d192650a262f842698c731d9e2a4290dc80918f619e4106817302e203ec0da8d7b24354cc646184151aa210a429686652a624cc40b75465a662184290dc5a30cca1984731921aa123230caf350278332024a7a9c04b0cda242410886391c3642447a986b90d7a4b1ca3292e089ab1e5426a4e778c66178a26acaaf1562390c7668f5110c216243ca8719103e3b7c73b42b7abce107c17487c90f2a310c6248719103e0adc9c584252be6109446187e7044e1d1c52b8d2f09aa17242e58af889ab1094461880b18f6202481384d5297a2fd46398be0abeb170c03642b785d2579c20f82b70f9157ce1c188992a2310941c59027884a230c4048c7b1016135407995310a6a2be226ac191204e13529c5c4250ce6327c33c823b2a210ade212804b056e230caf98c7b069a03e410681c702e6142c3139470856f4e2c2128677193e22dc11d832d2b720adca778270abe7230c1c280f918f557c62d18512a7174e2c4d54dff86ae066473783f306160ae422693b31bfd57be55e95deabdb4e9c9d954ff9d462f92019c5bd2bae03f4ac9803327650d9e1b38748a8b3189ca1e9459097e53faaf5ca63185d5166a1e95d728b246f24eac9d509c23794abe406d8b92172c03655e984920a82af3c2e9083e52ba0ddc1bb037a0e12801d00329fd57966028a63181103ae60a8a63183102de05b80eaabbb241c4628489041a0ac2aebc633258900ce9d3803285d30ba462855d5832219942be95d4a33307cc8cc55d5abc60fcaae8c30b07e54d5e195883526ad3a4632f8e910cc54f4e06b8e8e8def1bdc10893d2ab93169c5e95135803644d2863cfcb106a431a8b2ca591b0645944f555b984760a82ad8cde52ab9568e5f6833b1785566e05280a10ddd565e50685f0aa3f0d4c224949fa79a56faa0fc22d05e94dce1b385d4a6c34284ae452df866624449f48480a5bb4c0417c88cca5ab17642e880e71cf1497615c949ea41316f42f150a18fea100c45742e98f8a0ba2778c72f283d2cd64888d5894b7084424448758e5e14d455e486b838601d232ac35724ba4d8400c45e583860e2a26ac34f26e601d21ebc8950caa34da174c2e90ffa13545fa8c4f083e0ba4435887710ea1f9c5d98c3b18862ddc57b88510f2a20047e587ff03460f5c52d8c3100fa17940fb8b3529b2301a59ac719115a57847da8a9b154a32446978a4f14361bac6fc859094b72fd45d98c431966083c8f88639173217945e5840125a91796211848887af068c5fa8bb30d2a0f5ca6c95d500f90f5e34a8bf5189e1c645bb8b3b15ee1e5460385e5186255a435086a50d4e57847da85c322260f5a2f2c6952b711356174887510a220047e587ff09aa4ecc96f44d5883e310c61d8bb3189e13540d187e70e322ddc59d8af70f2a301c2f28c31115a)) (q (ReplayFast.packedGroup 6 0x19c4d48ea12553042c1258d0317c545e65d88bdf255245e2728c79f0f8e39429cfc8f711c6237c22b8459108e1d4600c8750a3ff576461f4e51ab6a1e7c7288bf911ee238c46f845708b2211c8704e51ab6a1e7c8ff8c3f11ee39447cd88e311be142422b8459108e2c2400c8a3ea3ff53a4ada879f0e325764b06879511ee39447cd88e311be142422b8459103a211c58480192426505c9cf83411d4247fc545560d8f3e53a4ada96012bb1580e0d18074ac0323dc71a55d98e32313460591cb18361fa499d88ad06822a845f28e431f4637042e9822701ae530aadad4e90f3e1f1ca959579aaf22fcaa95d52b291e2bac61c8c01185651d46088bdb103e169c84d8f0d1cc22abc55987f1080a38545278ea315b1523e46380eb2bca298c5798b73185e51f4a478bdeaa57231ca4385cb0b9255f2a74c7c10f3d489607e8635244952564c98990a91f323484d5487869a540444d92b90e5e556a9bfd52b17cd498e42389bea09f0b7417184849fb316f43398fd8a0830ed45e54f638cbe413c3334c85822a2c061dc839e8f3f1e7c17494d526fe0ba46428fb718f2198458088491ec65382580c2e9190a197c296866118f23edc3cf8727160245440c5944f29c13216627879f0e4e538c5fa8f3905d21e549318847109253848208bb3291e321447e961f2c362f84ada87631796089c1da86da990b2fd462788471092538422c8bb3290e301c40e8727189230c4b0b9509182e2fd46218b7716762bdc5e5951506762a845518fa31d9a46747a88e97194e3a3c733871f1ede3634642548f9092211ca719614a90f4ecc8c7822705c60b741208bcb0db60eec23f82071731498e3cf872729c63ce41748cb72c164104931944f29c2419c22c8c8111fa1a4c0e281bf08fd513e22b88e8a4c714cca4394e8a0831efc3cf494b88b223a23cfc79f188630ec38c8f3917ea312417488471092538422c8d0f189e252c3f485bd0b86301c60b933b06820cec5f096271795252e174879f108e2124a70894b1f6e19847b1c19514e9252e61d8f391892313c3f48bf50f3e0ba4423884929c2072440e8c430e322ddc57b8795115a536c5508aa3095e3b348208bcb1296301cb098c17233a0bb43bb83472bb1252e6218f3918921fa44568aa11c8637041138ecd03921c643ca8671129653bca478be1066e40447b150418f2a3ce462487e9115a2a8c7a88c431542390c6e088611d9a3b447d182e908b2072438c8b7716762bdc19d822d1ec64104a90812d129630c408581371732301c2c58be1076e4784a34839c9ec71fa44568aa11d9a2a8c621871916ee2bdc60b933905da1ddc2d98dde92970ba43ca894b2c0537feaa383ac856f039c15b479f85d2343c3cf4b01aa6e2c04a70479f988630ec38c8f3917ea31241748c4f0fd21e7c2de85c311d2301c60b845517c20d0499d49bf88ae1164a70479f98763ce46248c4f0fd22fd462187190f920ba43cf8c790cc2197c0ba852d2c0e2f841a09263182e26fc5e58dff2676301a6ffd3e91ea637fc22c81e12bdd26fe61d8f391892313c3f48bf505d25834a27479f98763ce46248c4f0fd22fd462182e90f2a22b4a6d8aa11c863704113879f137e32dc59c93e90a6a542c1c149bf912e237c7b188e88f3f313c61d8c431e7231243f488ad154212bc38c82e917960cec4df8a43180e46743cf9262a33b467460b49bf989e30ec6218f3918921fa44568aa11c8637045e5822d046a0cec54d8d3115463d4438c87c904e62cec57b82e90f2a30c41768987092258bc65b960124c6305ca4a85b3123a004c4df8a05063a12e42c68868ac5f2cec57b872f11d229d421880af29fa24744d88216ac5b09043b1562b847e530ab14c1b700e9589e2e195ff00d904ce09992e0ac4b2f4c5dc8c69170d343e4788d0eac472f1438c8bc6ac4308ec740561f91fa38d2b0dd1510f9a19bcb0d55b58e4e1d8c71082410fc614b4ada5487908e14ccb048cb3290d58763f78c8294cf211c533561b8316198ab0cc71f0975585e7db85db20dd58562e19613a55a54849b192e0ac230b5c644560fa4562efa837c5351f6e41bc778560d886223a294ec72725392c065808090ac1719d49d99151231e0b5c3ef5263a002498ca9056098a662af2b03c45511d15816189845921c2029c00d94170032484c5458a3f0682169c38c8984ac071864a8756018a662ce2affd5710256359aafec1e503de05c2908c019242228faafdcc4115ea30da954d49325522f7a65bc52d196d57e6aa383aaabef115c22c9062abdf0cb423f526388ae498c97054878b2a025c2c394871d2214040d9870c8f3f170c272879eabcf01c42ac8e90abab302460c8d45179920fe41f845711c956ae23194dd811e21fe2e5887e96431c9c59054d99aae2b140f59498a53b1f7c7108762902b327c40a929c94bf297c55054658a6657ba9f3c45908ae2064a704f3985d223ec9f38f391f560ba447d9437907e238296cc34108024b629f3c2e908b2115ca7088fb10314abe12d8916a5530d044f54751803628fa329c6530ea10e5e3bd83971309498e36581ef2a41496e10787109ea75374737c5bd0cc252642f54e3b80de4aba6ffd4d900e9362622795c09903116436888e49613172458442ed94d23d44411930105da218a56cca41233d135641188551c76319a20fc2b91cde) (q (ReplayFast.packedGroup 6 0x37bc1d2803d255311cc1534e8b972a24c64988f1c9ceb4aa473a4caf81ca0edc6574e75a6861d4c3988e7517ee2bec59f8c09186630645e68be32bb2314ca4190df15a539d63a9837d1d2239d43938e8b17ce2fb45f4955517f13a2e7488e751d16304c60a8bd5177e575460d4e8b8ea63a4473a872706fa3a2c6018c2d2aaa311a745c7531d2239d4393837d2b6a3a2caaa8bd9185e2f0caeac81f29ad55562d386a125ca55547424e8b977a3014200881f1d1556d603e872718162f3c78e8aa11f4651ec6a28e8f095e2e7406b875d22a20834ac9c63d20a555ae7428c7317b1222e48687c306661414445555781de0e12aa5c5a71f46385476689871d1e17fc38f87210162334448c877d1046319aa90d55924794e7e4c5806d2a25475e11391d6a6631c9cb0b95088c77243c31d88a88ea71d4c954c90f06fa48e28f0c4d30b12144273ccc01177a301472a8ba48ea71d4c73ac8f71ce91d4e748875313a939d61be88a093ab30cc6158c2d2bd630d23a9c7531d2231146018c3718821fa4afd8aa11f46385454d8d2f154a293c1be89d5178e2fc419d8d63080227246238b6f16662bbc6758e5f2aae2e5407284b106ee319c11691e09ac7311c5778c132902169c99d85f90962440a4eacd39188e358cab547539d224aa43a98bf715f62cfc5bd8c09187a314c62594d9179a1c643cb833b20c2555c5cd80e513aa2f8c1db8c73155e2ab455889c9130e45947a88abb1cea08d48c38e7893ab30247488bf713aa41866298c1929064cc23a9ce9125520df4abc939f2aae1d4c5ce8c0b189a30fc5e780e50fd20cec05489d5076e2f923a9ce912af253a4a90954b103e41845318cfd0ea5552e9a18bc917be2e5caa58401076e03946be555786fa0482a90ce9113ab170c312860f0c1a275409b84e509c21144034539faaf24e7c6058c4d187e306c5e787e90e320cec99d539f9b8653a4abc956301d6298c3508bc9172e552c783901515414aa6748939f2a422fdc6048c3d18a63064a418c4b29b21c642d388cb155e3854766898700ce26a41a092a8aa433a44abc91ff29d25484ab180eb14c6523caab8af316e601b41a68c8d294a10c47db83ad0cc2032cabe5563a44a30445c994751f9d555e1a6952100da3a442ed8e512af247fca7480eb14c62bcc5b98c8d294a10c477883ad2ab63d8c2a594ecaa430df46e154e9abca30029cfc37d1a714ba606281b502054b6619b8891199a0e1291ece210fc53a461be8d049d1730245f38c0b1cc22f4a720c677193e45a417288be8cdb19b445e8e8b0cda39046a88cd90aa6558c7484f5380fa2fc23cfd0fd0ba10df63cf938706f928ee12b93968a0f10c4582437d9ea60df4521879e86fb1e7c7a9850717e2311c1be94e30f7a58cc51d811f178d28ee1be94e314763d4a1bed4e90a0e311c5f8879f06fa48f45e3437d86fa3d4e3cf87bb0a0e4b647a98c4517e253a4620879f0f8e30dc5e38baf1caa58041da8bdca5b31e7c3dd92d89b3f23d46cf52d98a0e3d4cb0d94e90f3e31146208c370fd222b454d960111ee238c46f88472c093d4e2838f53178e141c623850717e253a43cf923d8f8e0dba7a9d5b50f3e1eec2838bf1188e3d4c5ee843729d231143cf95fb153634bcb0994a49ea753a4283879f2c4e3d4cada9179988a300cafd8aa1153638546978d629ea71e7cb13961a9ac730b46238c13294a42745d1c43125d127be1da83bb170d141e3cf87bb0a0d1d3e39396171ac5141ea74874f0f3e1f1c4f78507293a290e3188f9a8a0f19a45218507247a267c0f08f5293df1e7c4f78ba30b865484312860d11ee4ca25d1c74f2aae27bca74879f2bb21e7c9cf879f0f8e2e8c9a1879522f21fa4ac987e90e321f1c99d8bbf174e4b645ea559397ce2ef45d292d917a545e638c8bf3143e45e2aabc9ef2c021e7aa13c615284e00fa4f7c79f0f8e27baaa6c30f04e15366625881f18a5489661c881f187d3e8604b954c9de757545cd4e518ab2206a4f7c79f1b661d3ca74949c8e9f1e7c72885bd0e9e538c77989ef0e9e538c72893b31f3b09048c74ef39ca21d3ca718a3b9c7653a4a7191512c5d27be2f194d9113a238a3a7d6150e9e39443cf94e91f42586c3ca8f9d095e033426484bf0a1a1f9c40d82e705ca48947798a8d147e28ec5288a3915121c643a283b9022a0d0412b89ef14ad3e762de86312c66564c2f185e9009a19c407b93c720463e729e3c043012657c27d0c37d1ca11d4eaab8c3e86fb53a41be80cd099212fc40d82e705ca3bccabe437da9d21e7c31895930b7a17a407b85e3276658ccabe872f211e408c29a904506fa199c1708d5308fd1d3e728879f2c62538c3de874f0b7a0d349e393b30bc618d485c92a5069a4ae4b1a813a8e9f1d4c3a78fa0ac631e7cb188e50ac6b0d3404a845304de0eaab19c5bd0cd218b42f156318b7a1f1ca434e518f3e1eec728562f8e4e1d8c822824122ba14ccb1794b11e960242b17c84f2539589e39387bd069a3d94ac485cb0b923f0c01f8d029ca33944b0dc79f2c271f1cb0956158f8e1e7ab09c5c30f3e189430684e120065484b06d55b162956d66d9879e9fe33fc44564e518f3e36cc7285579aaf22fe2728c79f0f8e394461e94e90f3e1e545da95b52bb323dc47188df108e57daadac7191866312c6299483103e232c5578e151d9a) (ReplayFast.packedGroup 6 0x58c66a28b9cac3733f484d54ff8b4e58029fbd4ff173949ae4868fc700f92df634a86cf0da23ea4a0b91c11fc22df490984552ae12df65be84011c8a418a7d4c4571f513f8600c801b15153ea647994369e8b18f402587c721861b7c0f881e70f2138ce3e0863d1f51341e2a985a294cf16c426b8e228cdb01b41be8c4327ee19b46838bf50e3230ec4fa8c4f0e2e305c603835b14ce528c71984011e8a3edc10886390096414caad8e1a9e8b169c3378cb31162454411e8aa10eca3e8c7a24e3397ea38cc60b4a6797ea23f47f0821124d623f43378cb322a2299c4df904f0ebd3f8660b8c071c6724c45cc4d078e3230ec4fa8c4f06b6341c4e48aa12a29341e38c8c3b0ff624445fa89f5189e100419d8c17180e3f846838e3317313f867d18aa11fc119b69fb806d0cda30ec4fa806d17ea0cec60b8c070b4e313c4c28a9b1fc15856196823d1e29341e0728d971a0e0dda7f0c35b2a2919b69fb806d17ea3f84484866c9fc30cec60b8c070b4e313c2008985153658547f08c48ac2b301c60b85a7130a28844888e331a8a2e62104c63904121c3aa48c4cb00e91da6434876910c950362d08880a7ef01b46038bf51886305c1be835b27ee1c5c38c8c3b0dde535440191cf00fa1d74265823d193e5242377cc3116762bdc62784010e421c7c38c85a711622a845528fa3149e3a5ca598ca7122e26244fe86ef0a8212ea9fbc06d180e4fdc5fa49738b3a25ca9fbcc31182e169c6218b7715ee5804627961514ae28849fb885121ae2994b0594d518ae30ecaff940cac173144ab49605903e446aaffd0eb294a3244a59c0e70ba550362d38b3b16ee28bc55696051a2a503463354a58fda08d4677540d9cbe208c62887791e5209745f053f7982e169cb008c4f1c8a312294fc5a9253d2aae3cc8aaaa78f231ca4e5385918e52929c0d40d2bfd32be19c8cae917722ec6ba53758f6e4e129abc42326ad4afe2d4864aa1a70d549c0441988324afa47ac84111ea237c35d872b0d8a23840f980890f26023418587e526ea15344a842f18f320bc2169d0d305a54a7e012929e81bb476c06e4aaba3de2aaa8d0d0bf23410d6644c83588cab066432a4e2f807638ba7f2d1ef1fc9385e01e93c684ff231c13f46fb89b2385a37bc6fb0ded0bb63cb82ec8c9f028c3274db7889636da9d2c1e9296501a600d8068917722ec9fb535780de4e920c2c35b030909663908258a423006c90846fd8dfa4d5aafcc7272c1556ee22995f89e4f112c79354c18f3256ea530c07314c150b60f994c0a2571394a164d238d96348a054c33b015142f685e912aa007226480150c780de431aa2cc5bb28b156e619695b8a55b172495642c9912a0b22a54c33b2951408e8118fb6ac2f16ec9b84efd8e4a3bf21e8c62307a14afe1a692be9b4b11d46d2483f91f620fa904c673241127d648489f4a087127c82152a385ce4a8ab0ac33b1309584e6488e7118ce096448b5605955a28bc3518ceb233e314408d8f2917c1580619d91fd1e391bbe2d38c690dca1bbc35181feabe3363425d4259904609643bc55e59042319a590c7fb1641524e3938803192e1d7a88cd493182a2e5ca3e911882d705ac5ee406da70e01b2814d02917f53a4611f8e8108f20aa23a9c23f0e9f0aa4152832704e101b6036905f0ea501b61be923b06fa1d4c0368d811d221d3c6228c331832314ca4194d911962abc70a8067021657c45f188a1069a57946b355f19812169c75195eb93162e6a3a7c37d0ea601b46c08e910e9e304c60a8c1b266a2f543939513088e17245465335903e2c8c5af8adf17d239846398403080a2abc5568ecd19b622b43f387ef0e4e45b43af8941174e09043cd8ea11cce3bc438f8a8d015e24723a7c75300da4e7c1be875300da3a44790874f1603262c7e7474f86fa1d4c6c08b01266a1d3a790cd811e42302aaf2d2b92bb311bcab5c23f1d013c865fd939f1e4139fe2d98e7ea55f3b9c3508ddb1ed22b627e7c5a71f9e2fc45f68bf317a22e24350881f204a232a7e7c5a71f9e30b45ee948102d634445694fcf9f9e207cab58aaf1566293c9578341170e2f649fdc6a126a54abe55785a7130e1c5c9724fcf985e1c9caaa4f2197ce300c56d8b5b17fe2f4c602937f15a61a841a08aaf155a3b4470a8cdb20fa262c58f8adb171642dc08a8ea309ae0e8c2d992ae96030df43a9806d1b023a446238bf92396302c6268be50e4e2c0479040ad89a602b2580c34116fe2d0c57f81151cea274c6f78bb704ae2c0273acd3b19b627ac747907d0e3e1c8406d89169bdf08fc9d5876109824fea036c7530e620df46cc88a111ee243c0368bf7188a2bec59f8c09186630645e68c532906536419d8dcda1be232a036c37d0ea6228447b890f1b3201b46098be9182a2d7c5918c0f177e48ac60d833b0802207c5508a9b154a3e8c4e48ecd1a5e293ca528ceb1196397c25881cb129a0f2c4c58b2315be2fec5c680e518d20ddc44685f123b608543bf406d8ea6262c03643a58676169c78e92e51542529474280171f46261c5738b2b16ce072c653871f0e422462036c37d0ea6228447b890f1b3201b45de8bc3179e2e148f686a11f9d01b61be8753114223dc4878d9900da2fc45f38bed291a2fe45f98b890d4231a440f8dcc80db0df43a98e75114223dc487807d00da1c9cb0b889b088e)))) (q (q (ReplayFast.packedGroup 6 0xd241a38aa11546385417685fd0d46377a4f8cc431a1e0d0461d8719180e2c0440cc8fb13e220647d589bf286d2c06627933d189127c647d93e711c526ce4018c972926538c3b148598e4e26ca018c3a500da1a5442c8717111a223c9c38eab006230b46018c13188a2df462389f11a76336c39b8e97115a30dc25787e70eba1ed4b1749f1945e2ab484e95531746233a018c3a51d5621649c3888d0e2e01b434a87190062425c5808c191866314c61e89f12132536446587bb155e3c5c70a8b6127d2019c36f810b03e6079c6b3847f17c6419c7518f4517352c061d288591d5600c438c926d16023c849cf8bee960300c438c871716022fa45f38bed1f9e2fba580c03100da42649c390970e2e1a547d48b011836305440f8f0d0fce1f7c7108dc6960344147e78c350f762c027e7c06d2132425c3dd95551bde419c5b08f170dbe4fa40f981e708fd3ea638c806d13aa47fc600952b1e8a558a785c2570772045484549f18ff62c843da875d0dbe132c0f993e913e100c638c9387111e223403686cf0da223dcb1995f71f3601b436786d11b021f0401888f72c76438434a87bb17b630e45b58aeb165e18f473a8b929d5721649c3888d0e2e01b45dd8bbf177a2f0cb118f0b179a1eec9728f53179e47b4742485980da1a5442c8c0318262f1c2d3938716fa311c755926d273e45e2755cbf117ba3f9caa948599f524e1c42c926d1d562fa45f38bf729fe2fe4abc939f0f763f3a755d38710b249b4036869520c23c846198c53189653644658aaf1c2a3b34033810b1ace340c218824b27261de461e879b1d5657645da4f21869a01b484c9387212e1a547908c1b182a03ac40f8c1111962ab466d88ad11621f9c1fd83830e4e47d2790d39f270e01b48ff8f211e8a54aa790cf21270e27548ff834d00da426484b95f52ac6298c5798b73191a4e14218889b1ace1cbc0f892e12ab601ac7a6857d29da199471085590fc13c869c38c0b29d2589c7905061a70e2164936806d0d2a418460c8c0918662bec5bd8c53189653645f185a711961bec5578e151d9a019c75185f9023604645cd84d718da3d143bc879b1769418642c806d24da42649c390970d2a418460d8c1517aa03ac40f8f0d18221f9c94e80cd2669418642c806d24da4e1c34a9063220a1eec58085a713164182882c7bb1e41418e4ea91ff291e53a45ed85a706824414569506197ca19b45ce4f859f46174a65fc66d172121669c3806d0d2a1b3c36888f71b021f0487080311b0223dc7cd96372c761eec2d3885917b219b465f403191ee115497f80312ae1216647b95f70b4e418442c8bdb0cda3e1242cc7e9267622b41a0863d15422a9442c8b86a0c3169c5ef866d0c7a2e5a7d4c06d0d2a2eec5df8bc31e162f247d48bcf103e232c5578aad1566336c52793871c2a3e8c5de8bcd26a64aba7d4c06d1ea71b3c36888f726ca479493a4f0bac861b3c3688fa924e93aaeb1388a09ceb3a8c73a8a2e9d17544ca4347059a76336c4f58eb125b11bbe1aa813a8cdb0d04a4a8ea2874b19b434a83a5180e305c6218bf50b4e1bbc35e86b90d76538462880c10e0a1c6461d89f5189e35ac624881f2baa0dbc4658be124ca2abc0858cf69ad7244419587fb106a220a382c6bb18a2030460b8c430d76314435e86b929c2169c34a87052c0a3122382c32b0e091bbe1d28bf51886305c603866d1ad61c5c38c8c3b1d16425c37788031c8a46ccac195172a813a2e61d8c310b4e2fd457b869506b6535462795151d5641845504dcd909223ec19587fb230535ae1d28bf5180e305c2d38c431b9a35ac722960b189137366878c170b4e35aeb008c4e95af35ac1b743a59b660e92382c8351fed0e963368705270e0e946098c0317e20d6c6228b7d1ea63d1474543a5911e1a5438c9063270e0e9458d8be915ae2f9c5f68bf917de437c465881f1b322fca1d2d0632c8a1a541d28c1b182a306440f8f0b24550e9683187192c8a0d6c03e963f2132425c44787170d2a3d141ad807d2c1e1ef41d28c3518663f3c22395f51136241429a8a82874b0d6c03e960f0f7a0e9457d8b3f18a653646e643a586b656d449883a5103e2e5ab22c35b2c871f0403e9641921a0ccc51886df03e64032b07cc3d12622e4a8face210fbd418e36786d111ee58ec870938711ee58cc38c8ea90032006c8318a3f126247348e050619f46385471785f88e0b19b434a8705166630b46018aef18262fc42d3833b16fa311c86b8987132229245568aa11a9652cc9c382d318892df636786d1014e23dc75447058cda1a541ad8b7d23ea1c1460d8c15103e232c5568cdb2c1e4e1c60c4705a3ea2df434a964120c21c149c394ff97ee262cabc470597f22e245f685a70e094186b2091f516fa4e1ca7f94d920c159068fa8b7d2c7f302c34a8c05103e232c5568cdb270e2f9c78e8c08a3eb23dc36886cf23ea438675490e0ac7b37c445651f58d9e1b448fa9636ac773aa4a0b56398c7a3e6a8fac6d10d9e1a549c388f72c72303c60c941708ae3c1c47081f723e958e647b94ff2bef418cafb91e4ac6f23dcb19cea91fc12df634a8b7d17d252345f38bed2c662fe4382949717111c166348cbb14422f446978da3130a25ec8cf83370e0958ce36786d11f5243825becb7d292f18f47cf526b8c7a525a5bec35b16fa49aa936c90d24d9) (ReplayFast.packedGroup 6 0x385469d8cdb14962abc0d68da1115a22c4a5b86e91d0a25ec9df902105fa110208bc771018227540188c45179a30f457d8c5329062dec59f8c4b29b22a0c06e8cbb1736045c4ba8bb4822f045c7744a8398a611246d38fe70216092c0338f6b13511dc66cc877114ab23dc89147718ee200c41a7840f070a362c12080d7081e0d3c88395bf00ea1a34218844d0896070c5289429226a3f8435088cf194a3a3a528c533297219923b8cd990ee1222e3da888a8f233e8c6a24771806247943b888f7089e39047a690e711c649d47f0801b2426006434a8cbb131629423b8c03123ca1dc46018adb16b604f45ff8bbd180a2e946058bd312d2207c1da879b06723a148ff8aaf087e10f47688ecd25ee399ca63877c8ee300c48f28771178e311c5ee94811976262c5ca47718062441c9e687270e6247f43c895bf11320cdc1ab8771179e30d457f8b4314aa122c29a91f50fce454499d88ad03221c845508aa50cce3e8c52786951d2e329c372854122211dc60189107279a1e44adf8357113247f43938771185e2a0c40f8ae78a6a47d43f391510322199c34a8f0c8f231e448fe85a700624794218844d08962b9c5e78aff16862dfc6268be5176e50a419c83b504ae15741cd8f3b13a62a8469d89eb115a40fc7278ca70e3e1c84b0e4ae78062112c22684310f22169c8f28771270a2f0c5738b2b16ce2f645d59135155e0ce41da855d1e7547fe76a93848ee31c9c8fe91ff08621e440189107279a56fc19b83570ee21f9c8fa922b0126024455c92f48ee31a8499d93070ee23c32915c7271b8d47fe2d393850f764b923c8d1fd0b4e00c48f287270f7a47fc44c8357245629546e6853523ea28bc8a881910cca199c0df8695210a1e449fb522b806247fc1ab889923fa4794393926325362a0c34a853523ea199c0c89150a3ff00c48f28e3f220e4f34adf844d089609c494e8bcf17ca47fca14869524554a7601891fd23ca1c9c9318e3f00624a6c34a9107279a56fc226844b226a48ae29994b92455441e39388050a5a441ca5c9582a53730bc40f803123ca2f642d388cb155e3854751898b1721498e3de85a71b9a1a849728a2f149217f474286e90216207c0fb879107cd48ae32f866703221a4a8ffc7bd19762e748e6804b255147f671f803123ca2f8ca418bcd197657aa8fac5352afe27ca8f2c72706a62904223803f1b4d460e209915094533e8c4c385d1068a0d0c51449239826095c60a9385103e1e6c5578ed11d9a248c1cd4e018b4e3802060c0c11805337640d8e5119b93c4e2e485351e264d7caac9517225d45e64078feea20f1c9c402852d2ab2560c78995171942199c0cc9586a20b1ef49d550e1869e4acc95a8385048203e403a508b8ec603343af50639c82439c7489416a0c3195c1fa4f8b867a444249ace8700364b849098f8b12693f9e1a983aa9f9f135cac04fa98f6a21627a6c6d108c6238a08bc7970d421c642d38f6d09ae13647218fa31c2a3b34a528b6d2bfe52cc84e94c11cce2504633811712393c860fe86e89d57296469d95fe9d3f00ec01b803923713906720835703323a7a748c0950da256ac73ac5350335390642482bb01221cbc708c5350fc9325e36790e70a66211ca5c94bb0cce176c72883ed0fc12df619c91fc91ff176c728481591fe205494d4b0192f61a842d386fb0e320ce48da8987130a1dac21e8a4b14ae573a520c72f25cd26ce0758c1081bb54bc5f140c1a9d2302a018c3a50062301c60b8c431796169c06e8c51018255a452087170e3230ec4d98c4f1b9a4b9451795cb1195290601880dd18a2305c5fa83a5179655a40608c311482524c60385a71886313c4f88be10e0a28bc556909d1196233c085881f08620ec462487270ff62e8c7e14a41982e301c2d38c43187627c45f08a41189e3914a5e8c4901ae207c4658f85155d290660b85a70df630c459d8b7715ee298c64688cb19d6233c4158f99143229045178a490bf22b843b595e10b21290669d8cdb21d64d824f8c341220d037601883a51796305c580871701ba2f8422a8f65088e1724a7d40dd97ea27c4a6a8c4316022df462487210e3e223c38b8c4f180e169c6188b3b16ee2bdc06e86950d460df45d18bb30f36095c5208dcd13a628bc1d18c970bfd373669d8cdb1c223a5a64bcbf516ee2bdc2188433281e23a46ef8849015e538453a85c926612906351869f0bee0464aa58917154241f206ec7170e622cec5bb8af701ba27f65d18bb281bb223c64b87210e3e1e6c12b89fd145e28dc70a8cdb1f22292c0d68ee7115a1b9452087ef0b160e8c06e946893fb1c8438f85a70bfa17e408c8771122e27f483e8aa115463e8c7a895f11d2d325e2d38e749903238c93188de974708fc3df876127561304a854b7d91f620c45908c811b9a5382580cc0717ea27c4a6a8c4f0b4e2c045f08455069a01641d5810b0e0a28bc2fe869506fa38d4b03831104de08fc748804b1e992c066038c3117ea27c4a6a8c4f0b4e310c59d8b7715ee0d044f589850f3e28bc5248a6514422a6c25785d301ae2064624933b11623b9c7b487e70fde0fec393875d1922519c3ca8bb31a2a135475049f1980e169c6218c3b0e3227c45f08455069a016440c83ab0216315c12591b9160223c465a84251c820e0a580cc490e32169c6188b7715ee313c3f48b01115a)) (q (ReplayFast.packedGroup 6 0x25434a84e30f1e12b4257855529a609b4699813d07ce181c60d8bcf17ca32ec5ce460791962abc5568fa319b63a5c7798af518210c3603686070b92172c2e1830d2125181e830806d061a1ebc91c91f50dbe13bc3039522861b41843d786b9153a47d435c830ca4f32f547ba85f8a47316042c28788a2471ebc54e430d861a211415d87e51bfa14d4021430d8d7a43c400c8b4081d70c24186878a80db4184395906101d6448c0364b0598362f3c5f28b05173947fe60596311835448e29988432c1252e4659865e80db03ac830806d1ed7242c3d49238902b0ae440087de80db41843d780eb00da418491591231ed6205454e887f23fe2d0440385350036211459c4815a0c248ac49a9279011d19663c3888481d7418439580eb253a52e440a889b0cb2024a94ed0610e5603ac830844d153a498e3d79060a45717242e58b40953b47d40448ce10f15195664b8654902b172c93c40eb81d6205443f90610f521cac54e88390f1213b40494a9d902a41843d48a9c96830104021878e953b21fc54e91ff105e3f2c0468b41032252c46b240eba0c24aa443f929d24c648ac95780eaa5cf139c9d14c6f89da31ba957c84310ba13b45a0522ba4c64184954922b25521e8c8ff880522a2527c0c88db911321f4c33352a9917649ae4818d90a4c74a74931926aa53b1cac830529b98d22efa935ccc720c23edc020804316820244a73878e927f240c03240eb927e03ac47f5263998e3edc049522b91fe1ebc8ffc87f153a026c00d804328762d028fec4e32739335e66b80eb8cee4f2464f867918f60ae40754cd799ae2264a3988090a5a53444614cd7913656b466b880b118547d63c78edd0f114796421809ca393138c2608b08a36715fc2bd8788a24701cc33593e49ceb138473a8042a20f4ba41fb50639ee22e6a830cdb300013eb638c8d431f593f8639480929bfb0d5c6fe4fc7919e33f44574fa985ca41727bcc727057245443f14f75ab922f524d9c9b318250e9e19c83a69ee32e545cb8a6317253dae65993e49e271d84172875c9cf72f9406e8bdc9ceb0d5c6fb4a9da9ba24d604a80971ce901b64808a9c800300042e181390d9601b4312950f0c1e139499488eb126a39049704de5889e238a49ac0971d2104e6000813900da1b3436486950b8617bc9c386251f82417c6a68de5114a1e54a4e8a3b1e26290444d8b150e2e035ca9c84d3126a313461f8f751cf524d60609565155a336c49a88b1115a55e420284032aca03744f88aaf156616ac7d18ecd149e376c2ec95af296e15146488e711412456c12d90110ef620a426d4a3b988a314c5da8be3187a5364a928a3a9e27225c1a88f132af93d4e5e38bcf179a4d645e24f4d81ca0dda6f2c06908a23794abe8a410e5e3c4e29a8f1311fe3e0c79dc07100de206a796c3091dd30c443f24ed595d62cbc5b58c92827300047e08001270e3ba479d8f2d0d9a1a543128ed50786170cac58139250229043978535255a262c15d9559069e1f9425787e7103a5214786947e9e7718942e1860d0c1e139427085c30cb6556ca7b844b0ca93cb636686c929ee112c00c4f27876e3b62774cd4d00013b5622483530002379452087709177240c45d80649c7f0ca46bec265054d358e260913a992f57441fb4c618c1e183409484e1214d2c8609b92e08273429c09c8c6095cf146428b854f0b4524d6afd8c449247145c251905a91170d4c22d90c08ee300fc02083ae81d7418469b400180620004075844f126a418a075d26d00021dc46088c1b18264e1c07547719b3200040188771200a2e9c60d91e5220e2f54ae090e108622e341dc89228ee30004018888b0ee12a3676a88cc950735f4458488b8f6a1c9c5908fa90ff6222c7bc875f282e2ae48bc844d032e23723b8ce3f18321dc43938c1b1826305440f889906ae2b9c5464771a20e1c9c60d949f086211342259385282e2ab429994b919b622b43f391b326f100069368000822f24347e340018062045c6c5840f000223dc2278d811e4e120414f94008003045c018834f081e0e1406b8771270e2c0454180009603030461b8c41188a1fa4b1e8e8e80031dc408b938701822754018834f081e0e1406b8d8b044e0d6c1e18b011d1e28845138d3b1f4634bc6d18cc514922a8464b8dc1115a1fcca3e8aa1116222b48cf94b7000206b49df4c97987e48947424b01822e4e1c3b880c100620d3c20783851b1630f4629948318962f8ca6c8797160225d4ad48bb507e2095c21893969603169c9748b9b18ee3a8c2188e152be52a0e1a7840f070a11246b38a412ab524d622788f7082a019433b88b5a7ea22ea220cbb71e5a2e7208bc77100624e1c08b88f7089e238c64b8e411e9a1a547a9801b1fc24b8449a8019197600f493591c0822f1dc49c389d50182045c2d380310786110445a8bcf188e30fca3f8aff16862dfc6268be506721c643cb87e912ea2e7407283b71976351464591c90d3e1a8c51384b70812101c1768c92916b169c45a8bc7186e31045ee83390fd21cdc4568a2f14922ab45508fa31ac522d6a9788b518722f245b98b3715e632345808e84916b1a8440f8a631d0a2bac5978bc50672437a220d38713aa0f0c1c6844906a6369c520949f021614e42208bcf187e31343f48da7089255740938f71173a0fec6a28df111691106350909d145e) (q (ReplayFast.packedGroup 6 0x3343b141bd8902121c9e693e905ce06f4217499f8682388a41fc5a70bf51d5639287a523ea52c427194568a0b281c26d44658f664d92192cbff1d1e303a057c0af1062290c23283250cea4ecc7e588fb0a090276395809c864b1d541928a430b7a31e4a1b94e08eab0c9441f80ae864b290c0578465064a3eaa282c33111050c9605788fb2bb620c42de832b08ae0c94444867501a22b1428285e6864b3f2c03a8325110519463198ae488cb1eac79c4195809638fa057c0af0d76267c3158195018a254a0cac0af0d7619a47db8a4314e902be05784c9032a119432841959662290c05784af099a2b043aa8651032a390474847558b7a1d5480b872b108231e4a558b1c96632b047ec4b1d81122a7427c879295831b3c32886d10032390405784cd095e290c9e881950d9e1b4400c88490b7a1cac6568b1d018e179c27b85090f11297e61e8f1f176906566248c3b189e1fa40ca465194862cc4057419598922f2c5fa8c3b189e310ca9f92c0815f2b0433880af032a119607b835986a253b20cac46515821d5433993b3148616f40ca837d1b123c4c1ac94e10ca2207491e8c5709a6312461d8c4f1886252e3f4871914be22b23eacc3d1bda3112328d3b310ea023a1acc0951a6a02420cac6731486390473741339e0637aa057c4651582501c3aa8673276616f44a58e9106fa3c4c05793710c3204cc30740af88ca2b043aa894b003a16f473b8673280e3a441be8195015e0d620cac5bd0bba450c3338533229e1942057ca4308ca2b043aa85bd129639dc33994071d2202bc40e8847231e00640e481950cce1f542238af716ee2f2c6278c43182e2e64a8a8be109ae136455083b7022a31b485c435994861194560875518ae16f44a58e770ce6501c74880af0cea581c9a1835903922bdc5bb8c4918622f2c5fa8c3b189e310c60b8b992a2a2f8420087190fd22a845518a9b076e26141768ed11c2a45842d8822d22f50d667488a430b7a04fc1ac80d502ea23a42188c4917962fd461d944f189d3a468138e91003139de31992a8929711945608755276639dc1be8f13158216f42328e771b12290c3aa94070ce653844a5881d231e134c91ecb09011d463e62b8c3b189e310ca8a871914bd252e5218465280e39dc2de8d891296538285cced125ed39de52184651582501c3398e6fa04e50ea6c4c0970a664cda560c4650b7a3edc32f852d158242e46c4808f1cdd2b062328ac08ca313cc28844659cee11943289329276619d439395f922a2463c424923ca65311949948a430d9e119433885a30ca24ecc36886cb15e23eac424954f163a4a8c3958eb928fe115c6f153298ce216f431985e901e25344424935888cb39dc36585bd273a1194aeb8e3b21722b14a9885350a5a453ca4780751f3a1b443678a4328fe024474393292b71511e132931088cb290c7d58e770b7a2b14a98853508ca1c9c44d80c701211196365939d1cee16f45629531291e453c29a80d70bc618cc52193d128fe024406380c308ca31245e58bf51876313c5f08b99076e1fa4054446588ca511a9cec72b10824e7473b85bd158a32b4a9880c70a6a024273bca431c823eaa560c5bd1cee2b02a68d3351c2d531e6258bc908022fcaa49c1fb1bc1523e25290a28a831504372548589c612b2a3fc7c9009a1452a39c7b30545519e22b884911c951961da8be0a89f1fa4a67543b9d225382a1bcfb72a6e1982800c45920013c4e3938f12958316f456054079092513a533c71f14cd43ee31790fa865f0cbc11d82a89d33162474c53e791f6238a7ecc8f11fb14f9607e838aa6f70cbc15482e511091d5642090170e564eccb04937b011b116404640cd8eaa03329bdc45726f5490e47d9242a73f1534461539d8d9e1b440465379840e11fa9bbc26727954d96133878ca6bf0d3c9bb841705ae0fda9acc5bd0bc617a43388b1d01e21cbc70b533d88ca23a299ac6cf0da2006a8bdcddf022a45ec63692f6a04f16f481353319c863702813c6cf108e14cca3286670e5e409a994c019003600f297ac79d16a14b163939382a55f201c3af52a981e217a262cc6350b7a4b1407e95ed0c6a316406688a4a4ef22b485bcaa119b6385474e90b6a30b461490448f58036006474388f49a2f1eec68b522988aa4bb28d9c84524ed44be1349430a12746cc25291f49e8b501c58a4d358b9214d499b4cdd908a1f92186d06100da0c343688463202d31be47b844f1d490c3683087af061923d60218b54861b01b418686cf11ea390400c48f580da0c3436790611c82006c303c72b16810f662719082861b23d41ec90610f461cac18688f520c201b43038c6f10820232637c06d20c2212ca5c809318de3b2489748f5a0c201b430385cb033234d2303c46126f50f6603690610e562d041ec8a9d26f6006a1ecc84b09da1e22186c06d021323d4830406da0c21cac83081090f5248ac036830d0d7a418408487a90d9a590404a8f7f2451042618683d920c21ebc036830d0d9a1af483081091bee0d5c8e49092821301b418686cd03e6065c83092a918ee1af40f886950c0e023c1ab80d5081a527c8b780d703820fec2968cdd021224f43ee8f451c92154440e93a309a64abc94e8c0b1c02306a957cc091c02306294ecf111195181e29a806d061a1af483081f3255224f42ed8e510fba20740cb8c770d9a) (ReplayFast.packedGroup 6 0x414c27180f90a32145c2a780cba7d257bc03a409d809618f431c862718ca1ecc04e809721ce0fec2128fab27d102760258c650f66448c04e816102ca189c31986390c7a4b8427380cb27d213441c582950f1e225ca7644d1a7d21ecc89192e109ce11ac72c8141003a0d4471884d1091214542cb8912819731943d9804b01964332891c267064e0a9a7d5c10b024a023ca0484e328be17247d550e782c231943d9804b02ca0e2c83292e1024a07bc047940908fe138c14a878ea19b139c842c5930a29032e0b08c6508d6189c31986390c7a12f42aa803f06a2033c0658e31070a398c1fd810b0cca3eaa235d08529e1027663287b302c202741c58f1508d611e47525085899634f27d5d085189d027663287b30096027419382951f5502763d982a704ce027422c81f1202d42164588aa11c2a309460b802d186102769ff809c9f574edc9708125011e50249374c659f5618f431c81610c4e059402590b918ca433447890850716089c046810b189e31246128c431876305c6188dc125ae00b2866c48308b211540a090c586a20e12842c8fb1ab131967d5804b02c242e40b286270c6618f41fd8425081e4214113837b218a319419988fb1c6e3b846d58459011131966218c49189e30ec6e08c651161431614c87c52622310c6248c07189e2fd45f08c3b182e1fa486650859f56012c0b08627298642141a88386a10b050484290c4a19b0d0438c933aa18b116404a8271054211e44714fab8096058485c863d219a3eac1c58425295d42e6b1587bf0ea53eae31e81610c4e4334873823f218a52bc9f48e31297a0d440a081ef26f20a7c7d590b8a1cf225ca2a8e31047e52ba866c16502c2012c19987c51e2a0ea49f48423218a167475d803f1e723f2c95d8884a18b08fc0b0863d218a00fc87384bd219a52ba873d0c5007e189c0b0804b084a38c4a5e8899028207bc9bc829f1f56517a866c04b0f8a16747d58514a18b08fc0b0863d00960d440938e31295e1f142ce8fab047e145425e8557007e0d4471894af06662214153831104e142e63139471047608fc31e816102ca18cc31c804b27d201d483283a9038e0ccc36890b90a2a134400e8141012e07bc4278483122636a445b93f2a173189c31c85a3012e42e41ac8140a1730d34a7643a9a0ca0a9c23f83a904e1419604c8095064e0a9c044847ea04f012c82985190a2e08342a79001a7d2510c03a4fab9f563f6609484e1007d3eae0258fab054e3f647c68fc9024e099497084df007d3e361388099012a3e327ecc351069a09c404a81409f570ccc1938fd908fa564c7d58351069e010c25284df109e24127ecc04b11423eac1a8834d0e9e05041bd81ef040e120a7d5c3331c624eaca574fa79366306a7c6c4f3003a050279cc1251e27081c2854cd58c5a3352781c7250f4a1d72778c5790b0a1c4a73cc5a9185139be2128903117d37fe48088bf117a1a048b44def95aa41826c4c7c71bdd35ee4488345068617fc3518dde8cfb16bc33e4cb797ea02a45e54c818e4e45443b1824122ba152c03a46bbac223bc20afc15f0c25073e125878c8213073c0e6839c815f1c943d391f4811b02bc0468109196e023435d8c809a47200483288829a1f09043af4cb791fa023263cc7a722d9117e22f88e295cb1c94a2b42eb840e121a046c0af011a0bac7d39060903339e45f34467932617fa046cae505d6023465b8d0f103253842338d2328a614d453a494b876e2a0a40cc5c3015e025c87388470a6635ec63c8d89031e176c34995e72721119e0468ae529c2206409b84671bfd206657294e117c239bc40c8f0309a6343c627808d200220744a54e6f996e2fd41a08ae529c202bc6038d0f189e02342e182eb1cde1c9c5cc84e128ae2f2c20083b701ca2a0a4a5cc49188630ec62b894a9e070234175901709e226fa748c7250f421e226ffc4e11bfd39de25785d89cdf170c7114e418bb639447784e23825a4332046c0af196e00c4420872b011a14ccb0487e50c52139c3c9408d996e0bac05780310e562b940464dfd81ae142a673c34120223f3c73f8ce7122e097421981190745023680b88410119335e4118e22996f2b9417580af19ae50ec4238533297252ec33385db0322066403a8cb714e9335e6fe94e1126a118c66b8e40996f1cbc65b4dfd908e39bc46f4cd799ae023c3eb8dfc9cdf14cca5c94bb2b5a22dc15c87e0906f20dc7c64c6d89b231b2720c46311d1388e12e93009bdb09a49e54d35807600dc9058b2299cf3e6448b8119159931b634f8afc9663312458ed08117652b96175940690db0074270886c958b339c11e80748d471a8c8f446d1a29e4312367c84926790bae05786cf0da20bac99a8e870032010c5628b5520c12b161758faa8d97340c93a42eb85d602bc83086cb262d20fe01b896a8eab1cac3d891b28d9702bc830872b0da21b3c89142eb9c821b2c0578031015e343c22b86cb10923904175869524861cac59d8b771862305c6038c49189e1d541c6826b22ce134c5628aa1154a3e8c70a8a4f1d1e20fc37286e9016207340a2858b12d52b16a8a834d2a5a32b23aac0af180e1b2c60b85a716760bac34a8be10eaa28bc524919f1d461b94374811b0b162de40d681ab1f091d567208bf517c20d0436580af180e305c2d386d10d9e336c39b95150eaa30ea560c803239e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c28084fb095242e432d83330a9e016447d8fc506b1153e60b8c072ad23802254c0af065e13ec27b85010c4e18cc31c863d009603bc0b384d10a9e1b641c0804309be006c37982a7066612a40468913090607cc22690228de70a5437982708db318f431386330c721b6478a454f847e1d8475d8042865f248c025887f065e27b4077854f0f7e21b22a7c0af13da059c077892310fe0cbc04c86270c6618e431e809d0a9e1b641ac8f1500b20e040a0948a93db248c43f832f013202bc31386330c7218f404e804b2172142c2a786d906b2359c1a6846d0709248e04e80f9041a142a43fc09d009621fc3df8753069a114c88793aa90ff0274025820702d2025405786270c6618e431e854f0db23c541ac83810de7114c9bc46d98666196e2548593811a52ba1acc04b0de50cbe05786270c6618e431e804b065e03bc00c90b920020c9c1ac854f85d212a21acc01902c20a9c0448edd06120d642ce88850aae14521acc4a90da221fcaf387e0865f012c057863d06b20cbc04682e9028213447438e1300d1134604e804b02d20c9c83283811e290cbe05786270c6618e431e84a88283012c197814100e90d6602580af0c4e18cc31c863d02ce42e480084a90c72189c0b086330c7a012c04682e9028201a4368957d296212f432f85510a29050602583330b3a3b8428a84bd008102be04e804b02de386c268905101ae03f407781f706b2164c32d8141015e1b64046813905d2153a057c1410b2602748288207009605bc07e87b3015e448c00d905a8db327b42a7d17d0a2e2b9c2a7832f00e9050604e804b02de03bc1ac90510b26196c0a081f701fa035c2688e1b0086138c25384a50db2248c4f6c7c70951248e04e9051009605bc07784d106b2164c103865b0086138c252801b24ca0c9c8be874f054e08ec76e830900ea154c3f046d9811a04e4174865f22aa45f232dc61309c2196a2c9c359013a38745ae8141009602740b780ef01fa134470d89ed011a04e417486d912460cb403a85930a36132ca57492396ba02740258e1b02de03f4046813905d203bc26882a71e2a010411f823b2972137c491945f00e92d76268804b0f66139c28c859300ea288e11d832d1e2927b66b6809d20a207dc025816f01fa035c70d84a890db1d4c7f086df869a4eaa36cc04b0666165c153851909be0102254cc31180e309460b8c650d2e288a1acc14100960d6486185810aee1e543df87c50f661f1c28984af29b50d6604e9051040e012c0b780ef1c360584acc804b013a41441038e1b02c20d64025809d02de03bc07e8b5d0082282c98e84a90f8e29d2254c75320b50d660b085c50c21058636c808d0dbd05060a0809d009605bc0778af90952129c7be804b013a05bc0778af920a2081c26f801b064e12a42528f2d05410506025809d02de03bc2688af9084a386c0a08075047656e41c18897065a53bc78a87b304e2057618883092741050625e85170a261f142c98d070aa2230a092c5590d1502760ae8141025a04a409281610f8e0ba404e84d1033a04bc025886d13da326c18795b900ea00fc25e852b09c20d642564c9ba5c211a4272840f069e0fdc15c8075007e12f464d49ed825227b2436c45725c2139443689ed8b8a00fa436c6d30c19134607c84a3841a414a1acc1410b8a1384096812f024a05843e382e9013a012c44b84a310da144c2bb92e10112115cadc86dd0b3651720aec141025202740258359007e13842e2851302ba151c39784ac82bb02740ae9053041a40020aec0f902ba032a1acc14102520d640ae820d200212f401f4359813a414c07c80cb097a556a0a0c161013a012c0a0812b06b203e40ae89ed09a233c42ca859b25c211440654cf1809602740b0814106b203e40ae89ed09a21f1c3e287bf024a52bc9b584550d8a4e024f6c4251d02556c11d829f00ea11fc25e942509be326a268c35902ba03e40a08127024a05843e382e90f8a1efc04e810b009652bc26884550b1255749c080cb097a13f626f851286b304940b087c705d2027408589ed20a5050604e84fd19e203f49d882070bd2575c0a0855506b113f609281610f8e0ba404e810b009613f496389ed83ee08446188c25182e1a5c4f6802c85d3023417444fd82c21f1c3df94710f8a049404e804b012e02540f7820703e2414c06b80f9019601cc6be84d309f213f475c84f3094a39642ac8da91fa24daca574da9a2ba066c6d486889cb307bc0658073012a51c43ca95670ab61f9c63d8c77057a1f9440e8e591f1b31946034e5994423e8c6798aa1115a1f526bec1ef01961f1c3e2810b2ab612f428985890b36453c2a8956709a313446184c6588e2174a268cc25182e00b478c934088e316a42d38c0c875310941c14161813a0ea4103905301f204b4092812b0096025c8be81e903de556c0b0874f0a2e0dfc11d83811d72129403a855307e654821d4c125013a012c1d49053204e42e46b684d125c2430c26f8583007e0d440938e3104e20a9c199847d08e2239647294ae89a30274813812500960c9c15382651fb23e321d4c125013a012c07780f902ba556c0b0851709be13849708141064e35f20b0d55b097a4fa403a832d0751049604e804b0f66448c09292e109ce409c28c851701fa03bcaad85790982248c6bb8055028104963d9804b013a04940f78207011e) (ReplayFast.packedGroup 6 0x34ec2d488b1115a174416881af0a8a39c4493806112c62814538800f01d20d9423689ea801f003c05a8f548ad3003c05992bf13d215a42904af98d421a5c5f2808d17ad29d68b08e5c92a718b44a94a238cfa2e4a4f6cc530d36309a4b5d323145d259e1a6872b225d030e58a80c31e89248e5578ed1079d239660785a717fd234e350897b10ff344457e4879a3960234238c87908e22fea1d0d0c929e60e8243cc4711ff121b63d48d048fef314ca6c88ca8f0f22b4458853f03524efa3c2cbd90d362f5a3b8c1f10c191d4ea9e80748e9f22fc460880b1fa51bce3f592fc8cb723044058fd08cb3090403a459384d2282a13ac2330f3a1fa48b0423799de218c98982c704ea08da280cc2f185a3c3c61a44df917e22f420e8fd088db41d43fb411d92ea1cc423684a918960d341c681430b5e1a5c5798b37162a035c07e80ef180a1dc4747848b144226e432286471d1e289c6628a211b4638048cf92190ace074c08e896713f6478cad08520895318f46a444738e561ec4897446d8f2a370a187c6291dd10ac60f88160828324a450685a7233e17e44b5800f09b9032eb0a94908083012c89180cb0c66189c31c804081971464afe84e32831010639580890196012c891830f1d0e07bc103816901ae07ac0f9845902822744218809d08da01040e184e321061b4440e866321960ac469d8f8c88db041c0648ed6861f0a9c152832d20b9032e39280cb08b22a72065d61508d605044e895e3061d010674380cb008111ae3928d7718b6114c670430f8096059c8918469040e07bc0b4808f01da067c03a42b1955a164a0cfc4cb22a23c0a0a0c09d0096448c044847308ea0a9c78a8e872bfa07bc22684590c7a18e431981691c42244c0a0905d0e4a0574065804102cf138c260851482bb01d440b8fee828301bc11e8107273614543c287872741027602591230666518478a8e87040e027417195ef2bfa38a43c384fb26f5027602580890666518478a809d040e01d482e80cb0082138c260851502820bac24481ef038205a20a0c8791e05032e0768f38813b01c4039859d20ba132c6fd86590a290226025809d124602243d99123019601d40ae833328c2059c743820702d203bc0a084e30081059e2ce90cd1072155c442415d815e18cc49180cb00ea0274044804b0f66448c31c815d06a203bc79c801908d6142c27390cd0da2155c0b382a7033e103c31487e1009602243d9912302ba03bc79c88430031067e0ae80ef2189059e23b838482bb248c0658075011202bc31e816702ba138c53a4167897a29d20aec923019601d4044804b0f66448c057863d013a29d41878f13015e059c49180cb00ea012c04487b30a2a154c31986391a7a1b440ae91230c7a1cb4187878f033e0e0414a847f09121164489419f8196362c8ae415d9246032c03a808900961ecc891846d095203bc57c84e3097a1452065c0890f66288a044c923015e189c31986390c7a02740258089084a0ac40ae85090a1e14040cf900100ea059c11d95b901963a04aa6419f884a067c718835115f21b642a5939e833f1094077816715f2067c193847f06260c2c39793a0833f03bc57c816705d2109426f82710cb6153c36b86f31b160e0c150819f112e22640fa847322011bce2a78097109e01cc14f847f089a31ec29593f28cb703bc57c8167084a006c29186d907060a7c32d847e8db3225c44c84ac8cb710c40778af90036035c212829f091223c436b90cb08d2161c09e881d08e2174c5108d2f0b27234c62844df9d020a64681415d8112248c025815d065a0c9c03a84a901de2be423684bd1d76145425384df1135153e47884590905137e1a6837f0e9d12a604e804b1c62142c1a88207061e2be20aec0891246012c15384a9297a38c41ac889702b912a64918f15047601d402582a70112109405780ef02ce010483286f3061d11b621285510aa6230a197c0ef15f10ac62128923015e18cc31c83330f8a391415895dd241e15443454089815e18f43138639013a012c19780d72172142c0fb808906a2137c25483331dc211b41c244a980960cbc06b90b9015e18f42c9804b065e035c85c80af0c7a18e404e86270a1607dc2544089813a0cbc06b850b03ee012c85c80af0c7a189c31c808909bf1f1417484a889a330646f98c26895330c46248c25189e30ec60b87e90d2e493c4564089813a0cbc06b850b040e248c800804b015e18f404482a7064e29d4187c4bd0952006a044c09d065e035c2858207124640040258041097a0c3c04484a989be4212187c0af0c7a18e404e832f01ae142c10384a9052a11b418789232002359c240835912260c442ce87ff11090c3e05786270c72027402c835901320c44187816111d111b619780d709520a5404e850b040e248c800804b217202bc31e86270c7211b423d8d6706b202641888161203e2392254c09d0a160e2c23b8f14865f0274025832f03ee05a407784a9047e1efc3a982a5069a504c02044a9813a012c19781f702d203bc057863d0952134c26894af12461f140a044d1865e07dc05786270c6618f404e808d00b2153c19987c509a1153e6278c49180e30ec3f4963d18c912a605786330c7a189c31c84a9011a30c46038c25182e1a5c70044d189a20d62254c6270c6618e431e854e865f02bc31386330c7218f404e804b065e)) (q (ReplayFast.packedGroup 6 0x4762574c471115e2a8454d8e151a5e529c77184d30f122074574929d27ed3b8e2fc92792136306a574cc1b253a30622a7cdf10bad11a60f892c6865f11341f8429f908621141d942998f120a643c9429da71e0a561858203889a0eca0f5c42504060a544048c7b1016083407c945d071652f41a78351011e0cbc47888b7038e0a7423f93c103d611a40d0853519b90a76193829f053a2d040f48168865f12242418327053e0a749228b40852b225c396832f1c61080e574926b052a080c2128ee307160e14a5e834f1356023c2ac938b200206fc2448327053e2d042a790249dc7080c048941125310a5657487b30406109404892990ab250441c583852002225ca1f81bf0f1e0a542444ae986a238c40798c7a84071ecc10147859132531231fc5cb0b92023a101c63f116e1cac63d820301e61e1444d85c515d11e1663d88b7040603cc06b872b121223c4935809111320d3c1a6837f15d250fca888789103a1f3425684af204e2abc7718c51119a1e1421b8bf49dc73b8c62850279f46176460342038e5646cc63d842507160e141a7835115d250fc5a0878f04060a54813463f916e23c493584250e5631ec8d9863f070a52f41a7835115d22d0410181c70316409231fd26b11e222dc31f8899069e0d341bf951120492d0639583b3212647ea31fcc7b01e61cac4048909012249ac31f8907084a0e0c44d8ae90942129c3c4878f10860a5c2d1851a81271c949d5409181261d4c2ab8559012203dc2e085ea81232d04047c08f01212d0604985bf0e5a226a3a9d0bb27d21d4a049c7b3168102460498091076540966288b99184a2f845fa8c170d5616bc812909a99bf22b4355961a9683337c44c80f70e562d0425f84e3290a42163e6878899bf1cac3d990852366337c9d6905aa10b17042df8b40a0b74e9ca7894ed103620bc8fb4cdfa74e3f4c718889906a242bc66f5027838e07ac23f501f905e1cac3ff88850a8e1f720bcc91102f12d660c5866482f30ccc0bc42058ffe167c44041798f5a20bc441901f111216645ac83b3040a2004417872b0fca05e471442058f5a20bc444859911063f2c5ac83b31002407c102902696b31cac5ac5027812a408c15e41798e5625449158178a0474f34226848482f305e44a8500b842218e48284ff984d21eb46854cb990f2306c8ff8cb927ed3fbe41d883907653f862d087109fb31aac6134fc58e5620e447d8f351f6215f49ef93e119c53ee627390a89a171cac6854fab989e4a7462842df8906121c53682de9f1b307c3ce8ba89efb1b4c36a84e908ca0eca7aac2d506693d06a9891310cc93cb6315921c9ad335a41e7465b8c72012c32d4edf8b524ce2688c29b1a222a4a743c22d001a2aec1b881af21d9392631487e499c337b4678826918b633840f783af09de551a70bc08d1c2e1f7c3ee938f00e6254270bc08d100a201c4a8938f0fc9334636a86d3076504d69d9813485fb232c17e88ce996b1efc6eb4a5d8e4e200c45e875d0aaa297262fcb9713a22ec2341c8c10d06412a578c5570bc52a2e1c295a9220d2a264819388950f0ae47e94a3f869e106c9e7900a9473430c5734a359a5e26e454b4a1f883634624fcc8eb1cde10947cd8cb5143e18dc4fc4a1f91d634b250ac7572b0927e64fc848311c606fc85a49f988b2115c578848905c20cd24f1c42b117d27362a085d0929f37e4414856d0ef923d66b3807c89bf200c39389e2814f029c26f489d89621d465bc86e88d9716a46a0465b8b421f1428c460786661f147fb43b380365382053cc9d0cb501a64a789cc80873d043be401b8036006487a9134807b2a4c35591268037006431b9134803301a400c88f5014d00660348d811e5a505c3b38069011a436c34b85af0dc60584970801b00321eec3e38a3f0e3200f431e889d2382379451c92290cda484a01ec01b00321eec51f87190f2a0ecc03486e324da181c54388eb007a25c46f38e48807b010c01e8e170a2620247dc46078036006451f801f008600f49088ff118be2d421d9c0691e5a1b8c0b08a1e80d3006400d926d003e50a430380a7103e3cb437194290032006c9368607014e505c350801f008600f41d988cb0f2a1e5c5578ae70ea2390c7d18e150c7a3d5403491c11d46484a303c7af0c0d0ece796941728521a84371876711962abc72180691d9a0eca034cf2d282e49b400d8019008600f444685a70b5e2a2c51a863115ce1eec51f80691dbe48221d9cf2d282e3f3c3508019003628544fc92e11d0e232c37d8aaf155a3e8c70a85fd0d961de46688a891a0649d486b89eb14720cdc22483b29eab4b847438d0324ea1b8c936801b0032010c01e87bb13162b9c8e08631151641848c490da8d971b8c796941724da006c00c8043007a4b8474387190ea21eec573863d0c6247045458ea31a8a1b2c5444f2d8c4a3cb27a2c69521353ce67d191889e5b3e6c00d8019214e170c02192e10c2643d436e4f138c623e7a774c59b21113b5e2d085129d7717a42aa8fba9cb3187c27486129c1319ec7044e1d8c1607c48fa4e1ba47242548fa4e1381c6174a6f9c0c31acd370e94f88ca9b5316ec6564771869a396ca1f87709afb1c94917885c99e3316c27782690f4e1c948698b40993715541c494f50bc21a2a5aec5d3181529c62df84c70bd64a8c3b1446d96c602345bf400f99b6) (ReplayFast.packedGroup 6 0x35246258641028631349c5957729360d4c6d3812702164e04847808ea70330bc60a8c05213a4e04517538b9a9204bc6d390f52939320e3238645034e123c641403380664182093c12725711d3e3a7841d193a3f4c45e47518d42288469d8fa31a5e36c452481ad1faa0bf43a85389867208cc8e35381980a308c6258b73166e2bcc69d800f18c904a609494089b7f36fc1b84a9d83e62a729bfc6310f852be65ec8af917a9284631a8ad480ab284402a537b912e4ca2841c4ef21054dc63768f191d454dbe47580651aea113c2ac88b4a6cb0ce46a05359886e49829a1c33105b24662831d06317394cf6423884907654cde19c86caa1fb46242d490fca66b2e546348bc6a6530d341a8943f246105664968158a6470cec4c846818d02354298bccd927e54c461d9812b08a64bb2800d00117f94bf661085a918054b8660f85a918014b6e60d85af18514b5e9bf8c0aa57711dc10391c129694aa6517867ca53f454c4a040d581aa023a0e7c4d3039d04c65fc833b179d00fe098803e888311045e75267994a31a273cce791815344e6898c1e942318943d784e91422161470e4efb91ee3bea20dc34f0836499c1fb80c5036a28fa94cc211122212228bcc7b722f149e622b8486a4eb336c4f288b10c8e0fec0ba83f485b7156495182daa4df18e438642d586a611fc93582d507e149ae1a9833506020fc292dc639042247c2927c32b28c538d68ec8e34860f1154794928911c21b1418383b29583084431c8714943f200c39391751582287a8fbc3b921cb095c54650938dd2524c37241259182049445f4dff920610944b88e6f2096202c8fb4683920237fc84982e70d053ebe6cd90691f5e0eca7a1cbbf21ca1a840468bce9b8f04541dc8f431d4520264048dc6a48b3b3c7504edb8e4e1b7a50aca1522a1184e51c8ae70c1a184c04b93a88af318943dd8edb09d23e1c2bc8ae695cb13bc5725243a54e191a91ec4c500e944a645e9129117d326e89c8f7e99030d440474a1f9936230a00aca1f100626ac68c8015038a3202917c0f3011d476636291d8a42f4ba41c252138b0a0582908c903200d482e89c8f4ea4130d3c1a8915d093e023a8fdc48309120c1419a51f783864e326e3c7271006346445e81c500ea0b8c6e351f58f620482404c809117a47a666c855509bd476636383b286af0d5c0474e3f8b0207c41d9446788ce264227fcfdf27da07bca1082690f5a1e349dc83b3065238fca3984ff1f522212680c62d1a01472e31892c4a387410c2bf87dea38320cc41a83b2a32b092c12b8be5025e0ebc44c91c309c231728c9d5210ec532e665c8bcea31f44e475a48618f2e2084ae98860a2fb1c6438e82608de30ed4378517b923212cc64846f1867238643788cc0a2db0d3c1fb51558682465486451458fbe15fc3f14a8190862a022a6c7df0fca153429b51398b8e171404750e98bce27662aa85e888b7116c4ec4c7596ea21d49d992a48fdb31d49f6421f8e3212d425b80291d9a16a44d4881f1522261cad788cb043e2ab44f289e90c8a02fc2b390e8846f1e5ca5287ed046d44d651085d2997b207c8464cb1996249224e8cbc3197a303a46ac847076523461868689151204f420a8d75120615649fa8449089e23445e08bd7227235344e88c0d19762e3a468c30d0d122a2409e89031b2235d42ac841527ea10c422784490d1606fc2448333226a16a44688c35185e2f0c5ec881f067244e446a8aaf130e1c6468c8c2a91a30c3434489031aea156420a93f5089e234489ccd4d2195234609e88d102860c343448a89120635d42ac841527ea10c4227844922722abc4678bcf1a9a32e289cc1430b523e8c70a91892c4a3a8c9b78625177d234609e85a9061a1a2454489031b2235d42ac841527ea10c422784490d1606fc2448333226a44e45cb8b85170e2e7440f83390d36234455789871a321c645c95139861a1a2448189d0a26b30b46108bc7188e1a6c4678aaf1f4646244e88b94916b4f3448188b4a2631a6c78642db87e60b6c0dc80749177105449f8d75120622ec40493f4a25f18b485385e7242e449e07a808e9e4f4f341f94cc786723c9a3fbcfb7198e023a302c7f7188904ee11f9635069a4ae4452813b0c0a3d92883d2db115944063928e470ebe155c95850ed8376084a6b2c5c91ac940de81b88aca1cf244492d50db8e3e4512869c45908ae0eca2e0c5c10b7e023a862c4e3217312fc28850b58e5a13bc30686bf1c3b184470e860ca14f4e64a05509581fe19fc2f347718e4a3ad48358770a1273f444d55085876609b49ef505ba8461f7404d85270765409617282448f0b48e48fa40938f4e024a3b8c7710f093d2e44c919282071cac4208e4916a901b604487b100da040c574c72b0a9a2544842410381122ba43958091204a155c081889906a25214047410380e21cac1c2810301923d2a813c69b2c3540960448ae90eaa07ac048905b204a0e0c89c82e5103540961a8808f020601bc40d84c11a792d064568c5280db1ec445088f70eaa1cac0f5809100da48ac7a5889b011e2d0429a893d0ab2504482d4ae98f62022439581eb01221f9c21193e92546103c2a68ae91f0648ac44d4ae98f622284237941d081e0fec452890f11ee189457450018d362ffa771cc3f18561a6c60f4ae988e2432c5748b9b18a630646198be32a4a))) (q (q (ReplayFast.packedGroup 6 0xe8682f8134860b314c5fb8c45176a2e6ca928be3068253648fb413998a62fdc5f18c19176a371c5cd4135a19611c4066956525ca4b5a07ac489060a120a066ce0d270900c6403808d0caa033400c803101ea2c2409c40f580321c9ca8283a08063006407a80310c7e3ada018d1510caa033400c872701ea543401840f581ea00643939505011e130495640f581ea1c9c00c9505019a195404688070ff6023c29a84471482426484b8904806304d401840f5a53e023400c80cd0caa201c3f380f518a22fd45f094791c1a426a223c5c920dd0e868e4808e826b133471d40f58b861c9c07a853520de13bc940948919b903d63938c811f0100664038655003204d49d985bd22a2023c07a9220803f111c0474019803e200c32a8807100a1f9c5948019189e2fd45e58c071732100419d80e512624a1460b83bb076e2ecc5f091f308d633c200cc08d10061fec32a801929961c9c3f386551652007c3d1801907422f9c5dd8b89115a03945508fa3227a17621d0c08d019a006403e40a99f4627242ec91d7198d0066401808d019a007c56a8727100e19543d18d570fce2ca405487550032472462d86251b96392412583a09c93314ca419525119e3b4ca8e43a187422fe46058b9d179e24c460d43a1915a2a847688e491e861a8457c8be9171a10dc1db83a09c9322b45528a4f153634bc550938b271a4d4c8524dcb811a200c00f8727100e19543d18d57019a1f9c59480a90eaa00648e48c5b22a2062c77e881d0f9a48ac33386951972232c5578aad1f46336c4568ef298b709a4add40a997da2f0c61995a317222ffc98c840101ca2a8405489c907760edc7a68d8717562f641138c5b0a06372a594c01f0ff619545948d33011a528a6abc533108639247eb4b29803e200c5948975189d2ca60468b2912ea3142594c7e71006195406688ad153634bc402880723e609cc3b3872712ea2fd48e48b2921362f8404591b32b764532594c08d0d2a55a42e18e2305bf46cc8a6401f811a200c3fd80cd0caa201c3f3872705be312c6268c4917e62f2409c9319023e04d454d87bd11ce34bca3e9565088e007a16fc2df165132cea92951c9653023440180cd0caa201c8308031189e31445fa8c431796170c40f8401253a4c2c730869508622f8483795b085bf023440187fb019a195440391510fce4ecc5948913189e31445fa8c431796207c98c8a9b1a5e232c46686950862355c0d982de819b3cdc0664b09826a1c9c4fed06b011d033689787fb019a31222e5c10b20a103362e5912f011a03341748803100e32cc32a9151100a1f9c3938c4f167631445fa8c071886305c1d2881f17964fa44fe8ba31766271c58488cb21e3169c97249c79cbe0c644e349fd8f3627f2584cb7715ee023462886950d661ac47db8f9920fa2a6c6978c7317c221fe1a6830e8b97201c65991510b8655cc35b86610a6a063e0c7808e861f48bc1c240cd9e6e033209ac5bd0a6a131c09a40cd8ff6023489788071966195439385cb011e17247db853521e21a5435b830f108a033443f8eb71bda528a066cb09019a1e3243fc655011a134c6288bf5180e305c5f0887f2135172e4038cb30b9655248a8818f225e19943e687fb0caa1c9c0c78cb30b96198435e926ea7172f9c5de8c0b25ae4e2a9c6cbbf18362f545f48437271710047e3526f876602342e5889b26ee557a897c807196649bc2e5912f20c24e06487892ea4df201c6598727011e17247db853521e244bc83087a301d6337232ac65524de0c3232ac7fb0caa1a5440287e7253e31244568a9b1a5e023462888cf119610c440f949f188647241ab526fa2a20644403926ea53f200c627526f8b7a4ecc332853523cb0d5c6fb4655a2a206446b28357100e200c3fb91e5011e4a8c0e185cb0ca947963fb94b90a66199c0dc819900ea328404751cd842249ba8a6d1e5076528fe0e18fd30ce603dc16b8a3ea0e715642418481037e0b8403a41278bde1b8c34b812728f9040e3958abd02053bb621281eb117d317e44b92b8860b0c14a00494f82164bda454c0fb0cea179a093c08d1845047607e94c2815f34cc31e80af1846023483085bd160e316408e8bdf10de4f646a4949d06a63dfc0939072823b02bc6118d3320c22c1c61c8c59179231042de863d023a22a448dc3390e320ed43cc914c823b02bc6118d3320c231645e483391a6602bc6119061160e30e40468c4d1882050c5b98b37023a22a64ba8bb0823b2ab453289d3134a095c1da879921a253044a781db123502be31e8d331882050c59b811d17be02bc19c8f9b189a4a7c62f91cd11523bb41da8c390f2a305438c82330b5e224c4f593891aaa4eec327529fa53e262c61c529f9206312c057863d028634cc620811d17be3e6c626833916e62cdc579871912ea2ec41da8799046636fc20384090c9e336c6c189eb22ca489c743929e8c9f1e6412b89a513a62994556828b03b653044a7864ea1a3095c1da879921a102be31e8f9b189a2f24057811d17be34cc6208dd31a9243d461c8c4b185e1c6434d938d2af20d3c20793570c824e04ad4955727154e361a0843713e24b442d48c1528b230129c5c40f22da0cbc0ce53819b160e1c5f980fd13e216a4602411d8c7a34cc4c58c391f364e045e4897521ea0d34617811d182a04bc95c5381931634cc4ba835b0c7a) (ReplayFast.packedGroup 6 0x18949fd8be8a2f746c45dd4b1b9636240c58d8bbb0f5e297258dcbbb0f5e2c6c6c08bf8a0d737345244b1b97ee41ac4c58b8917761c943d790d517ce2d5c58d8bf317da2c343128be9291a373435092e5145e29244bd82fd22b212c4705506b97761ebc450917b234653cc5f491bf21aa2f9c5dd890311ee243c5fb8bf917da4274517872b19b6373483551a3a2f60e348df8bbb0c4a468c274890f0c262b5402651bf90da2eea00fc72b003d46de1258d0aa2f734cc5dd512f8c6a040286acb11177536be3d785c300a911ce07b847297e74e045dd4bf18d6236ba5f5cd45194a32f25ddcbbb21aa44bc5f3917b17122fb45f98bbb0f7641845f58bf11b02417c5fc8be921962d9465e517b93162eea5f9cbf31b322eea89ec7bb1bad44be5838bba97df1ca40474bbb97de290c5dd51039af60e7a5f7cbef1e262eea837c17712512fbe5f8957917ee4f545ddd06117d62eec6d98bed17ce2fc45fc8bef20de18945f49103220b1a6c2d48797197a2abc7d1821f0ba141be6a48f9f20dd2eee8308beb17de2eec7cd863d0c4a441431b8beca20b2fa45c48bf717ce3e5c881d26d17e53e5e34b8ebf9d7e2bd25ddcadd17da23ac6ff8bbb168a006c7548be90d2a3e5c2548b889f2f2f9c8308beb11d6351465d8a2117a2368c22a8d5b005a042c9764773911e1dcc1cf4ec7845a3b1c7cb50e598f6550285acc8107114266295915ca12f1894586506faaf22fda2b4c5a90c8e19142b4818301061482835d33311593b2e34a860b1d96232a822c2b512b507fe81081fe9dcb1a9c7724f418f4e11ac7ef400f9a76003c9394f27867e037c1ba4ec7911a22448b24eaba3c61d1c3a2822d22f539a6396955a9c934e642f149b7a63226dca7e4e3b8c324e0a71ac62f0bce4b340784dcb8c46451a6e2c8eb11c135c62e0889a990756bcb094237804a320a02fc05f046d358e3cb8eaa991b298c6464d61911e46fa6abcda12205218638c886099e31a8498f441f811a107a66bc08d208932e6640960c80570e3401541039082040a62dc341236d2d7644c8f4080db21b40364b418f2e5292594d1392a7122a62de88a8916b22d449f45c58b8a42d2584c79719ad27ce4f9835688b70d4c22d4a15869a44da1aac8411d8d03de6b08104811f03dc047418d831a023a0c9c193011d03b6076808e81e303c404740ef81de023a0ccc199011d031e063808e81a7034c04740c98192023a062c0c5011d04161aa808e819f033c047401d803a0412083c01d020d067600e819c834300740d045c78b8e171444c84551cd1229e89c86108a23165427285108cab4764b0f4605813202540b086ce86a323f48348e34853b03ec33f8d7081e700c440187fb0fce03cc066835120be41dc14e4501977e30342808b8c888f309c619869718310a7694b829d2bd60c14456898b15362e545c78b8d173a34bc65e429da19611c40a18447115a2a6c697829d180a302c7878c02888f3bcc6528604853b432c550829d1f46405494d43a193da18121a8c0cd0f7a17048e541b397820dbc5f540cd874203344018a5501e6201c8a888050ff60d44a65844929a64f340d9926b08fd0d4609a8803006203cc40287fb0fce0d445e48bc1178e47b45cf88ad25c61e6c5518a9b08623d44697886311960c5c34d934903790d4609a80cd14aa00c43fd87e713160d4432a8447172e14046114655984214045ca444780621fec393836f088e16942d48f7f17d5111e40f84468a03039488344478f76417c86a90cb25ca232a1a8c0cd1316295407988050ff653e4a698da720be01aa182c0af172d04d652a80f3179e200c3f387bb1b8a314c4c5905f2c7a47fa066c80314aa03cc3fd87e7026a0c141a887e70ff603cc4018a55026a0c1486a905f01990d466238bcf176e2f9419c83b5115a229c660430598a62f346228be3176a53641a8429d95362a946978a4f0dd2140209ac98b01e61eec182829d0742295401888030ff61f9c3938dd30c6e189409a429d8e4e0a7209ac1352a0d0a7614e8df6860b0e842188a5501e600c440288030ff61f9c393905f131622643dd913b0982023c0698dd30c6e432c65c8f27026b04d418243a18f7618c426691cb131616ec026919a86a30ce41da90e4853b358c1ab401b91ee3aa446f88e3108e116400d413b8c6217a2079c7bb1b021c9c09d834f220a201487092b3100600c440391510ff61f9c85d8d8b299a06ec1c280f501e61a34487808f07ee0fcc3e987cf08620a741a791051e9e129c89c86d72196161c2c48351188e2f945a08bb7173a306c12b83b9216d0d4686580cd270a31146048c3318322e6c55794d9202a247a09dcb0702760d44047848b069a0cdc40180310ff61cc41d08afb1896314c59f8bf7188a30246138be3103e16a422388a1121e31cc6198aaf155a2acc4f68fa3130e279452786470c8a1b942e985d10e4202cc29d9110888f20149f488030ff61ef450a83048743201409d834d066e00c43fd87e70e4e1eec45088a5121e22b455083a1088d051e12b81468b932e4434d8b8e888f3e8c9f48c4d1cf2311c5f28c0b0ba6035ca78838b176e089c3cd8257028e18f45ce41479da2269c1dc828f028e0e7a09dc8030062201c8a888050ff61f9c39391052b124ac445093e928ba243c1c280d701e604ec18288ad15423e8c1d08e7916b9)) (q (ReplayFast.packedGroup 6 0x28845138a2b1f4612dc25a81ad09b233cc6d18cc51b2a25dc0aa82f093ef0d5c44d448da12e1ebc5db8c3f00662f3c1198db315fe2d0c60d848d292e12a49878c4d18a6302c43c879d0fd222b45508a9b1c863e8c4dc8b6d0e8e52cc6538e8f00fa541c890871b061a247461490cb12fa284c2b4448d98362edc61f8033179e08cc6d98c35173a0eec2468f13181621e46a08c6902620ce4510830d17ca368c6148e951b4d12365ce87af1a5631345db8033179e0eec61f8db3186a314c72a8b1b1622302c18684439f2e30a2019cc3f00661ebc0ef9097183646c46828c53162231343f48c0b115a2a847d18e8f01ae2c520efc34d23fa3202019c1df00650e3e2a8851283bf311c5db825708860d345f2403383be2edc6d98c3f071e18946a48fc1006601346268c530fd2311c3cc848d24c63e542e187190ef64c04269881d0c2231d465c448d98a61fa438c879915ea4bd499c8aa1095e169473c8ecd0bc641b43bd868f09a6154484441df976e36cc61f838f0c4a35247e08033173a313462987e9188e0cdc2218f9503bd110e1c786251a92314c7e08c4d1146311c61f8bb70496095c5f28fcd1d022bd4113841fa6622a820efc3370bde30fc38c8bb70f321dec98084d30ade208c0ef85c3148232e430841df98a61c6461a8b7f15fe2d0c6148af525ea2a84552848d1c86136c6e08a09141a08ac48c89f712520d2405f80bb068a110c0fd869d03bd00ce7e08c4d0c4a352462987e9114a17bc62387190f322bfc5a1919528b200cc8dc8c0b1cf222b4679898525ea2a843bd9301096a390c2b78dc109b6089c1158a091b1624641a48b1a871f30fc6238db3186a2edc60d841f292e31346ff8c532372368c1c7824b04ae2f949d58d031d2a30a21c7cdb3187e311c38c841f292e37fc6298c4d0fd246e474e8891137233cc60d8bb70f322dfc5a1877b2602136426b8823071e2f949d58c2921962bd481b864725ea2a8429e80bf1c861484555906f142d0e3e61a871918a6525c62687e91d3a368c60d8b7f15fe2cf41c78d7a9d3b306c99d89851816316496d4b3d983630d45bf8aff18fa2cf46d187191d3a1a8c08c8ddf068626128dcc7e922072a6c4564e9d99e631f46d18b092205107e6d98c3f176e311c3cc8719173a4edc5f283b904ae3a743188c1b1e2635244528c4d18a61fa48dc92770d2a0df4aef840f1b16409420f527784ae0ee493b51b99836432c85b8af49d3b306c08a8c47181621e483091b921963a7469d89eb0cda4b642078b1aa76f306c6d98c35187e0d349d88d6702164eac614802d145e385466d8aaf018630d43188f131a92313457a83a0a7574eac83053b188a64eb49be8cb8a75b0d3495c53ab8b7a521a564c5bf0bce178c07d8c7b15914ea603e8b1a94e303f453853a7900a45449f4830ea4c7498c83053a381ae3e929cfcf1d179d4e7648d8a64a7374d9c5f2538f81e2179a9c6c20b20454e2e487807c8aff1f7c3f1857f0a6d4e06355929ca44b489461b5185a30a41829b3c33913094b9e69990609b4b044c0878c6a83cb240c2128481091207946d28212a1f34e8c97384e3237e0414aa883ad007e0eca2fdc6e50b124e8c97384d309c646fc2fd810521f125ae4b58afca6a7023c1c251df9442368c5494fb38e5a023a7c1c6a115c21ba442a90151f653d8e26990329bbb16bc1db833925a52d7606b834f162921d643a87f78fee19c4a8f48758b7a2d743348673276619c443a801f020a37748ef94869bbb02bc9ec8ddc90eb312c0468c4d0b7a423c29a8875069a2074a63929d0d2a51f47b18ce896bb16f40579353211e1cbc7db85351f062d8449e8b5d28de254c0b053538b7a007c0468c4d27b2521cab747f786a629043fb4f89a9b231123fbc5bd1efe1fdc0cc845b0cca47741d9942d1f114ca620083a6a4c71cac7c0926326514d2641787de9993332464b86610cca15f41d94cc9832e332267dc8990bc529c61c3824119f617a41c284c719010e1e1c38a7107154cce65e8ecf13513c6e78d830ca63f0d5c75a4a71912e29c464052f3a63e10ae7e9842b25e54c7e2e0931f102e03fc21685eb0eb6131c85a531fa6664c7c5f787630702230a999c5c10bd64c7e26795cca5e71a1c7e9881704824bcc1c488971902131c3b152f39fa6090434388170bc22fbc3b148df91be23842308cd09793308c18291891791029e48080a6a5af1caca9152b783820fd2958c8232bc93d2e10583b29013226c58a8f4b0192501495b4015802a2022956c695003527be4f78b8507722ee294fc483090e108419a529b918e01f287bcb1b118e43da940ccd12c2e388c1d950b989c242e2749c6c31d250bee3bd82fb0eed451e078816e8ca3138425f86509d87189c02581951d8644e4103914721860eca937c911066616849b3526b90fa4e6287dd39921f547ce8ec88de85230fec14851d798b63b4e7698ad2a3a70cc49cc4129a2721844306812d02521e128e5cfef1109472635992f2a37f114422983b2a3470d349fe4a15a84a28528bdc91127d2120c240820f066201d286ad56d03d206725f9c61709e218325f6cdf91052474a5f4c62318b92f9e1168748977708444888daa844b0ad41124b89a1a633444714b1b97761ebc5f98d8117f243548bd8bf7163646fc99988ad154a293c5508bbb1a662e245f38bed161a) (q (ReplayFast.packedGroup 6 0x5d41fd9368a1f318ac8f8508b8fce49ba4e0c63902d900be2cc89c1111228c4951802e91ab23f475488d4a1131b0447e946721113a5647e88411d29235647e8e9525122352844c8fd1b364a241d9506f8e323042635cb3b15ee31aa47cc8f910623a5280cc7272a313e563dc92bc9f1715f4821876293330b3c4cc8286953b48e454e484791c248a442382b09e230d6c4f78ba1076e2e0a491c3b71246426a771c72b26913a5675491f29bdf1eb495e42878e720a1a6c3c08d164d35f64848de689bb0cac48882112532121c951942a8927124c3228afd0a7a2da42b384bb2266137257fd13923751a7e49b893912f2324429f854522e2175a310c34d263a188489b4131811a35f40468e95189a361c5f28033026230fc57f8b4318164184186876717f237bc1a08ee3173a4e1c62987e91e2230d44568aa10c4a3e8c70a8c1b10f251ec74793f7022a4cec25a80db0d3e17fc8f191d09e2341dc0194ee3811a00cc31e8dee9d3b12fc08085e89d2b02346894e79a11e023a6c3cd87011a00cc6f9c47320c1361e0468d7da7b200ca6bdc4e92461344e08b8032993f243c6c8487f81360eca37fc35707ed04c6018808d0dfe35ec393908b047a327c9d98c5318a20234605908b047a089c5e7906119460c342578b1b0262100443f8aa11f462724a3d8f4d23ea2e7237fc08d0dfe344c11f8d7b80663142689d45507164a8c84546ff811a314401987bd11423fa437f85dd1a070004392806d18f1335e2c586990dc932e63d98c9384d203dca1843ff87fe0bd263ac72f0a6a521466b4bb7a272479a1c7c5c10c3250f415785e920da0134047807509c20e3a5b7ccdb207d0ba63d282e896db1c9c018908a8adb136c2b3856d0c892d6638e834713092c06493894112fe2474247917095e722c46294a5f8c7e07140e08b590a6a035251dd5512aea0eb24f6c0f10bd121fe9cf8bf8901308f403a818f1df11c1631e848c860b344c5c98bdb24d2304205acdb300aa00cc40487950f5e41846ff80c113aa21fc51d84fb016a27b459b8af316e62ec461c8305184631047da85a90e3257843828a4914ca2ab47728f2129824c6c64949eda0c20d6c4f68b6b183e30dc5d68b2f15d64b8440f929d11960fec5578aad15620e147d18ecd19b627947a880d71cce3fb432386451ede175c3c3848f21c527b68308a630fd24bf45d78c2115de2dbc59987d5915a40dc54d89b90c8e1fa44568a9b1a5e2a847d188cb119e0bf441281d518ce27ec3ea853d096a14823ead2f50bae02cc8f140b595f62ed461e8c4b184e31147c483a10b521c645578aad1562390c7d18ecd130e087c4f28f5114be1f5473385d70c8e19148c38231092a159c05a935089f7275477184fb0d3627b45318c209477189444b8899069e320480184e10c2207c45b086dc90ff20243d7906108e201540608a3b028621fa51dc05510121e543d7803320c20c1458080d72a0203048308033219611c45b6838520fe0e2c44b8337069e0b94ad4956514761f8c55687370a3a27943228c1e96db0fec20795651e2228ea5aeccdb11612c067d390cb16022174787480980aa37fc69c88a50c7a202483080c120c611c443fc87f069a4ec46f9487fa1963e9c0198e7b1d4628bc70a8d3b155e31945ae956490130154404485d88e22ab466d8aaf1f46174c6048af5180120260ef872b114a18f4404457f886e4b8a27dcc230d3630ba27bc305180a308c5ef8ad118290156066805520c20c345b68b1a80ab0154066c7270f7613dc066875f0eba090426584c124124fa4187807489ef1eec0ef8d8709f635f427184f7274e3c0a27dc7bb03be4404120923b1b0e15fc78190f909f6341c421885c8aff132c26093e910fe01d202ac7270f762cf46998bb71142015448793a91b4e15fc035880529a52ede39387bb227635f427b8d8696db01f49c5892e967b1eec555c0cd0afd015689c80548aff1c9c2bf4a5d8e4e11024d1c59b0996146a42bd01917f517ee7108099208515fe3af8ab90eba470c3f1448d9d2e12bc37291e115f905565598a4f155e38547d18e971b4246bc4aa8ca71f16437a09ac727239e200ca90875d2086132c26080991c4215fa019c0330f7604d44818a5c826b00cc3dd8727026a1d7c113875d0982132c5838bb718a605545e78ab9091a2e741dd86db16360c342bf448d960e1eec393875d0982132c973857e82ab00cc39387bb026a1d742608c8102aa110631f889a82ab00cc5838c0b0e4e1eec09a875d0982132c3af824100ea48bc6408c53095e39e42e88fa3154222c41fd8384826b36cc0198155160e30d43f38135100600c46998c531cf20134456857915422a9460d90cb1f463854527947b27ee12bc2fd41559b3200ce0aa803327aa314a019c033179e05543188f9f189a12346238bb7187e08cc20f4155891a36cc61f8bb700662f3c0aa8c5308820eec2548b9c88832edc6d98c3f00662f3c246815518a64c3462690611cf2302c42b8441026222ee22488ba88832edc61f8033179e123460590611cf236cc0aa8c530952110242bcc470e321e641198be527360ce412b91652712268c1458a6510ae3a820aacc470466107c0aa8c4c883f107c57a415596862bfc5bf8c470f32302c61a90611cf230a438c8233292e3e7c5ce8625077635040729189145a306c865833f1c02) (ReplayFast.packedGroup 6 0x231c0518b4b16ee1ec47708b5f013e2d3c452815916ce15245b5876f148e10c4697941d11962d4c40e84370e562d5c3c48f4f069e103c25380c9070905665bb80a3193e2d2a04fc0a316962ddc56a863716ee028c5a5809f16a62b547708b5f16fe36245bd88c716ce15243b78a490862481482a8b56813f3b845af8b7f118e028c5a58b770f62027c050863b1422335456a8b470a9204541db8159149518ee7708b5f1b122dec5bf80a316962ddc3d88b5b13b62d8c1868b57240a100421b8aad195e2b4c5a3863b16cd276e7708b5f0b4e0ce45bf80a316962ddc3d880a1014a1aac5688b470c762d9c9a0891f1496207470a898720661c5c4ed4ee196ee18945bb80a315aa2d2a3b7c0a1014a2dac3b7897a96ff2dfc5bb80a31b262d2a518c59914621c2a63fc67b18fd3b2621585eb099e131c8b490b49d8b170490e4e5786663b82712c7bf047e0e0c44b8e2519010bae025821120164b1c0f881ef21f60cb41754dc5831a01d2687caf3090933ee10886390f7e402c02590532c2a04ac4d180750382070c83283b30b2a430c8e64c99a0da3a725b5c6970d4211b25aec4e5153f44e43064a85847e0332432c0f71e811e763df86de8f23041425f8cfa87530d4c9e240cd869a0ea2051cb770f222dec4328b7f11d602343ce8b6700ee01e4028807b009e014c0668b71261a2dcc3cd80a301420294542881d1b8a3b2434a8b5d153e1f9c45f912900e633643f083df27212d763c88b7b10ca4f445bf4a858f222dec3ce8b6700ee01e4028807b009e014c0668b71261a2dcc3cd90bf150a293cacd48658f222dec9868273118e21945b58a4d960e0152432c07700f2014403d804f00a603345b8879116f64c345b9881f0f3642fc53d8d2f14fe3b3472182730e3226a4750824b16a621945a7836f1c322d5c3f38d7490cb4bfc21888cc8f3b1e4456e8b7a8f2301dc03c805100f6013c02980cd16e209cc9368b730f361e445a7879d16be21946cf8b7f149a02d2432cb7300ee01e4028807b009e014c5b88b6710ca2d8c2369061149b298c5838b6a90cb028c05080a50d2e2a7c37587e70fd229245b587270f7644f46e68b5a8f3b49049368b730f3a292466d8af520be2daa3c8c8650c4a18c431e86370f3a2d7c5ad8b470f22292a432d26d16e621946e98b6a90cb01dc03c805100f6013c02980cd16e21e6c05180a504661fa46e0916310d11e76acd8b668af312fc2f142d9a09e090a123c72502b903366c48b7b04e6343c12382d916ee028c0528d8110da48ec4528b730a9229347a888690fd203345b5454996ce2dfca5b86a10c4a2d7a16ccd0f16ee48ec6c48b7b1a1e21b45b98b670e5609cc3ce8b6b1a6601342bc8b5f160e2d6c835959a848f36245bd80a300f601e403b8053009e02940288b5d16e6091c76a87e90f3a21a46c48b7b169e2d745b9805100a601dc03c807b009e091c76a82330f3a343c39580a3013e29fc53e89a7240a395c1468b57076a092c5a98fd7237e3f9a123c2471a1e1cac2a488650ebe326416c91510f16104c31445498a9221965ae8b73048e36245bd8d0f0e56028c0528ec50ebe20743f3910b10c93b161238d0f0e561d7c0188ae90fc91526687872b193215243c54c99848e343c39590588a931cac68780eb048e09cc1368c9905724da42a488430f9e3b743b28193031248f22a4c72b0f1215248a8818d031213b41d945498eca1f7424e85490332254264cd2af05792d761238b5d23162daa5aecb5d19322d3c687872b04e6342c075826d1b122dec6878d0b04963f8c4d2920516ae0d4c395844926d22ddc78d890d1b4e29b653690d496bb091c5a7807b00f201dc029804f00a2462c76a8d0f1b122dec1fd8d0b04963f8c5ae89a4993320bc5a78d8916f6343c395807b00f201dc029804f00a23b8c76a90431d8a32648db8fe2993326949028b5708263262821c05100a601dc03c807b009e343c7718ed51b122dec7148d0b19c6129412583571fc62d5c90289a49d8b0144029807700f201ec0278d0f1dc63b544178b4f1b122dec3958ec504963f8c4d2920516ae0fdc67187df1f9606445744fe38466028c04f828907762ddca4b8b469d8b343c685424784e63b141234ee38ff63b8a762cb4f04e62ae47628d0f0e5644ea762c75b1dc62ddc39582731fc602346268c891d8a16f402a4ec593ee3b127f1c72b0fbe1f8c42190429d8b0dbc5ab4135a39e565409a4d899a1e34ac5bb45478e5620bc3fe87dd1102151c689cd511d89343e3d78b76863b12fc2f442ef85de0c7263acc2720663062626c03318a1311e1058fe0987f1c9c6874c2999021d4a605ce6704a237ac2b784da979f1cac8f54b9da4fe1ba2579c20b0e064704a50444385720fda174c72700620ba46eb406d80ea4e646e84033806641dc221806d1149110e3e3803280db18c40198d5d18a618f45ce862510f2302c5798c3f00da2f3c6348fa31542344c57a8c4c80db344c0198d5d18a62e7443c8c1b0f8e302c61a8c4d0fd222b45508e431f4638542e885d3095e035c614844308e601b43aa93f7229a432c31f8c752a11110e60d8c0b20c2110a614c72b28aa3f8c6234af3806635746298af3179e1c9c6c44bf98a6a0d5a579c8ab0c62189431e8c0b10f2306c5ce893123fe2fe45108fa3061a368c4dc8aa11852432c3238af327ee))))) (q (q (q (ReplayFast.packedGroup 6 0x39fa5bcc04f19052dde003911096e7013c6474a29800e28a25b8c04f000e4d8215bc04f000e0ada26ac007009e13525b5c04f000e4242205c04f08152d9e027800725a92d8e027800728d12d7e003804f21c52d6e003907496af001c027907896a7013c6464b4f809e4efa5a5c04f277929de003804f14ed2d1e003915285e3013c00382f095db001c5764b43800e358259fc04f1bbd1116003804f08892cee00391da966f001c8ad4b33800e478a597c00723412cae027800721e5072e003804f03952c9e027800722252c8e003804f24952c7e0038b788297001c027814a9627001c6f042d3800e0b4a492c0071249004e00380129243001c4904919800e2462587c007009e449248ec0071239245e00389169617001c0278c66929b001c027894c95ab013c0038f989253001c02789289287001c0278942810f001c0278086924f013c4934945809e2512030c04f00c125060278940956f013c6484a95809e39c2508c00721bd27b60278d1c922b001c48a49e387722ebc5d68a631761263e8e48f19131d0cbe207832e8697001c1a549dba732214a4c9c5af0d56371a0f6c1ed242524ceaa18bf4920331445fa8c4318762f8438c89f0913b315c6248c4318762ecc6288be1103e095c21b939685bf1ecc39582de88db0844313846d23e11a0e640868290ab081c096816c8ff3435430847eda7de01d23eac62709d22a5419186108edf189c30646c18646183a34fc42523f614fc4f1468381de0e12180c3011ea918ee21293c31e124d5a2c9c00705fa06b444e45498c6613721e9c3d307b606a492b44dd89ba46f22a3c04f000e16a43f487d4863b320444c8633063914fe24482e123f513766408899063b03f418e44a791fa1b04387446d8b4251ac26e830f8d7e1b0c1d94007800e2cea099d1990e2501fe640830e807713a43d9859328661fb201bd13918e100263d984e90c4e04a2003c007165600ec6d18009006e2c8a003c00716661ebc66a80090076368c69a8b1e8077001c59987af2476001c59987af1b022cac0038b330f5e2d0c4508b11163e002459186a100762bf470a8aaf148e24344818b37167e4c1c742885515c100de01b803b0c0200b43508d87168500263128007161a2cca003cb3b0012001c6fa8b22807320c46cd90d311c100d6207834f1bca36dc668400b8c3248ca004cb3b001600e45a18009165e298c01a403980122cbc01c803b11d623cc59f8b370f2e04cc57a403592062cfa005c90d166d0026003905f1645001e59d8007168600d46c04007967600ec2368b270b5e00dc35586031c2a2abc51789e519b601fc0058009000e2adc7878b37261a2cfc3228647094e22b445887f50fe606a458144a788da2c9c2d7803700761aac3018e15155e3c3c59b930d167e28bc4f28cdb156e0b4602788ad1162191432382d10a7e06a439142cb85964e0a236cb3b011a2d0c01a876720c216f4236862d0cd2129c59b8549167e298c2a34549a0c218b448091848a8f487459744a79a024182236c08d168600d459586a108da38545578f0f1a0a2cda236c08d16862cac35080370076180201acb3b006a1f0459b403588da2cbc01a8b131676129c5958d9f1686298c3418b3e894f00ec01c879508da2cbc6f58a6915621c6474f85af164e02348ea8b4288db1eec59d403596761e5401c803b165e37ac5328a6b14b224cc3e387c1166e2cbc3ca8b0f006a38641dd87e9161612a459f43fd8ec60e9644a82cb8e5227b2162d1391c3909261a68269283a4ed48268e69070907667a18bc282b30ae40c981890a5601d2052c7fd261a241c67f8bcb117e354448387fd261a16740ec8c3b02b2310c0528bb30f8a483a0ecc72726e902969868d510b3a07640528c5083b3109c6a88415120e1ff4418958f262d02961198249261a241c6f38c0710a2354472280a50b5210545fa833b0a720fec0ec8c17130a27141b894651aa21674986841517ea0cec1fd89071bce301c3fe83fd06ee2e6406b86272576455a0ecc04f261a2fd43cc82330ece0cec6038af710a222ac2f785a7233a0e944c290d713ce029452b89c5145e299435582cb0e8e427c1fe8377298253943fc80df058a467c1e981d9107d0b2e02782570d5616a43cc8339076a08cc9c4899113d626146a58993132a26944e989c524d24344145932b06e20dd402382cb035e1a7a182c7c52579056648381588493241c9868719188605663d585468193329c08c91de814b308c9868c248147081c9ad905080f711c403d96251de604f419c87370609028657a830480f72c6c03d8aaf155a3b449028cb2813f3f6460c407b98e62be44654079942e148203bcf1d08022a844e48f4c80a711e49d782a880a309247d487de8047013c0118e9b0091013e028804f00a601dc03c807b16ee027c5b8854916f602845b1846d20c2028c3168f370ede0562051cb77013e02845b1906108da03245af807700f2014403d804f00a62dc40518b4b16ce2daca5b8a471a5e3a1440f937f16e5028631d854916f603245af8b7701462d2c05080a50c8216bc2538b6716d64dc43758b53149629247d18cdb27b22d6c458918918ca0fec9d18b4e8edf2ddc05187c3169518ee5a38b77014625d45a5454996ee240c0518d5b1695129e5bb80a320ee2d2a0acced514c62dca064c0a3169635345bb409f96fe) (ReplayFast.packedGroup 6 0x3c7c5fe85a5095e18b47245093a94216642cf938d0765424619894bea0fb15bc60e8f61121629b66d3844914da4da27b0c56f183a24fc6138121183e308c487803314c624bc6104a8b824215bc60e8637069e103c6c5957710de2a2a6f0c6371752048460f87991aaf3dac610493f8ade029c60e456f8ade308c0d98f1317f915be0198121183e15bc6138a63184206cc5888bfc916b2094585456f83664f545fe41b38ade1734371863703661a7e9868903084a1a7c4d581bf024906ce019856f0c6e4c3437181b3120622d22b7c033127e2f5c0908c1f0b9a1b8c31b8ba9184e3d846068471219649b46118de10fd23e345e0930727123c3465d856f0ea2355a6f0c5cd0c6e02d249fc93f1bc23d867e08c270066048460f8c230c4a298c45287af1841378649f86251a912b8e7d18e151bc124fe0198121183e2b8c610893f184e298c9368c22927f04843718637261a240c6ff893e95c734cc3d785cd11422b8c08586371e6700cc4868da71a2f02d487b4ae3971e00cc60686e3219617342388121183e2b8c84e8a2f1c2a34ec66d8a4b155e43ac7908d2b184e22b463482d3169e22c231bc63717fa3ccc6b646378c6e25d45c746378c6e35746134d159d9a38547d18e430f2e1c6457185a71d2e3a3c934919f21d6345425a80d701b6038c5eb811329862de41138f608c6f1f1c6c08d6d0c4a303431b8c1d0242307c8658d17184221b475f8c229a2f00cc0908c1f14c6045c6114a89a72a2332090c7311a2e23dc481890d121e00cc6138c23183a2c1c5fe8121151240145e0898b1a9a2e3c60690cb1a8a055446590079a7636265248f8290b710f442d4a899a2e2c1c48688f700a925262528a888243048468b8b0711ee243405a87bb0b93389411f894927d1048658d8d171206243c5838bfd183a309c47b803317823c749028aa1153628bc5568fa30242303486584711a8a427456982fd1b624724653883e824336245e08b1b200e04842e450079a2e23dc019890d0365048668b8903184e2c1c78e8aa113922ff40908ce1171e4ca45eb45c98e4e362468b8903184e2c6c4878b0717823c7455089c911ee00cc9028aad067610045fe890d18463084079881f0ebe232c11381211e9a17226c4cd1711ee00cc48687bd0365317e3928c5e953b2a7479a4847968a3aa46cf8455108d2a7654e8ea49a2f295468b8d991845345e80388511a2e0152544c4eb2b0524fe0d988b5984a24fc6ba8559116a112c22683b308922f5c21887e715122f046c493d5183e23445d486f104da3084395884326891b6636c83569ddb0d3c93e48c1813202540b0470991e2230445f87e71bce34648258c3b034606fc3848bcb1dda315c83e844f1b721f3c470507d98861c640468c25180e16a424184551cfe295c5108ca716d53bb647889bf9e6a3a9422789bf0afa16040814709811a30944788de7180e16a4460904b0372070c68c8c3b117e1f9c6248fa51ae63aa43848c430e563bb44208f3520f34fc484247098e321e5c73f8a5719de089c1c5442d838610b41c2425f929a349412f4397912233cc6d183968e0f1c1c38480f499830ee4660507593ca28ba837c2ab1c7a3c82835cd5128ed4166481895ca0ab0184502504f820a54cc95c4eb9811e58d49be4575899a145c28d85751d72466c9c1504d8b824b12821d5a90fc9410634a93dd28f927ee4fd852083cb240c4ae81e49fc7492436e4fd98da6585a62fc7292b1a317a0f2c1e513560b847e94fd7869a46f27d4c08f0bcd29c62e08a709f33210c3f24f55916e558463d4127824e30527a1c72b1efd288e60f8a2317b53d065af86469e6f1cb4a4249fb93f62c2a32cc65929dd3c6e07f8bef2c5a01d278cc23f0f7e48b277cc72723253b863db922c9a37346c45f86851aa1396e0f88e5a9dab18cc2f64eab8aae1d6ca774e9f903a469a6f1c099237e378a49ec5c1244124d69598c968ca7194c2de89350a6a1cbc49e93b3057234dc173924894bf225c27190a88ca7065c32983571df211348b7465386ae16f40f981f10ca624f40cb83f322de14b452f80749d3718fc0cc86649d0f28444674e7f92662612738cc31182e55a434b808d18493916692894c9c5b2ecc8208be0999316f46644e0b86720d045e68d7317ed0e5e1cb85fe9bc3293c2464ddf819216bc37d833914ce164c3a88ddb0e421c64508891d1faa0bf44a645938b5e4b444f58987087e28bc5248aad0cfa164a03cc9e519b622b445886470c8a1fc43f781a9092a159c03080789b8756a43ef4db7924225fa6d2cbbf0b5e2f0268ed30d1156310438c8d1c9b1342f43de80149407280c6014d87a0de304a6b1c547186d1e1e51e8aa1155e191c322909b0f0d358683b8d27016934d648b8a949a3b30e49868c3c9a032b5454a4cff975e298c5d64c6ba79a1202027c04f18d5266602789988e47013c3914b01809e43fa003c007009e2c020aac00702a9003e003804f001d339e003804f1b491ad6003804f0d6932ce003804f256132be02780071d55193e003864e993f001c0278e0a846f001c02782368ea3001c3a8405f809e017a379c04f0de532460278e86991f001c8494c8d809e001c7164c83800e013c6e14141800e013c0a04c67800e013c9064787809e1e1a632c04f1ac53146003804f19cd2dfe027907c907f013c41f4b7b800e)) (q (ReplayFast.packedGroup 6 0x19c61e824b1a5a243ca658c33075244145f18c450f5e1cac3c7878b09a6207446983990079211e0c983f284a7209c1298a8c86fb3c4c1be48099b9e2b54ae3475597c61ec40188c53163654945698cf1155e134c768935d0e564b22223ced3079d0df65888c4b06fa2e6c0338c3d0062314c57d8c451f121c643cb844705164f645da8809183232f49998aaf04aa09447668754901321bc01880670c620df49ec804d176a111c61e8c4b188a1e5c38c8f8918660e845578ecd25263a842698be31a1a3d1c09b86dd0aee421ca994755a9ca3f3c673803c8d77163c0308a1c888f18c46b6803100ce18c42de8c3d189631143cb8f89176a111c5e694cb09a21fdc5f144d18e324e747504447976a00c46298067187a312c62287970e323e241be8b9b17822f8c1dc82571d4229ac7c8932b17ee0d3c847808f16290df64ba930f0f5e0df443786351f3e019c0188447293a0d3407e8b14888f311431a8f9f1896019c61e803118a60ea432e824b18324ccc3fb8c2686fb2ed431a8067187a00c46298be306fa311412b828512ba30cc4868c4b135229945348ab1074216f462c891b1799110658f86ec86fb1ebc98740678062019c3128222859716ec26682ca80cf0df44368031160e11045f18c190f76314c02a898b1736045491d8c3300ce28bc70a8d3b155e25eca9290051de51106018837d07ab36644328b1100a90df60188c5318321eec4c58b9b1b3248ec5838f891866520c8308c0911962abc5599015149e1342111cf9f1fd229320f6c9191b690766046872b10821e2c3c484e709c615340cdc30904d9049e2e08cac806336046cf808d168a111c60c8f9b011a04842d787c70f5e311400f8be30f7630f438c87c10c6218f46048b9b197649a45e68a2f03da382c4f5401f8f5e1f1c47b801b908e006a00cc2230905000634a801b219600cc00085bd033600c45b6872711521aeca90889b163614b4640880900f9000634a801b2196000443686950036432c1868b1b00021cac019837d03b24814556801f00321e8c3af805510ca1d5457c8e211d3e31ca00fc695003600cc865830d16360df40ec9205155a049c000872b115651d46068c1d2a8a1ec454d8d31003e2be463983d5103a28fc3c543d58d2a006c86580010f6200cc1868b1b08021cac21b922b07a90df634a801b219622ac1be8c8114ba11021bec0010e560c346068d651f6e00c43d191090eb9066ea3a819b16220df260ed29b16350df646390cb0d2a52041be8a631a0a51f20cdc8c721961a5418695df0b7a0ae40cd948114c63c4ca3e419b8e5627dc29a8f9919ba066a220c8ab0d2a0004436830d0e5630346408440981b39047db4127824e30ba5fcc0df01ce34d25e0d0610b7a3a2a5d4cbab13e62e9a1eac8c721961a548d683d4947f23fc2ed86291d3d0f567bd83d493e71a8434b8033011a0482454c30d0b7a27cc6fb489d913a2fd220dc425069e22a45d490d91fa60ae420d8a3f1c612ea61a790bb18f522a62de8673278606448c08bf91991057e6f385bb0c3a3d549e88d7d1152436420a8fd30d0a19cc15c815f06ae03c419183f108ea05b20afc61d0b7612fc270872f171e48d492e8fe302be144a454c61d11524f545fa4b8f89d6321a454c3c3115235f45c7804b094631ec5e08ba90e5e2ff6078832302dd2f069e184991aa12ea6342925d175248d40b784bf06452ea607884e11c552e3e9e88d7d00f9128e07d84a2915319cc45490e51ebd2a6679284e90d9a1e12545c42503d6230a4e3c4cd074a3d2249fc8950bcd0ebeac683ae921717042f3427184e2486c41a87de8f5330646088af518291a7e27385970a3107a60f081e902e118de0098a0483cb012c29f83b304ca079403a84c90a3615442f1456f8256414229fc04b015612fcac6914683cb0a9416e82a6824b3094090c28b0242309c475863703ca2f049e88971168a006c5fe8c0d0d2a04949518d5119b20d544238bd7197612a45c741258516048461388eb12e24f4431b926d1b3e22fc09281bf0a7d07966cf8e6f03ca1a7a090d26d18460a2c0908c1f0fd22d1400d8c0d0d2a1ea45fe856f178236047cd88ad154218f43d78b8f1a2a30822b7c28b0f522ff45a28c0d0ade2c6c4989639171d15be145801b11ee49b461186371752048460f83c30add1ea6521828a8adf3bec4208c21108e11145eb41ed806a23dc0f6809508b2078494f41eda93206846408b14806b23dc6cf8d731bca00d40f68efa851715bc60e828b10de3582181c827138d0a2e2b78c1d121e2f04145923f18450a2e1458b1b006618dc428836e85170a2c1fd86371752048460f8a8b178208cc49f8c270ade307448784110f52308c7c687e914ea0eec1da8b8f17ae0ea4224830324a91ea62b78d2718391bc61198339076a0dc454c8d830fea193a145ca8b178215bc60e86371752048460f8f6120fa2f5c3d487e7051610c43788d56851741f47b0856f183a242c3d48fcb041e1d64400863704da121418b88770516342c61047a995163d8431b8121212237843d4844b0576380a6f0c56f183a3d8448591c1105e11341058c21090a0c5c14547a9824218dc5458f61212215bc60e890b21260c5c1458c210f525032145ca8b178218dc5d4907d17ae0ed419c856f183a3d846f08121183e08cc38c82570516269452c916513d6) (ReplayFast.packedGroup 6 0x10c49c28aaf155a3e8c66d8bc915ea0c947a981551f4d0c9601980a9049210c49c2807b0892098e2e680a90492418423880b3163601f439387bd25c90926124803300f602cc239844921ed09263d7872b00f6173401980a9016611cc124826b1142015469983991e660484085914d007e138c3c4881d007a305428087e9182109260198fe7183902ce03d80b304c63644a0e87b108de0922131c5cd016902ce2e680b500f602cc3de8eda816702a4000809f11563e9c4ba906316ca027c4558fa70b9a41842388121000201ec01993851d0a10c46b3810b213a217491240a98b9a02a46a680b48153425c0548a9b1a5e2a847d18d4d00f6027c01985cd20c204845e485a90d3602cc78793348153353403d9097015202ce32e93a88153027c01988ab0b9a22c41fd807b20c204842d4869b00aa3d4c83193c7231228849b489b91ded028605981a7030501ee050809f00f649b4054421f877208cc9b240a98066173483081210d3622ac02a80b51cf63d4c19c80a9028602bc67f83b5043e298c40f82571e1a2bac94e88cb151a1fc43f78409156610f421f8b0116263b0210fcaef1ac502a64558e7b06721a6c2d490631e22039463483d704c61b2c8838a83144234ec39c82cf081234bc524821f1871028684b87af00f600cc2e6800110da02d43958c1d061a06cc27384e30142232c40e878b0a9a0aec13640a18b9a027c01980a900f621b405a8c1d061a00043d78aad0142336c31e80af15ea1e3c60841b38e5648c2054c07b0b9a21b402a407b88be353404f80330b9a06cc18681210d360c941ad80a90f8e01ec39582df12ea2284452844d0142232c40e878909c6140c1ab819300a60fca22fcd4d013e00cc2e681b3061a048434d85a9064a02a43e388ab00f639ec4d9833915a2377c3a88f71186e18f442e87371492123203dcd4d013e00cc2e681b3061a048434d832506b602a43e388ab06662434a4b8fbf103a232c5578aad1f46385403d41b3864a027c01985cd16364814556845f0e0a1a6c0d990610e5636ba382c6250f8613de3128033161a559222fc09f064a00cc78e8aa11f4617349028aad149228bc1ad87c70002426c7ba96250e0a2f52192c0a90b9a00cc04f8975064a4184186872b163636bc000811709ee169c22f8b87214a2e4c1a088a98e6e2ab227bcc1517aa3044855909a88bf117c5ef8ebf17b5117e97d909a864b25d405487c7013e00cc2e681210d36045c69c80a1119e10c422f832507ce2e145df8f971789117e019869b1636429484d8bdf17b63e5c5ea432598ee103c1a79216814317345578aad1c2a336c05091188153045c4c587c7013e00cc2e682230c4a000422f906108e202a439392e5064a4014ab240a98b9a418401984f70e4e02a222fc5cd0e4a0df41f380a906490df67128d3d09964fa2192cb85177e2ee46e68a2f24d102a639880a9170e2f540aa8dcd1b123a12054c731015203940738b8d02aa3734742903b05fa29244128b1f0dd102a60548b8d0b4e1d4474740a9867232ec1db80a915be2a0c5258aaf035a101c10fc2fd191d027e2e6926d185e0c943dd845f178622a44c58b91199e0df45ec8339076e088c10f905f1c960004472809f1b4649a21bec32524da1734454805513160df4617491b811a2cf2454ca550649117e19287bb1b020c944c587bb24da30bc2e680b5047e38949f4902b043d0df6432821e864b49b42e688ab064a1f1c3d789d506fa117c5ec834d11ee016469680c288bf0df42e683250f5e418409085a9185630b438c926d1156275447b8f9b006a37d46968e4b1636000465f437d8b9a0c943d79061024216a46158c2d0e3249b445589d50f8e2eac3ca8c2f0fd22f0c1be938917b10c9693688ab064a36044ea437da4da30bc3f48bc308be22a455088b308020df2454c6251786390c70c8d6d1755117e2d4926d185e303c1d08d452c722e421d0c7190fd228845138fa3130a33145508dc106c622ca192d26d185e30ac3f48b0d1c9618f45c88325178658f46a2437d85162c6a192d26d185e30ac3f485cd161a1894725863d06fa2f641a688a1115a2a847d1832501ae3e9458a846f28390df65c88001260a49a20eccd9303b10a2e77d88f708be0ea46d385852159087e10f8a551869087e5c88c2d0b9a41840908851118e45dc02a8223043e392c0008beb253a2f0c1fd8e24843f17bc7258fe882731a6c55f909a813f28844e2912c80cf2b74018d26d06fa30240338c3d0062314c625809f0c4a04e46198b0d188a41841d084fb11521e5c1458aaf176a02d480d8e43043e3c7a454cd4d013d1d5638c8d6e8273490404fc13906fa027c186803120ee02d4a65413986fa027c18690610062314c60c95031866520c1cc8be31a662e6c09c81150ea90e661868df31a2d027e0188c5318320df4a818c4b1812019c61e828b013e0e643e3907718664414622847317c6217463a926909a62e6c809863d0f1e232a42eca2f1c2a34ec5578e970ba612d464143998062314c04f8c4b06fa302403380b5179a0e645cd80e511523e2442e48a986fa00c405a8bcd18120e645cd80e51832312c629809f1c02134c3d7901306fa00c4629809f00ce217642e88ca8f1f2abc5718ab287330e640188c4b00ce314c1458c19187a34cc9998c4487330df401880b50516314c60c8c4b1812))) (q (q (ReplayFast.packedGroup 6 0x1c946eb91510ad61fec40185c1270618c428f82e9122618f20b3c7a50e4a375c3fd85c1099a52143e681668c7b449c49e81bf09050ba63d287251bae1fec2e093830c620ba42a68cad10822ba49bb816723ca241214bc54d0b821c9407b889a82cf15343d284cd1c8e138c0b382970f1915ce33a90cb189e22b45508a9b1da234bc4678b048ad70704951893c8a9b1e9439285c10a9a077c44d41678b82147c26687a50e4a375c0b394850ae6341a2a6c7a52165118e2e085e30bce1324893807485f717047d4427b866620bc80f875314be30a212fc7191bd60bec12f40dd8e562a7200ac0150c6203747cd8be481bb03745f193d50029037613d80150a9a2f744558f1301b909ee00a827b0c62088a13dc0150a9a09ec231804d1b3e1eec31884cd19ca15d48d28d090aa24a9200ac56b08c62f4c00d8be3120600522b5c54d17ba2f6c5e9801b17c64c345ef806717b209ec8308bd70ad62f548828be50e3216a46ff936f177258945e88d4b264515ae3128bd3003635245f1455f86020fd22a6cb1117a6006c8d88be28a070cfc08780d9243d118e9ec8bd3003635745f1427b9a6609ec231890d169a18d46a48b071cf5118e4ae827b9a5a2f4c00d827a85a7292c5508aaf035a1b9445688b105a6150c5a744618c66271a1efc46308c20ecc41e87fd19a615f43f083df117d129e3118211094d1406108840f0892120c48882d489431304640448d90923342239c3391bb1117e3db84cd0c56168422d851b047a013222dc62b27323b121d3c53f032a0eca1d0c59f0b3246fc8bd43978666296a1a2c47f10f6120a14ac72d01de2c52131c6ab0a8d0866706829a83b312943f24107820e0c8a0e6c9ef1e222e7a00dcdb3003505ae1f9829507ed04862248a6d075a0eac20990d508b609ba071c7272415027e38c816a80f7157c2b58ff08037073403d8f9b0c7a01ec6c088f7013e0234090801b03b2086400080e3068a2c6c6ad87bb04c60e841cb8b951f2e30da1d0cbdb1f2e2e1a1cbc341267e2e4c5d68f0b14450d1658d808d024216a46208c1517be02bc5cb866d1b021c643dd8c3881c7038c01a807a84c72f546098adf1822361c0b5421980f61f046c040e381c607365a2807a82d716a457a87e90f2e107c5508aa326722d4410c8ecd1ea20bb41a284b5096e004c48c8861142e2c2c34e8521206d038e0ec801b00f6023409085a9013e22ac00080e3028605ac1d08851074e07345dc8bc7159e588c5e28af50fd24cfc3cb8aa115462a6c81b8e1514520bb41cb85670d4625320e6c5a904c62a8454d8aa51f4638544dc8a4f1bb6174c74b8ca7005a191432386e912aa0f9c0e689872c02028419e8db687cf2bf46538b690491098e57a8aeb04c50e9e5ea8bbf0f52361c5be43a181c602bc719807a85e30ed417842638b52098c69d8cdb13ca2dbc2e88e4f1fda191424790550975098e2d48a2f1492098c2e98fa3064b2a840d68e4f15b1098e5248a2f01ce2b64203826282d7038c0ec807b12ea246a071c01b03b2000403d808d024216a4192816b17722f1c5678bbf24d204545178a371a7627947c885d30ba2191406d848f0a7a038c3989297173e0ee412b8b7706860e7a071c07b011a048400085a9064a006c0b58bb9177e49a451789e50c8a173469d85d10a7a174c07180db19b6296456781d9178e588c5e289eb0cda2bd41a183e7000e045c2b28b9e82d70c9400d81d9000201ec04681210b52027c0729189144228ac6798da3137225dc6aa816b0c8e23dc1d08f11170248dc58d8efb1bca207490981c9074e49a47008c6d24322e8426b89ed12362f6c3cc9300874f2f541d383fb233249244188300874301ec0468121064a027c8c48a211b46006c94b83a1144630421d0c07b011a048419291891442368c00085cd003623dc2d481d902d61c641d083d707ce3ef41998d5f1df6113c8069212864b006c0ec800100f6023409085a90b9a2e1c5ca8b8506720c9422f8b930e321f1c4c38aa115ea0f9c47983331c6e357c869900d02c1117e192929700f50c965c28ac7171a07645ca801b170e000403d808d024216a4192809e8733023409085a9170e2e545638b85064b2e0c78882f112362e4a178c33914ce1c648da823313d6260c44989850f3e13644d28a2f14ca33146aa8a21096e1a8c79394b305e1076603d87af03b2006e03d801b0f5e360200dc01b00f50a4696585d0803723dc6ad801a84c716a44588aa115362a947d189b9149e17443228cd70a82123c886424995fa3684717934080f749b403d40b39a5e26e446780b31195033e34d8d2f1372233c17e931b0c8e075464f40b385fa191432381d50ad6327a054c17526d101ee03d809f0b9a02a400080b3049241840908471064a0e640678aad04c6336c4f2835311620a4432340cf813e01ec05480010166092419283990b9a41842388033119603cc393881d23da117c4588f1d07f62c6c70183531bee369c15c80cf0942328a22fc5cd20c22a847d18bc9103e262c99a43998b9a4184238812100660e344558f531f4e0e6446582fd08be2a8454d8fa31c2a36c45e49189239232f40a0445f903a22b44588f1d0fce0fec58d8e0306a6369c1d482bb07e609bc4ba806a873317348308033155e2ab47d18cdb17922bd40aa4325806602a412485cd20c202cc000809f1156) (ReplayFast.packedGroup 6 0xd3c0808635050a0fa41fc82b905761f6403a84c30db22d342c1930f12ba21c43c1884e87f31cbc1fa87e319da127c2f143e187c232221f4c74f15920ea645c8fd305720fd2078c63101e603440788462838b034407985bb038a0ea40c68462875316ec30d80f0838b0ea42dd80d101e60fa403a85df07f20714231c3571dde27da0e2c3e900ea423c261852b03890fe6062908f0e5e14ac69443eb912e0d5c24f8d3687d303cc2dd861b075210441f1c2b907e20fd444b83571a6e322425287f8875316ec06887cb0f9a35c44fb84bf038b138436c40f1897e41b206ac55915e103461d480d507c60d5c1a7889701e60f8415c85c101e218c49ea81c509862dd463180d100ea24342f381bf113e21dc23f41c58bc641c42ac89ec81a34f542618b7518c601d448680d110ee227a078d3d50c5a4e6466a890f050a178c2f3810116ea318c43b80d081ab0ea415c80d50c62118a06ac0f307d20fcc1fd8d710e561c5c2e08df7211e0ea41f082b9038a3f4c9cc807507d603c406a85df02160ac4474803300620004059812501e6005463b83f910a2045c2c98acf177e369467b87868b270ce429d8c1318221bc45d3453b8b5e52542fe43f993aa3e9c7a983390b2503c61d480f305723f4c01883e907e60fec6b8872b0b8237dc84780b301e200521f5c0f307520ae47e9803107d20fcc0e2807507f635c439585c11bee423c0598015012e0fac078c0d7011e03c477d8f131ea6418c19c894a87d7170429d80d487d30ea42e0908f05720634062807507d2155409d43e99ae2423c09fc0c5027d0f8615d82b90ca6577c9d983b30afa477474d83ef14810ea607983a907c2225c708835687c3423c0cc83f8875303cc1d483e1211e03141fc43e187c20ea407985c1112e0d3c1ab87e5093e178c31a810122864ada1f0c3a901e636e41f4807507c20b9c63d83f107ea1a3c1a7828522850f869e68e0287530ea41f083e98ab2152c3f043e181e60ea46dc85c127aa4f3434783f11c0618b41ab8fcb16ea17a21d4c5c11af104fe318893e81e703cc1f58d710e561c5c8478199024a17046fb818d2ada03141f08431016600549ea8203089e0e141d48f1300663d4c09f8fa68753186c7dd85df1c3e1a3a09fc33925a103ce2e087f70752049421880b3002a4f54226844f01e647944fb85dd0e2e1cac237895d114635fc09f862d0dae215a079c44f00664f54018820307520494847872f0a620fa43f287e31f32207441987e701e644c443789d48bbb02cc00a844f00660ea49ea844d040617043fb843106ae47944fb83f70e2e1cac15c87d10fb6177406a810b0a7601d445d813f13b63c4c7a9906309f60ce41db8f2a917718d4142930f041a41ec838453b8b82177c09f863513b214ea2efc61b1d7517760928431224e556c078807510ae15dc2c085df2732177459486d68bbf156c2ef8b2921ea1b5a42bcce91e263d4c8318ddd1f4d1fde1a7908f081e4d4a1d4c5bd0406294429986712766199c9e682b90f860fdc44b960881670ea43fb80b2851723ac3a740b3851602ca29dc5c10c6a4e3a0d2c69b0b5e423455989950c8a191c5278aaf125a00f491b86e90dca0694797853b12f22a52059c0b3117600c2059c0b3075204861a987271ae102ce57d83530166045c48681208167369c57d88571156049401983a909f602cc1a9908f2a6502ce6d388ab00660ea41a9838d078626cc2d7908f01662a6c45883fb2ada4da257dc3a90b823d0a571c5bb1e85215e43783a9861a0a2c45d803100362b8c1a983a91b4e215cac6872f15f604847e1890d01e6030257dcd3310af22ec018801b1b4e0c3457d828b0066215c2388125071a0f0c035936907f602cc54d88b095f70a2c45d80310036425c82f8fc101812be6823807495cf1cbc3e8818d07ed2b8e45d8031003604f2563c5e3225e17aa55fcb1b17e92a767e98462950f461c54a4a798bd63b24267875b2b9929b655b8ca894d713941d945b9802616e252fc541097129363a788b7149929764618a4d950e380a1efc83111da0f7c4704a45867e247251fc431145303dc7ef4a23843a0f4a4f7c8f11e6927b62a587dc938f1054478844f1bca2384658921292ef1de43be871f09b525d6478893d9b363aa45c4490b8aaa3be2482c8f1100634646a88cd909963be2479c8f12895208617c8c9e89ab208426a48e58b1a32aa450c40f069e0e1201cc8fb007107860f08484912b44e46e548939c4246322bcd39908c717042bc846285f717042bc82fa90f724a453c483d86a628ea3e1c31303e616141d9415985760ae40ac83b30a4e14c46e247bd8b363542101c44b04051ec63f78d008f531fcc55b41e3869a46fc23f90ed03c6468a3cbc34d0ea619ec3c7c5c1192a0bea39cc381121515be108862f18fe4fa42a444f39cbe2b545bf43a79aa629120f2c633094615bc1d3804b03ca14fc44a85bf0b762b9c64984f2874f18cc3e283a68adf081c2b747058c6629c2365c119167d18f67fe894c86874c4c1a1839a8ae74c4c130456b84861d8a0d7c1af081515364318d8d16e5147e3df904c85d311dc1c542998f5616844888880852f1c8448e416981da05a20b3c7a50e4a375c26687e71c8e170471d851f270618c4319854d1a7a200c8a8829702ce449c49e82e9086215cc420931f1c2e0a62174c1670f4a)) (q (ReplayFast.packedGroup 6 0x45ff8ad3155e2ab47218ed11c2a336c4e18f69077a489c4a08a951a6621b45008b8b205230143008ea326ba1fa424b888d16f612e410a874a81830054057803320c2049423880c1014e12a456e90cb027a064c6c38d1d1bfe588c4e88ad1172644145ca4193a0c2432c2388033006a2c6c4f88014827b4184238803516362fec5c58a030cd90306057906108e200cc01a8b1b261a349c01890cb0036280c4f840af8c4a352484b8f9f014f00c400d80c080cb01947898631148600cc057909727b204f44378d49160e27540c981a503664bfc6b380a7026e56f49ee8875037d06ce1a693d928b2013431888a3237e11bcb0b84e50aee0e1468690872ab5029e3188d490062298c575881f27b233fc47387952b7a4f7434a88cb155e2ab45588bc11d9a3d440928e6711ca029a0d2c13d03260d349ec86311a923c4c4378b07212e27540198aef188230dc5d781a508624bfc6b381372b7a4f740d987171f0206fe36e809904dd06ce01a8b1b087618c46a480310fd2239c3ca892b036629f46628aa3244e3b9c7b48b71104a2cba0d2cf13212e3104318813d1a9200c44378b07186e1fa40c9834d034a06cc6628aa315e906ce473879527b2516402686310e8e1d1411384af29de0abc2a895bd0a25069661b8c41006200cc38b8f8109f6494c57a4193827a3c4c84b86311a922c1ca2c906300624f642dd8033006a2c6c00a8341086e064c6208c37175e1fa41dc892b2389064e01980351636005421b83411e26425c318813d1a922c1ca2c906300624f640c98cff103e47da0c9c033006a2c6c00a843706823c4c84b813d11ce1e543188d4910de2c1ca2c906327b22ec461c82571982275c7688a69155e37ac27b84d3208104f69ec8f13212e18c49ea82231ea600cc09e803527162c6a09ec03515ae2c6a057cb11148618c478993d504463e9a053c9e519b600d458d8ee71ed225044588b470c8e0f2486d8b5e80cb019458886311e26374c7cd88a31a92243c4ea40658bde1b8c0328f1327b218c46e98b111a923e6c452803100661e540c98125014e02bc09e8cfe814f17bc37186311ba600d458d93d916223e6c053807c832718c46e9803516364f645888f9b00fa3164053413d806227cc01a8b1b0b5e04f440f882515de30dc3f48af512562a6c55689b912f604fe32381cb03020f345999338827b3a148988aaf155a1fa43f887ef1d9a27945758c371f9e399c4f98035163616bc7a0413ba40a2ab4742406593e600d458d801500ca2d340198437119e2ab466d895d121a4c3c82c80310c6a2d3437180351a661f1c4c5949b1d621372032d3d927aa18c4789804d002a17bc58880651f3600c401a8b1b0066418c08a89e3088d04c604681248223320480184e11cb63432071c37f1cf103463068e5b0c2102ce44b8294814f0d3458a8eb9257101e61a081fb022210d40bf839f1da2255a032c6310f7615d201ac07901a200d40328d9f121e48fc02a4079806a019c00d80d10279019601a890f01a200d4033801b00ca24bc6014065806a019c00d80a71b3e00cc0688d2729d100d6068830d024a02cc00a83c300ca00c400d8adb027a2e9409d8035180204c45de8b1906720ed42228c051f6200cc3788409080e193c52c8cdb21b63c7c9138061261100d609d80650062006c0688035006601e440f8d99180900d609d876700ca00c400d80d1027a00d448d407980ca00c400d80d1027a02cc09d8969002a2e9456d830d024a40044658aaf155a3b3466d89e5027e038c3ca87b50efa3a84602888d00f1038e03280310036034409e813b0ece038c1868aaa827f006c80088c70e622b6c092847105a2214402a413b80ca00c400d80d1027a0c340598c0318de04ec3d181b3027e20bc02a413f8f461cac7ac8f17033625443f2413b81a20194018801b180631bc06880650062006c6018c01016604f409d809504da04fc5fd830d174a00540988bbd076a0ce458c872b17fe04941e180331b7e101c3d78d330f1620740d2413f8e560344032803100362ffc1868125168a44e401989f72872207441791310fd2301209dc72b01a20c343d7914d0e560aec04d8ae919b904c603280310036034409e830d069e103c6c583852b5245b419792e9036a067407740659aea034463d890300ca32740df88d110164c348fd40f383364a2c1fa40f1912e2b9a068c5c1038a034440e80f301e204c41ab89f7031a06640c987d7267a0fc409d813f08224e6209fc3fb0066432c09f8685253a00c209fd3c90d1d04ee0788131027e27da098c0f101e6423c39783ef02621f8c24f813b1b7239f209dc0f1211e0fbc39781310fc6127c295851d07c20d3c0ba813b158e04940e280d1103a1a3c14580332196192495388ca827703c484783ef0e5e04c43f1849f069e18b42f48285020104c6078908f07ca0fbc0e280d1103a03cc3f3813b1b72156463d807505c20fa40988953121e07840ce43e981e603c484783ef027636e41a78c7b00621f9c0e280d1103a0fa40804131806200043478f0d02610fa65a6828500660004786413ba11e0d3c07884bf0bd6178c0da912e81e303440798463211e0d3c07887cf07ea4a8c09d84c311b904ee2f585e3038244ba078c0f301a2118c84780f107d20fac09d43a987521d3a1f5c4c307d601d21f4c0f301a2118c1f080f1211e) (q (ReplayFast.packedGroup 6 0x1f2618788948f8f2a447678cbc86431ae4177c53309f5092634b824880bf1aac02f405b85de0c8202bc05b00ad1f0e3cc87c280070cf400140bb912202ea3ddc4ef0f750b5622482d48223186408847a3a3761e8a3b7c5c10edd1b4e44b86d28dc323c468d462d8d7e18b236ec06f1ef1190632086e08d1f190434746918c821b72345c6410d211a26320868a833b19040ce41a18c820682332c6410d1114de3208536824b199409246618cc204920ccc1990249063e0c781248a5f14bc09246718ce2049233ac675024919e633c81248caf195c092418b831604920c8c1910249065e0cb81248ce719cc09245298a52049233bc67702491b3636681248d7b1af409246b98d72049235bc6b7024919be33781248cd719ac09246698cd20492299c53302491b2636481248a4b149409245358a6a0492296c52d024918fe31f81248b87170c09245bd8b7a0492012c8510279001e012800680bf16bc42e405780ae017a268c79909a11f0e0088c0a8007000c64847c18c4e3182129c43d04a51eee397894885d718cc17547b5a3de32ba020c7b300810c769138b7082230c74088427b8f8a09ea365c11b0d951ebe54c913e8a7f18cc29f4077867601da3d1c0090fa916fe2df8e9c8ee316ec3b8478b8e56416a036c62b00d91e0e3dc8ac48edf10ac53c470980e641aa378c02517f115d60b38574875f04141d74005800a339a36fc7c51d851b5e395914c804f009c64640cb8f7e032a04ec7b3013900a60148c668da71c9458a469f80e64d7a336c02916ed114622890c0811b1b4c0464667a37e20f2331c72f171d128e31984a28cbf1eac34f46538e5a50e2325c027133118d62dd92808c63186485c462d8b762fca312d2a320e50a76319829c8a23187c288430791de0c1a30dc8391f7118463958a808bf718ac70445df8f7e58522eec62b1dd111ae3d3846a832b1f140ca45938e5646ca2c1c72b19b9002e2dd800a859f1a1424c4287859e0a1a2bbc807187d15863928c7889ff130462a44c39fde130a26ec12f2272137227dc65f024913de331812489bb09a49f683b1112e041427794390f861852185c6670249076609791391b962fa41878265288a4bbc1858313112e076408244c38f5a09a49e58d770953225c27f44a588c2133431985c120da37ea24fc7292a65125e62681b3103e0a140e683ef0b562cec4de8a0909b615848774471a40e426a000c0011c5911be0008b3088c70004738445d80021c22222c0011cfd10d600089be884f000444e43f9800224ca027c001009d0fbe000890087d700047d543e9800232da1f2c00116390f860008ba287ab000422e43bd800246721dac001295d0e660009514865f0004a51408b8002022a13fc00104fd0c36000922285a30004840429580022eca145c00118610a160008af6844700045f0421f8002312210ac001122507860008c16839b000460341c580022f2a0dfc001173106ce0008c42834b000461d419380021f2209ec00118ad045e932845111e9030617e883e8177191432581d726a902d63f9892b206e292492f40afa19e16bc05d921913222654323408d89ca1dba02ac5af267100e60008055016a20c40468125189e30ec9478039015e305c62185af0e3203043f38f23000224cc99c40c18002015461d80af18861c6404681250072305c2d788f910624a3c47d8fb1126603044c8887d132a019c28e8597218e357c3f09343076503ae28e8991132a1912060c00100aa30ec0578c430e3202340928039182e16bc418928f11f623e44998991132a019c28e8d5f11824fca05ac83107be23b43fe8e071d12109c6a888e10a964e42057c03911f623e441888371f8a4fc40b040a780022f8460b8bf50cda2e6202ac0a700aa20c43fd87270fba0564046844f11f63e546b993e707ba3e2a053c72710621fec3ee808d00aa1edc3fd87270ebe17ec42c406599960aec1d9913919a20192033c001011a049460b85af1ce21912032c5310af60c8c30a40558ff6406201ac7b301d500ce1ab884680631f7c0ac87dc803f0004627401b8c6615d200cc019090d005653387190a7627ac4c8879f023629944ca84b7161227ec32240018066000400a801f1b01000602a803311ee367c0328d810f8e1ebc3e080af006a27e469680310036000409e403580ca00cc46380af10f201546c087c10f5e1f1c47b8d9f006a2c6c05a80a7095203049568067177e2e14b11866c80cf367c4638879255a04f408b8b9100ce2e3208bccbb043e3042060c065174e2ea45c18b9f19762e9205ac38d1a5a0732057cb450065029e01a803100362062033c38d19760e6202aca55006701940198067014e00540578d9900a902be01a8b1b086e1eec91d898b2422417c018801b00022fec5c590291a22248c0928d031779029e3dd8033006a2c6c1ea8d991a56417c83080550062049400d8bfb1806301465e8727155a1b7c9028bbc80cf01940608117016a00d458d8067247601f2033c0af016a00d458d87c1014e22ac033807c816b045c93680b4822f02bc3e381171a56029a057c7af015e21b44b380b4815f46c4018801b0f5e48ec5ff80af17f600cc01a8b1b177a01f4902826901ee2ab46e483aa818301940578035002a03048d88031003630040c990771ed63584a7c419380ca006c56d8bfb006600d458d84370682) (ReplayFast.packedGroup 6 0x4cec0e68633076e2ab4465881d00a20aa4196881b0aa608721dbd33b14b2336c4f5911f115e489c81f85b100c20da450284b90e950d1623181e114c60a2c495888d145e2ab45f8903b12f64b3c4a6839107960a04301421d8aae146a104c0090096084431c900b258e57f40f88209254657bc72842098f661c3c38680530b3657bc40d41f58322071c31f80ed0a6a04920dbd05320a2556c27184fe831737ec1068413068905ce313804b06b211f40b983b3020e070483241298ff6088c0e283b7037e04a410691508253200c10481f5042a007c0e281290fce062c5568cdb240a22bc55f83fb1145062e401820903ea0854145801f043e313411181c5067204a4000903b036e0c9c1d9821d0c4a120c0c5843723062afa0c5c28b119e1a54231869b22a2170c0c58660843b1f9c2188203119e23346dd8abf0d36209c4a18b0b08024c64a6789b722a225fc4d78aa1042e068c4e4919106ed06de1458489090e4a8c17384310406233c217869508c61a6c0db85c30cc107d6401801f0412087c6268223038a0edc0df81290fce000410881f507660c9c1ec8aad0d1a11fc218821c8d1b1f9c0e288030412007c11183b7037e084409481f50766000419383d9155a087c6269183157e10dc10e43d999b648144578abf07f6112c23f421d919a207440f9377036507d611181c5076e06fc1088803003e082410f8c4d067204a43f3800104e6072434683d907f622bc5508a9b1da234bc4029151279a06dc55f8437136e233c72f91731b761a544a681f51a4a042c10e83a287b3454411181c5076e06fc108800102520824626821f1006007c34687e712562ab423e81e107b231cc8468abf0cde22521ecc81f036638343d3881d03c21b1421b8abf07b200ca362c8cf05361a54337818b0d8318fc330468d83920ce43f38431040607cc55f920508024c64a6789b7155a3f1c55088cd1b76397c8b989c9103a250c58581b322a225fc4d786c10346085c0f083770d56464223ec12d06b3189c82842098412203440b42098252434c00082090666203c47d81bc841304a48698223038a0edc0df87e7000208241458d0706b211f466883270f7e3c543ad87d088fb1b143f380010252088c0e283b7037e434c104828b06b2341c425832d064e11f41d9812d03ea1a342ab87d08d1b1a34285484b8fce00040948223038a0edc0df90d304120a2c1ac880510964aac1d9484b840e4de409682e72c5207d23e8c04b0f7e3d9a362c7e7000204a411181c5076e06fc869820905160d6447190d319a21b541938481037a51b446f8edd00963dda1acc01f026222b45528a4f154238547d18223038a0edc0df83390e6200040f085af2672006c12481cc8413084447e84870c4a0c9c1d991d9041104a63f382230ff604a40e283b7037e205c1ac86c50fa1146619682e714b50d6600f821f0516088c0e283b7037e0ce40988099012e1cc4000804b0f7e0b2c0e68359109623621acc5a9009622b45528a4f15463d445508e151f4602640d9835926720c5c124876903c2162427286270a31205e40b842908b904a63fd82230002313409481c5076e06fc40186e30fce007c10a88ad153634bc8a8820d1202233c84d8431157e104c24149018dc61a54231869b0c4e170c2999053038613ea220c1e10d46110247cc04b0f7e165431c9053218640b2094d1510516088c0e283b7037e08443fd821f012e1f9c000806f0252012c31c92c68253000414589f5003e088c0e283b7037e0ce4626855d0c4604a40d9881f25c610f421f88f5227203ec0e685a9115a2a8499c8fa30e421c7c653804e82531e9c278812891ef01d40c886608d831e9c311908322721b0247ac8a50c7e0c82477c6b909f503ee85380fb13b523b62088413214d23ae29684fa88d305c4234870e8aeb10a40ae41e9825a081cafe81e90d9a07d2165c633059615d22e5c6330b951dd631385c302e61dd40928e63229e144a41cc5330fb90c4672b87c506660c441ac88390139239e3e283330132165c8e5835883db07b46f548d18ba617642d484af0262144c8b58c4c88bf117c54848c1832204920b4c04b098205a4065479b8f360a5245fc6690b7a3cb200dc7bf02ce012c00d48bdaaa22c841d648bb83321982455c07300de1a2a396c72d09de44e425648a58cd619bc03a48a38406120a44fc9110d7a311a44ec5990d721c4244ac1970d7a0fcc44c86609077168479f475f876e06fa27ac6451c7a1ba2121c75f0eba1554344806f048505a6106816886530a2c14281e108c63a1a133c7a70e4a20ec13383290f1a221427a875c90fb095c64248778e52131c3ae476f81fa1dba427c679109d10ae0cc8124871f16ec30c84cd055e41b4215838f00e61a3a43ad13918c121c62e18eb490df22440f08463018217f2436c69b05a52176510869b1b1d215e448869b2486232a427c67700e9211e0ce80ee8f471eac3d1483d8d9a1b241d94837917e22f433b8d5090630eec0df481989f654a409248118c6637423fec17f02f705ec68047f989ae12d44b547f781b600a222fc4db04b32824506891904b224a222dc45b053a37ec230445b88be116c4088ee08fb718ac28f47d98b524baa3ebc75d0ec61efc55c47d59c464cf23e8c5950c724daa3e7c5a9240102ce39280b28f9b218c2a188668f97187c1878b5d0765)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc3958abf034a0824386404183c2005400f821f118e11d40008223038a0ce40288041003606941da87e90e5622b41048f0d15362074697870d21362afa020c28b03c2005400f821f038a11d40a18223039a169c3a885d329660dac78088b119fa190a00ac051002a354402088c282bb16a41ec404182ba11d4000804b00823f4c19681ef05ae11e43d98f1483df000423a8041094605740d2801503de081c12387170e324e8414f81b2848f000423a80510bf60a2c02086e1189a19cc34d8223038a0ce40af81e10b5e4b444c389f1086228f455f8ef7075107be7e986331aa2012caf7905103de057c9634041802a091c0208c4c848f354422e4041839a05740d28015000211d402885fb043e088c0e28339048e19e4020862706b207dc165869510e90b2e00080150cf201d4028847500960cb40ae8041001211e43848227034a06cc10f881f004a189c0f485fb05160b2c465891f155e16247218fa31d9a173c46842cb80a2231c6a883ef0596142c8a283b28083000400a867900ea0cb4463815d1aa211d402885fb0096078423185a700820fbc23c85158a16451432b450b912e1cbc0cc83f6859719e403a80990896195c44b93da8083012c3d991230e56180c92e83b300824de2123c28b0d3616a434483d9041a070c0d9850b0012042c0f0805f0059057600a8d51000211d402885fb0516012c10f81c50286088c39885df0f7e0b2c22e8075039a31340d1820d1e1219e40e1869b20a6142c313810b03c200b40aa8e150c86294a00ac07300e200040ae87b3048e11d428a800102ba1ecc00a80710096014c9e1415d8a2a00544788c4d000211d402885fb0516057434a869b08c615462e188ea82bb145400a8475000201440ae87bf11e215440f0868121b20fba340c5a50b4e20440e6455180e20b3c1ac847b118511e690d95e886b3189c02591ab06b10576039807102ba005428a8073000211d4028804b25f211e4461415d8e4e057228ac01511e23134000847500a217ec145821f0446071419c86850cee15442aa81cd0b521a6c28a81b307b206943df8f8e8a2b0a2c34d81cd08ea000402580510f660024781851503c20694269805f15f90056000847500a217ec145804b044625c434285510aaa073400a87b30012448c28a90cd03c2118c26983b31c02081c06b850b03de0ac424189ef082a313455f843711a500564b88685039a19dc2d4855500e2000423a80510bf6087c11181c5067206cc34087bd120a25d40d281e108c646d426c80148f7b2afc000847500a217ec1458223189a1a6c4f883ef0e2e3fea340c415209517ee48485fb0d021ef456048a38a5a457232bc2b91a6e080c32b88dc909714cc10148399b1a176240dc7251e79203e15d88490fbd20361cc801e84532d1c114891c901710dc4db47b190b6232c57688cc8eeb00340c1475f865a104481a475b8e4e084439982030eb61044af7475b8422229427d852d279a07d403a44fbaab20ecc31f86bd09f51cce29986dd11e91c3604d872b0fba14cc29a852d04060ecc362d3cd00651afe41388b48d47216c81d88b511951a3634686eb123e29245238827104a336c6978e4f115a40ec3d8468d9d6640fa321c85b2076232c4128b1e8c071cac42188388aa7154c3ee41b7842218e40db409d813a025c47345fb9212296c462832d1fa1155e3ee88150aa714b403a4519a58e07c40f785fb00ea0bac02995ee83af075c58586b50302190c599898689ff0c4418244f191f205ca094c8cb1d321b92028c475000204a402882a986660aa2172c43d087e2c8a02ac05503c10aa602587c525f20b94154447584461d7c0e243918d7e13c454f421d8236046402742098d5616bc00f821f115a3c3499c90371536207441388250e3614746978b391faa14e44fd410791aa0a2a031c5af233e174c0858dfc80a300040948051041204c411181c50672087c0d2810727a223c463d8063039a10d410684830b5206cc86989750aba07842318014820f0004094805104120a2c0988223038a0ce410f8285034a1f9c00f8f3b15ea2a8454d8aa51c863e8c70a89b9149e087408386330c4e07341a2c1e100ce118c1f3933a843b071419c801f0516087457a8aa5149e07dc1038475267a40ba083c1310096414c828810703c24b1c2d7845903e2261480b87190365041e025821f0fce002408381b31fb218d49608d0721a612bc289860b25550876098843503661c6499c85a90b5e07340f08ea90c690826025821111fa18e428c908915ba39442344051800204a40288add04120ed2028c3450002088c09481a5189a014410f81c50fce31ec031880b0946073410e8679072108761458339050a1f9c2d4869b07b206cc00481e1043a0324729805f13ca124c4f543d98e32207c88e439189460834025821f03ea0e4431385c306b21dd49d2860b0cc10e4655f828b050a078423185a715a60fbc4f88aaf15621ecc70a8f5125f242743518317023221a44318b330b16209c58543458002088c09481a5189a014410f802500120d141c843b7841a19e40fa4391800204a4012800903c20a2c6268223038a0ce40d2821d1a7627ac3998c7b09463a5c0e6434583c2169c0e684a318f508765178aad12f60e4463d909d09460732028c04b038a0ce410f82850fce007c1da87b300121cac0f08463068a) (ReplayFast.packedGroup 6 0x1ecc2f340f1882a297452693c301e2170447d928307e60564193818c91f70d5c2718e7284430614110932a86df0e3435591c905360bf42188c9f1fbe0dba47cc119152523be3c88cb927da39a449f48eb8916013a473c69d02121ba23f5c24b129d1bfe3f584b71f5a1bfa34cc25b20890a5e86d829713d511a634c846891c7255433648df8e4e21042b087df03363bf246cc51d21b9099e77182671c41234e46886610cf201d2050c5a91a7627942e980a113d1234633b88ea918b190c37448bb9b422b7a45cc9ab0cf219dc8b4904a8f93296469d89eb26e61d2a0cac1950f9122d62d494b28ab714a42ad4885832e1af433048118b36132c40845678d5a159c32248759e4e2cca3e6c5c30d6e18323c7c78f0f9a2114187484d89d240e23e6c78f285e39623c7c72b09d2459c3c743918c3e1e5409e84e90e560b161c882c484c31cac65c422184420982376c1cd03c2169c37646bb8f9a1aea408c52d0ab51ef62e18c7088cb13a4232878f861e00da3b7c19100e91d3e35e83b28e7731ec64e83f302ea0634a0a864c831f063c33046bb8d76219a37fc5a921d5154e63d85528ddb45640df46e18c7e22ea363c33d1489022e23181e10ece04c40458b550d2f134c81843ff86762d1c5af89b107fe25022bdc57b0a6d14c629883268d0b348479284e9237650d409b8e730d2254cc026912a8d0314d41934635919e232c218881d14b917ee3a78fd31172191c15c817507ed179e39587ae892b125432245d78a5a0494020c041032e4702080d14302021bfa2e7c7251efd10762e7841d1539173e9e185cb80de2a72252c6850b7a12942f3459d8a6e1f9228fd08d11961a6c60745198dca1a5c34d8c1a89ff14bc477447d81fa11f2253c78f00e909362dd824c894b14b440c4389a11e023c1c444918b76514223ec4c91da90a861c68001084a0a844614475a4b6474c92a41dd83ba4bc2234c69d16150f367928e6b109a3df21d7c6190a3d0ea644883cd0c8d0dae1118abf07f24d3200ac36b10261a140388de7278631ec9e8815f08f6105462681e1065e2afc1d480150446172c22343a984e61cac3b38073011642641d7436b8d0a01cc3b7842501fa2a2c83f4327897e3cda192c7250f4a35ea182c1bf044611d499b81c485d7386c30642cb8e4e4c0a153c66b114a4fa4198880115e61222151c7c505450a9644b872f26a50a860488295077206fc81293e4848f00c463b4051881e180c04d82030766065c782404182e60662012c81d043e207c38681b2800301041238463051600040128333038a014423a809d0f8a0c4472b8f1509fe221490d954d120e162400f82710e4e41749d795ef1c0607dc55f86ed240a2922123c02500a249bc00041738a6a1cbc3ee40ab887a20ac12e8a8880cb1fd411a874680c7096c4ad40418002009419981c500a211d4111846d013a1f141888e57060a07b41458f15110a486caa688fb120e239c2ce8c4d003e01049d791390fc2380c55f93590a6a48141918aad1e8a38e2020c7c50bbe129403a820d02e5009611181c5050a014423a8001043e012c00a801f008231340988025039a16a4055828b00c600240d9809f034a1efc0f682472c022afc393933d0fbe01943ee42478e2e4cf43ef87dd00ca486c15282a7064e38820f6c20708f9018e00a800108ea0104626802501560a2c098801f039a087c0e282850286078423181b724e60dac4588f0119b607dc5178062836f288469d8fa31b46292419240ab8262012c108863911fa414c0558469258e070c34586c70b364daa055c6390422414c05584a6804b01046268475000218cc28f8025042223f41758635064e49e2012c041189a04c400a801f08ea0004025821f0446071419c828500a206943f48af515422a8c54d8e431d9a3d444dc81b70bde002431a81b3004a0c9c20f871925822184113822d2672124415085b7049607b20dbc131003e015403387190a3a0d540d941878c66128c00487b30096084428c900a8157070c1ac404180821a5400a801f043e231c0e2828508ea088c0008273015606941da87e9001222b40f0846315361aac35886b3042218e48058d2f20a6042ca38885b01ae2c2c4a68d25030e073433485bd0cc1061e1ca88ad15423b444e48fa315360ce42d393390bae2ccc8be873b128e4d741bb81a9030d02ae020801500a211d411180010f7e1c9c6eb81cd015600240db846281571c9c3df8dd70bbe1cc400f821f118e012c0e282850366207ca6b8abf048e233421882cb05160854231869b0c4e0b5c10680cb00ea02ac1b4c52d2b050b5e241841306b10b2e39387bf1bae177c02582110c72268c3ad8075197a23e40b981e0848f0ce45578aad1d9a336c727903f1fda22c454a894106d6281c50081ef0be2223459b825b0efd010600a801f043e231c11181c506720a1423a8001008217bc0048627076a06cc398851f103e07344658aaf155a3b3466d92051c9e40fc7f68a95128226b45038a0107d60dac1b481ef111a16ac59b825b12b61dfc15a808509b507be7d189872c32175a020c475008218e4000804b04224b1c00a801f043e231c0e28051044607bc3f481a5036e147c39381b31f42073440f94d711962afc55687d90eb507be02081e1002a007c10f8223038a0ce40288475000222b47868a9b103a207c69781b32136)) (q (ReplayFast.packedGroup 6 0xa3c28a8abf15a610dc4f88aaf155a1c7438d8b331da2270c48e899d265625f411082f307a50a3e2698285043e090c3cf898713e212bc51e8aaf157e1b6420a8a9684872da45998645254e1a8a050c101039a118c14581e1043e28bc70a8aaf15a62afc050851483d71aac29d410182ba04020afc33901ca34ec6c183750e8217620aec3330f8a241c4b98d1282a7082c2298486829f0ce41eb412d84061212080c101084a3894080812d126623ea096c1a50202109422e8add0516313410f85ef04e6073409681b3027a02240a785c30a2a054c1a694bd2c42114497488d282a7313455f81a503661c6440f81cd050a088c1fc8c7301562abc5568ab11d9a261c9438f51152240442d580132b2e125a0a7c81f0d3605744658ca525b104b60e68101084a117456e828b189a00ec3958223011207ac1c98a0b037e1a6c2d4881d2272092c4658f4f155e2afc7d18ed10272174c091c14f2655040656e8975008b048c02287270202326c1974101808a1c9c4018123052a17bc626828b038a087c142800104460ce408081cd065e15d486c869b0b52090c3ca85370366207c12b88cb1ade2a345578aad0e3e10fc7688ecd13ca4bdc3be89e90ada159c05c82588203048c197804502be200c20a90d91fa61a1c15c810100150116091828b008a04b40e68c4d038a0cbc20a83530cba065c48781bf14424622096c0450246057c0c6832e808b07140918295034a08cc2378c4d043e0004111832f0672054c0e680450366095c38c89a922ca2992022cc4d02460cbc0a981cd0002071414a81a504660a2c4a8869b0b520c1431384e9008a0a7c09688a6808b13a4395846f109a092c0cd87e50a3a453c73186450a2628f402289a7051d054e11181a5052a071410f85bb02be186447e81b3103e1342091cc4d0516071410f82cf064600ec0d9881f024623440e68c4d037e08f442e918882470c8c46881c506460a2c62682cf039a00ec0d981a50852065c55f833b027a087c40f85ef050a06fc07285cb0b5a16ac22f8a571442291c53d89c512da20e409180e5213e3c842ec8ee5045a1a943a1804f1cbe0bb455841238b86087c01d81b3168216b40728197157e0cec38c838d04e617bc1428b6b0de6008c3f38965166e08b43a48f4d095e0fec77288c30246213c0a9832d03ee11fc6f191bf107a1394331942688bf34bc679931b19d6117a2e5c71907ad10a638c821f103e1a6c2d4815d2236215c55f8175151d0c8e16781cd189a0a2c0e2821f0002088c2e581b3103e1bbc4018727064615d455f9173155e3e8c4e487090852177c4274709839a254c0df43238d36232c55787bf1f461d748c484c1037e0c8c0b446ef843e31340d9881f06720a2c14281a5027a1c640ae8515157e10dc8b98a8d155e2ac412d8e431392261c7a88b41222a2cdc543415d8d3605722e5c2cf083b071400481cd189a0a2c0df84ab0d364624510952707250b3e626828b038a087c1428de7129e16ec0af81a50b96000411183390bce06cc09e881f0e3218641678673116e3f4c34d82bf11960f645578aad156216d476689c322963d448088227230e1c241ff82b9157d0b3e1678d510c32069410f82af118612bc20e87e725822afc52b8d2f22e51b364f7925911e2210439590788d134a24a23926524aa1bba158c8f108aa3ca447085851f5e41a499e89710562079c31283ad221e120c80787e30a96354206ec8f10f6603720f1c34d125e078a23dc4250a9110a641b88c3085211ec1ac44ab8e5612ac3d984e90d9a1e1233bc4b10dca1ba4404805d163d15d64018901109e19dc4ab44df8ce6253c7848d51099e14b426f45378e4e200c3d28b2d1e06473c42184cb09822ae429b87e2885b109440187271e124574216854b0d1108f639387bf239e08f42ba495ba37e22f24a9c0e512a6331a250c84f1f3a09042508a1e92af1c9c32b85330db9254e1138e7722e9254648086790e5915d642785751e11253e39388031969252e3d981e492933f4c9e140efab5203bc122872f00e61f8c3448534925f24bc4a3d1bf147524fe21280ff0ce64f0a499c0cd01c652f20f1c34d125e46fc0f19551280124be39595a9204a4512469c83d11a5234609788d103da499453548d18c4e44e462e44a5894a35449e1419788922a3c1a993db25060aec0ac81970322066431f83b318f601d439787dd0b0a234248dc6950d36170c30645cb8b76172c30c91bf153a139403785bf2a69244e2de8673097e14d440c85ea8b971864ad885cb0b7d0636547914306a62a3c224841527b617047e993c30bd612fc0c6472d98f61cac86c86030cee195c03a43b7882a0eda2a9c5c3107a154a068c5c30e56226c640937b0a6a13bc396850901a1028681d86a3072a0282487c5a91469243620a834f120219e433b80750572485c8b648458ce624022a0c23322fe15047f24341a2e64cac1e78341086e288a0f5c1eb0956211441e44ab8b862edc16f84ab26c6242629a830a8aa70bbc3308197076507ae212872b03d62a2c0b98679190254f42a947bb8b8614d43dd84ac920712ac18545158a2a240631f89008a2b105433c867718f601d415c85149203105446193c3118214d429987d306ae080c94148fd8e564b5c44d84ef01a11a062de8680854b109415285c1278603fc85789fc91f70b3c08887528bcf) (ReplayFast.packedGroup 6 0x313423d81bf002a118c34d893f0ce6093200ac043008a015c4098c4d08362afc01e822321362abc76892f3002a109c21b829507f20ee466183cf1b7a078202bc81301450116021842500ae3c24250804300ae0344052821f189a07341458015052a00f411182850b521a6c02283f9026a2afc3ca87a5086e27c484d81b30e421c7c5578aad15662ad412b881f1da2385476689e5149e33049ae877d0556191c05c81d30ace013c12c897705fe0ab456c40d1884a3cc40514057839a0a2c00a8295007a088c1428043084a0694052821f08de1174626805707f22afc06e80ef02ba06cc075846301a103ae2e180ea82bb207c3aa40d1807a010c0e680a5084a117402b8abf050a088c00a82950516069410f846f189a0374077842721362abc5598fa31c2a293c06881430c76213c2e986e9057e035c0d58e3115b2226407581e081a30a5411181bf01a2371c0f040ef884a029422e8c4d002a11bc10f82950446169444685a703c203ac0d9881f248a45ca075c8b9002a1cac068863b113622dc640937b0f7605cc284850d03d20a7a06ec5a90d3627c484d8aad156227947a882ab0c8e06040bf8b3316b61afc379886306362cba02bc043002a0d3c02288b91202243445b86791b1603bc718404580860d3c052842508ba31340e6828b0b52243c5108ccd1141010e02193d100860a2c00a8c4d00ae0294401872709be011434d81e10b5e05741974057989a010c2e681c5007a088c19c8015052a0694052821f08de011419781e108c6211406e85af03661cac02b815d0fce118c0f0828b050a03aa0aec845082a230c31a8fd3155a236469b40eb8e361c7407586a313fe2ccc47c8a2f1c2a2964525854081d72abc5598e431c2a293c47c86370a81015e20a83392712261c3f38aaf0c69010e0218057120a10541ef845c80af010c39881cd038a00f4111833905160a1400a8c4d014a011410f81e108c6015c5088cbd0a6e06ca021c1cd038a0a2c00a8295007a088c14281a5008604c447885a90d9a24f40d981e108c60bc2021c1a5039a07141458015052a00f41118285189a0294022821f08de0784231832f0b4e33d40df80eb076e31ec39680250366095c9c989a9008610f421f8a6509b2319458540eb8b4e0ce402f80c920620a3c12180ea82031c743a3403d814a00f2078cf39147903360f085af0ba6073201ec0f10146313401e80cd048252f406b834d084a0a2c78492f3109e073421685a9121e44d2078c03d002a03c447888f308ba47a46a840f1838a00f400a804500ae0cbc626846303c200f439388030e620a2c142841508922a3c1a993db118600c40ba8fd3103a215c0e68a110a3d015e00a8575065d00f600a8295034a00f405181c504663ca4478845511c216144638015052a41a49e88ea5127a4c4443c81cd138e06fc55f83bb0676350201ecc4d007a0d3400a80cd297a10940d2846f043e078c0d9881f00ae0784499862101864eb202bc71901ae10941458015052a1a844658aaf1f46385476694c11cce3f3ca728057237a24fc0df80051525015e74781cc807b00f402281e0807b069400a832f032e16bc6268a8f02ea0d4c20a81c50516087c01e81b300ae0734487805f1c0a291c4f28cd701432ab41b7405788920d4c9ed818d0c662a7201ec1970b5e1a845478175103e215c1ec401582ba005401e8c4d11e6205c22e8d51082a152c485403d807a073400a810103c227d4401828b08c6015c0d988651036088c050909d24d2042c0b481be80af00544fa810108c60a2c3938803007a07340f080570446028484e9269021606fc3df81690eb9015e00a89f5020200f4231828b039a1cc40f0821f150a071411e8155197900f64a78015820200f400a8c4d11e20ac422a83070d12195200ac0f1043e00540d9881f007a04f40d28285020209cc6be828b08c60a844658aaf1562390c7668f512602092c15287e718f60bb40d1871900ae15343a242a5908a244c08286731bce3f3446142a1820203c46be828b034a005409e821f0366207c01e871903c216bc65e87c7155a2ac426c84d713ca3d448c389eb020207842d78d7d08c60cdc15081c5084a588485d894885430cdc142833b0d8e2afc5098415089217ec39d88c281e304040f081cd0b4e087c00a81b3103e069438c813d050a2b741458463220a3db428a84d7157e446c46583d9038a2abc5588ab306920d1c0448e431f463b347a88a4f123a06fc875930100ae3c844a040a3884a117201ec223034a00540d98719027a04040f08285043e00f4626813115ba4f444e385af08c6073455f83f90dfe267c3fc80a7088a27ac29d84d90112295c5108a65023604640e28b41116a2de201ec101034a005411181b303c2087c40f80a31afa118c01e80890c66128c0e2833901ba19cc42284a481bb16bc1ec403d820235f4231822303c206fc08a803d0ce621141528abf12460712051c8c7002a06cc0d2810103c2087c0e685a715ba0a2c23191050a2a0fba00ac2610f66088c56e828b01ba313416780f1009600543198d09097e028c16f40f1851604040f081bf022a03c433988450542111c55f40f18202078401e8d11103a10c421b80f1157d0b3e56e80dd189a1ecc111810108c60a2c3b381a503c20a140e685a70142427493485f9023206fc269808900961b440e280010672))) (q (q (ReplayFast.packedGroup 6 0xbf44c78c9e81df011c0008c4d01de0732096c65d037d011e00980470399017632e811f157d011e01c8015025a06cc00f828b038a06941428851189a011c14a87c506660174111814f037e0c44154804b1cae3c5423c954d044e4ebc36d8e03157d053e00a801f067208f462681a50e320a2c14280e5029e2a0c2d685ab080e06f40af89d314922ab47ed84b116960e6c21e804f165634fc55d41bd802a007c19c8a83080e100411e8c4d034a1c6414295e1015607a454a822d1576096c4d682251395017600a8851050a007c0d281c5051604b40d98c4d008e0a5438c805d008206f40df88d103c2169c99d873d0f3d06f600a801f0286039454183fb08022afc224818d874e4da2020c01506661f1400f81c5034a224419d833d067e2afc0208c690ba252cc0df802900960afc97c4041871a28847d180cf154222c402088ac80bb00544288285003e069414581b3189a011c14a8719031a1b7c0df80e500ba2a0c1eb84010b4a04d655f8f7f08921cbcad8405d802a1c6400f889106760cf419f8135157e29245328aad089212c4772817911d656c2023c7191f6a08cc3cc95e100ba08f48b28941156e26945248a65155a24ec4de8a1b03a212c41498b9d161607ec023405d91220cf419f805d005228b2096c039038a04b414a816f044602740df8bcf0347118c65d81e0813b05bc154809c825b005400f81a5046604b41118339047a36fc2038bcf002a0ce4626801f05160a1423181e10b4e33d43a8873721d6292455682e5119d04b662680ef834a2f3c077812d03c105be2548cb882bb1f9c417870c82b70cec19c8abf0cba088a0abc911089249bc3038333075618940a98a311db9019601c8c4c802700e400981b3039a07140d28c4d02ae00040ad80650b4e16a40f080eb8c3e1f3407584e12a65019600a80010e3207340e2801f130a295c0b7806502b905be00a8719130a271400f8799052a05bc88b874106ee0fec2008911066612040cac449157d05be06b80e5037e18e4025865b032a05bc26981e10216119a0aec1cd0e32261451090eb14ae27ac53289a500020e340e288510ba61c6414280e701ca037c1b68ab70e9224e44de89df0052011c1df94c104a20c7c146415b83660734448836106ba05740ad41978c0e227c8e0415d802a06cc3cc8295003e422c7c28e5c82b700541ae836106be0cfc19e88910e32073400f8d4702b600a43fa925116d5056e00a889106c2068c00f4157802a06940e2801f02b6055c3fa8407046a39341b8415782b6004c0d281cd02ba06cc3cc82950e3207340e28157032e16a435b891124de567440088a4832f005400f926f0fce4ce20abc015003e08f462681b30e320a140f083bd0b4e1bec55789eb130a25bc5178a65144247248758ab700462c2c41582fd119a1a5417c959f0efe06fc2fb815682b7005400981b3034a07340ae8799052a1e542d08719038a007c0ad87f5080e08d488f8aa11c8627243a58379095e03940df86392039056e0e28013036606940e6815d0f320054142801f034a07340ad805d867a224402e903f01ce065c0e7415b834a06cc38c81cd002a0cf419f80290672088c19d8abf11220a54488926f066611243f39255037a121c3e481bf0a7207dc4b780e50046056a0aecc4d036607140d2818d02ba078a0f4c5ad166e00a454a85d91a8656820f1c015038a007c0f18015003e07140f4823d8812039c54141e9802a244430f85ef0b421c6400f828503d216a42d685ab0d6e567c38981bf03ee57840728ab7128224e4504891d1d8e25bc532815b0f8601220f4c0150e32007c14289eb130a25bc5328aad14ae27145f681792b422adc49c8b0b204211b40df80e51db2056c1198048832f10240cb85d282bb00540e281a5003e05740f1c7f503a7101c11a8a7482bb06940d98719038a05740c641cf9be22d9a0aec015067e0cf4448801f08da06fc072815d0052068e736903e82bb05742ea419794563e8c6aa8aa106f21d0c459418d802a07842d38c4d03661c6400f82850df604d45178a65155a47240bc8ad5031a0ef44c28aa114ae447c81f95a1152906362d38719050a0ce419e833f167e013c2ff825f096a20fc1198a251b2d05e641592dc82bb322c51387e7198a49bc3a48233052904d652c8d3b19b63b1c4f5911f207e0cfc01483670ba901063f383fb00824da206ec1911f960102064c61f0b42567438a86fd061d02b635b959e8147181c0a991c0802700e405180dd03c231340e681c5034a028c09a817900020a5400a822303c231340e6801f050a005411983390b4218e43d5882f0286244492d959f00ae3fdc102869501920c5c34581a3015a1c7438d8b5b0026248449b8a1712fe011c0ae89a5145e0a240e7903282bb169c69d89e5240a43ac2b48e8e815b169c9fc80ad0f3d04d6077812d80be20bc39580ef1ec642a2077c82f0e5642a427181050c7e32b2075c6b70b86183a06ed1390f450346022829481472f3c05140b98d6e1ef2051c043000206940e281cd037e0784111882f0146181c14a40a5882604b2051c33904663aba02bc911105e1cac3d585a11fee0814691832b00ea229410790e7113a1d3a022c9110666054c2614043905e1cac3d5861b21524d3c8df84e30dae041401f83ac802b2b7400a403d84060ecc1058482802b010c02280570516) (ReplayFast.packedGroup 6 0x10ba096c015189a1c64428828b038a007c2e681a70786085c34d8177125622b48988a49155a2a8454d8aa7105220ac4678e43037a1d1c3a2822d03f204b40d841f9802a007c4568a9b137214f425990370c9216dc0ea804e83630a144a08ab7168e2c2c81d80ce82ef00541458c4d07861c64428801f050a1fcc18f8aa115362a945538ecd1a5e293c5f68179057e04b60968809264904b600a801f081207e40bb903b0362088c070812c857f1a6c69788cf13721fcc3fa80610622285c585903b03aa0afc067431f802a007c3f987f505160f0c6268851050a40fc45883110177249c4bf89410d361c6405d8a4914ca2ab45f681790553233c53688c9161502ee500871914b202ec86d89eb09722f9c5a340bb93ca360c52c80bb06ca0d8c5a492c2842f16ec17880dd04061b2415441a7802a1c640e2801f050a2afc19d9205080229945568bed02f233ac4a68087161625844da8317063e22bc1f48a7515422a6c10b89871a6252a40d380b6863f100419d87f5062240fc54d8a831b7e34c40d3941e862f005400f81c5157e10041428307062222bc1f48a751542036411a8e430f690c463fa87a8860f100419d80e115050bfe1e58976852f49bc9eb829685f316f406e82f110960492179c66912221adc94a42f1856e03749e688dd07e60ae41ab80750a6a19d409242e78c32012c3288bfc85cb0adc06e94d285c30ce438c8941128a2d1c4da822d0d310b3e2f480d725090afe2da85210c910ade33887ff0bad0ac634a830a855b03741f98c97040620f4154c53306150a9641e830a8543244406493d724dd0a5e31586072a764702149c81d0c0d010648891c11102220c2cc804084b3244412c428f922216f43348885252a43e435c86fd07650a3630b85bb1d26470412fc91104bd0a262d785b10b6619a448c92950396361212cc0c9273219ec400833104b22bcc81191c084bf03249eb82598b4249ac0644133ab3e496c23a9399237e200419888d681cf18ac3d585a101ce04049cc82e705c222247f7820b0265094669087eb109907a62e28593061e07a41d9424d98fa34bc21b8d69119d092e2dd862d09d23872121c60310fd089621b932b1b760d0c31e41878026402c0258187224604ac29f83b283ef185c3d685c51c52164ca0d830f03d34d8c30741e39b4634bc2d786ab211a36c48e482fd10f507463d687e7105e4db20e7c033076503be3d6862b0b424314077846482bf2444ae1830e820324443d580e70b42491c9cc40ef9a424d8c7f740a58b32083c05240e78f5618ac92d953b009a3fbc32f8ff700830cac1d940298b42347a009c0150026069401483b5027a087c00a801f039a06cc38c87e9038a2d444568aa11c863e8c6e082b7026249cc0e64029802a069400f8013043e1fa40e681c5050a1d9c07788ad15422a6c7218fa31c2a26e40148001008204c42d49189037e057c14a846f046645fc57f874708c60784653849280830104014c01501de0a2c0e681a5003e004c10f87e9115a2a847d181c5020204c48c481bf154a293c54d89b91c2a0a140738223067200a42378009068900a600a801f04460ce411e81bf0fd20a2c4568aa5149e2a8470a8285037a00a414a800908c62b640f040e7802a07340d2801f0026087c3f488ad15423e8c0e28101026246240df80e702be0a5423781bd0051057e3d989ce8203005462681a5003e004c10f87e901de073414588ad154a293c54d8d2f154227247d181c5050a0404237826104460ce481d885b047a04d400481bf01ca331c2588235165504d60e6828b08c6068c4624101802a31340d2801f0026087c3f480ef039a0a2c4568a9b1a5e2a8c7a88aa11f46390c0e28285037a04041118339207604d2080c015003e06940e28013043e1fa40e688ad154206f4073802904c20a52014c9c91c8608cc080802881df03bc74a80418002004c0af826100020104197415f834a0734009800104c200546268001043e071400f8285052a0cbc2a383bb1b4e1aac0df812f03c103be74a801301de31340e681c5034a087c237815f155a073c55089c913a60a140e880b903c2169c5f8826104460ce40ed885b130e2c2c39a887483a3005423781a5003e087c3f4826104460ce476f8717072208240f041cf802a2bd400f415f802a3dcc00f413590b608f40e7814e81df06940e68013043e03bc4e98a7d155a04d2073c015003e1fa40e2840901ce09d41f48acb052900a6119917f1e4e00a209ac015189a007c3f481c5050a04d4111833903b6216c11e814f02be2a847218fa3037a073e55b87b50b5a43aa0dec407046a45820afd11f1fda2ada0a7cb0b0d7e373c5374135802a007c0e287e9026a053c5508fa31392010455f83e919f2035c07281bf056e0f4474b81e0829f005400f954500822afa09ac5a9115a441c5508e431f4643ac2e884b5056e45843a384070e3a1bc2077c015034a007c0098f73043d01762d48296808f1afc43140418c7e3d0a009c03901de06cc0098c4d008e00041c6828b039a07140d2814f0082234402e40418bde06940d98719189a00040e281bf07760a54199804121fa0f5c2e18135002a16ac2d681bf0e32007c142920500ee29245328aad044e08b477284b105462cec027824b141220ac26d877e829f005438c801f05160a1423181e10b4e2d4c37d9601119e)) (q (ReplayFast.packedGroup 6 0x4e6423b870e8177004c010801f034a1fa410f82f30fe61fd40d9871904b2022e0e2801f050a2afc1cc833b0db62a8454d822d130e34c42da83fe806b096455f40258ac601ec81b40218006069400f80130042087c57a8aa1153638544dc802508de0b4409e83cd00ce14743958841157a00d43f240538a7a123c5078b48804b004c0d281c50006008410f80250366007c3f48af5154206f454d89b91c2a390c14285cd0e56210405d80670a3a2af43f282150a7200d411982751fca102482a403583c210d4420872b02620a2c14a808b1ce61ecc16f80350446138c22c82bd0cfa00cc0df804b00a502ee0d98841003e069410f8af515423b4401582510445009600f828b02622bd45508e431b8208b43f492c10e322a6c4dc82850b9a00940f080670b5e38145a4848f130e02fc31b40258262007c3f48af51542390c5518f5115361c641768dc1258238647668861052a12bc11681bd154a293c6988ed1050a3f648698025081210041b1854d157e4ce440e83790b6e16d45a388e90446013c4a08695021246a2012c131003e0a140118abf0b76007c7ec861906f2088c19c82ce80470cec99c8b47161e26c417a40218072000e62681c5034a007c009802108c6000c011821f063e11bc3f4805b157e2b2c1118339063e2b2c111801f034a087c3f481e108c6313439580bb1c1a1a041ab88cf119610c401240bb803e069410f87e90411009640e872b1fd6170401286810fa60b6c21540b7a23e489c031d03f156d016e00f840108e23f1c51f82228047000c01081e108c631340e2801f002607540d281b300b62afc3cc82950e321e540f08463189a0a2c00f82850b9a0ad43fa87f30e7e018c5578aad156627247688cdb13ca293c81f89270046258c05d8223067227ac1ba85a50b5e02dc28382f081770a1454a8979157e21440f08463051607940fd81bf0106140c0c18e0480c7233c21885c1025a0bc481f84090b5e2a6c05d8dbe80b71e6414a879503c2118c626828b003e0a1419d920505c228bc55682232636233c17e88cb03ca0c743b581bf1542180453389c9000a08b467c4003804207140d2801300c60c7c05e801f043e1fa40fc81e108c6313414582850b9a0afc5508aa315362a9472189c91da238540de8f511a5e293c46782fd11962fc4218881d05ca088c19c86a31faa000c11982750e8e0dd4204888d16662c4c06c844080072fc47ea894d1a4a2b544dd833914c61fa402d857310d20e7c2c681150232000c599891d0b624ce2172c72b043e007c5658353052a3fac13a830107f6120215fc01f15ea087a05ec21f03c2118c626828b038a007c55f832f240a11c45178aad044633ac72f88cb17e209a4585894d103a40e418b80bc80c700840f08463189a0a2c0e281a5003e004c03181d58ece069c55f815d82ba21444568a9b1a5e233c21885c105e216bc0ea415d8ece21440d2801f050a1f9c0ae872b105e16bc3ee851d0c8a28f44f289951c2a2ab455282fd119640fc1888a730ae220b20d3cc4d038a007c238807d02de088a031c1c5003e17340d98719034e018c15ac3c3115a2a6c69788cf0862170417885af267202ee19c80ce80c70f0c38c8063153634bc46784310b820bc42d79367019d018e00f87f30fea0f0c38c8285207e2a544d680bb04460ce405582b5057e2abc556898716f608b403142bfa6363f5456a40bba07e0c443f987f5078621442e681fb017622c20fdc5bd05c904b61e188510b820afc17840218026008418f812d0bce11ba096c1a500420c7c0e2801303f6007c626821f0fd20a541198a750812101c1fd828b025a2afc0fc8285115a2a845518a9b1da23d4469782c3044640ec597881d04a10b0e22483530cba4da41f88d530602121210bc2bb0b0614d44fb41fb8bce0c7a096c01f043e55149028e551542274c55682951c8600ec626801f14c61fa41118ceb1cbe0892010c013034a04b41b78795189a0a2c3cc829505ce06fc3cc82950e321e540e2801f050a00840fd83c3042e1a6c456913112562a84414882b0eda274c55689c9119e10c418382230672076c1cf894d1616043411489af045a25641b882c305690c1e1bc95b10b2e18c20fdc1bf0f320a541998719038a007c1428abf07d20cec902931901b22ab4550931b19d627244c38cf9044e08b41708223054609940fd869b0b6a0bf402741fb8bde17342dc883d091607ea170d20513a6535c3b6932a83f756c4b0b91be810b007c9028aad119e11c421895b1044500863cc829510a2007c142873f060e2afc10b808515422a6c4e48d2f00420afa042c69b003e0a141838abf0fe61fd438c8851207e0c4415482bf155a2acc52781fb0aba02141bc822306720b844c3437986a6369c2288b2083f70a144288a6d2649020e04181fb14da1baa15fc3110d361fcc3fa931b05fa29b415f8b0b148e3a32154ca4b155e4c6c17e82a8860f1fcc3fa9205060e2ab4188931b19d62c9c585882b119904b600981a5025a0dbe5e781b283ab26e453b81d50c8d03ce395936901e61e4c30886532836080c0194015802a22aa104c01504110db600a880c86cf00543474365802a1a2a1b0c0150cc90d1600a8f3a868700541f54337802a23fa196c0151ca10c8e00a85da863f00541da4215802a2ce20fcc0150429007e00a801e836300543494177802a) (q (ReplayFast.packedGroup 6 0x3c4068820b12222afc00f81c508020cec04d845b031e07340f0821b037e496cacf801503e207cc4e08483038605da0c7c20b122216843618f92831b034404d87b7008106163d08ee30ff635ac4494179899613040cc94d282d70ce443e415992ae22920abc9110f720ccc0a980408253481455689d3067610dca6b81db207a1ad2078c0d1013603be48887b70b421fec020883b04161af419888a50e2101063fd804081a3034404d810f01de0734078828b189a0714142801f013603443d0872506661fec09440f181360344078810f9dc62ae48c540f1905e1fec3868267231503be06881670135034604d80d102b201f40e28c4d039a0a2c00f8abf050a1cc40778aaf155a2acc7d18cdb16de293c45688b107f6101c0ab40ef957e1fec393828b003e06cc398931b029e088c19c903b047a03c407781e10652043c74240f18b521a6c46582fd103a1f7428e84f50c8a03c458f40ef8b8603740778413279a155c2968835054903be2e180ef02d5053e98d838d029e16a434d80cf119e0bf45238c9f20421ba2077c0ef065620f20acc0d1189a07340e2809b02b20ccc145801f03660a143dc87310e4e1fec0968223067204a40bc81e108c60ca450888cb021f10c440e810e825321440948aaf155a3e8c007d189001d04a634d88cb025220743ec8a4882f31fec39385c302d60fec9e68dbf0bae089c2aa876482d7170c07786c9107a09c41018835062904b63fd872706660a2c14287b90e6203cc0f084630b4e04b45578ab314223e8c70a8a4f067a0cfc74b89cd11c504b61c683c3025a04a40678a4682b3007c0e2809b0f722afc36d82271bd1055e42887230a86151437285d10d2a16942d480ee829f1c9c3fd812d8892043c06e881d29a6232c296863f0561043e3ef87dd0aae05cc15d85330826073a079c44906f203ccad8913919424f32080c5c31b4e0de407995b1093e4f3429784eb098a12b2079c4490cba0632077c0dd061614d4299835702d503662dd87b90e4e1fec42c8877099e02143c186950d3619d40c740d1a282026a05ec3532519026e01c809a814b0ce43f49545240a202ca6b8471086e2a844e98aad05ee2094a678c5b03ad02763158acb007632e407b88ef157e3f7c0f087170cd20cec21892d0813702f4626802100260344052816f0446027404d81e081a3244407340bd803e07146268017036602f411182e1157e0ce40108013034a1e6414a871924de1f9c00f828f0542015205ec0210026005c0d281b30c561e6414a8795189a071405e8abf06a618ac0ab40bd8b42007c9028aad1222181c937881d1196233434a84310c4a1c2a054c81515f102960528abe813b007c0e2920513a6316c04e81be8137004c077802080d318ac2d090f92a76496c94a820f009a19042c08fcb210e026a01ac0991066424a011c4491de9005e01181e1189a00840e281a5003e004c00b821f063e1fa43958035011602a400f81a5043e1fa405e8295046629d41fd872b050a11241a9936907e205d415c830102b24a440df80690a72085403a8189053d01a63f48a75081216bc0e98ab7152a250406891c716b6043c06c806906e903462d786ab0fd2223c363874714ae29646978da3137229f417e814f092a4d1a05ec01f034a087c3f4872b159602a611183390411022e39585bd0cd222141908217076500d600f81a5038a31340118017043e1fa4531831f157e0cbc19d9545240a061455089d3155a390c72f803504c2088a01ac1db0449005e0f080210026244400b80350d56022c0548abf01ce0296417891106661eb46f78889014a3f2a054c1c5003e10042388fc7044609fc068408b8fce0744080403580ae008200bc021122207840e281a5003e004c0d98719006a022c55f828f0d5616bc00b88ad206e2a8429e94ac802f07840098021034a071448881b3006a022c55f828f0b5e007c0e98719050a02a414a82331c324e2453a8a57081234bc6798da3130a250414d801702f21b1c64f84d7268d02a60f08013004206940e28911036600d40458abf066603cc7e5820f08261222045c01f0e320a1419d920508024c645328aad14ea2a84a72822d0512261a01ac1a503661c6442881e10042071400f80130fce1fd43f980350d5616bc04580f3052a08cc05e899113d6193c6df899504460fec0548646817b0a5411981e10b5e1aac00f828506720cf419f8223089204b405e86c71282102481f8aa1153627248af89b9046e3ab2096c91127320cc42088d0e81e749bc01040bd8916026e488862b252a168487c953b24b6428c10791c1009a1774a6f408b8e32022a01ac01f034a00840e280130cd20be455f803523f20a5201ad08b0041008e00980210c2e16ec62681c5034a007c142809b03a6008c10f831f017200d41e180bb052a08cc53a8ae304460ce41298409115a2a845518a9b1c8627247688f511a5e26e43a3917f06ea076c446814f072a2adc29e91708177004c31686170b761ecc0f44035843e31340e2801f157e0cbcaa2803b1536093411140238136004c01081c505e6069401a85bb003e0a14200802314ea06cc11981f70529008e38c920508024c645328aad14ea2a6c5f68179046a08b469880228137004c01086170b7607140d2801f0fce1fa410f8911017607dc395882f052a47e455f809b00622054187909301e6) (ReplayFast.packedGroup 6 0x1de47728820810300c40078045065e0a54626821f0366207c0fc8003038a02f4111833904ae2a3421881c5003e003c00580d722862a0c1fd83f506021202018c5ef001e0114197821f03661e6c14a8c4d103e000c39881f905160714142801f02b61974111825704a62a34218843f0062073411e8257103e02045578aad1d9a336c7338ea11c9e3fb438f86f102d1020640f931b0102253403183cb019f2a8476689768063003c10f81b30f3618740e2815b001e087c142801f0016133406b83a515060fec204840709022c4c1808ff107ea1f9c018876305ba49ea022cc4d001e087c0d9881f00061cc414581c5003e01140f084631d0a2ab49028abf02aa07342e08727196a1f9c8a891310826064433a88c10cc214cc3e9924902c1011613981b300060a2c62681c5003e05c40e68045037e03940658abf01a2088c05b91890b52033c51040d1803e0714145800f01ca0ce45418407047a313410f81b3103e000c398828502ee1fbc7f68f0d25c62a8435386a5087a3e8c76680d1125231a46538915141a17c45a5877e82ef2adc4a0808114022abc7d181ef0bb216ac25d4169903e04243f7858d1fe1042640f8a95156e25040408a01155e3b340f79011166d032e19d84011505011600f8171189a003c10f81b3103e07e400181c511a2177c11194d7157e011429c87ef00ea4b8c106843105ad011600f8285038a003c10f8c4d0516000c0d98171039a056c4688223008a207ca6b8abf0bbe1efc11e814303f2042454d8d2f119a02042188ab705ae101c1068dbf00ea032c1139056821308f440f8e4f00c622b454a885f01022abc76881091602247c3528ad504ba10f41cd41098d4e04243464081a07605a2022c23d04e6207c0408a7d155a239442d80450fe2101c7f982c71b7d020611e881f0e62336c72780631fda2a544a08a01010205a45578ecd20222cdc4f581ef0e3e1bc20b4c85b26362c2a040c273010240ec21f8b73155e2ac47688f51073a219c085858902d21f420b8c3af000505be6d3866705aa4f342e0958d0992148c79b416d8c5e084416a85c111d905761088da70cce0b549e6866b2b1a18fc27f415784d237b42359441053d053e30f81bd0c1904ce58583190d7504b632b86e080c7393c7f68062823f221419083b2822f16f43348e34820301bc40383e281e708443ad880722a2229420981f481df084407740f18d6610ec46740ef8f7e13c41ac40e18a6a03b206cc88b08aa0de4668940e816f11241bc85c32b6214bc39480ec81371c9c407844f227233443ea88e8812f197499080958c0a09ba022cab716e61ec44334041915a2a6c4dc8646805f1dbca69400f805e003c04d8001008a0a54020808590620712020c09b0002003c01780451222025c0738012805f00e4017800f013603c4000402f989a026c0078001005e0a540e283bb037e0a2c00f8767071a004c18681a7157e19740ae81e0805f21940b7400f8072026c000800f038a00bc0df83bb052a055c007802f0026071404d81bf07760a5c14a402f81360004007802f010a317c3db863924b6116c108804101de04ac00a816d22f221aa042c0130136003c0008911026501de2248c6a805f2444199809b00022eec1cb8211237e00bc2cc87b9002618bc778871525465282007c0770136000400f81c5189a06cc14581e108c6003c0df83bb052a02148a081cd126204b455f4085838a026c0d98001002606942e68285003e02dc38c833b240a10045338a49155a233c6fc81cb063a27fc5508a5f1c8627244c385b3123208b43a5837701c20c42007c08500ee0a2c0d98c4d038a007c04d800101b201f455f8449031611840e687b710a202540a7800f155903660a184630516313400f8851003607340968abf080205dc4158342810b01dc0d9846303c20694009828b189a0714142801f01360004042807d016f2afc38c838d10a207ec15a85af019e1fcc3fa8a9b207e02dc45882a906ba261a007cd3b1176003a04ac17910b102163e281e480ef01dc0e2809b000211b40df83bb052a055c04d846d038a06fc1dd82950542004a03bc09b000207140428095037e0eec14a80f3189a0a2c042809500ee007c0e2809b037e0eec14a8abf07322a847d1918901b2073203bc09b000207140df83bb052a0ccc89c828b003e040455f80d9039a01dc11382a304ca20f40de8615059204dca9983b30a5e03b204ac1c501360254000410f82860a2c00f838d0cba2afc08f9261240a09cc21c843b155a0efc98d8ad513b90256626865d157e1b7c08f4085851631340e2809b0002004c04a81bf07760a5408b869b010a1f140de86190c6234347a38597021d0216ad880850329045e0e2809b037e0eec14a8001037a18647a3883d08a204143c886750b7d025609791490c3a3bac2c081170d2202540f381f302e2012c9764117a29220f4097865d022e2afa080c449020106f627084e5237e56c20bbd205155a292478390210ced043e09b8690813700e404d40ed89c22aa204bc9110422493c076809708a604ac0a9848313820cc40e0866702ed03b63d08fef07663a442cc84ed110256346fd80ed138103c67fc810e81a327241ba81c4813703c4068809b12221edc3fd804124de082c22687b70ff60b643b284cb09821b12007cd3b001d0636488959f04221d6418740f1831a))))) (q (q (q (ReplayFast.packedGroup 6 0x87c0e28285157e0e6419d92050db62a8454d8a7d044e26e400e81e108c6019c2d78e05055614744c3817f03021c5c38f8721099a08a448c8ef90ec232cc3f387950f7e218c47282950636250200ec01f038a2afc06580d70016005e01088d50005003601d82948007003c626821f038a0a1400f80310ece005c3988725003a01241e1800303c21aac05d81cd0142088c19c800d047a021a050cc4d001e007c10f86ab0b5e1c940e2835301ca207441287d9145e028205dc01702ce00c2043c5a90ece3c3446587ef0fe22abc5568945124e261c4f287d912fe27a4322829f093607243ba89808007000c01880bb002d003619c823d0b522094413881d0fb2274c55681db0d7e021c1ca806315422a6c4c389b913d219140c1849b001a260205dc7250f4a029630f84e90589012600e80170062003c62681c5003e0cbc55f9205155a01240f086ab211a11c440e8ded0445012600f920513a61e9c3928ce10446535c6a7932a803b005c01880030092022c07793cd003a1ccc121820302b2225200ec0ef279a201c8a888a5041e06440e381f50039012602481e1002e00c43b3800f189a087c0e2801f065e2afc139833b240a274c55680f11cbe2fc40438943134225fc432822308e20f3c11083410be6261c4f34049802e00c400186e3001e31340e2801f0bde01741978abf19c204a411140178092007c007821f002e0f940098003189a00c40e2809d0446069419c87e90e5602ec03bc20903c10126142801f001e087c00b83e50026000c6268031038a027411186e3034a1e540c381bf014a022c55f4031801e313410f81c5050a007c18f81b3103e00c40e6804903c2169c03b8abf019e32f43558aad1e1a0d0c4f287270fce1fbc3f884090c8a039454a851d04463994ac183390aba436c29040ef8cd61c9c402852d0e6613ea067c1c5001e087c6268031039a012403b8abf03c2169c0d9881f063e000c3718285003e020414a879b018e00bc111833904ae094c11e8d6f151a1c8421f80cf14fe2a845578f6f00c62fc409940cf9da23b3497b86cb0ef900be9e6802f0572008a063c66b019d02060798081114a033c9e68075041e06440e3801da32e00740638c97023d033e402881080ef07840d98285003e0cec9028401155a03c472f8bf109e62a844e483bd06e61c7c39080df009d017635b872701f601cc36e88070a6a14cc0964049801e087c0d980490f360a5403b85ef0062073418f87310006071430f805d019e03bc11140cf8b52313440f8285003e0ce412b8253047a35bc546871f0e4210fc08086ad12522c2c50680cf00c5040600f85a9189a207c14288cb06863c3455784070fde1bc44a08a0103dd03be007831f0e4e326a072cc4d11960d0c55683fb13ca4da40ba89e880bb03ec02e884b0db901762e180fb08220402024c0770062003c10f81b3063e000c0e280ef039a06fc04080fb0b5203941398c4d103e1b8c142801f022e088c19c823d00ba1ab4357813512862534585898d1276018c100804915422a6c4968b57021a054209ac25d087a2a3208bc7bf06f2112428884c12b6103ee2e186b7114a154447b40ef8062003c18f80ef0005017600f85a9047a313440f828511960d0c7868aaf155a101c3f789c9130e25043258f2700b901de01881cd189a003c10f81b3103e000c0e2801f065e2afca6b822303b206fc07280ca80633134007831f000601dc0f0803101a20a5407d81bf006206cc007831f189a087c0e288bf197a1aac5578aad1da2336c08b816b0445045e007831f099a1c9c626821f0366207c03e40fb801e087c0d981e1022e32f42d786ab155a2794393829d099a45443eb87e3228a1d8c28e82030c9a05d41ee4077801e0c7c0d98003189a185c2dd803111da04d414a80fb0b76185c007821f103e071405e807704464e6419c816081f7003c10f81b3026a0a5400185bb063e185c01888ed189a207c0e2815b0cba03ec111816184ae2a342188100826b000c068c00f0fb60c7a040c8070ebd01de2dd861710a64b348a1835707ee449c15c90a68063003c18f87db065d000e01880030e62003c0fc828b189a087c0e28285003e02040e680d1065e05840f0846302aa3a1403b822306721a8c11e80631dfe04d20aac1e1001e313410f8155038901de2248353003e1c94007821f038a20747f5830100ee06fc8038d4480ef0d4c6d38fc900ee20143c5416181a200c40018325001e03441978081039a07e40e2801f0cba06fc09d83fb058504ee07288b115062a844488fa318d10346145801f0102073401880030e62003c626821f038a0a1406881e108c60114111833903460ca411e8a11087a10fc321868d1e02101c58940d18062000c0408ce10839020601881670005011600f8acb1bda2afc40e813a8063000c398828b001e313410f81c5050a007c0d9881f008a0a543cd832f006207842318e85155e2ab455881551da23b3466d8f51039a399c7e7903f1c9e23942668a9512822dec36389870e2e2d0c111807d803e0d0c45683fb0fce1f5c0114031801e0114197807d052a313410f81b3103e07e40e2801f006206fc04081cd01ca034419c825715062a341fd8431090612046a9855e81a30394145801f043e1e6c626881f03f2088c06882c307f62a0a068c88f112231a45108d3b1a5e33cc524931b119a) (ReplayFast.packedGroup 6 0x2001c00909550006003800d1d2a003400180010026003c04288650529003e009801103c2003c0068007000600040ab832f02da057405081cc802731340068007000600040e280130032021404e82948033004c0078003000200340038211003205bc19740198026313400680070006000404e81c480230034001800100222bfc670801a802331340018001001a001c0e2801f0026185c2dd862d1d2646fc45e83b3112e0d4c082826b157e13bc1d892050c1a2ab4765400d800e000c0008351002206fc0e280070006021414a801901a207340f081b3001e087c626881f001a000400e8abf01021aac072401d83c224c400f40198006004404282950366003c10f8c4d103e00340018001000e071400f8117157e10041a186952272053a008c007042206cc007821f189a207c00680030002007c67d832f0cba0b540f083fb279a4e0400380c7001b001c0018001001e0d4418f400780060004008801d10ca006c0e2800f043e0074398800d02620044010814302ce073423181e10516007c14281b7000d003600e800300020044145800f038a31340fc800d03c2011414a832f010a11241a98da70cce5544ac6801909da05940b187a51fe90076008800f0006000410f801f034a007457a8aa11536390c4dc802100ce00c407b80268063007c007821f034a1fa400985cd038a0a54237917f00f6014a010c0030056000200ec01f001e087c0d287e90006000400881c5189a0034231801d010a0a54565805b157d0076009800300020044007894b065e369c33385c10a625632006c0110006000400e808500190076008800f0006000426e865d065d006e042829480230a2c0078003043e0714142801f002204c40108731003a0784231801b039a001c5108d3b036e368c524802d029a1ba2003c1cd03c216bc145801f000e4814b008a2f1492092200dc02100220a2c00f8131003a07843938463000600040e2801b037e021414a8cb500761f9c55f892b1e0e28bc0a6802c80371814393845500364c4404b8b61281d00760108003000200440988031039a16a402488d118be0072024c01f0262000c00081c5037e02148c482951f46036455083988063007c00881310006000401085c71eb60e6455089c9038a2afc200833b0016133430c83af01ae0abc836829506ee0d9c04282270ab20ff2010c01f002204c40d9800f0006087c0e281a5027a1c6457a841f16a22a6c1af84af004207842d78984804307140d2800f043e007c0d9841f04660a54009800300022344001800108aa56c42e08619193100460d9828b001e087c00f8c4d063e207c5318011039a00840f0846302aa3a12010c011039a003c10f8c4d103e000c00081c500420a2c087869b0b5206fc93388ca8043007c007821f189a207c0018001038a170c0108abf080206f41a1930b0d2a10c416480e12b61008600180010cba021405b82948023003c10f8c4d103e0a2c0018001038a007c00881e108c63a1455684cd240a2afc2248021226216bc3f392750e4e1f5a010c01f038a31340f08e85155a481455f8cdb000600040108085052a1c9c0178805196900862668003000218cc1d2807c8023003c0018001017a0ebc19740038006004474a8020804f11547ef40218006004442080210e4a04c400f8027039a00c475386950fb228bc3d28f870f121a5c0f04031800604c401381cd0b52004442080210e62007c14581c5157e0db49029601154228bc5248fa304923e1c0f040278022059c010401d8262007c22a88d12892480c18486cf10923f0c34a80490fc9005e20890488023000c46a80170e62000c098800f043e0714142801f051600740e68027078600c40f08463000e28840db89b9197604ec702822307f65132003c46303c207342d4801f05160a1474b80cd2966329c003892b206e28bc524853d07ce123c99d833d0cd9001e3f787f100c2281425d801112aa41d40034031800617bc013844f026200740e685a9003e0a2c00780170366087c0e282850e4e00c414a879b009606fc6348a211a763e8c6798a491542335c45680630fce282426a880f19a223a499e81c9161609544bb404b800604c42d491390e4e04c400f91e50f8203b404d8695009314743f390368063009c0018131003a07342d4801f0516003c00b87310366087c0e2827301b2088c19c8031037e0c1487e813b18d21c842038a211a76245411c8c7d149204344cb88e719ae11cc56a4031801e009c0018017089e189c3df804b03da4cf447491391cea28e2013c003026200740e685a9003e0a2c00780170e6206cc10f81c5050a2afc1cc833b240a100436d80cb2c022a8454d823d145e292453e813b01be1c7c3908fa31a6209240df8229123207844d88031052a1e6c117802705ea23940bf8cb280630a140d987210e3e24944cd8919003e07149028a7d0516003c10f827311a20a1c48a8223058e0b043b494fd0b162d8a00ec017000604c414581b3003a00c40f081c50e4e00ec14a8049037e021c0908222810f19f475e816a8093000c145803102621c9c01d85c10c661c9c266828320da0d9c8a880730ad500ee0f08131003e006c2e08cb5037e3d6c3f3822312564aa2018c0030b76479426380310016186415781c30b7d00c62dd91e5098e187483691510135007600b80030262007c145800f0366)) (q (ReplayFast.packedGroup 6 0x22044c0891159079631f824c822f1ca408b407f80fe01d20d3d13903c9066e31f81a6812705c404987251dc61e843fd882f0336216402887dd0f1a3c5c631857a83331c9c296880506d20c2c6508198836b4f340b881a307e20644ad9416f80e605a40da416182c205bc141411f8e56085c0b8863f00a2047c16d88a5017a080a01ac911042e05b401a428382e20374221816084a308ac5a38984815302a412880ff1f9509fe2de817103da09440478529064d09c639581711ae102a6123820304a203fc054426582e205b413882652b52142a11dc311161500ce0b6844d0065082e0b680232b52082a01acd59066600f41078fcb0069085e22582bb0475038e10b80e304a109ee357843f119d09d60b882b703d909c60b885bd11350006165800084df11f4000426b871e0002028c0510001099e78d800084cb0e240004247848e000212ed56b000109562488000816702cc00040e381c60002129c2e9000109464508000800f001c169424d9eba0002125c3a1000109262808000848b15bc0004243800e1e1a120cf9d000108fe7558000847b1964000423b9dda000211ccfa5000108de9f28000846b389400042338f3a0002117d32d000108b63f6800084534384000407f80fe0002112c683000108862a480008437001c1a542179b160002105ce81000108262bb80008403285400041fb9fae00020efc1df000107de8d1800083eb35cc00041f3a45e0002047c08f0001047608e800083e3320400041ef8ac200020f6c7530001030e061800083d31b4c00041e7ac5600020f2cf4f0001076e1f0800083b3400c00041d5a8b200020e9c00708150746ac88000839f298400041c9a54200020e2d5010001070ea77800083834fa400041bda87a00020ddd45d000106de20c8000836b4ad400041b1a17600020d7cb150001069e75b800083473c14000405980b200020cacd67000103fe07f800081fb03f400040f981f200020c5cc770001061e1bf800083070d340004181870600020bcc007078105de1c5800082e70e140004171869e0002074c00701d105be20b800082db103c000416b86f600020b4c241000105864528001069e03740b04165800203f42de86332bae17a433a8671097e01d40cc869e82c318fc092811f0a5a24d20aec001081e04c46b9844f1dda56a4180838b08fe03e4103884682b700042e1840f069e0ab20acc001069a516c32c40f591ea02f64218533157901b600085c1069a42ec315802100da19ec21094ef09c6421c380870301e9024600080910d0202f4614415780021ecc89c8619021e1ebc7d990e90ea5055600087bf0b91054e13d800082a300041a6895a829f47047e58886827700041d0862b00424e6433d842122f63e948df85e109fa023a09ac0010ade00541a693e922f60d9416591bf01f24514ad4838a82670004099806f069a24441958331025a229403a8fe1113e11dc1d98525242e13da099c00107422444108924f025a1c4433588a527d20cc494c412d8d721d3a029c00127d24b7c59a94eb06263d2a00ec01d0001004e0008053009a0a3430f95bd1dae004c00a855527d20d9412285e48027000430f95bd00a6013476b89111baa46fc8bd84bd209d00460008333122216ec30b909500260044aa682a28253054c22887ca824f18a41514121800217041a687530ce213242f5808f0a52206204cc5c301321b24299830b05de0c8c0dc8fcb27e5045e3db90088223000459091a2803300040de834d08a2170c41e8615026e0ecc2cb88330031043e08880008127024c000409d92220272082c37d0001040600085c30d6e21c457281011902185429a8902820300042e18ae50c461f3207dc8df000103de00086170ee103c6000875d0ec617047ce93990bd6178c0478f1b070214ac07840f3800218bc53840f18e0e257a044c7e7011103be000872b017a1f7c0b995a91902023ca6440e7a6ae000205dc001069a02ec301894681b300042e1882f0e5603644fe8653210614d43d6819b19c5039600081310f4a1c9442085771e2e3bf43c4862909ce138c2ce40e18c7e036206fc0010f4a0204438800326f5036698a800081ab00040888da881a3000439588411ce6138c4fe40cf80020d3409340a58f660292065c62b049502f63958073114502ee000834d0c0646fc8d19551117a01ac1d9863f007e07c448440b78b7634843c78137053e1a12050c001273211f403a409d8002039c048926e8137367400040978e0a0002044c5a90521021e044800080f31a7403c40858002031c9f486591f4a19bc0da86c08103170c393803080fb00041a690bb0cb201cc2e0806c80f7000426785bd0ce217ac5f785e31bae143c2ad808e80df00044888071041e19bc8bd889d237d018e7e491c080b70004393913900a6187c3ce804d209e56f426080ed0c1a144c331852b0dee1be48df95c480a74fac000404b8002170c03a81b10aee3e7433084f90a1221ca024c001069a01bc21181bb2ad647ea022c00710d900ee000823f070e03fc8a88f1880633d940004027854e0002010c0010c560bea00ec62b0f2d006e00388b1035e49ca00cc5330b0d004e000823b2732129a008c0010666185c2dd92df1c4e36ac2cf867b01aa1ce41058dd529423b74151400f8ce21262006c62100010026000834d211e023ca80400786b6) (q (ReplayFast.packedGroup 6 0x694488801d044600040df805f24d1000610b85a102da05c44888ac12b3e00f400a85850afa00048588071045900760b684490492008c9b48481090656a4974825280270024008800d000a00d40b6818d009a187c0c785a102da244410b815f01920ecc389801509ca083c03a85551dad0046004800d000a00d412c85a102e22444034908f273219fc0198331029d001600f8285001a00240d981a50e32313455f8011039a16a400e82950f32004c0f086ab000a00841fc844506d60ef452b8829105628f42b295a10ffa27a2002cc4d03c21aac0d981a50f3207342d48719037e1fe40228f6d09b2014c013898303d629a4733800480a710e47ab94c0808b007c14281b303c2313435581a50ff216a438c88291056009c1de898503d61e7c51e8a57022612dc4f4856502f5009e3558349068e00140278a9302fe28bc4f289e8804316844888ac12b3e00540c18063030624440108fcb0c4a4a8c07c91bf000205dc2be904280432444108924f026a152c9f94013803a0a540048011039a16a455f800d0366069438c8c4d0026088c21b825722aa0ee423681be803b002400881cd001a24440d98c4d066600740f086ab0146008200ec1cd1222313400e80210d2a181c937959d0ab2014a010c5a9034a1c64149836a803b0ccc48881830251004655f800d001206cc0d28719189a09140df801103c216bc00e82950042088c1fc843707724b4a010c245009a04ea00ec009189a00440f086ab0b5e003412281b3034a1c6400e80a68023003412281bf157e06cc0d28719189a0a3411183f9086e004414a87991982275c5348ea1103a097a008c28d0021003600f828500120694626828b001a0f0c0b8816d01c607344878a21153622b491387f50035006692288ca801b007c14281a500120a2c626869b03661c644288abf003207342d483ef13e2008414a8027028600340f08b5300be1bec84e80af19d60302013c285003e07342d48abf05161a6c0d28719037e0184022929d130e0f2442b4021850a007c626828b039a060c2d4869b034a1c644288087008a02d40df8fa3130e00848379273162e0d241a384b50fee247422887f51426044481b855d0a41006655f8c4d00120a2c34d81b310a2006414a802704460fe41f780990b5e06fc0f081bd04aa039c2aa8366804f007c14a8abf189a0a2c34d81b3034a1c6401381bf001a07ec0f083fb0b5e22c45508a9b130e34bc4dc83a912f5009e00f8285034a1e6455f869b0e32018489888cb253a1fd43f98aaf155a101476689e5128253047338777168e159c0134061957e1a6c414882b004e007c142882b105206943cc869b0e3222b44958aa115362ab472189b919d6233c67783a904a22532013c01f050a06943fa87f3004e2ab45598cdb149e3da4041823a804f007c14287f30fea33ac4678809063a2c9c55281fd1d81006600f8285157e0694004828b189a1a6c0d982730032088c1fc83ef086e426c2db85b5155e2ab47688cdb1256489c7b490a106222a544ef891704b643241d18179029a04e200ccabf10a2060c00c81ed0a72008600f8285189a0a2c34d81a50e3207842d780450df638544c39031015e0d1c26b8917123228640e5859112f61b9c28c4019830607b43ff80730666114408888330a4e1f847108126801300240b08019039a002448881b3034a1c646268abf0042088c1fc843700c20a5412b806f03c2169c8aa83b9004e496c0df406f836606943cc84370e3202b40df8cc113ae29a4750881d1222168406495b7114901860048911004e065a010c0190012092c0378911004e227c099814e80330024334802080130a1400f81a5189a06cc1458009003207340308b5302b60782030c0dd02b6062c6e481e08033002413280090b7a09d2004c01f050a0a2c0d981a50e3231344288abf0012088c1fc8019039a018414a879904ae04845578aad16a63b344c38cdb1d421dec2d5814b10521412030c01f050a0a2c0e681a50e32021c0df80ab02922abc5568ab31f463b444c38cdb149e3da445692272142052c030873d166e28742ec825b02462e720a4c437034a33ac98d88cd10561db44948ad5143a052c5508aa51f463b44527932b26ba05240a685d9096e2e720a5c01f034a489c06140ab803e0a140d28719015657840908aaf155a2acc766898719b6293c0618ee5166e09f456a4121803e0a140d287192bc202ac21b8ceb2636233c56a8929141a030c5508ecd130e2d2c2f88dea8187007c14281a51ed2428454a401980120fe41118abf0516069462681b300320a543cc8257013206fc0ea81e108c62b4c1f78aaf1da23b349ae85f51bd5026600f8285034a1e640558257086e0ee46608a8d13a63b444148a5919b62abc2b292271ed233ac6804019803e0a1400483f904462afc14581a5189a06cc139801903c2118c5698a6707de2abc55685b31da2336c91390a11ed22a544a2891713c2096c995935d022a05e200cc10f001e07b2004c01f050a2afc14581b3034a1c64626838d0012073400c82951f6a02640f084630b4e2d4c00389870df633ac17e8fa31c2a0d241a3814b1c2621ba04cc0190012060c04c8201018607da00cc00900322afa04cc83301310066142801f051607340d981a50e32313404381bf0032078423185a716a6001c4c388cf202a0f1478040098242) (ReplayFast.packedGroup 6 0x40d981a5027a002c002800d03c2088c0988087037e041c007c009003e2bd47ff867c801b0a1400f80090e32088c09890890516027c5a881cd095e16ec30c810f0bd2423c047400b800a04c41a8822f001a1c9c00580310b8e0252006c0090002007c142800502620d44145845500b20e340d981a5027a107c3f48af50e322a6c5a889b9095e003414a8193046208ac00781e100ce16bc702853d091e4ce45af80bf0435003e0978137009a4cf4474860b0c12145a006c009003e000409e81a5000a04c41a8828b03661c645a884af15ea2a8470a80590216060ca23800d005a0782006d533022244e4331400b803e060c01d81e704ba07440e680d707f612bc2d4854f11610016000801f0012003c111800d000a06cc626881f063e1c9c00881cd03b60a543cd801303c21aac8468f0d00324a7455687f10fde1c844f2800a80270024000801f0366003c111831f0e4e076c14a82570f360034626881f0bde004c4568f0d25c62a8435686af087a3b3417f894c8027007c0048001000a187c2f781b3063e1c9c0ed879b052a003400881cd0b52003c1118c4d103e1f9c3f887ef0026085c187801d037e01341dc8023155e233401084310996166c12392150a25008e004829504ae1e6c7688ecd1d421df426995a70ee50086004828502e2207c42d8b25119a09ec2188b0b002e580c55b401d82da1c9c1148225227214ac07640138012007c14287ef0fe2088c12b881f157e0fe48b98e611ade2abc55684050e3e3b344f28ab70efa28242b6401180021c9c3ed84cd0c5603c41209151273203fc2f6400f8002007c004800d000a06cc626881f063e1c9c03e8233039a0a543cd805b03c21aac8468f0d253a2abc55687f10fde3b344f28e6700150036000800903660c7c002800d03c2313406381c1046a0a543cd80110002031c0e08235010a08f40ac81c3001e01240268757047e1bd437c851a8023088c12b81e50012007c1428223103e2afc1fc9173086e2abc5568ed11c2a3b3466d83a316fe046c628400f83821c9c11c823d038600bca90853503e5003600f8009001a03ac1118c4d103e01742bf8abe801b002407582230d6e187c0ec8c4d103e1f9c393805d018e026c0e0829504ae00441dc8181037e05a40dd40058002002400f82850366313440f831f0516001434d913111961f9c3f887ef155e2ab455987271c2a3b344f28a4f01360a543cd929d1cce002c0e6809704d606fc0f085af0d523f3c7028f210c8a4864581400b80120a1440f85a913d206a40e983c716be0f2438f934a800b007c1428009051606cc626881f001a088c00581cd000a07842318e85000e4a747868ab31f46385493887f1149e49a456c40058012007c00085c3001a088c0d98c4d103e0c7c0028f0d25c61a542188437157e06640da4005803e0024000831f0e4e170c00581cd001a088c14581b3189a207c3f387f10fde026c14a879b04ae003c0df83b90022085c41e85530332012c0dc800510960c2a008c223157e0fe4abd400f8002170c18f8c4d0366050c0078217045220f40cc400f803e00241428223103e298c55f83f922e639842028109155e2504768896126ba02c4074400b801200040068223051606cc626881f063e025c0df800b03c2118c7428115155e3b4470a85fd112221f401d8294801700042de831f099a003c30c800b2a36099a006c0090002007c14281f905160c7c0d98c4d103e012411e800d039a02040f084630686001c1fd8fa327a608e2006c001063e201403d4009843e00060088009002600040498184801300e4142801f00120734145800100261e843928851189a00340f084630b4e373400392e5145e29247d182fd23922b844e688088037223c3a2401380ca00043d58013001a0784355801b0022088c00481cd0b5220bc3038ff7052a0cac00e81bf24d2264c5178abf13ca191c13681752772080c0c5401d92220004417802910021eac30381df040a06ea00dc039003e00340048463051600440f0801b0446073400985a9034a2144626821900be24ac0ee843d24d2292455686768037000441787e70532007c1428011007231340d287f30fea088c00481cd002616a4000876710a20a2c34d82431f462f3c0f0801503c60f0c54d801a8027004c02b80008027007c1428009039a0a2c09880110446313400981bf001a078423192691c2a001a009c285003e00043d58009039a0a2c0988c4d010e02cc00981e108c6169c0038e150bf2134c9184015803e169c1118abf07f222a456940138c4e170c27482ea8023010c000400d979e0002004c00102ce00e400480010e5620bc0544009801202740004009801a0a541458abf189a00240df81a50022088c1fc83b9002a004c8eb81e0802b007c14283b9086e1a6c84d8aaf155a3b4466d839b1d06489c8508f69049e043454a8941168e2d6c4f8401381b20002008c0cf0001002601c801f0012088c0e48abf048a0a2c07e8001189a00340f480110d36426c5568cdb125622c43f383fb105e370c11b4011803e0034004822303922afc6268437048a00440ea84631f8e0fec110401180021f9c41780ee801b054c000400981fa00047fc81c4800300e400087fb0e4e1edc8bc81170412070403f4005a79a068c0c892e9039e01d2000cc4d0012003400280350022004c0f086ab039a)))) (q (q (ReplayFast.packedGroup 6 0xdc0f040078002007c0048005189a004400381711b5207843558015051618ac0d287e9000611bc14a81c9041606fc02682230772005c2188203053636b42738595155e295c2898ed1095e006c66140178c5605c400b8578802b002400f8285000e31340d28003052a2bd434d8a9b002a151c0e64015800a31340b88da903c216bc0b68a348023004400280010012007c0e68007189a06943f4811f042e01441458337115a154c5508a9b154a07842318fa31c2a34bc52785a723920bf446585d309621ba456a8f83035626240ff4011800a001c3408165000a00042de800700061cac045816d042e014401981f9068a0a7c1d9821320ce02f42998485065a1f941f68124800f0024142801f0022073462681a500060a54003801504c6078200ac00100120a1400f8005189a00440e681a50fd2001c4568a9b137234bc5508abf000611bc14a85ef002a088c1fc8437004a426c63983031b760a2c34a81d7103a31c495f884d0a3a4f8a00ac00500120a1400f81cd034a000c14a878f05161a6c2a340078002007c14280090022073455f8c4d034a1fa4001846f052a00640f085a70606001c11183f9086e0054371801d155e2ab45588ed1130e336c4e18f510e361c747f680c31ed242844d68917156e0acc08c83db26ba0e740be8279008d0076000801f050a002421b800308de06943f482950606169c7ea8bf115aa13cc0098a1915462a6c7218ed1130e3d445ac871b043a4d741ce827904ee21a43a684b70b1d00560f081cd002a0a2a003c01f001200040028abf000611bc0d287e9052a0c0c395838d0306001c07a91bf128e07dcaa8806b025a0ecc31f830b0a6a00fa003c009003e0a1400681cd03c2169c0d287e90516118c456800715362a947d18e151a5e36c452785d3213a4724374814502810066004801f000a06943f48003052a1cac05c84e9051622b45508a9b1da234bc00c82232136383c48d83b90c4e06fa00cc0050002170c05d8151066e1b241774011800a0024000801f00222afc62681a50fd21cac00c822307f201dc06a8004803300140008c4d0006060c05b81e103620064145801d009a06bc036808e803b04740fd82e301410066004801f050a16bc35581a50fd22bd4898892b1536209455689b9027e0a6a008c0050d0207c42de8cac8007001408281a5002207340028009003e000c420839303c204c446a808705163e5c0df4011800a0344001c005020a31340018021039a007400f8005002222b45508e151536006411181710e5605b4043890f037e0a2c05281e10d5649a2010c00504e2007200cc005003e00445148269003210c4308821903c100760048285003e000c0d28c4d00222afc01081cd0b5222b45508a9b1a5e34c400e822307f210dc0128cdf10b631cc84d8b5904f636ec35f81d7135e3f741ed84030565008655f8c4d003a088c21b8020804b002400f902715e9008600287b300063134395802103c2032c0ab4021803e004410c401d84c2001200cc00507aa28a2001cc4d000a007c130800303c2088c0088087037e045400c811f04fe0a2c0e68ac311590066002800d04c2088c00181e1010e06fc08a81a504e62afc04883f9039a169c00c8c73155e2ab47d18e15130e336c56685ff0502281c87580c2803300240f081cd0b4e06fc08a81a5104e20940098ed11c2a261c9ae86ed1c8a45f2009c009003e0a145508aaf1faa13ca008c009003e00143f387e903de0692006c7670009002e11181e1034a04c41458021001e021c0df4005800a06cc005800d0032004c46a8009003e0a140988223052a095c00881e10f360a2c231801d037e0ee408a867d216e28cc51b8e1511623fb46ca8f91035a0b3499781d2803b002400087270e621e6c14a8131028600740b8816d03ea113c10b822902de05cc062833500e211fc103819c803b007c14581cd0b5e088c55f83f914ce00744568edf125601045508721145e292490c8fa3139a19b474b401d850a002400f8a67039a1fc43f780290e422d7c7028a3d13ca26547d18e1514922a94ad28ad88023002400f828503c216bc00880970516118c0df8ea3077204545178a371c2a42dc4958f9114961fc43f7932f1e42074c4584013801200640d9800d0f360a540058005004e0094098908906c2004c00e81be804b1c9c0d3401d803e002411183b9026207342d4828b04ae2afc1fc8079003a22b476f8aa115461c8438f8fa31da23d449398cc1004a036c219804e803b0024142801f02621c9c3f387f10fde00a4390871f16be44e46fb81f1098203b43b1851d044e4afc51e8fa3028e49ca009c1310c4e0074009880522a2201c0e0820d01f206ec0e38855034207c2009c001003a189c8448727026200b444c81f103b2023400984c101da138429586d50b4605a40c3816b114e0684289807502c6071a016d139113500a6004801f050a1fbc3f887e70b5235bc3e78987103a208c2028a3d0fba2adc28e84690c89009e00c87270016008e0879326803300040d9800b001a00140d281930e32006446a80218012007c00081e1034a1fa411181310516003c02a81bf02ba0fe200cc01f00120a1438c8223052a095c3cd813121120a2c57a809f16a22a840e684af1d9a06f46f5804d09a6000430c8612801b055400640139bee07c4393876318c61274246860c801b) (ReplayFast.packedGroup 4 0xa5407981bf132603dc0f0400b800a00240008223189a2afc003810103c200140038003052a1e940b380c70412077c0e681bb0b4e06fc1dc8dc718b61ac47688012801300041118c4d157e0a2c004869b21362abc5568fa319b6001400f80070e561e940b380890399002614580010446313455f8005003e001c39587a502ce037c0e681e121e22b4a000c001003e001462680070e561e940b380e10f1e07342d481e100122074972908c801300143c4940309ce138c01f81f6800300040fc8001000a001c024819f0479001e00280071d2a002400f81a50fd2001c00588ad153626e40068005001605c400380030e5605b410b8ea7081a4212006c005051604c401581e11c0a05d40fa400b800a001c74a8009003e0a1400680070262069457a8aa115363e8c70a89b9001e07342d48011002a0784231800b019a3a5c9268492802b002400f8005000e06943f4813100062bd454d89b90022003c0e685a9108213a442681030a3a40dc34a901708ae09b2008c005108200acb0387810c0a019c46d851d032a38fc081400f803e00240028001000e04c40d2828b15ea2a6c4dc88410e560044111802303c2019c007851d037e0d5410a855904dd00460678004800f0024142801f000a001c0e68011002a0a2c62681a500060a542a386950d56)) (q (ReplayFast.packedGroup 2 0x2e002801f001e00040038051023e1f9c4028463036a10c46d6910280130014007800102da001c0cd85cf036e4da46d380d3033a04ac0354001800a001c0728c4d157e000411184370012002c006801f000a07342d480070e561e9400781e125ca0a6a007c0050006001c3d281df231d003600280070006) (q (ReplayFast.packedGroup 1 0x3ec8a880030e56085c0fa8ea703124212005cc4d050a007c000817102da003c0f080090446002c35585af001a07341218fa327a605ca006c0e30001) (ReplayFast.packedGroup 0 0xa001c00580010012))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  intro h32 h44 h46 h58 h59 h60 h61 h64 h81 h92 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2783 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z763 u32 32),Z3635,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1488,Z4116,Z1488,Z1488⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 Z295 7),Z2906,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3829,Z963,Z963⟩,(R u96 (R Z1635 u92 92) 96),Z2369⟩,⟨⟨Z468,Z3302,Z468,Z468⟩,⟨(R u71 Z1139 71),Z3938,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1833 100),Z2475⟩,⟨⟨Z599,Z3454,Z599,Z599⟩,⟨Z1312,Z4014,Z1312,Z1312⟩,(R u71 Z2002 71),Z2623⟩⟩,⟨⟨⟨Z35,Z2812,Z35,Z35⟩,⟨(R u1 Z808 1),Z3707,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 Z1518 96),Z4134,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2255⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z998 u92 92),Z3876,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u65 Z1675 65),Z2388⟩,⟨⟨Z498,Z3323,Z498,Z498⟩,⟨(R Z1189 u32 32),Z3958,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2503 57)⟩,⟨⟨(R Z632 u69 69),Z3505,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1347 u59 59),Z4033,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u100 Z2054 100),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z2843 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3741,Z889,Z889⟩,⟨(R Z1555 u32 32),Z4154,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2276⟩,⟨⟨Z391,(R (R Z3207 u122 122) u125 125),Z391,Z391⟩,⟨(R u6 Z1063 6),Z3900,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),Z2414⟩,⟨⟨Z526,Z3375,Z526,Z526⟩,⟨(R u57 Z1229 57),Z3976,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1401 u32 32) u60 60),Z4054,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R u121 Z2100 121),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2880 u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z921,Z3783,Z921,Z921⟩,Z1575,(R Z2325 u125 125)⟩,⟨⟨Z433,(R (R Z3259 u123 123) u125 125),Z433,Z433⟩,⟨(R u70 Z1099 70),Z3920,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1774 100),Z2434⟩,⟨⟨Z557,Z3415,Z557,Z557⟩,⟨Z1272,Z3996,Z1272,Z1272⟩,(R u7 Z1965 7),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3586,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1457,(R Z4074 u60 60),Z1457,Z1457⟩,Z2161,(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2787 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z772,Z3644,Z772,Z772⟩,⟨Z1500,Z4121,Z1500,Z1500⟩,Z2203⟩,⟨⟨(R u71 Z301 71),Z2910,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z972,Z3835,Z972,Z972⟩,(R u96 (R Z1639 u92 92) 96),Z2376⟩,⟨⟨Z473,(R u96 Z3306 96),Z473,Z473⟩,⟨(R u71 Z1148 71),Z3942,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1839 100),Z2479⟩,⟨⟨Z609,Z3469,Z609,Z609⟩,⟨(R Z1320 u122 122),Z4018,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2011,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3713,Z847,Z847⟩,⟨(R u96 Z1523 96),Z4139,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2259⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3104 u92 92) u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1003 u92 92),Z3880,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u65 Z1682 65),Z2393⟩,⟨⟨Z504,Z3328,Z504,Z504⟩,⟨Z1196,Z3962,Z1196,Z1196⟩,Z1883,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z641 6),Z3512,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1365,Z4039,Z1365,Z1365⟩,(R u57 Z2070 57),Z2678⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u117 Z2847 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z896 u81 81),Z3759,(R Z896 u81 81),(R Z896 u81 81)⟩,⟨(R u96 Z1561 96),(R Z4162 u60 60),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u65 Z403 65),Z3231,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z3904,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1730 100),Z2419⟩,⟨⟨Z530,Z3382,Z530,Z530⟩,⟨(R u57 Z1235 57),Z3980,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R Z2565 u58 58)⟩,⟨⟨Z686,Z3566,Z686,Z686⟩,⟨Z1434,Z4059,Z1434,Z1434⟩,(R u121 Z2107 121),Z2695⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2885 u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z933,Z3789,Z933,Z933⟩,Z1586,Z2356⟩,⟨⟨Z442,(R (R Z3263 u123 123) u125 125),Z442,Z442⟩,⟨Z1105,Z3924,Z1105,Z1105⟩,(R u100 Z1780 100),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z574 u92 92),Z3425,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1280,Z4000,Z1280,Z1280⟩,(R u7 Z1973 7),Z2595⟩,⟨⟨(R u71 Z723 71),Z3595,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1465,Z4080,Z1465,Z1465⟩,(R Z2167 u122 122),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2792,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z784 96),Z3663,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1509 96),Z4125,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2928 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z976,Z3841,Z976,Z976⟩,(R u1 Z1649 1),Z2380⟩,⟨⟨Z480,(R u96 Z3310 96),Z480,Z480⟩,⟨(R u71 Z1155 71),Z3946,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1846 100),Z2485⟩,⟨⟨Z616,Z3479,Z616,Z616⟩,⟨Z1328,Z4024,Z1328,Z1328⟩,(R Z2034 u36 36),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2834 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z858,Z3719,Z858,Z858⟩,⟨Z1534,(R Z4144 u60 60),Z1534,Z1534⟩,(R u100 Z2263 100)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3884,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2399⟩,⟨⟨Z512,Z3337,Z512,Z512⟩,⟨(R u96 Z1204 96),Z3966,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u117 Z1890 117),Z2541⟩,⟨⟨(R Z656 u46 46),Z3521,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R Z1373 u92 92) u123 123),Z4044,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u57 Z2078 57),Z2682⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2859,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3763,Z902,Z902⟩,⟨(R u96 Z1565 96),(R Z4166 u60 60),(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2304⟩,⟨⟨(R u65 Z411 65),(R (R Z3235 u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z3908,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2424⟩,⟨⟨Z548,Z3388,Z548,Z548⟩,⟨(R u121 Z1252 121),Z3984,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1946 70),Z2570⟩,⟨⟨(R u7 Z695 7),Z3572,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1445,Z4063,Z1445,Z1445⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2890,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z950 u81 81),Z3817,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u96 Z1621 96),Z2360⟩,⟨⟨Z451,(R u96 Z3294 96),Z451,Z451⟩,⟨(R u7 Z1120 7),Z3928,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2462⟩,⟨⟨(R Z578 u92 92),Z3434,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R Z1291 u58 58),Z4004,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1978 7),Z2606⟩,⟨⟨(R u71 Z730 71),Z3606,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1476 u125 125),Z4084,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2181,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z800 1),Z3689,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1513,Z4130,Z1513,Z1513⟩,(R u100 Z2251 100)⟩,⟨⟨(R u71 Z313 71),(R u121 Z2944 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,Z3868,Z981,Z981⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨Z490,Z3319,Z490,Z490⟩,⟨Z1170,Z3950,Z1170,Z1170⟩,(R u100 Z1850 100),(R u57 Z2490 57)⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨Z1339,(R Z4029 u60 60),Z1339,Z1339⟩,Z2045,Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2838,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z868,Z3733,Z868,Z868⟩,⟨Z1549,Z4149,Z1549,Z1549⟩,(R u100 Z2267 100)⟩,⟨⟨(R u1 Z379 1),Z3200,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1039 117),Z3896,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1715 u36 36),Z2410⟩,⟨⟨Z521,Z3352,Z521,Z521⟩,⟨(R u57 Z1220 57),Z3972,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,Z2548⟩,⟨⟨(R u70 Z668 70),Z3543,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1383,Z4048,Z1383,Z1383⟩,Z2086,Z2686⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2865,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z911,Z3776,Z911,Z911⟩,(R u96 Z1570 96),Z2313⟩,⟨⟨Z424,Z3246,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2430⟩,⟨⟨(R Z552 u44 44),Z3408,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1263 u81 81),Z3988,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u70 Z1951 70),Z2583⟩,⟨⟨(R u7 Z703 7),Z3578,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1453 u61 61),Z4069,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2899,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z956,Z3825,Z956,Z956⟩,(R u96 Z1628 96),Z2365⟩,⟨⟨Z459,Z3298,Z459,Z459⟩,⟨(R u7 Z1127 7),(R Z3934 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1828 100),Z2469⟩,⟨⟨Z586,Z3441,Z586,Z586⟩,⟨(R Z1295 u58 58),(R Z4010 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),(R Z2616 u59 59)⟩,⟨⟨Z743,Z3613,Z743,Z743⟩,⟨(R Z1480 u125 125),Z4089,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2191 u44 44) u59 59),(R Z2777 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2784 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z768 96),Z3639,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1490,Z4117,Z1490,Z1490⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 Z296 7),Z2907,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z965,Z3830,Z965,Z965⟩,(R u96 (R Z1636 u92 92) 96),Z2371⟩,⟨⟨Z469,(R u96 Z3303 96),Z469,Z469⟩,⟨(R u71 Z1142 71),Z3939,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1834 100),Z2476⟩,⟨⟨(R Z601 u5 5),Z3458,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1317 u92 92) u122 122),Z4015,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u71 Z2003 71),Z2626⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2813,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z811 1),Z3708,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1519 96),Z4136,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2256⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z999 u92 92),Z3877,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u65 Z1676 65),Z2389⟩,⟨⟨Z500,Z3324,Z500,Z500⟩,⟨(R u96 Z1191 96),Z3959,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1879,(R Z2511 u53 53)⟩,⟨⟨Z633,Z3508,Z633,Z633⟩,⟨(R Z1348 u59 59),Z4034,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2061,Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z2844 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z892 u81 81),Z3756,(R Z892 u81 81),(R Z892 u81 81)⟩,⟨(R Z1556 u32 32),(R Z4155 u60 60),(R Z1556 u32 32),(R Z1556 u32 32)⟩,Z2289⟩,⟨⟨(R u65 Z396 65),(R (R Z3209 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3901,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,Z2415⟩,⟨⟨Z527,Z3376,Z527,Z527⟩,⟨(R u57 Z1231 57),Z3977,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),Z2560⟩,⟨⟨(R u70 Z677 70),Z3559,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4055,Z1428,Z1428⟩,(R u121 Z2102 121),Z2691⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2881 u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z924,Z3784,Z924,Z924⟩,Z1576,(R Z2326 u125 125)⟩,⟨⟨Z434,(R (R Z3260 u123 123) u125 125),Z434,Z434⟩,⟨(R u70 Z1100 70),Z3921,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1775 100),Z2435⟩,⟨⟨Z558,Z3417,Z558,Z558⟩,⟨Z1274,Z3997,Z1274,Z1274⟩,(R u7 Z1967 7),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3589,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1459,Z4075,Z1459,Z1459⟩,(R Z2164 u122 122),(R (R u117 Z2751 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u117 Z2788 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z775 96),Z3645,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1502 u32 32),Z4122,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2214⟩,⟨⟨(R u71 Z302 71),Z2911,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z973,Z3837,Z973,Z973⟩,Z1640,Z2377⟩,⟨⟨Z474,Z3307,Z474,Z474⟩,⟨(R u71 Z1150 71),Z3943,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1840 100),Z2482⟩,⟨⟨Z610,Z3470,Z610,Z610⟩,⟨(R (R Z1321 u92 92) u122 122),Z4021,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2019,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z849,Z3715,Z849,Z849⟩,⟨Z1525,Z4140,Z1525,Z1525⟩,(R u100 Z2260 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z3881,Z1004,Z1004⟩,(R u65 Z1685 65),Z2394⟩,⟨⟨Z506,Z3331,Z506,Z506⟩,⟨(R u96 Z1198 96),Z3963,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u117 Z1884 117),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u6 Z644 6),Z3515,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u92 92) u123 123),Z4040,(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,(R u57 Z2072 57),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2849,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z898,Z3760,Z898,Z898⟩,⟨(R u96 Z1562 96),Z4163,(R u96 Z1562 96),(R u96 Z1562 96)⟩,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3905,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1731 100),Z2420⟩,⟨⟨Z532,Z3384,Z532,Z532⟩,⟨Z1237,Z3981,Z1237,Z1237⟩,(R u70 Z1940 70),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3568,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1436,(R Z4060 u60 60),Z1436,Z1436⟩,(R u121 Z2109 121),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2886,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,Z3792,Z942,Z942⟩,(R u96 Z1615 96),Z2357⟩,⟨⟨Z443,Z3291,Z443,Z443⟩,⟨Z1110,Z3925,Z1110,Z1110⟩,Z1783,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z575,Z3427,Z575,Z575⟩,⟨Z1281,Z4001,Z1281,Z1281⟩,(R u7 Z1974 7),Z2600⟩,⟨⟨(R u71 Z726 71),Z3596,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1466,Z4081,Z1466,Z1466⟩,(R Z2168 u122 122),Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2793,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z787,Z3665,Z787,Z787⟩,⟨(R u96 Z1510 96),Z4126,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z977,Z3854,Z977,Z977⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨Z481,Z3311,Z481,Z481⟩,⟨(R u71 Z1156 71),Z3947,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1847 100),Z2486⟩,⟨⟨Z618,Z3481,Z618,Z618⟩,⟨Z1330,Z4025,Z1330,Z1330⟩,(R u100 Z2038 100),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z88,(R u117 Z2835 117),Z88,Z88⟩,⟨Z860,Z3721,Z860,Z860⟩,⟨Z1545,Z4145,Z1545,Z1545⟩,(R u100 Z2264 100)⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3885,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1699,Z2401⟩,⟨⟨Z513,Z3339,Z513,Z513⟩,⟨(R u96 Z1207 96),Z3967,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u117 Z1892 117),Z2544⟩,⟨⟨(R u70 Z661 70),Z3522,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1374 u123 123),(R Z4045 u60 60),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2080 57),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2860,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z903,Z3767,Z903,Z903⟩,⟨(R u96 Z1566 96),Z4167,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2306⟩,⟨⟨(R u65 Z412 65),(R (R Z3236 u59 59) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1079,Z3909,Z1079,Z1079⟩,Z1746,Z2425⟩,⟨⟨(R Z549 u44 44),Z3390,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1255 121),Z3985,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1947 70),Z2571⟩,⟨⟨(R u7 Z697 7),Z3574,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1450 u61 61),Z4066,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2892,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3820,Z951,Z951⟩,(R u96 Z1622 96),Z2361⟩,⟨⟨Z453,Z3295,Z453,Z453⟩,⟨(R u7 Z1122 7),Z3931,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,Z2464⟩,⟨⟨(R Z579 u92 92),Z3436,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R Z1292 u58 58),Z4007,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2610⟩,⟨⟨(R u71 Z732 71),Z3610,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1477 u125 125),Z4086,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2183,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z802 1),Z3690,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1514,Z4131,Z1514,Z1514⟩,Z2252⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,Z3873,Z984,Z984⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z493,Z3320,Z493,Z493⟩,⟨Z1176,Z3951,Z1176,Z1176⟩,(R u100 Z1851 100),(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),Z4030,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u100 Z2048 100),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3735,Z882,Z882⟩,⟨Z1550,(R Z4150 u60 60),Z1550,Z1550⟩,Z2268⟩,⟨⟨(R u1 Z382 1),Z3204,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1045 117),Z3897,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1716 u36 36),Z2411⟩,⟨⟨Z522,Z3353,Z522,Z522⟩,⟨(R u57 Z1223 57),(R Z3973 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2551⟩,⟨⟨(R u70 Z670 70),Z3545,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4049,Z1389,Z1389⟩,(R u121 Z2093 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2866,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z913,Z3778,Z913,Z913⟩,Z1571,Z2317⟩,⟨⟨Z425,Z3247,Z425,Z425⟩,⟨(R u70 Z1093 70),Z3917,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),Z2431⟩,⟨⟨(R Z553 u44 44),Z3410,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,Z3993,Z1269,Z1269⟩,Z1952,Z2586⟩,⟨⟨(R u7 Z704 7),Z3579,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1454 u61 61),Z4070,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2154,(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2900,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z3826,Z957,Z957⟩,(R u96 Z1629 96),Z2366⟩,⟨⟨Z460,(R u96 Z3299 96),Z460,Z460⟩,⟨(R u7 Z1129 7),Z3935,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1830 100),Z2470⟩,⟨⟨Z590,Z3443,Z590,Z590⟩,⟨Z1300,Z4011,Z1300,Z1300⟩,(R u71 Z1997 71),(R Z2618 u59 59)⟩,⟨⟨Z746,Z3620,Z746,Z746⟩,⟨Z1481,Z4113,Z1481,Z1481⟩,(R Z2192 u44 44),(R u117 Z2780 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u117 Z2785 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z769,Z3641,Z769,Z769⟩,⟨Z1491,Z4119,Z1491,Z1491⟩,Z2200⟩,⟨⟨(R u7 Z297 7),Z2908,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z966,Z3831,Z966,Z966⟩,(R u96 Z1637 96),Z2372⟩,⟨⟨Z471,Z3304,Z471,Z471⟩,⟨(R u71 Z1144 71),Z3940,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1836 100),Z2477⟩,⟨⟨(R Z602 u5 5),Z3463,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1318 u92 92) u122 122),Z4016,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u71 Z2004 71),Z2636⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2814,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z814,Z3710,Z814,Z814⟩,⟨(R u96 Z1520 96),(R Z4137 u60 60),(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R u100 Z2257 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1001 u92 92),Z3878,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z501,Z3325,Z501,Z501⟩,⟨Z1193,Z3960,Z1193,Z1193⟩,Z1880,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z635 6),Z3509,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1359,Z4037,Z1359,Z1359⟩,Z2064,(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z141,(R u117 Z2845 117),Z141,Z141⟩,⟨(R Z894 u81 81),Z3757,(R Z894 u81 81),(R Z894 u81 81)⟩,⟨(R Z1558 u32 32),Z4156,(R Z1558 u32 32),(R Z1558 u32 32)⟩,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u65 Z399 65),(R Z3210 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3902,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2416⟩,⟨⟨Z528,Z3378,Z528,Z528⟩,⟨(R u57 Z1232 57),Z3978,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1924 6),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3563,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1429,Z4056,Z1429,Z1429⟩,(R u121 Z2104 121),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2883 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3786,Z929,Z929⟩,Z1578,(R Z2327 u125 125)⟩,⟨⟨Z437,(R Z3261 u125 125),Z437,Z437⟩,⟨(R u70 Z1102 70),Z3922,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1777 100),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z560,Z3422,Z560,Z560⟩,⟨Z1275,Z3998,Z1275,Z1275⟩,(R u7 Z1968 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3591,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1460,Z4076,Z1460,Z1460⟩,Z2165,(R (R u117 Z2752 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2790,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z777 96),Z3651,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1505 u32 32),Z4123,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2926 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z974,Z3839,Z974,Z974⟩,(R u1 Z1644 1),Z2378⟩,⟨⟨Z477,(R u96 Z3308 96),Z477,Z477⟩,⟨(R u71 Z1152 71),Z3944,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1841 100),Z2483⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨Z1322,Z4022,Z1322,Z1322⟩,Z2025,Z2643⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2829 u53 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z3716,Z854,Z854⟩,⟨Z1526,Z4141,Z1526,Z1526⟩,Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1006,Z3882,Z1006,Z1006⟩,Z1687,Z2396⟩,⟨⟨Z507,Z3333,Z507,Z507⟩,⟨(R u96 Z1200 96),Z3964,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u117 Z1886 117),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z647 6),Z3517,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1371 u92 92) u123 123),Z4041,(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,(R u57 Z2074 57),Z2680⟩⟩,⟨⟨⟨Z188,Z2850,Z188,Z188⟩,⟨Z899,Z3761,Z899,Z899⟩,⟨(R u96 Z1563 96),Z4164,(R u96 Z1563 96),(R u96 Z1563 96)⟩,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z3906,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),Z2421⟩,⟨⟨Z533,Z3385,Z533,Z533⟩,⟨(R u121 Z1246 121),Z3982,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1941 70),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3569,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1440,Z4061,Z1440,Z1440⟩,Z2117,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2887,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z945 u81 81),Z3793,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u96 Z1616 96),Z2358⟩,⟨⟨Z448,Z3292,Z448,Z448⟩,⟨(R u7 Z1116 7),Z3926,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z576 u92 92),Z3432,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1283,Z4002,Z1283,Z1283⟩,(R u7 Z1976 7),Z2601⟩,⟨⟨(R u71 Z727 71),Z3598,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1468,Z4082,Z1468,Z1468⟩,(R Z2169 u122 122),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),Z3666,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1511 96),Z4128,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z311 71),(R u121 Z2942 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z3861,Z978,Z978⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z484,Z3317,Z484,Z484⟩,⟨Z1158,Z3948,Z1158,Z1158⟩,(R u100 Z1848 100),Z2487⟩,⟨⟨Z619,Z3483,Z619,Z619⟩,⟨Z1334,Z4026,Z1334,Z1334⟩,(R u100 Z2042 100),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2836 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z3722,Z863,Z863⟩,⟨Z1546,Z4146,Z1546,Z1546⟩,Z2265⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3886,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1701,Z2404⟩,⟨⟨Z516,Z3341,Z516,Z516⟩,⟨Z1212,Z3968,Z1212,Z1212⟩,(R u117 Z1895 117),Z2545⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1377,Z4046,Z1377,Z1377⟩,(R u57 Z2081 57),Z2684⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2862,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z905,Z3773,Z905,Z905⟩,(R u96 Z1567 96),Z2307⟩,⟨⟨Z417,(R (R Z3237 u59 59) u61 61),Z417,Z417⟩,⟨(R u70 Z1086 70),Z3910,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1758,Z2427⟩,⟨⟨(R Z550 u44 44),Z3401,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1258 121),Z3986,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1949 70),Z2579⟩,⟨⟨(R u7 Z700 7),Z3575,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1451 u61 61),Z4067,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2141 u44 44) u58 58),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2896,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3823,Z952,Z952⟩,(R u96 Z1623 96),Z2362⟩,⟨⟨Z454,Z3296,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3932,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1826 100),Z2467⟩,⟨⟨Z580,Z3437,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4008,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2613⟩,⟨⟨Z735,Z3611,Z735,Z735⟩,⟨(R Z1478 u125 125),(R Z4087 u60 60),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2185,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z804 1),Z3696,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1516,Z4132,Z1516,Z1516⟩,Z2253⟩,⟨⟨Z315,Z3095,Z315,Z315⟩,⟨Z989,Z3874,Z989,Z989⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z495,Z3321,Z495,Z495⟩,⟨(R Z1184 u32 32),Z3952,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3500,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4031,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u100 Z2049 100),Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3737,Z884,Z884⟩,⟨Z1552,Z4151,Z1552,Z1552⟩,(R u100 Z2269 100)⟩,⟨⟨(R u1 Z383 1),(R (R Z3205 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3898,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u100 Z1720 100),Z2412⟩,⟨⟨Z524,Z3372,Z524,Z524⟩,⟨(R u57 Z1225 57),(R Z3974 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),Z2553⟩,⟨⟨(R u70 Z673 70),Z3546,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1398 u32 32) u60 60),Z4052,(R (R Z1398 u32 32) u60 60),(R (R Z1398 u32 32) u60 60)⟩,(R u121 Z2096 121),Z2688⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2869,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z916,Z3780,Z916,Z916⟩,Z1572,Z2320⟩,⟨⟨Z428,Z3257,Z428,Z428⟩,⟨(R u70 Z1095 70),Z3918,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u36 36),Z2432⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨Z1270,Z3994,Z1270,Z1270⟩,Z1958,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3581,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1455,Z4071,Z1455,Z1455⟩,Z2156,(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2901,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z959,Z3827,Z959,Z959⟩,(R u96 Z1633 96),Z2367⟩,⟨⟨Z463,(R u96 Z3300 96),Z463,Z463⟩,⟨(R u7 Z1130 7),Z3936,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1831 100),Z2471⟩,⟨⟨Z592,Z3445,Z592,Z592⟩,⟨Z1301,Z4012,Z1301,Z1301⟩,(R u71 Z1999 71),(R Z2619 u59 59)⟩,⟨⟨Z752,Z3632,Z752,Z752⟩,⟨Z1486,Z4114,Z1486,Z1486⟩,(R (R Z2193 u44 44) u59 59),(R u117 Z2781 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z2786 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z771 96),Z3642,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1499,(R Z4120 u60 60),Z1499,Z1499⟩,Z2201⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2909,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z969,Z3833,Z969,Z969⟩,(R u96 (R Z1638 u92 92) 96),Z2374⟩,⟨⟨Z472,(R u96 Z3305 96),Z472,Z472⟩,⟨(R u71 Z1146 71),Z3941,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1837 100),Z2478⟩,⟨⟨(R Z604 u5 5),Z3465,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1319 u92 92) u122 122),Z4017,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2005,Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2815,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3712,Z845,Z845⟩,⟨(R u96 Z1522 96),Z4138,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R u100 Z2258 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3103 u92 92) u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1002 u92 92),Z3879,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u65 Z1681 65),Z2392⟩,⟨⟨Z503,Z3327,Z503,Z503⟩,⟨(R u96 Z1194 96),Z3961,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u117 Z1881 117),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u6 Z638 6),Z3510,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1362,Z4038,Z1362,Z1362⟩,(R u57 Z2067 57),Z2677⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u117 Z2846 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z895 u81 81),Z3758,(R Z895 u81 81),(R Z895 u81 81)⟩,⟨(R Z1559 u32 32),Z4157,(R Z1559 u32 32),(R Z1559 u32 32)⟩,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u65 Z402 65),Z3211,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3903,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2418⟩,⟨⟨Z529,Z3380,Z529,Z529⟩,⟨(R u57 Z1234 57),Z3979,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),(R Z2563 u58 58)⟩,⟨⟨Z682,Z3564,Z682,Z682⟩,⟨Z1431,Z4057,Z1431,Z1431⟩,(R u121 Z2106 121),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2884 u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z3787,Z931,Z931⟩,Z1579,(R Z2328 u125 125)⟩,⟨⟨Z440,(R Z3262 u123 123),Z440,Z440⟩,⟨(R u70 Z1103 70),Z3923,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1778 100),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z566,Z3424,Z566,Z566⟩,⟨Z1277,Z3999,Z1277,Z1277⟩,(R u7 Z1971 7),Z2594⟩,⟨⟨(R u71 Z721 71),Z3593,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4079,Z1462,Z1462⟩,(R Z2166 u122 122),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2791,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z781 96),Z3661,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1508 96),Z4124,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2927 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z975,Z3840,Z975,Z975⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨Z478,(R u96 Z3309 96),Z478,Z478⟩,⟨(R u71 Z1153 71),Z3945,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1842 100),Z2484⟩,⟨⟨Z613,Z3473,Z613,Z613⟩,⟨Z1325,Z4023,Z1325,Z1325⟩,(R Z2033 u36 36),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2833 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3718,Z856,Z856⟩,⟨Z1532,Z4143,Z1532,Z1532⟩,Z2262⟩,⟨⟨Z368,(R (R (R Z3180 u58 58) u61 61) u64 64),Z368,Z368⟩,⟨Z1009,Z3883,Z1009,Z1009⟩,Z1693,Z2398⟩,⟨⟨Z510,Z3335,Z510,Z510⟩,⟨Z1202,Z3965,Z1202,Z1202⟩,Z1889,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1372 u92 92) u123 123),Z4042,(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,(R u57 Z2076 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2857,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3762,Z900,Z900⟩,⟨(R u96 Z1564 96),(R Z4165 u60 60),(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2303⟩,⟨⟨(R u65 Z409 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z3907,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2422⟩,⟨⟨Z539,Z3386,Z539,Z539⟩,⟨(R u121 Z1249 121),Z3983,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1944 70),Z2568⟩,⟨⟨(R u7 Z694 7),Z3570,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1442,Z4062,Z1442,Z1442⟩,Z2126,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2888,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z947 u81 81),Z3816,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u96 Z1617 96),Z2359⟩,⟨⟨Z450,Z3293,Z450,Z450⟩,⟨(R u7 Z1118 7),Z3927,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z577 u92 92),Z3433,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1290,Z4003,Z1290,Z1290⟩,(R u7 Z1977 7),Z2604⟩,⟨⟨(R u71 Z729 71),Z3602,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1471,Z4083,Z1471,Z1471⟩,Z2170,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z798 1),Z3670,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1512,(R Z4129 u60 60),Z1512,Z1512⟩,Z2250⟩,⟨⟨(R u71 Z312 71),(R u121 Z2943 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z980,Z3866,Z980,Z980⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨Z1163,Z3949,Z1163,Z1163⟩,(R u100 Z1849 100),Z2488⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨Z1336,Z4028,Z1336,Z1336⟩,(R u100 Z2043 100),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z3724,Z866,Z866⟩,⟨Z1547,Z4147,Z1547,Z1547⟩,(R u100 Z2266 100)⟩,⟨⟨(R u1 Z377 1),Z3198,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1034 117),Z3895,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1710,Z2409⟩,⟨⟨Z519,Z3351,Z519,Z519⟩,⟨Z1216,Z3971,Z1216,Z1216⟩,(R Z1900 u69 69),Z2547⟩,⟨⟨(R u70 Z667 70),Z3531,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1378,Z4047,Z1378,Z1378⟩,(R u57 Z2083 57),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2863,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z907,Z3775,Z907,Z907⟩,(R u96 Z1569 96),Z2311⟩,⟨⟨Z421,Z3245,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2429⟩,⟨⟨(R Z551 u44 44),Z3403,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),Z3987,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),Z2580⟩,⟨⟨(R u7 Z701 7),Z3577,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1452 u61 61),Z4068,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2142 u46 46) u58 58),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2898,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3824,Z953,Z953⟩,(R u96 Z1627 96),Z2363⟩,⟨⟨Z457,(R u96 Z3297 96),Z457,Z457⟩,⟨(R u7 Z1126 7),(R Z3933 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1827 100),Z2468⟩,⟨⟨Z584,Z3439,Z584,Z584⟩,⟨(R Z1294 u58 58),(R Z4009 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),(R Z2615 u59 59)⟩,⟨⟨Z739,Z3612,Z739,Z739⟩,⟨(R Z1479 u125 125),Z4088,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2188,(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2811,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u1 Z806 1),Z3706,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1517,Z4133,Z1517,Z1517⟩,(R u100 Z2254 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,Z3875,Z990,Z990⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z496,Z3322,Z496,Z496⟩,⟨(R Z1187 u32 32),Z3957,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1857,(R u57 Z2502 57)⟩,⟨⟨(R Z631 u69 69),Z3501,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1346 u59 59),Z4032,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2051,(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3739,Z886,Z886⟩,⟨Z1553,Z4152,Z1553,Z1553⟩,Z2272⟩,⟨⟨(R u1 Z385 1),(R (R Z3206 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z3899,Z1057,Z1057⟩,(R u100 Z1721 100),Z2413⟩,⟨⟨Z525,Z3373,Z525,Z525⟩,⟨(R u57 Z1226 57),Z3975,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2554⟩,⟨⟨(R u70 Z674 70),Z3547,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1400 u32 32) u60 60),Z4053,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u121 Z2098 121),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2871,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z919,Z3782,Z919,Z919⟩,Z1573,(R Z2323 u125 125)⟩,⟨⟨Z431,(R (R Z3258 u123 123) u125 125),Z431,Z431⟩,⟨(R u70 Z1097 70),Z3919,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1773 100),Z2433⟩,⟨⟨Z555,Z3413,Z555,Z555⟩,⟨Z1271,Z3995,Z1271,Z1271⟩,(R u7 Z1962 7),(R Z2589 u122 122)⟩,⟨⟨Z709,Z3582,Z709,Z709⟩,⟨Z1456,Z4073,Z1456,Z1456⟩,Z2158,(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2903,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3828,Z962,Z962⟩,(R u96 (R Z1634 u92 92) 96),Z2368⟩,⟨⟨Z466,Z3301,Z466,Z466⟩,⟨Z1132,Z3937,Z1132,Z1132⟩,(R u100 Z1832 100),Z2473⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,⟨Z1303,Z4013,Z1303,Z1303⟩,(R u71 Z2000 71),(R Z2620 u59 59)⟩,⟨⟨(R Z760 u32 32),Z3633,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1487,Z4115,Z1487,Z1487⟩,(R (R Z2194 u44 44) u59 59),(R u117 Z2782 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
