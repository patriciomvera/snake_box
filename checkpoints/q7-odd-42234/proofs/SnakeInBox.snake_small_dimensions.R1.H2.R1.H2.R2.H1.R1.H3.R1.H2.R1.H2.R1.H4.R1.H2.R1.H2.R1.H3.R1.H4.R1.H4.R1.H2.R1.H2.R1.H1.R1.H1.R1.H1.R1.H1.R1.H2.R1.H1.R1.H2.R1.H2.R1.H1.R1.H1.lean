import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2461110 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249018097) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 10201653272) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 1558295504352788506)) (node (node (lf 647175) (lf 3211559) (lf 647175) (lf 647175)) (node (lf 1342104577880981547) (lf 117657945423896) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14161584323) (lf 1603336999258325028)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 119861129461846) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 6107586579) (lf 811091))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 1106020) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 121510733455565)) (node (node (lf 270353) (lf 3326257) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 131407143526599)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 1917028) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 132507192090855)) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 1531270608053633044) (lf 141303956185273))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 11275477032) (lf 127005338443943) (lf 127005338443943)) (lf 17248542905) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 136355549880488)) (node (node (lf 10330428900450345598984) (lf 3359079) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93089501971846011145191444) (lf 139654083887216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14966989007) (lf 8855513644349823500462)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 47834326425623) (lf 139104127525053))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 15436226662) (lf 92919941079177) (lf 92919941079177)) (lf 1153025970829394080) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 819272) (lf 11745452199) (lf 11745452199)) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 50029859676187) (lf 3342703) (lf 50029859676187) (lf 50029859676187)) (lf 828761849185206420) (lf 7583965261) (lf 132507192074449)) (node (node (lf 725166411895472272) (lf 15436128358) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860077) (lf 999917878962077846) (lf 140203773386943)))) (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 12080701492) (lf 24741763391523) (lf 24741763391523)) (lf 16980091053) (lf 121510733439179)) (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 15704719384) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 61029808365607)) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (lf 1053962173263995074) (lf 1135037413930401964)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 14295916739) (lf 1859795))) (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 1917063) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 139103053766813)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 138549740404776) (lf 7315267629) (lf 7315267629)) (lf 97926681115943859833552900) (lf 1071984270166999206)) (node (node (lf 963853893275631750) (lf 3375457) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170899) (lf 17046683748) (lf 12148170899) (lf 12148170899)) (lf 15906480325) (lf 140203907735783)) (node (node (lf 14832607389) (lf 3539327) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 119311307530389) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3227925) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 12483436602) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12685090993) (lf 1004422578034032798)) (node (node (lf 12013707411) (lf 3277117) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 130307900334283)) (node (node (lf 119309428007063) (lf 3506535) (lf 119309428007063) (lf 119309428007063)) (lf 11363464594523139899412) (lf 16040714443) (lf 1974385)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 188022327394326) (lf 139104060407996))) (node (node (node (lf 1417361) (lf 3440927) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 16107315312) (lf 97318121808009) (lf 97318121808009)) (lf 4765294659) (lf 15772475619)) (node (node (lf 46732801187861) (lf 3408201) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 16643981384) (lf 16040452263) (lf 16040452263)) (lf 1477224663142137864) (lf 68727060930637)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228325399) (lf 114912791199888) (lf 132507057856689)) (node (node (lf 3422855203) (lf 16107217008) (lf 3422855203) (lf 3422855203)) (lf 11658617006051033448476) (lf 136903762043033) (lf 1153061708313116862)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1105992) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 122610245066907)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 1612345298024710182)) (node (node (lf 2080579607) (lf 3539285) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 14630551642) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 62129856897103)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 14430134419) (lf 2039929))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 16644104312) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 995415378645057692)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 954875284410613892) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 3490145) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 140203907735727)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 119311307415701) (lf 2072701))) (node (node (node (lf 684626317392527492) (lf 3227927) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 14228267092) (lf 26940786647049) (lf 26940786647049)) (lf 17248526513) (lf 2883664)) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 15704997946) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 131407411962027)) (node (node (lf 119309428007061) (lf 3244397) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995749) (lf 8781650092566125297862) (lf 1657386792662171696)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 122610110881943) (lf 210015244632126))) (node (node (node (lf 1679493) (lf 3359011) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 15772442787)) (node (node (lf 99516071190675) (lf 3539273) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688745) (lf 119860995244116) (lf 62125695688745) (lf 62125695688745)) (lf 113813212455107) (lf 13429734148748914294828)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 5839167571) (lf 141303419314353)) (node (node (lf 87650737709102135901454371) (lf 16912523388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107381) (lf 1117012018962530456) (lf 141304359002353)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 14362402902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 999920078253867162)) (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 116559507521576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 128108608643271)) (node (node (lf 5838659603) (lf 3473751) (lf 5838659603) (lf 5838659603)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 69826438291535)) (node (node (lf 10537361557) (lf 3506557) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 1744981) (lf 25233924152))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 17046757502) (lf 6912598055) (lf 6912598055)) (lf 12819341473) (lf 122610245099727)) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 136905372803241)) (node (node (lf 31337759301641) (lf 3424613) (lf 31337759301641) (lf 31337759301641)) (node (lf 33538930286629) (lf 16913350780) (lf 33538930286629) (lf 33538930286629)) (lf 7449731147) (lf 140203773485263)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 208915598770236))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 14630920282) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17248428193) (lf 23622975520)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 1035945575865442438) (lf 1071986469458690218)) (node (node (lf 7969822186296669536392) (lf 3211631) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 62127843434569) (lf 132507192107241)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 122609976533143) (lf 210015244632126))) (node (node (node (lf 918828892453732484) (lf 3522851) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644392003) (lf 55531981545509)) (node (node (lf 117110136283283) (lf 3260747) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914660876304) (lf 131955623329876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129206375243971) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103722518) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 15235063971) (lf 1187847) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 190221619183690) (lf 17249067249))))) (node (node (node (node (node (lf 286725) (lf 1157564759124410608) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 11274616839) (lf 15235113123) (lf 15235113123)) (lf 12685058221) (lf 122610379350227)) (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 15235326147) (lf 13134568224772871192612)) (node (node (lf 6641530511650192507012) (lf 3162451) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 14362116182) (lf 132503030849705) (lf 132503030849705)) (lf 129207314768067) (lf 1135039063399416012)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639541) (lf 102157552558725185994768402) (lf 811059))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 774711505958748292) (lf 15435874311) (lf 774711505958748292) (lf 774711505958748292)) (lf 11732696719070832476190) (lf 139103053766869)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 15704850472) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 131407143526567)) (node (node (lf 118208171548823) (lf 3440987) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 16107044964) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 140203907735787)) (node (node (lf 14832378013) (lf 3441023) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 1531270608053633044) (lf 141303956054201))) (node (node (node (lf 1237127) (lf 3358995) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 12080021521) (lf 127005338427555) (lf 127005338427555)) (lf 12819243169) (lf 140202699579599)) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 131407546245347)) (node (node (lf 10330428900450345582600) (lf 3408231) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608782372) (lf 138555109113976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040730831) (lf 9372026984762365821102)) (node (node (lf 14966595743) (lf 12080021509) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 188022327492678) (lf 140754468831452))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 1916945) (lf 128104447402149) (lf 128104447402149)) (lf 1153025970560958624) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 15435874376) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 68727060930661)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 7583965257) (lf 132507192074417)) (node (node (lf 1335331) (lf 1916933) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 999917328870719638) (lf 140754603065566)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 16980091037) (lf 121510733439131)) (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 131951596797976) (lf 129205167038635) (lf 129205167038635)) (lf 14161633475) (lf 56631493189671)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 136353804124246) (lf 16174686381) (lf 16174686381)) (lf 1679437) (lf 1135039063399170220)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 14295916691) (lf 1859763))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 16107044871) (lf 2751782947) (lf 2751782947)) (lf 17114325167) (lf 139103053717709)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 139649252048936) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 8781695141208057757862)) (node (node (lf 963857191877664902) (lf 3408225) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550824099) (lf 15705358438) (lf 12550824099) (lf 12550824099)) (lf 15906611405) (lf 132507192058063)) (node (node (lf 8117414157133615939732) (lf 57349) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 121510330785941) (lf 140754200232120))) (node (node (node (lf 79790579942186610048679940) (lf 3277077) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 589841) (lf 1384489) (lf 1384489)) (lf 12685090977) (lf 1144036915530088606)) (node (node (lf 14161191059) (lf 3309885) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 130307900334251)) (node (node (lf 88520954912905) (lf 3539303) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 14966972615) (lf 62129856946257)) (node (node (lf 12819095703) (lf 589829) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 122610110882003) (lf 1153060608667254972))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 16643981329) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 15504007363)) (node (node (lf 83417800140907063963435012) (lf 3424585) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 16912449608) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825524759) (lf 131955422773392) (lf 141303419347121)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 11658900734477227950124) (lf 136903762026649) (lf 1153061708313116862)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122610245001371)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 1612349146650951718)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (node (lf 434227) (lf 126458467762266) (lf 434227) (lf 434227)) (lf 5436448837) (lf 62129856897071)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 11511308765289616048152) (lf 14698569923) (lf 3080313))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 16912449543) (lf 6912548903) (lf 6912548903)) (lf 1144019321196232862) (lf 1135028616763703452)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 116561924366468) (lf 136905372803303)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834789) (lf 139653412798566) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 140203773485287)) (node (node (lf 4228128799) (lf 139269) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 121510330671253) (lf 25502392428))) (node (node (node (lf 756683911430455428) (lf 3375385) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89462576903014139050622984) (lf 14362001425) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248526497) (lf 23622975520)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 131953878499386) (lf 4228243495) (lf 4228243495)) (lf 963883583311200390) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 3309933) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995733) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 119311441649815) (lf 25636626494))) (node (node (node (lf 1417373) (lf 3391779) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 1053968771877191842)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 14227898452) (lf 62125695672361) (lf 62125695672361)) (lf 120410416455883) (lf 13429788193594314162220)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103820838) (lf 6107603027) (lf 132506789224625)) (node (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (lf 12685107373) (lf 136354006220952) (lf 17249067261)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3211569) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 117659019165736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 131407277777095)) (node (node (lf 5838725143) (lf 3490135) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 138553095848026) (lf 483379) (lf 483379)) (lf 13758980293) (lf 69826438291503)) (node (node (lf 12684861595) (lf 3539325) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 46734814781461) (lf 25233924152))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 10200743953) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248542909) (lf 140202699612375)) (node (node (lf 3422740499) (lf 3211577) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 15704948788) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 136355549880550)) (node (node (lf 18143619751945) (lf 3457381) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538930286613) (lf 17047568510) (lf 33538930286613) (lf 33538930286613)) (lf 7449731143) (lf 140203773485231)) (node (node (lf 10551816850933027127318) (lf 10200743941) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 105016045559987) (lf 990909030104334484) (lf 208915598770236))) (node (node (node (lf 237573) (lf 3490073) (lf 237573) (lf 237573)) (node (lf 10920724719606218145800) (lf 819217) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 855787295642878112) (lf 23622975520)) (node (node (lf 29138736029715) (lf 3293509) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 14227767368) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 3244399) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 6936804533563976614036) (lf 7583965263) (lf 141303419363565)) (node (node (lf 10805829789) (lf 819205) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 999917878962176198) (lf 141304358887647))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97322144410151951708749891) (lf 59930162274341)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 5839151171) (lf 9445818464107209818288)) (node (node (lf 11476983971) (lf 1105937) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 190221619183642) (lf 141304224751857))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 11275395112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 122610379350219)) (node (node (lf 647199) (lf 3375401) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 10201366552) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 1603340847750348836)) (node (node (lf 7822122132367603810436) (lf 3277139) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686383) (lf 126458199326806) (lf 16174686383) (lf 16174686383)) (lf 981897982156300482) (lf 1135039063399415980)) (node (node (lf 981886983952621714) (lf 3473785) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825541145) (lf 14430150867) (lf 679987))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 810740302977712260) (lf 15436144742) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819325103) (lf 121510733455517)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 131952670539816) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 131407143297191)) (node (node (lf 118208171532435) (lf 3490139) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 16643981412) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 132507192090831)) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 186922681532436) (lf 136904835801273))) (node (node (node (lf 1368199) (lf 3178773) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 12080783412) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248542897) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3178813) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 12482838586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 131407546245323)) (node (node (lf 88520954929301) (lf 3424615) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782356) (lf 139654620758136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13893198023) (lf 9372026984762097385646)) (node (node (lf 10671579287) (lf 12080685108) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 188022327492630) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 1917073) (lf 128104984289447) (lf 128104984289447)) (lf 1153024871049330848) (lf 6913024067)) (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 1917000) (lf 16040452267) (lf 16040452267)) (lf 1477220814650114056) (lf 62129722662989)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 101553901283135817486237712) (lf 141303419347177)) (node (node (lf 2617548835) (lf 1917061) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 136903762043093) (lf 140754603065534)))) (node (node (node (node (lf 548899) (lf 3227907) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 12483354682) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 121510733373595)) (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 15235375299) (lf 1612349146651181126)) (node (node (lf 1677910035) (lf 3473749) (lf 1677910035) (lf 1677910035)) (node (lf 16174686377) (lf 138552827412566) (lf 16174686377) (lf 16174686377)) (lf 5436448843) (lf 1957999)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 14698602707) (lf 1728691))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 16107233392) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 139103053717661)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 102266661453876) (lf 7315234853) (lf 7315234853)) (lf 112163408068740) (lf 1044962122311188646)) (node (node (lf 963857191810515078) (lf 3440993) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824083) (lf 131956831289446) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 132507192058031)) (node (node (lf 1302559) (lf 1105925) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 121510599237829) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 1187912) (lf 26940786663461) (lf 26940786663461)) (lf 17248526521) (lf 1144036915530023070)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 12483067962) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 130307900137643)) (node (node (lf 119307817394325) (lf 3178861) (lf 119307817394325) (lf 119307817394325)) (lf 101716973740197) (lf 16040714439) (lf 62129856716849)) (node (node (lf 14966579351) (lf 1089608) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 119311441748167) (lf 2089087))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 16644186232) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 15504007331)) (node (node (lf 83418980732527781374738436) (lf 3457353) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 17046683720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486230763086635074) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 3506545) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 131955422757008) (lf 132507057660081)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227950108) (lf 136354006221012) (lf 140203706269886)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 14228185172) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 120410684874907)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 13208364209366475784230)) (node (node (lf 5838675991) (lf 3408215) (lf 5838675991) (lf 5838675991)) (node (lf 3959857203) (lf 15705260122) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 69826572574799)) (node (node (lf 10478020867438799962132) (lf 3441021) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12416622761) (lf 14698569875) (lf 25233924152))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 16912539772) (lf 56628003266595) (lf 56628003266595)) (lf 12819341497) (lf 1135028616763637916)) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 132506789404841)) (node (node (lf 18143619768329) (lf 3375461) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661834773) (lf 16108044400) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 131407411994831)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 990910679573217476) (lf 208915598770236))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 14362484822) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248493745) (lf 2883616)) (node (node (lf 14161240211) (lf 3391811) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (lf 1035941177349128326) (lf 129207851638955)) (node (node (lf 7969714099905612644488) (lf 3342701) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 99517816152213) (lf 5436465229) (lf 1657386792661942320)) (node (node (lf 2214846489) (lf 14362386518) (lf 2214846489) (lf 2214846489)) (lf 846779546229620890) (lf 122609976631495) (lf 210015244632126))) (node (node (node (lf 1679517) (lf 3424547) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 59930162520133)) (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215841098488869093392) (lf 126458065109076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103820822) (lf 5704933443) (lf 9445818464107210014928)) (node (node (lf 11476967587) (lf 17046741118) (lf 11476967587) (lf 11476967587)) (lf 12685107357) (lf 136354006204568) (lf 141304358969585)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 990912328639266970)) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 131407277777063)) (node (node (lf 84023517438318590189256710) (lf 3539287) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417827) (lf 139652607492186) (lf 417827) (lf 417827)) (lf 14832738507) (lf 13503521126143398363182)) (node (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 186922681647172) (lf 25233924152))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 10201735192) (lf 96218610196643) (lf 96218610196643)) (lf 12819308721) (lf 122610245099679)) (node (node (lf 5570224147) (lf 3309881) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 131957033582760)) (node (node (lf 31338296188937) (lf 3506533) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339638464533) (lf 136355548954736) (lf 31339638464533) (lf 31339638464533)) (lf 14027448523) (lf 140203773452495)) (node (node (lf 10805829787) (lf 10201636888) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 990910679573102740) (lf 141304224653533))) (node (node (node (lf 368645) (lf 3522841) (lf 368645) (lf 368645)) (node (lf 10920724719606218129416) (lf 1187940) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970829459632) (lf 1859683)) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 14362001480) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 1062978719843958954)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 5436448841) (lf 132507192107185)) (node (node (lf 10805829785) (lf 1089636) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 999917878962176150) (lf 141304358887615))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 10201137176) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 1603340847750594628)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 138552693194836) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 5839151123) (lf 9445818464106941382832)) (node (node (lf 12013854883) (lf 1187975) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 190221619118106) (lf 17249050873))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 12080021511) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 122610379350171)) (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 126454038577176) (lf 102815948431523) (lf 102815948431523)) (lf 14161600707) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3375445) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686313) (lf 15705227350) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 1080994218401956012)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 14698586323) (lf 203416228479026))) (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 1916935) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325087) (lf 139103053766861)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 136350717116456) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 1071984270166999238)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 16912449636) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 132507192090799)) (node (node (lf 14832345237) (lf 3506559) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 121510599237843) (lf 140754200363224))) (node (node (node (lf 1630343) (lf 3195157) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 12482723857) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 17248542881) (lf 1144036915530088654)) (node (node (lf 10403094675) (lf 3195197) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 131407546245291)) (node (node (lf 101715094462613) (lf 3457383) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363446580124630417428) (lf 139654889193596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972619) (lf 9372022478413690945710)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 1540278906820018198) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 3440925) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 16107044881) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 6913024035)) (node (node (lf 46732801155093) (lf 3375433) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 16107044936) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154248) (lf 62129722662957)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 4228325415) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 2885984291) (lf 16107044869) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 119311441764505) (lf 140754602934462)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 589831) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 122610245066955)) (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 8338874188302428700867) (lf 1612349146651181094)) (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855234388183685070992) (lf 139652339056726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5167996997) (lf 69826572574823)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 14430134467) (lf 15168323762))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 16643981319) (lf 3154452519) (lf 3154452519)) (lf 140200551866543) (lf 1135028616763703500)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 12080185396) (lf 7315365933) (lf 7315365933)) (lf 116561454579844) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 837768498751226002) (lf 136354877866086) (lf 837768498751226002) (lf 837768498751226002)) (lf 1695823) (lf 140203907735759)) (node (node (lf 2214846491) (lf 1089543) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 121510599237781) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3211543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 14227767313) (lf 31338833174565) (lf 31338833174565)) (lf 12685025441) (lf 1144036915261587614)) (node (node (lf 12013723795) (lf 3309887) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 127008023044291) (lf 131407411962059)) (node (node (lf 119307280490633) (lf 3195245) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740181) (lf 16040845519) (lf 1657386792662171728)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 122610110881991) (lf 25636626542))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 128104984289417) (lf 16912449553) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 15772442819)) (node (node (lf 86321931657363) (lf 3490121) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 1486237360290627659) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 1728595) (lf 141303419314385)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 119311374647448) (lf 141304359002361)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 999920078253867210)) (node (node (lf 1695903) (lf 3309867) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 11274879016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 131407277777123)) (node (node (lf 2080563219) (lf 3424599) (lf 2080563219) (lf 2080563219)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 69826572574767)) (node (node (lf 10805813403) (lf 3473789) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 8043744303020015894674) (lf 25233924152))) (node (node (node (lf 1105927) (lf 3162383) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 17046683655) (lf 6912532515) (lf 6912532515)) (lf 12819341489) (lf 1135028616360984732)) (node (node (lf 5570207763) (lf 3506487) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 12080414772) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 136904835915945)) (node (node (lf 31338296188951) (lf 3391845) (lf 31338296188951) (lf 31338296188951)) (node (lf 29140480991253) (lf 16644915320) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 131407411994799)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 990910679573217428) (lf 25502392380))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 14630469649) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248493729) (lf 23622975520)) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 138550948364346) (lf 7449600047) (lf 7449600047)) (lf 1035945575395639430) (lf 1071986469458690250)) (node (node (lf 7969822190145161576596) (lf 3162479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 5436465225) (lf 1657386792527724592)) (node (node (lf 2214830105) (lf 14630469637) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 118211661586583) (lf 210015244632126))) (node (node (node (lf 1679533) (lf 3457315) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570650179) (lf 59930162520101)) (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 15705210964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120410282221763) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 1396146674166186006) (lf 5704933395) (lf 9445818464107210014896)) (node (node (lf 12013838499) (lf 139271) (lf 12013838499) (lf 12013838499)) (lf 16980091067) (lf 1794139) (lf 17249067257)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 819207) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 999919527894007962)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 11275108392) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 87421443301523) (lf 3359067) (lf 87421443301523) (lf 87421443301523)) (node (lf 417811) (lf 15435874404) (lf 417811) (lf 417811)) (lf 15906480331) (lf 13503584177088541343790)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 186922681647124) (lf 141303956185305))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 11274616849) (lf 127004935774371) (lf 127004935774371)) (lf 12819308705) (lf 140202699612367)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 136355080093864)) (node (node (lf 10330428896601853558792) (lf 3539301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 138554572243056) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 140203773452463)) (node (node (lf 10805829783) (lf 11274616837) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 1761367) (lf 141304224522429))) (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 15435874321) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970829459616) (lf 6913040483)) (node (node (lf 29139004465171) (lf 3162439) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 14630469704) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 1071985919098699946)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 62127843418185) (lf 141303419363561)) (node (node (lf 10805813401) (lf 15435874309) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 972895731106496662) (lf 141304358756543))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 1342097980676988962) (lf 116558433779736) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13624713411) (lf 1603340847750594596)) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 139652204838996) (lf 132503030849709) (lf 132503030849709)) (lf 129206509461699) (lf 139104396091597)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 6107586627) (lf 9445818463007429755056)) (node (node (lf 15235080355) (lf 10200743943) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 1558295504352788506) (lf 17249050865))))))
set_option maxRecDepth 524288 in
private def p2461110 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x163431d86190c3e178c0e887ed090a14742a28b870a0d32a61ca81d31956117c2038ca89963329c3cc4caf92fe32b64c9899099571fcc654c79713de329e4bf8c97903226443db4c5b93a6325c4f58005026e042c62d4ca58bca1eb264dc5e50f55301e0168029180d316e62d89bf19360dcc3c1802d0056009c12c8887103224dc34089da993700ac0138c75915e208c64d4c6d87321ea2630c5850bbd316e63689c3005a00a40138c5b13be1adc1ce8c550f5217944e789cb100231844f34c6d805600a4189834706e62dc44514c5b874631b43c18c5b0d72276c4e58c7513cd328e2148b6698db00b4014837318da22bc2f28823139e241c2d24ca1926e1a3c64fc819128531b64e589db0cbe31b264bc005026e325a64ec02b004e238e47182589937221412c4c998c7a178a64bcc9518931e0c6244c9586e6324e61488ae99230c3423247eb936a26b43f586430c8a026a3f5c9b5135a178c26886a5013610b43f54005822a0012647cbc306853236281861e915b20844564c8b87460c3413c4c898c8a1cc404d4c8799062422642cc571385320e40c8c8192fe1e5a63fc40900f131f6626879698af1e644bf868b932622941a3400593a600144df8229026e0dbc1b8868b13d6315c35c86b71396276c4f389df18f7197c63a4c798b4231de40f890e98eb00b401580270ac631ce27488e9103231c649b868098df1ff43d54c6d805a00ac0138681126a24dc411881912de23a43c384e50ade12d42ef4c6b8b4231a649d896b1219319e1a38c65921e318e49988aa98af04bc4da89ad005a00a401380250746316c4ef8051139609e418689e713b6315c4e18c550bca273c630c56309d2169462fc8e918bb264c4844c5b805a009c3d487f71002272c4f989e718b3158c38784e90fa231144734c57805a00ac0148027068e22944548819103a23a449d84e50d0212d432e86ac98ab0e743d64c53975622a2628c70f0f3a313e3e88c4d92fa31164cf899c8d1708a43458c4513be276c625c65f187d3116016802713961e644c2881d11da139425a86ad0cba3122345c9bf005a009c62289df0f32261440e88ed139613943458c49987e276a623c6e313b5311601680270d6a272c4f38799130a20744768c438ac613a2620cbf112f930fe016802b0d0230f65e287989877260461cc98312cd30de31d85e2986b12f43464c338cbe1a02618c8ed12d62612441c97b110530be61587a8800b04540024c2d904622fa614c823182f25f43cc4c058fe61f0a600c02b00520d1a471cc1d11150d0627288ef111900166008137036a0dbc1b88233045e305c47189eb139601744d9802d004e00144d58c0505de074c015802917f2239c4748823103222fc4ce88a5185a0ecc1a089c7138630a41f8839908c930b617781d3005600a41ec8c2908ca30ae1cc8347138530a63fb880113e6279c612c7150fa1238e0da8137045e08cc4e58c25101f26cc0168027000a26ac043883b101e238c3ce84c9130e309e27288ef903e23ba612c13717f223b460ec81d130a1e62600c233180206d41678c1c9847170c3ec8c21922e307e4c189a2983b04dc08a8c1698370e6460cc8010f51305e4d9802d0056009c00289ab04ba223440f88ef13962fe427280870992305641d8c1392f6238a608c9cb181f12fc2724c0d8986170a605c79913d530060da82cf022a08cc6004c0991da13944e54c078ae616825e1c79917862292600c05d136600b401380051356272c6008c05810e20dc41d8807101e226447184c909ca23ac40d892d05ee300e2b1865098032fe4475881b125a155c3284bf9805a009c5fc4bff880e11925fec7f317f7101c3e24bf989ca14cc2744bf7862a0f7c1a14bf586260dfc11983470d222fce4518bf1933e25025f7c4a10d012fb632f867e97d706a431a851d0a561b725f4c6e90dd601925e8c51d17a12f9e2c285e50bb92f96098837497b715345ed4be38e7e153404d4be185261b7a5efc23f0d6e1ab25eec7210dbd2f6e175809a97b31fd43f14bd78cda008a5eac51f0c392f4e4cf888497a3147c3e14bcf8f1a0f0c30c4bcd886210bc04d4bcb8b3a12d4248848e97931cbc5e3c7f10fc52f1649b8bc3932625fa5e0c11b02322d825dfc3730d1e2ef645a8bbb92d6251a5dcc807023620dc0434bb781b2167a5dac0cf0f1d2ece21886450fd92ec61e881cf0c312ebe0be8618975b109c1e84bab903a24ea5d4c11506e92e9e250859c974b08cc1b94ba3822a039c5d0c5c50b3e2e7e5c98912973b14ac36b4b9b8d8e1f6c3e24b998cd21e3a5cbc809001d2e56070859e9727208c4834b75801e085c5ba4b918b2a164c0114b8f8c4e01e25c6c40116d52e2e195832d00452e2636c86df0586147c03c4b878e761ce404d4b8590722e0e0328b81901620b25bfc805001d2df633785030db92dee337867100452de60748b77801e2dd60328805131620aa5b9c97d16e3267c4574b6f906e262c47e4b6d92821a325b5c6fd0df601e25b4c5010c7e185a5b3c32507e20f425b2c4190fa12d8e27e848e96c308dc11c8b5f801e021c404898d10712d7641c808696b71ecc5acc81b13292d5e3c3879512de267c4be4b55890611fc36b4b538b1e16440114b51847e1ab25a7c78d0b12162c07f8023169b08741b04b4b81fe16e25a4c031018e06640bf808900f1) (ReplayFast.packedGroup 6 0x270c638825299230e546484253804e00a460489eb071233d40a181d30f2e25f44c28823103a267444587d30056009c20983710832271c1f8846108be0bbc1ca825298e330244f589c313a631c44f787f30ffe101c4f989e707121e5c4d6802512fa208c4ce87d30f9e104c20c870f138e277c4f18325079e19a41498b5396a61e3a638cc0913d60e243cb8985103a23b463889f30ff234b44f34d45805a009c6214d2d805a009c6964d43864a0fc41ae4c4987123122660c233193931c64e187cd004e00a460489eb07121e5c4c3881f10b6050c0e98985103a222c4be8823133a1ec401588030fa6104c1b88419138e0fc46608841872a0c3422d4817810e205c4204c09822a3022608c02d0056304465e88e913be276c40c865f18e135061ef83b49a7f250469ec99f11cd34ee2d289ce9a731e2c36c4ce182fa187a623c9df1a36276a604c9d302160d0409b8c4706fa1ea466c89cb0bca273c0168029004e1694484881911d213a42b189e70d72302266cc37d0f55311e62385e5139e272c605c02d0052200460589e6996b24244c9892a98b300b40138c58988f00b4014880113ce311c4e785a5121220644958654988f00b401385850bbe12d44e5856309ca19645c988ea98130e144df434193a6311c1a085e5139e272c6048c2f805a00a42d24c099212243c40c881f115630ac3d48c2f07323022615c8e9110e00b4015802719c2096465a4c098626270a1a0cc4713a6042c016802b0052309c4e18313181227cc66c83710682273c69c8346868300b401580270b0a177c3d589cb096a0e8c4df834104b1302661389c3062600b401580291812273c1a388ab103e243c60385a113ae15bc31d85dc9813309c4e18313181220744548c2a99b3309c4e1831319b134e64558d37903e243c2d24c098b0a177c25a802d004e3022699c47d09a9311e4e9802d0052311c2f289cf1396200469989e6988f274c085802d00521ff440089ef13ce138c4e785a51216206c4ca8c470f65138e40089e7005a009c2c285df096a272c2b184e311d6206c49686509a6b2e644f14d338ac61694698c909103224ac3284d2f86260d1a696cc43139534ae2b186589a530ff43e44d2782fa0f5a447c4070f8d2086410888e9a4b1c643e7488993062222691c7d31a43311449a4d1f9a2e1eda68ecc6b17dd000608a80009a3700b40158c329a331bfc6774d1796b2229a68acb591215344e3878d118cbe1a32687c65f0d2130460168027197a30444ef4d0d9986273a685c65f0e1e1a3a684ccf1110d341e2a6877c9a0b190c681c73d0fc5340632a8cff8f9e33f6622892899131f9464487e699f7194c67cc53109d933de173809a981716942b1890b0cb62e4e40d892c90c32e4c4ce48558d661e9a002c4b50d1900064e98005036a00a40138c0b06d20dc41b6800110aa218267ac85b19e7207c4c3879699d7196442cc5350f9d2156016802b0052009c0a1885510b2206440e88a5111623b46178259139632d64df84e90d723392639c8c507dd309e1cc87aa800300a4013800110c333ac4f548539326229202dcc7d0f9d000602d89b30052009c00089ab0fee27cc20f841902d221844058839010e32d44ce882310a6050a605c0050052009c6138c7306d60dbc0a1885510b2216c40c881d103e229447689871816272c6708c2f805600a46174ce1805a009c67084e919cb158c4f34c2b805600a461587aa99b300ac01487ab073233644e14c73984e00140af802d0056009c672837d070a0e244df89eb0f5232f435c89df1396276c4f385630cbe31ca678c993126d339601480270286214c41188af06e60c4c18d89c3138e339465189f299df1c0403c4ced87461eb2613c005021600a40138c2713e61fdc4f5838919d71e5c0a18ce9930e339e499885a984f00b40148ce5071227ac3fe880113de279c61389cf0b4a241c484890b1046206440d899d125626543e8865b0e961eca613c02d004e17942c285df096a1f4c4e58c27134d33960148027028633344294ce39036260242fc98b10bd338635986b913be08cc4df4cdf864a0f4266ec98d10c1001608a800499b71b8c5f64cd9868e335e66688a299ab1e5c669cc4d0fa533462e1853b0f9d333e38a87ce999b208c665c99d0fa53326186846284a7094c4df4cc787fa0f42661c02d0052330a662c98517761a3a661c5710b41321640e888a98f718e462dc5010c3d2e1e25585b4800b316c4e98c850826001409b81b502be042c02d89b3005600a4013800113560db463d89df170e27cc20c841f138e05a45b388611386202c1a38839114622940438823103226744438cb5197a330612c89be996b20043e7871513cd2e1e0e9802b0052009c5c389d7196a32fe3fb8cbd8d6e32ee1d187a898f7104c0af805b136600ac0148001135631ec4f98419083e271c0b48861101620e4043871916ce270c1a388a31973208c4ce87ce98f7074c0158029004e1fdc5c389d718f632d64df8cb513860d1c65bc8a51032221c12c4cb58fee00ac01383990f56179412c89cf111e301c410891098f7074c1d18463061a279c4e58c7b13b532166428c5a99571ca43f24c85826e00144f58c9d137e0db44f5802b005232ac6424cb38c561f0a655c9eb0826057c65989f3083232aa659c41302be32a41d68cab96ce271a5c3c9b5135a)) (q (ReplayFast.packedGroup 6 0x127c33e4dc9892a12dc2724dc78af62dfa6e2c0a9014e02244fe80ff06c2054c194812c9b871b843e44dc184661a426dfc5750aee2dda6dec3270652008a6ddc9f9136a027406e80e516ed30e661c88569b57179452684a114a12e5e1be8377062636aa404c98d1011202e405849b172d2e165c280869b730a943ab4db7822a171a6dac11506ed36ce25f8b6d8ac61d3c4b1899f16d936c618983749b5f15c452a4dad81c60d126d5c395148936a6114868e9b4f0c545244da5905601926d1cb5b1301368621484609b3f15c46cec0e70b3d366e250867c96ff201c5bf4d99897e170a6cbc79301ce364e6c989869b2b26646c9cc770b3d364607383449b1f128433e8c690b3931ee2c68c7a9b1b021c38e883f124e257a245c78f0916359c30487c29b17314c33f4d89931623ca6c3c47f0a3612c26c2c5870c3132ce3ff8d8318fe1bfc6594d838f8e1f143168d189b03197c5978721166d35fe3db898f104626745b24d79819e049a63fc40b18fd35a639682430d51359e5e885049abb1f8c3f3842d17b534d62688d349ab3008426786a70d5a1cb41224d3b8a4e12c266cc06900d602b4384877e98c3307438086ff135601e461fc40b0f8d30763e187c5081226aa5dcc38b0092050a5c7cb0f0bca2bfa4d9c58d0c3e185c2f180cd0c5205fa4d5c629171d24de2a4853d0ef901761a08937137e0e1c02e488b880e0d7a02ec341183a30fc4e98937137e272c02e89b30056009c4d5888b11da096412e8bf91a8a0b2417b8bb9113130fe1a089cb0f2600044dd810b005a00a4013897f130a206440e890911da139425a8d3b169f179c630493793962d3c4e98c3f068200b401580271ace1e4c4ef897f130a206440e893711da13a42a98d4513ce0c3435a8d790efd2d3e00089bb169e179c4e78d5d0681327666c897e969f0d045a789c3070632745a7c341021600b40148b4f1ad2273a677c1a30a5633ba5a7cd59000226ec08589b5135a009407f8b4f02ae16dc2dc81a30a4e01e4110840306c935661a0800113760df41cd8d589afb0c3422e4d7b978a1e4a64ecc9d138535e6370868513b535de1108d75860e09ea6aecd5d0f2535a66b485df0ade35ce2d08909103235c64bf87929ad3272c25a8d689adf268c6b6cce30f2530fe1a08793187e0da44e5897d130a208c40e899d11da35144f387f90fa627ca6b4c02d004e35a26b5c96b11d9313e62787929acf359c6074d6989ca359e476881d1ac326143c94c3f868230fc6acc253138534d639586a6993b094c1a04c3f9a6a0d0401680270f3a261440e88ed1ab2272c60784e51a8a277c25a89e70ebe1ad44ed89bf187e327432e8d5f84521ac26accd5f1ab135566438cc29a6b35646aa8341000226ec4d680251abe1e5c4be897f130a208c40c881d133a24244768cc3139e03fc4e58d4513ce303c4ef8d350f121e342c5858906c20d7c0118d6103e627cc39486a89a6b34d419289c71ac61fe44f94d6584520dca6b1c4190fa535863e9841907e2271a607c02d004e303a6afc0011376274c2f389cf06821e5c6aec97f103224246174d5b98ba25fa6accd5506821e5c4bf89811032206c484892d005a00a469d80011376042c07f81571aaf074c32a4d5580020e5c4dd4d4b896a08a43574cf58cba08a43544ce5873e1eaa604c39f0f51138e33486a6868327ac1a084e31811336662e85a4981300044dd8c0919b200b401385eb0bd2273c4e589d319ca330a604c37d0f51138e1a089eb09c633d43fb880113e6279c1bf8c09137d33d61be8001137620044f38d4b13a633d43d64d4b86fa352a6a9c7d31aa31ecc6a7cc45131d352e00089bb181717a43d644e393d60d041be89c309c620044f387f713e61e7c1be80011376042c4da89ad004a302460544e3800226ec3d685e913a6200467a89e6868327ac1a084e29a1b208c4a0869089c700044dd84e313a60e9401680270f521eac68689cb19cb24244868819103a23a449d8ce509d134362f58d0c8d171c8c5ec44e3800226ec2f48d4b0f550d064f583411a96138c4e18001137620044f38cf50f5a1a2c4e54c2b932a1eca1a0c34113d51a2e015802906261a2c6154ce5989233926a6c99f1269352e00083a5137535263e98d479842170a650c983122d138e2718c27000226ec1cf87a90bd63282696cb9f0b8532a64cf891289c7138c00089bb073e042c4da89ad004a20044f38cf50f5a32a4605c9cb00a6056c0ac81d301fe302c4e74cf58bd6273c4e58cc31983158c6984ca98d6e276c4ef89cb1a3633c461544e393a600044dd839f0bd21eac3d6810b09c632864e78c2f1212206461589ca98131adc60489db13be0dc432f870f1942346a638cbf1126931263598c4698131adc4ed89df1a361c3c466c93b0fa220744d24001822a0002463c83d12ba233245fc98d118d203e25f868c8fd7188c3e44001800230244f5838f04a700ac014831318ad00060858c0913d6270c0888c710002094c4f9802700520e2467a814303a604bc3cb897d12fe26144118819103a22fc48488ed185e273c3f58cc1189226fc209839508be0f6465447eb93a6161447681d3136a26b401289df1a5a279c4e5880f00a226fc1ca830d0d6a118c13c842b0fd5203e4768bf9193a08bc4074c4983a60e246608c491a5a26fc4f38c9107b20fc41da89c684a7) (ReplayFast.packedGroup 6 0x26743e98e99082610645b38a489d6b29a4759c6e314b93ac63a286d69d5f38fc04680890c9a181c3028e7f14e229d42f88eab1d5e11042268797011601a44be897f104620644ce89910f9e1f4c3d9870d08321b8452483d107a61e2c19586d7052d3abe2f88eab1c7e39fc5388a750f2e02ac054897d12fe208c40c899d13221f4c3db8ead88260f6422d4eab8152029c1be83830712291451e85e71d5303fc0ae4ea7815602a4231846508260f643e98ea59a9e1eda751c7b31d43353c3e74e9f9b461e5274ec70f1d3735bc3e74e99815602a403480670f9e1f4c386870f08262994530845b0cd21b7c20883c10f1d3a5e5328b9914c13a56656892a9cff17c404680890c461932730c6b7148138fe73f8a6900ce01ac31d86350be238fc7304e938e961942748c41306e53a3e3388be09c7f161404689fd00ce26e43f785e50f561e9c71f8a41074e0e7435b8e8d0bbe34cc26a85b9003e040a746c08913fa01ac4dc8127003e031425685b89c7f179471f824b0fde3a2e35e87a69d131b843e24e8788261f926f9c4b51be538fe3f785e50f560df4534858500ce26e45268a5d0ac6309c1d28a45147a085418980491c7e229440c88e909d2139c24884b50b72177c06281029c7f02ac054806b00d226e41a1834707b203643e284610b721c1c3f084ad08fe2e640108e3e9d0b24ac496881910362294475834709d239ee06c8e7a903b25a440e892f0ca13a0e38687e49d0303e41b14e7f80ce01ac31d86351cfb1fc46fd4e7b892216e273ace2f0f1d373e10a8bec9a9b353445745f180d6019c2f88dcf0c7618c26e7c80514a201ac0338a750c6218143038dcf14d2299473986f5015a02ac73a877b0e1a1c8453087cf133a208c49a897d0f2629b435c87c5149a290452e84070942197c52282150d0139e636883d69cef17a46724e759ce61bd404580690f7e1d7c3fd86db0dae29b4101878b0f260a544be83d11997208c2098cca9ce71bd405680ab0ffe1dfa738c8231cdf25f43c94e6d815a02ac3be87bd0ef139ae05680ab0ff639a6359877c9b9f373c4024e678e1a1f3a6e7cdcf14e93996370867c982b30540434e6397161e3a6e7cdcf1cc329b472fca4d1cbb300c72dcb930f25373e05580a9149a300c4948823133a1f4c20984190ffa373a72cc99d104624a472bcc031499395607383469ca7197c728c2330d1d393e411896f06261e1a64fcc9f12e139361b98e4b934639264c188b29c8f268c722c9831289390e10a834318a62fba720c9a718ee1672719c3830f2d38466c98798979719a436b4ba18dea2992403c0ab01520df45ff480580d6019c31b45f1811a0224327806b00ce18dc044808d0c9218145288a55174238444fe89b91c661e2c7208a6d0be2201c4028329004604b45e58797015602a4053837d02a60d4c3f98464900b29140978a6d0f1627f44dc83830f2e2f2c5c58804979715c44be897f1046206448989091796170a402ca6d148a0e0c0458069052a1e5c4be8805104625045328a5d0dbe1c343998a610cbe08dc3474807974217c40978a5114da29540f18327148a0e0c3cb8805948a15c44fc89b5013a25f44bf89811046206440d8913121224b42e285c30b3a379c058811b08d203a40078805100e21ac0ec86549c83294405480a7011227f403389b912da390400e8327020e04b40a985ee9c831fbc52a8a5d14ca38fc3998e319c62298271fc78b011601a43f286df078e0a5271ec4bf0ac6170c71dc9131c73208c494865092db0e942f7481f921e375440f896c9c6f246c49988b69c6738447158e329c6b05440a480d69c6729845288a5514ba38c67138a4c9c5f007400f86729c5b24544c989709c572e645324e2984662902713c571097e12842e18b9f0b3937ee6fd8a649c432dec5324bd793fa26e43358bd69c03380470ac3890f2d38062b88e009743294452a8e1514da2e842b88e21147a0e24712ce010f2d388e3e084609c4302a4053815b02aa0df406c8e0a9c3f1e5c32a8b939726260270ac08d011201ac0338e150c9e1fbc31b4e159c2a1eaa70ec3d90f6d386e1f884329a5b34b46f34e19842a30ca70acba114aa385470bc39914893856528837d0152029c6e68a3d02aa0e9c06c8a411bce0c4c487881f11560d1c709c21514b937362b88ba29743294404489fd174229b4709812a974329540858ba101b23732709c0a9014e02244fe812d018a0e940ae4dcd821629542b880a9014e02244fe85c51226208c4be812b1b9a05725d0c5711741384603580670c0618c2707cca912f93806700897c9c1b15c47024e0b990e379a704c6dd14c9381e044806701aa0602702c1150b8933ce679891a9c07019c4dc80cb020d380608a8dff9046244c2e24df19be20d12245c08d011601a43f287e30f8a1f0c6ff83bd052a0804101848b0dad37fe046806b0db61b64302848d0a0937f621a87aa9bf702b405587230dea1dea6fcc70d0ef137de1ec83429beb15c42ce4df38e1a1a326f8cca9114537be2ca817e9bdb188c30b4deb8e1a1f8a6f4c39d0f51379e2b8859e9bcb35ec33f4de3978a19fa6f0c06b00ce16bc3184ddf8a0e187a6eec7f10f89376e08a8a3c988712846214dd986360dd25accb591271375e2b1874e9bab158c3ab4dd3897e1a426e8c4130832373e23083f7149137361be87969b97))) (q (q (ReplayFast.packedGroup 6 0x1c343f987e29e6308541a34f2f8fe21ca43f14f2d897e3c9e2e1868d1e4b2eec48c4c29985225026edcddb0ffe3c926edc79b14da3c946ed8dfb14e9376e7358e9a8f371e6c2f88f271bb629d43f18e7f0fc63be4795c7a70f563ca61d186bc9bb73c94793879b0be2376a78cc6b91e3139ae05680ab1cd5376e5ff8a450f560df41898dd10fa6268c4c188b306ea376c0858be714a9374605580a91ba1307e32f870f0f0e1f3c60f89729e4f1ff4792c06700d618d2791c6e31b453c2e05680ab0dc23c2c3bc4f21847e1aa278fc04904b13c7638686d69e3725ac4b44f199c521a3a78bc4bf1e2b158c2704f13864a1e3a788cb8b0529356e3c98d5b0b39318e2c285da921f243c63183449e1f12fc6884f098e1e12fc783cd470f9d3c0e71b837497ff02ac054839917fd3bbe00e80210b2d38565b8890686e30dc43494de186ea2f041b9483b9076021a6d1cda30f2532be6578792900f0e0c4038a4491e7262c47984ec8f3729642f880a9014e019c03586310c6a37847778e1502a617ac1be8a4d14da1e6c53a87991302260c4968c031e0629a23cdc5eb14da29343cd8a691deb3bd4601479b8ffe02b4055879b1302260c4d187cf1cd71c347884e159dde17c451e8e1514da17945268a550af23c1c7848e6b0ff602b40558a61097e170c48d8933134e3c3c788cba10ef53c3e7338a749e1b1e942314e6b9cd63c2e3908a649e1315e453485630ca224b44c189171c093c1e2f28a55149a1fbc3f1870d1df2298425f85c312323c164b589471c471a3432f8a5c9c2b388c53a8a3d0b4e17c47828a691c2a26144c0897d1de625ac4c1899f14aa23b449688af149a178c7558563096a1fcc32d84e70fce04d4766c41308523b32782ce2314ea17c4781c7f11cfe1f8a779c97d133e244c68f4e23949a35b405680ab015224b44d18c030f9e1f4c534870d08261ffc7114eef82163bbc53a8ef313f2027409785e714aa15e42e289151226246c4c9899f1266248449489a70bf6195432887d30f9e06240d7885905ae3c06043883d12ba21bc0ec4ef39dde02244fe8ef302553bfe386877a9de729d42d385e5149a29b477987bf015602a43ff8a69180624b44988983126626044d3879d0fa60df4209845a9de729b404489fd1de635e43c74e239c461dea77eccfd0ca93bde1c787969de729d4085808913fa049c755801d019a3bcc77b8a491df7106418d87d31c960dd277bc78b07ee0f42779c78b01160224034843307ee0f543e286cb052d3bbe2f88eef14923bcc2f28a6d1d563bda77cc73314c93bde08587f30fce0c6c2098eec9deb2e4c3ce4ef394aa15e408585c5149a244c4cf8929180639f45344ef1815602a420984629ddf17c42148e079c0e1f9a776cc9306e93bae4c38ee98cb63b9e49989309db702244fe80ff01f2049a763c4291c0d3aa600f817d1bbd381e3fb85f11c0e299472bc7230fd9381e76d85f10116022403480670fda3b1c1e783d11d520604703801d1cae1e3a754c60b02fa3aa43c74ee5995e1eea763ca6d0fe63b1a771c10b06e93b863c6850316fa0f3430f4ec7864a29141c189fd13722e2c3c685f100d6019c538863514ca140c30f8795079a25fc5be881990321b847634edb8be227f4035806713721efc76d878d17160f0c31a861f1dbf140c5324edb8f7e17c4046806b00ce1fe431b86350b0e3b6a76ec6e30cf93b6e3f6878f1d52007c0be861f07ae1b4c2834ea9811a022c4fe89b917ae2dec3a04e578da20a5a71fc2151481384e05480a7073e17ac7544d1f8af238125f0c56f0f1d208e68f83429037170c3efc9131046263c3db45f19c7e3b6c5368be114d217c4538881b085229247098ed90f6e29141ec83990fbd384e4c888191256395a6edc37d074a376c1ba481b9c7e3b6c53687f7015602a4231846106fa0e641d183d9148a29041898edd132a206c4538e1306853b761ec85f10f6e29c23efc0ab0152116c3ef84649db72f8472fce5f14d13b661ef87b69daf16243c74be19c7e1fe45f04ed18dae1e2c1e84be197c2295471f85f114e202b40558ed114da39fc3bd8ed58f261b846d14ed19cfe3b42769cca912513b4653880ad01561df43bd86b30d721b845308a5d14822934119865f097e1a44767c9411046263c3d94ecd9bb22922765c6e11cfe1dea764c8191d8f26443d94e8d8dbe299273fc72314c917c65f085f1011a0224311864897a71e1c12c8bd312dd38fe5f08c17811a02243274be18be22f847468c17193629b260bcbe11c7e39fc5388a750be23aac60b4e8d97c238fc73f8a7114ea17c41be8e8d182e29b2762c7950dc6368a60bc0ab0152305c411899d0fa6104c2308ec387b232c2641cc8313213a362c285e50f4e3a342ef84b514ba3abe7608eaf1c2d3b064ce89a31046206c4c789450f661b8c53486b90d6629045308ebf8cbe3702746c5e50b0a0e947464ebd97e2263a75dc7830d1d3ae604489fd028e03140934eaf86260df405580a90fa6104c23083a307b229043db8215133622b41a14be19c7e39fc2f88585011a022432686050c0e3abc5f08a6c9d6f1d3c75ac99d1d33267c4b14be194ea29c44008a691d321e841d18be1133a208c4c78eb39d661eca5f0c08b13fa1f3c3e9870d0e1e10645328a61149219a43548be104893a665348a7514e23ad43d9898f1046) (ReplayFast.packedGroup 6 0x29540028a6d0f3616342f8806900ce177408588051d8229143678e211492104476c8995130622cc71f8a751eaa104c7abc7f70fcd3d56189837506fa3cce3fb87aa9c7f292476c8995130622cc18980ab0152022c04487cd083210cc1ba837d08b538863cd85f114aa16342ee85db015602a44dc89fd1716121423e861f0b720f0c1e48eb908b51b3e3cd800514da29c42f88a550b1a177476089b913fa1b3c0908e209173200442a46cf948a0c4c2c685dd0216022c0448069137227f4046806b147a049c1c080cd0d9e29d47998375116222e44c988d3132226a476c87b30f6e1f4452486e107b21c347548e3f1cd93cce046806b1e651b3e2c685dd019a1b3a760c79b100a001453685f114aa16342ee808913fa02340358e13024e35e40668ec114ea1b3e3c78f4b0c3e1b3c7a8c7f70fc53b062c685dd019a02340358ec11e67104c20c8f3314913b062c685db1d823cd64008c269e673aa41eb878f0daa187a760ca71096a3ccc3e883990f5a3b0452e4f3394d216343878f4714c2133c7664e638f0a167a5ebc98311d5001652a8bd71e6629d4538800514d2398c79a8797015a02ac054897f1302264c4c1899113461ecc3db86e107b21dec38688ed0fa1398e5388f351cc600143cb8a6912fe264c4c887b30dc21e6c2c6808b00d226e44fe8f0b14ca1d7c3348e6c9dc7104c7714e639e6a3ccc53a8a710f3616342f88a611ea21e544bf89851302264c4b589831322251c49687b30f6e297415783d90832292420f8421082627e404e89b50cbe1bb47318719010e20e44c6882d00ca3d4e0c886549cc702ac054845b0d1e1a3411984b51482178c1d08e629ea33d440858f3314ea29c43cd858d0be2022c03489b913fa02342f1879712fe26044c9898309aa26444d184890f661f44370870d1cda29927a8ca611e6629d4538879b0b1a022c0348067137227f403586371d561e544bf898112fa264c4c1899f1322268c45787b30f6e1f441bc83750dc20f64386823306220c4c5328a41148a0e54736835f01f22dea711c0f906bd2f5e52a800514d23ccc53a879b0b1a17c471185db0bc62f5c3ff8a751cd6313a788c8d31171388e3cd8f33000a29a42c686a10f3629d42f8808b011a388c38687470dea298425a89fd011a1e4c4c2898112d6260c4a389a30d1a19745b2878f09aa3b845244e2394c212d43cd8793130a25ac4a38f110f7a39ac7114f11811601a44dc89fd011a2994736866f09a939b63c786d70db2140c1008f108d431e6c2c685f1011601a44dc89fd011a01ac26786a10f1e2e2c7a0861f0a0e1bd439086d904020a52350c6990d4239b27a7cbbb0d193d3608585e29e6700145348e7f1e653d2e00f80cd1bbd3cce2f8800514d23ace3fc87e293671e4c4bf899313223aca002c79b000a188c5388eab1d8a2972476c41308c1001653280050f362014476879312fa267c457898512d6251c3c5858d0be2022c04489b913fa2dec4d9843302fa0fdc71fc61f0daa0f524d9c66914c219743cd858d0be226cc2f184b51e6526ce2f88e3e800b1e6c40288ed0f2626044c189a3130a25ac4a38ef10cba17c40448f4b14ea1fb4703870d14ca19a43678a61000a26ca7a5cf470fa13d2636a83d69e8f1c3c7a2ca611e8719a45324ef18f161e6c0458069137227f42098ef114ea106452483f707a20f3c0be820316f60a5a778c4130be23b7e3f987e697af104c05580a9083229241fb845b0292398a476c79b0b1a23b43c785f10f3616342f1810b100a2f5c05580a9011227f41888d7902921e4c4be899f115e3b7c1928a4507060dd420983f708b5381e2f88e069dbf16342f1810b019e27f40448d7902923bc476f89b29de30c444dc89fd1716008c5248327148a0e0c1ba84191de21fcc53a4f418112019c79fc0d302fd23b625a8a510f2626144b588ed149a158c27084a114b93cf607385a49e77007c26781270bc53ce639987e29e0b197c3718d9a9d8f1c3436c4e5f8e1a1d3a5ebcbd714e21e6c2f88e5f1d8e29843c9858d0bb6133c4bf897d1326267c4c888af14ca19a478283831d9a291279bc4a10b493c165328669021626e44fe87b707b23b345228ed9062629241ba8b8b08260f3c73182930242008a766c9b913fa36f43c74ec79cbe042c5eb8a710f3616342f885db1d9a29d479a879512fa3c144cf870d115e1fb43f1841306ea0c6c7638a489e6b019c0358eab0c6d3c1625a8f0513093b3625a80ab01521c3c3c9897f130a26044c9896b130626444a389a30f6e1a4c3e88b6507b208cc2098a491482398c74bc3a108b5397e3cd858d0be217725ebc79b0b1a17c42ee8ecd14ea17c43cd858d0f2625f44cf88af12fe264c48480ab0152022c04489b913fa176c5eb837d070e0e241c18a41147a2914203812108b610cc6a18325043a1e3c244802297af042c3cd858d17ae0dd41888c511d2d2f5e085879b0c4629442c680ab0152104c20c8a4907ee116c731812117ae397c1bb4e63811227f40938d79019a0f425ebc9b913fa04841d08a41046629842678bd71cc53b362f8879b0b1a1e4c4be899f115e177471fc10b1c7d397e4dc89fd06221e14189831b0b3e291452480d907fa1e3c1b1848903f2008a71fc7f30fce201c7664e219c421e3a3cdc06700d61e6c3184ddb9c7e0d1a3cdc79b14da376c72f4f338d1a)) (q (ReplayFast.packedGroup 6 0x199c3474fe98e221c4c463c087118e108a5b7c56516de021a7f3c28b07a53f9614983ce9fc70f447e9845a9fc30c941e74fdf818e0f427eec70f0dc61d443da82ef07b211727edc3f108bd3f6631d87ec9faf16343c74fd587062ac27e9c1bd032e07827e8c1d30cb13f167e2868c9f9f2be47e6c6b90f513f2e37187b49d331d3c74c89409f9313fc2474fc78af22bc27e2c7810b8d3f0e4c08fc193063efe4d187ce9f7b13d427f807900460fd40b883d09f771ed465689648e0b0f5c1e7819b17111c0e38180770e0939d606a8e749f730bd40438f6f1131237e4c588de9f6f2bd43998af69f6b19fc342866109493ece4c189450d1d3ec618d841907693ebe03a80730e0d3eb62c386230f8e36147d5c6170586066c5e880789f53072c0e78be69c1f12fc3c98e0f0b913e9e4ca892d1ea61eda7d2c4210fa53e8e75b8b649f4318b431580789f331e5462086909f270d841ae81a502093dfe29285689b1f197c6c74c899efe322450484071bba1bd45144dfb8d7237a2644cf931bf61fd4644842b1f313e7e4c9857312e325c43c34f9d89b619427cdc4a115bd3e666fd8f93085a026a5dfc233177d33de0228cf69f2f1cc47cac42f0fc93e4e3218bc89f1312845724f7f8fea3dfc6ee86f51bf63e227c6c04505ce09127c4cf911f1a1f9c5e4842d1f113e463988f8f88561f927c6c6450c863e227c5c031006a16e27c3cac7158a2b2c7c2c573174d3dfe7c28f7f0e621cbc3918dfb1f0e19147c4ca2901353e1e3fa8dfb0e5e1cc4189872907b21f9c21a842d0f56026c2f28a251422281450a8a210cbe390e1bf8e429f0b1fd465dc6b919753dfe6fd87f50fc61f9432186451efd3e0e2c285e50b6d3e0629187c29eff10ac204840b086e026c4d88d1900f21f0c7bec5230ef537ee3fa8dfa979b026c5e686450fcd3dee10a8f6d1b9d3de6518809a9eef072c2f14f758e462bda7b9c65f16553dc60cd861c9a13342412c4c9f897e1e1c64f868c9edf262c41b4f6d98a60d0a7b5c47f0a0d3da63468c710cf93d9e01881a51a3138b63c38e2d0b853d9601880350b7520ae3cd8a71121229744158a690dc629c47b1cda314d93d8621487ec905729844158a750be23ace3948eb290571e6c538890914da297404e89b50f2625fc4c089931306264449689a30f6e1ecc32886550f9e1f4c0c882af0dc61bb442c82d700ca1c7441589579316255a3cdca5d121229b43cd80050c4629442b88d5b09422932738ce7112253d7e18a8342900f1fcc4034f5d8b3a31a43404f5b879205fa7accf250b853d565de83729dbb12842708eaf98be1672718c6e70cfd2e463f787e292131e6c5c8862314a2297400289091c6138564ca87b897232e4453485f1000a242470a4e7f90021dfa70aca7114ba298432f8a4d097e385434689451306268c3e78a751cfe2f62753c6e10f65385652e8a61015a02ac3868bd914ea20043be8ea7149a12fc7574b91921229842f88edd0e1e38545c84edd800a24245308a4d097e297453886e312122984767c65f1d9e1a32739c4bf1499396632f8edc9c2b1fdc53a4e0787b21ee25c8c70d0e1e1f8c53a49318c121e3a484ca650be224c470a8a650f3619a449889090f1a26e44fe8b910c12182c7aa8a491c0e29d47398a691cb2358a7aac2930dba1f041ea49098f3624c43118e0714ca19a400285bf0be21e3c48485030c3e3d0477087bd1e9f1e9c7a5c96d0f51242652e8a510ae219a42df89fd011a293426984a10d4e167439089089b7b26e44fe8dbc9263381c53286690f3600142f8806700d629c431b85870f1e3d2c33485bf011601a44dc89fd011a293426986a70e421ccc534893114e93d2e334806900d6140c30f8f41079a3b845ee870a9cdb1ccc7a84931980624ac4988993126626444d387b30f9e1b843868e6c9d831b8c760490b9306242a778c3cd0f1d3b06250859d16b72d6c4854e0794ba1acc5348e0714e21b8c034806b0e16293453286690f36022c03389b913fa158c31b85871cda1c3471fc74f1c433b244b24e07949a297435980050f36188c528857109421674484c909132624ac7034e158fde3ce2703cc0314d124ee634867c91671ecc367cb590cfd1a864c18938800b1e6c52a800514da22cc2f4858d0d9e1e3c4fe85f10d42178c0448d788d9f29942f8879b14aa1634367800514da1a842f1878b0cba042c4598a4d0bd228f43118a51137227f45bd80c514ba36ac778893b17de081c7038a450626039c1c083751c2a1692703c6cf1a7b101c1b1493b926a24ec4cf896b115e24342d2859d01ce1e14522837506fa222a350c9fd011a1a842448f4309a91a86367879b14aa16342f8808b137227f4046878f0d42187c7a083c9079a2e2c70384cf14ca1b7c5be86f50e891a862f8879b14aa1634367800514da1e3c45980ab0152022c0448069137227f4046806b090a141c26a8b8b0d42292469e8e6d0f821ef479c843308c134f65268a690ac627f4046848509aa01ac28384b50e1a1ccc53a8a5d16ca36ac4ce8d3d09c1215e4c18856916717c43cd8a55000a29b4367858d0bb612d42ee8623116629425facf4f134922ce04489fd011a01ac3fe8bff0f5629141d283a3147a049c6bc8a4101ce3d2c3c7865d0cd229745308805842a2fd2367c6cf000a29b452a806700d6179431b46cf94e2) (q (ReplayFast.packedGroup 6 0x35606a89171f9925162a785410ef924e63bb85430efd035657a8af915b6245c57990090cbe03542148aff0e1e104c3e889a3134a260c4b58939128a25a433e8d1309b61d3a7f6c2291929245e48b898195f61e4c4c0898313463fb2814c5010cd21cd436b4fed81aa10a457f899188261f4a48bc0d508522bfc4008af90ffa2bf44c886b7142a294421284270136104c57986e315b6158c8108983122e3fb475b87d09fdb1c347f68af7096a1514268854b0cd22bbc36f86d707960a2c38585c30a5615e430d8af0932303544c88afb08522bfc813c413204b334c3c9502193461f4a809c5010aa13f162c685da93232bd406a842915fe104c1258a4f139e20043fe8af915fa1c3c3e889a3134226944c1899312d624e44a2899112d23f14579500787022ea27e2c70f1a16197c3718bed1a2608e43a7867d0f6a0aac2b1901299fb33f432c4ee59dca1e5a7b7c41f0fa13a0e366861c914f260c4534e07832e117a5c5cfbd1b192dee4af871c914b06741e8483983920f42416c57915dd03565bd8a5113a22e2c57c830d1c0e035457d88a5072a2ac41be88391059381e57e83f708c233be3e28cef0f8d2fa637b86f900f12f365b587c4928f0a2c1e7491389a21542452c0d515f620b45bd8a4f139e284c52889d10f2625fc4c0899313062644452892d134640a457c830d08ba118c1ec83f107ee0fd41f981d315622bf403c8313070640841a187b50a160ab47d28fe30fa233ac7e748c79ede021a457c4f50dad216e15b8296905b035457d8adb15fe381c1d08a7f072a2ac477b89871266216c4be899f122622bc4c08983125a26144b5894712d225fc4c988a506fa2dec1898e83142a29444e880510756092c5278a13105a2be41868bcd15de04541ba837705a608a44638be907b20d0c10382750d6a2bd47bac4bf1f892fa623081d3028213742e44bcd8fce3e5c3218bcc905b0c4c53f8a4f139e158c3a787550dc20aa480882f51136263441690071fba2fa2703c0d515f6409c55883830f2a26044c1892d16f62b6c81283f715fa381c370902915f20c3423181d31eea1dec2a98658a0532b6c06a8afb16f640941fb8afd203a381e56d80d515f6409c55883830f2a26044c1892d130a25ac4b4897f132626445bd902915f20c34703845ca053158c6ea82ef1fa2118a813c0d515f62dec56d83f1204b117422f830d03a62be42b190239dd61e4a80cc92d0cb12dee06a8afb17162be43fc87ff15fe2bf45bd837d072a2ac441ccda30f2626044c189a30f9e1e4c4c0898313463e944be899f115e24b44bf8993132220e429a865090730c4c7de8fe3149e273c509808710722634416901896f7035457d8b8b15f21fe457f87931302260c4d187cf01aa2bec5c58af90ff22bfc3ff8afd0f2625fc4c98991061a1c345bd8ab12042074c70e845aa0431e4c4bf899313223f8c4be899f115e0c4c1c18fbd1302260c4d18fa5125a293c4e78a1319d6021c41c898d105a1ecc80cd01915e5406e27384e908d212a280cc6ed0dde01927f1c3e70f6d3ef616b82d506e52dee1868a1514a227441f8832510821ecc3708af71a723f8c5b3828b05260a440ee809b1f7a1b5c5bd80c706bd3f7e33486b09fbb038c1f383449f9f107c5c248c78cb217240ea84bb118d20ce032892710653f062bc85c29c731e0433e4b8b81aa2bec72e8ada96db17d42ee48eb9f822512292c7770a4a1df206ac3a301aa23ac3d44b538ac63adc3e7499d92d225ac49749418386118a475c9d114a20e8c06a902115fa2d4c5778adb0d6e1ae45798af515f212fc4758aff1a26250c4a08993133e26444b18fdc91d712fc32f89d114a2408457e86e30fca1c345b6481b9282267c4b18dd681ab2b6c3fb880115fe2be42b180d50f9e38e44ce40d58fee2bfc5a98aef15b6200457c83a3049628544e8870d0e2e1c3c38a8af515ee1adc33486a70d5212d41148241047e3f3c558883714fe206c06a4837862604541c083771c6e172240dc7fd15fa29444e883d907ea2e241e0878f0ade206a06ac66910022be42b18a15149e273c5098a5113a2035409784b50cd21334242809b0dae06b40ee86e1010e116c41b82ef13161d5c41289670096260c47584e681ab2e2c01183d101aa1e3a7e7c3f1064a0d7c3c784871fbd2d4e1d1901b1f9e29444e88adb16a6406c1d1902115fa2bcc2b19018a0430fdc3e287c708ba117c15e852b034601e280fc3a30bd21eaa7ddcfbb0e9d406e5a98adb10022be42b1901aa03b1b8c579501b8ffa2bf44008af915e640663718e3e96a70e8c52889d10e1a2d4c80c8af90d720c343bb845d0efa0fd41f9852500f1406638687e515fe1c3c65e8af496a71c3450a89d10fee200457f8af90e1e2bd457b86b70cd21a9c35484cf047e2e2c5a94f4d9e9a0dda80bc4730d19405632f8af2a02711a48094827904e2026404800ea0271d443a782f50a26227c25288db924e236a5c0c2f500ca2e0444d4d399a720f3a46cc97b11b1404616582c906e5403e1ec83cea01b1c3c3e7500b87b203641a250098dc21b8c803cafd200b0fdc3e250039306245c2e2500181961e3a7ffc0c70332041a7fec1f5044d3fee0e9845a9ff307f40fd83ce9fbf2e2c7ef80229fef12d43534ff5984238127f9cd4f0f693fc615983ce9fdf1ccc3f64fed8e1a138c57b4feb846e) (ReplayFast.packedGroup 6 0x106c3c9897f130e317446a89031dce167c2fd85f90cc2198c32880b30a622d7a84cc38d15622ad42b987931d3625fc4be898718ba23546548c451dce17ec3e9816508362ac45038a43156a2acc2b985c30b3e19542fd85c50a76063c059813116ba211c075509796ba425647a84eca127358c848c9a319c6423e3cb908d870e0e0c549508b86360dca844c2850db5421e2dc847d0bbd421632186450035420e83084890bbd1c161498704a10315842ad8b84a0ff171408a8a88a0fb0404202835ea0f704542e4507987120e1c53b50778722012412e5075811a0224326507383860782838c2e505d20812837c2430d6141b656a8d63168941ae1498be90db141a65f486d6a0cf02642a390658dbe267c14a50638a96151c2475061808e010c2ef505f9ac629ea82ecd6315a1416e2a0856aa0b307240bf503ba0762cd282bc0950c9941562b1804909cd3afe5948aab1d7e2cca829c6470a9e193404a81cd0e8a1a6c2ef50518a9e1d14827c0950c9d4136019803106c1192e33883270f1d191e32580970c8d412e049808f0c9d41263af87650dad411e2c4866f0f1d41160e6812ca08719ac3535041864e1e3c0fc835ca07f0d7c1b283270445014e0538052a07b014c0ae503b8dc62c8281cc01100260cba81bc115150540d601082010a0a1b7a819c66f0ce2008a7fecf3b0c6a16d279dc5b9034e16d26acc3290b161e3a502c5f10c42281251cc30f057a0ac436c4a3588fe12ac5064a01803a0ca45004a319db21ecc3718ab6945b1b043544a2987be1b8c5048a259a2e1ed2510c07502fd2876019803106c9286602380450d6128564818691142317041bb4a0d8dae267c3854a09842a2fda502c6050c4a267c03c4a0181f227f61b0835f057e088a4fdc1b1118d27c62c3850309f618144d8c4ad0b6926b6281848e933f1b5c15b86de9327084c5f6498d8cd635624c5c58f1e75008e4f4802292f727544bd497993a225e24bbc9f112ed25d64f6897492e727d44b9497193ca25c24b7c9cd12dd25ae4e2896a92bb26f44ae494f93c2253a499c9dd1265249e4e08926924b2724492492193b2248204dc9b90135247e4dc891e923726dc48d4041805e010201bc9af006d234601288d0930700cc7fe4053805e014a028c02f00a1013604f804c8097027c025404f813e013a026c0390099012e01c804a809f00e4027409b9362026a00dc01b0135006600c809a802f005c04d4023945a008a4bdca19004525e650a802292ef28d401149759462008a4b9ca39004525c6514802292df2844011496b9412008a4aeca010045253e5128022926728840114927940a008a492ca0d0045248650e8022923f27f4011491b93f6008a048c0910045023e0478022808f011c0114045808a008a020c041004500de01b802291a326b401140938126008a021c043004501964688064801f234400748a191a22282043c927010d204e493881290632574418481592ba2052408c95d102123e64ae88f8901b25ec406487d92f621f2428c97b10a121264bd8848905325ec4144905931a253a47ac98d11e9224e4c68892908f263442348679316219a448c98b112121fe4c5887e909b262c4264873930621ca41fc983107d240e4c9897088f7264c23d48439326210a46ac993124123064c988c090e3267c4384835933e20d2061c99f0185234e4cf891e907b234c41e48c391a6230a42ec8d310b921e6499892490ef24cc48d41f192d607c23c3c9790f0d21d64bb878690e725cc3c3487192de1e1a434c9750f0d160e482858290cf240c2c1447b91aa11ea0f8c87703e1210e43981f0907f21d40f8483d90f207c241ac87103e106ee43481ba832b219c0ca40c39086030a043c83f010d20c641e808680cb20d4032482f905e019240ac83100c9003e40a800e9027204c00748119022003a406c80d001d3fa63878fe891671b8c4594f698cbe3da26acc01b1ab12f0601d8bc096c300f45b04cef815233ba73ac0d31ce93cee00d8f3a9d5316547544d5d808e3572630c7ff18c13e6632f8f9899b302ac66c448b8fde122a663c325198d35a63368d6884a70e0c1294be3808e2f8a08ec03b02390bde05182f697bb19a45ee42f981460be20ecc0a103b103b601480ec85eb028c17a42198056086211dc03d0475131601f84c4899300fc26444c7807e131a253c02d094d129601684a4895300b42544bdf8cda2f7a026c0270099012e013804a8acb02942b2404f804e013a075c02901d53ff61598ffca0631ff4802502f8732350a5ffc7fd17fd3dfe0568f7e9a67011c6994d3b806a34ea6bcc0431af115ae056856a89a7011c26944d7808e135a26cc04709b1135602384d4895f00d425740538082014a2b6c0ad0ad915a60568568820700c4081410580620412083c031020d0c3e055830e80a3010402841e1815207825edc04717b5049e02181268257010c0954129808604a2122c045048904b6021812c821300c40844247808a091a124c045049112c601a84b0895b00d425644b3806a12ca113c033044d088e0198222844b00cc1124fd381523f4a7ffc0311ffd3dae28d8f6a9b0f00d46c3502d843a088414b4fcd98062b6a4c0c7ff1f99245e26886b081ab260406a8917197940ae37a8af681ab03541d18980a0131bd43e24fcd87ee33bc23240d581aa26024b4c1df08c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c4bf89031f6e1f8a6aacd5516162a6c4e98a53142e2c04559838d042a15cc7974d558ae2355455f8ab50f2625fc4be8c5d1952170c86f85c49aab15c46aa909393ae286c52b8a9d163208541c68f2f8f2e42cc4bf4d55862a15c46aa8aa71e5e21c44be8e329e5f355484c87e29aab15c46aa90a888eb3cbc5798b2713b6287c55b8b0316222e4418a857108ea317446a89030b3e16742fc847901c2143c85c85c3195224a43288531212542e62ce850f0b3e038423c8a1f13b614dc84944758ae20c5448a892b0b861944299847510e221d448388790b3a17e423484db0a2642c625388f391e6235a23ac6510a66287c4ed847520da241c46985fb0bf2059c2869093a126199c8565093963e1ccc590506d88ea14cc2cf859d01c2136c28990d89e5f104c8368a9915e22bbc5588afd0af20c545c88fb710e2240c49488b106fe0dcc1198af51e5e3f367e68af89f6f197c7db506da0da2c345808ab3172215cc18a90b9120e21c432f9092a0db104c2b8906d13ae286c52b8a9d156a2c6c10a8315172242ac4388787120e228c2ce849b06fe42c41158f1106e542ae32f8b130e662c52836c57120da2b045c8870d217642ac867c31b120542ae50389c30ae2245449589430b86171432886550a6642ac4838c7711a617ec2fc816708e2143486e8874a177197c55c8733157542ae50389c30b3e16740588131031e128424d80eb108a237c5bf8feb098d41b62b88791062a42a45548b91213221d463b906ca133197c5508733154541b62b890ce9f0f3e1c83690ab0fa6268c4d0890b1942338c85d90e521ce15e42e185c521be2a6484c8afaa1bf2354603859f0bf2167405884710a1e128486f50e79616426454d50e5964a426454f50df807e437a870c315120542ee54e8b19213342643cb506da0da2bfc5798a99139e284c5788aef15621f4c10a8579062a268c4d086a1194221cc46a865f0cc2198c2fd85f902ce203447b90d70b8541b68368b03161e2c043e985732176268286dc3a50f5541b62b8906d163a2c444eb8a1b14ae2a7455a87d3042a26841bf90b2a0db15c483689db143e2adc59483150fa6268c4d089a71216328443988d51dce16746f385c308ea17e4328850f09b6038486d506d8ae241b456189c3140e1f4c4d189a11216328446a859d1bce170c2e285f90942128c24d80b121bd41b63c8906d0fa642a4555506d862a15c44d189a11216328443988d5180e170c2fc8537217d0ec683687e707623e1e56c8acd1592438462e8f86a1c7170c2e290c1036a240c0b48317101a218a870cac7159615cc5238a0b122a24ac4d085c30b8a194432a87d30f9e14cc0d882d71062219485b85fb1246242c7c350b7836202e40c48168876342dc5618ab1156e270c5038a43156a2acc2b990b518ba23542ce85fb0bf21284251849b02ca059c86f85c310ee269c3e987cf08360ec429c8b5d1206198c40450df8a6e430448190dd864242b2860c65f0cc6430285bc315216e2bfc5798a9915de085457885791426293c4e790b519e22354481865f0cc2198c2fd85f902ca059c404880d11ee435c2e18877134e1f4c3e7841b0a722d7286bc537218213b424f85110d0943563e187c708162daa85bc315216e276c50f8a5b16522c0c5888579216a317446a89030b3a379c2fd85f908de039c07081650a1e435c2e190d521b714dc86cc4a711ae237c5bf8667098d435e43b8ca9134e24a43e9841b214543562e184db21a7194449490d1988a358a85ec22904b542de85b8573217a2aac85a8c5d219f16742508a96a19b358c865c903134142f63c890a92179431637087c2a1630c541a390b11ebd42a62b990c5122a24ac2e185c50ca219541a081b106fe0294299803f042a15cc86586610cc642fc483891111a622b42fd85f91ebe058c0b3850d215142fe33186610cbe00fc2ce8de70942038485f50cb814a08542b9831510e621d43c3892318ee22b42fd85f91bce3d7c0b1850d01ce0f6c864c1d9218f205443750c58ae60c5462e88d51206301c2ce8de70bf617e432f86610cc6128425180e901ce03840b290c10b8632a449486510caa14c4861c1d909da23e443750c1807e14dc85fc4c711cb003c47250bd8ae62c3c85a90bb98ba42e62ce84a115b942de58e8a9d16020dfc2b8821514ae286c4eb90b3216b26846b150b3862a31744298903068e3d7c3308663216303a407083db16fe3694857c4a30b3942b627690a7901a23da84fc65f1205355618a838d042a1e5c6aa8d5b12fe25f44c384a309363174429890319523b9c6f383430cc6170c32880e901c20f6c01f80a516ed41b63f3906ca1272c1c3998b04a0db424c57d89eb145e2c9458c8ad516162afc2b9831520da268c4d089a7121621cc46a8ee7214e379a849d0ab21262b1c5058a47155a2b2c56485730f263a6c4bf897d130e317446a8ca9188a3b9c6f385fb0bf217143e9865101d2038484f5093a12642ae5a28b2913e628dc5398aab15b22c3c57f8b1d158608542bc8793071a0c544bf8d5b18ba214c46a89030946126c2cf83430bf6198c059818b21530f6c5bb50a78cc2198c2fd86550166062c0738b7f02ca429643581d8a14715cc328865510b220c443781d90312063c850c5fb0b3e242c491509f836a05a429882d7213b33745ae509b940626fc51f87d3083a) (ReplayFast.packedGroup 6 0x198c2fd85f90ca2128c0b3853121593a2633289a98cce2d7a286c7210d4d0ec646189a8800f30541d8800713e628dc5398aab15fe2c742b9850d168a0e343cb897f165226fe10a90b28a1b2bfc2b98aab16520c5410a8e8921b62a42003cc15076226fc003850ca1270e3467cc3152225001e4df838d19f21e5c4bf897d130e3114773800716220e343cb897f10a633c43c88315042a424c851c34721371e042cd8680800f1f4c20d841d2152235462e85732172428c2fc859d0b3e195400380810a1e03a48614cf9937e0e345788afd0f2e25fc4be8cf110a6235462287d315e60e3410a8f5f07b20eb43e286e10bf61e0433f450d99f22bf458d8b431ac615cc4f78a33062a268c4d089a7121621cc46a8ee71b3a17e42fd8a8f02c6059c0b285e90a1a426a67cccf91ac5446e3878b64a1fb314c1a350b98ae60c541c580e71b3a241c48888d3115a17ec1d683449d130e2c633c0e718ce367267cc9a71dce268446a89a312160c547448afb13d628bc58c857310e636742fd85f902c6059c0b28b250a1b11e43318809001e21b447d81d90cae143467c4e899d122bc485c8b10a1d7300c56f50e38aea15dc5bf50b99346242c85c87811b3a2a0c86dc5e921b542e610a89a30d422fbc56f4e899346242c7448af30ae6367484d85e91509426e3d583a5150942466018a8a9d13268c4858e8906fa0e2c3d585e914fe3e1453e4e89842a268c4538f5f07b23a244d188a71ebe0f6c1ee8315068e30044d38ee713421e043318661212217a485490b901ce426a85cd0a9142629fc56d80db101a19442ae882ea123197c3c089a3114e0c541a38c01134e3b9c4d087ab2122039c1d28a3b213727fc859509195ea21547e64e8993461a84744867e937f0c5454c8a9d137e2a9c8488a9f0ae6426a4dfca9d153215cc50189bf147e0c5485c890711a6311443885fb0bf21f4c3e7816702ca11e420d853910762a7c331880ca173438c3d583a52171438e2f490b98b3e039c53b4c15982a43aa742c5811019305660a83b121c6446c74250a78d022d7428b8b82a10f1bcc03289549d0b429c10a83150b0a43f48438b431662179442a87ab21be2bac59f837d151e158c0248e850ca1421e6fb90b9042a0c542f2912b10aa1eac85a837d0bca16144298e7b068e197406c8f830b7218ac256802108fa421c63181cd20a619343588099048944ae2f287a6a253297c5118b84a24f085473d4c15982a2d1a73dccf110a61a0473d8346a24b15fc481512383b2196a890c231045a2d7a88fc5530ef544765548b4322370e3488ccc7d1ac5445e2ae8650a22b074c230511387b608441a1511191be235a887c651221b2cd42b18ae49e5f15c44d189a7121632847978872996b32d42ce510b930e3b9c32851098e1e441e67f8c02a20b06a4318510398421f3a87ecd6308320dfc11990fca2033c2457550ff995224a460150fd9c96422a87dc3a50f5d43e61bf8ba4a1ef10641ba50f593421f3a877c54d09a5439e57289cd149a3e1a86ccb3514d227a47c350b993c229847c38b2a93b314fc2b443b18c8e0eac1d889d9214f2c9c4ee8c4d94ba3e1c59049d98c8e0eac1d890a713b22c6c5608b43161a2aa45a3857916f6085462649d993b229664ea90f493b3439c52c90b913b1433620e841b170942e618a857910e225f485c8b4516f62aaa85cc3150af243325bdc38d0f2d296660a8b7b13b3276452c90ee96f72dec86c4c4d92fe25f44c3885311aa32a46228ee70b86171485c87d296f737dc1c68797189a2dea6fbc9ed14da3e1c59b4b7b8fa6104c10a8781062a43e45bd885311aa43dc7c380a9015629b4230838d1bed43de3e989ed071a1e5c4be90f7130d2dee3e9841d0f9e198432f8781122a24ac2e190a90a762dea87cc7d3166e0e343cb897f12fa261c42988d521ef32a477385c321721712853d0a713aa2c3487aca551f0e2c1a879c1310ca9429e85390f193b2296458d90ef9f0e2c52876c6b30f51429e85390eba1ce2b02874c9a3063621ca873ca45138a3e1c55d50e582ce2dda853d0a721c72aa486cc9c121af29047c38aa2a14f0c542bc8791042a436486b8b470fa6268c8538872a1af0c542bc90e31206268486b50e3842a1e4485390d78fa63052853c6630cc2197c2bc89a313421a8465088d50b8617142fd85f9007e0d040b390a721ad437e2f590daa1bb212441750b9837242a401f841b0f9e14ec418886f0bf619540b190b8a1b3436420c8b46a1b3106460a50bb8ac6139a85cc3ad03b20e2c7af4c1593ea29d47c38b3a96f700fc20d87cf182a021c6018b7a982b00fc20d87cf0a76305426350a9814a028432c4f87a1aa18b431588f996d611d663f87c487630ec42098f8708ea2b1c4e38a0b152a2b345568acb15922b5c2b988f915aa0e343cb8d5b12fe25f4250849b18ba32a42cf80e901c23ede46a85fb21c617e247ccb911f6e2b1c565857311f24266189890291f32e447db8acb15922b1c2b989151256170c2e286510caa0c4c2998ac7159615cc4388875120e21e42ce85fb0bf2128c24d90b710ca23e42764fb78cbe2b3c3998ad09aab296400d80170032248223ac4751aaa2bcc59289db153e287c55b8b03071a0c542b8879712fe25f44c38c5d120632a4797cee70b8641b43284d559aaa2a645788aef15622bec2bc8315071a)) (q (ReplayFast.packedGroup 6 0x200459f91d198062baa8e7d1c50ffa001a8e6d0590c3946de8db8616a38b45b48e251cb8ab613b28e4c0e91bcd471e0d88374a38b358c8b491c51685431e32a8651036207642b090c6a38b001c3ff8b3d15d2470e4d391c19dce300a8dfc419175146f6338878ea377058c2fd51b9809213928dbc1c90c3946ce02491b0a35b06640638102a35306642dd50bb807e00e485d8a0e96e708cc3ca8b73211545be52584b509cd36b618a83dd1b5945a66b78d62800f45bc0038ac322d22ac454991ad2352268c4d08e4923650a8e1f087b505460eca8dac41d08362d728d9ccad236646d4559841906360e145d451b58bca1eac1be8419211608cc55c885514622af28d9d0df14f146c642c853b09cd46be3778992a1ef0c6c87b51ada2de46a44d18ce30f262afa8d4d16f1ac62b0a8d3c7d3083610743db87b30ca2452c1f08515170932561198c94a2d32a4c8b4838523522afc52189c314f2358c4d189a1134e242c6508cad1dce1edc3d983e107c6436c5598571234d46a68469168a34b14642b45169883245a454991a5157e10645218a0713861edc3d983e107c646a43e989a3134e242c7248ee70caa194428a8da506360dd484581310456438c2cf51ab948a005c00d801912d546a653c87b707c60f843d984191486270c86d8ab30ae21f4c4d189a71216328477391a79bea171432a8517102a21bc0d881d8a34b1e5c4bf8cf118ba32b43db87b307c20f8c5218a0713862adc8d08aaea347452c463918110d6145489151a1a2aa1284376820d1b7e16728cfcaed18062d02852d0a922961954463818f214946762c285b893ef13b447d806513ee003a8ccc53908f22d7a8b7d16f15560dfc8cc519b915a266c76c40b9836a02e40b55199a2de2aac0038ed9132a229c5048b28a32f155c25d84e6a32b06e40d9814085a30b4413f4bc397860d128c9c5eb0f55464600c8926a31f00644ba50dda1ba03b28c6c38d23171e5c4bf9189995a3b628c3c9991dce1952150c1e7054209fa8c2cb590f69460e058857d0b8946065c1914b16b945fe06c85b6a2fb21b45ae81d90aae19628bdc5e50bd62a02000c029004e000409f517989d2292a8bbc8ab19ce04fa67ccf5f19f2082e1058b76a2eb15f405c85c4a2e700240068582a2e306cc32a516f800e45b620c916b9db245a6666898e972b15dc5ca4d478a76170a4dfcd471a49166e37786ed16ed001e003859b137d459e55e870f1571459625084e4a2c7197c5f749bf937e2b0224bc8c716ba125c8b08e10892f039406e8da5092e20228a3c8f516b9202e5f288710d020c844054be58cc6198440449bf948a271447c8aba8b372f942cd8aa9168e26fc8a38a8ea2c315d42bb8808a2bf22ac63b88a9175645528a3d147042a2c9a8a3c38b01ce0c548a38346a2bb08ac463883b101a125c6d2515b83a60bbc232515983f60a524dfcaa906fe2aa488c89bf168542ce4d087d2937f27bc5378a33062a436c586857108321f4c4d089bf1e5d166e5f280070b3642ca8abc571161d243e4878de6a23b21c449a867ea16729d44fa913f183a2dac59d459ba23a166c859838d14da27b489f8c1d16d62cda2cdd0b3223a44642cd514f813e028c12e459b8832453c2cd87d2a2ab12842ce878117dd454e16682d504a9166e5928a6b145e29b44f689eb062a268c4d086a1114e26fc2cd8346a29f00ac10a820b04222c943cb897f12fa261c4298c451dce305452d8a1f19aa107420d914b0f2e25fc62e914e8d0711bc481459b8f02166c34186e1183945462d290e3094636928a7c8c71076369424b880d229b15dc0708e10892f15d424b859ca297216432850b3a23a0dfc85951499256300a8a0cb0721b62a22859d11d2282452489c90b3121237443e387d307b2268c4538f5ea16745246b186e1227e0c544d189a1134e1a844538ee7180219fc3c090a9216626bc5b58a26a2931f141ec8f5f228f434445151458cd21b628a1c4a10d09450610a91390f8a1f0c204890913ba26aa89cc9dd14ba44e489fc629187d44f64ea90db137944ee54290db160544e65b58b20a26f42a489ad0c90ca944ce3a8874f05e24202898c67105121b6288ec9c114824472897c5710b8944b62b88872a23b23e45514c15862a0f74074834497cb001c5f28c15223a2d1a889c1c308c1435e00d80170089430e2ae8c17809213a260acc15182d429e37285610e9d313610a865f1b9e1c6c8534c15982a31341c68df6989b305431187c707b237dc86185870c463d9462650c3842a42e65e18f5ea07b1b8424886849f5b08543424c158c46161c7b290d697cb001c60a8b47164e2aa41bf8d6315522bf410a83151346269c4538e491dce0d1c32a841901b229c40e98be5151e17ac1d2903c97cb0c545f24c158756305453a8cd715fd305660a8c169f571f1c3e18fab0c31305e4e88a5115ee23e686a86270c5223e260ac3150756161c31187c70f86335c60a8c169ee3151c7b54c178c461f1c1ec8c171b0a37440af87d307620ed266bc6230f8e1f0c16185871eca3eb466b81a500f22f4430e80c720b1335e16185870c463d942dd8529095a01e423f8f70982b0b0c1ec8f650bca3e0c2da87ab01b20694294837d00f20d146e88cd6800f30540038ac315622ad455b831b140e270c6b18573134626844d3890b10e62354773859d0cc2) (q (ReplayFast.packedGroup 6 0x27547e792dd06221e340368071129e4bdc32089210c6215e47c585eb139a25746cc891d1e2240e4967811506fa0e741bb8233124d4bde00a801100263d6c4bb92dd0fde4b143f2854f01364b1e39d89e4a58b27540088013002a3d6c4bb92dd0fde0c440378413039e4bdc324903925aa4b1c962895d06fa4b3297bc7e10f16004c83389e4a5eb1c8c4f252f381361ce44f252dd8fde1f9c214903925aa4b72978c74f0e1a3d42973c4291ead3d6e4ea8fcf00da01c43d886350f1a18dc7c580150022004c2f5895d25ce27344ee8f5b129e12fc32f802f006641ec48c8bbb0d2208a411989c1074609da977c94910ee41ea7adc9cd002a004c0088f5b13ea4bbc38687cf134e3b9c60189e90e4225c2977c9d50f1a1e2c03680150026004435486a7045212d426980970a96151430f817f064a20dc4b54f5b8f1a1e2c036801500224b2435384d3012e18fc2a287ed1eb6187a973c9cd13ba005400980110f3e4b9c35992eea5cf27744e680150026004497386b925df008c976c6e325d73a5460152e793ba00540088013129e197c4e684bf0622249c35e92e713ea38b42bd857d0cbe12fc4db89af004a2fd4975892d132a268c7d38655222e1ecc3e787d303aa1bbc16b8b84a5d726dc4d78025194239142e492e98d22044c89052e7a5ce18fc3208f9101354b9e3c6801500e22f6434587e70e621cbc283809b038e187a96dc6e300454296251849b16ed3f3e3c68f6513a20044009801525b625dc4ea89af1f9e1fdc40089f5004642943d992e58dc62772852c571132a263c4cc890b194231147738de71c0a3e943e7871721493f3e4ea878d1eca27440088013002a4b6c4bb8fcf07b227343db899525c715c4485859d25c312844ee52df90e2263a7e7c9d5006200bc00a801300224b744b5832f1f9e27d421487e70fca41142a78dcd137a0e940a9845d03ba0b7c04d52dd873228727e7c9d500260044198832f1b9a26f41d28fcf025a06fc213845e9f9f15c44db89af006200bc01283a502a6074c4e68655125a24ac494890b194232b4622859d0b861edc3d98fe30fa63e9424e84bb055e3f3a96dc7fd25aa1f1a96cc73520c94b5e2a3861ca5ab004c00892d3880e0fdc19752d18f1a17947c552cfa072101c50e52cd937200540098011022a0dd445b88771c0a44bc2bc897919ae2482965c9e125931ccc4f252c7873e101c962ca1d0f8e24244d552c3846619941bb811910194b0607f835ea57f01d40398708a57b171c792cf250d2134fe69f84e6a57713042618b5ea57310342078078a56f335c31187c70f860ffc200852900f14ad62b98d9ca56705d430e52b19bea2bfa957c90311614ab61e882b507ad3fa6189865f1b9e08cc49a8bf116e21a3c1bb837303723fa2955c74f18761e52954ccdf07aa0b8c42d52a78cba1e24938867ca54b33c44b252a38d42229c950c67f253f1e0c1a1529d8a1e129294dc4a10ae6493e927867c96eb083c5ba450d8cd2143294cc3e50dde1ed294bc663062e240a948c70f25221f3a94ac67d25272eac4cb87b2a5231b8c6a8528f91360bd2946cb7110e20dd41b98665021a04445b04c65868a31942cf528b872e350a944c7f721b54a1e0e28126a50b19ac941c66d12e14a061ba82d306ed49fe2bd84b70b8d49f606d8319068941963c59064a4f7006400d8042a4f31c843545277806200d42de52758bbe152c69952738a9a34ca938c4910b6945e6052809f22f149be2b985faa4db0c2c3bd517f842a45fc1a34f078e2a12ec783526b8ae233cc2e252698052009c1a08c0122ee26ea933c6e30ead499615d830ea4c71b8c3a749539066254a930c98f11a617e292fcc7710e949762b88a98a4b711f42565259a4ae2d72405c10d1015495e5f28870a4ab12142a284d2a4a731942d052518f9e1c3c595524f975621a2926cf1b0e9d492e01c803d143e085412c5249814a028c3aa52478836491638b87d0a487453c10a8a5aa4832f94481523f92ca1d3a91ec03f0076171a91dc825009948e612e923784b20b2417b521f80ca2402798c0e71e61484e00392131002487a91ac4bf24671a34918c7810b8548be35987aca45b486c915d2271b4a48a637487b2a44f0f8c3db521fa31a2af45618aaf243e48968e187d2a447269c773922198062aba90fd18d08322b0a90ec92d1f4e445c6d2521b87c2486637587b4a42f242c6508ee71bce43cc8974e959d2a1eca909d18d24262b0a90ac2cd05aa096a909c4190fa6268c671908f157d48461f087b4a41f096c12c82a505ed48364b0871c816302c4708520b8466422a904c667045a1a3a903d0d112f948162da920388fe480628d84aca3e746b42dd518d800e471455591f306fe2aac8c68b45165228a44008b40a3ff3a5432d51f3a38a001c5a387fd23e547f68ed84e0a3f7158428b874ea3f3158c57651f78ae616728f9d1c5168e001c3ff91f2a3eb12dc8f251f3a38a47b65a291ed168147c6165825aa3df161c31185b6a3db397457651eb8372030a8f4c6e90e9d479e868898e9a2f345c1a24bf58e3212f45fa8d24a3cb15ec2e151e398063a5476c51e19db23a5432851c5a2da47128efc0a52101254e4a986f0a3bb17248edcca911cd47663c08680a3af15c42e151d58ac61c3c3a751d38ac61d528e7c65f10e547168e280070832473c3e989a71dce) (ReplayFast.packedGroup 6 0x1edc15789dd0dda1f4c3e78c45136e26bc01282d70caa452c7d38ec783662e126e4c0150026004440f89750f1626dc012930712d637244fa931d12ee1e4c4bf898512fa261c6568c85188a3b9c3d987b71db21b8415783d907ce24944ee86ed070625c45c1931f08260f1c76387d0a63f26dc4d780150026004422e82ef061a249c10a914b1f4a09541178b5ca63b004c00a8011260e37244fa881f12ea1e4c4be8987188a3b9c3e986550826074c231845f061a0fdc00389c89b934c1c6e49039885240e298dc6a926331c3474d5317805e00cc9685315842a378e6f18794a627073c0e483d2a613072c0a95307802a004c008881f12ea28741ec840712ee325e64b8d70a5a30c3413d4eed802a004c008881f12ea0c4408a83891dd9372697a87e4903f372440f89c5064a2724989880125a2104c20c89f50fca1f9c398872f0c8a026a968d3132612207c4e283251392372496889d1002a004c00887a90f5637ec35985e9139a249c4ee894f12ba0e149835313903e27149848a1d07b2005400980110046101c4bb87b713324c467738c0313994c3e8f387b6a61b12842b18b651f46268c37386a11c8a21cc3408feb2617438c43d8218a613207c1cc89c4a60f01242508eff8cbe08cc84588b1116a33c46428d6b177619f412d84e90d1e1b8417785531dfd34de5eb84e8903f00540098011103e25dc3fe8d36a3ff19843318b7ea2bf08548af83469a6f37248ff87a7002a004400985e912ba1ea496889d113ba0df407389cd094234dc98383a313814c1e4e6831124a7085492951ff93ba27340088013002a372496889d10b7e128489e80e723fe0e2c4e086b90046158c2d2890d18ba35ac49584e9027a196a8ffc9cd1b924b444e885bf227a039c25080110026005440f8977062234dc929821513821adc4a7865f23fe19f2929c4a117de0d1c3c09252a6071f144f2c6f513c934de69b893ca5c70e9c3d551ff8dc23d6e96a87c4903f0054009801112de4c0c7ad881f1b924b444e88311006200bc00a80130022277498387a125c6039c4de815d03a6200401186e30ac647fc3d953079b924b444e889dd1eb6207c2df8311227a039c9714f6d9eda3eb2982cd790bbd4c0e7ad881f1b924b444e88311002a004c00885e9139a257407392e313b94c063f286450c8610ac04d52e3802a004c00884a10b4a24344888bab115a0d1c10a89c10d721adc0118f05129d3d6e971837d103e372400a801300221eac7ad89bd06fe270494488010d6e27d47e7cfcf00453d6e4ee8015002600441c589c10fee200435b89f51eb6008a971cdc9002a004c00892e2903f372400a80130022207c1be87ad25c717a41c0895c903f27746e492d113a22734250881f115631dc97185a4a5f71e042d052e39b924b4497189d0a5f319843318b76903f372496889d1103e4b8e07389bd0bd245de1d287ac903f27746e492d113a21284188802f002a004c0088033068e08544e083a304f60bbc18680230b4a1b8c40f4a25944a0d127e8d177068d3f3e4ee8f5ba522253a6f8c57101ce37c47024dc9802a004c0088f5b12ee4b8c63792e313aa3f444fa8011002600547ad89771b9227442b88fcf00464be44f089cd180624b465085c3096a4bec97fd2dd13b94bf63fe87a8a5f300540098011004627444b78e3d8ae238f27e7c9d10ff61ea44ee92dd139937269718fd113ea27540088013002a3d6c4bb8fcf0c4617ac49089cd12ba15e497c8dc9129e366448a8ca111aa24b44d185f909d61e2c00a80130022300c3e789e90e1a25c484bc6f50dad37262bc89b7135e0054009801125f61acc35b89dd0046249c2b18c031e0e0124496892b12522f5c65088d5188a305c6e485c50bf21f4c3e7849f02260b5c84b52fb8f16005400980110f521a9c3fd870d220e008a97cc011002a004c7ad897725c601b426984d7012e02642a681e10f1601bc03887fd197a4b543d487c508ca1acc51c8706a5c727540088013002a3d6c4bb8fcf06221e343c592e30c463e2c2f589210f4a25742bc839913ba25ac7028915123a240c788865f13c225c497c84b509a61cd43548229106d4be63d2837d06221e2c35682291b694b8e4e88015002600441d2895d25c60e6419752f79206245470252e3802a004c00883251b9a25aa96ec571002a004c0088e27094227842ce86b318ba452401152c5894208547ae4fd193aa00440098015258a0c944b58fd125ba27446e683a513794b767e8837d13aa3f3c0088013002a3d6c4bb92dd0fde0c443c6878b0c463e2c2f589210f4a27344ae8579022a38144ee891d1e220ddc1ba822908261f94386854f09a61ab44a784bf0cbe3c9a7e8c9d5258a3f3c0088013002a3d6c4bb92dd064a25ac3f783110f563f444a792e30c4617ac49089cd12ba15e425f8d990702045448e8f1106ea104c4ee87e50cbe1c3479352e380da01c4318863f0c82181c04d842f0fca0fdc17283d29fa3004400980151eb625dc3f787ab0f5227547e792dd258a4114192896b062200c401786b30d6e008c4e689270ac64bdc4e885ef25c6054c4968fd0a5ef0dfc3f780150026004431185eb124225742bc81151c0a2474788837512e2104c967c7330fc94b160088013002a3d6c4bb87ef258a1f9496787330e521fbc037807125aa1c1c3e252cf8022004c00a8f5b12ee)))) (q (q (ReplayFast.packedGroup 6 0x44e60038015002600444bb83f7227227a43ff9302a2730e0c3ca9311130d413601a80311f17188c761c5870b7535f63e989c98bf6104c0af83d09373196c0a18563009d10fe1f788151191026e3ff8d7c800f01bc4e4809b000e0054009801112ea10fc4bb44b7896e2d7a21fc0130022005499f896b070644644fa40078022004c00a809b12ee272403789f50ffa4cfc4b5800713720e0421f897b1d8625e42f285851f153b0e1c08419063626dc4d780250ae636746338907188a2dc446988710fb20dd42fc81eb1f7a04440869198937300440098015013625dc3fe89bd227a0e941ad88138bd6273440989d0800f00440098015013625dc99f896b0ffa272418d89b91242335c4e8800707020dfc89e89c10ae232f44a789cd097e38b432f89dc800f00440098015013625dc3fe806f13ea26e44908cd713a24cfc4b589c908320c6c00380e7227a15c490987d3197a268c4ee91cf129d389625f8cc58cbe38b2409d2ff0f5110fe4e4841906364b321adc031005e00441d290db02ba0b3e0ac81dd0259001e3fe80130022005449089f5059e26f489e8571139a001c4588c5d0b3d001e4fa83a50ffa4cfc20c831b005e00cc1ba8373021608a4964835b089e09c4003435b8ae21ff43e28de7120e32a44388d990b86197489c89e1096a4b7435642cf8026004400a933f12d6248420c831b103e10fc1678d9d120e2dc443883750cba04547eb897a859f0c6c1a283db068e30544e682cf116231741ad42cf8aee15d418d89b7135e00941ba837303ca438c40888131b4a219444b849d017216944838c2d07720b3c150443f915631dc4e6835ba5c2169204dc06f13ea272420c80150026004404d916b12d5026e40f8031002a004c0088033198a0d841b1897506fa3b0a037c81f00de00c400a8013002200cc1ad8e25087e25dc8268429085610b414a809b2602271499ec361086a0d8a980c011002a004c31f89210c8627542bc854713920c6c1ef897120ce1b6c32e86e110e638528c5c383231541360088013002a10fc4bb835b0b2e25d482693010ff24d1a980c35b0fc93c0e78883768b2f1fdc3f2443f86b61fcc3f28e2500220d6c9809045087e41344f68013002a4cfc4b58381137a4b243f9933d138232f41be802f006610ac124844304e110fe1ad8e252602275400890450fe60054009933f12d60c4c9a68975269215bc3f28413085610b404d863f0b2e10fc4ae81151e06381221fc031005e4d3c3e385a702b210fc0aa534f806200bc21c843502a54d360098011002a4cfc4b58313260227543f9806d00e21f942098429085610b404d863f259a26f486f92c90c6210e43e353018fe64c029a4ce2506b6004c0088015267e25ac18987f3103e1e3c3f2865d085610b404d86430c7e275449092c78af22d5a712c35b0fc6004c00880151c4a25ac3fb8975209a1e544bf8cad258e1fb2994c11b0b894b2e37087baa58f005400980110fe625dc2148ed91391389640f803100660d841b19349086a1fa21add2c706b64b2c4e28015002600449948975269a275440f8031002a004c0088033209a0d841cb8e2512b94d364e2842d0c8a4d243f3534b902a23241f45349903e00c40198361089a0d8a965c01500260044963835b265225d42168383259625ec32287e70fe61fe44bb934780463b144ee534589aa178a965d2c706b64b2a99cc6410fcd4b2e994870d25960054009801112ea0e0c3cc897d195226145dd923513994ca62168015002600443fb87e70c8a07340e189d5259225747028919123a2eec78881150fee1c3400a8013002233144b5831307020ddc99c89c1197a253c4ee93290d1a12fc4e6533984664b2a964c031005e0e940a94cc5903e00c4019933a86b71c349638cc5085a025400a801300221f9c3fc80232592253c124835b13b9331600a801300221904322933886b71e0400a801300221fcc3fb897712ea33144e0835b12d60e0c762435b903e00c40178033072a0d6c2288270a5e721c44be52c7a58e4bca662c233070e33143ca534388524d061fb83cea67f207c01880331a79413640f837d0706413299ec81f06fa0dfc826d04d13894cee1cc8360a67324842bc89d4a66f0fc41e7533585be0c3a999c41d0fa54cc62b9859e9abb1fcc6ae532fa0221d52996c5131be94cae0c98de6a653005400980110cbe25c439989e0a64f0f0414a52d58fe61f127adc241143b0c0417649e587be3b9240fc0150026004440f89751eb60df41c189c5143a0f6496a897713ca32be65787b4a5cb12846ad49e5802a004c00889e525ca008a7adc9e5002a004c00880231eb64bd64c38ee7180625ba6e4c4a112dd279600a8013002227946e487ff12ed372600a80130022207c4ba87931b9227d44bf897d130e338c6568c451dce1edc3d982af13ba1bb497a532597064c8e5ae9321883e3ef43e852f5a2961f3c3e99039936e26bc01282d71f4e3b1e76386549ddb0a4436c4dc98ff227966e489e513ea4bd400a801300221f8c3f281cf082640e42158397013625743218eed13a94c7e65686750f654c763708e9e93cb37241be8f5b13ca25f233acc5d120619d42ce530783ae196a7adc0150026004440f879712e9279600a801300224c1c4bb89e51eb54c1e62280150026004440f89751b920df43cb897f130e338c6568ee70f66) (ReplayFast.packedGroup 6 0x11d6969891f0c56001c3fe8474a5a74b4c3e45327856a4c9a9aac5e520c14d26003891f19654d1e0cd817ea6231c3435852fb85660a527efc007262131469a387f30ffa25d44b98c5122d22492628cc51268e1fcc4b987fd12ea101c1928d4306be35bc003808f123e4bec3e481a71322001c1928cc7079e060415989aa98a3001c9a387f312e61ff44ba93490046101c048837d072e11043ce897d188a314449283251fbe0f3c3e48d6710b53f7e0038325198e023c48f9355033a06041e789ab05660d8a628c007008a011c20c8b6518a21c344a78fdf12e14d56003808f034e04143118181198e4d4e6b18924a6a3101c0d187c6a69f2f344b8534d833e11829a4c7ff268f101c97d87c4a67f068c0f05325833a060298bc3830626323a97dc9711acf001c48f8b6b081e1bd401186fd0dc2359c97d53018cd2372639986b09acf001c6b3930112ea247c5b5840f034e0d7c1be879d000e24cc48f8b6b0dfa25fc62e93170c5a26ac4bc89210ae637242ce5317800e1bd4011891f16d6103c37e86e125f5359e003930112ea247c5b5840f0dea008c37e86e1064a359c97dc7c70fe64bea988c70d0e1e28644a74d67800e0c44499891f16d61bf404880930f7a18b44d589791242359c2b990650f261c344bf8e9b120625cc32f8733129d4c06003891f16d6103c49986fd0dc2024404993010fde1f1c31689ab034e25e44908d6726060c4419290650e66253c32f929b12dd4c0e1af8363073a088a980c007123e2dac37a80230dfa1b8497dc007081e25cc047809125f625d41cc87fd0f8e068c0d3845f06be4bfe1928432a5f71e4c0038045008e25fc4be8cf1188a4bec4928b650e1a1c3c7ef894ea5f7103c19292fb072a088c1b181a703321f1c2208cc6a5f70c944998d4320fa081c4bc8dc90d094b860f6823aa5bb2dac4b84b758946126c5ba46ab8cd21c8435552538cbe49dc4c9927f25b9264e5f6899324a54b768908b5d04aa0aa45c1527f8462454c34752778426494e1068b76a347083c18b8346a33b039c635519b8d721eba8afd19b17ed44f633487371dd931ae2508c6b13e9413625f8fc0a07318f42ee49d1809227427b2c7230fc90d2e1f380e30695362e94880229747117c22d8771100527d610a92530f062fba4f6c4950cc21a024eec22904ed2756412804a93a312e427249cd8fe21f9a4e4c5790b8927163fb87a8938312846fa49bd8ae2171a4dbc617135f153c36b493b8e7218fc3f6481f83661f4a409c7ed0ebe1f9a307c60f0a09166e18f857712050d6e441889c8417128497d8d9a80e30ff41b1406f8bce4672036c2910dbd00d6148842f07ad00ce108820a806312ec2e1402f8cc22032012c6b70f59005624d880c80270b941eb40118ae62e8a003c0070022004c00a802512ee0fdc4e289ed0ffa1f1c8188033205e25ac01a803100de0d6c4ae806d0b72161401789d480db0e043708313103e01b400a801300e200444e8863101ce37344bd858d0f561e3c1d1865d124e277410a8d8b068d01be1fb87fd0f8e40c40098011002a00cc817896b103e01b4038806f12f644f42f289d10c622734073858d0b361e3a2d3c0e722bd166e32e86e113ba128449d85a480df0fdc3fe801300220054019902f12d600bc4de83a5102500be189881f002a004c0088381022a37344bc904d124215e42e28915123a3c441ba88d5139100960098011002a001c4e289ed00de27d440f87b10b3625e48d185e50bd627544ae8115004a3d942b785870b8a248448a8ca1195a23544d187b707b235f2012c01300220054019902f12d61ec48d185eb12ba0e042f289d5022a273418985a7138200bc4938025125a26544d1911722961edc3e987cf07ca40e2012c049022a26dc4d7802510ae39245eb8ca1027e46641bb9281232e171493f80b704562d7a017c02f002a004c008803307464b7413b8023227308a47e7d1391805270640f8015002600443cf87a50f1e197493b89c125ba32f47e75277802a004c008927722a2253a93bc0150026004435989dd0046085445951a380da00d401880710b7249dc2c38634a2a308cc25f88368b37166c4ee513986ee2dc4494459b8026004400a8033000e27144f6902f12d601bc4fa8313136e26bc012859b126a24f449f8bab19e2311477388ad132e44e4493837f042a0d1c1a180e901ce0f947d287b32346107c8595139802a004c00883a325ba008c4f0c6e30f65166e0098011002a00cc00389c513da40bc4b589e1137a0e944e684a10b36270496e80230dc619f44f4c7811d81166e2508313136e26bc012837f042a2fbc9298fad0cc6198407480e10b3527860098011002a00cc00389c513da40bc4b5831300de27d41c080e713d2278489c892724a625ba89cc0e707020c4c4db89af002a004c012801107461adc98b80230dc628941f383e522720d1c10787b3132a242c8a8859ea273229c61549e9a52227a489c89c107464b7635c9316a273197c0738381062608541198dcf068e1bbc37688a9114622ac4538bbb16e23b9c34783730e3240e24e2c007103e00c40199139138a0fc41b152cd848a1ac2964c7ff0f89486637687b2a39f0f9490c5199884204441ba5139a27201bc4fa8383062626dc4d780250f2e25fc4be8987195a31145b88ee70f6e1ecc7f18fa522960f944ee86ed2649)) (q (ReplayFast.packedGroup 6 0x19f42b88935195236629ddc65d27723b2e05680ab1d954ee625092949bfb1eac70b8a5d1bfa4ee453887ab06fa4eec1d18a40a77b120c25653bb945229246d0c0ab015236826fed3b914e21eac3d389f9013a022c044806900ce02346fe87e50d2e298452e86e3073246ac20883a30756372452053b992121f1c3d587c300d21d2403587070d8610d43f253b786fe3dea9dac48326b12e865d087c2a767240c4588ba8a763118c2148410a75f02ac0538229046629041d186b904f1432e2bc90cb0fa54eb67fc8244976b03445da524581a204b25a4c0a9014e02245a44ddb883e4912087c10f021602a4053808b0112023452e879312fe25f44298c450fa64eb43c28369022a28f40ad8155072e0e8406c8ddb23554eb652e879312fa3114526810f19521f4c3e782d7037227e404e803124af2d744fc89b502320db492b527184521ab2087c10f00d6297441587931f8625fc4be870d19e232a42e2912f0ade1e045288a650b6a12442568e6516a92d260ad815d018a04b2087ca5d021e1e6c7638a70821f29743c9897d195226145dd897f19e2043c51e93b3169239cc95b4b498cbe49c434093ad0cbe083c7398ca9188a27e404e89b50b86172434892330afa15ec16a87190fa620340dc883a821f29743c9897d19521f342df8089011a193c9d993af276249c40978793130e3b9c4be8c4512fe33c4671865f13f202740458089136a023433e86810dc20ab40878d55169229c43e792911f4e1bb469287d30e3601945c1890116ba06e440f8e0f0aca19625a4c06900d61f246c28b4907fa46b2087c79312fa32a4622897f0cbe27e404e89b50af21f4c4e48e9b1206170c16b8113021e07a495d53b394a215c473985c2a76316dc9d7c79312fa32a462289f9013a26d42b7858b0b124adc2e2891f0226043c0f187d31d360b5c95d4ec793f202744da879312fe25f44c38ce3195a31147738fa70f661f3c69287d30dde1bb438d8ec6a75b29149d5c0ff0b6d4ea63408783068d4e9e538929114d14e961868776a747102c5b54fe187fa3f82508c78514214e865aa9200a73f069c69d801f02094e7614986dca7370c941ae939987f20fec03c539785ae44bc2b881b90b8614ec6c653958f9e170c29d84c6a7270b2c92253918d6e3152974cbf1195248cc2e185c90e321e042bd857d25d148ce5f88ca9246519de156833700ca240c4aa86770de14e3e43c89a6a71b0bac21980970e854e262c29388a717165431e81790c314e262f285b4a70f14ac0d480789d0b15fc7425385864a4b029c1c19703010c8646a85f924de1f4c29c81b70166062c16b883110762d74432880d17ca05a4190890296df1e4c4bf897d130e3a6c6ad88d5188a3b9c25184a124de1f4c8a58651036e0b5c5b7538187fe1f129bfc7c70f86100468c537d8ae62d5a9bdcb6b081e1f1a9bcc6a1114e4a7c34053778d6a4dd612086a8a6e71bb46e55371a22e194432a855703222e129b7c64526db10b43f3536b8fe64da639f8f8ea6cf0ca4334832714320c94832851f090a1a9c358824526cb1ad43855363805a00ac34253618b360c744064d5f88322d941b9870d1abd4d7e07c810103014b5e2c392d71b094d7651e80190036005c4ae4cc5862633129adc1a502054d5e40d837306ea08cc08a8a8690372c149058ac88c1f08a452e86b714c2293435c8a6910361ae4034806b0e0e1c2c35b808b011a2e44124802103fa19c40fd86df0c1e1e3a40dc6e10cbe1c3440d868ea6ab02ac05382750f4a09c296ec3d9082602ac05383f7086a29241898f5f06e6081c10a92b9845209c452051e588d2479295bc56f0b8549ee36c8a64800f001c95b50d7800e4ae286ac00724f52f360038bcc9f0f001c7c34fab800e3eaa47cc00711f130760038c1ca107001c86b506b800e4352834c00720d51c1600387048123001c048504b800e412a830c00720d128160038a04811f001c0474043800e010a049c0070125011600380449f43001c8304047800e011a50cc00714313e4e003908299df001c6774981800e26027a0c0071f412fa60038be89d1b001c7c94d83800e360a68cc0071a3132ce0038cb298ff001c63f4c61800e31824d5c007135501e600380789713001c5c44b6b800e2daa5c6c0071719382632f88708be312142f88089011a1e343c584cf149a192430e8f4107860f347048a710f8e1f6c7464e098f164b743708e08a5bb4b749a4d2eb14d14bd60a8845aa5bb2f745324fe9835206741e94e5f8f1a16ec86f81029b930dfc7f444758f16372222ad2f526921f1c9ab800725ea4d243e3878d08ea4d642dd8045008e1e2c72f86ad129e24cc37080410f2625fc6788bed040e4b74080896b1b9e249c13a845504ed4b760038475123e4b729a4c0070f1a4bd423a93590b76247c0d292dc9cbf4d6c97a84750f1a397c2f5879f26b24d243e34e5fa5ea397c3e384750dc2247c9aa935ca69316ec0d29348a6ab1e3437f8f6726a94d76003896f12ea1e2c022804700461aec2b186b10f261c3492689849cbf001c4ba84750dc21e2c02280470eca1e4c01189851e3625bc35d85631cbe1ac29adc4750f1a4bd42da93598a5212b29abc7fd12e94d5625685baa69f03f42f9534986a6040a97ac00708ea247c3de87c10c5a4d3a23ac47512ea4d2401192f50f254b4e003878d26a9) (q (ReplayFast.packedGroup 6 0x4fae24284d49db71bd43e14eb9921202ac053808b00d201ac9c485850bca3e0c256802108fa177c75c8edb0f5a089c7a1c6b71e854fa6064878ea7cf2ea471b907aa7cb03641a280ff14894f8e046806b0b0e162c2c485051d1e247a9f0c7450db14f7e3e981b90b894f767648914a7b715c46ad53d9893a16729ebc0a9014e019c0ae815b018a041a9eacb610d214f4e2fc87b309d61b8436b53d181b2054a734c0ad01561ca473453cfa63e129a9e6c4bf25d2239a9e5c5930f1d33466548c4519a12ebe2ca8bae9a2b34549984dbb8f0219843318dbb0b414f266cd8a4ca78f081c12c53c18a06185a92bc5711952171462289f9013a1f3c3e987170e2a06e492b527b8d621a9c13386c09743456493d46c98942468233bca65174229d452e86c914da1e4c4be8b7112fe214c33b8a710f36022c044808d100e1fcc3e187c7111e1b0c76391aa97431b24536879312fa311433b8a710f364f0453487ff17414f160ea8654a77f122426a4f478f363d1a9ddc7ff111d4a563e1843b0f9146863c98bc50d013d1e3708c049d8f4b743f246778cee3b1c343882a9d8f298452e86c914da3b1c3c98a7512fe32b47a387b2a0eb05f41ea4f478dc629a478cc7f91d9526ce42480ea8cef26cc3648a6d011602240468a5d14ca19a4338866f123e1e4c057897f18ba32b44298f1906fa3d1c8d5929514a2486433b8a5520ea28f407393311aaa4684524831507be0d1283ac78902424d1233bc6c914da1e4c4bf8c5d1bce03a42b889f9013a26d433b8b7520e919de0748cf10cba02744da867d0d021b8c33b410982a2042294ac08d011602247a391ab14ca19c494a86c914da1e4c4bf866f123e26cc3c485bb018e03146c28d55277e4eec52a53bf8cde19a43c49344a77719742bc9098a52b01ac9de4f4794ca19bc338891f0d9229b43c9897f18ba3d1c78c8cad0f1601a41ca82231c3a0d8a90fc6e314d146863c48baea0eb1b24536879312fe33c432e90749e3329743648a6d0f2625fc62e8cf10cde19c448f878b0f12197478c8f4706c2081c34084910b76294483acbef14993d1e4d987890116022404680d9018e03e430c8a512662355278cca5d0d9229b43348a610f2626145dd8c8512fe214c67889890cde19c448f80af0cba022c0448069011a46ac1138f190dda1bbc7a38a41071a282410a868124fe3d8c41e84691b8120f64da809d105e27e441e822d10193d8e6568fe2907b27e404e89b5105e36944068891062e0a0441e4f478156029c0458f43849209c278cc6c91ec526ce3648a6d136629d43c587890f2625f462287d308262994338866f123e41d46b193bb14913af63c98a6c93671b24536879312fe32b475389b29cff03cc2f949b3936629a405680ab14ca1c8c3fc877a9bfb487c2b248ff91fe15924d9c6c9136629b26d7c6e325291b2652e8dfd121219740458089011a01ac6d78a691e86298473f85e5277e295452680d914ca12fc338866f123e03e48d586c91d7a1ae44028a408d93023404580891cfe01ac4848dfd277e2994338866f123e03e48d580c71e86298452685e514aa12fc3c486c9278a187449a8d5519523f0275ec0ad01561de438687230d1a23ac53a4e7f94a229345328daf14d239fc6fe879f0cba02b40558f191d7a1dea78ccdaf14d239fc35c8a411bfa1e7c2508f4314c2242432e89f9013a26d438687230eb229d43e18a7127721bbc3e78e271e32268c52a890b0bd216948d080e514793c162b88f2c9cff36bc534865d015a02ac5328e7f0ef23af637086f5277229c273fcdaf14d202b405586c31cfd36be484878900d636bc52293bd1d7a29442dd8a6501f219c4337891e9d7b3af453886e3149a19749dc4ebd9b5e2ffc5224daf9bfa242432e80ab014e01a41988daf14ca19a43388ebd14c2089c2f28dab149a294433e86811e0a1b8410a8a7114821f0c3d1879f04f53af652a8a611b5e0cc46fe865d13f2027403489b50ce219bc113891f015e293425f93c51e8e29c4371937319b619f46e78217041e1254520880d26aa20bc11483e70d223af43dd4f4792121f0c3f78a751e8e23ac68953c594c219c40348331044e37f404586e11b9e4f145204f458f8629c26d7ca4d00d624246fe8daf277e294449e88ef09424f1c51e85e914aa158c27084bf1e894f1e03589091b5e4efc52884a1127a23bc1988563182e29047a18a651bfa022c0348671044e4f161249354a77f1e249de85ba9b5f24f44778c77126a2fc41988dfd0cba01a453286690ce229841138a4d1b5e17942f58a55147a12fc2b1869109ce08a40249355148136be0338331149a03645288109094217a46d785a09bfb3d0c52e93c514d237f453087f714ea4a449df53c5900237f29e1c48309614f067a387cea77f1ff453853bb82fa3d2430e4e1782fa18726fec9090f1201a40358e17277629c43e187070cde37f44d88a509bfb297470b8a6912124eec53887c30dc237f453a8f470cba2934952c56309421d3c952867ca77737f453a8e1714d229749488f449c2f29743d387ab12121e2432e80ad015601ac42a86b914c2290452693bd0b6a294425093bb14e24ee4370877b0e1a3c6434082151c2d3c6649a8bf11e314eee4848ba09bfb24243c4865d00d637f4534885514c2297452693bd0b6a294425093bb14e21f0c64486e114aa) (ReplayFast.packedGroup 6 0x2241a791ab169229b41c18004908f07dc1134005800a202c4be8b7112fe214c046808b01120d3c8d58b4914da02ac05480a70626043c1038215148209c4114837306ee104c085845b02a60f649f2410f862602ac05480a7262e0d1c1ec80d908b63b8c0a94005800a179c52a8b4914da202c4be8ca9149a47d42cc812f130e3b9c5b8897f10a602340458089069e46ac4fc809d136a0e84520821506264c5c1a38193230603b4422884716fe08ac1b9841f084245f2002c80b12fa2dc44bf8853011a022c044834f23562d24536810f14aa00142c28eab06262fcc1d0917f14812fce05580a9014e056c0ae810b27ca3ab41ba4a2d892219f246dc5870cee140c766480b96923af21a7cb4914da35bc5a48a6d069e29c47918a690cee02ac054880b07e20c944c8845b10820df4520879712fe261465688d517761ecc3708a65079e2d9c46d86d70e1a1c847298a6091b7057c0458089011a13ac2fe93fb1aa9202e6b18a48892f0f6464b434f8f36101c3e48b4914da0d3c52880a9080e02ac46d845b06fa1e5c4be8c4512fe31741ca8a4108c21ffc5348a2d147a27e404e8067136a202c5f98213041a370c1b18105018e0f445248b652666125a6e1c79712fa2dc4622897f18ba27e404e89b506220c948cc8a4916ca125e9238715092d2fce3708b4914da0d3c52880a9080e02ac46d845b06fa1e5c4bf8cf122862932405c6e1169229b41a78a510152101c05588db08b60df43cb897d16e231144bf8cf108c21ffc5348395145a28f44fc809d00d226d4103834d044637940fa87810f060f3c7d28a4916ca1064923871506ea202c5ae48db945a0d3c203879b0f9a19dc03388db111e11041af9001020928b61a78a51080e1e6c3e680ab01520e5c22d88db06be03646e18b4914da1e4c4bf8c5d19e2082c52648db8116022497f434f880e1f3405580a9011602241a78397270a4c121a7c4071c362fcc5a48a6d080e369c2cc879b0f9a19dc034806b277629a4383879312fe26144be8cf11e362eec62291db0922236c5308d59069e4d2448f821d03e6399c51648db8cbe1c3c5f68d130d1e1d443a790a708d20b24152824d05ea158c25288db113d476e5a48a6d0f361f349dd879312fa25fc678806900d61c1c5f984071b4e19f434287830cbe081c53091db269319dc6ac834f123e36f432585a906c50d3e05580a9011602242c490470b760c941a793058866116a8edcb71188a101c33b85b106ca0d8c1be83251b7a292423e8d5e9d7325fc32f8e2999e219f270dc79b0f91369e3cd8dc297e71e6c5a48a6d021e29542c285b500d612b423e8089260a500a5a4cbf314a22424033806b1b4e386c4d890fd275e1ff47148a7102064fdc75c85bf169143f62de85b70b1212b25a4c3a516913ae6046808b011246ac4848a551f064e2406c84911d720c4c52082151f5a3d561bf90fc9c5329346d387fd14e24fdc1cc880114d202ac0548e2908b6104c9124e298ffa29c41ec83f10f6a479c5244e1b9b4e386c5ff839914e24fdc71480ab0152118c232841307b23fcc3e94e299b4e386c5ff8a7127ee293440093489c372fcc52885e514aa17ac51e8da7149a19dc05580a90116022404691ab1c3612d47148cbd148208541c58049022a0c4c63a82290d5a1e94231846508260f6466688a3068531d663a83769c53293433b87fd10021e7c5388a690d4e4fdc3868b529c37369c5268e1b0ffa20045388a6927ee4baa70dcbf314a2179452a85eb147a369c5268cbd148201245328e1b14d2158c27391db20f5386e05680ab0d661c843be4da797e62944484867700d6298432f8f55280e29946d3801f0b1612b49f485ba9b4f29849d38a55149a12fc0458089011a01ac70d91ab1c5215bc2c38589256e3c9c48f850510ee1c3443a8e8f1b4d386e3e680ab0152022c044839908c6386c2324e298bd64e9c0448a6114aa293425f8a3d011a2424045806900ce01ac8d581030b7612b4010822714c2022c124883726aa38a2803c313200d501e5268bf314a23d549d38a55097e1f3404680890c9e197c48480ab0152022c033806b1362501c256858908fe185c6aa8579198a38b4522831b073229241f88464a80f16f49d7d0df184e040a4d8c01f0b1626c29d3c90900ce01ac7c185e52712436c61384ad218b007c0814f558ffa20049d34e6ba1b6049a6e8ce470fad2fce5f98a611ba229c49fb87b3132a1a844858a4d094238e671c859c9ba32fcc53087fd197a2904046808b01122ffc8d587cd015602a46e8846507ee484c5244dd186fa0e9451e83130b4e29325f9cdd114d22fcc53887fd1cd6197c4848a4d218a4a926e8c08d011602245f98a7117fe46ac3fe8dd11cd61f3405580a91eaa118c23283f708653d561be93af06263d549fc4bf39cd6022c044808d252229a4400940706fa0e641d183a52356290451e8313042a4ebc72a8bf327f1501e05580a908c6119420983d9280b3a943e84e6b8cbe02b4055870d0e1e39ac5348a7110021dec37093b91499500e33b878ea80317ac91753ff8ae24f742e153fd8a2a196a9fdc50327d94fe632f868ea7ef1b8c53486b31e154fd61ec820706b94fce0f98222a7e31b9c6d24e6b8e1e29a43fd8e6a9f6708cc7d953ef84f609e40f98226a7db022403393ed003a0a4c0bf53ed811601a448f817d0529)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228c405cb71211515760028a75091629b4017809d0d0e20ac0458089011a2ffc65f91ab1482012410a8cb7069d122e1098a690ac602740028a750916201c3f9879d12fe26144be88531e362dc42ae874f0e1a1f942098429211629222aec08d011602240028a750d0e20ac3f9888f2356201c37087cb14ca4b74967448b94e2084c53486e3000a29d40178e9e8427001453a87f9000a29d414f8a6d0e52027433b80ad0156022c3be877b0d6a1b8452083910092122c3588c3d048a07f43cc897f130a31746428d6b04b2084c2ae8a511b3612848618dba8abb001453a8089011a38ac2c285870c921f8a245c4b500920e4404e8799130a25f46428d6b19520964272821520f612845228a5514a216142678dbd1c550a7e3fa8e68813b001453a802f149a08a433b880b0d621aa425a848b0d6a1acc5208a6d045608bc0248799130a261c6b58ce709ce13942ab855d092a027414f8140813b27e404e89b5022204345af429f8f32261c673897d16e22614642897f1182012400289f9013a26d40ea81d716ba021c5c18809119e084c086831f20ee04fc1ba82a7053e02cc1db84228be3161495b8a54891729945268a690ac608a433b800514ea202c35884b5005e122c5368795130a35ac27084a114a21a1c415808d00d617c437086d70db2121426985050b0a18ec9f686188be3001453a8a4d14d2158c114867710161ac425a802f091629b43ca89851ad613842508a51093e12544be8ca912fe214c67886a90d82092c4c489670d0e27e404e89b525561d5c16a85f103ae41ec52a8585099e26e411d88811706202415380af24fa247c3258a449373198c0f2867e8be32934534856313124062245ca691312259c5268563045219dc40586b1096a1aa435b8a410092139c4748cf114ca17c40028a750dc24fdc2458a708be3001453a82290cee1aa435b8a41149a158c358808d0eae09348a187f714a24e9c3f184d30be2411a4c4ca4d0ac608a433b800514ea202c35884b50d5200bc5eb8ce309ce1e540248e6114d9202e0028ef914e90d3e10a800514ea28247af8a7107b204d63f987c6821f03641ec835e805f0e141c48a41197e29b2002c80b130a32144bf8853011a022c044834f23562d24536809d136a001451e838f021e290410a802f0f021e1498a91a106860d1c72a82af0a2e11b41ec80e300ca20cc6d388dd113e29c425286e3009248dc83b402f811a022c044834f2356043c5208215101625fc6568cf113f202744da813514e23f8c94c9219252e20bc0178319101a27b4526402f936a02745a48a6d011a022c044834f2356001451e838f101625fc656813514e24a647f1810f148248644179297042a214c4fc83471206036c0174135826a20ac5a48a6d011a022c044834f23561f34087918d1492290410a8005147a0e3c405897f10a633c41fb8989068e395406c8a510f9240f42dec5bb0b7a16142f94989969229b4046808b01120d3c8d587cd021e463452483f71482001451e838f0f06369c98a4135811a022c044834f23561f34087918d14922904405897f19e2373c370813514e21e6c41ec3f70f9104d609a880b12fe33c4046808b01120d3c8d5810f1482373c10a8c330a2e197c0028a3d130e3b9c4c28bbb195a27e404e89b51fc64a64948929712063694032831916fe240423489ed0d1a1c64626856503aa196209ac80b12fe33c4046808b01120d3c8d5810f1482373c10a8b4914da30cc28b8985190a2eec0028a3d071e197c93f87cd231a214c4c4878508da0d0c1a382af01c6036c41e410f901625f46228d63011a022c044834f23562d245368005147a0e3c40589871dce25f45b88c45130a35ac33b80ab015229240878a7113721f4c6758d250f9e104c530870d0e2a29a435a8f0b1dca0f6422d86a9149a08a48d88135172d26e65a48a6d011a022c044834f2356001451e880b12fe32b40878a7125323f8c4be8b71188a02744da87b30dda2e0c4dc4a2d8e361f4416993f893730e3c4fc809d06264664991410f849602340458089069e46ac5a48a6d000a28f41c7880b130e3b9c4be8b71130a3c6c4bf8853015602a4034806b0f360fdc1899199021e2fcc23087ff14d226e406c80e701b629446d387c91b861c1c51687511c36085c1538342945b202c4be8b71011a022c044834f23560c4c5a48a6d000a28f41c7919912fe33c44fc809d136a1c347de93e316ba16ec5f28a2c9373202c4be8b71011a022c044834f23560c4c5a48a6d000a28f41c79199130e3b9c67389851e3625fc42989f9013a26d41a38345042e369c6e18e1b0ea21d5c7de90811076064441489b89c3727e404e90111f71370e2ad871525552fce3cd84410f8d043e046808b011246ac1fb8313015602a4053845b08260dd41b9822904e2081c8798346800b02340458089069e46ac0028bf306262944097880b130e3b9c4be8b71188a25fc4298cf1169229b44fc809d136a0e0c7d2810f0742290410a834701d2038484d890317ca213c436811d03b24a046758b5c821f2d24536808d011602241a791ab07060c4c405897d16e225fc42980ab0152029c0878207042a2904138822906e60ddc209810b08b6402c0a94bf394a2202c4be8ca9188a44bc3e9836d0ae2202c4be8ca9188a25fc4fc809d0fa61f3c481865f24ae4e5a002c08d0116) (ReplayFast.packedGroup 6 0x17ac2f48a5113822952035c00514ea093c055829f14c2197c0338a4d14e201a403593b914a101ae034808d0116022405391ab00ce02ac056824f0d7229040028a75053e29846e7893f115a0854484806b21fa1eac06c837d1a5d02ae127802f147a437c0338a7114d2093c05580a7005e28f41d293d68157093c0178a3d0bd617a45288a55149a02a62b88ec0814f01a40028a75049e00bc51e8e131812339452885e914aa29342b88d8f09422984413859d053e1adc4748965121a29a45208bab1baa158c8a1825109d1019e12780670cee1e3c0178a3d0f36029c86f8e02814f093c0178a3d074a093c03386770f1e00bc51e80a9014e02243d581530bd24912034c24f12121b8403488a11e8901a6127800514ea1fbc3fa921f14e1019e1278909000a29d4033806906a602ac37087c914e21b8c45087f514d102ae033800514ea093c0178a3d01561fdc67240ab80ce0c9c045806906aa02ac12280d9005e28f41278e1314a236f4192800514ea17a45328a55149a15c425085a1121a2eac33e865f14c21ccc23a848520c901a60178a3d049e019c1cf83290152029c044815302ba17a40964067800a29d41278909005e28f4045808900d202348d580670fde1f0c3e386e107b2437c1d283f714a2292452684a1148a2904423860e948b0dfc10a8fad18a63d7a033c24f000a29d43fb824f005e28f40028a75074a019a055c24f005e28f405580a701160e9c7a1827a936307d4111424f800a29d412787f3136127e61ef87b5132a338c71949b193f226c453849f9849e001453a87f914d126d625082070b4a262606c836491b70a4c36c424f94da00bc51e80ab0152093c53888a111b60e5c23283d9195d247e2c68c3691b7001453a808d011602248d5838314e200bc51e80670742290446d8c8080cf02ac054806900ce4ec423248db90a632b4450800514ea28244c4424f849e2932413cc5d19e238e23cdc00514ea1e6c09a424f94da001453a879b0f861f1c37083d9049e29045a48383042a1e544bf85f199e2214c950424f8f3629b45cb87c30dc229a42b1808b0112023412791ab07061e544bf898512fa214c78d8b710e9e1c3448f424f849e29443cd87c30dc200bc51e80a9014e0e6c07f815d02a6179c0858a551b8a081c3c98de512fa1e046ff424f972e29a43cd87c30dc2093c4478a44849f12842b183830f2a25fc4c28cf118ba35ac27484a1005e27e44da8d9b1f5a082c331866100960384413402f8be200bc53888a12526093a450c00514ea1b8c7658a68900f1b8c6e4402f849e2eac4c2879314da001453a85f10f361f0c3e388a107b21b84127893f115a00bc530808b0112023420383f7235629241898f5f1ef6081c52083a30c1d17c61278bab130a001453a87930fee29b2127c02f14c2197c0028a750be229a412787f9000a29d4765867e849f2e8453885f114d2001453a808b011202343fc8ecb015a093c8d5821514821ae4536838f17e5093e0178a610cbe17c4534800514ea1fe4765867d092229944038cd911b629b41c4824e91b71c8c33b808900ce0234484938917b2356432490590b0e236c30e424f974229c40028a750be229a43fc8cd9149200bc530865f1d9619f405580a9049e29b43c9897f12fa32b45b887b507b2118464884132416290266cc3f11b4130f639187f917ff10a43f24bf393ca3b9452483d90ff236825d0c5f1172e29a2403c5f114d2001453a8e7d100d2e5e0028e7d14e9201e52885f114d200bc530865f000a29d453888070fea3b2c9e440ad800a29d405680ab0efa1c8c66c48078be229a40028a7514da3c646d145f18be2201c538800514ea1fdc4d845f1900e29c42f889b19e4629b24c4c7bb14920f646d045f1805e298432f880714e21b8c33e849119b6081c097867701160224033808d12122e5c8d58dcf148226c411489890f5636ac52685ef14aa12fc348894910ee17c43c785bb0192397a5cbc02f14c2197c4038a710dc619f466d824f840e02ac05480a7073240bc613846308ca29246d5841306360f6452a87b5022a2654724837506f6093c95c4807800a29d43cd880714da1fbc3e181350dc200bc530865f025e001453a808b011202348d58dcf17da19f452082070c1e26244d8c06700d64d5452684a114a243f44d88102931300bc530865f0cee022c114824904ce07f43d3878f1b5615bc52a81151ce64af2307c0ab014e1ea430782709143022c044808d080e0e048d54807800a29d4403800514ea1e6c09a808d011602248d588a10e1a1e4c4be8b7112fe214c48fc00514ea1e6c3f98ec70f8d228648f8599005e29843c9898517763c6c32f93f90d1a429c4c48dcf17da19f43a78751042e11a42b182c9094a237445082f4923f001453a879b123e2d265228135880e04d24c4c0051e8e29d248fca510f2625fc62e80e71e6e2932017c02f149920ae3718e388abb0084122448b86260dda1a7cc9306ed084e4ca8e4906ed02762508dae805f122c536800514ea0274214802f14924fdc2ae8a70813b001453a87f7259e2992017c48b14da2624520800514ea00bc3fb809d0d0e20ac05580a9082610a4524855d14e2247c1a78a45073211941ec87b5132a2f5c77c82129313001465f8a74842729242ae8069042601ac3858a690ac619dc045804909ce12d45d086b0923f)) (q (ReplayFast.packedGroup 6 0x602a14c78d02020d8a807c585201e2c0aa12c3f507e601e2a11c40126870ffc03c500fa01e508c4be8c450b0a2c3c2c5858912f61e343c487d30f9e104c3868705160d403e2c294250f1a403c9a18b0ca01f5094a11897f195a16142c5858912f6403ca13c9e11611403e3c694270e5e1cc476680190f6a10c480754278f122c1c75386d8a84b16142c58589284a25ea9afd35f06c550961498b06a8471e5c2c2838315660df41c48a8107e24e12a10c4bf1c59507e4608fb0a83b0a1c1e7541b8fca1f9c172854f002d50661e59360a82f1c943938016a7474e8c3378671124d4e8e36b86dd05ca1c948c84005800a4e8a9c3c005270d4e6e002939aa6ff00149bf4d5d800a3572003c005000d435e00290d6979b00145e64f87800a3e1a7d5c0051f5523e600288f8983b001460e4cd7800a335a835c00520d541a600290688e0b00143825061800a418200cc0050031005e00280168037001400d5085800a42124c0c00513013d060028f4097d300145f44f67800a3d9a6c1c0051b0534660028d18996700146594c7f800a31fa630c00518c126ae00289aa97c700145f14051800a01425edc00517b501e60028078971300145c44b6b800a2daa5c6c00517195056157934aa64b0f541e781c72649504e2b88b56a82315d42bb8b60a81f085c5f682af068550360028b97002e006c00c80470d5d502e00286250c4201e2a04c0ff0342068c960878d0b6d501e00290d70f8a0b041b1518f800a006c8c74f79800a18fc3208f78a80714a429585baa73300149cc53fb85860b041b253f781f60e5c81f53ed800a2dac36c53eb800a10041ff83bf00f226ac27d861aa323001400d9190a7d315249f2c58d0c3e247c30b9067833a419a9f1c0c5024d20e60e788389a13342461953d7897a155c2734c7386fe08cc32f82150d0224d449f8bf116e2208445693f90d220dcc1bb927f04aa0d0c1a3853b03720a9c0c988c718e54f263c586ad20864eee1748244a7731f5c72393f89ba31c3c6e88d0aa763188430e53a78dba1b5c1728294a73b04a40e85397800a006400b801b12494dde36b93770db54dee002872320c21b6c3f293778ce24d861718294a6ab0014313862921ae2f329a4c00526f61f0a996c1a706bd4c9e00287fd11f14c8e4d1892d0f9e3e94692871b0ca23e9c3db87b316ba4cb41578b82a53b0e8c0128ab91e662b0c8cd8abd0f561ff494e500d9776269480653158f023c228cdc3a31002466a982c545090a141297fc02109fe0a5a97dc6b70d514b76196832b12d54aee39f87ec96df3a6c2b9870f16dd419e0e29066a573197c6cd52b789421382950c17507a94a7655b929115814a1e119823704314a162af849f09c149de39787e2a4af08a49fc5245885a10ac8d55237824a023a90fc1cb01ad37f67138571134626844d3890b194232b47738df51bce170c3d987b70ca2128c0c984c30dde37f290bc77d0eee154c3708e959d2a1942905c53d234947f620c831b06f5047e08f808ea3b7484c55651c5a5222af28d8c6e11b1d463611f8276a2ff12847b4517d920626843ec5159988a234c3e987cf0bf20b5c29c8d8ca2531cec55d51218a06134a87dc5711b1d43ce18d8aaca1ab147428350c78cbe430e37190c18ae242fe96f87b2a1072b4c5668a95159e291c5058806a1032b3410a8a94a0ef187c30b819d02fd41be0398636a0db2b4c3718acca0cf03340bf4f01800a1f9c78087e29e2b128478a503d958e039c53d5035800a005c86a50198cbe19f25bcc575041e2de2805cd870c3e185c0ce85270c6d40062b88e2d0f0e130c2608f111bc13ee63218fb78e721f8a7c9c73b0fc93d1e2b88f45897e12842b191fd1b313d0e17587409e33001400c801b002e25da785c6e10dae40ea780c1cb17b53be610a8c669dc70ba45cbc005172d3b363718b070e462c22765c73b1655357e18d8d5e9d8f1e048364ebd8ae242fa2d3c38b0b4d39861988e609c570c4c7154633800a066403c462f8c5e01d43194ead8af23eda755d0a9218d3a463c193609cfb00ac93b4b7580562dd2739c03f257539a619892129cc31f348e24e5f807a448271cc38d262938ae1c08df09c3702847804a35890628d2709c78b2069380e4ef912888f311e48604dff8a9e419a6e4c7891f25371639693769b8719b48374dbd8ce24e726ddc46b253936ae17091589b4f15149f54da184024c9a67bc1f525f533660669286996f19a49424c53800a006400b801b129d30de00280170036006450c4bf381e6035a5d0c00519ed2e5e00c908296932bf48978b0c94eb21744884a7187ee1f1a536c419211529a6195878e94cb1ff43e14a618b0a1e3a52ec81f26e1295662e8df494a3036c1a34a4d9ed6185a524c92d180500160028a5c948b172461087d294833c4474887e4947b012465b8e54944b265490b899893830f7c512490981ce0e041a248a1913e0bda423c3811ca91e6e07f867787360d82307c0ff0be511d61ef87b4853f0e541ae42518bd6093e1d387ac815b0cb43c740ab85560a9c12a40a783fa0912046c1fd0f1d022e5088e0481133c0c4a5406b984241ea034c80121f500be3fb90de800b001453a824f0fee00ba033c65f277100be034824f005e28f40028a75011602240468067014e46ac055829f015a1ae45308a41149a373c49e8c7700d6) (q (ReplayFast.packedGroup 6 0x53d2a9cc4bf28a554de00d9535802e25c2a99c7ff0ef554c69a387c8944302546c394d72a5a288430e552f818e536aa96c5930b2a0242a95cb3b0fa654a64d09527995a2ce481d87b2aa4b40ec3da4a21895e12cc00f8a20aa2b148425954e18a421deaa6bd51529ae5384a8d9523884a0062a90c21f0589547e3bd852109595456a6b94e12a36545400c551d8b9e134aa8dc1cf038e3612a8cd03b0d0a545e3da8acd07be2adaa8ad5150ce25432a8ac09529c2008400e94a702fe01d42565513851a0812a88c42f08620062a87d03b1671543617582e30db1542e0e781c70c3554267308ad0a9fb53f49098ad9159a2b3c9488ad2a9b706640bf54d7812e535c04c94db086553f69098ad69ba72c3c5998dd315d9536ea7e85870c7e536aa83c3151a81023604686b0a9fb0084a7e84f30961041e0ac815b033e041aa82caf90ae22c22a7ed4d70132025ca7e8432aa07484c568550198fe1f22a7fcac90ae22b1aa7ed4d7012e008400e94eb29eb05fc03a84b0a9d718fc30d54d7a9d60084209849129ae1acc256851b1b7a5304a7e820716764084a6f86a129e953f63598dbd0d72104c8178b3b0fa6268c3508b2129be53ee3408abb29f3085455154f7872e4b02a7ac681164153ce5a28d5b15fd53c63c98b24a98318fca6054ef968a468459454eb865653842c394cf25ae0efc3e48429092253ac2a38dbd29bb537459c54ed873a403aa6ed4df2076494659a8b3b29ba4942a75d4e10b0e536e01094db0c2d31ce5938a3314de2cc45548ac1062631caa74ca73146e2aac5948b33100e2b0aa73c4bf160d539625f8ae4a9c72cb425f8ae6a9c3008425754df9ee62c82a66c7d313461a84a6654dd9346530e35094c2a5634ac458754d7a9ae0084a6dc4f30959536618382c4a9af10a46de94d2a9ab31149288b3aa9a7104ca68cb3b0fa6268ca65cce32995533e336878ea99b1a1459054cb8f262cdaa64cdf5160d531e1ae836307360412a62c7d31675530e33e8b20a983185ca5fc587095d52f620080789fbf3f7c3878cb7129d4a3619291ac9d134a34438841f1d1152ee5b083729b17362c49954b980f213ec83054b7864a1b6437b8be925434e6495054b5838a033409654b380ea01dc2084c2998524fe29e0c593278152c620a841716b952be1ca8364a8df0064a3754ad8dc63792a55c30d0d6a09e25bccbef172a16945bc859ca953103438087c480e30c94038408b922a22c404554a78b0e4b5c7b5861ca94b16ec06c8bc2a94737d42ce85731601512603c94452891463610e918ca94305ec6c24323864621c2a4fc78b06c152762c881250bc5526e194832728f552662f3948f01fe16dc2938f4121ae525e1108364a92b0eb4a49c5e7275552460c78e1aa91f03fc037548d8242178a872c16321c9522e09080d6a91331742ce5487955252165479055167d520e42f8168a9030144138547f8b723cec081547d8a061b5aa3dc4cf008d51c600d8970a8db51b4a3854799dc61ab280dc04920353bae0e98eeaa8ef133c3585475861641cc230547385ba1deaa38c1cf0a9e0baca37c017003625caa36c54f039e0bac00c546b8e6e1cd481a54698e521fe43f454678a064e9aa32c4cf09a2005c02354638036005c00c897aa8c3503461b86990f12178aa2fc1a702095176336866b00853a36746810500e6088a674c79d19d204faa2dc3910092238a15cc2b9061d516629f84d2a8af33fc32b545586520c9c4b954538ae238b2a28c52b0ffa5144230845d03460e9403c82b71fa60f4aa28c52b057a01e40ce8fe907a20b64195830f0dea0a5aa27c3a308ba117c18381a300f1513636d86d704060a52a25c42d0fc9512607d835ea88f1dc43b282c4a88b10142018078a88715cc70854419f064e240d2852900f150f6a1e8618a87f161c6c2943d8c2e05d427d8078a877392443986651bc150e63c494378dbe50d64cf8daa98131af460454338bca318a923c3ff128d29666c18a5924571f143e1862b21ad32d62508cb50ca145ae44782c10a561c1a2d4c4190b5143be3fe8f86a01f08741ae4ecd8f8e1f0c52cc6ff21ad16a62c283ad16161e343e989a1195a2964586916b15660e6470e835f0b521eac5818801284d29662c283ad14b22c2a5a6c6a921de1ab252cc7fd14b10eb65a6897d188a16141d68b0f201e358c5644cd392fe25f46568c45248e334c667841d2436231c91543ad875a26546718b4d969a1e521d6c3ad169b0df42c2858b0b1225ec3c6838307120e1c5598a81153603fc5a643ad8b0a0eb4586858b0b1225ec3c4943316121fe43d986e11d9a10ac21680190e5e1f8c2a386d7160d3b363fc87e51d9a2c0aa19c585075a2c347628b02a1731cec5834f5f851e00621d6c5850f1a0eb485c84071ebd42e62c28ab3070616148078ac922322c3c3f98a589ebf50a41b185ab0f922dac58343ada86616148078ac90b1616244bd83ad1e821024160821b0f8a1fcc90943ad8b0a50cc55982070b0e2c048078ac90ade50d485c87c70fe62c3c3ca897f12fa214c46a8c451ebe1f4c1d685faa1732acc10390b8a86b1614a198383156550ce2c2858b0b1225ec3c6821f043a3d0454d8135080e2c3ca19837d07224b0454054338b0a403c88c8ac8a8631e3410f840d06c542e61ec90b8a85f134c358542d8e7e1f92a15c3d5038e) (ReplayFast.packedGroup 6 0x2b02ac4c6231a755616182877aaa3718fc3209594aa33005c0bf55159fa61182a64c673040600640ff87310fca1dc4176546daad21f444d28f1b0eaa2cd23f0d4c915ed0eeea8d958d2b0a164cac5848308fa11fc01095150fc21244ac486230776543ca8c801b28da55143c7854f2b895466a8782eb05ce1ac4a3643bbaa365454ac687e12b12502c2d980210d720fcc1dd95bb044a1dce1cc835e87771f84ac4940b2a365454ac6859309065614ac5847f08fa570cae8830b0b5a5704010801f077654643b955d18d720b743c795bb0775570e21795c32b962f642a1801aab9b00644b855c18b0e50ccae085deab8b0f2430f55bb864a56ea3b9c5930c3e0f2c1df82c50ee65712a8ad51b2b1a164cac2958b08fa11fc3f0852708265454ac486230ada1aecae6952aab0b120c23f85930dba54345aa83cb0c3e073cac255cf95ee2c1c9ed8b36ab9b10bc00d863f0e7a1542ae5c42f0c7e006aa8ad58d090611fca8d87e12a2a502cae3951b082610a4a6855c987062adaae3c28b0db95456630958d0b26545480555c5a88e0b14a3987630aa2006aa8ad51b2b1a11fc23e95152b86120c0e794d32a1a2d54392801aab8710bc218801b0c7e1cbc2a855c18c7240d2ac5c1cf2b1556fe3c7832d06563e82adec933234225d2addc32b044956e65868ac1200e2a3a809c63f0e72404a714c97f1c522c827e2c63b1f8928861928a20ab6f0a1c4b843bb878e0eec16255b5a4262a545568ac5159e2b248a88a7aab67181436b95b18a9e1d12ad7c5ad1a7556b69099396ab571fdc61355a995aa3b6455f55a786ba0d941948104a9af164ca6b55a5990e25e264ac3871929568e3c7864b0652023aa6bc01f0a06535aad0c32706523e82abbc90b19c655daacec1a703520d8aac1c0972b05566e59b95998f2625fc6568b3915763b6456855979592045453d558f85d61f8a643cc871be9546e3f0951b2b1e073c30295752b1a2d54ac2c54f0035546eacb951b039e5614acc951b039e1f84ac4940b0b5a16cc2c3852724b618e45d085df206a0bacacd959cab3f51141af559da4b64ef425686b10f1e007c01086bd065e0e8c110944506c9566ea8d8639039e1f84293925b2b12161c2d695990bbe40d4175954f24da502aaccd59729a551ce1759472aa375624acb85872a36562c219551b8fc256242c380991ed6546cac6546da8da2ce2936c80124d9565e3f085272b1e073c31f842b003612b2acac01b2b270064a9a55918cba1ac4a6f558fab12161c3f0958d003e11fca6b558d8fc2549e29384ac9ae3549c6b8558b812e071c7b5861eab131f84ac3c527096556163279583813210caac0c7fd21b555f61859532aaef1e4c57d8df51615546e00f94d7a71a187aa61cb392a1e51b6a6f87b3298626529e1c97f195a1ecc59c538d833a071c0bf4a21a7320d8a3f0d57d2aee1f84ac095831442535ca8d956f0b0e104c901957f0c3a1c342a7946d0796006c36e896f278619743348c530fb2268c722880f271a518aac1c7e114420bac901957eab03552cabb557d88521f82abbc7e11442535c6c3950b1c2e55dcabe957f0a9e006c257557f8dae1b6c3c483cb0c3955f61758b55012155de30b861b0f120f2c36e53c3802e55ca9d0cd6b125e300a3f0d57d29ae28849e1951b0866535c51093c32a3655f42c38b690036552c3f093a12aee12b2abeca2105d64e84aba557b8f2a55e61c48a84a9eb1e4c8d0897d159a434459453c39b0e542caba94f52a76185c6ff854f278655de03b9376a9eb361ca7a801b0c3a12c43c48077274d55d6175908926ed55ce4ba902512e555065d795412ae32ebc94a8616aadf005c2a38e16aadb25c470bc5951c2d55ae5a295550f2955a6595870f1669559ea228e8186523a028dccae515462cac58391b9151155962f185db0bd23362ab1c743186d54dea9b8ad6aab32b545a28e61157d555e1898aba9037206c54d554da88a0d8aa9fd25f1be954de7308ac0a37312fc8dc4001800226eaa43d48715d55426a7f8ac91c0a29eaa78d509157529369098ad89443535c51085872a362934a53817d07924a5430b8425085253c4a8cd53f209553c631c9470a71b17947d052959ed611fc0494a4da52a2884a8d94d72a6e55342198a4d2a3610cc04c864f2aae546c21980990c9e0b74173938d0826124459c95190b62173c2f386bb0d820144358878b277a5564a788077044e09c2a8cd51b0b0e124459c880308660b7417384130d761b0459d87d3134626843508cad2ab25584a8c9525040e0f64138846500a2052c2db5561a75616dc9f180f92abf51ec2ef555da1022ab2aaac38315855536a9b8a212a3610cc04c82eb05ba5534a8d9554aab72b4c4e08abcaaab161caaa555986fa53aaaaad5550b6d555e7c19555aa5e529a526ca210b0e026452654f1872a0d7c1b083d9040e40eca9289950d42338c34294f0aaa711f4269554d8826553c3bd879f29a154de51094d7294e071caa6863f085654daaa8c39b06bd553e2908568aa9b2884aa5c5872a93480c30b5547844a0b12aa2c6b72599550e00b8022944328846c384af0b26120c30e83c90f1d55062c98970aa7f120c3c754eb96761f4c4d18ce30f2a2cda510d4d71442361ca8584331b0e54f4a7a94eaaa7b18fc30b953b8b26165404954eba9d654daa7ac01b002e)))) (q (q (ReplayFast.packedGroup 6 0x57449d88677279a4e8c82553cd8c72135466c85dea7470ec42488295095e34a42c393ab0776574490186771b7a537435c8b3b254f2c1c8dcca63144e2b9459589e315122a8c9e691b88cef161c8db85b701f24eac69483252cc218fc3c7865d0cee25bc4998977129e25744bd8673097e41ec48a891919e22eecb058dc100461ae49d146779a520c946de820329920f3c59c950f07b22c849538bab132e54921d8c295095e161c1928491076216c490184ad2762385c33b8b9912e2161cb4455bd864a0fc4a7b4677864a1afc33b94df2d1a081c10e95bcad1b586c35f568b96761c3402d8b368cef0c946de8975008e010c499894f0cbe4684103836306c219dc1e2837d0be61b6c48f870d2ac3016c4b943b1895e161c2db83bb052a0ec407c95d1240646dcb4480470122024cab0864f2bfe5652b44c325299d5a1e7d0904a87630a54257858707764eac2db810101f20ec428d93b11fa61afc35d83f110810ec6192939900f20ec41e75685aa4a2ce2b40c61107ad58364ba80910126023cb0655b7945a2e12ac4c0d91ae5544ea89801894cb1b5cb0c874487630a2cadb429587620a54ac48a64a9670c6c568429587620eec25782950d661adc90184ad00ea01dc2939681296659fc3cf85eb0f4a117422f830f012a0782b40d203095a01d429396650d6e161cb3f85b10f4a533c4fe4295876212bc2c3966f2d0212b4901807500ee149cb3f85e50c2e18748db90590c9e007473a80990e4a0a52827c099209d4f9e18d93e6ad030ec4257966f240612b403a80770a4e5a02b41c14508b55a062c3967f0bca185c30e91b720a24164327801d2c1e39d214ac2950db559fe2c395e90b6d59f60488093011e362ab3dd291159959e65948b4716662d04b3bc65f1b5d535659c8b352a4a53544c756759ca22a4ab39c3a502b559c62c395e9294e3dac04b952ea7cf0e149f34eb1ac3226dc758566f87620eecb389203095a12bc03a85270b0e5994af4878f0b6e1a5cb37567187760ec4b3884aea107420c55656718b0e480c25695d100ea149c9d886410c7e57a482c95190b6e39d439d966f8f3e1f92b36cee72cd7300c57256698ae23d72b1acac5159e2b1c56996351591599e1b1835d073e0412b32c78d0c3a46dc79f5663a2e24dc2ad0c78d2b4159867e28fd90a9a1352b2fcac91db22acab2ecb31161a2cfc78b8aeaacb732c459c56598a961352b2bc38315755956a22829eaca72b4c7308abc819b03340214c998b1a3262a79d15729e5593e0e6964eaca307142f1564f838a186a8abd15715fd5856b0a87ceac9b445c8c0564b832e3cfab24c0fd0b6d591e2f38cd90bc526de28089b6ac8b0a14b21c2fd058926be28089aeac830aec208563f87062f0ab1ec19b1e7d539e3c989851ad62cac572910d29ce1382b1dc6190c3a18fc7b55639836e05aab1bcb051c0a2a1a83fd07f160d0aa63aa82a90e9d0b461db82d1076958d62b184bf1bea317c27056339db22b22600cc011385381e0cd8e06ac63099422d562f8fb61182b16c4bf1b8158ae57a8aef1b322b6ab14c78d20e254b29a6c1a52699589e039817301220a52b12c0e71ae5588e22e846107423f4ab10cf6b29ea18fc3f443b1a97e0ec2979d2f30f25587e61b8dc31431587608c8e72943b2c3c57f8e0d15210ec61d88a1d0d75361e0628042943b361c50e561b872a0d82b0cc6d705ca1b72b0bcb6515995856b08870f2c27358c56956119ac62b3a6c5c0171e32314c00c8d8b28dd583e36d8099052958366bd8e58a1131cec844560b8dc64a9a72cc0171e32314c00c89331cb2008ab04c21b0409581e04a8744ac0b2b4c76c8abcac071cec14286d8ac0305e40474d87a05219a46c39203095a574436b93b100ea1cdc0e49518abff3fbc3349029259e19043ed93010db20b8461b4d878cd240a469d84b11b0e01dc36e91b71ebe4e9aafecb3915a211d455d5517aa1e1e4c4bf8cf1195a2ce433e9516abf71cfc12086b0abeb1fb4a7a8616943b0ec41dd95f5143a576aafcc22106b957de180845c943b549c257954b282e18fca8e951b095a1aec39f824100ee370c14c8a1cabeb0ec436055c5864e533aac6d54b294e577c2db54f58a923daaa75d4eb2ba62ceaa0bd54b294e16dc320952e87633184a5f952707613486230845d072e4cfa1d8c3b1240646da1d8d58d2b8a1244afa84ad0d6a0c3403a80770a3612bcae8861d2bd2057c82c85b7003a505c9d386db0cba09f46d5829501320b1c32785e700a23484103802b04e20e5487994f515aa2d0c5a28abf0832358c1ef83b1076553d6879879312fe26144be8ce3195a23046b58c4522f253d43e995d51ac6282c5668ac5155a2b3c94c8bf5243a3e9446354f595b22d1c56194ef87be0eda690d4ef29ea2b5459286811a42358aafad5e72b8957ce2ef80c51f4157c63388f5f0db157be19480d6abdb19c414486dcabcb05bc0bc95e500f157ae1198c28abd3185caef861cabcf480c35f872117955636ae2872307765632af2d131011d578e5868b311b322baaaf0c23716fe4872879c31321e547bea5391ef2bbf0724a9755c5ab8a576eaed8b3aabbb41e43ca55db966e57663c9897d2baf311482e55d588322b5a167c15d14020b3aae9c41915a1574690184ad0a4e185aae2c3bb1026546cae1c7312b1b1fe43f2558b842a) (ReplayFast.packedGroup 6 0xc446008b211576298c5138b3915ca53e494c8fa526e1532e0108225092201e414e82c50506006c29794d116762cdc3c9898512fa338c6b58c4522f21f3c16b89e316722b9438e895724391dc60ba877107e21244a1284ab29c21afa3b8c3bb0ee21afc42081d3299624b432a47718ee21d7c1dd84910d7e3d2400d94bf00f212aca70556d966e2b947388af716562c1cab0c5711b31538606a8b3729c2595ca6f879512fe2c8455d8cf118ba1a0419f85a4a9c3595cb2d54bf8506562c1624f49a9be124431c8b3b166e53443c98b3912fe598c67896a916421a041078aba85ff040c23f8483136e164c30e8175236e0eeca5f86b505fe0c941f88483079e538416c8f48a9c30084a70829685ff52fc081859308fe46dc30e8175090626dc35a83bb2d260084112848308fa0bfc03c85212a921cb43bd82db0d615526010801b2a3f0914b4642ff8906538417f8f490589538600d941d05620f3c053968ca97f040c23f85930c3a46dc24189b702ea1afc59d8b37297e006caa7830326321deaa5fc4912d425074255830900f150762a0854f0ef53d2614182e529c201e24dbc593236e26dcb0c801a847b2af45848af91b9a2a2a081d4bf2ba208f414a9031020539667a48aba8b2f2cac59d8ae5160e2cd4ab4900d101d040e14a8e59297e165c7b8861d078646dc11e9697299e040c31f8019254e1e3c0fc81ff283a12baa6ace51153d507635e802f06020e8ca4052a78fea3e5a081c295297e39642cb8f710c3a0f0c1ec9697299e040ca6a5201934232b4b424f49960e38ac54441038b2e0a541d894bf047a3dc430e8175236e385c24886b90d6612bc59d8801020618e486f92a68207200486f81031f06193a72cc597297e0a541dd8e592ae25a7c195941c9cb33dc4ab6832b079e080e101878e8b2f52fcaa48597047a52fc14a83bb2d56396420083ff0f8601e43f7879f0a36385cb434e5987760a54b558e590b2e0f642488f492bfe48044a7802312ee24cc32f86e32983461433e4f4987760a54b5594bf2406385cb5186692cf939662cb94bf052a480c30e83c50db61c8c72c45978f920eec14a823d297e3d24901861d1de21e2c1e786d10b2d3da61e686dc9e933d241dd82951fca52fc9018e170c3a59f43348ef19de21b727a4c3bb052a3f9411e8e590fea3d9272cc23d052a480c70b89330d72249c359894f09220ec44b58215186624fc4108935188a25cc3e7870d04660dfc400825505de547a11ec23d2d2252fc14a83b1077612447b496ab2ac25a9ca608f491c2e18748db897512d6024404983c507061e5436d897f0e8a33c43ed87c31cb1530624896a30a36508cb5594c124025832ab0c3bb052a08f47b496ab297e0ec4b5384ad0a36385c30e897512d60f141c186db0e1a1c8cab056ab9b7a184c33b4f498f16184c7a456a79ed208f4b4894bf052a0ec41dd84911fca12b4285851b1c2e46dc3e4897512d6234448d8091129e25bc4bb893301260e0c32f879512fe26144be8cf1195a35ac5dd8c45195219f437796a512e618eca3184bf1c1e47d47cc84e10aae2f02b52c65f1236234401b8bf5145a3e944638fe31b493f961958fe4a9835a8c3098677136e4f841eb828b052201e40d296a5298255bab52c97512d6253c011897307061c3c02d53e1865a0f0404893e0ad471874b4ec3c50db919de1958676a983073406b52018c820cb40be80352add3da6a5f92010c2d08f611e82952d460fdc3ff87ca847b52fc14a8f691ee246dcb4894c12d3a0cac0f183bb092208f41e7828d003218e459d94d116722cdc3c996a72cc7537c3c9897f130a25f44c38cf11ad63114773917916421f3c33e91a105ae1bbc0158a272cc62b9211ed6a32d4a530414a94bf1ed23dc430e91b72d225a740f183bb09220f641e2830d16762cdcb548639003208f498c82ecad532ce43c996a792fe26144be8ce3195a35ac65487b522f22c843778a271656278c5838ae51c1e47d46cc921d017a2dfab52d6910d7d3da614a969d065652fc1dd8f68abeb55a43e754c1ad3a52fc14a83bb2c7605ecb5195f52406530400c8731051a08f418182ecabeb0a54b4e83b1077657d4195951b051a5a4c1e755858e621fe4ac255f5a97e0eecafa56a3ad221aea7b4cf692d3d5a8631c95cead3f185c30c851b02ea01e2b4ed4bf052a55c4b4bcf712ad95a4614a83bb2d2240a489e969706560a4c00c969b82f60f5aaf3c6b52bcd5a661ff87c8ad2f5a44aff82950cd20ec49018e170dae25d44b589730e1a5a561c1805aabff40a41dd95ff0e663f64269569387b253e2b48d4bf052a12bca53817d14d225c2b47cb3715ca2cd43c98c3b1ba95a362a5854f0d6129a63368a68ad13090c00c56618f1e582e19593cc9d4355a475054f9966e2aec59094f9262d562e13182ec8fc324f463b87e0a993562c55453cd8122024c0479562a7470f441eb82b507ea01e27f8c0791ed30fcca0e467785260f5a1d8c29507760c9425783b10a4e16cca0593991fe228821d8c4af0b0e0a5419283bb092234a41d886770b6217943cf87a5240612b4ae883610f1e385c8db807703f2088c4b78091126625dc049897b20961adc35c8c530fca008c25f870d0dc63da233bc295095e161c19285b701f219dc3c794cf0cd225c233bc4af0b0e16dc07c93ab052a0ec41dd9203095a)) (q (ReplayFast.packedGroup 6 0x5332828d4751675180e0aa8c1d0c0526be5628ac71c7a2b3a301c1030a4e12cc4d783bb02aa040c2938603095a1fdc6534603a6f226bc081940b0b660554320863f0776181c30286030a4e12449d7966f003e0084241801b0f1e1af4844832f073a08848288364a75f4ab43c595c7092212b400d828307a641461ec950f29be2ce4a608b20983b1ff460e49af8206149c259904f0206149c92d937902aa502c9d78021090641444d796912a8926be081940b275e055424183bb16fa26bc15a82b10c9e070c3d0c4610f42116a828c10328164de482894f30b2d4ebe081860707764ebaa79c1030c0a2d5436d828b052951d6a9495f4a75f0a541d892ad065a412a9bcc1550206181c30286030a4e0eec24886b90d6612b492d93bd096616b4a058623275e51d431e95c10f1e5864a8d83ab05060c9463983d307b22c843db8abb132a2a8c1bf821526f14ebe3fa93aea8eb040c0aa85270966502c31285ad0d720eeca7994752a373cd4a8154759002509486f9474a9e7040c29384b328164ef4256860507762d545be89af20921d8c15a91130c9d53463c9897d188a417459d52cd85ca0b843584fc58296116a653c63f0c8250b400d41558206149c0aa84b285f706cc9b84155a9e6040c31194cb02aa040c2d682fb29e611f46538fc52bb5329ea7981030c46055417d85270776329c241847d004257fc35a9503288a2e8c0e1864f0132153c96641558206188ca7981552997543c59c8da3166d05561dd81030c0e502c29382fb02aa5a84822c2831e9350941e94155a9e60554653c63f2a36553cac2415585f6007c1dd81030c0e502c9569045064a188c2d985ad29e6120c23e8021092253447a480950386329c35a969302a9329e6538b3a82ab014c35f824502aa1ac41d4875f08bd3d2608185270c9e509408186230e920eec303940b255a0c9431282fb29e6149c1e982b11e921a1c35a94caa9e70bec24181030c0a12445aa89af2c321c34b50801b2b5e1904a7987cf2aee268aad7c2fb020618142419619135e006c32081c316fa0eeca058623056a0ac4ad796a790061182ad7c2fb020618142419619135e006c5be940b05620ad40e183bb20921182ad2cb4300b62d1a3f0c7cf16890bee08183bb052a0bec29384b10c0e502c1d892ad065a25c21d8c32b050e0f5a17dc10307760a54ad783b10c0a180c24896ab05f61e2c19692dd0dba25d47d08383051625eca0595a485f7181c1eb828b281634ea081c103003e164c23f84830fc20bec30b56a3aa8a1af2b42cad715d62cc45868afd2a9312fc18d9452a82f552456052518bd64eaa3f0c7c90c3a46dc3c783c3268d0bee081847f090626dc17d8593003e0eec92887e12c76416403a84b32d0a505a3f0d2510fc2040c23f8483136e2cecae9952aad4318e431e801a8b2f537c2cb569f8c7a5a5e2f295c0ad23153c3a15685a0b21e7c3d28e06aa932bac57e8aa9164e169c5475251820611fc2c9861d236e1f8424189b705f60eec928863f0c761fdc3f2801b285a1c34a6f95490d7a035458385711656598ea728f26aa931fdc3f282e5095600bc35e94251fa65522928c10308fe164c3f08483136e0bec248950f2cc61adc9285663aa1e120c248878f064a596e59c8b2125265832b21c32507e20e64a985251a9be4942b17c6a11642583655d8fad154554c61e782d908b953eea12877100f139ae18284608fc3040c23f87e105f6164c00f83bb1cd54ebe31f86410fca1cc400d4e6b900239ac25991cd80ea4732735d67f0f4a187470390588fc30bec35986b90206120c23f85930776124430e89b7275e39ac3c7832507861e943cf87e10bd23f4c22f4e6b85f61acc081847f090626dc9d78593236e1ae401084b300ee088c23e801f0922200481787e11cd6177a3f0d4df16421f84a7d53af82060bec2c9847f236e54c430e8175095601e49d785e50f3e193c185941ca75f040c23f85930c3a05d417d801f275e16daa98c63f254e006a9d7c801275d53ae5708af3160654e458f42fb820611fc2c98617020611fc2c9801f05f653ac30e91b72a6157fe248958b96765344653cb3716721e4cb318ca6a9d70bec081848308fe0eec4db94eb2b16164c23f91b70c7e006c010801f0c3a41640398299032e4d1c3609549aa920c04b174db59b6a29faac5d4eb0c7e553c081859308fe46dcac2801aa9d70eec08182fb0b2611fc8db8483136e187400f934720b2065c5d1d4eb174555b62308305003553ae1be94eaaa930c0422d826705d94d0e558821515310bfe3e484ab26850bee17d83f70f920bee081847f0906164c8db847d05fe18fc00d82fb0d763006afd86c085f7040c2c9847f0c3a05d424189b705fe18ec8db863f003611f41dd84910e620bec35882e12b9e1ad4655847f0b2618740ba84ab00f230041ec939929f1511e08a848a9803562ca2342fbaada1cc424184ab0d7e01e417d8c01297d0bfe081847f090626dc2c9861d236e0bfcaa45571a7320f3aaa4c4830b26300424895712d42006c1dd86c106025522ac5d5bb079d55c6255942502ea12ac03c86c107760c1caa4c8032c4553861f987718506590a17fc10308fe120c4db8593236e18743b882fe98030f0c3c747718ee21ad424185931e26120c2c99549058e2cdc59d908f130e3b9c4be8c4512fe214c656908d0f1e) (q (ReplayFast.packedGroup 6 0x2de2b89c5a50b3a03a46df56ff8df25bfab88c28b20ea5c044ba56558b0e16d2908c6ef24214ae603b8221064a59526bdcd7b25715c3e2c3940b2d46185c27d86331d855c36338906f2e1a00624c4c2071311519e010866f28cd5c3639395f0ae1719bc281848f1be64182a7ac9c7155a282c52394f5159d5c261108e1d2e065c0610d8289058925464f78a3316622bac57e8ac10cbe128436487931ab6083c4bf89850aee15d440690e318ba209c6b58951104a169437980e72e015c1e02584e8ae0b19bc281899eadc70ca4b715703808201141ca8270a5732cc457592b915f9582627d8dbca9eb3f8cadb521f865a53d490f80169ddb19bc281906f1dda1dc2950c325254201e292bd1312c121c3492b57018096145427456ff87f20c2414596fd84420b12b7dc1b30cad55ce19293992ae55be61898872a8fb1c144ba866f28f95bde2c6817d065a53d463d83d70c7a0a4400b47058ce20cac38256f5865a53d2b79c71909861a327d9cfb313454a4e8d786ef25255bc62128427231d5bbe37692932d9d50fea05943eaddb358c56656ebaae201e2af2d40b0f6e0a2c1ec8d38a9b736149e096cd1d865794a6d56e9a4262b32b73c017232123f6299868c8acb1954328881f118e23f42b284a30a2a19f2a5ed153248e52f2866cd25219a1f4ab72c8fd0ac95b8e0638362adc3489c86656dfa7320c948a9c3d1079e05d4b6f42d3a2a61f4416582d304a926b633789ac846308c438d93f8adbf0a2c03c56dd807e00f4348543d935650f2b6dc71b1edd5b6627d852c920301945c1890116ba1594b6bc81f0cb139962488e6524d95b5615989b0ada71ecc7d391a72da350543db56cf89461bb433e4c4d8e323132b66c0f91d855b2e3c996c9930a5b1e78d96c5966a44343a756c386fa5aec83c56c196ca2b4ab5fc38914f15af65518e5116555aee07d83649eeb19943464b4b8b0e2d2a1b8c4bf06e23dd28f9d6a3281647cab5cc383155d5ade0248a90aae3161c0809570ad6b05cc30c56b387be0c541d956b18832206a961c667258547c611891f0ad5f0e1c54a56ad87be35fab55cad107be2aeaab9c3d50d9a55ca926c7b3132e158c92655739c2e18743c6859307aa0f441499572ad530fcc15b83cead4f0e0c2b192aaad47502c6c2569f897e3664348857129815a4e320863f2d253e5e3fc8f972a695a4e0489470aadf55bc5d7566f8e620c141764d3b9a7654f2b2dc63f24ed58be57584bf161957fe00d95e7879213f430f55d38c161e3a83ac32d20e957062c995aeaae7104cab955af8a06123c36b958b8a9a2992abbcd510fa155c6a0585baaa53164c30c861702ea13dc03c54f582fa2ebc95683d10c3e502c0d4851d0c6d51261cb9448a31f005c8c754f38b26165404754dd8f1a0f5a776c7271dd94de609185f4a68b369c2f15283803640d49a2506f8a021c9436b42fba8161edc32a829d05f539ae2128e6aa0470f943db4a5d8fa61f3c16b940b0f6e195414e8a5c8c1f16d430785ba9eaf4ab4a054ef1918e226417b4d3b89fa024a51ec4fd00351a5e03b906e8c07452c70143bb86fe0c4c1198a3c844b05f45b34103844a180c1dd8f5724da08940818527096618942c392030c06187c34b84ad003e05fc0de8095012e4ef4010925b28160eec69d8b7d056a0ac43d04d3b8d662e8e35b87432d451a5e93682250206149c2598587277a480c301861f0c46502c2d986b70d660eec2488ef12a52543cb2d4295ac5e2652112c3bb24da180c1128fef0fda53d434b873d10264aec081852717460a5400f80210b26006c14d861f02de01e43c786c1060e0cbc110944505892e8e3b88d3b0b0e187c0bd95948ee3164c00d817b0c3d089608182250c46561a112d26d0c06040c29383bb044a0a5400f859308fe187c0ce817f00f206f43b88b7d2bce0ad415896a68ee3149c2c9847f0c3e067400f817f037a532c35a9503288a2e8a258c6ed1d91089690184b10b0e49b430181032816187c0be82250ee2120c33492828ee3571ca6542258962161c301861f02f649b4081852724b60eeca0585b32a52579c35a95d100420894a12830b0ee2006c39585510aa61dbc23081d320462cda936d26d26f14f6e57a93db160912c608185270962164c301900aa99b158c56d54c3aad22ceaa60c233153149b630183bb29823d5c93653e184420d82936c603020649b431186250b0e12449f08295003e11fc241861f02fe025c53294c2a7c3040c936862307761244a6e940b27c20a2c5be526da982180c0818527095a007c901940b0c4a161c1dd861f299a53cc0bf8097012a553c3a3926caa53288419282b32ae153ce400830b284a118422e83a51fa55336a6092030b0e180c30f81030a4e4ef4256940b07762d545be96190e4a1d8c15a801b037a1e82a60c6bb077653043018812a983530435d53e18c46502c9f0878b0ce24ab40be967ca7c3571c145860d0a020ec495693e107a5530608186232816161c30183bb0922530423f84830c3e1afcac5830b16fa412415a9622a983549c08154758616509416253af84662a8a301c60326f3561c08146038206188ca0581550c0618ec9bc86070c0a149c1dd849124b64ef4b4f961920a21adc9668f4905fa4b3459d93af288a53c28afcaa5167e2c8c5698abd151608541c5915ea75f543c16282072ba6) (ReplayFast.packedGroup 6 0x2cbc592865f134639143508e650ec22fcc8c587250e4e463c0e794a0a317089417d894d165e2c9432f89a31c8a1a847328761297225d40be8c7b2de12fcea0587b70df20c241ec9710929b0bec11285870f9e1f4c3868413219a05f419696f52dee4ab4827940b2ade25340e68bf30be65952866c7050b0e51f44ba86f917d2140ca0592b29a3732847228d0f23ea29765e085c885f70bec3c9897d188a5bb417d8b270d7e2b84112879312fa31143e984130f9e1c344bf8cad143e296c4ed89871dce29742c3894d24da1c14b7b918b126511ee3c0841d97821a4217dcd6f083a11ec11287cf0fa60b5c866879312fe26144c38cad17763b9c85482fb1a36288c4ef8b31159e4ccc91392112c99346e4c38ee7215225fc67887d30b0e197c732860f2baa349432f898517765b744bf8cf11a3632b43e984b127b62ab456492991c1e06e4a7a50cd883a11ec11286bf0f2625fc4c2898717763b9c17d961112fe33c43e984130f9e1c3432f8e65219a5754692865f130a2eecb6e897f19e2346c4c38ee7215232b43e984b127b62ab494c842129e943362df8587292a3b0c08095e917d213eca6d944520e6210217dd0a9195a1f3c3e982d7219a288c4ef82fb166143363e78cf10fa60b5c32f8d1b2dba57548548cad05f510766b782250d7e1074598865f0f2625fc4c28cf1177639943b090ccaa2719dc3ac817b2e1952e633882931d1e0cac83486d90a0201cc370943f17da18f41038ba12a2543363e787d30e1a104c382897702fa0cb4b7b92ad281649b23b0c5870a065c2c0ba86250c39107620e847b044a161c35f87cf0fa61c34209879312fe26144c38cad17763b9c866894d0ec249b62c3830d24da59542f983a1284a116c0a68ec28ec31f3c38687d3082632b486687052dee1d844a7918b8cde140c9e0806d2d411d863e984132dee1f3c3868cad219a33c438282d70cbe346c25887612caa179c8c5526d8dee13ec9d8852d0db60f143b79622a3174a6438285871d8646b430e85032d49207e40f921ca19b502c37c95e48ec35b74854858712d60bec28192b32e15107611285870d7e5bfc20e940b00ea1bdc27d93b1129a183c8db852d0b7e52540f087610db655fc1e288409af7029404f8a53097e139a5c9c4bf20f52536936920325662fa220ed6ff083911ee575847b158a292c50789cb1ada24b44ca89019346489c8d3447b8d7e2bac57182250e9211ec557879312fe25f465684b1188a4a647f189cb1496283c69287cf0e361e4c5c9890089df50948a9447b8b0e0c94b7f940b083a1bdc27d81031b7a385c307896f0cde3f5a20ed40b2dbe4a8403c83cb2ae255cc93642258d7e17dc20e89eb145e29ac5978b2515d22d0c57d865f17ea089455f847b122a26843e787d30e1a13bc6b18ad489df104c57d8b4315d2019cab086e116165bdca3e447b8942197c6788cad17de5b3c94c8fe3041e36944178d8921c613bc4818319101a12e423d422596862bec1128ad5216a2bec32f8ae9094233c462e8cad17de081c3db85a507b20364a57422596862ba4112891513421f3c3e9870d08265b7c37b947d2ac25bdc585422587560cc4574865f094229ac4f58cf1195a5b3c33e86e1044a269c77387b70caa0644a0a42258f9e1f4c3868413044a51f220ec6bf04961d2420e94b91af625344a8d16915992536a5c865f12a243344a68ac723162ac2b69c20f05a1253632f8bf509421b243c9802b12fe26144be8cf118ba32b42588d6b177631146cd91792dba1f4c377894d2dc22ab2866c9cb141e292c5628aaf0f2625fc4be8cad096231149088fe3219952e652f89df15c62c7c57a8b3115721e4c4bf898512fa33c462e8cad1ad6311494c8fe30f9e1f4c16b94b91b4a255c38e853b0a6a4adaa5cd3730f024f626bdcd7b15c22c9c579879312fe25f46568c4519521f3c3e9870d08261c14ab08b032dee24cc33785031d4e1b5a6bdc24b0e92197c6bd895195d62bf456086c9042e25426bdc65f0e921e4c4bf898512fa261c6718cf1177631147738d1b145a5b7469290a91af6035462284b1195a3174678865f09421b246cd82ad129a5b4a6bdc56515b525367f1820f1b4a438c43883370b41207e21088c6883b1d2440f841d146629bc5988b2715d62bf46bd8ad70cbe2fd43648793055a25f44c38c451dce1f4c8da8905222e1bca20ec81f2972253452f8a2313be2b8c567879312fe25f44c38cad188a3b9c90887cf0fa60b5c20e93710f6d52e619889db14b6287c570879312fe25f44c38ce3195a311477391172da52536198865f0f2625fc4c2897d130e338c6788bbb188a3b9c68d96dd215225329edd2112dc125362588cad2da5207e9ed8aeb15fa1e4c4c38ee712fa31145938d7b1662197c36482ad14de28cc3a48bf50f9e1c6c88b86f3129a231c40f8654a7b71afcb7f971b2e322b8c57a84a10f2625f462287cf0fa61c3420987052dbe01d4a5c866f129e5bdc9ed571b8662276c52d8a1f0f2625fc4be898719c632b46228ee70fa6104cb6f850b2da55c6635f97190f26261c77390a901aa197c19886c90f2600ac4bf898512fa261c6718cad09622eec6228ee72dba5b4ab8cc79315b6292c507865f0e9225fc4c2897d130e33c45dd8c451dce28b46928564a91703cca45571784724fe2b8ac70d1afd2de62508cf118ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5c3435f830d0ef60ad403a85692a762da215ac7230ff244c461e937b08060ad40f08c90a6f74dec03c5131885a19043f449ad8b2626b215ac7232262088418496e320de1b6436b9603056a140cabf9702adc70e6c337949f01e25c0aabfc5952dc6005c32086188edf040c391807909f65b64abf876f0fc94d560da93550e461a5c3fc97272e5206a40d18c912e421b6436b86050fd24d84216970cae531a5c9bd8636ae4f10a43f4860716cd4d563f89354ae4b10c4a88801b002e25e2b91c12100854dee27d937aae431e2c33882232b395c7e5dd8f1b0e264fe41648750ae3b3aac897571b8cbe38bab8cc23710855ace14596b316fa25ca5bac0e116e95c463729712ae1f188c2c387c70f860ff486b85290a3e5c2eaf48ec291cb239426256ed8cbe5bb2b84cb8d0f8d5bc627d95e8addb2fb45ba867cadc315c4b1c56b3851641d2b52c9ab0f7a0c1c22e564d85c207ec1245639a1c243d2b04c17d0125579615f82bb04e1569e5b587c8aae715243a2556f872a101c4d58221060e25341ae832704920b9c170845d0f7a0b12a9fc40706ba0d9419384070f921bec5b586fd254203d4af4850318a14a860ba8e83254154861ca84070c4626ac31482212b4d4d569aa9348aa27267ca1f548b8b0e05f4196948aaa0f4feca0541b5836a1aeaa5cc3370d0152bea0585b49b630e0c6d8545587122a2a3b0c19f03420d7a19fcaf925222bf210dcb0925222c320dacc61043606d45948b330cbe2d1451b89f314e617dc5a386bf15da1e4c4bf898512fa338c6788c5d195a214c4608bbb1952399419f8aff0ec22b647d3945515860c5494c8903243a217c44894af161e374c70791f50afa02e45bf81ed29dd52be56185f70c7218f4a3782c72aaa0c541ef8bf7068a083c15080b705a258e4b5954559652197ca2a8b3b1d8604045f494b88ec32d145948b330cbe2d1c576879312fe3174656833f15fe25f465489851776338c51b89f314e652bc5618761161e374c6cc91f50afa4a64af054db846e2dfa3b0cb290cbe2d143c98985177618e431e946f084a2cec3b087272dee1c144b954af8b0e197c1ca9455064a350cb66907d043a536c59d433f89421b243db85a5040e0f6406c833f295e2b0aa7ac0b701d952e62c3860f1d865b3431e81012971536eb858972a34b1dec8d286daa9735c2cb868972936b1ffc3e5846503be346210dcc61036a2d145a3821b15b21e4c4bf8cad136a3b6456149b5836a2ca4599865f168a1afc3c9897f19e239944c28bbb136a086ca2a8ec302022ceca5c84032e1d51561ca85870cbe1894a0584032bf22cecb859454a9732fa4a6d49b5836a086c56c8b4716522ccc32f8b4515fe1e4c4bf8c5d195a3b643db89b5158551d61c48a9086470c8c6d24e1195fe2c3c8ab953e936b0f6435f839513690c8e871832316fd086e0da821b16762ebca5c93c1284a25cc670c6f72c11086e0da8ce115fe502c3108b3b07e61be41458eed20ea51d4a838973043656ec1ea4ce1836a33845a38b3316522d143c9897f195a197c67896cf158628dc4f98a7325322de45764ce1836a2ca45a2832507e23384a7a8b330cbe1894a05879312fe26146788bbb1cca2cec3b08be90516541c1ea4ce187e206d4a7a81b515fe0fc45a38b291666197c5a286970f2625fc62e8ce106fa26d657689b50d9133860da8b29168a1e4c4bf8b3b1666197c67896cf06622bb403386ef19620eac4f98a732696061c5f48eed030e064c03c8e110a3a58242b78ce0aa0f18340be95ed12e533866708972a9b7161c30b84fb1b0a4f0408194db0ec61b4c76196cd0c6654844b954f5967652e65d793c112e60a4c1958fe507aa071c0ba8be92e1952866b68b44a8fb0cac1ea5113839e444a936ce2f1285495e17183d0a19b0c544384def8c2e37bc30d4f678c46360c76d87c31a323d9c0cd94a71d85428e38084090f953bdea12842508c138be67888532146240a64ec01d02092fce77b80e7193925361ca822104e1207e71780ac85f70cdc6b941b598c206d2112c6810a2e1bca0dac1b5166e06d45908b2b1672537c6b787cf0fa6349438d8a63144e278c572879312fe338c656881f0dde379415587b4836b08942c382fb13d628bc5358b2f164a2ba45a1865f17ea253456a8bf3161612fc8c58d63134626843508ca11c8a32b446090cd1cca4dcc91a85c92422489c307871b17062afc5ae81b52a0d462e25f940b053a358c4d189a1134e32847228cad1dce48d42e487b70caa1c6c0d8937097e70bec4a68ad50d7e2ba45a18b2f164a197c5fa8a6b145e27ac11285870b3217dc2df8bf31ac6268c4d086a11c8a32b446090cd1cca4dcc90892271066205444b918b157e3b0cb6681012bd25c2c27d807917d225d41448671064e495a8c5c865062a541cb598873018205ac2c18083001a09fa866ccf1195a4dcc9ed4bf395aa161ca0586210c4a1be418481031ac6268c4d08e45195a5c2cad482212ace5c224a6c2fb0d7e2ba45a18b2f164a197c5fa8a6b145e27ac1128587129a268c4d086a1194239146568e6526e61d845f990cd1616183c91a8d9923ea2afc38d857d1fc64a644178da5101a231c0f181ad12ea55bc8278baea19b089417d8b2f164a197c4a689a31c8a1a84732876123165bdc4ba95132199462e35f822505f62d0c4a689a1195a) (ReplayFast.packedGroup 6 0x5ac625f96b114ee01ae0358d62ad63197cbb3569f90ee21d2ab8c871126a2fbaa4fc4a11dfd26262508d1d062221c449a890717de26242d04d1d89420d7c1ae80d9040e347292ec1f300892406b958801120146e625f8d4892035cac480949f216a44d65648ac71c4e2b1285ac749216a272c5258adb15ba433e6fe8d62a16b197c35c9135237242d44ca8e4919425a7c54d83852d6142d685a86b90cbe489c9088cf1219e31249b9957124b946e635c865f128625245dd8cf1195a433c4778ee7134a312492e96e30092489c8dc803f234d44d632f86b9226a26544c789990d422f5c6508e45188a3b9c62493732dc65b74999969f15362bbc11891af083246041f181e6a26b42d432f86b919e2433c6249373226a4972bb3c4bf2ecb358c723ce471b8144d69139211226a55c292ed25d153555c66b189a71dce268c72495710caa06c411991fcaae3197cb6e82311b8212fc25e8a53170944d69138949177623bc77389a52dc64ccc89a551b8b1a5d9c2ee549fae56044c34586b924a2484c4e38a47152a2b1c5058aad2aba2b14974d2930cbe5bbc2508b7917de3d745fa892b1286268435087850caa08c43e98fa70b4e06cc70d52518b1a0e6432592511b4e187c30b819d0d2e2fa41119467274e011c063949ea4a31634325900b0bc655944d690670c32361c27d86970c6e06a481f51b9a44e139c27280a50942284c8d34901ae561ae43a489db143e2b8452d8acd237255c448a8ca1195a24b448051b9ae5616fc54f8acd14b6287c89d804908320c6c1198385211622c445a88b71c9232b44608c851ad63b9c4d182a304b64f5c9e28ef1059a585a089c11310025caa089cb2b16725d9459d972b0d725d94bb68b210b0e537ca8d8ae515a2278c5138a63160e2fd48c5921324a22c1c25f8aa314c6289c4f18a8923724ba424f8935131e46bc9ed92270fa636944d18ca11c8a17241188113118d23ae475880eaa371794a8d576d96562c84572972b0d725db457b976f094216fc5688aa322823bfe0248419070a3bfabb7d76516755db657b8ae51642389c583576b803e049abb4c419158d5d9e2ed8da720cd5d96b9587f50fc61cc43f3965b2ec710b4aca57618b0e188c7d5575d8fc65d743f3575f86fe2afabaed3e91e85419e30b90670c3d5d6e08a838506ed57b621587ec8c1326ac30486fd2bd95d669e09757ac0218625bac0e916e95d5618d90c0aea710ac216918ea25b44b458557518a92141aba7cb0717522a22ba6c62316e55d2e7d787c89bc32bd45098a4f1bc22bba0bfc097003e13f40bf861eae931fcc47c5747956e197c55c5745812e02543a053e98a9a4fa2ba1c501133d5d06175842d1c134e5c629801b0032518c00b897912660c6c2b88e08ae7f1404506573d8382072c0ad52db802e006496d8932ae770e5410e8364ab3f0e54acf5739965a278458f5737aa0a433a5cec4fb17395cd621687ecae6710ac2168f18ae630c1c22d572fa0da1eca191cad715fa0c8c586572d80ea14ac6f7572b856a1aeab94c73108561fa29a7cf3b269e3b0ab93c431011e5bd62ca96f4aa3306f40cb9518ad87147430f55c3803251c2a97caf5298236d2a89cd851d86071ca97538193561c049c0499b8a02544a15ac2b5036a1fe4b61899b1ef2570c0da57218e621f929dbc31b07be4edab61c2b5036a10b4215918f20df1fe4b2d4f8f97d241ba4cdc7e90e462cda191c571063621c20f3c65f0f6e265435096cf131e30b448584a117de019c2ce85a50dde1e142ba83b50766062c0f383228807230c4cd87b6856b06d420187f91f1e0ad4b614a1592fa2dc44c28bbb12fe0e1c119831b14295c3618d89030af62f04707440388061afaaf0c6130a59100e0da87f91ece0ad4a6f8b211f1e2c1c3c9897f19e239944c28bbb16562b9425f8691045257841868587072a183ca05840304422534648836502960142a6dc57b0afa536ab71ca5f1af6292ab6fc019003624cab61cb2115ee2b9425095ceacdf55c45704f578c0e3d5aaf0c9871dce42a44be8ca9130a2eec4bf8cad19c6537c5908b2b16722aec51389e315ca2c1c25f929923ea3664348857d2bc155fe348836f10e155c658f8af32ac22c0aaa5cacf15922b14a7f8d98a7e72bd45778f0f15b5377ea8c801b1bbd3e3e2c6863b26aa596c4098731250627e631d89318396071c9a2861e856b06d439182b512621d9437a8c3d036a44c437087e30c7e3e3c78c939713f246aa9bdc42f0e0a0242950d54b16e7161c30c952f0b7524c60da87230d7e24c43fc830d0ef64a845b9863f0ad14a8603a807726f52dce39187e2936f19bc28189b6926330f40da476f8ce21b6436b820112610ad60da8723056a161c3b7876517d21be437b862513624a849da9203095a1b7c010957e8edf06d415a872302061afc4d887f922622dcca05876f26f52dce1ca89b10442100c648836501fe07824d8c0732ae10ad60da8723056a1d943b48be90df21bdc9aa879312fa32a4898840513620e54648845d033e10ac1b2821d2cb6005c00d96e293635b7c391913116e64fcc11181f913621b7c2808019085659ba5b9c40522621f94b2d96c3082610ac00b9191272e2dcc62956df88525b7ab81c39b02ba09b41b256e3a8c6314c4bc956112dd55fe9b087e4a6ab18ec3f142b5836a1c8c9aa87f92262)) (q (ReplayFast.packedGroup 6 0x455c9624bbd819e5cac5de92f1873a30743fe888f2a4255bc4d58ce5029e4fea8c5caed254a2bfa89fc571237137bea858dee977b5cac0678113822630743fe8399227e101c44789ab181226c616093fb177a0d72415c2332771044e3fd94a913563b32067d18b2e56033c5988113165a2b3c58f86e310562ae423a89971e362b8c2b192f09057033c59581131056462cb9586bd073a5e144d8518b8226033c5988b33165a2b3c58f86e323162ae423a8e11131d462e067882b2ee65b345954d41963e2ae4b078aa0977b0324082482b819e044c2cbcb3115ea2cb458f9739132a1a844858ae3094220aa201c3df08063502067d72b019e5dbc2cb49f9a1e62a4cb3a8bbd26ad165eb9589f90b2e550a6d4c4d70aa1165e06789f902261af42cb918b283e2b34b95977929be36a2a0fd18b2e56033c4fc81130d7a165ca0f977515a1507e32f8da98fee00bc1d187e70fc60144216870d25424cfca058a31060e26542328e451b5257928c5c0cf13f2165c0898b2315ce2af4b958b090fee00bc3f387e31516104c3869007177a3c3a4fcc11313f2374e59f8b2715d62d1c5868a5d897e403468949f98b2e43cc08993e7019e27e45918ae116522c0c9df8419201a585c3c0880e93f343cc32f89f90dc64a444f98a7315862c3c5768475097e26546508e4510e6203c6e9857b0e2229724fccb41157a27e41ef8d631b0a26840af941e93f32c245a089e71456299c8c58ae6819f044c067967b0b1a27e4b954d7f802e24ca067cd7f0226581c06781132e565dfcbbd5617897e296c50f89db2c2e268c783977caeff163430c86171b4e5592b07c37f1451581ea878b392efe2c82a4ecb3f0e1e2d1a9dfcb230e1e2ca23b7c0972c0d033eb95859702261a5cbbd951b0f4a1e7c3b780cea0cf19c42c690670bc64efc2a6960e8edf5e1ca3386712cfa546c2f4876f0a02369c28e949d00f24cfc6c581a9060211923b7d51b0bd21634833861f0bc606747e993bf0822560c22f40cfaa3617a4028978728ce16343c7876f2cfa4e9c06793448edf08040fb876f03fa1b742a4827105be1d12bc3c52b0e155deebbd925116822bfc5948aed01522c3a6bfc597022653f22cbcd7f0b0e5cac0899773073a165cbc297870b6a544c3cf87e6af0f35fcbb985972e560e74310940b04423ccca2285af06c95e162c3978693635cac2c3864b073a5e144d893e12f16023c022804116e6502c11095e506ca16bcad54597ae565dcc6bf81132d9a5dbc2cb56cdae560e742c381132d9a5e1e90195d10206185c255870b0b664feab66d72b2ede0e742c3811313625e2cbc393e1ad9a0ca407c93e128155e2e4d6817f09b15e26b0b8b28af0f192cb3e56799fa6116aaa1d75516714c3600c95429a7f34fc346515b9c8a328491a8aee9aff59ec6bf8afd2ee62bac1258b270cbe044c59f9785168e1c3c51989ef15ae0cc418d930c9aff59ecbc2811327ce59e45918b290e1e5cacbb98ae1073a044c59197851652546cb0b879f1afe26944d3856307b23c6c773875522b6196abc2c58d2e56044c4fcd51b0f3e1f9cbae87e313f23ee41759282af07361c4fe577f96764a4419f806715cd59e6b959773073a044c9f3967b2a3617a4bbf92912cf22bfcbc0c4a115d95dfe32f8b4113ce28ac5338af915ce2a2c250806708320c6cb7781e70dde1f4c1ec83e31346269c4c48da51216392477390e30b4a195411b813106f55df66508e452876171c1b58692a7cf4f9c56c567b822659ecbbdcb2715fa5dde5868571167e3d1457557558fee1f9c3f187392e6559eeb3d8ad1022659eca8794df15ee5d54583567bacf6044cb9597772c6b2b1c5628acd094258d2bbbd7652eee5de63fb87e70fc610ac21687392dbf005cb6f57778fee1f9c3f1842b085a1ce400b801928c6006c96d896f21f625e2bb2d76516515dd63fb87e70fc610ac2168739272d5dce08986bcaecb197c5a08aff161e5ac63719754acf7044c48093e7acf62b4a928d25115c22c8c5798e3d1605494610d833f2522433e7138ae6920324044ed8b2315e62c0c38785711ac63a8c6bf89a3134e1bac1f18ca11dce390e702971c9203086c19f929113ce299c8674113ae561ae402981130d1624045678aa11666390cbb79213059e584420c831b150e268c1c28e4926ad390e480972b02261a2c7218acf2e561ae49094e439202044cb9586b924a22bd4b958ae30d162ccc58f84a1160a37d44838e11988a5842480c1132e561a2c35c805312022bb456c8e112ede2c3c25f8a4d161e2aac1678ebf063608cc548894b070a04547814e11ae56044c345890116522bb457f865f168e2b6435c8aab1c222b0c18a83df1c853846b9581130d16240457f8aed1652128432f8ad90d72494418d8e1092035cac35c890115ae2bac9f3976f161a12fc593865f2eca2aa29f3c9012e562c9c32f8ad702261a2c35c92132e56044c35c92512d090b3e07f839f0bd60b3a480d72b12025dbc35c88012d622b845668a9f160612fc86f8a8508324f9ab58d72b10022404bb786b92d622a5c5628add21be29f420c8233022a0e146b18e4b06f15dbe2f2951aad63197cb95880112021ae4b58976f15915dc673d8942aedf12fc54a90df14f64bbe9778dc0ad635cac40089010d72437cb588a9b150210641c2881b2edb3924bb3c9a31ac5) (q (ReplayFast.packedGroup 6 0x2b5296fc1dd08c543365858571165e29ac4f590cd126a241cb5290e112862c9496f977da15e5de45c1977b81d2167abbad749166d4b7e2b88a2f14d6245496f8c0d2eea2d72bbcc6e7042e2fb2bbac71304721a3ab52cb0b0ae247ec5a18c6116790c862b98320ab1b161cac65531865a54c28f7c62323dd1f063e09030a7ef10149fb549987365262a61c749298551069c39440ace31ccc9aa8669259e34143f18645186e0b8c36f950d0a3e2e8498286b0a9770dd408d81192975469e85491a6864300a41905371a1524dc2991cc2f2645264e9b18992a26749248994de1939e3782ac6d58d0b69487e0be921e996b15c465a4ec7807e3b1a7dad3631f6926fe26189beac174e1cb524ef181463bc2985c02b261554c63c5960aa8c31094a9851efa3de59526c5c01b1b150236336808ca8a340d4a3047c18f825142a03c077280d4fde03993f6a5530c9495442358cce08d296dc01b25b5590e21296428b6716ccb3854998b0a52629e4c02127914f9631d93e493830c544e0537b8e764dea4a6c3071299530e34394c2ac4f05d4b13557d8e0255f2a77c31529dd535ea6b93c0ab97073cae554ed864e53b2a20c2c3288152562df9494a763161c9d85351888e4d42834c67120d1428e3ff90a2ae531fe4b9456558c465952b14c7892c5154762a5951ca5ff026497f539f8b664e7ab1ec3c32c79592e0de964aa5bb0c9496e5383837a4e0a9c3c2c3270d5dce5c18da516ba08d45bf52df922a046c89751fb862a4b7c76c4c59a3f6129a11ac713046a1a3a498c65f25e5165e2cb932712612de6387865f254a1b9437384a10fa231644d189a117ae45e485d8b78aeab0e9c1cf9502a8a754145848e0515153eae24686729e8b147c383496d95fe3d145a049318b2e1ff44988597019e3eac3d387a90b1a25b27a2cb29161e2ccc8ab8f4515d924c62cb80cf126237a408949319262165c06794532a0540368068b28a8a726ac60e82bd0582189c63f83a32d4a514c13957418efe24e42b449318b2e033c3f787a72e8224c47a5574198c2165ab79c7f72de624c63f1975d0fce3ee439d8930ade71f8c3f3965b0e6224c2b74c27b04ee0c0412456e19dc609e2880cb3f168e15c48804dc78afa371a8adc9a315b61c3c8ad5357a6ae29da725ce4b15fd3d3e3fb8f4e9c972ac4bb48a7f1ac6392c80354fd874a1ea2996c2eb0e8d49464589006a3230e9c3d75067840e0d9275ed61919ee1b726c8c1a303a135062b88a09871646724fcc67b0691277632f88b1116a39244818bbb134615ec2be96f31a1e3e945b048a3840e27722cbc0cf0b2e28243fb87e70fc6104c3868d4115ae2cc457e8b272eaa197c3d487a71b7e5d7418d837d07320e8c547832313f253244518e549a83165c3fb87e70826282475e837d07320e8c1d290831e86420c879932d146226544538e491a82422c1198a9314ee0f7c6c84f4395e62ac457c8a2915313af62cb87f71e8536fe59885e92eed28262cb80cf0fea2f643f3965b0e621ea41be893107320e8cb99842d248a5d0400b801b272e00644519191141224ca498c58d12624a0a2cbd6e90b2e24061cc83a329f9165e48096e90b2d353e59989df160a15c486085c322963af24f4c9e901392406b7489011a9e2b5c4f78a3314de2bf45938b47167e5274560865f062a419c9288a8f01ce0e045b289a31342269445388731c5e3c6c8d18dad042e429c6df5067968e5b845864d4fadd224049f3906724a2353c5488aff16822ca456180e70dc60c541c089c09a9f5ba49f3833f265a1c3c51892911a9e5e22996d0f3157a2a2cb0283df0702039c68b5251819e302a833d3e724a22bfc5a08b29161e2b0c371865f062a4302480d6e920ce240456b8afd164e2d1c586949d0cbe15c487487cea0cf5ba4b03977f0b1a192cb7486972f0e519cb3e83290f1e419c28e8637288a4cb2480d6e927ce2404bb2433f867e2bcabb7c2bf00f15ba6b74976f07460e9489f500187024002bb7c0cf18315ba60678c1aad9b031c0cc8104849f17a4127567586221e145db835eabcb197c89ac4a12add3ffe89a8acc9bdf34fc6f786369a7f14ac69f4f43819e1ea26f7c1a90346119269fc5230efd23e67ff8152819f5cac06788f90b0e335c311879f0b6e36142da819902062dacb384bbd95922a545628a7b097e158c0248d3e91f35cacaf286b9177a033c3f787e71722307447c842d0dc23d0c2a48def2e5a59d49c6861f0ade2cac5908af71b1e2b92b3dcab915622adc55990fb155d59d673a9542ac2f039c54455e58d7a31840675543803e1654ba8861e9bdf1fbc3f387c31f5e37ba5dec0cf2e562ef4b0b977f2a361e943cf85e900a226ac3138c1d18fe0c1c16096a504e2514e232958303822e8289fd5432bc940365618aed1556169c5484bbd977a43cc067972b2c2e1ae4a29900d15ea2ccc58f93f315c540368799453201a2b345708b2915e62c0c20c913ea8a72cb457c8b230cbe514ab0bcbbd019e5cac9939502a7e71d2460e87fd11f21b84a6f95692549403632f8749183a1ff447c86e11576530c8068ad9161e2bb48ab8315193d4036806865f254a2b14b708adca01b40349f955e5a4262b3aa29cb0929c6514aaa1d5432dd155be92f859caa87197c90991db158e2a54562955d14f612842d387851eb9507e5618aed1556) (ReplayFast.packedGroup 6 0xfdc22e84650826074c77e87d69a9f1e4426d93271a9e1fdc214905f006a4dec86191292f2256be71397929a9f4c9c19f910112da15c4ad78ab9163e2cb418986e3263e1ecc48a892b134226544858d4eab5f56bc5918abd14ce28ac4f38564ab5f1c3c94887cf13b6287c55b83131e5d440619f9101166155266f38907188a57d459d54ff8fa621846f354b78a0254ec30e4015921621cc2ce831f063a005275dcebb06e53eae3fa8dfa878b0a5c1e2952d0c3a3eac3c747d7aad21f5a670c3250ce20a4ca7f94b70e4a00640bd83d519c24e62696c5711a5953fe3938291296d0afeb6a8223057e41d219fc33f15e92f56385978717a93ac62c985031d6256bcb0c95b320155086320972692e7385c4b953cb9346328483f53818c1a0f4a894c035127644a46294f75a55a0a5a108c4c11ee901364128da5009a084412e5055897e41529bdc641267310c43f3532383e60922800d2a70fea596c80093392f214c3e0eb8654a5e312fc78a52df99e23174bbe515b886244a2861d05f1aff35fc89496df006b430c196817d006944a60bd867721d135fe21795110862006c6bf50e9812a1904b9390cf8a061dc2861c73b05224dec33790b58a061b7a82fc63f1276140439c8e8f2a7654f430f86972f0e0f2c36d5001885e5c927ffc6972f0d3b2e3fd938126fd36fe3e987cf08261c3438245659bfa1f4c7138571137e197c189887310e2107c49689350ac9365633793ca96eb2dd41a14b49adf226524d7c313217d250608d961c867f0cfc57f48e58cbe44a226dc4db165e5e1426d88e5168a2b54585894115f5239626d8b0b15aa2cbcbba831b164a197c57d88e510331fe440c965b1ef25d4cb9048e59686430c59e48198ff21f9cb2d975289b7136c2cb88190f021e0c8ad88e515ea2cc44d78b3316924c7c58f4b4993425842472c4db1032197c56684db1032239432f878116062ca420c91b915c1239632f85970c7e19043fb92df0b2e18fc3208ecb0fee42e45918e3d15c120662cb881915ea2c142b889af16662b3c87496109033239440c9635022636fc40c8d95161a2bf44f78a6f168e52742b887cf137e268c6508e451692598c2e14d959b7e20640898d95161e392e10d8b029b2b36fc40c81132eca0cfc4a0c5712c6520667ff85971b7e3654327854f0a8220040898941161e2c345818d63216a268440c87749283044cb4289410ae236fc18d887510e238b44398c7711de263c01f84bf2dc64c8c5764d95928220046df81130732165c0e781cd0386117c23183d91b2a2c3c9878b0c9b2b5a1418685711c96014c0a987b701b236527bfc90b0b3d392e2b887b7132a263c4cc890b194231147738de7225e5e5c32a813120bd25066df811315fe5da43e989a3194258ac2cb8af315fa2bfcbb487d313463914724831b15de42d44a094c106f617043484dbf8226165c31f86410fee392c6df8f7e82274bc40894dbf8fee56aca7f90b90ae240045938dbf25ee2a3a800d0cf1c7a5ac45704e4b8b2e190431f8e4b20025e54a3195492f2544a618d942091cb165c5568ab3156215c4b528abd2252239456151298b2e18fc32087f7248a46ac89487e4ad4b5a9490986b912815a9631f86412f2a46aab31c4c117821a3ab2fcc5d195a240c70e9674ac6743a46b152f786364bda866c6e10eed136e26d8b2f2f0a136c86655398d7246428f0d6f91345239638787cf134643cc43944db91ca456ca9c8b0515ea2b3c3c08b3123c23b644ca8ae3121632846fa84db0b8554e632f915b159a197c593966f0fbf0f7c3ef53f39c6e401a4a0c80107460c344a2864f039e25028add32729bd3dfe5688f93272d3b2ebca96de9c571df47bf877691cb5a944728a2315ea277c5828acf0ae20c544d78b3321c221cc43a892b1342265463b977b1c56469c5984e2ba64e2caa4d7c63f0c82314c3fb842b1d961f92472d6a5066238acb1989af15922c3c4e98a1715de2c2438787cf2c72268c4d089a50aee15d43508e45195a3c6cb2f8b0d183a2c0c37093f31a16344c3a789b90a6623924d7ce2b22b626bc569515ba2b615c4b198e2b062a54e499388731206268c48a95612bea2bb28add6331c562be457f870f22b61f3ab19c6410c7e58cc9cb87f708561f9439d8ad0ac6738ac31f864129fe1fdcb1990b9a8c610ac85c56338ae258cc867978b264e1fdc21587e50e1a598abc5c01700360064bc98f47126558ce2b887f72f165ccc3f2870d1e4e12fc5754f9388563e4aa7fc7f725bf5e4421587e50e762bda715ce2b29fe552c84c8914a00318fc3209795272d38ae1988c6110020c54715900125be58cca9cc3152f1654e296fd0010c7e1904bca94630ae238b425f9792a0030e944008e4b24260c3435c89450c9e073c96f4e4b8c7e1904bca97909c570cc46308e2b2002392ab19cb0f161a58cc8f09213131e154c18686b9188a399c3be5001a0022c3c58691e72c65400618a978b13de29bc5198b47151e575480057979c0a2a42725ce4b15dd38ae31f86412f2a518c9ae97911c560f7c6308f18af2b10acbca5791802e006cbc857958fea5c82bc9c017003600644b750cfa19e2c8a85cd0b90fc95e4600c8978aa7354e4575578f972a5bb2bc6c01f00420cbabc5c57123f55e262bd84c11c595a962cb8b2f2d4a5e1632f8b24ad4b165c866cafb219a)))) (q (q (ReplayFast.packedGroup 6 0x91c19283f10732590c3c790411a9d091e0898b8b1bde01b40fc8f051002436c31e858d103e049c31c83ab219a495c12389712d421094182918b05da38ac1e2933f1dee14ac7be43c5884a16341e283c1079a117430e87a51b4e177a1e2c2830b1a207c3c783c51b921e94a30518b884a1c34172918b07b254541e95257865600643c78425060a0a340ff82ed079e1c341ec918b96763a9675287ce82130cb40be801701ae12340d281089e0b2cec78295f4a1ab17a42ed4de193c6289c5318b848913276c50f8a5b170907e66f088011bde044cbbf869700da2e2c1d5858d21b6207c244832b0f1e07e481790cd15ee435458f8aa115722b8c2d38a86a1ab2cec4f18a2714c62c8455d8aa321aa2b928bfd3af0d21122640090db0b1a3bb4244878f22fe109c21295fea2ff1634776880126f64cfc09393450bc6187c265963d2ad937866f7806d1bc13bb602380430bc501b66f78b8b022616348c588011dda01b48bf9256a4bf5a1c2f490c2a4af40b486d8979124e25bc499894f12ba430c11983850942012481782071a1145fe31e86392dee109400b50c392f2249c4b7893312ba169c4b54eed82261634861902d1dd9430e2c692e89ddb044c8bf84fb0dee430c7768046a31737bc089858d067e495c31c863d2315495e6f781130b1a40b4949517f8226163492f977e9bdf044c3fe90db17161f04213858d264e207c09384251bde12d42f186392d4257326f7d32715ee318460e86e1264e2cecab48b21165645fc5724b8b82262e2c6f783f129da0d046f09257252537be0898b8b1bde0d0492b8de0a7032b041898ac1108e2a3a92bc113068218f431c8b8b01aa16348c5d02d1b16109414896f72cfa19bc2818b7d0dbe1b84386918b16663a8c598518ba4ae3a8c5a08b290cbe462a92bcb27167e2bac32f92a49bdf044c1d18b8b2efe495c6f08801061a1ae46f7537b812e02540bd808f0ee20a5c28e8f48a4af044c5c583a32efe1a5c2c6902d24ae014494986b920014a4e089858d20165dfc7ff92932cfa4ba6b7b817d084e109463d9282a5271224ae0525f8c6e05d430f93450a06010a92bc1130b1a40b45c585e9237a1774805812100865dfc2448fff2b812e2e1d187fd183a0fdc53890db1356582c1838b8a8f831ff43e08a70a2c72cc48b18b26a37b1ae4127448da4ae0f52036c66f0a065a84393806c8913123424490c28b4f0c4c2d3512995fa2a3ca0b8ac1164e2aa457587851411443e7d091018242177a86ac21525d1433657e8b2715d6128463950c38b1a559430f4303860609e2816c32b2379400611396e8999716342ed85dd1b4e332a797d73916613c164d38ee7221d393630f90d50c313786b038b2a9a9f5a843394d178f9214b4a114ce1ad8e2692665ccd90c3d2f562c685db1b4e185a259c2c317a90afe29484b284374e04ae341138f22136c089821b0fee10a43f3937b0c7e42e210dc1130f22136c10d8ccb15662c1c8178ce106820afc4bd96d504461be45be4ccb82262c3c10d8c61161a1d245828b030cbe2bbc50b831306822a6c10a929306fe08cc7178cbb910e250c4d0825527f208c47d287191de1086e0898b03161e2c1410d9327160d2e2e2328427267d297e72687d093bb345c3db4337a4be3672089c79109b6044c19b8325205e0fc44ee84291f565b541e749dd866e0e643c884db064a0fc41af80d9022620044ee8af51666379ca7f8c5d082624ac6ab845e93bb0cdc3c884db064a0fc481789dd01aa2bcc54c8aff2daa197c1e784130fa62b6c4d184bf1c8a37024eec571066e0e643c884db064a0fc41af80d902262004b21902f14be2e2c1e7841316422774a7f8aec971740b4b6a4a5f87320c941f8835f01b240bc67083411bce5b541118907079e1be466596b293bb197c68e4337822620043c884db066e4004bca965b26f6314c2b2d5af2dbd0cde0898c610e920cdc5118a5f15ea2ae458f8b33166215c4189931f1162245449589a1225e452c3e78fa50fa60da45c54337822631843c884db066e03545588af315fa2a6457f831306fe197c5098a4f139e2b6cbc484bf17ea27746e08de112862eec722842119e226947d391af189a1f3a19bc11318c21e4426d83ab066e0d0465d8e270e92283c5578aed1496272c2b24cbb8ae2276c50f8a5b156e2ca454f831306fe26fc79787cf1f4a1c6c41d966f29d6247478892c28683200465d43378ae22004593865f15d6578c250891518e63c14678830d0d721c34866867c82271e4426d8337205e0fc41cc81130fee10a44e2964308ba09ac15c4113866e0e643c884db064a0fc41af80d902260d0419f8b1f165a2cc43718b5b1bcd0d0619b8113067e0e643c884db064a0fc41af80d906620eac6a78de7120e31744858c45195224ac4ca90c10f661bb44ca87b70f6644bc85483411f4e5052860cb29277e1f3a6a7c33702260cfcbbb8b26866f1e4426d8d4f066e25b486083ab15ea293c50980d515622bcc57c8afd100e2a62860cb2b0fee10a43f2870d29be3c14572496d88521fdc1fb8a710c4e1f5ea2787c0866f353ca6f87d72a1e0cfc88090c12a921ecc4ca898f0d423114afa8ac316520cdc33f47d79a9e2bdc3c884db0ffa29c460e89ab057a353c3eb896c9df32aac77c8a908faf1ff453890c307461f0420983a50ae24f2c3eb50c38ffa) (ReplayFast.packedGroup 6 0xa1c1ea40ad80260a54a9d80ad0f1e579c04942958226150c3c48669052a53740be8ea9ad863aa22a1c0130a86109ca9145438026044c21384252ac6150c90f85930b2a163404793fea43f044c2a18013243e05ec0be83cb273a4f047ff8b7ca43f044c2a180130c3e186428e85031ffe18dca8681a7243e023c9ceceed29fd4dee2c98595282d18269e58ba117b61aa22a1c11329da004c08980ad0a86008419594cf1fae18245d184d3084e587a5d1c2eb0e85182619593eb0c120a4c3e483d502ea2daa2a1c0ad0a86164c99393cc8a8702b42a1878f0792187c99393cd090a2e8c1758ee185ce1ac2056c5950159150ea0b85930f1e32341e486290c3e3b8424295148027044c00986b31d965bd49bd858d2c3a34d45348542a6f7004c76596f502261acc65b937b0e564d1435384cd0a7e024c7fc88010efa11243d4537b9d965bd408986b31002150c1958d69003205ec1e887a9074a112c9ce454390023b2cb7a81130d66150ca0b8593191a1a5c9bd801b060a1cb47155417808a011c3564c8d8c2e18640bd93cb090a011a2a1d6f51b1656843908be9186e28640ba952d1919004e0898f7d2dea004c2c68543012e13442ed85e30bd2049a2a1c113002616345348542a0172cd4a0b8b208a87044c7be80132dea0a542a1858d2016590cab286188a871634b7a81132c6a3ffc30b93c10d8a1c14776401382263df4b7a82950a86004cb0594e1065656bc9a286b703f2574c1e855af9efa3fe411f81f8a9c30a54089953b279a402c5b1c4cd16c50a5665b81128027150c0898f7d2dea538414a80210656004c35b84d303f252f41e782e50e85004e195801302250a56a7081131efa5bd4a8793cd0b263c4caa486b716722c843d98999052a3b9c57284a11f995526a879515096a443aa70c54302263df4b7a8d8b1ffe44f4aa44f7d8f8218563fe8cbc8a87044c5d794dd0c2a56bcaff93cd1efa186c0ba96630e0654c425794e10d6e07e47fc83cf050e01e429685430a7e1ac20fccb391642543c1ec83f10f6e07e414a54e1a68a3fe4a12852d0a8614fc3534f7d813215249d784f30a8a1adca1293ad0d611856b3194e10e063df42c98baf0ad6134c30a510fa21e2bdaa70cf7d2cc62ebc6c593ff8b2653fc0894f7d975e044c30b861902f659f4ab18f7d2cc1443e58393ff16713df67be96632a5212141f9910f079e56ec38194e0acfb18640bd9663175e044c9e094feacc71ff453856438d2e4f34a3d848f0a3a18dc7f492cd052d58d6b7a858d1b1644f4b14c01b00323bb2b0ec66b0cda3bb2ab2c78f065651ecab2560ba052086c7ff5607a2862b92affc099012e164c51e8616abef0c4c55b55b395fe2bb45618aab1522282459455af975e1cd49e087050125004e3c782430c16004c3a155a1adea362c89e801b0032011ca3c556d8f0236baaa4c01b29fd545635686a705d21d0a887c6b704821ab230ac1132a624f34257878f297a1d0c8878f7d2c5205d430a83cf0a5a5dbaa3cd4792c3d53fe269961f0e6e0064bc8979328c63c64b6f80a9004553b633494dd0c4e3aa465b54dd82262ebc65b42438d52090c0fd969b281952f6358961f03f65a6a10dc627284626ac3148b6b0516086a5e7cbcf0f1a52f437d84fb0f925a7430d4bcf8f1e50f45e786fd0f91505e78a8ae4a7f32bcc8eb8b029dc32dac77053cb8d5a3b8c35353af8a92151435353458d521534356530b89a6011435652e9897e3312949c70d280937266e48a8ea4af0adc83a51c589ee14b28d2c48d20ea462e19580909a4f0cb46934d41961a2bf45938aeb15822aa46a08a8ea27f0b04113510f9efa537430c4f7d975e0a34141952901213c161d195f69d63067c2324e4b80a209ea6f7ce4b1609242618989089b932a1c54592911509362e2cb817b2dea19dc0474597812a025c8674113822601b431d92e70b2d353e21487e696f328c4b02482b90020e8c8cd830d0d7217a471580512dc101b6415811300da2de4400834121b62cec57b8b2b16422a2457284a115a23bfc5514b799e0a20ae089806d0b2e18f431c858d105620041a090db227e0e643258f350b9e24045bc878b0652024428189ad057e58625bccd9516f227f2480c9012f212de63938305012203d45f49073234a0b8c2314901a72e5e4ca3796e726ba314ca4f96de90574c9c089806d0b2e18f431c858d0b7e0cfc6c5890116f2192c6e48d4f0f1e3ac432e89fd01b220ac6f78f2f0f6e1ecc9f383e307c23df4866cb410dc62ca27bed6152c66268c4d38575121639147738c2f0b4a5b7485485171706369447090e3046e3fac34887191f3a1312415cb31168e2aa4593949d2baa20aa6a7c78b0652353cb3e4eb18602092c32583311b2a1e3cb3e865d1d6237bc3db87b307b21b841af835d01ea0884839807908b613ec17593769d632cc45a38ad714662c9c59f8aeb293a5754b0a9633254a4ee44d186e7046e1a8498591629b932de4993811300da165c31c85e91b921e2c6a795a096f34c9c0368b791d432ae45618ac1238a2ada5bcc33f16f237bc7978ed927cd37be4c78999188a3b9cb0a919e96f32cc45a38b27167e2bacaea8b789b9316346ca878f09aa19c48874d4f8a063ac47ff9665171701d4039870a878b0ba436f42479d421eca0fccae509422bda036c06d03f23c1440081130b1a)) (q (ReplayFast.packedGroup 6 0x3a62493c7f7005e435492f89272b8610ac3f2870d1e0a253c35e8c6d26e9253e3fb896d19ad249e27e925f21aa00bc3fb86710cde40cc7c98047012625744a7969728c625bc25f90ff20f513f686a87f70b0e1e3c27e801d0656249c00c863f1d331f8c2a49076924f1fdc86a84fd124e161c3c7832b19ae0c9c92f802f1d31249e7c980190c7e3eda27ec5870f1e43543fb84fd01a6249c786863f25ae1f8c31095429e1b161c3fb90d509fa1e3c0698927065a335c6ac925f005e005c74cc42b0fca3c14386937498b7161c62d87030205316e2dd85b9267e3c32493cf93002e203e31f8c5a89fb43542c3880f0c7e024c27e92e720ed203e2c3878f24be43543fb93d11f0e3e4c00d8c531e324b4c011897b27f22e5c02089272dbe4b6c32f97930ac6203c38687e508520cbc832894d09f6480cb75480f9d32203a9fcc02f26ba006c969897b022a0c441c2823306ee22dc43b9793011212fc3c08db6a7a3435401793d128e23c161d187f708563c1418087e708c6068483953d18b0e1e3c92f90d50fee51c421587e50e1a1af4636832f12da4dd6a6f8b212a1e2a8c5958e511576250c6788dcea4bf435401787f70b0e596cbca834100325b9c00d80172f264d74023969712f623e4629925f0f1e0c44499865f011312fc1198385022a02246e0525faf2a23e492f937491f31acc47c537580364bbe00c8672a4bf1974bca866918a6469625f92eea1ab1fdc320936ca0eb1cdc9ba504b89a64f2a805d3af090a4f2a7a5c2bf02053a3626790d5131535a674689fc9a831cdc36f4ca7808e011404894170d5e19a43a14ba3a1162b4a0bfc61f0c2e06740bf46118026184432092e691f31ca4a0646118026044c3fb842925ce50b465392cf0c7e564a2e8c0210032134c39f8dc284872e5c023930112e107e6336832b0032544439f8242821310bc95d409d8e7a133435340138226004c0fc866b0cda19a404e817b039e20aa04ec113013a1acc0fc8789002620041a08c1b0f521e9c1d286110bde18e42e881088c2319b4335878924be412a04ec11303f219a432e80130c2218e465b8017084a3df459c8b2115ee2cd404e8ae48c23044c0fc86690cda19ac3c58013209e412c0be8f75082654ac60e83f710b641d2143cbd11c2d07e608981f9050e004c31e861090570254047832d1ee9184640086b31e962152143c113002607e435994ed0c9e18242c682868c1335a400c4287822607e4359801329da4f2c327882b099e182460d94bd29fe497a0fcc013050e05ec0e781f90cee53cc0098287039e05ec0fc867702263df431e86110f1e0cb48258503174646dc34d86972f0e1b5a308c013050e18f40fc8113039e3df40bd8b670386073404b8d41096a134c24291b70d2e5e1c36b870d11f218426a0c013050e18f40e7817b03f219dc0898f7d039a025435386ad0e1a091406a8ba3011e0cb406b883901b20f647708ea5161e2d046a08aec9dc32cfc5868aeb1a8333046f34ba38a06123cac391b68c23014c305861115fa2c346a08d2d074a4f4247cc0d50c16184459f8b2715d64e8478a46118f9e268c4d08ca1195a53844f093f88c172d04259cb4715da4bb459441f980260a1c31e811303f2025c01084d311f107e60898013050e073c7be81c3012a12cc35b81f926261e8415882968967004c143863d0226073c7be80972a910a1e0098113050e12cc2c985950b1a412c305864e89670a1c9938013022612cc308860b003118460898013050e4c9c30884b3174630dc78c801b002e5e4c38692db249a008a5d1d32709661adca8f4611a9da4f2c770864e850f004c08986111efa598c21286072ac65a44143854b2a8a53b2308c0130226537435b8ba30f1a164c2ca858d0c224f348d2968d03f607e41ea4ba3822629a408994dd0e06040c35b80131672548ca9893cd02fa56bc31c95631746123425a83d90f6e402c4ca4ba397465682ad7c64f209e547aa91c01f16c6006ca91947b0c9d56869668d26aacb455cad95523884a4b34247861309ee3d22a6ec013022653b4ab1860927d653743c69680a9bb044c5348113002653b4304956327d6349ca6e54ffa7d6349aa76c54b0a9e1a9a805cbd720162bdaa70cb092a0a170a8d2c019051a0f5c17584d31b853b862e784cf2b7d12ce89e873705221b7c3098503096646925d1cba31dc15376327947b279552f6327946527953dd67ba83d6a7ff0b7c16d86a8a7d70b8417286a8a73b2c3c56190071521487e2508add1b3e29f2765c4a1042a2a5a6dacdb515dd3aa614586f90db123e61958021003a02542138743297902b650c85031419004e08980ad1d96004c3c4866d0cd232dc0be8baf052a187c34b809909e64e7214ac17d1d522eba009c113015a1acc009921f003a00841958295012e1cac69a93450d4e08fc0f981fb28b2014c096902f10021df4221843d086e1ebc1ea88f90bdd487e08980ad0d664dec14a872b275e1a9c30f84cd2c110a56056801302261acc2138608815b044c14a8099015a1e24335866d0cd2024c0be8baf0c3e147490f8697273b18dc14b81a920e9487e14a80ad0f12044c336866b012605f430f8baf0a3a19a404c942320ea216c8184543ac2e2aea056c2950026104c0568543022654ac305c5010e6a3a3a2a1c0ad06561e3cb31860b050f0cac31389ab2846) (q (ReplayFast.packedGroup 6 0x300469dc70d28e130063118403015a18ec95d87032816161c7ec9355085a10ec220844528a213442f185db0bce16bc6bc808d06be298414d865d2995249e20187710c4602b431d950f1f763d823b8c0ad0c76161c30b861924061dc4493869b2ca24a82493c63b29791dc62c3863b0c32185c0848baf02f628f477680190e7a3d82056cd3b0ee2161c0568fef29ae204eae88fef2a261ccc7f7866928165d0c95d85d1885a30da056cd3b0e6619a440991ef0c7e19042e88d3b0cd21ccc50288130ee2100c2c38c0109a6249c00f8503239a02b2600cc012795249e269847d124e59529f0c09728354b4e3f687e30806161c38192bb085a10ec22084451bda50349f092d320ee024c33693aea5a7007450092d2a7c31c0c9f093af0cba1e2c33695f90536532e16282072b3222ce59e8b2511662d0a9f0c58720ee4f84acd54bf8cd619b40475471ad921e4c5748b3d249a2d0a7ddcb370e1a5b2a69dcd3b1d66100c8228fbaa57710ac95d4fbb8b0e34ec30b920308061dc430794711f761c34a5ed5130fd93eeea8796c90f262ba459e8b4315aa2afc2b183df1f7551c669d930b8fe65d82955c387153d34ee69d863f0c821744a9591ef8ff24da2825c7f11ecd34ee20190451a76100c31f86410ba21dc42c3904b0cba19ac26991ef0e7e02449b586af2a1e2e8412092ab092216cc2db85f326162cd4a8b8b2516862a9c56a960f157d4c2e1cb8a00a3df190431f9534a09734ec20186410c7e1dc42c3904b2796402c23e95e90c1e3e2c867cb372a1e1e4c4bf8cad2bf934ee2018d3b208b188ca654f97967e39fe72e8aea9a7718fc32085d12a5618fc32085d10ee2100c69d866b12da56340488e7f1d8534ee3b88d3b080618fc2c386c10e0657ec08184d3090a5c2a69dc771080647bc60089278b0e547423e84852bd23e2a3b8d0cf0ee1204e31f8641186d1dc669d8771124e10a44094f95893e2e126f6c66b16c6006a493c6410c7e17443b88f970ee2572c3fc8caa8ee3249c69d85870ee2040c9018ded0e051dc669d84030d82249c2c387711ec21cf414a8e4d02f617444b84d17865611523b8c9270212100c2c3801f004219ac5b18771003613dc218817b1eea5a8c1929425060e51c217ec3f305fa116a493c63f1a76100c36089272aa6040c4b693592bf6497a493c6410c7e1744a9584030c8218fc2e88587085e3e5468b809102fa249c73f85b49a2f100c2c3842f1f2a34ec36082410e7e416c33595fb090a18740ba90450f1e345c1e686e105da0bbcb4750458e0614b4a128301297e01e27cad40b0c42181c8224d3b8b0e34ec90192570c7e19047ca86092aa61ca49e5940d20864ef4048817d2761495e08495d1240653727cacd3b0c7e19047b881f92aa64f2c33594bd1c2e5a4a69dc5871f2a042498587290fda10c4a06809d24ae185c5d78d3aa4af50342c3940b14d2024c0be861f0a7a1514357824506121de41619256813b19ac04e530b9f2a04242c3930b0c46186430b8baf02f628f4aa18d3ba75e19b469d554383f225c2985cf950212161c7b0873d052a10a4aa18b6702f64c2aaa1cf950806161c7b0873d052a1c34a8781092a8618640bd81f92f26006c8c791ab2d4e008aaa1c4290b0e3e542018f610e7a0a54084940b0c420fcc985817b1e92393430f92ad056212149e494719d2e17cca3f4e9783ba3a5a985c1f928e13e5631f864126161ca43fc8f94a7ff53241a3530ba6164ffca98c7f314e14ffe98584290c7e19040fc950f2557100c2c3860f0c8218fc76185b50be605440a680f327fe3de492f9793281a46ac01185630e1a0e0c95553ff812219ac805878f27fe1874b1e845aa61710a431f864103f2502c31086071eae3d243c5832d0506497c985552ba4be54d2a91cb372a0f397457254ff964a53ce72e8ae0a19f161c5cc87330cd240b401a832d21d2286492f90cea09718fc320904aa9bb19ac04e8770a97b188431193bd0e06040c9e5542181f232da7cacf95281928861928a2107f20acc1ea541b8fda071c726861f27f3121482153d1ad8e265a9bac7f521d94d6e3948bd8a5cf3c4c5008cb6a5a70a6caa351f38b0e47ca92fc63f0c82006a874c58721d148fe3508cdaa1d318fc39c85011336187c3379608901f43a401a8587101e46ac337863f0e72266a874c09721d125ae32f83131b820854bb8480f806a50844b591ab02fa203a7dbc01f00420cbc8234f0d81e616e2782c5eb0b0e4eac07f839f2a0e17ac1cf8b4b02061eb2045c7b3132a32b4650808b20f53a6690186db18b7480c9da86de977b17ac971496da76a040a003c0072ca925762c386232e1e1f1c003935b0b75249e2c3963b1d85100e3fb90d508064da44a7801b002e2e5c00c8927008e4c024a7c63f1a05249e3fb840326d24354aca44fd99e2158c91f4403929e497c01787f70b0e13f432e89270c7e4b9c3f387e32de6033c209870d0e72152463689c50c3e43cc1d1815f160e100c5988aa915d602245474403a1e625745678403157125768798abb12ba2a94545808915cd25762018bbc924f249c27e865d129e497c86a802f0fee005c2158f931e0a1f9c3f2941b0c760b7c693895d18da43cc5958ae5160e2a8c0448a8892bb2ce462d80d9269a03e40f090f308c611841be83d913ba2aea493d0d50fee161c493863f25ce) (ReplayFast.packedGroup 6 0x33c4b780ad0b0e3f643f1842d088a1104941879316d231ec280897f130a4e349f28cad1ad6007425a824904f2457ca438a31210512a6407897b013a32643868d3b0f2625fc4c28cad1b4e12a45738aaf158a11d43718ae089531e4c4c28bbb0e1a16646ef8793130a35acb71897f195a58143c9897f195a489c4c28bbb1ad63c6c2b18d450e9e1b8c3748b03156e12fc10884a909c1377e3868ac91e1e2b326d3cbbb15d62c347878b269a770274407897b176532664078c8d12f611ec4b7879312fe32b4b9a93971e3246ac96d8474991b11ec056809d0b0e2da4280817f0c42135c2b6901297672cb455c8acf1662204c1c18ee50dc62c7a4bdc47b2615203e4b7847b015a02742c3943f13f610a41f98d8b2dea3f94874880f18a6006cbc983831ec24a0c4bd87970e1a12fc919897c93f7188c37e969892df11ec05689378e7657b23f4c5870c465d349e095d088f718fc04e840308f63de43f48b3d056a2eca3f4c40308f62ba42b1809d165e02b47bc803515aa18ec58584bf058e14f45a18a6b145e27ac2c387e909c2478c2488abf0c1e502c3028c8d25d51fa647488e71ad632b46549233125e48b42e4871113f61962254d21b08ea20bc37188d909511dc6332978888f702b4201863b013a190431f847b0e460ad43fc8bb31c565e4c6299463061a12fc3c996e7130a08cc5dd8d0f2dbd14f63f98f8688f718ec04e86410c7e1fa43c9898512fa35ac5dd8ca92dc614f492f80172f260064a31923511a2008c25f8e0f1b3247d423d453d8c7602743f48793130a35acb718937177625fc6568cf112fa02b401a87711f2e14f44e58ae7158a48b44b7940b0c0a1ecc646c6e1211125be31d8add141e272c05680350ee21cec201809d0c8218fc2c3860f092228d464684c126b257c44b780af065203e45bf85b70cce17cc1cb8361040e1a045704c8d95ba2b9c4e596e3195217242e192330f0215ec388841c8a7b18ec20187e9015a00d43b88f970e7624dc3c9897f195a02742c3853d0c1e502c30287b3050a1b8436d453d8f26261c77384910a7a28f66018b08926f02b449b87710f2625fc6568f97147a303e5578ed9158928f605689370ee23e5c3c9897f195a2de43c989871dce25c66018ad2926f190431f803524be005cbc9801923560e0c77a80228fd302745718e5d165911ee388847a8a7b1e4c4c28d6b2dc6303c3c9897d195226145dd8d6b097e383c8fa8d9909c248cc05e811b0f0214d49ea40ad880602b459b44f39fb20546386828c815b1fa40a88621288a188c279809d015a033ca0586250b0e35c4b9487f906165d0437082c12ace14f43978ddf085a11741be93c30f2d14f63fc877d1c5644c429e907686130c24110827a924f154c6fc47e982a2188cacc84f3815a054422186231ae1110e21482958ff21f9a146d50f2d950546056809d0b0e185c30c8da7191a02742018295056a0a342c380ad0c32185c27987f9296a05442d98f6b2c4224dc2db843d061a110c2f983b180a6054a0a8c587015a1864201860f02a2071c5b941518ff2412c2c386190fd21cbca8c8b731d8616d40b791ad02a20ec2279c295051a161c05686190c2e2ebc0bd8a3d0ff210a43f4872f2b990a5604e8587015a185c6d38619191a0274493809d015a161c30b8619051a0a545b9974529790a562148baf02ea05ec51e8971065600642798ff0851b02742c380ad0c2e369c30c8c8d015a161c30b80991ed602545b980ad2e52161c30b80991ed6100c307930b0f262ce44bf8cad0c320a5421580951d8616d48d68151029a0bf4a948971051a0f64a924c8dac8e2f52084c0ff06c902b6056809d08060ad4320863f17660422600ceb90f252f8e3778b2097671cc43fc83051c55266e5958b0715ca58b4551428d865600641469511079d249e24894e690272ae41ef8b308763117cb208462815b100c82280ad0c82027420188130922529c49394df0761249e73a93472e964162409c0ad080618ec2c3860f219e02b43b8c7f319ad02b6201904508060274a6f877109220ec40568771276a30123b8c09d015a204c3c584030ee2416c31d85870c1e3b0c2da80d90be603f4a988703166e1e4c4bf885315760c4c1c18347294a081c1ec94fb2bc20f42409c6410c7e497c97740ad815a1dc6320863f2b9610bca889534815b100c04e94df015a12443b883b1aa1e0ec459b4771815a529c0ba8f711c2e1244201809d0b0e1e3c68b82ff0dc22cdca6f83b19c521e4a056c6410c7e02b4084d25f2b2502b6201863b0b0e027431f84d9015a1e3c40f918a815b161c247861309ee3d24141934f00f1027604e80ad0c763fbc08494d70b0e204a084c7330cd218ec084899b1766514204ec09d015a1ca43fc935483f32c9c5608e39155105e60bc8e4c813b07e431184032a1e34ec04e41f9813a07e4056863b0b0e185c30c920316e64e2c0e2961d1932177426780470bce5d4403b85870f1e0c9c8f9409d83f202b43b8863b0b0e3f649f083b1013a5744a89974d25a6502a1d8c5870c764f8495d945083f302b43b8863b0806161c0849257124e1cf414a961d03f2502c3108b3717c610c40bd92ad076250947a4831128f60ac42f186ad021606fc114845b06fa0d3a5f1c73d1bda2f8ca3c41f98c3232340bd81f8924f18ec7b0477188061dc4311950f124e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8a5d9c09d015624dc57b45658c8200d42b282c70f2614cc59c4b73966a3c8c590436f86de1a424fdc0ab25751906055842b1dbd18fe055842f1dbd18ee3988bc68acb027401a8af6856b165433486d927da1ef4b5a40ab8c8218fc055863b28c60ad4629809d0aca5e4215ac0ab05690b0e5cb93012b290ad692f86410c7e090e00b8019048502ae04e80ab02260b0c15a87f7259d0b9e33486b720e90ad604e81130cd21cec31f863b05ce0b8c98091210dbd02ae16180350c76027405584db2e9210ac39d89fb161a28c415a8b0894633c8c58149fb93f60b0c01a863b013a02ac26d974913ab0b1c51887930a6715c44bf897d130e338c62e8ca91dce3e9c6f391d7225e48f432886550a662752518ca6f166227bc56b831b0f2625062b8897f12fa240c654866723ae250489749fb858600d431d809d0156136cba482c7139e293c5098aef15ea2bf456389fb13cb279457c49fb813a0b0c01a974915fa02ac31d84db08561cec15ac7f9060a0ad43bb877d0dc2154c518879293cb0c6c3c9897f12fa261c6718cad16e232a47738fa7243648b44fd84c3118e046c20b85c529b60dea055c2c32e9247bc0558b3d1686027457d863b161615c451782c713ca2454495912f1c0a194432a811b0ab6386c7d3818f1efd279601a863b0cd21cec31f8cad0f661b8436c960305c2519c26993008c2715c44bf897d130e338c6568ca91dce3e9c90d8e42815747bc31d80ab1612397456e40ab8f2627942b882c30cd247bcba4873b006a0b1c320863f12fe26144be898718ba32b44298f1b190a32a47738cc323ae44bc91e84b51b864c04afd952d04520b8436c86df0dc2140c309961f01561ecc897810b0ae22cfc5548e0502362a3c5d98b7315812ece2b8923d2ef6424c8ef91330cb2351c70d40ab99862b4c56b96af152a1ed4328811b265602ac8ef49e5858647bc04e9749006a2be457e8ac70f2625fc4be898719c632b45b88ca91dce3e9c90d809d006a2b1c31d8aef139e19a439d86410c7e0c6c4fd84b51b864c04afd952d04520b8454c86d90dbe0e1c37085030c2636d41bb89e52c3e042c5588b7381e257ba4fdc5c920f63aaa4adc80d12b50b0e04e82c30823044c3fb936885872cdc31d89fb160d068622e8463284a511416181a1082128c64bf8987195a3b9c3da865907b244524fdc9fb058e25bc5138b2b0f2625fc4be898718ba32a47738de7225e475c32a8131098606c4a4849fba3de27e6a918b3493ab06c40988e1a92f70c6c716496f813a2bda459d4cd15f1110e221861e902710c43f6480fa2161e5a3f4ca43248628fa289c6e31d9d13865868a8f15820e3ca2344a9812e140483b447b87065afa222c24904e5110e2a284851c99100eba28442876f2cfc55e83df15a506264098ace82ff144c32840ad8cd619b4048409d880605fc40c84a9035a100c0bf8ae9167a158c04e8b2f088a2b545358a2f13d62c9432f80ad2816188c14e8b430dc636bc45987b31c7e127c4c789990e221c4c6168ee716ba224c5c1865b06360a841f18189076d02b604e840302fe2cbc592865f0952025c5748b3d0ac6111456a847b015a161c9e086171a8a5744585860f097e2afc18a87e90e1a1b146d98f0f0dc6250c4a48b4310a623bc7c587c909c203641ec89f88fd311ec2c384430c3112a6201817f164a2ba459e844508f602b43f492ed168511160bf847b015a100ca1f8035095227ec0ebd15b231d05fe056817f0e4611ec3f6842d02fe41bc0bf81d7013a100c15a80ad08f61c8c22286250c422fa42b487f90ee911162c393c12ba22dca221c1c70fd9075e23d844282ff11ec056809d0b0e25bc222880f03ae546c32585e712f61e4c4c28bbb02fe275404b8d4528160924500870d17661e4c4bf8cad0f6e26145dd8d6b1e3601442cc8c9907c61ecc5188b230cbe25347288aa494630a749248f230dd2276c542882f129a158c46c901b153d28062168fd893ab02b423d809d0b0e546c9418fb916d231ec49d86250b5e3cfc21d844106bd05fe056847b013a161c32589d52a36179c028817f012e3514a0582492e6625347ec8aa9164e1c34729417f815a11ec04e85870c962754a8d817f1e3125ee056847b013a161c32589d5165a25ec598417f9f722da463d850102fe24ec04986250c4216bc79f84412b3e28024eac5870c465d643f441d7901e02740eb8a3113aa2ece5738f2315c127563c989851ad65b8c4be8ca9177625fc72e8b091456279c56994e31646343c32f831b2e1a08cc11b890327ae41ec6e389d4946302740eb8b2d12f73c8c58f41d7880602b423d8445101e02744bd8c8d12de161c5988f1913de29bc5198aeb161a2cfc0d68563097e1e4c4c289871ad62eec6d38ee72cba139c3888713092220ec463860f1052502c32d829d164e197c9428dc11b4a075c025497b8b0e188c9e095d10c1d203e22280ad08f650fc1fc8077064a10a48a944a98e72140474790e8888b25bc23d80ad013a161c407897b0952546c2f384450e1a1ce49418bb30f2625fc4c28cad10a63c6c5dd8a311a76303a6a2d3c10c3213540e2891e9a771c345bc8c9995a6158c836874e946306b456089ef14de28cc5758b3f15ae2a3c1c78dad164e158c15491d30cbe30a4853868d0592369425e88c6888b12a404e880f08f6546c2f3805112f6) (ReplayFast.packedGroup 6 0x2bea729c465085a200a726c78b0f1a123a721c7f3085a117a719c0f118a138a659e8b43164a1b8c8c387b292eb25dc4ba8e1792663c8c0114c418f263104687464f8b1e177a324c649006a193a709c7c51c1314ac3184df98b3e377e2b98571160136d610e8327080e531a6d9c241060209e26d3c25f0d5935fe3c98b429ae32c5c4e48b089a8b1fe46484d278132025418082791742116a67ad445292e01e2607cdef161d2f3e00f812c9767072c2194a51871e0c645284b85840e3af432e868096ef02d40c98b7696eb3b4c2e24b7382020e7c2f5940902b92da62b98b1c9463101c3fe87c4940308547ae8c6b01c203a497c49fb82425174a3d86b093cb0e9c01249d58746009408949c1864a0d7c9cd8101058201e21adc1e505920a9411d835b05e9253e100878b1c261b6428f86de92772b544e08abe8fbb1f6c3ee81d0923f147403c48b38366471a40ccc7d20b9204e57f9781165118fe2088afa8ba308545904597863e2dfa0b9c01b261902ae4818cf506e502762b883831c6625fc4be8cf118ba214c654940f239242bc5d99329170900d604e80ab02e6044c73680348a6b3d0c563403582e6435401a45138d6e37a226dd59d2ccd0a5624284d2851b2bf457c88b31c7d00d61468173013a044c01a80ab1a065652146c7f702e5075e43b85c682e70a542c680ab013a136c2cb8035051a075c0b9918f0a2614d448f44a9870227720b9c58d013a025c49d87390a0231ec5b484a902e61a5c31b972d26ed144e01a828d231e20642e884b5051a136c5a1829514021c3459e8b2f0a262c922e8c597051a0a540558fef09a25d4a26dd7490b2d075e14680350156136c2cb8c0f03ad165e1468b3689b70a3401a80ab0b2e2cda191c17b1c990a36055829506460a349f487e30ff23f6426d858d013a17442808b690d2e5e1c9bb45d181560a54191828d27d21f8c3fc84db1ae115965e78afc851b136c1918295013a0a3439c850118f624ec82f8e8f02ea05f41e5809317d22df2146c4db06460a542148fd90e1a1cbc14644dbae92136c191829501562f244fd863e89b70c8c3f9894e89ab2cc476c8ab886470a54191858d0ba202ac01a84db22b615942168e5709aa02742fa951a89ab456c2c6809d0246247c6a284d50e831a5cbc394668ba35d241914565815600d414a83230b1a2dcc26d44f38aca2b4a191c295015600d42c684db0ba23f643f384f3064514d69bc85da89e702ac14a80350b1a136c2e8853528d213ca2e8c58d0396071c221891e8a6b02ac76f44db802e58a2191c7f90e810a56055809d052a204c19184db0e6619a43f185d1012e140481497430a6a5cb4ba4870a8ba30a5440980ab013a0c8c26d8669006a17424b7cc5d10a62dd42ce45358a0219a45ee9743209236ac35443238a6a0a5405587390fc625bc3fc8323161a28c45844323813a0a54409896f0a6a02ac4ea873912761f8c22087f9064614043c9897f195a3cbc693857113ca1ecc6bf8ed91e162adc32e965e9a4f02745e7caf31e462be2191c09d064527560558295102625bc29a85010e72025c33490291d665cb4b9f46139fd608446e389d48ba33fbc39985d08a6b02744098035179e14d42168e091cdd14d604e8295102625bc5e780ab1cae1e4c4bf8cad1e5e14d45868ac91afe2c0a29acbcf013a25bc05582951026395c3c9897f195a3cbc62e8535198627946938d7f0c262c8a6bfc65f1e465cda693c09d102625bc1914c8d8e265c5a4f2cad7159a3c8c5694535806a02744e78a4f14262bbc57e8ac72f222bd4579831b035a197c3c9897f130a25f44c38cad12062eec5b88ca91dce489c29a86910d1e1704386837b226210543fc89e48a6b15f42bd8239046e2d846e38e7320f621ac34681d90a6a1962498c31b12612f3e14a803501563fbc39986690ba12e760fd824496e710b47f7496fae920a52409c295006a02ac04e8bcf0b2e075c39c85011d1e54eca9e861f0d2e05d40be8079173a25d22cbc96f231e165c2188b7310252e763378b9c981f1ce47b04bcf885227ec05596f5052a362c01a893b0fda006c00c872300463c647918d7e92df1ce44b787e296e705ec33b8b73011e1b446934b7384362f3a4b7c5011d1e54ec4b749fb8156303a4b7d53d287a1ef414586da852b2cdc5838b73052a25bc2b894df0f2625fca598902852b2c1c055842913f60a5459a49fb813a27ec5b98af716721d242b8950f0f26573c4bf898512fa33c462e8cad1952379c59587bb17662c840c993292e3e336c25182ab1bc12dce64680ab1d662dca69dc383157932664ea8da493fb19b44fe4c8d967227ee4fd8c61166927ee583809d13f602ac60784db0f2626146b58b2b15ee2c849788ae4981f1fcc6a74bc785660a5a5d9c4c323ad27ee01a80ab0fe61f9c6819762937b00fc01d89bd142d27565bf893782321712320c66d047e4d1231dc4a11ae5104657484a1164900d604e8411015600d421587ed0e762cda0a8c4b51e2900d6055893701565ca401a80ab02a257b201ac0ab0c765d2401a4565958e2b3478a8ac4806b00d42b280ab26d618fe3f9975c8acb159458340358aca00d4217863f0e623f64583463f8c7e10bc2b2803509e62c1a2b2c09d0b7e27ec2b284db006a2cda2b2cbb313f6159432089d4864716fc3c9897d12fe32b47978b270cbe)) (q (ReplayFast.packedGroup 6 0xdc2fb87d30c9a1f3c20982d71f4a358c4928f5926ba0e8488f897707ee008e04d8fdf0045447e4c38ee712fa31144bf8cad1fc6430e8a58f819c3619527acc243231e1e5c4be8c451f4a1f4c3e782d70e1a261c7738ca912fe317400c801b002e246c4688037256a347c987897928c6514462997931a4a3a7488b88c702e636946598f1907ca32c2784c57318cd35a6121918f1ad21e4a71dc01b0032005c189831b2356328c4924d69af2600d46aa897f18ba006c00c80171ad225e42b9859d09425b7a6b4c9871dce006c00c80171ad2300c0114d69861a56543fc89871dce25fc65687231f0e3c643d986510dc2447a355c6b50d55329e7ac86929213440c4e449018af23c2247cc6fb1f01090ebc9890128c6006400b801b11f2008c1218c531212455ca3749098032005c00d88f90046090c62985631202518c01a8d551c764132121c243121251ba121c01b0485242600c801b002e23e40118fdf0f9e006400b801b11f2470c01149018032005c00d88f90046011c5cb91e312f224042f4979326ba158c8f98ca712121adc49990c32dce12846b48c172b2a0c944739301124a31146b1946e92132404653879f0032005c00d88f92f2617a49ae91e312f2314c0898d550ae624cc2508d8f0b3a1b8496d891112ee22b43e283d9080e24248d54ca7a3e65e4c00c801b002e478c4bc88f90046329c0898d550ae64bf478c8ec12dbd329e00b8019003623e40238b97194e1abc39995c2a3e724042f480170032006c8f183a30732430a480c01b002e00647d0858d1aaa478c4bc890111f2008c3fb90db184e4d748d592b518ba24ac60197929203006c00b80191f42163402390350c9a178247ccb970036006400b804119165b9c48088f918a608cc01a8d552f2624cc8f99463097e343c8fbc94910ee41328f9c90111f2314c00d8019002e24cc32f9793006a35548f189790ae61284ab78f5d06260c6c10391ab205e2492480cb970036006400b804119165b9c40091f323560e6482c9793126647dca318e7723c6240496e8d68a3ef314c32f82330036006400b84bf1a1e252443b904d1242044c86f935d01121e146db4c8b8d72322a8f9d21b23ee5b7ca3197930032006c00b8979008e389c8f952338d6614328fbd7930032006c00b921b12f247dc0098d550ae65b9c1988041206a24cc504935d074a17a4083521baf26200486f935d002e006400d91e328c65b9c023915123e747cc62951f7866256b28f9c6b30a1a56528f1c5e50b0a3e828e6c11906da49028e4c07305164fb2804c7ff2011471ebc987cf0fa60b5c3c989871dce25fc6568ce3002e006400d891b11a200dc7d2915d0dde1eca8aed1171f4e4602302c5b50c0a123a7edd46b2169332e2a58cca9c1316e42938f8299834ffc5934bc1a64609ea4d4c11917821a4c34887131351182682f91f71635010e09181210c12010a470c6a70f125234b0e45d98bb207349e54513826a28c4178cfaf1c1104ee2b98e770a261a1c2df813b15c22a1454f85630092300c496892b17ae235460b84e70bf21274249853709924254470413b8ae6330473b8a7d15da2a5c8e386550ca24c3c2b0855b0732074c5078a4b139604ec4d08d630fa62b142098fda82770e140ea857318ba16742cf849b01ba04ec73e83211346222412e825905e60bc48ae51c7941e292c2b9892d125624a44858c450b3a167c24d832186421f3a8c5c57319831284660859ca0270c9c6bc947b20252dce3fe8b72a2b72bc476fc4a1163655b47604973a7761ab24b5c8010bd60e9486d940123362c3c5768b33155612fc4b58b28909726dc4b940b594ae00d4539400b995a31742b987b70f66167415781930a2e369440a8065109623744aa915b001603ac19a8edf1205002e00580b5279d456e62e85730b3a145c25086f0a0ab3d0c82a51578e1e4c544754b738b0a17ac5b98f05291e4eac898c5270c69418e831864c9c2b4a8c70a512195ee44ac583511580e618d2874c6691e25435668f8a8494ab295448a50cf924626544d185f90bf6469c82250938cda52fc0568093281942263c485930b2a505c11f8b4ca10721740a050778a1a2ce2837d157006a3f1e7e38ddf15dd40de81b8b00a0bf2bac2508b26a0b71ecc5a34fc79bbe3f1a82cc6b31835412e35c8c54a0932d1ca4e87cea08b1ecc3db851120370634a0a5013839a176a676c5e519d93eee3fe8fba9ef316142ef85db039a3de27f8cd3327c5345ea118d1707a13dfe2f280c51efe3e5a7ecd5f900f125c64b88ac49f2f17942c28f969f7717942c2912b0f562ef435b839d018a3dfc7cbd27517cd3dfe2f285851ef234ce04b81cd1a6650ca7bcd3e3024e16dc00f862b095903162c285b928fe031400f8be72cb2177a6f9c9ad1be65c12786c5eb0b163c324eac9d529413d8637293f093ab204c57f8b2912163d8410a8aab0b3a2bfc8ab8573163a27542f48a9101ce3cda7b0c90b16522bfc4098f610d422fba7b0c7810b393d0e4738ca92099345e1968d169e7f085437192a29e5f12e425e8b5e82670c4c49a893f16e22084456848b04b204cc1a34eed8f1a163c92e835c9dcb0c4c9be4edfa3fe1bc2767c6b70f513ae62fb85eb15ce2be425094a29ceb2b24556883714f5141e9d78506878b36ac1e24e6f839a1922736c27904ee0c1c1134e579bf2) (q (ReplayFast.packedGroup 6 0x1cc0d39302865f0ff43e287c70a560c9499282b71e8201e426d81a703ea4c0a161c32507fa0e7c9c2835d06be184407d80f104360acc03c87fd0f8a14ac3e3421b864a0ff4a158fe082e731144698d7c808f1fbc1cc8a31080e04d402387ef1811011e023845f0fce068c8394047885a10ac99f8465057a0c3a011c7f71f263ee400dd36f0485006620687c4802f008ca3780190036005c02380370586314a011c0231e32090c8c78173006e314c00c801b002e56543908e1682e7005c01b8c53196e30da011c0170036006462891ab00465b9c121918f02e63f0c5bd41b5868e0d0c0c982af087d05ce00c801b002e00dc62995950cd22e5c0239310816305fc2ce40378486463c01196e7002e006c00c80b112ee31448d5838d0f3225f462281b528de1f3c00c801b002e02c44bb81b528de090c8c7891b006e1c3c0b98c61196635544bc8b6f126508261c3823314d902c6121918f036a51bc3c9897d188a1f4c0da946f0486463c01196e70f2625f462287cf0e36006400d8017043625e448d88d1070e02c4935836d128102c6121918f036a51bc01196e70f2625f46228d250f9e1c6c00d8019002e246c01b842116ba08cc1c38e9d065e304c428821b12f22dc44c28bbb190a25fc46880b10d22166c1b8878522c215d41bb84c5023a0124a2d825b04123bc21b8c243231e008cb73879312fe006400d801712f208cc4c28bbb0d223174468803712063a44234859c816325e446880370f021e0c333866506ee02c4406432f8486463c3c9897d188a0dc40da946f0036006400b891b006e107c210832e86e306d43e9946e8437090c8c780232dce06d4a37879312fa2dc462289851776006c00c80171236234401b83870466349410d878306260c6c18f831d1ca246ac492871b2b7a4d741b8880d10761084088837886e3086c121918f00465b9c1198793130a2eec3c1869109725e4a10dc243231e008cb7381b528de1e4c4be8c451a4a0e1c10d8b7112fe006c00c80171236234401b8903192a3e943338665083e0dc441d880d28c6008cb738243231e1e4c00d8017003225f45b88233070e0ddc0239035021a2d3c9ae43719f4a4b0c197cd251075086e00d8019002e06d4121821b28c6463ca3788d11236008cb738793130a2eec3c0897d188a34942be857b0fa65e4c25f8e0f0d2206e472f421b8486463c0da946f00465b9c3c9897d188a261c7738ce712fe33c467180190036005c023891b11a200dc81a8b4f2f264d7402483910f9e1f4c38d919522ba46bcb6f41b58486463c343801b0032005c01a8d55065e1e644bf821b0ade15cc4bc83711e3225d40da8c3d2b290dc622a878f0a7a19ca197c0232dce090c1c3918e8437090c8c78d610036006400b8243231e24cc32f821b1e32240c67887cd00465b9c4688037190a2eec1978c3319b6197c1c382331ca20c7c18e927f1a1e14ec234895b0e3d0cbe00d8019002e24cc32f80351aaa086c78c890319e2008cb7391af195a317448d88d1006e081c106832f12f2006c00b80190636249418991ab062200d471d83f126bd0cbe99896cf0b3a126c33d8b770f71086e4298cf10036006400b89330486463c01196e7043646ac1c68313042a373c1a186e107b24b5210dc01b0032005c62841b58036005c00c89250486463c3c989871dce25f45b8897f195a008cb7388d1006e0e1c119908b082e1054bc987b707c24dc204dc97d16e208cc1c3898517761a3c3c1837706e606e43328693241232a46428371022a04647398b7f247647c2020c65f16ad008e121918f1ad251bc00b801b0032008c6288f190f2625f462291c72dbd008e121918f23560e0c8d580230082090c8c7879712fa31146b487cf28dd0106aca8243231e35a4a37879712fa2dc41898fbd0036005c00c8f5912fe24848cc885319c6011c48d804111a200dc5cb809b02e60c343558c6118a606d478c871904ea231c103834307ca4874bc9409b9ad251bc00c801b002e3f7a011d1ab0486463c3cb8313002e006400d897f10a6010481a8b9726ba008c1d083d906860d1410380d904e2113c0a940238032006c00b832f12ee086c9ae83a123563d644908243231e35a4a37879712fa31140208b971ede026c0118b65124a0f3c1e896271d0626ac14b807916d639b4081856b2db1008e6b4946f0032005c00d935d0742008c7b7c4131ad251bc1218cd5231d0cbe121918f1ad251bc3cb897d188a26446b4946f0486463c3cb897d188a006c00c801726a6086c9ae83a10036006400b8041172e0f3c19782971d070c1c1598270865f006400d801704364d741d091ab1eb224846b4946f048601041e791530516142c27d832f196e06d4800432f8486463c00d8019002e1e5c4be8c451f4a25fc6568fe3130e3b9c48d88d1006e3a7c3db86e107ca1b5c8c0870d1edd086e00b8019003646ac7ac89210486463c6b4946f0f2e25f4622897f195a1e2c88f832f1d0605d410d8fe31f4a478a10dc01b0032005c4bb95950436569a88fcd69132251ba741c0170032006c8d58f591242090c8c78d6928de1e5c4c38ee712fa31144bf8cad006e0cbc7418f191fc63e9488f51e3930e3b9c4be8c450032006c00b8037223f1f3c3e982d721853a0e1e9878d0f1631844fc821b1d061f227acc243231e35a4a37879712fa311400d8019002e) (ReplayFast.packedGroup 6 0x1a844858ce318a62c649988afa98a719fcabd4a19964241745a28a910712378a082c3950f1a16444458faf020909c63de8407072a19a45b5827101ea28641ae878f043a163c6b34a1996d61ef4138819f01ea036433490750ffe1fcc049840701220e54370878d064e0c946b3947b13821a9c38686c5091e12444d8845b05de28644b389a318a61d44b604c538ea22d0250cc90b1ada169457d49b1839e3dda138c66920ea2dac203839506ca0d7cb9d83250652359ca3d89c10d5a076c12f8a1882df1ef43f98093080e02441ca82710cd22dac83a89b106ca0d7cb9d83250652359c4e081db0356071c0b7845b19ee097c98d87069363024404982710cd241d45b587f30f7a0e540cc80f5033e26c43c68327064a0d546b381292a7e191c67b87071382409c0e849c18cd2005c80592d8936309c45b5819f01ea0664334809101261fcc203839506ba1e3c10e937b1ace121c35386ad0d8e097c1ea845b19ee104c34ed0250e0d09c613887ff080e02441ca869c8e0f2a445878e0115fd1a767d789b10e0d09c604886fb0a3e01dc03a87f30f7a1ffc37082708b671e2c1938329279909c6049839500a246346d9829704e214a619295da84e3101c445835d2d9a041410383d501961e3caf4865d19ee3794a7f8b2281271adc21b4091872a024c0cb85290a3e14ac4e08091080e0d7410e808f0cd6162424785b528f609c430784378ffa31b2138c395080e4b0435b85f2840b15e46a440918126065c294852b13820e54370809107b20fc434e823f043a19b43cd8205184a1c0c36392fb0f1e161c2c2805104e2114421b92cf0b65309635a830d04e5270607c858b0b751a760488093072a023c2c48e8301fe0d64028869d0d6a4b4234ecb990e0516ce67b879312fe25f46568c4519521ed44f78a6f14662cfc5938b1b161a2d1caea8c2518a50246049839506be0d7407c821d0b66023e04780908b67024c3358ed688ab2d04576843fa5d62d1a0cbc39520fa51147ec4093872a024c4e08197087e14a495f8cf501fe0d546ba443f832e024c4e0878d072a1c0c186843f0a5616ec07f83551c9510fe0cb809313821c0c95f839519ea01e407f80510611065e04989c1072a32cc97e81971f5e11543838cf5058203fc21f44558a3e14ac22a443f98b61c1a0cbc3950a523ebc3838cf5058203fc6ba4093864a0e5435a86b7012614a492d869d032e3ebc67a85b301fe4e7c2d881351ef2534467b4197887e065a34ec529095a1ad43819365146a065c34e80ff00a22532049c6b70d6a0ca4193878d0f163b8c03b851f0a5616ec07f835500a21154381869f1c9a568c048c0930122005a34fc6b50e060e5434f869b04e20c049b3445586520c9c3c6878b08aa123ca3d860e9dc71adc35a89f9288a1adc35a8329064e0e540cb810101fe2dac03c8051060e2534120869f008a393427f80171dc6200c2168fef20e6116a771c4650382068267bcb45151a2c6456a8b0b0af23fd46b149c1832e0d54193810116d603fc07c8669072a505c6ba89c119ed3a4636286a69aeb14a467bc07918b701446ba49c18cd241d43c680770a3e4d9c24786a500a209da0cbc669032e33dc83a89c12806316a741c39506be567c9c385290b7533de3c6858b0b12586c10e941698b70e549fd959f0e161c849b349c1832e0e549fd866916d6001437d8f4111160d94b9d89c10f1a0ca422a8cf70b7611f462d86ad0e6a097c77181db143306ac0e3845a832f0e549fd8e83032e286429e8b6b000a1bec7a0836503562704135845b038e10ca50cce830d6a0e549fd86692f0e1c2c50c85290e6a16ec00b8d590f1a1624b0d821d011d3a0e35a839527f619a404c873704823a0cbc3870b0a5216ec2c48585285d3a0e9fd86690df63d04445878d0d62496c2dd41978d6a1adc7418395002e1cd450c8b6b000a4d4444581972e76337c194845509fe419250cc6b5072a4fec33497870e164d9c294961b0b7608742c5858914313a0e1ca93fb03b607745b58cf52f0e14a42de4e5f9c2e2d143c986f50dc225fc656905a9c77204c9584e178d6a0c346b4c5190e4219a43bc89d90d4d146639086690dee1de428c86d69ac305bc30e4d09a84a109c2304cc9874a17a43d74bc18d7217ac0288bc104f101b640090db166616fc4008a9100da2bfc5c7919b184e1eac5768aab158603141be8b29009208cc24882151a1101b618d8b330b3201b464fcb1d0ae62bb4af28b28992b1acca7e472d8e5a1cac00b4c7b98f6140431c858d0c2e067439a86692052267c7c78b6b2f0d314e7d285790fa6272449091cd16b93146334872b0ff23ce461e85472d1a50d45ee4c378cd249e2610ca8115362b745778a09160530263349060972f2d0c7528b4496f70ac418744838906008403b8529274d2ddeaf4928d0c3925e67d2892126e125de2b990be92eb1f4c61089c88013083c00491a30686064c86e495b9b561b7a4a0c8d3131d24ce3228643006d249601d803d091524863e782d70fa5246e35b8e6091a30e846644851912620240b382d08f7315e464f46ab88521f022d5cf410b5650c2349c39918dd136e29485b4865f1ff41974469894229f221fc10116d50dc62da85b70a5218ca197c3fd0f8e0dc41978035081b188c009437187fa1f143e3852b064a00741b88bcd00f24aa4063940686e3)))) (q (q (ReplayFast.packedGroup 6 0x242c4ca8fa72da21eca6d3c573125a24ac4858cad11aa18247c28c0727b21ecc3db85fb14b6406a6bacae715d62b849488ae29acf2c5c6a4d15b16213456483859e99ef2cb4571918b163d327e5738f85164531b66788c5d2f1d2e6e5cd931298b73bbca674c559f5e1f125cfcd050fce50b43eac645002d18be308862f07460fdc81887fd0a56513c65e8631082610a40d1846505de0c345cf87d5163a2c5c38787d3134a3c6c629d1d315bd2e866e68a828fab03545d086110c5e0cbc3fe8cbd206214ac1fb944f082610a41d18631034611941868b9f0faa268c3e98ac30626327a5e2c313066d1f5648592b515862af48b392230fa92e8606a85730c2218bc19787fd197a40c429583f7289e104c21483a30c62068c232830d173e2e845458a7915221c3c18987d5134621cc32f8a8497430354308862f0ffa32f4818852b07ee513c2098429074618c40d18465061a2e7c86d8ba113462f146298e2716524efc3ec4c538fa62bb25e2c7d3161d2e861978ca117422ebc557956115652ebe2b996f89743197cb374b9f96662cb43e989a71dce300c57147d7a84a1ff43eb4a1987a25aa40ce807881ef03dc047401182262bd40088b12908f0c4c42349fba7822ebc04749c1a0922cc24adcca112163f1c6fc962a90b72bcc5f68af48ec334543d947078ec20782352c29328f9106e38d841b0fa11a7e93087b28bb319948924037885a10ac01b45298bbe17642ed44f3aa3e005a180c2c104450bc6a7693ca856b19a4399895b26010a7e334851f260a3a42146d18b15f909de6b184f284e74d8c4ed42718f0235ca022c39504e203c4022808f064e403a0a7cb11162e456c56f4045808a09c4243814f06aa2e620a7c045099a121424384cf04e2041404883950dc20a3438687330e6e1a6c352801704ee09cc0a7830718aa5e1c8db8fc7056a3a8c294428d872a01141388669051a1aa41ae8485099a00843348105072a0c9436f899f20ca270434f83011f890a3602284850042090414f832520c9011613880f101220afc3348395051a1cd413186b1047e011427f8e4d06b90a360828669072a0a3435386b10d6e090413282f1002e0774729428d84e2024408282bf0dc21c343628737002e19a41ca828d06ba1e3472695a2851b03c406c8669043a0d54047878f0ade163c1468ee116b6167a135c26b1b4d115621383ce84e319a41ca836504e2077422a82630e6a1cdc00b445584e207740e98395020a2e2c67a851f06ca081c9fd973b01221b8422a80990e6a4d9c9818e291b46216a22ad73b072a19a400b8a190e6e0c0412082e71a820a4422e8803006a3fbc0c1864928f616444fd95ee84e30e540828b8b19ea147c1b293fb2f0e024433486e10e0e0c04135825f04d21aa49a281530e1a1ccc36380172c9e072c0e283d308aa09c43e78d512ba9098e35382630d61286633489c11a82005a383c39508b65cec383835e93834d8417189b5884e005a42dcb4315d62c9c57e8793178a450a383c4130cd20c94b3293610dbe1c3439982708a532d1457f88131ab50ad65a18e9b168d09c622a87cf2aee0a344d1890b0c1104161ca8407020a09c429482b50df62dac37e81df01f651241b2973b064a0ca404787070fe61ef40d5885b08b650640e38433030a140c6a0485b860209ac13489c1038a054a383c46508be0c04135826926122702294c407072a0c343ff8d191922068c4da42b5872a04141388093080e0ad43f9870706be1e342944707856a1fcc1ca810504e2024c04880fb01e236d404787070a52163c84484870d5a090442d821b2bb514a6294878e8e0f02442038093020a0e5415a87f301f603c46da94d3011e1c1c3c6859306ba09ac22d938307a2576a383c105072a09c43c78093056a1fcc29442f18482099474b8016856b024417882b48d3b09ac23242f1806a0bc409a42b5820a101c1ca8faf056a0c94447852b19ea01e4183846508ba052c0ee95831742253215ac395080e45ac1ae42718f1619ac3368e33111504162038395020a09c415a464f8d524d143a142b58126024415a8105080e0e54327836506be5cec192888f011e14aca908cf503463244232845f1f5e0c0413584131382390c34e8cf68c9f0414048945f111d0ad604980910c9e1c1c2fa82b48e0f04142038091072a223c295945f06ca0d7cb9d8cf50f1651ec0d186ad04be1192327c105080e0e54138c32911160d7407a82c100f214ac4474105812602441ca81050bea09c415a801d003e0ca42c8888b0f1e1a64af942b5880e0e5415a870706ba0874047947b0c9d1c1e3c683272abd0ad62038395024e072c0df845b04d60d743c6901284e31fcc0498091080e0e5415a827106be0c9467b87070f2627e64be816f988a32a40b787d284e30364b668270856b04143de87ff0fe6024c2038395056a0d743c6953f13f10ad6160821d04c60ad44c5c5950b26023a15ac7bd1316185c7a285030d9a1b1415a8d669317413c4fc86690f1e5a341948017011e140c8db427184e22a345858e5716322e7c68f42718e0e1e4c4be8c4519521f4c2098cc702df1064a8441058ffe1fcc2038091072a05bc1388105208228643c583290b6651eca8a809729da262a50cc407072a41043de87ff0fe6024c04886e111160d743c780d92d9a081c160865d25523d14af48a191346) (ReplayFast.packedGroup 6 0x2a7c5708b1f04660dfc69f8b29191232cc5818fc715e612fcab08ca7123a1c345204d3f81561acc58f86b9153e0dfc1198d3f06e6104c20c87c1159934fe05586b3163e2f645888ae10ff622c445b8c5d10ee4134590913b1f0e4ad45794c678af24ba25ecc0ab0d661fec7b38112969b1fec7198d82931b2c745888adf153a2a0c5658af1293e2c4a489cb1115be2a7455a8a830b4e2bc242dcab50ae62ac240fcc2115651ebe5568ac7159a2a548ce8ac48eb72b445518c5b1511142604b80950e8d0ec610a8f0883ff392481040d781ae023a055cd3f1a321fec0558c3e824b2ab45648acd159e4ba456240ab9a7e1fec40f875d01561f9421e87a88157207c1868d3f0dea1c044d581251e82207c68c81a7034606749c386e10ff602ac60d81ff29be3f1c55d8903122a59bc4348bab07624d0c42d43b190d22eacab784a1152e373c57141ff862243cc24683d107aa10f421382970f5e007409683b0815734fc37a8701135604947a0881f0eba1fec876905906fa3f1c21e83a50f8243cc58380ab16522d3457f40aba1e62a247028915123a31747888abb1b3e5da405541259a7e207c3b6875d1a32068c0ce87011e8226ac37a86ff0dc21fec3d487a718360df42f48341060a10f43e090f31a0e14244c681252a3a1abc35381ff0489142687985090ba72ac4bb4875a8a132aeca6f8b150ae60cdc6338a84824b26342848913002e07442e9812528ba1a9a40fc3410ff634fc40f8c891dee3e24398c0170c921cc45ec4f899a32068c9c3842d08c11d6e57a8af30eb62a6277bc945179121860ce8fe907a2080414b481f9a7e1bd44308c1b0ff61e9c3808f411a32068c4d593870dfe1b8440f85e91f8e59ec57b831317b7537ca758f892add207e3d4846117b6560c3d385ef06fa207a5edd32d1c55207e2308ef71a12005c4a2900d0ade207c09385e30a7e2f6c3be500daaae3be6a6f8b2118cf21a45d5867f18ce4d0a71acacf158a363c5634c2395b20c545614b4d9df22b0a430cc1b0ff61ea41be87a71a7e34640d1819d0e023d044d586f5270e2d3423084130bde16fc6448c230e1a1cb421390f31a0e2bdc4308573156a2c445418adf0b4e2a72430cc67156e44ec3ec88611b39319e55d8aa3042a319c5444d07a01a2bfa611ce2b0132134469a86af0cda09125a6c7a70f5217a40a48fc71a0e1e2c3c68b4d14d20cb44b9808f096a1334715870d0e521cb432381d108262cec6118b069a0f341c010866b0f1e121c4b94d079a0e41243c4866d1c6a023a824c78f1dde25ca5a6c78b2f1a341c5a686a705d2029a5b4cb6915fd410689a8b2080230044543503596522bfc599865f283d0ec61d885ee9a7f1fec3e187c518fe1fec3d484491a7d0b6e17482db0eed04c654983850caa07543288557261e15cc4e18a07148622c44d087d31242104c5ae87c11582433c485859f0b3a0374098849306ee0c7440450298fee2ffa80dc32507fa01c41ea80c70332086a682d3691a0a40068008b9ea0271f9c800c42d002d2866295938714310cf619e85a09e3f2a649a18f1e83df199c48181ef0d2111a62348a7e92e725cc3534f59864e3d6271bc39b2d75058e0b183b49c27384c3e34c55881e315262dc115070a381471b90f683fb07f462d4ff5839e1922758c4071a321c043b48eb1207d3f7e3e191050f893f661938329011d03d607a808e9f8b5b341af4fc38fde3e3e3f387e52e8a3dde2a786489edf38dc68f4f59864a0ca49d3847f011d0c3e22f846505ba0c3a127c6b7049d3d16196808e9a0f134ca2c8d0683af075c43a4d4d804219b45a64bbf8e4a1c9c00b48fd8e2223f43a748cd96522ccc555875b86fe35323acc80909322e0a1fdc6f717d21bd4370870d0e4e1b1c39287210eb21d6c3ae86c50e46005c0e381c107f62efc5a38b2716623d145608b31164e0704209846506fa353455488cd07462d0a466c413164e2cc4560837d1a9a2aa41d0831319260dcc11488cd17da081c02882749a9b0c4c6e78d4d17493d1632f8b471e322b5c6488aa91ca22eec2328399116a08245a14f19864a0f525dfc7230e421bd45f486c50e4e1c9400b86f707f607043ae875b0e1a1b842098f4516522ccc32f846506fa3d6456c831b1e3232445df8aaa9e332b645998b2908262b0c9db8aab07463c6423a4f598e4e1c944da4f458e1a1b8420995769dc70c6c957908a87f71d743ad87590e1a1b849c3950b07b2104c7a283fb080a509421a87af1dc63ea42f58bc12b690fee5a38b1b164e2cc43ec865f13423d64481831b06262b5c1fd8ac09eb315e42b98b0d22562bf27a2c3d90826511478c87b5168e2d0cb4a8ac09e3326544c78ce3188a1f44ab54ee3a80a2ca45618b33163a2bfc32f831312ed3b863c48ed78db2152436e49178e6a245a748c7890b1e1634741c6d90dbe147c2824e578a8a1b7a665c325205e0fc41cc96d506be0f3c22a83d5084a005c06381992d9a33640c085850bca177c63d8cca9ca716442c7808e9c97149c2dc4e4381fa06a42db4e33a8461fec315937e9c5317ac8bb4e01946a5c14a0593889a2743fc82640bf8cbe126c251802d1c8a15cc685870f1a2621ccb6e87cf03de268446a926f0bf202fc29b90ac9bc72c8c8848ae0821f24b4495890b195a4cc408787b69b6b359c6d38c03222e42a44f38b3f193e)) (q (ReplayFast.packedGroup 6 0x15bc3c48fcd125623542fc84eb1d1e50e4563891b0d5114c667f8fcc835f15bc729858d0b0a0eec098899b035e2a0c2c68adf162e158c2b78d311b3906be2b78e530b1a16141dd8131133617340f18bd9035e27fc51d89bb1516300c2b1892d125624bc48588d51e365dec2ce8b950bf2124c24e8940835f039c95a89071222317462288d310ba24ac2fc85fb2152194432a8c030a6206bc5158aa50716012409f92131242427485b4bd994fa4ad44838c5d188a24ac909897117a736fc57245cd8b0a15bc3c483a308d2241c62288d30bf213ac2e68cf71bc61f3c5e9870f15cd17367298bdf0b9a00925e9ccf71b1e1f3cafa86e11e39266e0f18a43140e270c55e8a79156a2ac45578ac30ac6300c496892b125e242c46a8f1b0b3a167c2fc8493093a039406e8941801e2dfc47d8da505521c5427647af8682484a098c58501560d04894856f077656cc2c689130262290c50389c314f22ac45578ab724263e146d3890b261e433a098c3410b0a02ac894856f077656cc09887af06fe45b454a41318b1a0d042c28913015644a42b781310b9a16442c78e530f1a1e245e9899b0d6634d4a3c86ad084e07ec7fc83d707b2057c3db89410bf52f4e1a085850776394c2b78bd31346242c444846914fe2b6ca608af307023c7a098c341100216342c280ab0776394c2b787ab10aa0df4ad9899b02621ebc5e989a3121622242348a7f15b6530478f8af288d336742ce846915092f4ead98dbf17b104c64898a7915622abc5498ab723b63e14909823318ba369c09847afa2522f4c1ef87af14f5266e4cd8af497b32b945908af71546169c5444bd3a1e6476c909903d13b929666e48a908fb7190c93b45d58e721cec00b45cb8b22163c3c485d50c8a1f6cb0f43bb8fee34143fb85850b1a394c3c6878914b2172c32286431e66005c1be83a31f2610ac3f29071040e0eec57b8a8915760c4c78443bb95062c4c5788adf156a0eec54e4a598fee1f9c216842b002e3ee46a785850b1a15bc87994df10e2241c52c4b4d8bb6177c0e690530c9a151c36b4a5995ee2a2458a92b51575216e194947b12e5215e42b81408ff70c5443a4125897e3c946cc40ab90b61fec0928bd901561ae4ac08cb315e62b6c5788a9915de243e32f84bf23ee370242dc12501561acc62447fb90b602ac35987fb121e049452c8af490b7243c3fd8a5910b5290620c8ee290b7243c197812510b602ac35c8af315b62a6453f8ac72982197c1c2831b01123b8c5778c890ba5243e092885b01561acc35c890f14822d3456d8a9915ea29fc55893432982197c1c5804906262f4a520c12501561acc5208c4999662bd2520d0f3121e049442d80ab0d72197c6598adb153229fc558934329820e2c0248bd2921f049405586b30d722adc54f8ae1163e2bcc5428f7f22a22c0a092c90f01561acc42d87fb148233e4ac083a5189240c48798125157234feaf28aae99f32904487885b01561acc35c899b19f243cc189903123622aba67cc0ab0d721acc42d890f1336290432f8cf89483243c5204cf990b6243c5ec88752ade31dc67c8a40921f02ac35c87fb121d266e58f899b15c533e62cc84a108d22b7c95a8aae98931bfc3b48c7f19de11924cdcab915422824543485b97b232cc7e3958110b615cc0558bd919663f1c64486b30d721fec489832f1319216e0558bd91966266c35c87fb10b64d0c487c399080e3ac43e2485b996602ac35c86b317b23124a6089cf17b6243c7e387fb21b623341c2804904b2221c67c902b1462216a67ccbd91966293c05586b9121e266c10a838b0d6631245ed87850f021d243d88cf110a6373c3408343068e127c15780e3210d3126589857315e92f6e56f857315b5266e588857315e5243e54e85731531233653f857315051d8e03b80730c62428a355c5db0bbe3de40e693e30b7112de3c287810af22b7c54e8a8301122c4a227cb0f0af22c72092ccb30ff602ac3598a4106261aac62481250ec61ae425b844f119a41ac5ed4125824a2bb45878e251665049620c81248ba75da457f44b7862612dc54c90f915e912de1898675062623a448a96e3133626f41bf8ba510360dcc1ba89df15c64ca401885c3045e08ac08c84b6889f02ac35c86b317b2290418986ab189234fc3b187fb1c6a33e47ef8523206a174c20c844f06fe2a5c54d90fb1541113e80483d9062602ac35c80530d66206c1ba8df1121e042c06c9357074a054c22781dd177e54ca69fc6e10dea33e659d8bdb97b6174a624c0ab0d661ae481886e10dea1da44c0837d074a3be23b1ca4101561acc35c88b1116e33c462e88770ec640c4b1586e1133616746e784a115c51d8e52080ab116233c462488b710ee22d46b5885318ba1acc18986b918424024b1583d92dc6552c4cd8b95137a5dec857859d21c20dfc2378cf88d570c4c5ec80ab0d661ae43fd8c8919661aac7e387631162308437a87230d1640243f2944b0c92151c20493769843537c481499b952e2a6c6cc8aa08ec732245ec8cb301561acc35c86ab2f2a0c4c5208763085a005c3978bc90a82151cabe8c211f8e266a610c6f526ed266e18994df1206250c4cd476399122f646598fc701561acc35c87fb139a1f942a786490ec61c8c0e194df08c621c41be83a5120e3084a97921f1be929065ec80ab0d661ae43fd8ab72bee) (q (ReplayFast.packedGroup 6 0x4c17685d718ba24ac483890b000e2d04584812f14562be4a82886b0ffa2cfa435cca9225e31147d387d31242334432a81b91c35175e4358013161221b42eb4b638ffa001a436cabd0026266c02982ce90d7001c1d287fd10d604b62f58b2313362b9c0298b3f154a004c5848a671456279c0968bdf16460bb45a08687222e19545b181d310d92f7e10a892d12561a846508cad13da1a0490c92991fc61e043318c9890db2c8c10a8013161205740ad80d9021617143c087851eaa1a02096c5eb1646266c5738053167e0bb45a083312ca6004c3438491093e3c345b1886d1256268432a87d303a6104c0ad810b025a07346b88d8b166921b6097868700262c241768b4113362a942f58b2315ce127c5b184911e1a014c2cc8a671456279c656885325323f8c6d28b8312ae21b45ef8655125231143e789210e3a0c4c1bf80310012371a5efc12f03a607640ad81ad0259246e041891a96c7299c51589e7122a3284656892d13463e9c94c87cf124236948c089571237021438e486b80262c242ebcaf91bea2c8c2508ae6800f0bb45a08013161204bc86f8af92a0a2c8c0038ae709422cfc57c8a2b1bea0b0e4838c5d12163114668892b1f4e3e944908f80800f004c17687d7154a437ca828af916822c242eb8b2315ce128481882c3000e1b8455e8b17193e18166348fac8baf2b4c20c8b350cd24c9c58b8c9f120e311465488d30fb2170c2fc870d096a13aca1b86b085db004c5848035162e15e43fb82ed167e0e946378b231d72241c65488d30bf213ac2e184b50bad178618982152239175e59a85918cd21ccc7c993010dbe1a9c0fd954485db004c584802f0fee0e945918035162e1ec42bc812f14ce28ac4f3824f122a24ac4e494e12652195408c87d70f562a941768eb915ce243448591f5222e2eac7d38e7d03b21a048ff886a8a5310a422f42ed9f3a2b9a127caf9162e2cfc5338a2b13ce31740058df88027004c17687f70025041e090945c802717a40838ce52722014c5b987fd15f2041c1988ae71682093c20c8db500262b4a127cae715f2041c2f49391164612840298ce5073e2d04127859d0b4a1e0406c815d08a60d941038d2317dd093e6668906820f2af41278aa50bd20e940298c6f1682041cb2985290b2216ce2f483a50f5a10146378941291629a4adf947b1d1a177cb4b8605259a040c7ed87028b2317a408387ad080a2c8c10a837f167e0c4c2c8834701b23e0c037815d0a4e068c31a4591914e26543d98b350dc256fc2678b4c8a532d047308b2306262b9c57c8013162e15cc250891b0cc655ba202ccb70d3244021aec4cf0a51041e1d2810685db59c459a41079ca616443c68789020e048c2eb82ed0d6207cc0fd814f1dda0d840d28b8916690bb6a358b34820f16142f4824f00a61eac3d685910f1a041c0ac815b01f60d7420285e109a21a6c229844703ba1164b3380172daa0bb2202c58d0f12070cb4692890c990d762c884531dd90d66202845a84bf1ae41d1919b10020c345e080991c5502b60458035050e543c05687b3132e3c6c59d950f2ad25b12056c2871671022e2ca82870d6e266c4d58051011641646f4839d231a543c3818db304be09ec1038221281602b41ec83591d86124459c8b210653461434240ad815a0ca471140ad97b20884a058587006a023c056835d1d8611f430b969104c50d76a058587020216c403c8b630ad6471212fc587006a0c1c228940b17b2193c12f835d1d020d942d980ad16ed2f663c58e23196d022e35b8595135617944cd805107462f4c1148341050e543c59c8abb0bca2a24583808b07022a225e9cd4d1cd9089e89f822700ee5d024d5c3a3004905e62c381790c3e4a54a3f499b8bd627924a0c58d0bd2048c81c45958682266c01a8013050e2504b558b3882f3165400f809702f102b601a84f70159266e01a8b3b022641641438b392a1e00d40098d5120b9250659d920120b9216e3c58507864e216a143c9410a0e189c4d58287022600d40098c1d0ffa31fc15e8cbd12ba0e64a81495d88ca11740e0933e9283141c31389ab050e044c01a8013128230743fe8c6f18fe0af43eb8465029a4feca814941806a0a1c00997548a0f0a1c089803500261ff465e888f2a0502b605693f92126141a206c4cf208502b62a487432ea20254056900a850f0a1c3fe8cd6850f188cb314007806a103430880070f8e17aca11828712b91f5e1d38ece8b9b2c1c5448f6f2e9d06be3f78a71206210a429587d682635604098414f826216142c68e530ade560494481af0b9a053c0f1c53115fd053e0a78af915622a6457e8af306fe278429a898f15ee31146df414f829e078c909891b15ce2b845758ac513c2263c6228bd2923736d448d8b3f13ce28ac5528c9f16460c4c1bf8907122231744858215188a22b4495899506864a644bc491b980624b44958929121632b446a8c45180e1674bbd8b950c1248a48e785f90f9e124c38a89f68b9b16342c28131049e0cfc67b8b12835f04c4ac092890b0a17a42b78687035e0cfc298929d06260eea298cb41168e14c457643bb8d0e35d4af28de2835f04c434383a50d7a302a098c585077606bc57f856f1ca61634098899b163a2a4495a8c5d1256467a298cec1165106be2b78e530b1a16141dd8131133606bc57c85310e1a2bdc3878af515e2) (ReplayFast.packedGroup 6 0x441c431870d15a219a435386a9096a08a473a4eb99fb21e3a638cba50f063942034c5eb00d1243e769904c90c7243c63880351596218c566802f06820e8c53d8ad31e6617945648d1f15a2245429e8cad13c22b5a487cacf18e22b3454a8ac5121e2b240118ad0826704cc6e7490f806a243c5654e6d8466049268dc491018931c65628eb915922b645678acd0cbe271c52384bf17ea346c56c8acf1cda02ac56b8acd1d722b2432f88eb0e361c345fa84bf10c6271c5238a0b125a268c7d391171f4a097c5ae8a951706370463891ae9d7339b41a08a95159e08cc43185e50b0a39b45668eb90216177c25a8d0f12860bb479a8aac9d7339b4567886304662b1412585e51002436c61387ab14f643ccaae837d009231d2740c181159539b656793e715ae218c71ac7fd1c69218e0898acb1cda2b6475c8acd158e218c53d4d1590e23452431cacf0ae6197c4e38a471416218c7d28d251242585441d80ab002a2b5c49689951f4e3a0486790f3066d218e2b989a31342269c00a88d50b363b9c431926f261e4f140b44eb99cda2b1c75c8ace944b28944f04e6d959a2b3c5628e6d15a62b1c5688f4700462b22736cacd02262b2c56387f5158a12842b98acf1b1e1674370890715a232a4469868b0e461f942fc954b09d655d47364eb9959a0e945628e27159217a46378ad727ce3ac640087aa9c03083c70092969d1b188ca804e8b988a3e92740c5730662271c52387b70f661bb4a0a8193031a4282736c6430c8a4e5a71acf8715a138ce06c80d6896312c4adb4e258502210a005cc5d00164cc2711c31901c20d1a700c7810f0a38ba3accbe50cfe19f410787589bfb19ac3368d869bf317943244df18fde1f926f6c0f90f1d049632f81249bd3158c59f4de3adba5dca4d4c11b135104ce1c281329b934a446fe4c2b8b7e30aa47ec65f11f936d60558fc2909700d44254da7806a5aca6cfc0352b8136760558046880707242014cb79fb25e0a2c7c58f196d0ad639982b49b170c6c8df4b778f1a2dda6c1c58d211120ae0bb882a9ae3394caf942cf8b0e0b3a604c7211811164e2c98dec9ab31ccc5e5458b806a42aa0c0d327050d03e62c48180811f03e4047417182e2023a0bbc177011d03be077808e81e703cc04740f181e2023a0bec17d011d034e069808e8193032404740cb8196023a0c0c58b011d031e063808e81a3034404740af815e023a00fc01f0301061600f81848253007c094401d803a0602093c01d024d34c675a8dd686b30e541ac4cf999f22c72696cb17163a2c4c56f91571601348e55a8e61159534160038a8a99ff424453e4cf9962e2c4c8ea8ade99af2cfc5988cbba2122baa65bd0850bb5322649993390485319e3fb8f930fc61f9c39c842d048531266cc8ade976b2ed40944c2bac6e17146cc811514f930761cc87f7061d302e2f795aa92b703644ad8c2a97bf3564823808e97ab2d1c56b8b0d1552316c54742b988ca0ae422f4b63968e52746274b4da59a3502502d0791d3d21b62b88cd08c670cac7a2421b834e3d0431180f90566086a2ebc52b08be11740d182bd00f10ad6334899f056914ce20381050f890b7609a852b0f890ae616e82b8883b25f42998c4512410eee07f8135072e48ac9fd8f40876f12d4255848e83df15e44bf897d130e338c6568ca91dce3e9c3db9329222e19541f090c8825b2b9ca718007167a2cb453389e70f2625f4654904d162e00d45a08d9923ea17243c08bf50f2626145dd841c800f01bc573812d0bd2001c0898b2d15f22c2458b84bf1f82245462e8df5093a124c650892d12322eec6968a2b13ce19442ab88d50ae649bc2fc81ef016642b2096c12d0ffa001c9718e8a86df1e0c25f8573122a250c1b785c6825b01bc57383b71612001c5968113162e04bc096904c876f4a245a0800700de044c58b8af9167e15cc0978a671456279c1db8ad308321f4c4d189a11216175a1dbc3b7157a0c4c5a0800700de044c58b8af90ae60eec59645d78016167a1dbc3ab000e01bc0898af915ce0cc46da42fd8216122a167c0fd0c4a16da0a7c7fd21b1048602982cf019f2dcc73b406f8bd62b9c0038b2d074a00bc5a082471c521af4067807501fa077c87e815d0c4a06a41378b172e061e8420987d3134632848268b09166a053c090806f20660bf2196d2030659091e1d285eb18dd033e00386bd005e2d041d28b2d1646197c2f580cf01fe56f467a8ad32c6615bc72593aa828b040c51a9358819f00bc5a08007028a033c1238b170b0e1e3c819896d1e19091e55e8b2315ce001c596824718ce2c22123c007029e0484819878e824304847cb8f0c828b2cfca878246819f001c2f5802f157a175c3c6878b019e05142da82fda4060bf4196ca3526b21b5a17ed05324e6176a0a2c6350a3a14ac36b958b1699033e00385eb005e2af42eb8b3f1682051456983b72e2a033a0a2c78d0f160e942f5902d065a3e84281886d17aa16dc2da861d2d423e5c25586330792051417e486d9c021c34281940b2b8e21ae3708ea28baf1e345a08b2d1646197c5738b0920a223ac974870d0af22c5c067902d065a175c04740cf8f16033c4f88a052cc9175e51a9705295d0bb6189865f06fe449a127c233197504b612789148027004c1ff8b8d1e821f0a009c7c70c5a2f32003c00710da2d8c1d2812c800f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca459d870d162a11dc5448fbf01022cdc81d88010d663284407912b10ab347c583480f914e242c0408b3720761acc60d8abb07020c4c57b8b2101ce15cc72a867b0b4511de0408b3720761acc60d8abb06262004182872916761c342e88cc915ee2c846ef867521e90c160408b372076200481d8081166e1acc37087750aa611dc09f83052076020464a8b368ba317ac42a4305a076020459b85d11512020459b880f162a022c81d8081166e1acc4078b150c2244ac18290ec901f40ec0408b370d661944496890b19424ad43e8cd1f2241174682c8aba88ef40ec0408b370d66174460d8aba810340ec0408729058f4c6459d4081810240ec37087b1058e2cec3fc93a50eea0dbc40742c78f2625f44c38ce3188a3b9c7d3914b127107be3bc85530ca1058e5728d6d1675045e0bd8b6681031ec40408035167640ec35a8aa306de0b1c3ca897d188a1f4c210805b130a32145b881630d0e1d245138a63022e005c2978d8c822f02043d88035167640ec35a8aa306de2b943ca897d188a358c56887d3084226146428b7102c6045c3c88f8902f62d9c55d94f907ce2f8c7924081822e40ec35a87b106de2b941638795130e3b9c4be8ca9162a3e5400b8081167651a45ff864515a22c1c85481ee81030b1c7ca8017035a1ec458a903b0d6a2a8c1b78ae50f2a25f462289851ad625fc46a88530d0e3e243a4892100b6358c56884771e4a01fc04088590a7646cc54489e316421bbc95b882f15ee56f455d831300123a148ac447780aa32c40c685fd0bf611dc29c84ed144e451a0b1d321083e0c6c3e8816315a13e563d8903b0d6a0dbc5728795130e3b9c58a90a90a5e045c4be8ca9188a338c7d38939167651a45ff864315a22c1c0f7cd1f13c607ba49ccf891f4a24e208bd03b0d6a1ec41b7879512fa311408b8bff13222cea0b1cb2115ca4c8411782d3059a1e14189825b040e19ec55d804907e22a241cb95bd06ca562457b4117882640ec35a8aa30f620dbc163879512fa2dc4622897f11822b4418d8117211608bca628b210dde104c7c48035085a2c5400b852f1bc20f8c0b1411796421bbc4f18ad108263e240d68433006a2c543ca8165010a0c6c4bf897d118223545b883b50772422c1ba83e303da045c2fe85fb08ee27da163cf95058e2cea7cad03b0f621ad41b786e12b0a203e2a9880e858f40ec3d886b506de1e544be8c451f4a1ec481d86b506de1e5467182c715ca3e245f18bf99f4e3c925f1c795130e3b9c4be8c45130a35ac671807f01022fe45f1915c9f131bb4590493992423c923bbc63d0c72005a3a3c77712721d1a357c3a5138917463d886af06de2a8c1ef83150ba2208a7c0c03524251abe1a0903a88935db46c54305a076200435986e11efe1cb418287750eee026429f843d08924eb43574f7f8f6240ec5ff8b3b160e04541b786b318362aec04b84271efe00846a6866d09a608a4353848b0e1a39247df4f7f812a40ec3598245105619ac4b986a9096a1c34881907a9ef300d408990590c2216547b3d213027d0c163968017060a1dda5a8cb510bbd396e10e8c24820f2d442ef85db0246041c1784b518f122d447294d6f8a4615a2021c4cf09a2010a6b6cd6f0fa624847b38e5b222e45c47928d6d1f4d3d9e72d914a9e4b2c843778de086df2a8c1b78387166d0dbe7b38f2506fa543c400905921b62b94a6f812115ee044c58a905902263f1c7bc831b10c60fc44c4967516062c7c62e836e9ef33f1c7b7d56f10ea128443b966e9ecf2a8c1bf8aba9eab4b145904f45900243b2792caa3070a2a225ffc7f90e522ffa78fcf1f038a007278fc0cd038a007a78ecda51ec2085c3424f0d988a1f4c49088c7036e47aa784c4a10f0246846cd8215042e083c87188251b4a14542d284e901ce012a769caad027e2b54879963e9d9f083c3404e818e3230d273ac3831c6b0f9c6584c198d6a0c34905877893eb197c6788cad1206336c19987b483e30a040f84933806e24cc3f3413f93ea04fc5638ac5159a12844318ad30f0215cc6d78e8093eb04fc5638ac5159a12842ce886315a631744958c031589218e4fa88630d660e9460c49f594f62b1473a8995027e2b1c43186b318362ab4073880101562b5c3d986e11c6a24345d58acd15a21c849d28a95071627d271ac13f1c6a2b1a73ac13f158e218c3598c1b155a039c4858e359e6e2b3209fce35027d38fe6018ed31a3d04fe09f8e3f14f6218c73a8ad30d6620041a087a922562b1454a955d06fa43cc024959718ea08a461b8ad09ceb38fc09f88631d9e0e8c35b8025197e179456c8e7515893b3e566813f152a55748798e3f14f604fc556838b15ae1b8c4e38a4714161ecc411899507ca0f9c35088a70d0a19fc1a380db23fe369424f8ac49c7f2b14431899b152a04fc556837f21e6271c5238a0b005e437c56c88010ffa2b4c56b8acd2aba41b42b18e3f2e5e208c38a8717132a263c1f283e70d4231147d68fa51f2904fe431813f0283266c090413f873229ec78487ab0bca565c4318ac51d9e2a5402483850f5617945648acd20b22b4c78680351596347c48a891d195a21744f08141027e2b5c0e980d9080e0ae41b24f0d958a2b4c2b18ad90ca23be44948f872bad3c2643190590ffa3be656b972f13323b9c4b84ef78c96023a776c5eb21893a067408ad69ceb) (ReplayFast.packedGroup 6 0x72504c32517be0a4c5c486a4938b1b6436e85490a0911de23b8754916f1ff41cc840708ba11940e0935103c11f4652a91d68d132b745868aef1d822c0a040c9c501021a243e88f4f16751f463e88a09197e22da504c6891c522822524c08f06bd282604086891412292459d4b91aeb62c3a524c74d1575282619880811e4a2cec7bf89c581023efa45bc08116750dbe2c285e51f060dbc2dc47d1966a02043868f310fa22ce45c88df11f4222dc59a80811e621c343e88b391be2104c34487ef0f5200d421b83a31ef122de5958081166a3cc43e8868916721fbc3d385e90bd622da3e8cb3501023cc434486af0fa122de7a58ae48fa32a240408b351e6200d458a86890e1a40a43fb874d027e5aac55d90f31db20e044ee899501ce32843e8475b8f12394c35386a909a25a223a6c39913891aae4838ca9139102060408b348d331aac57240818d322ce4b35892b195a1ecc34c8b39010255a2355c9e916411a661438b152ad21a243fe92fd086e32f41be83a515762a8c54483130d322bdc1d88b208d331a243fe9569086e2aec18992fd074a0df465e8287162a44ac58385cd0af2104c3e0875a8d131a24ab486ab0e9a3c9435b8699160e1ff486f82870eb60cbc7be84131ef11a6679286890d561d34ab485850d311aae79282870d122c54ab4856f0ae615e457b8b070d33179435b95810d261aaca7884cf0d3256fa3a6caf70e9a22dc54486892ad22c8457286b715463c945048abb065e0c6c09f474d95ee2c8457284a129121a24ab486b715462b9445b8a8900922c842508f25050e2c5459a888711d213a4272874b096a4a6c32e83850e9922de5728f25025e2c843fe88b7228126a67d78e12916f443465a468994922cac7df8a491e4a1c3459d8df108260a1c2898abb1f121a2445b8b0710ee26a2289c7ef050e36741ce8513026a28c45de895c93530a1c58a85791b322b92344cb3b1e4a06bc09f831b1f7e2c1c1438b150af2298c4f18a270e1a1fbca258b910c9214bc6f8841315ca12fc8268e2d0ee224643448bbb13520dea7c4cd05162e3e245844fbf9e4a1c3459d8df117223e8621587d494933c943868b3b1722292460ed36b0fa9292635b8f250e1a2cec6f8841317220a1c60e8ae514923e566828b1716122af47c4d3f31a3d30761438f951839292659d8f250d6e0a1c7c48a491f2b04842894a499e4a0a1c58a8f2516761c343f7944b1722192404c8b070af20a1c7c4854b1576292432e9545011a00bc7774a49adf229227c4cf2516761c345c886b7183a3dfe3868df108260a1c7bccabb15462c541bf83130b993d562bc838106264eca4aecf41270e257260ec7ef18aa101c83987c70f8a30741cc895d857a25727a5caf71c7a2c1a798d4c316653c9659a8ae516724bb45904eb5a93a2cc269bcd371259141e3348fd71fb2141c28184cf1e9639325d8cbb1091a186430e8547002d2ec60bd8bb09ccf1d3c3ab82a5059a2e0272ac71500b5377e334864b17bd363608a84b524e247f23a6c70d0e9a42f435845558aaa19426b6cb171a0a4ad455e4c8981921e3a63cc699099e3ae25fcd3e32ed612b42dc4be3968e2ca459988132ced2d2e0d283d28ff7007c319477f8cbe128463c87fa8aaf2c8401990fa88ef3ad43e7436f8a4e4ef216ac69105aa1a320b1c7f5254e1f6c644403388ee2b940b18b370aae00cc2f28b07097e17ac0288a890efe2aec81d9151106e2a8c1148c8a80672b943bf8abb0f62058c59b85572076200423b808129be278c7c486e123362a8c1b7823306262d2c583912b21b62a24062804902063e5c58a810b091631d4458821510a6240c2ec8a1f14b63f742c080329697058c59b8557207620048cd8aa315ca1dfc55d847722a2437c544477f95ca11dc0b18b3707323e243bf891919422eec4d18b4b138a2cec7d28d2512422fe25a5d03b02c62cdc2ab84770e8e2c1c25f808129be1ae48bf49d180d21ae4090477fa076058c59b85570e8e2c1c23b86e11b321dfc2bc8a89162a01a42f5810316951dfe23b903b02c62cdc2ab874717262c1a3a3c5e51e69155e5728b2114c61bbc0b18b370e8e2bdc0408113162a15cc81d880108ee278c7c48e2709423e148a08907121a317448588d31ad624ac90e8dfb0bf219446c48aa30aae2744276474782c62cdc3a38b3b15762bdc0408113162a15cc81d880108ee537c00d8b0706265394716474795762bdc0b18b370102044c58a857329be40ec370874715463d5457247478f9a200435c83a3061a1d1c9d2877f03a61c342a99456901f3cd40624163901e058a49cce8b12f9203e040879312fe32b43db83d920761fe44c38ee70f221b8432a865103a6154c4078d4f2d5624e46a2872f0d7e1dd23a3c30d274a1d1c1758462927340ec3fc8477006e1f9a407c035162a40ec04094df13c63e2437095850faa2c1c3c980bb92fe25f44c38cad19523b9c3db82af01751f5632187d4817723542bc85c51ea6195485489030bf606c405d8da5075e520a23bc08116550c167c28b2080375e543ed801a810340ec0408b3708ee20041828a890ba23de2182c7b101022cdc81d86b318362aec189880f1346229c23b808b06de2a8c1828af71e622c82182d03b01022cdc18287290e5a1acc60d8801242644ac7bf813e901f40ec18287291cce2cea23bd03b060a)) (q (ReplayFast.packedGroup 6 0x1c3451d87531872050a174c0d9013e028447488f118ba21740a18a3b01fe293c25082e8880b1e544c28c850f22092c051809f04b608a43cc89851ad61b04334809f014a1c848b786b085d32f842d0422da7260bd2113c5bb09222e120f1c1db0355065611097012c8a11120b0cfd9032d0516904822d1a1e14ec262413d872a350a061c13d0cde19c40be814501864ec4a0594251b4d0516337867102fa1e2c36a84fb284a0f5209ec13d09de051427d8501284a2eb400b41459b7a078a09ec6330656140c0f1413981ce1dfa061cdbd109501b603680c313562ca409c8b3b21de3b045a08b330cbe04f409c859913e628dc5a386e3028a2c74227843f00de1a7c85f8daf08d636ec0f4859711ad05167608b41168e1b8c599865f027a2c3c09c80c31e4a161c2da84910cfa24f44778f1715d904f659981391d822cec5a080c300da33b42c28fbb168e2ca457686e30cbe04f479285b5028a399438684fc827b3b045a0806d02722bb42b18b290cbe3eec5a386e3049627cc51b8a73163a2784037924d1b5e3b244c787130e22127c24a896511a637541528e6705ea22646c488c709da05842fe413982723b045a080c300da2ca457689d5132a27841d18c6f168d04e67608b41018601b45619391073a31bc5f140cf874e03fc96093ab1e0a16e472191308187033c06181390a622b0a09cc13905de033c03683a30d6e4bf45a380c31d822d0457685eb00a22a442cc8b8f0bca0cc45948bd30dc6375411489671c920454189838106ed04e606780c31d8201b41d186b716822bb42f58051152216645c782790452045409c8ac306260e047e74139819e14c406140cf818617ac028806d0746033c1868c8b04be0ba45e040cf880a030e06185e9019d030e5768aff00da27cc51b8a731522089c0c080ab0ffa2ca44098b1d16d22d0459d8cbd1f0a158c8358b33120e2434488890b0c5e197c6c78edd097212f44698d6b115a2b647ae86e10dca1b9c2748a310f8a2b0c61183d901ce083c1a290e5027a04e406185ff032a27da113c05115fe2d1c576806d165207cc4f48b4083e70e8c400830d0d72322c6fd827b03e6089a7dfc5030c653e866548b92819f3b040674f89a03a2be27bfc65f16052d7e51789eb16bd3df620c82a29ef30e0477d4f718d6a4e92341c46d0d053d2e342867f093e4a7c8ff896b054e3692237c46f0bf2475c28784790a6e3cc62539111098d3c9601a8f2516822ca47988623168e1b8c9758aec9c4338846ea4df39c8a37ca798c0351e4a2d045948aff03022d1c4f48aec9e4b00d47604ed9a08e023a760c34100d93ac60368aab071a2d12731c387155536764c595411ee218726b0c3351cc52eb60bd8bac9a0f1ad4b95455b8ab619421eec3dd05a1317e8fc8b4522161e4a3ddc3e70f7513be212961909f613ba62ad1b70c92185a61dc79318761d5a413cc5d2e22209a5c8d7090f852d3e417880d08d617e2500c98b035206946b0850301ad25ae0c88193028522ae07985b89143008433889c48b471ecc34f898f11a617ec37187b3131e31144ca890b0f9e1f4c4908715036e2d7447a85a30a1e126c27645a39b5e168c0598be485db3154709406f80de2782044c6330f1d01be91f899480db2aac576806d00de2a441768ac3011241640678531a0b2101659d8aed080a2d02176c06f00da0cc4ab28b3b155601bc548838b15da012453989f3165208548778b4705da1d24298893d111a22ac12e8259069608a42d98dcf1666218e3598c368b670b2437686ef10662282298c87715da01b45878b2921de0bb429885b3089e170a2d9caed155601bc548806d165243bc176858701122aac10a806f15220e2c576804900da19a4359878f186e0c441148259110a2dc45c84531896a12fc9198b3285db2d1c1768b4080df01bc29885eb074a3ac217fc5890b6e16d407e8b6b05fd14c659d8b4100de2bb4202d0ef168e2ca4176c6e3087d078e42595c7281501be097806d15da033c4008c9500dd033e57f8b0f15da2d042b18cb5165101be0558b470e922bfc5878a7313e628dc5998113163a4134005891480db01b40379581168d01be029806d03c62bfc0678ac315560dfc2c285e915da1ec40378e2912d610145a08b3b16521b8c514813f0b6656fc267924d28662d3c38681cd146a418a037c05300da078c57f80cf15862aac1bf8585242653a44b5806e83c72aac594859903c62d1c576806d05da2ccc089865f163a2da49628f851586242c1cf89950f6e0f644c442ed955616640f1881316762ca45a38aed14e627cc51b82ed163a2da47c28531121641644ca8ac324324a641bf8a0085db1844283813f15863b644ea899483c75604036caed15562a441768aff00da02ac0c08b41163a158c59488131f0a317c60b406d85da01b419883131a0d01b61768aff158636745b481e307322bb440090ed16522ccc036865f10c60fc44c441e385da2b0c6ce8b6903c53676089850716750bb62c285e51b3a0bb4a1985df039a4f8c704480f8bca22e44074d9d85da2fe62c285e52866177c0e68bf885db2aac5488aed009212d41768b410ac64e8427342ed896a2aac59485850bca1d1c56188b916663afc1768942811302245994bbd81e616da044cb0f177a1e043c28088977b2c3c08a84bf046636dc95e891d0f063c445c84a55838e) (q (ReplayFast.packedGroup 6 0x1fbc3fa8a33145627844ca8e451a1d0d4e3fe8a3285d32004515429f808e1ecc3db85f90bf60abc288818d12a507966208a1e816b00f401d803f143e343c4a488770b9102962df89bc8147011c654912f0232311443687d312420db492c40a1960636dc542409f85260a2c0bb816d09f201e203fc09f00fe1bd43ff87c50e421bd433486d70ffe2f4463f409f81562c9203fc0ab0dea1ffc57487c501561ffc7c38afb09422cbc32f86f517f62afc3a483f715aa318418a807b0ae6027c03f830d10e22a9c49a8e18813f31fc3ff88f880ff011c05583f715aa1d2463f8c6100f61ffc7c38afb0ae61bd45fd8abf062a142c1ec8b2f0942197c4f58a2f00fe54cc5a2870d21c221c43c38943126a230c740868d0d1e1a0425c81e5042e439442891b5076901fe2048c7f07ee1ffc37a87232b0a2f44a26407d972a0464355407b962e02ac58c40599c5614fc3be405793c22b8202acb0d15fa417c3e8404785d229ac04f80a114ae044c05a807b00fa015c03f805500b2380c0238a3f215224a462287cf0e1a1c3c12f8a6681430284529807b00fa015c03f805500b2027c7018a4b121e42a2050c07b00fa015c03f805500b20ba45358047147e0e8c0508a73016a1fdc2448a4b1936293c25085731d5e45e2050c047147e0ba453580a114ce1ae44008cc900a207ca050c07b00fa015c03f805500b2027c70180a30e1e292c854899d23a5027e14f8047147e0ba453586b7013e290c1ce90a9076224a42098c450f9e298c38684190cd2291c3538f13064a0fc4382848701960d7a04fc40514a6011c51f82e914d6027c05080a5133628ec85481150702215c49640a586a629bc14f82e914d6293c0528a570c2245b452340a5880a294c2b88313053e011c51f82e914d61adc05080a50ca2515c496870d194221cc7e0865d1fed10161a98a6f008e28fc1748a6b0d6e0e8c6528a4f14960d0453389e914b50d4e0238a3f05d229ac35b835325f90ec605080a519fa1f4a1a9c047147e0ba41d18a6a853f29cc1748a6b008e32fc51f425782e201e20a1c79b043a03e2023c04706a629aa023c047080a29ca023c25714de0ec452781430226295c2b98a4b0156092c0238a43053e296a202c07b00fa015c03f805500b2050c7018a4b04ae29bc055910914cd0ec612b8a6f0762060452b43b1949601ec03e805700fe015402c81431c06095c53780ab14ce092c1d881211476415452985e50d250ec6521840514760e2c1d84405949601ec03e805700fe015402c81431c0610145298f432dc5101612b958114dd0ec6525807b00fa015c03f805500b2050c701825714de02ac533809f014228ec82a8a530bca03141d88f9711e2042c841425784ae299c854892b195a278452d43b1a2f2346cb71429f80f601f402b807f00aa01640a18e030cbe4b1212bc8010286028412b8a4314960a7c8bc96e30922436c4078a3b149e044c0738a57177229d4998429f84ae290c4788821053d095e03d807d00ae01fc02a80590286380c5258233100212241d8865f064a095c00d8a471cee1d1c5398a3b293e293a1d8c07b00fa015c03f805500b2050c70184890cbe08cc525825707321d1c52781132152043c52b425794a635ec25f8d0d11cd050e03f807d00f6016402a80571bc20ec4537814304ae101453586690146027c3c989851e36321421f86a90452113e1c3825a887f028c052870d0e421d5453342e985d21e4a202c0a3014a416453390a9125e3c6c3ab86e314b5095e1d88a6f014601fc03e807b00b20154052805704ae299c24486e30eae290c4b38889053f0dfc921425784ae050c334824b186e4fac5ce42578e42290c1d88a6f028619a403f807d00f6016402a80570912101414f843f04ae11161148c36887f221c8c48a4707ea2e22202c05700b201ec03e807f00aa050c24483b114de143461b8bdd090a08a43198257148e4624443429f80ae016403d807d00fe01540a184890e42290c1d88a6f0cd210141148257110e462452383d517ba1b645f48175053d095e10a80a3013e095a202c143186d0ec652d814306a629ac97e90ef030210dc1be83a5149e295c5218a3b06260ec21a9c3870f2a0ba64c38ee72151050e0a182e914d5050e1c3814285d30ba40a183531486092c1c28a3b27ee2dac518435386fe050a174c14300ae016403d807d00fe015424480a314de0e1c53586b314ce292c3718e20828710145358a4b0d66299c02b805900f601f403f80550912092c0a187e9111a2224477896722f21284527843f21de29ba0a1c40514d6292c3598a6700ae016403d807d00fe015424480a3013e02940a1822904b6223444488ef12ce45e42508a4f21de499c5374143880a29ac52586b314ce19a404f80a50286223444488ef12ce139c25a86b10e1a49220a1c40514d61acc533805700b201ec03e807f00aa1224125914f05d20d4c103814306c50d4e3598a6706a635ac49790a8887f028c052926686a70c945238a4b0cd2027c052917909ce19ec25a86b1260201b43868fa285d3292c3598a670cd2027c05282e90f1a3f641a9843f22f2139c24884a1096a26b452786b1091e16ec2dc86c50da61e7c9158bea887f0f644748cad080e3f2c53742e9840e1acc533933b0287292c33480a3013e028405280d905d245e427384a10cf612d452786b10242) (ReplayFast.packedGroup 6 0xc44e4932901da26844d38cad1dce3f8c8119117226d03b608c83130fa6248405c83690fd2229c424880d03d64a7c1a383e701d902e649680b891d715e4865890310e6108448a892b1342347c05c425f9626197c56f89d1097e2a0c83d88eb12321c345dd825f1b822a725b0d6d50db12d7e65688d527a52d766248b12969f20444324a75956615e455a4a73a02a2bd2537cf7f160929ae5598aaf14a629e2533cbf116e231c250dc923132a268c2fd85f91ac6286a531c8150cf5296e59180ab164d295e3ed867a949f293c5544a53897e08cc08a83851b6e4af448e87831e05293e5868aeb151e45445604a4b842a32b44299219068e1c4c06d880c81472c145898a87022a242201cc0390145011e0238b5e92a7011c4a94a47808e00e47a54a43808e4322413c0470072209a51fc039008e2d3a51dc039008e3c22005c039008e002a51bc04700723c32519c0471ccd28be0238f1c8b67011c2d94759808e00e43ac424f8072093a258c047007212c2161c039058528ae0238f60944f00e40238c6c8013011c0044979807225e2511c039008e3cba04dc039008e026a190c039008e0c8250fc039008e429250dc047208906d602381b4942f011c96f46138072184a509c039008e32624b7c047007225ba04ec039008e0272507c0472975282e01c8dc6940f011c6f14a03808e2e02026c0470099005601c801493ff011c01c93da93ef011c01c96ec93ab011c9a541e7808e00e40f349bd80723bc24d6c04700725c4a4d5c047007252c24cec039008e43924c9c03923fd252e01c80471d11252601c8047287524be023803919a524960238dc89223011ca0a490f808e504247cc039008e4562478c04700722dba473c0391d09238e01c9370918f00e40238e7c9187011c01c9252910b011c01c899290bb011c9164857808e39ca403c039008e201a428c03922c1212e01c90e2907700e45f24837807244ca419c04700723132418c039008e4602417c0391c35208601c91de902f00e48d3400f8072003a408c0391021202601c8808901b00e4406481580722dfa3f5c039008e2d723f4c039008e20ea3edc0470072231a3e8c039008e205a3bfc039008e20c2043c039008e021a3aac04710291d4e023883280cb011c0324713808e20ba355c047170519ee0238da48bff00e475645a3808e2d822cbc9a31c8a32845c98f0f150915764d189a719423b9c6018b2d1726341229fc25f23360e8c1868727178111561f884548a6307247bb452986362b5227ed611166513be5a28ad5165e2c94272c65f2c6512f636f85471d05121e2438ad515b22b3c5668ad3152a1c3caf54487889e1e744bf897d19e23114b0a8b3320322ca2227cb3d165e2c945538b450e1e08cc20c93b8887f10fc9668b9c887f1b7c2a3864d1d0602542ae42ed806a101c3f982ec8763358c563439d8cd619b491b437983ba048c0ab403d8ff21f6c01e436d9e3e177a00cc407061e00fc00c427f8ff200d41cb83f1064a328c214827f1c0e077400f801d01e20d7a174c2d916f509fe1f8852883cb101c9fb95a6817300e44908fa7218502d613f80a587660ee40c680b880d3011c01c85730dc6168a01fc465057a0c3a01dc9c906d21f4a01cc3b112fe32b401c86e100761ecc519403986da28ac01c8a0e807b5ca400b4039943e01a4517843f007628cc3c9897d1952029450b8039007e26146b584e70aa613942488c8512fe32b401e80b506f20ba450187b30cf6516c0f289ff291e281a05ac0b514461c84513437980d228bc01e80390ef20bbc186844f140507960348a2f071a121a01dc069145e0de401d8387140500ee0348a2f097a27fc1ce843f016a288c01d840701220794a4c95bd0fd628dc50b8a0b143610644ba44bd80d20e24517437986f2281c277892486f301a45178039007612f44ff84ef06f203646744379807a00ec1bb837906220c6c209888b1a7a282c9a083952da913be0348c93145d12f6203843f00d228bc01e803b29ee0c441a7448780d228bc01e803911c510fe1d88a13130a35ac5078a1f007200fc8b243b180d20ec21cec383140d0db6034843f145d0ba60348a2f016a288c35a843f145507963f9853280d301a450740a5807600fc2e4406983ca285c034803b007e477485d4069814a02d45118a2b0d6601a44ff81e5142e02d4511803d007e416441b8a06814b079450b8039007e284c50f84a109ca239c65480a483cb02d451181e5197a0ba44ff80b5144607945078a1f14060db42f28a130b4e281c82c8a2b144e59c4283813b14350db60f28c27140e0ba44ff838b24960db444242e9816a288c0f28a1f007a00e401d85e91cee281c189835314060dfc17443538d6e4642174c21518e907963fe82e91466287c37190bb1d9223a205ac0b50cbe287a05ac39d2dba287c4a58f11129223bc2438a0f016a285c0f28353007200fc277439dadba287c4a488ef016a285c0f28353007200fc50384bd073a283c277cc9b22ca284a25eca072dba252c5018353016a285c0f28e7713fe3c44410803d007200ec1c28259040e0ddc18d902f027d121e1be8924880b1c8c202443f8f2630c485d44059f7200dc3f243b587e20c946a794610fa90d4e1a981e5945e00f401f81e487631e4c517436d96e224921a9c2e906da28dc50f929106a50db650f803d007e)))) (q (q (ReplayFast.packedGroup 6 0x416458987f5080a2c52185c21506260dfc1a18f7b10a61bbc127425f80ee0c2c14588a12a8d01ee6248b1712262bc403d8ab520b21d1c12f8b0080f7244c5788c49162e2b7c0498a9d1002437c541804916221e4403d8b1b13ae08541c58b1510661a8444488a704b209741a582290b66373c4318b12906701b44898af118922c5c40090df1506024c54e838b1622085456f80490f2201ec58d89d7132a268c94c8fe324321aac44d89592472221c4468cf119ce23bc4f68a4b0d0212444078b010fa61f3c8cb8921232a20cc38e4a4b87161e0c3318a4a98933124660cb11163632f69768ade9933470c6df4c938e2a1faa624c91315e243bc58a4913922616640498c49162a31b605587fd0732101c00c93490346384a0a8c1511abd312603689130126348c4c6c7910ffa31b2489c98d12262c042cc8fc7163601b45888c49156a37341618f9b1be931264898b010b323f1c0498a9d162241645898233024a2b7a4c6cb1b131a2c42489cb1b1622244c4c6cb1713d22b7a489cb1b0b32024c588880115be436c4899059162626340338ccb00652d769c48c491f05097e2df8b1100da097c6964353941619ea049c09315e22d7456f834106a643c2647c41319174b3c58a4b5d90022d74641cc8313323b9c8758b1696bb1ff458d435396224bb458b4093992601b45888adf094216640498b011f8e528c4838ca916b9024e649806d1622024c5418c8f15be12846458b1b0bd2008ca9c835329be36bc58b4b5d997e2d72649cb1101262a0c6478adf0942322c58d85991ace54e42f48b011f8e0b0ca514c8f991e200458b4c8f95be322c2cc8d4899171ff40498a8315be1e4403d8b110fae407c5898f471601024e6458ab5191e2c6c0498b13192624b46478b1b0f2243ac03d4c93991e2c6c5888c8b156a1a8456f84a120321b845184c8f95be323c1a08b16991f2c443d88ede99172c440738adf1e6e323c6458b1a991f2c440738adf1e6e0d0458b8b150746241c622812f0b321e443fe8c6f197a17bc6368b13004604fc88d806c9917242c4ca834119072c444f08b1698e312142658a6498db2c6458a966320620cbc1fb80ab21de2f3437e862f03460c3c1d289129703393431949f7864a4cda3fdc099012a1922299c533166d1f1e01a8f49079e100c3fd45338fe61f1c3e286e11f0e2f3459281870a662afc63689f708523fa436387e493ef2cbc32f803516322bec2b98b81126a241c5ca89f698db1fcc630cf39259e10a4ba988c78a8e152c15a4533806a2c643f98f8715f615cc3e38bcd033a069c0c38b250f8a1b846518f93118e2cbc33485330e6659c479c944b09e62fc6777864a918f14a457d865f1702493c49a89070936128c5f6820706ca0e5c1ca8a8d154e167c06e88c6881f069c207835e8b8f1e145f88ca90b8d31561c28ba4989b31fca6c4c499fe23e5a620cc130fd130e620c813e9863019446e4c299a663e5a602c52717cb496c5fc4be3864a3a3c9cc93028c9f193c276488f8ffa437c4474be1a62619325e0c1b70bf52ee607f8f410f7e0e6a2d5c5ab01f12ec603b9114975b4ef431585b6911f22dc44782bd1e810e6e1cd9496971f023c2db49838f7a59245b542c58f920b147a0481d8ac620746eb47e18c4631523d2d0d516211e7e32480172b1e1f9a0a1c78d0285193e47a87ea888703e411f8d4c875330143e2862b18fd0d3e07e81aa852f07346bc42138e1a4514101c081166d05e610e813c82ab320c5004117840600840bd80950b0e00d42138117171e3dd43c581551b0a5a8c22186230c420fcc7a482b70562084c0e981dd02f20ea422e834f052e11ec59b4457acae2cda1a7c03510021e7c056834e8753074c1be8457052e0e8c3d29741069f25cc8284297852e461c50042979c3e2d0a109c427022e05ec0aa8d850c423d244c196a305622e3c01a8623012e161c30f8f6b07e6080c01080951eea0c440e88d0908b6042c1be814902f21e8c02888030752341c13a822904260d3c5a14213842628020a4c149028e16e20aacb8f084e045c101802102f6161c0e18155236e367427b85bb0b6a0a5ca128f4900e60ac497a90c482ab00d41018021171e070c213817b012a3dd4188878b022e025c311940b0c420fcc7a482b70562342422d837d0c9e055405382670746200c2b487790e1a56945008995131e338c62287970fc1193e3d1837d166e14263cb897f195a280459c41558386116c1be8035012a161c284864f10062eb40aa8d070b722cdc06c879712fe32b44298a0119822b025d6c37d2d161aa2327c7a11002193a284c097006a14245d6880120a12eb601a88032e5615a43bc4b8f884e080c0bd85870a0646dc9d8940b05163d22500c0330f650c8e5a28b2918522cca101c17b040618ccb5184272559080e10186330b0e073c0e68f57140246da101c5870c66025c19181cf02f60f5c101882a940305ec1e892ad09f619dc5008078852f008404a858728160a5c8db931309ee50925c2c383191d2e0e4c5817d0c392e06294887096ff4234baf8aa696f7161c5d84b6f86260c6c5608ca315ad171eabf85c696d30e0418989a31342269c7248cad1dce466481187b711c6107c7de823914bd03b62cc85eb14fa26ec07641eb851201e2076c0ed122a3284656892d13461edc811897881db0c4c475857923ea) (ReplayFast.packedGroup 6 0x5ccc21e894488a31d3415982b50fea2cc43d483a5149d113e57582b3161a00d401f8579056a1ae43598aa9164e39b45984127824e5dac65b434d8fea32aa15acaeb006a00fc59382b50d0e1fdc1a680232a1e0d5c57e85731b1d0d5e64d8f2922550d3659382b50cbe2bac01a803f161a58bc2bc8f2d0e1a40a416fc97b027d0ad659882df15d60ad45478035007e1fdc59c8733069a24641ab444da4ca117a1abd3690fc61f5468f8b0c869b32fc5548049164e37a46428d6b09ce12d49808229080a2aa456094c90716096216fcaeb056a2a3c6f4803515fa182482f890d1ad6305c16f42b5967e2bac01a87f7005e2bf41a68b31164e18244868d6b1e2a2ce425a8c670e664b3c81482b52e650d360178afd15d61fdc59f90db1c7a2c3216fccbf15510ace0118b3885132a2c5848abd0fbe347a142c611043509261cc92e684371d049e04213864a04fa0f0c0e101d2298a0ebcfff0d2e36ac1094059861a1ad402c86a6830b075c4a1816186d6343a04dc09b0f3104b665990ef1f0e14f4061840700e204b43de8b6b0df61bf408081e103ca53dc71b83972932077c1a781610f1a52d42dd815308fe09a41ac9583038e1f840c241e182021aec370805103c216f49da84ad08fa11fc0108589060216dc1ca81970be6086c22c8279078a092210dc1ab1a4e336483295b10bc50786080942906ca16ec1be83950922121a096c0c300e2101c29e90ef19661f241448f41025a0acc1428249021201444a691ed2c2a268c67195dd058904261cb8108825b030c20387c91e8214f48778cb3025a1e2c36c86dd0e1a1dbc2a480172a1a591416f834d08b6074c77e87cf23d904b606184070f9218ac7a0862d0a7a01c414490ef196653dc0cb812d03c25534445820706fa086cb0a89a319c61e74162c44f15a9086e5a28aed16662a44555823328b50786047866f0db21b743b7854903c2005cb2282df06ae116a096c4070f920a2429e8f8719661104445808f0cde1b6436e950d2ae501c62038f87064a244c038883d1e820a2c923901b0882086c4454071864a3e1c5b586fb20fa04040cb844100e25b547f040c3a1de32cc096844d196643bc29e80c3025a1e4c4be8c45130e3b9c1628f41053a114472e8a3288a3279c5738a8b165a228488b93c51a4a4c3c38d8a56858b32cc096845107ee1e4c4c28f1b1156261c773897d195231144bf8cf1122614f441e95a70dc2061c67c8273058a2b9c5968b23222e34948268c0117da0eb42488495041e085c2dd867b0e26036440a88e7063228da489c5870c46569c0ba92b31f7e2dea455d1671d35114665990ef025a11343c9897d188a244cb09444d91562cf2162ccb31f0e04b48778793130a3c6c51889871dce25fc42986bb01860144514838f130611344d4818701c636b45b595a71e820c1c4b8828b058a081c697444d8812114422693ee94673a745714a31955e459c6eb4a299d3a2a1a4d4c79312fe33c4139898304963a743c989871dce261478d8ae30ac6375c61d8717222e280c51982a7262d260e1c7879312fe33c4139898719ce214c74e8ae3163e2a842b18215009230ec5288a46825b43bc29e8cb323d9030e29e90ef196622340968983168a2bb45998b0f0f2626144be8d6b19523c5c8268491163a3e2c2c3862301fa2dac06196f11d1904b60968b08930732cc4468983135243bc74e8b24935343bc4d44983a1de260c4d4cb2f1cba2b8a4c1d0ef13063a7457449838e1e43bc52e8e9b1615244e4d48913130627b672e96b8935314f48778b452aaa260e29e90ef18be32cc489879512fa3114b0a4913a1de22ae5749109165d228659e8e9b168122362c28f870a7a43bc2f38983114222ac7a0862b0c461efc489888d149a594c9099559131b397456249138516571c4e2930509fe2f8463148ab9f0e16144c1853d0f9216dc41e83d901b222349098ed2911b1614450888d0f9216d42db8c7f0956146c07986dd04021e3a446c585114222347a0862b051222ac7db80f28997132c7e448ab874216141bc8fb72e46271414280171bfe1772450c66f0ce203cc5d688aa911b188c167967f2b4e13ec63f4863880e04143e448338c5a3462144c62b1e82188c14488a082b70e340ad47898f1216da2d9c2492c9a1c9c36c458b8ea6227a1a5cb0d284e2c0a0e2c6711155056e10a8c56815306f40e2815a812700fc3c98b18807f01ec0548b1b0fde0d2c0498a9d1622263425b8ab5162a14f483580231f262bc47e3803f270e102463f8bd1289a162c9628ade807f01ec58a8023160202a458d87ef20d614f45788093069612dc55a87c51c26068c01f83a5174114c64d487c4896f28c44478c6d05d902a603d84b715e22c540118b0106962c5c58880a915bd12de58a807b0fee0d2c58b8093153a2c4486f8a83080a2ad41c58a29027e40a439988071625101663387f70e9a56ac1da86bd259e10b44638df8856b151c15a43b587321fdc6518d4f076a14c4814434b86962ad40558b1b00f61fd42028a83096e2c0458a8c3d0e4604fc3f291890826494225bc07b00462c52202c07b25122c4456f807b005e2bc42508093153a0d2c55a8215160259a432f8b130d663d3a1a5c07b0fea2c4482c8b1315be0d2c541802f1cee2bc47138b0086972b7c82c8b1301262a74097834b160212dc529434b80f6)) (q (ReplayFast.packedGroup 6 0x104c109810f131e234c2fd815f16ce30e2087c9e1021d084e2b98c9f13ce242c50d410f80da1edc3d982af0fa62b844ed89790832084c0874057934626844d3890b195a3b9c64f8c0300ad086e2cc8611027e086c159cd6300d9086e15985990c2204fc3d889a31342328465687b314021b8c10d87af16f1086e0899059000e014410d945285671664308813f02262b8415989a1134e46247738ab720b2300c59142b380da1664222428d95c2276c6018952850b00543f44249944a2ada10dc61102260e6433485071fae1adc6d98fd90eee086a0ebcefd1ac5040e53e8a7f150a2334af240cf922a328462e89a31bea167c24d832080f705dc1e840559f0a2bf2012c0cf15d60acc01281130c2204fc02a90590975015606780250c2204fc08182b32425009601281d7056617a40678b0d164e2bac57e807b00aa389c25a8b3104921acc83b41d7964e2bac0678afd02062aa454785a7158200942f781d70a92044a0ebcb2715d6033c57e810315522a3c2d38ac120be0acc5a3807b07323e144868bab1ad6305c6f4905910022cc48b18eff040e350c56b410395d6033c59382b3020601440eb807b03e609261468b3e83af033c08180250bde092435b80510b2a360c63d82e7002e1ddc06785950cd21e3c1598b470c22575409f86b715fa1e441a083a3050a3f6421e89a316ca1c3497d823f03ae5d5a124caeb074e0d0459f4103804a17a40678b0d15fa2bac59383411bd232d2012c103004a09244f28aa88493009408183a5245e033c2438611167e0acc03d8aeb019e0922243c48704960acc273ce69027d121e0128ac1090e139c58d45498a0e2ce2273c0cf0c2204fc159905915d612ee59f8b472386358a243cac1004a033c82c8b3f15d6092657e918b164d009657582491552121c560904b004a2cfa243c0cf15fa0acc089807b0ae62c9c5988aeb08b30c4caf24249819e2bf4159811300f615cc5938b310cbe040c5a3905f049608cc1248ac118e60dfc5204249873e33943d688010d7908be38b822f14bd040e5478aeb02062cfc1248025874600941d3424995d6040c59f80cf15fa417c55480491bd20922222c6110243358c09f4103819e2bf4593919b1e6a2aa42d38ac0819f2bac22280cf02060484228cb5d180a203a222cb2702422cc432f80cf151e2c3422291a5155104862228121155111161a0810284a321643ed96e48243040c3598c1b15822c9c10a8313019e2a3c1c281030d6620048958aeb161a012408a844518e9040e081812104a20aa635b8cec84a3048408180cf0b0a17941288399194a049e63c858518c6177c0e6812684a32aa40678a8f070a0acc5a3812115d616142f28103164e2b04a6495370626094408b82a917f2177c31093e31f050aa62c284b5099e5214adf88e90cba39ea128cac106260acc5a39537164e532455480cf151e0e1409085850bca040c128810b0bbe177426784d10c9a3ea453495bf0cd220aa128cb3f155204842c285e5019e2a3c57580491bd23f4406c85b90922092669b8c0282432c340818b3f019e2a3c0908aa90d6e0e8c575805108860454124825115822f4c1898381227109461f88bd91e25092635b82b3168e04fcaea8d6312ea29144d18b1b096a392405691fd0cd249c2090c2b3161a040c0678a8f168e1e44090870d040619a41248587070a045477d8ad7022e02242818a350dbe0a442c9424982061e441598b47161a04841018b3f0e2a1c5c3868b0d056601ec2bc86690496033c5478b47164e27bc1c281151a3e2f544ba89150826108442987050fd603e46f68f1306222b04a648903068e071606d883a8243033c54782b3168e0454090890900f504860678a8f022a0e1459f8b2704960acc5a381030b3227bc2c38121134626943508e4919423c6c6c585c90b8a429c56b8a110f021e142be857b045e08ac8cc8809102a09243f588d7299212ec252868082430acc3e78b4682070acc59f8b3119762d1a067c2b30bd6040c125825113362bac35c8b310242374c2c280cf15820aa405690471fae25b40e242a986262c9c598865f05663ad459f89ef00f627044d189a50d4239144398f1b2ef232347f588e708a2474a090cb270206266c598865f0566094435c8eb5167e2bac12589ef062237a4090807b1382268c4d28e4510e63c6c6468feb11ce474c1548451913a0bd2090c10304a21ae4575899b1bd20acc5988dd30f1a1e2c593865f1d6a2cfc2f58b47015a25040908d11096a318cb4b89f12c321b847d18dd715ae259c5c086a11cc90486598865f167e250c5dd8e4519e226944b38e6516ca375c56b86e11b3e0222081caa9164e0acc5a38103166208cc86f8801167e342c5dd89a51381040e71486b30242040c1598b47167203e459f8aeb2426326456b444f905e1962081c12115820c4c554837f164e532471485eb089e214c1a183470326040a227ce290d662bac8a48b3e82071acc59f8b27056627bc678885311aa39ec1a3878101b216e42488fad0dc228ac081899300f602cc2fd4445888a2ce221eca8f15820e044538e492702228c84543a785662d1c8848b3085c30b845ce42b596de240a159c2b3161a00d401f8579056a1fd4227843d1f562c9c2288b312bc658bc32f87a9123a3c9c1d38f110e1a3a1cadc4451997e10f622782b50fea11449ad8cab26ea) (q (ReplayFast.packedGroup 6 0xc163598c3705c2143433488b90bca01bc5ee42bb85c21b62158c92d132a268c7d386510f661edc40b851512210a56281866927823b0c6ff847d169a005a146c7810cba2d7a124c431085e005c39786f51792151c36d83bd0f89009e013802b04b9084e39d87d483d30c4c94041b18ac219420c4c087113d05fe1d0896881eb55a40bf818901ea4b220c4c0f52ad21c342038c7f07ee2aec2918ad12a660c34730417faad202ac59b87ff0e1a06c43e58c7f03120c343bd855302fe3bac3c941b1aad234640ef817e831355a43ff818882ff55a40558b370ffe05fc551902711a105feab480ab166e1ffc125817f03131bfc3e5840707ee53c20bfc24b21461ffc63f80790f961b8459094df1c724fdc55d416388b61dac22f40f5aad202ac59b8d1910662c843148b2b15ee23c458a40e594a62c7a037d3af0529015e1148a6c802b0854423400f802a01bc007805701bb008c59a406f801e015c0118698803713b42fc400f80ae00d401f8213001e005406e801b027e01bc67b8e3d0636431c570406f801e015c3d88035007e005400d85730b321a2200dc599000e302a00ac01b0426015c0078fab006a00fc00a806f29be039406e813e81cb00cc2b98b07063638b43b8887110ea12fc49a890710ee21e45708a972d9e379c8c191bb1109037602b83b5001d01be00d8057001e3eac3fa8213006a166434587230fca073c398854700de1b8437c8be90dee03745f88dff12b62f8a06ec78b0ce219bc18080f5267901be34585470fea1c8c3f286d70db6507433882b1076a4d8200ac21300ae003c00d87f5006a00fc2b98b05163e2b8c7c28907165632a4469868b0e4630ac2fc87e5073e13ac0e78731002a1b8436b86db283a19743c5867105624d841de8d1c802b2c7c5718b5b1f09003e06e800f002a015c01a803f00de03942b9865f175e26544f0845915cd03960118b2080df005400780dd0426015c01a803f0ae62c7c59683130dc601bc85f40dd80360052037c02329bd006e00d8056801f00541098057006a00fc2b98ab913865d1c55b800f157a058c8798d3e801f15cc4f086e300de26544cb90bf1b5e07a47228f1b063e126c251800f11fa23ec276869e802b084c02b8035007e15cc3d880dd025e05fc3a4818901ca2ae44e19747156e278437190c7132a265c4c7869f19420054b8f85c70a6e4ca43f440e58ae603944ca898f1332242c65088d31dce30bc2cf8df5172a27242fc85fb180619548f28249036221cc8fd8069062e2d3a124d1d7172a11e410d40e593c22c7c4ed8e3d01c90626559834b14de2d220bfc21300ae00d401f857302fe2c0c5598a6f062621c44838f8515b905fe06e80070426015c01a803f02fe09240c4904d122a462409f8c3d0aad06262b987b1163e0c4c7c284a1120e242cab788d3132a19747b985f90e4630f427586d703124b2a124cae3006a00fc2b98ae1139608f41a08a96847b0dfc124417f95722adc7138aae81cb15cc0728c5d195a23547b1859d239e48a42fc846b1862129a072c573122a24ac072859f121626547d391cf2e390396495891501d25c741f2817e81bb015c01a803f0ae60a3415d8ab31c1a245446a85f90b3231742ce850f0b3e039406e8cad19e2270c1098ab92e8e2adc48189e1063a08f451f8341235e2a4a15dc057006a00fc14692b5120e32a415d82db8f4a2c0a15dc057006a00fc14692b5120e32a42b982132c6e197c5e2428d8426015c01a8599150e29e4189810284930c4c3b8865f198a085448188690f0e21c4ab784c3110e24544a18bab115a241c25193291c465dec461421380ae1fdc124828d042616642f787a684930b6c15d82130b320a3402b8035007e15cc359823d103e0c146e68248860b29f44f48a8485b70a3410980570b32302a15dccbf00ad0a3602b87f7051a1cf439f9000851b1fdc7a893690fa9006e3fb801a8427084c02b828d069a001a146c0570fee1d2410980570fca1f5c5cf87e71eee070c142c3a508c6117c15d933483fb07f47c6421380ae1fdc02b828526b6001c6f58c670066084a142cc9500ae073c00392890f3e152c2a38591006602049268ae482ff15cc3db8995131e266448588d31dce16742fc855b02fe300c23590b08437475c6618ec70ca1084e40e8ae4821f442458f40b3807e35b467f92b5244101a6059818b02d1015e10d803f00ae01b42b98069134626844d3890b195a235477387b30f6e17e42fd8511031a0abc1468f8513962b8c3a9865f119621ccb19831307d101a603685730fa61f3c6b184130e1a04fc03489071216234c4ca85f90bf61ecc1428a0080d301b46b1813f0f9e1c343e984130ae601a4109810f124626542fc85fb0f660a163db84eb02be1b841ec8ed0842733dc3878c9e821f01b47d289210ae61d240878ae1163e4f64692859d0fd6124c47a890509da17e434f88790de2266415787b6821f3e9449085731f0a272c571865f1a4a0a12034c30515c9015e036821b007e15cc34380570e9201a44c78c4505cd01a640086b30f66280437083410e4230dc3ba82db241609140fd86da80af043c343806d0ae6015c3e7892100d2084c64f890705cf3e9447c42138f6e1ecc157871513c248a455b8fa51fc61222034c06d132a26644858ee7193e300c4e5806915c1043e036857306620e6482c80570fa6) (ReplayFast.packedGroup 6 0x30c58981fb0c262c0460e8265162a19a4053864d09a2153c21f968c814f030c589803704ca00fc58a866903f6184c5808c1d163a1d2469183f7012e109c41c8557014e133c36086ac84cb030c58981fb0c262c0460e8b1d007e2c6401b8ab50d721c3458a866906260e0c3ca897d130e31147738d6315960fdc2008fe504ca025c0e182670aad09960618b130cd21d2401f864d28ca0bc4b468adf24f609947fd8d2a8d73184c58080c3162607ec60e803f16322c7401b96951569099e26786b1081a099cb18461383f6030c58985bf0c8e1fcc64780c3162607ec2df86470fe6322c0618b130b7e191c01f8b19006e2ad41c1879712fa2dc41898373045210b4324854b05974c0458a41fb81862c4c2c98b1d007e2c6401b8ab507061e5c4be8c4503f626440618b130b262c7401f8b19006e2ad41c19119159632cc16540a5a5c202922c9c7f326d6340c80945579fca18cc1e883cf02ee0a446aa44018cd2104c2c88fed122d030e20080c3006e2ad458b8b1115e200fc58c89d709a62b7a165c7630ffe0fdc7098a71201233bc735886081870b2c58d80c307ee402458a45078ffe0fdc21489cd0fca3ddc889875d20090e3e1fb87f30852353c3f28b9b1eed0ade65983f70a7a1fcc2148a710f8a3d04315862d056e1f1a061c2cb16361a1c01b838f01862bc21c7c03f16321e4c5888adf094200fc58c865f159600dc55a89d712fe33c45f7820f071e20944258d5a871f197c4bf8cf117de08544c28d6b10a63174250850700960e3cb128dad1475141e32f897f19e22fbc10782171b3626146b58c5d094213a428a89ac89a7128432f87930d9225fc10b820f104d12f63f98fb91f2624ca200c2cb16361a1c01b80c381862c52165c037156a164c01b8ab513ae0b2c58e848712fe26144be8cad177631147f18d2516224a641f4cfa509610b2e1658b1708521fe47b28b14874f0f943758cae85970b2c01f8b1907361e544c38ee71d26141a165c3a7049600fc58c8037156a0e6c3ca897d16e226145dd8f1b12fe32b462983e9239e3f8c16543e98ac247a2165c39b13ae280c16482cb1d750e9e1d58a9d006e2ad44038b10865704344a5421d855e23147a983e8806f087458d8c83006e0caa193c3f1064a0d8c1af8395044500de1938b13043a2c6c01f8b1907361e5c4be8b71162a275c61e87230ff200f456587e516020c6c20980370ee214bc5074327962a0c9c58b8721065647bc3fc8c5128963552195c21d16360cc42ab8b1c864f087466041fb962e00fc0fd8b18843b00fc58c8b1501262c5c0fdc793130e3b9c875403d8ff200f47c887d4807b1fe49b6803c8127101c804408d962a1afc29e803f16322c6c1cd879716362c444be8b7112fe0e6c01f8b190126104c0468b130ce2197c0fd8acb23122ad41938a6116020c6c50a8375153a40dc10e879a83f71afc21480939622024c58d81fb06561fb43918cbd162d024e29e809312fa311458e808d162632cc58b911b15961c147f286770ede100400e4201a42212c20fdc1fb03373f9433b81c9033600720fdc1fb0e1a02345898acb04022c5c147821316020e9c29e8b1a874f00fc58c89d707361e5c4bf898512fa32b45dd8ca90c262172147c54f0ede1932100cacb0e1a19c40108bbf0e462c7432387cf0b0a26846598b1b2312568c55a41fb8ce2008425e820103f6298432341fb8e0a2b2c18d853d15960234589803f16322c6c1cd879712fe462455a864b0ade427c588408d8ce2008435f8733011a3fbc25e81fb051e4c04b4687d509a5023620986bf007e2c6404686b9096a1be458d839b074d1be629e86be8d731afc01f8b19260208a411f8a9d070e1e744be8b7121161ae4565408d8e6619c45cc808d0402395c4a746bf807e2c6458e832b08261afc58d839b19a91afe1958413007e2c6458e8cd5007e1afc58c432b963a00fc58c86f916360cac35fc389070e0e0c5418a9d156a101c10e810886572c7437c8b1b007e0cac35f8aca86570cac14993408df300fc58c839b0f2e1be44bf8acb195a38747f246f9873600fc35fd11916311ae639984290e091a663828b148d2f1fc4655468b8fa24832344c03f19aa2c62304c2eb039e171e2a780168b4f0c4c99045959a723f94588803f0eea1dec177830d153a1afc10a82550cd208a436b809f07a218cc24286b08b272b2c12bd18912fe121a04fc2910516027c00b84f525fe095a243c39b090d164621289b488bb0c341ca845c8b131bb43554557807e2c641cd879719c6275c158453781f22e1c1a6439b807e2c641cd838715390e6e588803f07362bc458c879312fe32b462e8cf10a6e0df43db83d91f3616742d280d920ce426a1cdc03f0a6e0df458c8389150656f407f8b1115961e4c4bf897d195a31147918b170f661b8401987b707b255441cd973b0f161e347ec8f59274e16ec27c8cf51ac6068c6a28b1c859b158c37192631baa0b3417a45499a4a12c229bc03f16320e0c55a4511937208ea283c03f1b462c62276c19313a912ee408886e894f199c4064487807e1e5c58c4459966600d45894445962200d4594443d801e00921dec995131e392462287d327390e9e2b783ad0f2e25f465485c2873f1c843bc434d81f22e3a190c117136e18cc0be83d725ae0a4400b431f99c624e405c431d9fb22f7a14acb770529)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x411c6f686690daa0f2c1e881a90d3204ac2da85b7277a14846c38b5d09ae40a41fa86470aa20744121412ba1de179401280cb0e0a03341e480371bda19a482381a90d320f2c1e883d90cba03e409580d71dee40a403683d701da2acc6f78b0516061d241a0844a81db04540768a7887af1794217412b8bca032c38280cd079237b4334904703521a641e583d107b21974085812b039a12a20d4c0cb07960f441ec87051bda19a432e80f9208e03341e4828b03523d0403c83d707f6035c37f810b1cde12a63f6842f80da009401b80cb16ce10bc3a483410952270c5598a752006286a254c313086a2c14581844b86162a6a21ac5792d3e1712217cc0f1d420c4c47543fb819a0a441eb824301961c141e4828b07960f440d480790a4e37b433480f9208e3bdc6c380f30b5e40a41fa81d1018a191a1fac44b08a61eaa1ebc0cb0e0a03341e4828b1e8200941e583d1035201e41ec8ded0daa19a407c9047012e0f5c06c8ef71b0e03cc2d7902907ea2f9c35c8ea114b20c4c25443f58a961be21ebc0f90e5e035a1e5c0cd01961c146f686690daa03e482383c905220a2c0b880c702ee01e400b86ff07ae148c1e543d781961c146f6866901f2411c06380cd051605c403c86ff052205dc00b86d5079216ec29083cb89ae1544814864687930a441458117287e502c00b854725ae2e0c1e68d94819b032c38280cd04be1e2c85a863284bf411c0be83d6819b032c38280cd04be0efe82380c707ad097e12f80cd01961c1407c878b064a18cc36f847f0b6a17ac86291ad1695097e0658fe9077e097c5b5863484bf509469c40cd819a097c1dfc52b0a3a1b6a12fc0cb019a3fa412f40cd81961c1407c80cc84bf032c38280f900f2097c04493ed1d5228d431a85ba84bf032c03c870501f21e2c9238635019b3a642dd40cb81960f241fa8ded0cd21974823817d006e03e40b880cd018e0f2c1df841321de1644214877307f610bc21a834117d23a6412f86db123e16ea21ac06d1d42155c607442f9f061bfc31a43fba1de01b401b84130e1a18243928be7181e3a843ec857923c10fd606583c9208e0f2c81686710b0e295403a89c521de0fd41fd8b8a87eb40b4214858700da032c046856f02be3a3c275860111aa26846df40cb819640b414983f51dc216421fac0cb0d4a0a4c33886e1171a009421483f500da2e24213c70d1d450dbe218842f048503de3f78012819703e406586ad006e104c8778591084e10a4012806d06de022407b865d0cd20f6421d9425086a464c27a8c9b0256191c94986be86df10a403690ef004a1644823866f09fe0f1c36f86dd0e1a21aa07bc4290d5a43bc213859101f2032c319808907aa1974334828b0d961b5436880f701ae1cbc398836f02551cc62f584ad1ff91cbe07c86ff025617ac72586988dff179470440f7806e104c07b8d8701e601e435f85410a961bfc2d786f88dff14b42d886f99ae2191a35fcbe70d723a8452c8f55181d1ae62b38da881970c9482383f10ee61a940658ef68d5b161c81685870b2252dc28086212816187ca12828b0c120f543c597428d3303e42f58bbc8d13154400b4679a7a21eca321c8a51c25184e45780788b9735b457c45958cde1b2c0b883d4816702cc7e6458b8b6a3bb42dd45578626432a285c13f15a9121e0368b44887f429c33d439b842a38e40ad8343032628aa17bc6ab11fd0bc64d98712859b19c446d42cba7fa1eca12bc7810cf235ca046c08d01f107ee00987bd03f509263e481fb9a720a2c7a040c38e461fc412487e480b30c644064037806e2c5201fc91b0f9d00de12b80c3162607ec01b8ab500b22c6c01f8b1907361e5c4bf9189159609546568fe3163a261c773897d16e231144eb89390f661edc8a582af0d56169c3f5425780b22c6c01f8b1907361e5c4bf8cad24322c4212ac4291fdd07ee12b81cf012e00fc02c8b1b0736030c5898037156a2c644eb8b11090e25fc4c2897d195a46246428c4515960b3410a8b150cd207ec58e864724320b4c94c8fe30f9e0b2c3a9870d0e2a227c17b8255262e08a41ec94770aad07ee5888059163600fc243897f006e2ad41668b15042a092c8c48acb12fa32a412b809501862c4c58c864517fe1ccc5808b1703f652b425a9230859b00dc55a8059163600fc243897f23122b2c58880c316262c6454e82cd163a2ffc7918b16859b00dc55a80591636121c4bf9189159625f46228b1104ae073c04b80c316261f3432387cf05961c3438a8b15162e0c3435a8519081a50942ab425784ae2c74326852f16220b2e01f805916360e6c58c8037156a275c243868900b625fc4be82d7195a311494c92191fc61aac132cfa50fd5095e02c8b1b006e2ad412b80c3162609943ea873f0856190c02c8acb17fe1f942e58b150cd20a4489e80891a822e2c00f851f1e91099601f805916360e6c0618b13163200dc55a89d70c8e1fec7bb86490f2e152c2a3897f130a32b48c48f1b15962ffc58b8b1103f64a64371824b0f762c543348a0d15be142c2c582cc83f7030c58984290d320914165405981862c4c0fd86131602307402c809920ad016602c8b14814f0c3435a894480b3029c58b87ff01862c4c0fd86131602307401f8b19006e2ad433487210dea425c02c920b0a8e1e4c54e92131aaa26141c68acb084e32141fb8594814f) (ReplayFast.packedGroup 6 0x32b44f088f8818f1f4c4d189a1194232b490c8a1281670044012800f011a0354308832507e240bc3b996d51e320f3c22a96cd0332007c52a80f0802340c404687fd172218bc055832f171a1bf45b581a3033a1844008864307aa1b1c814861100da104c18783a50fa6268c4d3890b1dce02ca008cb6b0ffa2e440ce8b8d01561e3406386c707a60bac098801101ee025c2a7854d019503de3628633011a03dc3a24011811a031c5b587fd172206745c686c707a604c417584130622068c31786fd00221cd42c840118c223f1c036870d065e02ac3c88745061e0e94297917d0fb20df45379747134649a44a4801082631ce41b740c796d61ff45c8808d0c5e031c5c680cd0c661f041e3859109fe1b7a095c2e11f1a0f4a08bc78d0c9a032a07bc4cf057e3932066c78b0b29032e2ed85e30bd235e2063c08d0c2240b4777832f0261023687780cb018e03e433b85871fca057c1ec819b011a15bc066802518ce01b408b80f71b79045e3708ff31b7d03de036870d09d6051c30040c7819a1c34065902d026603dc319808902e205f40bb86d10baa0f3c06383d900da045c3158ea50049045ea118634818f40b409980f7018e16ec2568077064e40b407b86990266031c0448789025605f406681770baa00dc3348bbf0e1a43bc036802501da303a07bc1330196411c33783cd022e1b7423f80f71fd246a207bc133208e0f3433781170dba11fc27c84eb205a078c192815f0b1600dc066870d0c6a03dc03685fd028f4e3c3e74117819604cc82383cd022e3fa45b5852b0dc2033438680250c6a3a8c7924117a08e0c9409981170b7616d40cc8eec822f1b84099904707860c94816812b019a032c255814716d601e415e81170b6e431471487a1037a069400f4117a08e04cc1e1902d0256033438680cb0bd63f4c0a4816d022e06967bb89fa82db009400f81c90f661f9c4c78cb900d905263d1845a828f0334099807302da2efc877870a826703340658213208e0c9409986c707a64e1c0a384ab1e91051e2dd85b5034a3bb2099c0cb019a084c823902d026606a40a385b90b7605242f581da8293052400941478956051c03c41db83c604ac3378bb5208e033438680cb0b5a18d427c96191702153426c873300da097c0ed41a9a05a032c066821303c604cc8238325218a17ac0d4824305160a44369807909562e04017854d1c52437c3af869b0e89090e33783d30dba2fac23f85b483c70f245be41a980260bfc0a4c7bf1fce3d02099c0cb019a084c337902d025604cc0d281a701fa067c1e983210f922ed414886d3035216c40a481db8e1a01b432381d1177e090c39a87cf0146303c2cb8d748353032c0668213208e04ac5c0854d09b2005c39981da8267032c0668213026611fc3698fe90b7504ce06580cd0426411c337812b0dba0f0409981a91ab2175439c84d91c9a16b40f141a98256032c06682130cde04cc2f58bb5205a1b741e4904707825864386806d0c8e06a40d5825f83a63402076c0ed121106a62d681a3170207442a68242826740b406580cd042619bc36e83c92c3201cc095870d0b6e3d040d18133029201b432381d1177e090c39a87cf181e15746ba41499ab2175439187dd1e5504ce337812b019a2f3c0948097039a319c1d287ab0f5a05743af80530d6e2992095c0cd01961614816812b026605240b88212829316142f28f3b00ea19bc23f847d17f258642ef85db059e163c091854f0c9904ce0958585205a0334065813300f21bfc0a481a9042718cc73c808883531614816812b026601e437f81490bca0334823866f095613e41928b81099658649d890c5099e005c0918be70426070c14791bd00a659ca0a4c0c7208e19bc27c8f68826704ac2c2902d0bca032c14581330b6a3e0c1df81478f1618cc23f95c68267032c2c285e5025604cc1ff828b00ee051c956863316fa18d20a3c0cb0b0a1794095813307fe0a2c03b902d0786097c31a413385160f3c1e9878b0c66571c5be848506d904ae2c285e5019a032c36183cb0d8e5104789808907a604ac03c8b6b057a04cc0a385b9235a2ec43038be702925a0a0a3c5e50b0a11f42ed8607176104ce2f285850b6a3e0c23e91ad0bbe051cb41412b80e63fa41b840cd81961c1407c80cd05160f24095878b0c660f0409985e503510f2e29584da83b7191c0e84133819a04ac1e683c10c660c943c580cb0e0a0f2401b8291051603e48779029004a191c0d485eb176a04cc06c85b1218a01d40cf81d1002e13fc36b8b810dc212d42668a0d06820f2c5598b0516062a6c5378804826704ac3c580cb0e0a03e4066828b079218cc1e081a90bd62ed48148647079a0a440ed85bb02661b5c27c84ff00f23644121413381961c1407c81db0b7604ac3c580cd05160f2431983c1064a06a42f58bb52052191c8778025079a00dc14886e10d9a14ac5c080790346074400b84cd2f0e0d041e58ab3160a2c0c5408a9b0466085409943cb8af24f7461541db81961c1407c80cd05160f24095878b0c660f040d490290c8e43bc01283cd052212ac2d68a3508fe11f45aa8079100206ac0ed80170aa21db43b39216835343bc1e584ab146a2d540d48079100216dc0d187a70ed21e821e5c5b51ffa14ac28e86d6835343bc2558a3516aa01e4400934d0ed21e9a095c0cb0e0a03341e4829101f2)) (q (ReplayFast.packedGroup 6 0x21d4ab7891518ee1284b37859f163e2adc94480e70205052609c8037001e00943fe80ab0b3215cc00886bd0f4e1abc87985ef0336008c55d94df066d04e601b806d021e02fc0078025015615cc008813f1f0a31744958c03165a341409c8abc821f003c05f810f14b502fe008813f02d62b6c0078025015606045738bdb02a601b405f8aaf03c62b8c38781492c71078e008813f017e05ac56d800f004a054c30a9212817f05ac56d800f004a060405587fd086e101c05f8ae30d6e06f66368530817f05ac56d800f004a101c1cc80ab15ce054c0368181006e2f6c38787cf134626844d289a71216235478d8ee70b3a59d42fc855b017e1a0c28788f318b1054e0de815314fa05ac56d800f004a1ff456e85ef1b9a309c557415382d62b6c00780250ffa00449448153085a1e7c0f18593118e2b920f1c16b15b6003c01287fd2512054c216879f0a5e060456e8011027e0c6c5ed803701562b9c5718ae10ee2197c21a890310ea55bc08d894310f2128c646864f0bf1054e0b58adb001e009494483a50d5e004409f831b03022f6c3fe80ab1be21f9c2a78f771cde0774231828504de1adc0a98ae315c2036432f8d1483770044012800f0a6905ae0b58add037606f60118ae4837705ac56e85e500da06f43a386931aea05ac56e806d037a049e1cc8ca50bca161435b81bb024d06f6008813f155e06f43fe916d004906f6008813f155e05ac56e8c9b074639820ddc011027e00bc0a0921282d7004409f816b005e091c86f806d004a200420c87d31342462455781411ae905ae0b58011027e0c6c3c88a9714fa04541c281bb006e15e44e48c5b123a121c78887f717520ddc209823315c64b3c57241bb802206f409f416b802204fc18d834114fa2b9c4e5811503762abc0f18037006a0604036802508321f4c52289a3134239246508cad118247f42e2857d0af62174913885f11be282c11b81ed098e0ee4042816a83c7004409f89c9122a328465689a305660d045738cbf15c2278401281dba1de144a0ddc115002204fc1c081bb1a3e00dc0dec0351df601b20ddc3810b7e004409f8791122a24748c48f11004a401c6c590ef0c2a104c6da8486835f023458241a9806a00da0cdc103150d05de1aa8ed88293197c57041478bb60a5c2ef41118a06161c8db829481db00447b3408d811a03b40118a9b0a7e03b40118add161243bc08840ed811a2c1c2f28f3307462a8a046c0ed0466092c008813f006a00dc87787f7005e008c5408add070a012404681170e921c8ca2587e52172104c297881b116a32145dd825b04b20a9453789bd242a1a3a08bcb090223300c4958cad069503b60768025160e02ac12587ef0d7a44aa076cb0701da00bc54440ed8bca08cc008813f025e0e14ad58abb018a46247cb88b105f9023618d81d50222105c0b283771c9206ea008c011011a2c1c07680111546045c0088b2b03360094007801115ee051c400801121be2a240a4801122a22b920a3c1770022045c0a3806d2bea59b44d3419b81da05241898117011a004405582870ffa06bc3e08081006e01b420987d91346269c4858e4919423b9c5838579200e2a248be90df15ee3dcc10d40ed81da18bc06a9663087903b60a48331011a00440cd85eb03520d040a3806d015a03b20d4c19b0bd60e8c3fe966312ba40c20cdc19b004a06961d18c6e8337045c00887b107460d047999050829305240088abb10020d040558025022e004419283b5205e0fc41cc8f3500da081c3b994df00665b54590867f126a3334209845f07a606f40a64149802205241978aba8293051c0a4419983ea2f1a0b6c69d057105360a68706828f023408b80110fee10a47c7408d811a051c4008147022e436c2284147822e00440a3828707ee1ff41ab8530828f051c08b83ab004a003c0b68af9067e2bd454c8af3076a201c558417780222cd20b6c149022e1fdc1ab41498022020401280330265051e1a0808d1f76009400880330bca02041d18f3302673a8c0364117822e1b8400880332062009208bc11717fe01b408b80ab004a1ecc4cc8ee7131e31143a486871d463e944908131a2961a2a08bc131035e0044040811700d904c60128011010219e208bcce10f9d03de53b8d1f153503b60088025010200dc0768b0681971f3c4d080c7995a2802059c5e50b0a1bfc5f285b8811b023400780250156184400887fd07ee14c2046caf700230234308803707560044012800f139e035454c80c729822bcc059865f15624d0c189837f100e2be461e806d06160f9c1f2824f19e232b442985d9120630cc90c85810cf60194448881511ba210c00484a505022da449040c7811a0044012800f15ea032c0368af301ee031c1668dbf0dc23542063c08d002200940078af5018e032e3999028818f02340088025001e2bd457980d50196025412281170c223f1c54c80b315620dfc1899343006e01b441183e507ce031a08bc669011a0044012800f0046394c036808928ee03de38687211d461b8c57c40cb8cd20044012800f011a035430880f70046394c3c78089099e045c065809909e503de0088025001e023456d866901aa184401b8fc701ee0a4489e8d410dc213ac34f40f78cd2003c00b82450e6a4d1435886b30a8a2be478592ea818f2bbc4e78adb11d6198c33080c7083e1084471892b1252) (q (ReplayFast.packedGroup 6 0x39605f84bf00220b7a06ec02f001e076c00340aba37202fa007c02f000e02fc008813f10021d1c6fd800f006a01b420c80dd015603b407291b9153503b606e80ab001e00d400380bf00da004409f8419005e27443a391b91501039606e8233015602fc0078035005e001c008874700da04fc20c9059070a294c5378ee281bb003c01a800700da00bc82c89d1100237ec3a38011027e2a1c5508b05070a1122055c00f006a001c05f806d002204fc20c802f13a220046fd874701562a6c53b84bf022a2912055c781001e00d400380bf00da004409f8419005e27443a380ab150212fc72387d281571e14007803500da004409f8023883207fc62a400f805e3cd400380ab004a1d1c82c88011bf60cc405f8011027e00dc007806d00461e042bc89d3160a2c0c8bd81211535008e003802f0e8e4164007806d13a220046fd8011027e008c5438aa118b62c12011c007005e1d1c82c800f00da004409f802314de58ca011c00f006e02fc8268ca113460374036400f806e00bc82c8007017e27444008dfb004615e40078a8501ca2a7a011c007005e1d1c82c81ae801f004409f8007005e27443a388011bf60c6c82c800f2c6e2a1c5508b05122a24741c2811518423c441ba87231d0d003e00380bf005e4164008813f11ca0232003c02f017e008c00380ab100237ec82c80251cee044c0078fc715e62bbc57a94c10249001e011802f073202fc0038181086e101cac080371f8e03b408186b701ee262432f8cf681ef00bc003843702061adc07b80ed021e01b2081c02f000e101c3fe8181037903b607b80ed00d903de0178007080e10dc3fe818100460e6425b8e1303be05b471b40078046001c05f8025001e4bb45794023805e03dc00780250d2617bc055810300460bb2081c02f01ee003c01286930bde060401b87fd015601b40818b230276043a081c02f01ee003c0128181006e15cc05f86930bde101c3fe80ab0732262432f8103027633da081c181015600bc5968b350c2a31b207bc0bf005e0cc4008813f139e29fc08180ab100237ec82c802514e62bcc54c8af501ee01b4090cbf505621a847229373235e08c48f38011027e489c4ff86ab0fa61fac4d38ee7278903de07b802e820700bc3c880ed090e03dead5819b0bdd03b60088fcd125231141d840dd80220482051cc03125a242c7c28469156d00be01780a301ba1854076402f81ba01b40178011027e0094007916d1561037606e802f014632fc07b8025001e2ac454c837f037503de05187f7006a0374017814901ee0e94081853115ee0f6472c41038146164c0a48cbf0fee00d401786690e664b3ca2581fd2d1a1e7a07bc0a30b264dac0a48cbf0fee00d406e802f1e6617bc07b842d03fa1e7c2a593010146164c3fb814901ba32fc9b5802f017e3ccc2f780f7085a1e7c2a58609006a07f47e3801121e656448208af681ef1fdc6f8816b03ba3dda06ec0a31e8a0e9401780ab004a003c5588af3002204fc1ef831500a229fc0f9934315320e2c411408b849a0d6a017c1030146004409f802f13361adc65f83410c2a01b48798025083203741de87d30cba19a4a9289a11206022c1ef8a74805f004409f802f1f0200da017c0a3005e0c1455d85f7005e02ac01280a3060a00cc7a2837d100217440818011027e462423a8915132a229c5fb82db042a03da017c02f029e0044003915e82d71134231402f817e040c017818121de091c01b8b071c7e2a22017c02f017e4bb4012402f8206004409f8ab7164243bc012918909ce245401a802f05b5040e0518011027e040c0128fbb2426052660e85928207028c2f288b90022040c01780231e6602cc019808121e60df406c80bf00224934aad41038146004409f82a9242503760518011027e358c4d189a11c9232848c48ab314f2363483d40a3814603741a0803501d903760518011006a01b40c08025027e3a848c489a12c29028e06e80a31562040c0b581490337008c57b414981ba028c5588149004905ae0818af5017e02ac57c8af70046054e884806c8293004409f9189125601b47e683411cc1040e008813f062a2bd405f8fc715de366448a80c594e6240a051c037017e00443c880a3090e040c05590ef0102537c87980c50f720232062c7910146121c08190ef29be03140178037002204fc5828a870af24bda081c7910146121c06281af018a00dc01287910146121c01780bf002204fc2bc8c2b122a32846569189125a13546018a6b05120d0454940a3818a02fc008813f0832028c012916d15662ae453a91b88147004409f8419018a00dc05f80ab21de091c7ca80810146240458340c5820601b42f28011027e0314123802522da4a748ed40c58bca03145ae8f971852149cbb584ac827300948778b2a820716fc011808d1655037600780250156166401b80bf0272040c59685cb120e32a482680dd1611040e05f856302720524081802302a62acc55b8e271571054e2cc800f004a06942f7812f0ffa00dc008813f062a054c5378c1102d602fc2b98011027e24546508c5d11aa24b42ce8f85172a5dec937865309262c7c0b281d90cce12ea0b5ca6f017e00dc2b98599002204fcb3791f5225e4ca47c286630232241c62e881111a624ac43791bb2245054e05f80370b3215cc7b74103827202fc01b85990ae60044a6f90f31206) (ReplayFast.packedGroup 6 0x3e7a17cc429248a2ab487981a90fe625f4654897f11aa044c4e187cd156e2aec7c38fb9156641bc2fd85f91cba3f04438816708f108b611682f8813b0c4c04e40a38b32028a001c31700050ef63c285f885df133c177406b859a01aa1ddc78b13f90ea63f983a8877300f428342a98fe60aa21dac5f70c690ebe2fb864c874b17dc318401d8bee007200fc5f7003d0e8e2fb8504830717dc0c143a18bee191a01bc61d006d0e6630c80368717580401b417d82fa00da1bfc621006d0dd6312803686df18a401b436d8c1a00da0bac175006d05ee0bd803686b7188c01b435789ee00da1aac627006d0d3631e80368683140401b43378c7200da197c503006d0c8e27d80368643262c01b430b8b1a00da182c587006d033e3358021099e25ca026c579019d009e013804c814715cc05141458e925b12006c00d028900265b181388007000c00442ff92de3192041c083027102ce059813885fb0e0c2d342678cd6099a117c41f045d0bbe3378c7081370e1c04d42eba6c61d6216fc7bd12b90b761d5961485b7159408b42d589c204e20fcc1f902710b3e03b8c4c83c300a40f042c5805a287a15cc07714410ad62c28442856719aca3b42a9880e0b72152d3870bad0a5e3f983ba852b1e2c7ac42938cd2245a147c51b09050a361ca8cf4851319a483a42878cd2350204fc293013d076e01a81da850b5ae40994283ab9203da13acfd5022d09beb57850a84db5554243425384a6050212fcc4b0281096e846814e84b3185c01b424f8c3600da126c61f006d091e64480d6800f001c22b4243800e2dfa118c0070645084e00385328423001c2de41ff800e31820fec007058907d6003852883e7001c5b64047800e011a0f6c00709dd078e00391ec83b7001c72f41d9800e2e5a0dec007127506ee003863e835f001c20841a5800e44b20cdc0070c1d061600395a88303001caac416d800e37da0b5c0071b01054e00385ec829f001c5534141800e27aa09fc007167904ee00388028273001c5a14133800e2ba2093c0070be504960038b0a8243001c2fa4117800e2bea089c007157d04460038a8c821f001c5974103800e1aea07bc007164903b600386c081cb09d41d08050810758bc04140bb92fe02ec764408d8982023410840dd81f2023c1a695270b71030e11b8feb1f3214ec38f406f80de1a9a056c1690bf9020e5868e711f8100d600380ad01062c940558b2f0cbe00d401b803d161615e461e8529120624546cc8ae8817f13ac43a88790bf102b639180c30fe21bd476d8ddd081231fc3f2851d26ed020e61e80ab007a00d401b8083138e2b5c5648acf159a15e432f879312fe338c9798cad1d923e9c18987b70dda2442041c0ab007a00d401b87cd0e9202b43c285790b0215fc4e98b0d160a2c0c3c9897f130a25f46568bbb16e21ecc91387b70dda0abc04140b3966224c459340ad81561c8c01a80370f2625fc46a85fb02be02b45988b270cbe0ad2056c8d50bf632b414687b7075e240a055c03d0ff21c8c7598c5128961922046c2d50e3d020e33d86ab109a255c40a82371fd6343c29d871f1356020c7de837b07120472040c65f0af24b1c25f8903030901ee073944280db18cc03d406b8db2027c36b402f800e35fa012c00716862c3473885c28023001c59b400f87f20a0c78c40078f2200bc003800f00d600940088487197e1012008c081001e004409f84190fa6269c77389a3194201b401b80bf1a3e300c6824081801e004409f84190fa6269c773808d147a02fa012c025017e003c04080ab2a1e207459a40ab805e001c4478bfa804b003c04087fd0fee0094a87813280db003c0178007006a01b4008806b028201440468399027e02b46828b09016602aca0581151df60e1455286b71aed02ce056800f166902b605f8563002200d403690d3027d02ae0038587005e004403581410cd21e3cae281111fb101ae003806b027201ac58f800f165a4bb405f408d80d6003c0468b2d005e001c2f295ab00da02fc0088c031c2224a2046c02f024e001a035c00f0d0e01ac12586bd005e1d34343806d001e004404689a32c29023605f80ab011a32845c940ab805e001c1cc8ca50e9a01b405f800f22122c22046c00f005e001c1cc80bf1a0a023403680ab22ae45ec3d640ab801e01ac12586870d7901ae343802f000e0e64008813f00d6023403680ab22f6309c34987ad01da16a405680ff16e61bfc029826d288a0422056c00f14b102ae035808d00da003c6829157017d023605f800f1a0a00bc0038035006e56ac689917a80d7001c0178399011a01ac0558035006e1fdc2bc8c9b153502ae05f806b001e054c552406b811a1e143c0856f025e1a1c05f80ab00da01ac07280dd004a02b401b85810afe4424007802f017e2fd419889e70562392400789e7002204fc20c81d703aa168c5d1813706f502b60178007001e01b43438011015a02cc5ae96151dee3014a058df3134501ae34380ab00da02fc008813f097e01aa06ec06d001e039460740ab801e00bc0038399017e00d401b87f701ba15e464d8116811b1a1c00380ab011a01b400780bf002204fc88484e5164503b60078c0e81cb003c0178007073202fc008813f21de1ff445b8c9b05de2c2420c856328d902ae008813f01ca01b420c80aa81cb00d401b80e50cbe003c05f8d131645)))) (q (q (ReplayFast.packedGroup 6 0x5ab40ee850b0b22116c1ec81d887db19b479043d589a20fb21d9c7ff0872560c21987cb1ade51ca1d4c573183d0cee1438ed706d90a1e3c5866f02fa0f5213ec34906464e9c01b825903920a1a0ffc1ff04da0a14231800504fa20f4167c50b027e358c4d3828f9dce10ba13ec463050a09f408b813f0266158c0ff826d07020d6c008888d024a194449689291942311401d427d83fe09b4142813f0752118c0998469051e001c1428133022611a41b7835500f2166418980050cd20d241b6850b08320b3c13e83b303760cea1d9c285000a04cc234835506de01e4334834906da142c23a8b648677268c4d0890b1182169419d83b2859f0a1409985990ac6044c189800504860b3c9f682070e1a0a0c0dd8b651f46268c4d086a1121619d484d85a486db0a2cae3859106da3d2223ac285026611a41aa836f00f219a438691c91ac6142a234c573180624b4495892912162354622859d0bf21f3c1ff849d092614e484a428f8752118c00280070b3220f41a4856b0f9231fc191852d051e12ba1d4c1ff04da0a14099813f2212043a0ffc463050a07fc1d4810e83ff1fcc14281ff000d0ea60d4828508c600141d48275026615cc08983132bca03da231c28508c603da232cfeb0d1e1a3411c8a2288c70a1409c813f0dc6112a22bd13d0cd20b3436b8341065e0c8c2c88017284a01b222ac633274510d638b8c9287ff376c7d28c930f9d0fb62a088e0850b0e0c1728ac3050a2b041c0812f07d70c7c3c943498cd21cd41ff433d867a1b5a142c28507060b94561879312fa31141a48d3b1ac62b0c3d883eb1192376c7d28ccf0efd0fae1f5805f07d90d261218383050a0f641be8348882f1f444aa87db0f660abc10e86f1244e20bc9fe44098dae3aa419ec32300f10a161c182e515860cf420b82850812459a142c285086a397469d44358486001420b870d18322f2c00344099966102219ec33d0f25105e1c182e51d362b0a19ec33d04ea34ec121838305ca2b0c4be8c451bb626146b58381025e092c6678fa50fd220a4025828318860a12132cc4510da099219ec24307060df419e83490813325c5604349861a0b9456187ff08ca074c4c081d715590cf61c182e51586325c56083f722d22ab211dc7cf124e1942002c23b04860e0c1c0800502fe3b545604329883e1084418423b87020014045837d04860e04002830d02fe04e4370826d081201d40ef84171aa5041e08380430bb905fe1868d190ffe05fa045c0350021001604585bf000a09b421a8133027e04bc14186e10486092c11d87810652158c003888d04ea06ec2ba92a50cfa1c3c38a893d11de3c5427484c90096237c4124329886a0ca4099423b886a04cc1948435026604fc121800504da022c2b1812f0dc2092c227823b11d225944d08dd71f4a1c5410187db111a20940dd9706847710d4045813302260a0c3708011111a09d40dd823a865304fc2b186e11d2a04e2143c0171ebe0a1a11dccf118ba0cf48a140df82360464023408b886a0014136824304960a0c089812502660c4c09f81410dc2113c22880df08423e9408d89a3134a1a844538e4919423c6c1bd89b908aa1c3c11d888110fe0ca444c875705ea022c153867f0692460c41d4455886a04fc37083290e9d11462ac87151d6e333a227c6e10e2e34c46ed40df886a0014136824304960a0c089812501be0c4c09f8141025e1b843ed87eb108a2264194844d089e15c42bd857d1012083c33f8935127e33c462288ad12ca1d5c11682a700be53d41a4444f90d221cc5d58f1b134619fc3ab82170459113609787eb024a05043c0801110762dac08c8187105e0ce60928b750cb10ca621a81330ac604fa06fc133062604fc0a086e1027211346228ca91f4a333c6ed87eb01be0ce410787b5132a0ca4439857b0afa011a194c781126e20ea06fc13f199e1f6c44c87eb027204cc0a086e101be0ca434283e507ce33c411686ab12ca157c3ab40df827204cc09f812f0dc2127c24a80df00be4a6441789990ac63ba206fc7db028219ec1f387b5132a1a84453867f0692198c0a087db008e037c33d444d926a263c4b192990f6a0ce41f38685093e1aac5a98dd511361c5c17a4005886a1b84002844b827204cc975813e800b10d400880050425110e0a4810f097a004221ec1df06de03ba21bc5731b261e4a077c1750d4a06ac19080ef065e00da21ac9ed1a7510be601813288170494994844e82ff102c0bf44178826106422d94250a1506260c4822c882300d4003431f92fa311418f440997d2001a202c32304b102a609181dd2e7a02a41a681d087ff0d0436b43fb82ea00da1c6c5790f9e24849ef93951a8e310212dc331071a096a1c0c47b02260e040884021804219ac2678e53091d0fe620c850a81cb0c340728c2487eb0dbc1aa807887af007c00e80f0879f3c642468198801f0c2c69483252b8a1e3c1b783550cd601e40be82b9001e03c46fe81f3079b0d3419b801687931f143e1835518fd0f1e3ff8f7087870964aef80368747239c38942bb8dc20aea122c2e1048a1b6436f80210df6151c1d143c18ae62d7a1dfc66f091d0b96089879305f22af41728ab685f300d455d42e592fe0b9465689e115810b961df87f306220be4879934107ee0f443f287e705ca07242e343bf92fe0be455d87f303523e1c9678ab12e8e) (ReplayFast.packedGroup 6 0x1e4c4be80a305b203240b740d386160cbc177848e8193051405182d90192094c3c9897d188a0b7427e8acd15a62ab456384d3158903260a280a306160b643c9897d188a26146b581210cd21e3c0a384b504ed00ae37e830b01a60324015803703560f3436686c5088e3d6a16cc2d904230fdc10895a709760c8216cc3f706de0d545b5807905160c1cb80833a84230fdc3e495a707f60cbc1a086cd0c6616449a040a38f2625f462280a3036303542e987d281471e4c4bf8c5d03624ad454580a314f906c655e80a3155d067e0028796828b0514096866905b200143cb897d188a0dc42c2878f0622067cb0980050f2e261c773897d188a001472a8ddb1f4a1fac3ed8253000a44645668aad14f62b140d8930f0ac61aac5158c3b042e0a9c5c2419f828a0b64002879712fa31147c383f7033e1ef4254419f828a04b433482d906e2161404483f70f1e0c440028797130e3b9c4be8b71188a25fc6788253107a569c37083a11caa19a42c280890622376c2008fa50fd6016c38682b304ce08a40e9819f06ee084424884810796043472e8a7c890334ac57043cb907619f21d0c0050d0e2af4545919908020bf402d868b0e1a33ac0e9826686e300143cb897d19523114093812906e20d6c14f4371800a446423f429f860a16d425185b683a344645694129824e04b433483f7053e1f3c3e983a10e1a104c38291c903f6092407c83710b6a16dcad383cb26b20f4c901819f0ada11f409481d109050a7e1fb835b053e120216cc145025a101c1ca88631e821e4c4be8987188a3b9c3e984131aae5cc20a2c145000a2cd40ccc7972cda261a0a2c1990f2625f4622905d130a3c6c95c8f41107a218c3709569028906661ca84070f2625f462287d308261064569813d13ee331c0cc82d92cf100661cb801889c313842d044e79d3a2ae2272cabd165a0c4c84f44e1945e03844c944db8a8618ec57243458f620384711834505560fba26cc573105907a640481e889af22cc32a41e9909e1fac08e81e8898f08dc71244a78bb2129c48140b18ab616747e08c0323ca02c4798425783c2095c1a343fd8cd2216c35386a90f1e13441708e90879f2b4c4988b2c833b3b341fe8325098e3464ace819d079d11ae2b9897f12fa261c49c8c5d11aa311447c8ee7016216742fc89211a4a11ac327402b80560e641b7807880d315cc62e806889ab15cc72087d280d323542cf806924dd133676694a907e900ae1aa8404805300b4014802b2752270a129c2531385132e66189d289934d241b7835521ae2f32263c3fd0f8913061898040807315c401c44bd8ae642ba19ecb6b067912ee0ba86a4862f3274b6692a880b30c5c02c43dd862a239c4ce889507ba1c4a25cd4df16ad12de9808733047e03b435344af841e4682256c6e51b9512a63e987cf08261c34124447188e217e2251d20307850966240839904b2179c8d692030421124e1918037007700ec0bd8bbe890b16ec901803689071b1c148868889030c14902825888ff29ec68f8ac888f72b84581904d163d11d609382110b6e12049ac44379ab21ccc037442fa08e3bdc1b144118bba3c042ed4409a8421e3a1c0c58529250dae32f8711186901d603b80752b4e2dac33483f704f90b3e659862b00ea0044ad3853d07ee0b3c243429f86b61f2418295a70df605d41fd8547065e164468b428586820962141c3f1064a0d8c1af83952daa3c62136c4370271090e7ec900f011d080e3c586710cde29220ffc78d201e03e20b0c06b16cd03ce255830d0d6a1de42068523033502e61f88349227a164400b817b19bd00ee0ba83bf20d205f2003c70d027e080c3878457021d001614f828501e600ec0d4826d024a07fc09980050e1a001c390810f0f9e12fc05c89a2800b001400340b99942391405c85c8800b07fc1428005048605840878c191795058601d81a9050a07fc03f813902660a7c079826d024a044c0a084bf050610e40b0892d132a268c7d3929906530ca43e94161994239140b085c8853f19740ff8285000a090c14180110cbe05ac087827598321b5a0ecc2c31be902e61b5869480770a140ff803b027201fc003403b81e607fc3a4828502260e04097808b04da04942bc814101723284994803b1342269c65688d51d923b9c7f19023053e1bb489b40b993463e9405c40f383fe1044142837d04860e0400281ff000e385c087807f027209b4099830d0226050421782830cbe2fd421c805f03b20d9c0798fa50fd61aac94c86ef042e1b3a079c005077e0c2c14281ff00fe04e408983811346268448591890a160b34319972302fa035c06c80f304ea06ec2d243bf865e19bc36b43a39a223fac25a84b9102a02bc1978b55077d0d9e20f871b04724ee20eccfe3131e3114b6d8fe3131e31147d289991dce197c4ca8e450d42061c5fa87e90cbe05046b187d30a160d9c16684091a1e19bc25c8f9d015e3b3c406405f8cbe2fd409c8313028245b41d1805f07ce3f8c0ec8995131e1c6c4398c450b0215fc7d280470fd6168c107883511260a021d1c65f08722fd41d189951346408c7d2892114ad0e8e32f84390d420e8c3778463842e19fa1d1c3130cbe21cc8b687530e260e8c44b88e70e360a041078237107d10e690c8b5926e50e8e75187cf1346391432f86ed10e63fac1d1442f80fe04e43868bbf0e4a)) (q (ReplayFast.packedGroup 6 0x12f417f855b256a5dec26b8655105e290c64683db159d06667dc8f930faa404a0aec001028e0572058c0b1160505760028198828f164c0a4936b0fe61ccc334838f2896005c2a584b71bfd041600087f321ce001477a40cf872e077c07d815c800300040f14075880e0e545ec81ff0c96218c3c7831d0c5618b4267828d0b5e051a015c35b060a0b64096829f0cd201d40938c7f04b21f24ad383cd0b9e1e3c7db802b0e6e370a066c58501da04b406786690111012e235819e804f08441b782a680271b6436b82e124aa1ac2007d6d501e2088c33780770dba0e941974001801e00048b48ad28003000400789508003000400795d88003003c0138001014a1e4c4be8c45199e26146b58013025e0e1c7d28ddb0fb620940258d63020902961cb840729ee03fc0848203025a026c7ec903f2daa03b49e486fd0dba216c92a40138002009c007879512fa3114066879512fa3114667897f18ba33c409780131f4a376c05287eb1ac6271c5638ac502e34554972820d10a102963ca897d16e231144c28d6b12fe23046678fa51bb61fac3ed87e919ba209444180a5009604165638c43158903361cb840729ee0424101812d013607dc06680ed2daa0c044b992550db9026e7c3812d1772218a009c97d188a1f4c6b180130ba5009e00780050f2a25f462287d308322632007c00f166a003c5918001004e0e5c038832525162b9c57c888b040e128406c82710d91009e0078b230002001455e8313004e04a416c825d15f2423c55282a712fe0854b8d8b2c804f0014013888d15f211ac3cb4027957a0014584805b0f2e15e44bf897d09ca31145b88e8b19a21a1c17e868a801f541c000800f02e2009c0078a9f070e276c1d58001025e423cafb8ab712fe26144be8c5d10a62eec6228b71020a04a412e82a715e62c7c16e870f14ce3fac3c086650136107c2108d252ef607a43ed88c5068904161d5810500262bca082c05b0f2e3a7438687170e2a25f44c38c4519523a2c7738104804f00040078027000a05c63c9897d188a05c2013c00f00021e544be8c45004e05c694596d5132227da013c001001e0eac097817102520974153879512fe214c678802912fa31146678ddb1f4a009c3ed87eb09ce23140e842a796d619a441e834906aa0db403c425d87ee10f20e8c85318ba0c4c70088512ef64bcc1a2883a804f1e544bf885319e200a401341718f2a25fc4298cf10052261c773897d195231141d5812f1caa016c0098ddb1f4a1c343878105004f2a640138ab0820b1f4c2098dbf07ee04bc44684a903f62dac0c381df069e05c441784671a560e3456e40278f2a25f46228ddb130a321478d897f19e21ec41898fa5042a056c3ed9317032623141f782a71456018c12e87571f5a137c013400f87ee0b64007800500e20c943c980d502e625f2007c79512fa0b641d5800100260354038800e81470c2c1e6817a802725f4622810512fd003e6548c4507ee004c094888d1cba12a474e8dbf16d61ef40ef834f02e22b74233838c8003000400780a320f22062007c001014641e400781d084a74464566420b861619a43c781c581da216a082cfa50209003e05190790f2a25f46548b71188a00040078ddb0fa6333c7d284190fd6271c54a8a7b019a2b2483d8e05142215ec2be8252819b016cb0a870d01da0ff2007d079211e43cc909897f12fa2b344e38aad152a29ec8408853188a2dc48cc8a51199e376c3ed820b0fd500060008b35019a0c9400083f7014641e43ca898512fa2eec65482ef15ee2a240e28173001e3834583400f864a0fdc007830b1f5e571418b83011a7905ce2b9817285df028c83c879512fa3114066832500022a8c3e9841313ee5b5469e897d19522dc46228985177641e44f18a89038a0514583907f20f615ec2be8a1107fe094e1158808838b55a4a6f96bc828b161420440cd80022cd4051908f12fe00044be8c4510a641e43e982531642108420f8abb1caa0ffc18987db15122a8c0ad81c5073500561fb8fe505dd000605180cd0f2625fc4298145050a00045918aa515f22af400a8a8a850b0fdc19284c904220dbc1aa80790516491c78c84411f89000605180cd0f2625fc4299079130e3b9c142800085bb2c7c38794d4850b300c5708aaf14fa005454b40018f2625f46228ddb130e339c000897f10a62bcc5588a9914fe4d0c1898a511f4a333c14283fe828b028c066879312fa31141d58dbf0fa6104c177814505ba2be2177c32516ce491cb66832685bb41e472a879312fa311449087d3130e339c000897f10a605145798ab1153229fc9a183ff08420c4c52882858fb6082e41d839a82530d6c10840cd80e2028c847897d188a0fdc6df84a901f22dac066820b025109de5428d1f1605082e05180ed025a033c04440a5a23629b487b831b083202920d5c5d3204905ee142839902f6005a0a2c0050f2e25f4622897f127211ac082c0690f9e337421a40a381462b9472e8b3481932c8457285430415028e0a2879312fa32a462280a3019206ac13b950916ca1c3416e8395080e19a40828863077e0dbc7ec95f9067909de0d580c9014605143c9897d188a5854069c30b0cd2041443195870f1e034c7ec41ab819205143c9897f18ba481c0b7cacd158e3e1456240c981460e540a2879312fa3114192888b2d9a26445b340a3828a) (q (ReplayFast.packedGroup 6 0x8e420a880a8083010407a87cd0032018c025800501fa01d41d58cb301aa2c1c034c797127231f44bf897d124201a466e826480eb00643e6804b000a03d4020881880970c343ff8407072a324422e93511302070468c83b2808303d400c8093000a010400c807519662bd43a491190f2e2b3c23582d880830064659809301ea1d2403180fd09b2010402580d480830014879804104a503f6069801881eb006403f80108033000400c80108137000420382128033000407b801900c600040878125027e04cc0968f47022d01ee25a8001028204fc015956f10e658cc24889231346142c5c083f71af900ae23c883b0bf24e3c1ff401980020044000813301ee018c0928141027e051c2438019025e00ac167809b18fe001403d835b060a04a43e495a70a161b8422780fd1ac63bec22885bb1346046c08c84910d420f2c3f5407b800204bc015809b02260c4c09f813300c604942bc807b1206452203dc001027e018c09281330ac604bc015809b02260c4c07a85791e0e03dc331866100f6142c06f890912ea0ce438684130366113412440f5883e1c5c23b82c914bd01ee6b18efb1346269406f8e491e361c5c997402b800204fc099856300c603dc09281410496045c0dd807b0ae211a408c82d90a16358cb1989a313262f5c41297068033051c00084870266018c0928111022a01ec00c8001027e01c41fc922480330004099848700c60494088811500f63e1c07b8113000a00ac7bc89c9121225d428589150e1a104c1fb81fb003101ee0008063024a04fc08b8469225e0b6465097670a15018e031807b019b1ffc2038cef192101ee0318cb300c600f4066807b167503262b995e480f70324081807b019a03d474d4103802203360648063007a01fc066810316522bb457f8f8518ba25fc0cf410380c60324066807f007a1d2402580d5035503360bf87ff07910326031803d0192121c5618aff10262fcc54840c9820603340088af7000a1e644bf8cf118ba018c3ff83c90dc20322066c10300f6018c01e80cd0021040e03187ff0dea0f2403d806300fe00f4066c0050f3225f462281b1000a1e644bf8c5d0ae6033448195f702a23e1455740cdae8e057432f81d080f7018c659806300ea2bdc066806300ea052403d817f058e0f1a03dc07500f6034e3ff810280f700140698a8500f62ada0a8c0051dc9040e1e487011a320fd461f40d38ae6136a066c063002201d63ff87210dea3dc2031c0010022018c066812d293201d2066c00100c6045c066800101ee043c32f813f080e084c243870f0266040c95286e1080e1f241ca846907ea0c1c0ca40cd8002045c03184070426121c09f813308d2034a031c0010886018a039c1751e91018e0008011004f00040898063029e03dc10a8487027e00140c08313019a045c013810f0466197c9368d0a804f000424380630302033408b813f00e6009a031c00100c6045c089800502a2000409f8487021e1c3c189814101ee197c1d482d90a16106488d8a5f1346269411b86a1114e21cc78d9779182a212c21f4151800a018c00081130cd200041898117090e04fc0a080f7026606bc23482d90a16054467888531c0204d460a8781109628ac33e4151916223a44d08150826b33c462e8903215e5dec270407388d204ca031c12d00022234002811101ee16140b68487022604fc099802b0ac6018c00c92250f7a1efc60184191252142c62284a8803333c40008487027e158c00c87810b0201cc869850a80e70c4c0008487027e0fdc41e95a70dc2061c039846305d5018e334892b134219643e787d31ac6074c38684130a160fdc1338088803300042438313027e050442988d5120600642858f79237604344c9883b145601ca00cc3130002121c09f81410f620eac1fb883d2b4e1b840c38073117e20ec00c927d00c60fba039c3ff134626947248f1b233210d46eb401990761aac06d8217068d00060d38001018a0aa420381350fe606a40fb83a500e6068c187801906fa086c1228a890f2e25f46548854848b03140d380010fe604d415481a903ee0e940d1801904361f34837840700e60c3c1be8bfd0dc204143cc897f12fa33c4654824506221e0cace82070cfe11ea122c903185629ba10dc0c500021fcc0fb819905d907de0d38001018a2ff437081350a7a3d040fb829d06fa086c12282b729be09645528b2d16122b4c50a879484b306a43cc897f12fa261c67888d519523b9c1398ad1160e15e44e491bb022a3aaa122cbfd026a3d0416082bd0b56101c3f9936b0b26571488984f30f1650841b1421b818a00045fe81351e820b0415e85ab052e14f415484070fe6052410d87e31aba10442f197450b5e35e4aa6421b8faa19142158d20834f000406282a9026a06a41ca81f7074a000406281350fe62ff41ca82a5085610b400b8429080e103c0d3878b2e763ebc6ff85d50fc507de5fe8135052e0b7a0e8caf31b2e2a120aecaf51b2e2a1a082c59326d61fcc0d487330cd2512c122968d002d031600082e5000a03145918313020a2cb432f8b3500021fcc3e6853d033241bc5ab4105800203140a38b34818b04140ae8001000a1e544bf8985177625f45b88ca9130e3b9c6788c47018a537c17281a915ee15cc84c40c598ba001417287f303521f340cc906f071e43cc06281d11606086c48141d198ba) (ReplayFast.packedGroup 6 0x45346ad849b101a23dc00d40218002003c00a802f12fe38044be8c45167e27bc3058ccf06263e946ed87eb10a2417c09a401580022b047918abc801f001400a808b0002005408b81330272044c07b8141001e043c03380750b7e0c4caf285770aea01fc03e400f800200542438117037604e40898313001e1ad401080270ade00443348721186e385c20682290dc202243d9850b132a3924536402780021ad407b81390b3a55bc485865d02d626541f6840d030a394c0444021800204e409280710ae20762007c001022e04e4189807b090e04cc0dd80f7029e398401080270a160044034856f0ae619a4390800e80fb000409c831313ba0f941ef807b090e03dc32f81412dde0d9c03e867b041e468c11b889103e222a2038cdcd024901a60008313090e04e40a081250ae23734161931f215e24ac4d08328802b000400a8ab115fa1e4c4bf9189158e01a400a8af315ee00d457f800115fa2ac43c9897f195a4a647f189cf2432462456389871dce25f46228985190a035454c934305a624e44184015800a00043a4801513b62c9c55b8ae10f2e25fc4be898718ba32b47b18c4516e23b9c50087b70f6600d41f28953165212749fe89392296169407382fd105d005604e8093035200d42b98007002a029403884b8814b1ad439487f9061a38ac3be85410fc5024e04e80a500571e5c4bf8c5d10a632b494c809319e200a401540938f06024a052c0010f2e261c773897d16e231144bf8c5d013a27bc5a38aeb20be38047d280390b7e029409792e5229a452c2ba81e8814b000479e8a8e807300045a38c451f4a27bc01c8b0c813b000417c8ac113862b0c55787971d3e1284972897f12fa261c49c86ef0dda32c43c28c5d188a2dc477385a52296064c35593210fd501c601a80070f2e25fc3c1878500e1024e3c086630125026e390845681271984857825680ff039c07486ef0dda1aac0f0884f1c0208dc458848b06e606e408e407d8aee212c162867b0b4a31a4b67407b87ce03a44ee4075800204942b88487021e197c09c8141137e01c448a894313424f7c51687db062606944388995126a4a647f196cf0cf501c66788c5d195a380448192991fc60c6416294b90b4101a606a825a80c715ec2be80650cf6237440a84a5095d013601a8b38807705d45f4803a808334941f4402b8f3225fc700879312fe32b494c8cf11cea5b3c33d884b25e60c6416282fb2341006600c8792804f008410a8c6b2ae2198c33081e10dda18148574021842a1bbc1f28f6c8033002c4bf401580661e644bf8cf12c0e3b2cb06400f88ae022415f832f0041001e59c8001800e003c00a8cb30002009c00c8110804f32cc0524019800e003c01380151966000424380710a16358c4d18e49003207f420c814f03ea0e145d481250b5207146ef40279966026a00ac011001e32cc000400f800e009c08b802b00fe101c109800f0a16050400c814f01ee04fc2438015009a07f46b189a3134e242c6508ee700c604bc0f283f50b3e195414e818f2e3a01040924063829e04441058c5b02490136203807f0426121c00c813f029e1e042b881250082043c3878fb32235010600c820a802b15ccb198d631342269446a8f1b237617ec0b381651076264c21a8a2b0ea20bcc41b400f8056001c00c8325002a132410882850f7a0fd41b783972516087c007888a802b001c19280270056101c1098487022e15cc0b98907176e101c1098487022e0c94141888b02be0e5c937801511aa104c859402b8022009e00c80070002034c0498027005600f43e6906f17fa34649fb907900820c6c25c869708261732020ccf308fd00ae0038001004e024c00c8aa316760e1c40c402781261ffc0ce40078082001c01387f302d9009e0208487000e044c1898019029e001407b806300fe04fc0138181024a04a42bc822f0056198433181250af204cc78380df21fe2722015c3f70626178443986e1134612a2003c041022e044c00c814f028203dc00381a90fe615cc03181050332043c11e8124800f010407b8117022600640a78141090e018c03f8027027e04940c085711b9a0444015825d16d60a9c003810f046637446858ca7083e10844a184c3142e1faa015c571062611a4026807d1f8201ec01580be80c70044020c0c519660102025c2531651010606280d3018a001403484d900820ee401a90f30972164c34b8729082610b4324854b0f3225fc4be890316e23594ac8404180d21364002804116522c3c4f98ac315fe1e54189897f12fa321c17f8e0b0096317465491e509424cac8c183ab0bfd010603480c500820fdc804806280d3031401e800500d22bfc3ca857312fe204ca444069818a00f43ff80050032484c3cb897f18ba018c37a900502dd018e0028797018a1d242358af68097136400c804116522c3c4f98ac31d622bfc5558c23042a1e546438e0b12fe25f425080e901c2235471786751952289c23740418032484c5568ac9158e096c03440198082006403180cd00962c3c01a8b0680970064020804b00ea15e43ff8063000a027407a83b921e612e42c98697014e3fd207ac019008201d459d409d803201040088075996600d40ed8aff16522ccc7138aec8097010400c87ff035213342228005167606a400c8cb315fe1ffc2668ac313e6121c0ed82d908b22b643cc809d12fa))))) (q (q (q (ReplayFast.packedGroup 6 0x338c1588ac2818b00ec1e8848d0b220f3405bc341049901ce4be8c45130a2eec020403f804a00a45998c8100522ae43a4879512fa31145b882fd195a4a644ef92191fc61aac4ac879512fa311401f8cad253248647f18795130e3b9c4be8c450c05009600087490052003c2cc8ac116622d1c3ca897f130a25f46788bbb188a2dc46928a2d004a16fc2c280c50f0a03340398fa50efe001c01d80e1203211b42c180b7017a2f0c6d883d908261a941e980af05220cbc1e6824c81c31e544be8c45130a2eec6928a2d0f0a3e943e8895512fe33c4429940f130e3b9c37980d38a2a1942039c79512fe26145dd897d188a28b46928fa500e50336000879512fa3114aea87d280e715fc03940c580021304598402580022d1c3ca8985177625f46228a2d1a4a32a45b8897f13de2c34012857b0afa3e942d180bf94223e62012c65f12064a5c18c8001168e27bc586802527be215a056c4e50dc627d2026c0010099029e2bc8e4e813b1bbc3da82ab0cfd01ce000885319e2197c4f787d10fd2255402c8903281e239c107822517d900ae1898d2f03260d0a014c029005601cc01a809ba9e62c8a039cb21005300a43ca897f195a27840398028812719a498095fb04521f547a64073800201ca014c09300560b940d4879512fe25f44c38cf1195a214c46a918916e232a477392991fc6026c0148ad30f66280437086ed227a356433d825509d6217c3ea85fd077a2c2426b917502d1026e01a8a0081270004015804d167d01a639487f91ee100ae034802b000212ca039c795130e3b9c8e8402b80d200ac049879512fe32b47f191cf13c21e544c38ee712fa31144bf807313b61aac02d8ec9086a1d2cb6b409380d2000473f40738dd23a7a038cef30f2d01a6000802b001e01a40388b4716822bb43c9897f130a32b48c48c851fc62b640448001168e2ca494c89f316822aac59d821524321d4c44f9239013a5ada038c07100d200ac03980931d3e1b84019879512fe462456984570e1a016a049c79712fe32b43d9830d0d6a1b840198519069215a41cf4073800201a4038800f167e024c3cb897d188a00046b18ad7000e026c039837517d1024e00086b5001e1e5c88c897d15ae31145b88ca90f9e1c340498007013b026c37b8be9284a0dd40ef80ee812700045868a8f05aa352c83d407d865e1b7a038c06900e2484c5668001164e2c8c74f80758dc2026c0194071800200ac3438071167e279c5528795042a25fc4c2897d130e32b46428c451dce4a6490c8fe305a601d2038d21300d200ac03e879712fe32b403887b280e7026c05186f717d21094148807280e31b8401986ef0dda026c4e3879512fe25f44c38f63188a2dc4773807080fb0004909800f00d20c140158aa915ae1e544bf8cf100fa07e47d68783167212440ad809b01b22fa41ba85ba80fb000456b86e101362ce203ac75312be00fc4184069800201a403a8b230d6a2ca4593830d00fa1e5a03ac06900ea2d04044c1db167501d63cb8075005625fc65692991fc6261c773897d188a01a404489e724320ca2044c30d0d6a01f203fc6e11ad200ca03ec9871dce25f4622897f195a1ecc370823a80f72c246548c450af21f3c66893df12421a2a03ac797000225f45b88b3f00d200ac62282fd1f4a261c773897f11aa33c418980750d6a27bc34387d300b6358c20995d50e1a01ec586840d07da02bc575911700fe01f432a8191031e2f0a03fc001167e1ad438683ed0d0e085c2f88b390d160f64144852f00da005a03ec2eb0eaa1fac4328539015901ee6228ca90af23f0400a8471071901d60348001167e1b8418686b50f2a016c4c3870d1dce07ba034c02b00d22ca403a80011d3e2c9a03ac001164e00cc33486e116461c8436b84eb0f2a25fc6568fe3130e3b9c4be8c4511aa276c343805b20461f4c2fe892112a606dc2aa868a80d30004015800f00d22d1c3ca897f195a1ecc0008b4715561e544bf8b3b0cd22d0439086e10dae13ac6569219253227cc7f18753113e261464282150b3248e4576879512fe32b490c92991fc61c4c46a88530092000c47385f880d301a474f800100d207e43c0879512fa311434382e680d300ac3ca897f12fa261c6788cad10a631145b88ee7005201a437786ed1fc601c617e86ab1f4a452c3f5406980021e544bf8cf110a600a44be8c450d0e53241898fa5242606d428b91d911f100ae0008ac1156e3b1455e802b00023a7c560402b800200ac18686b515862adc4e18ac10dc200cc376839f0aa61e54658897d130e31147738d630063195c0c88910805700045608e9f00022adc3ca8ce313862b043768cb124263e9c4884015995231142bc87d30f9e4f7c01882d70d15003e00a811701ee003c09f8001027227a4099402787ca085c951401b8fd610d442c9262802b000400782db0002003c00d801513b62c9c55b8b23163e1e4c1d38e7512fe31746568b950f6e48a46b08713005606a4013402b8ae6129a013c97d188a430200dc01b15620e0c000801b15fa2bcc00780219d8a2be200dc00f002a2adc0028001164e2c8c3cb897f195a3d8c8e79229140219a400d8b29088a1ccc1e0401b92fa311466789391bb6122200ac0050036003c015801480370014000800f005e261c773897f167e27bc00a801b0352008200dce0111aa31742b984bd0ab6) (ReplayFast.packedGroup 6 0x114406f85c480af226c02b875120220bd202bc717086a14442108372808f038c09f9299028248647f186ab07fd00a6012801b024a121c08980f701c6003c0148687008e142c02b804180221d243d9898f188a1f4c6df841301f201042bc806c80af1a1c3a480f701c60504370801100ea19a439085790dae13ac2fc892311aa21e465089a1133224843e78fe3005625646a3871c808f121c02b81128053044c0718599021e197c014804700221ecc4c78c450fa636fc20980f9008215e44d740478cbe0044023898f188a1f4c6df841301f2029c020404781c61bb437783ab0cbe05047f1867b11220c4c1b38281008e268c4d088731416083cb8c40479a4a3e943ed401b804a03dc023811300b2038c243813f0dc6053c10a8e1507ce0f940a087b3132a265c4c786a11e3631147d68ddb1f4a006c355849f0265016607b813f0496038c371848702661ecc4ca8997131e009c78d8c451f4a375c6ea8ddb0e2a062202bd16d01c5011e0128011004a003c07b8047021e121c08980e300ae016c03587b31d9226544c789a1004e1a84099810f0e421d2407181410fa601b43c0867f00b208540c3814f18122fa460c406d91a62f0447c40598d424dcc33f867d0e26083c24a88e700b221ca035c0e30e4219a407b86e102ea0b3489e806b0dae053c275821500da0f6441187b70f0a4982036c66902561ac414982b328ca16440364057804a003c07b8047021e121c08980e30a16462445892130d6a015c61b4175861a1ad403f40018002112a0b6c00104d905ae00083b482d3000466b40838002020a059c00101650156000805482cf00045c5416580020d2a0aec0011d69056e000832c82a3000452c4009800200220a4c0011bd1051e000905e8277000460741398002068209ac00105b504b60008ef8825300047ff411d8002443a08dc001067d00be000802e820b0004aea410380024afa07ec001141903d600089ee81df000409d40e3800204e2070c001151d034e0008afc819b000459f40bd80022cc205bc001168d02b60008aea81370004586408d800218da043c0010e1102160008b2680c70004381406180022aa202fc00115ad011e0088001090e197c3a4811302721664014805b00c23b243d98ea3125626844ca87190e361f4c350867f0cfa083c02f800102721ecc4c788d30a1e126434f85fd0b0206dc02340618002121c3a481390dda01844ca898f133239146228ee7145a017e7d2805f04a21942030c00102721bb437784870e9205047f187b70056017c38980611256250c4d08d25145a1f4c17b96fb0fd5018646c865f19e201842ec8903094a3b3c473406191aa214c67883bd066a0ccc6dd93a880b71614020803b0b220cdc05b40298002197c08981390282142c18a918907be250c4d08d25145a4ccc3f480870fd6212444b802900b61ed40de8e15132a263c1508873185a53bc0c594f480b70f7c18a86ef00563f8c4c789dd104630b40c596d28053000409c81130a160f7c0a0802900561ed40de8e15132a036c10b86a105d500ae377858880530f7c18a80e313b90096012809b004a00ac01a802929be57dc02d81a9258e2c0a02dc03d00550106073803b284a3d241e8828b0c6601e41978375006d00ae0128b2900020094593879512fe32b40148b1f156e00ac1f287b5055a4c5a015c001164e1e544bf897d188a3494b6d8fa5195a3f8c4c38ee70912034c3d94025800200a4012802b16623b14596803f806a0552015c03f008200a401282e5001e00043ca897f19e22cfc623805b035201843ca897f130e3b9c46a88530cbe0c4c01589030bb2083c47388f700c62f0c0c6819119f617f2031c061031e062c32b91cb0bf9016e000879512fe33c459f9779188e26145dd8f1b0cbe06a42cc805b062a240c2c080850ac21b94b8f8062810b1e544bf83150bb2197c4818cf12ef2261c77389851776230442987130d560f7446c820f046a000c34084a506d634ac0ea87ea80b733c4bbc865f03520c4c64689030b02016c2b086e500c738e4175928f0ead016e189865f0e261d4c4738897041e131a020c029007e1e544bf8cf1188e009417281a90f2a25fc6568fe30cbe33c404e918912fa2dc44c28bbb01d21c4c3a98897015a1e14473820f046e3fac1b9884305ae0a0201fc001004a00d42844025800200a4012803f16623b14596403f8002009430580291d4200fca4e805a807f0004305879512fa31144c28bbb12fe33c46238cad25323f8c02040258052003c012803f0cbe1e544bf8cf1195a311c04e80cd01c23f8c0748085161e1d4c4af867b0e261e544be8ca9130a2eec4bf88530cbe1d242cc808d00c6282c7d08002811b240c606808d00b102163ca897f19e2311c4be8b7106260214057cfbd047208c2042c65f0f2a25fc6788cad013a3f8c074875312be233c389867b23122cec32f879512fe240c2c285bf15b225f45b8898517761d2404284130b220dcc6d8852f046e02f438f901710190216042842306e636c411b80bd11ce203401d80e708ce1152042cc130cbe1d240d68085177e1c7c382868d1fd611cc26288e7102a0e8c0578be9065e0dd41fd40e98dda3a7a070c79512fe33c40148c4701c1039e1bf86f7092503863ca8985177625f4622897f0cbe33c4656809d1c6a0102066c0250f2a25fc6788029188e)) (q (ReplayFast.packedGroup 6 0x1e544c38ee712fa32a45b8897f195a338c00980270d0e012c00d87b31f4e03a44f98ad9161e1bbc68f86550636135c52140b38026009c05580b30f2a25fc4be8c5d188a04c42b9816d22322ca49728aec82db2b145d38acc82630ec457f40b3a63a009c70b87210002161433495c50db20c7417082b2802706a405f81a9004e04c4059816d00262fa40a4879912fa32a450e89f90f31004e098802702da1c84334801282db009c3cb897f195a05967538e1681670004390815b01662fa4080837527ee11d2059c0010cd202cc36c83bf2daa3f64aa6810103d6023a0adc0010e4219a4048827482634c740984149a7ee0002098c001004e0c2c3908669077e3ae2095c00106161c8433486b51b8a0fb4286840d28ca3f6491b838b048d0466000830b0e4219a4325831d0566103419786b505c22f7203dc07b168103f63ca897d195225fc65680fd02271ecc371827680bb24bc02e90f6817f078c74f911920d902ce182866900ee0dfc13e403f80e6078a014cd631521009e01f8027005202fc02f80e1017a03343ce89871dce26145dd8f1b12fe33c407a81a9010a197c05985810afe02b40a4836b095a34ac98381d5140e1b9c6dc8e3081fb2c2468f8a8a817f00fc3ca897f195a5cbc0608e5d007e1e544bf8cad004e06a43d987b7055e33c462389871dce25f45b8898517762c8c596865f079e0c6c2c084d708ca3ef44714029817e00fc066805f025e009c0d480fd01a600bc0b6898512fa261c78d8b711dce156c18d80ad09ae052432d8029031e20ba07ec00101fe0e5c01f80bf017a009c0d480830702179ca4783792406149c00393bd0baa03f206dc9e700322be205fc12f007e1e544bf8cad018202fc08940c392fe32b406180c0817f0004013803f0f2a25fc65681a9072e02fc06d41138f2a25fc6788c47130e3b9c01f8027035204d460180188183030457040db8f2a25f4654897f195a11ec06080c313c22cb2061c97d195225fc656904d02c903064f08ae6817f000407f85e7292a523c1bc852714024ef42ea815a807f009c01a803f000d02be02a80ac807f00fc01340a78996273a039c0570561016610e96db0fb5009e05a804b00ae01640138b3313e62c3c56c865f06361e54a09897f12fa285457f8cf1195a240c5b88aab013a15bc2bc80bf046e282c43d928717da336c370803316823874036402781b61e5c4be8c4509fa1e5c4be8c4512fe32b490889851776097c013406580020c141bf83230786089c1b0405980b202d202dc0570f6e13b4998405980ae01643cb897f12fa261c6568c4516e23b9c02d8b1f16522b344ed8af308363e9474e8d25063629b487b87b7082e243c195405b8f2e25f45b88985177625fc6568cf100b2016c5998aff03c627cc56c865f0e92489c074831b013a019433d80af12062584061884a80b71e5c4c38ee712fa2dc4622897f195a016c5679211244e3e94074914b0636044a02dc79712fa31144c28bbb12fe32b4678865f04be027401380570f2a261c773897d188a26145dd897f195a2b3c5668a2d0f663494658821d12721f6a02cc0b500b61e544bf898512fa338c6788bbb188a311c02c8073159e2b6454a8acd1a4a46bc05340598f2a25fc6788c4712fa2dc44c28bbb195a030402c8b33088a2aac75f865f063603a491391af1ca22e94355853b135501663ca897f19e2311c4be8b71188a26145dd8059163e082454f405989fa32b402c40c18f2a25fc6788c47130e3b9c4be8c45130a2eec5678ad9152a2b348d78fa51a4a12c47a98cb0816b017c88c80b680b7036c02d80738f2a25f462280731ac62ca2039c79512fe33c4623897d16e226145dd8cb107c20f8c88c8b3303c6197c18d874901d202bc48187130ea6239c4af80c280b716142df879512fe26144be8bbb00e633c462394df1642311402d407380ae1e544bf8cf1188e2304656897d049616640398b3303c6111432f831b01d2489c04e88710eaa1c4c3a9867b22e621f444b821917da1a04370868300da219c1ec80c105a101ce3ca897f19e2311c4be8b71188a23046568073163e106c6929333063629b487b84190fd608dc1518cdd112602d2039c79512fa311465883e300e613f2089d3211c0501ce3ca897f195a484403940df800203fc1c0837506fe0a3206dcacf138e2b64566865f0f2a25fc4c2897d19c633c46568bbb188a027469280a79f4a3e9c258406d80020e54101830d0f1e192c7ec85b3065e3af40849480800b0dfc1e6800480d7015c1588b2880b732b46788b2b167602740134059a422009a02bc3310001011e1f9894680533ef4997400586161012000c0050001009e656922726661522012c2410605006e4c38ee712fa31143e78921127204c2007c37506fe01e2001cea90c25000601280f7000604fc07186e30001000e012808b004a006c08980f7001e00a4071813f0dc6049424381410b32011c4ca8997131e266435088a71c9232840138f1b188a3b9c4908ccf06260ffc7d28003042a3cfc33f834707ce1e0441d882101b6102a001cccf1f4a1fa444187db11320c4c94886e3045a14443ab83770ac2045408c8003107620342bd90be808f038c09f92910dc605042cc929924323f8c33d86ab00ca21fc46e8047134626844d286a11c92328478d831300ae08547d6822f0cfe3ed434187810cc6) (q (ReplayFast.packedGroup 6 0x3c8c596409781861e4a049c001028603fc005801306fa179ca4a948f0126149c7ec9445051a11f408481df019e163c134842b08b502360008caf27ea3792040c00b035200f4043805f010a02f404d80810159021e0058079806a01de0198da280df2a641c88a7e809b0e1c54b4029870e2a9200dc1e30276046c20e81688017002c3c9897d188a078c6b1812c802b0e240a8400b8016025c009400b809a004c1be80a7002a02ac0059475024e005c00d81651401006e0098995131e32846229509071200a200bc00102b60374019842700021ad415a8091061a1de407989d92085002e00a804d01560c34009837d015e054c05a8b3b00161c343968c4f0826125c74b400b809a02bc009837d002a054c05a80ab167604bc053806f002e0afc28f852b0016077403c866b010e055ca5a81cd0119002e000806f009a02bc009837d002a054c05a8b3b002e147c15f830d0d6a1494053800b0cd62f3c043815702b2114c00d836480170004037804d015e004c1be801502a602d40558b3b002e14ac28f830d0d6a149409780a71fb203c403b94b501a2002c01b40778002055c229955080370984354401780de0c3402686b50ef21484291801b1832004c1be80a7002a02bc0a980b500ee0a640558033025e005c0ee80790cd6021c0ab94b51cde0236005824e810f02ac01980d9010e1ecc3b0898f0ba63332043c0ab00660c8424784b5023901e600080f1023e055a00bc0171eb6104c6a9406f8002013400a80ab00260df40578153016a00cc05386b5288a01e40818087051a0234110830901b203c4072814b0cd609048218163086601bc25a8413039e071c127876115de081459d40798002511418687790ad20264ac1829b1082077cb7e8078816b000418686b51c2e2fa407d81df06b2055c1448bb2815f000400a804d01560c3435a809102b602bc3bc870d01962cea057c001028603fc04e828d0ad2077cac18358813b00042918521033500560098015012f398c8b4826e81130e1c030407f9c9247f200ac00100260054058804d2af20df40538e53061a1ad4028807f2956009413d82070086048404e8097002e02bc5a8949b011102be7299237073a0d7204bc4d11a6a176c32e83cd0d9225dc18d8ac48113048472981f316a20f3426794650ec2072471940438002022402183511af2072c0df88408113000472986b500861e2c7ec83511a6a133c00b85e31362070c420404380020244729830d0d6a065c02186a30f1d010e000801b1ca610343bc808f0a46553c2dd401b8e56159c3bc4015809a005404480010d6a004c1be80a700860c3400d8e53012e1e2c7ec8dc5099e103400b89b10bc61c3474b834d07b21f3c4d189a1121632b43db80af0109010e09180432e461cb4821409780260df40538097020a034c0a384d50256001a053c001047e396a04bc001061a1ad403f801b00260df404b872d002e10347158289048203c4612835f044210ec14c8f5a812f394c04b84270819025e00080f101ae057c0e3838b1d2e1ecc1ec8995131e242c6168fb102dd006e00086b5012e1cac2688d3507aa19043ad840d09c623843c587792e4603c406b83370206060a00ac01b01bd002e02686870e921e4c4bf897d18ba029c0058014816701841c880e081630e24070404d809a02ae05b8105204a02da040c31b010102761c48a7e809b0134058879312fe26146788cad177602ac5768c4716662b645878b29097e489c18d865f0d224bcc04e9373046e0d4a055c0ab0f2502c600980b1071229ea055c97d188a13f469289871dce25fc4608cad19e204bc62380ab244e106c999882f059620c418d8f7c8157004c5648ac5204a0da4707404d8026013483c812f0f260c7c73140a980020c2c02985e72756523c9fb80a906fe480c9de807914022efc4cf404d809a1d2400980b1025e02ac3c9897f19e232b46239227003202d40d580b2816b00042df801306fa0eb404985e701fe523c3c58379240628043d98bbf133e1b8414a40b18f2651d44bf898512fa2eec6228389266632b49138a8713762a14692820081570134055812f0f2625fc6569227016202ce02b8cf1188e32b462e8b331652204c57f865f013a166c2d296cf05e102c63c99207009902ae026801301be1e4c903947480fb00047ec832f0f160c34832807d0dae267c1e282e30dee04e43b28278812700042f381972756149ca47404d80262b641c483ea8027004c02680ad1dea0332026c013009a004c05a406988261f4c50e404b80ae1e544bf8c5d196213b42d2401380260552013c001012201a200dc0010d6a0ad41ca948f292a179c07f8527020e0de49de94ed075d004e013866900361e544bf8cad0096004c07680ab1d4e10da009c04b0036009c3ca89871dce25f4654897f195a3174009868701261364060813525ca02c459140938002012c013801b002619a404880ab0e66356436c80fd24aa050cafd826317323684084404b8036009c3ca897f195a19a402580ed01561ccc35482bb0f6501763348a608097009c00d879512fe32b4009866901265cbc0258733078204d2025c79512fa3114025805d1d8a2ca202ec97d16e20172049c001004e1614334879512fa2dc40558a612b8a0c7418884cf012502ae00d80be8097584c5a0401595b62bfc00a8aee8037009c05980ab0e92) (ReplayFast.packedGroup 6 0x1e4000c79312fe031c01e800300320004007802d00de0084579400f801600543c9897f195a003a01ec01500021e4c4bf8cad001603540168a010016003e75380b88003000400780548003003c01e800100321e4c4be8ca910aa2a2201ec00f00060054005858500b2012c01f80e50192035c065805f011e12ac267848f04d6098c278851d0b221d0c078845b012a03ca000c00f0032013c00a800f0002000c031800b060a0164025803f01ca0324062837f01e204042d88357013a14b2000c0010015003e007800b00b2005402e8003002a1a1c00c879312fe25f46568ca9022601ea013c6690016006402c8031017205ec0b388391eee41cc8128a3911d9003e00a800f0015006e04880b8801f19a408e400380ee000c3c9897f18ba00f40134003800601da000c58500b2047400080dd0cd605f400740038016005400c86690e42056c83c931d1d520414166859101d6025c001401580ae006c00a806880d700b47c440698016006402c804b019e10a4b668047808e3f940754015802a002c00d8059009610a47f2804701f2088c0834057802a015600c804fa0f20552022c30500b2012c08e81072daa046a01ec793005a338c4e780808037005400c90790f2a25fc6788c471962006483c879519c6002c1d58e9f00d61bb402b8191130e3b9c6738985177601cc32d8ebf15222bb426e896a802b00f400a800b00320164025803f019e5b3402f401580ee002c01e801501aa1e4c4be8c45195200b4022801a805b1e4c4bf8cad005a1eca022c00b003200ec0348088802b01dc00a8da28063109414880da802b002c01e80d5002a00b62b9800b07561e4c64b8d5b12fe0abc016851700890056005824b00320eac00990cd02a200543ca897f12fa261c6788cad188a339c7738c4700aa4f146678ec519621ba46ed87e90062015c414804f12d501569e28055196100f601e803f013e537c0058059011900f6050800a803f016453081a9009600fc072803d0156033c08186730806007a050c0e501ae03ec062408d811a2c8204fc03301761b8c076879312fa31146548123160606a42bc800b00320164025803f01ca03240678429018a036c08481030202028404f83b682471b8c58f8749218103b60768032817700cc09181a9006a279c5968b230dda197c0768b0901761e4a076c00b00b21614530866f0ce203b4062c0c501d5048e09190cd13ce0064a2a879519c601ca091c0330243002c05fc0bf01ca035c07d80ea823f0c14005805901ce0322060c0590cd21ccc16680fc801f030400783050909047602c83050f1d046e338828680030514000410983fe000205cc0b90001041e2178000820b0584000410384060002080c243000103fe1c0800081fb2f7c00040fb82ee0002079c14d000103c629b800081db3bdc00040eb864e0002074d0e9000103960bc800081bb571400040db93ee000206cc1090001035e09e800081a3282400040cf99460002047c08f000103367ec800081972f64000409181220002064c1970001031695c800081870eec00040c18572000205fd6ff000102d6ade8000815f511400040ada91e000202bc057122102ae83e8000814b192c00040999082000204bc1010001024e07f800081132d9c000408380ae0e4a02fc35f000101661928000809b015c075404b87e2000201fc395000100a61cb8000803300040058019007e012c01480b72b7a034c066808500c203d4017897f12fa33c462e8c45199e02b47d28ddb02e21faa025c001072e0fc40d48ca3085227dcb6a82e906ca116c07d81dd07ad00a60008019007e002cade812f0f2625fc4c38cf1195a3b9c5008135009a00c402c80288063015c00583ab13b62c8c3d98563192e48a401840298002002c0148ea7017100a662389e90052012a026c04d15ce3b14570403f807e00640568e5d019900fe000800b2b7a035400c812f007e06a402cc00b07561e4c6d180db1e4625fc37486eb13b6011662e8cad00b500fe0008019001656f406a879312fe338c62e8cad140201640228c07007d016602b80190f2625fc6788ce303c6311c158405580ae452c00583ab00b22cb2022c00107e2011405c404b99623a7c157800b07561bb4250804a8033020c02a80890002002c13f801880ab000400595bd01aa017c0498085015a1e4c4bf897d18ba0152049c0010016017c00cd5bd025e00643c940838002002cade827f010602143ce897f12fa317405680d300ab015400380878016004c01c40838002002c13f95bd025e1e6400cc97f19c632b462e87491402009c00c8c07139d006600c808180e62bfa02fc001061a0fc465184290ff2588a013c001001600ec0098b67204e38ea009c00106160fc419280c48017002c00980890016004c04380291e464aaa005c013004e55e400580b11e4601e4a2a4027804e002c0d4805f010a034c056857325c9017e02f812f004e002c0d480db1e4653ca02fc027001606a401a80a500ee017c04280d3017a02b418d80c8804f002c0098081004e025c0058081004e04bc0498793130e020c06691c10159020e3c989871dce25f4654897f195a5cbc0608e5d001606a44f38b09244e1ecc3db85790caa4ca488b82af1485020600980810106025ea2a957900263c8c05840838102002c0d48093012e020c05e40978f2625f4654847b012e)))) (q (q (ReplayFast.packedGroup 5 0x2d4088804b00b216140398133020e222402493c680170004002800b022e15cc0f640158002000c00380f71f0a003e4858072801700042858487000a043c005814f03ea07b401185790222049405680ff0292149c0b5400b8006001c000850b01ee0014243810f049607d40f684191ac616042bf89a3134239246568ec92432489c908802b0cf622ec40a823721160dec041813703ad00160038001000603dc243810f000a002c08b800f13422494656812500262802007c00d00762644044400d80020042005c001000a002c022801080170004002830500b203240738010800b000408784870a1607d400280010006001c08b841901ee197c09981bb00ce2fd421c95e503ce0d9c377857707c61aac38987eb10923e944d189a712163b9c2d293c500990026000800301ee48640008003000e03dc91392110cf5001600081f50a1603dc243810f000a053c1198023022200240928d6303da268c7248e4523fa170468740098002000c04980290a16179c054805302b22654085807e800b000c003800103ea142c07b8487021e092c00281251ac61dc40f689a3134215f47248cad24324844913867b0ea6205445e823714da47f408a8082800b0004243801101be014401f830500120334052832f00fa2efc393834d000a0934057964b038e0262004c001007e0c1428580f701920dfc19186f7006e01b4032815f07b224d46168fb0800f00040a0400381c6000600080030012006400580cf2d9a10a40258059008e001a004c001000e000400180d300121e4c4be800b0062003402580b7010a01640b980b90252028c01c400d800200340048006801b00040b480b680131d2400080b70006034c042802f08d6021c4be40038002000c004801901c2002c02c879312fa001c654805d001d000e00580030852036c00080090096006407080590f2625f4654800d2daa347c00383ad020d0036005801901c2007c00740038002000c05b815d1d3500260008003001206a405b83050016012c02c80ef0f2625f46228007003602e402e802713222862004c0bd0352002c025801901de002420980db01123f4c230845f007e0ba2001c001000e006400080e100160164001800d00ba02c4038809a801f347c04d400d8002048403080bd046600640598003006a02dc3a4808501c203d43ca897f130a25f41b388d5190a2eec6228ca91f3234947d28d1f0fd21f6c6098899241e012400684c511ce11c2001c00b023e0112000c003001e00040d4806b1b45003e0058001002a000c0078033003228140258059007e0424065878e801f06a402c866901821ccc07e81670e0a0344218801c8007) (ReplayFast.packedGroup 3 0x1c1c284191ac6268c4d08e49195a0dcc6ec92192422489c115810d0cf61c4c47389932c65006600080190009005e00580168033046400840178002000c00286b5090e00fc18680a700a20094a55827b0086049c00b400d800a161407480108017002c01a800c8017000400180b50a1600a40498005090e002c0618d63134232b476487b714021b841ec872116c20362005c001000a056c00840058002022c00180070002001407b8487021e003400583ab00b2012c00c811702e6241c4c787b324321bbc02d40198002000c00380b5022202fc0a7838504660064092801b9a3e328403940198006001c00080bf029e)) (q (ReplayFast.packedGroup 2 0x44009850b03ea106486890b3126a241c4c7931f22aa00242ba8577041a2052002c001000a04ac008400b8002022c0008003000e121c0058111001a049400d8001000600340928017090e0014343807500810036000800d002f000400b814f0a16121c005811101ee07d41c2801d00321124092401d8006) (q (ReplayFast.packedGroup 1 0xd4243800b022e001400a8132800b000400180070352121c005811703760014092800f1be900160008003000e002c08b81330352121c07b8005029e) (ReplayFast.packedGroup 0 0x80f70002000c00289e1051e2662002c005000204fa002c0010022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461110 : (runProg 6 (evenMask 217) (s2461110,get4 s2461110 0) p2461110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h46 h47 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461110 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z3308 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3944,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u7 Z294 7),Z3500,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4022,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1675 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨(R u96 Z1194 96),Z4123,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1892,Z2794⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1378 27),(R u57 Z2083 57),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z3966 u114 114),Z882,Z882⟩,(R u27 Z1553 27),Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3551,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,Z2632⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,⟨(R u57 Z1234 57),(R (R Z4148 u53 53) u114 114),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2833⟩,⟨⟨(R u70 Z673 70),Z3882,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R (R Z2141 u44 44) u58 58),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3982,Z931,Z931⟩,(R u96 Z1620 96),Z2424⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R Z552 u44 44),Z3784,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1290,Z4164,Z1290,Z1290⟩,(R u71 Z1993 71),Z2855⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2185,Z3204⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z4004,Z980,Z980⟩,(R u96 Z1637 96),(R u57 Z2496 57)⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨(R u71 Z1148 71),(R (R Z4106 u100 100) u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1820 u44 44) u52 52),Z2753⟩,⟨⟨Z584,Z3825,Z584,Z584⟩,(R Z1319 u122 122),(R u48 Z2025 48),Z2891⟩,⟨⟨(R Z787 u112 112),Z3928,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1490,(R Z2221 u123 123),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z846,Z3948,Z846,Z846⟩,(R u96 Z1522 96),Z2307⟩,⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,(R Z4027 u53 53),Z1037,Z1037⟩,(R u65 Z1682 65),Z2607⟩,⟨⟨Z473,Z3708,Z473,Z473⟩,⟨Z1202,Z4128,Z1202,Z1202⟩,(R Z1903 u69 69),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1385 27),(R u121 Z2098 121),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,(R Z3970 u53 53),Z898,Z898⟩,(R u96 Z1564 96),Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4046,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1718,(R Z2642 u123 123)⟩,⟨⟨(R Z524 u91 91),Z3758,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 Z1252 121),(R Z4152 u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1950 70),Z2837⟩,⟨⟨(R u70 Z679 70),Z3886,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),Z2147,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3415,Z161,Z161⟩,⟨(R Z950 u91 91),Z3988,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1624 96),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3602,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,Z2732⟩,⟨⟨Z563,Z3791,Z563,Z563⟩,(R Z1294 u58 58),(R u71 Z2000 71),Z2859⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3463,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z4008,Z989,Z989⟩,(R u1 Z1644 1),(R u121 Z2525 121)⟩,⟨⟨Z440,Z3653,Z440,Z440⟩,⟨(R u71 Z1155 71),(R Z4110 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1825 u44 44) u52 52),Z2767⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1328 27),(R (R Z2059 u100 100) u112 112),Z2898⟩,⟨⟨(R u1 Z800 1),Z3932,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1502 u32 32),Z2259,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,(R Z3956 u100 100),Z856,Z856⟩,Z1532,Z2315⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,Z1693,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u27 Z480 27),Z3715,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1216,(R Z4133 u114 114),Z1216,Z1216⟩,(R u6 Z1915 6),Z2812⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u121 Z2106 121),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3376,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3974,Z905,Z905⟩,Z1576,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u114 114),(R Z2646 u123 123)⟩,⟨⟨Z528,Z3762,Z528,Z528⟩,⟨Z1269,Z4156,Z1269,Z1269⟩,(R u7 Z1962 7),Z2841⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,Z2158,Z3158⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3425,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z963,Z3994,Z963,Z963⟩,(R u96 Z1628 96),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z409 65),Z3613,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),(R Z4085 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,Z2739⟩,⟨⟨Z569,Z3813,Z569,Z569⟩,Z1300,Z2005,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,(R Z1477 u125 125),Z2203,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3477,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4012,Z998,Z998⟩,(R u1 Z1653 1),(R u121 Z2532 121)⟩,⟨⟨Z450,Z3660,Z450,Z450⟩,⟨Z1170,Z4114,Z1170,Z1170⟩,Z1879,(R Z2776 u53 53)⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,(R u27 Z1339 27),(R u57 Z2067 57),Z2903⟩,⟨⟨Z814,Z3936,Z814,Z814⟩,(R u96 Z1508 96),(R Z2272 u112 112),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3960,Z866,Z866⟩,(R u27 Z1547 27),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3545,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4037,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,Z2623⟩,⟨⟨(R u27 Z490 27),Z3721,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2823⟩,⟨⟨(R u70 Z664 70),Z3878,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),Z2117,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3978,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1616 96),Z2419⟩,⟨⟨(R u1 Z379 1),Z3579,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2691⟩,⟨⟨Z535,Z3778,Z535,Z535⟩,⟨Z1280,(R Z4160 u53 53),Z1280,Z1280⟩,(R u7 Z1974 7),Z2846⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R Z2167 u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3998,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1633 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u100 100),(R Z2748 u125 125)⟩,⟨⟨Z577,Z3820,Z577,Z577⟩,Z1312,Z2017,Z2886⟩,⟨⟨(R Z760 u32 32),Z3922,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,Z2214,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3486,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,(R u1 Z1659 1),Z2551⟩,⟨⟨Z457,Z3666,Z457,Z457⟩,⟨(R Z1189 u32 32),Z4119,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1884,Z2783⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2076 57),Z2908⟩,⟨⟨(R u65 Z828 65),Z3940,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,(R (R (R Z2297 u46 46) u47 47) u61 61),(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3311 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3945,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1518 96),Z2303⟩,⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,(R u65 Z1676 65),(R Z2566 u58 58)⟩,⟨⟨Z468,Z3697,Z468,Z468⟩,⟨Z1196,(R Z4125 u114 114),Z1196,Z1196⟩,Z1895,(R Z2800 u114 114)⟩,⟨⟨(R Z630 u69 69),Z3861,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1379 27),Z2086,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z894 u114 114),Z3967,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1558 u32 32),Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),(R Z4043 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2633⟩,⟨⟨Z507,Z3737,Z507,Z507⟩,⟨(R u57 Z1235 57),(R Z4149 u114 114),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2834⟩,⟨⟨(R u70 Z674 70),Z3883,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),(R (R Z2142 u46 46) u58 58),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3401,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3983,Z937,Z937⟩,(R u96 Z1621 96),Z2425⟩,⟨⟨Z391,Z3596,Z391,Z391⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2727⟩,⟨⟨(R Z553 u44 44),Z3786,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1291 u58 58),Z4165,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1994 71),Z2856⟩,⟨⟨(R u71 Z721 71),Z3907,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,(R Z4005 u53 53),Z981,Z981⟩,(R u96 Z1638 96),(R u57 Z2497 57)⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨(R u71 Z1150 71),(R Z4107 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1821 u44 44),Z2764⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,(R Z1320 u122 122),(R u48 Z2028 48),Z2892⟩,⟨⟨Z792,(R Z3929 u53 53),Z792,Z792⟩,Z1491,(R Z2222 u123 123),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3951,Z847,Z847⟩,(R u96 Z1523 96),Z2309⟩,⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4028,Z1039,Z1039⟩,(R u65 Z1684 65),Z2610⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨(R u96 Z1204 96),Z4129,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1905,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u121 Z2100 121),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z3971,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1569 96),Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4047,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2643⟩,⟨⟨(R Z525 u91 91),Z3759,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u121 Z1260 121),(R Z4153 u53 53),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1951 70),Z2838⟩,⟨⟨Z682,Z3895,Z682,Z682⟩,Z1428,Z2150,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3417,Z162,Z162⟩,⟨Z951,(R Z3991 u100 100),Z951,Z951⟩,(R u96 Z1625 96),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3603,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2733⟩,⟨⟨Z564,Z3792,Z564,Z564⟩,(R Z1295 u58 58),(R u71 Z2002 71),Z2862⟩,⟨⟨(R u71 Z729 71),(R Z3915 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2197,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z4009,Z990,Z990⟩,(R u1 Z1647 1),(R u121 Z2528 121)⟩,⟨⟨Z442,Z3654,Z442,Z442⟩,⟨(R u71 Z1156 71),(R Z4111 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2768⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1330 27),(R (R Z2062 u100 100) u112 112),Z2900⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1503 u32 32),Z2265,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3957,Z858,Z858⟩,Z1534,Z2317⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1695,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4134,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1918 6),Z2813⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1401 u32 32),(R u121 Z2107 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3378,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z3975,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1586 u91 91),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1745 u100 100) u114 114),Z2678⟩,⟨⟨Z529,Z3763,Z529,Z529⟩,⟨Z1274,Z4157,Z1274,Z1274⟩,(R u7 Z1965 7),Z2843⟩,⟨⟨(R u7 Z694 7),Z3899,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),Z2161,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3432,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z972,Z3995,Z972,Z972⟩,(R u96 Z1629 96),(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48)⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z4086,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u100 100),Z2742⟩,⟨⟨Z574,Z3816,Z574,Z574⟩,Z1301,Z2011,(R Z2882 u52 52)⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,(R Z1478 u125 125),Z2205,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3479,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4013,Z999,Z999⟩,(R u1 Z1655 1),(R Z2537 u114 114)⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,⟨Z1176,(R Z4116 u114 114),Z1176,Z1176⟩,Z1880,(R Z2777 u53 53)⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2070 57),Z2904⟩,⟨⟨(R u65 Z821 65),Z3937,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1509 96),(R (R Z2274 u100 100) u112 112),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3961,Z872,Z872⟩,Z1549,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3546,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z4038,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,Z2626⟩,⟨⟨(R u27 Z493 27),Z3722,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4138,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1938 70),Z2824⟩,⟨⟨(R u70 Z667 70),Z3879,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2126,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3979,Z921,Z921⟩,(R u96 Z1617 96),Z2420⟩,⟨⟨(R u1 Z382 1),Z3582,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),(R Z4058 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z538,Z3780,Z538,Z538⟩,⟨Z1281,(R Z4161 u53 53),Z1281,Z1281⟩,(R u7 Z1977 7),Z2847⟩,⟨⟨(R Z709 u47 47),Z3903,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1455,(R Z2168 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3437,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z976 u52 52),(R Z4001 u114 114),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1634 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z424,Z3639,Z424,Z424⟩,⟨(R u71 Z1142 71),(R Z4102 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R Z2750 u125 125)⟩,⟨⟨Z578,Z3821,Z578,Z578⟩,Z1316,(R u48 Z2019 48),Z2887⟩,⟨⟨(R u96 Z768 96),(R Z3925 u114 114),(R u96 Z768 96),(R u96 Z768 96)⟩,Z1486,(R Z2217 u123 123),Z3245⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1661,Z2560⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,⟨Z1190,Z4120,Z1190,Z1190⟩,Z1886,Z2787⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2078 57),Z2909⟩,⟨⟨(R u65 Z830 65),Z3941,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3946,Z840,Z840⟩,(R u96 Z1519 96),Z2304⟩,⟨⟨(R u7 Z296 7),Z3508,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,(R Z4025 u114 114),Z1034,Z1034⟩,(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z469,Z3703,Z469,Z469⟩,⟨(R u96 Z1198 96),Z4126,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1900 u69 69),(R Z2801 u114 114)⟩,⟨⟨(R Z632 u69 69),Z3862,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1383 27),(R u121 Z2093 121),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨(R Z895 u114 114),Z3968,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1562 96),Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4044,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,Z2639⟩,⟨⟨Z513,Z3739,Z513,Z513⟩,⟨(R u121 Z1249 121),(R Z4150 u114 114),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),Z2835⟩,⟨⟨(R u70 Z676 70),Z3884,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3412,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3984,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1622 96),Z2427⟩,⟨⟨(R u65 Z396 65),Z3598,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,(R Z4078 u100 100),Z1105,Z1105⟩,Z1768,Z2729⟩,⟨⟨Z554,Z3787,Z554,Z554⟩,⟨(R Z1292 u58 58),Z4166,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1997 71),Z2857⟩,⟨⟨(R u71 Z723 71),Z3908,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,(R Z4006 u53 53),Z984,Z984⟩,(R u96 Z1639 96),(R u57 Z2502 57)⟩,⟨⟨Z434,Z3651,Z434,Z434⟩,⟨(R u71 Z1152 71),(R (R Z4108 u53 53) u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1823 u44 44) u52 52),Z2765⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,(R Z1321 u122 122),Z2034,Z2896⟩,⟨⟨(R u1 Z795 1),(R Z3930 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2252,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3952,Z849,Z849⟩,Z1525,Z2311⟩,⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,(R u65 Z1685 65),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u27 Z477 27),Z3712,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u96 Z1207 96),Z4130,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1909 6),Z2806⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R u121 Z2102 121),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3972,Z902,Z902⟩,(R u96 Z1570 96),Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4049,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1742 u100 100) u114 114),(R Z2644 u123 123)⟩,⟨⟨(R Z526 u91 91),Z3760,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u121 Z1261 121),Z4154,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2839⟩,⟨⟨Z686,Z3896,Z686,Z686⟩,Z1431,Z2154,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3422,Z163,Z163⟩,⟨Z952,(R Z3992 u100 100),Z952,Z952⟩,(R u96 Z1626 96),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),(R Z4083 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2736⟩,⟨⟨Z566,Z3810,Z566,Z566⟩,Z1297,(R u71 Z2003 71),Z2869⟩,⟨⟨(R u71 Z730 71),(R Z3916 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2198,Z3211⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z4010,Z993,Z993⟩,(R u1 Z1649 1),(R u121 Z2529 121)⟩,⟨⟨Z443,Z3656,Z443,Z443⟩,⟨Z1158,(R Z4112 u100 100),Z1158,Z1158⟩,(R (R Z1875 u5 5) u53 53),Z2770⟩,⟨⟨Z609,Z3831,Z609,Z609⟩,(R u27 Z1334 27),(R (R Z2063 u100 100) u112 112),Z2901⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1504 u32 32),(R (R Z2270 u100 100) u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3958,Z860,Z860⟩,(R u27 Z1545 27),Z2320⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,(R Z2620 u59 59)⟩,⟨⟨(R u27 Z484 27),Z3718,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 Z1223 57),(R Z4135 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2814⟩,⟨⟨(R Z656 u46 46),Z3876,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u96 Z1412 96),(R u121 Z2109 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3380,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3976,Z911,Z911⟩,(R u96 Z1614 96),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3577,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2680⟩,⟨⟨Z532,Z3775,Z532,Z532⟩,⟨Z1275,(R Z4158 u53 53),Z1275,Z1275⟩,(R u7 Z1968 7),Z2844⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R Z2164 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),Z3996,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1631 96),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z412 65),Z3623,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z4087,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u100 100),Z2745⟩,⟨⟨Z575,Z3817,Z575,Z575⟩,Z1303,(R u48 Z2013 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3920,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1479 u125 125),Z2207,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3481,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,(R u1 Z1656 1),Z2547⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,⟨(R Z1184 u32 32),Z4117,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1881,Z2781⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2072 57),Z2906⟩,⟨⟨(R u65 Z824 65),Z3938,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1510 96),(R (R Z2275 u100 100) u112 112),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3962,Z873,Z873⟩,Z1550,(R Z2327 u125 125)⟩,⟨⟨Z315,Z3547,Z315,Z315⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1704,Z2627⟩,⟨⟨Z496,Z3724,Z496,Z496⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4139,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1940 70),(R Z2829 u53 53)⟩,⟨⟨(R u70 Z668 70),Z3880,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3980,Z925,Z925⟩,(R u96 Z1618 96),Z2421⟩,⟨⟨(R u1 Z383 1),Z3586,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z544,Z3782,Z544,Z544⟩,⟨Z1283,Z4162,Z1283,Z1283⟩,(R u71 Z1988 71),Z2849⟩,⟨⟨(R u71 Z714 71),Z3904,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R Z2169 u122 122),Z3198⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3439,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z977 u52 52),(R Z4002 u114 114),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1635 96),Z2488⟩,⟨⟨Z425,Z3641,Z425,Z425⟩,⟨(R u71 Z1144 71),(R Z4103 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,(R Z2751 u125 125)⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,(R Z1317 u122 122),(R u48 Z2022 48),Z2889⟩,⟨⟨(R u96 Z771 96),(R Z3926 u114 114),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,(R Z2219 u123 123),Z3246⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,(R Z4020 u100 100),Z1004,Z1004⟩,(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z460,Z3689,Z460,Z460⟩,⟨(R u96 Z1191 96),Z4121,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1889,Z2788⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,Z1375,(R u57 Z2080 57),Z2910⟩,⟨⟨(R u65 Z832 65),Z3942,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,(R (R (R Z2300 u46 46) u47 47) u61 61),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3947,Z845,Z845⟩,(R u96 Z1520 96),Z2306⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4026,Z1035,Z1035⟩,(R u65 Z1681 65),Z2594⟩,⟨⟨Z472,Z3707,Z472,Z472⟩,⟨(R u96 Z1200 96),(R Z4127 u53 53),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1901 u69 69),(R Z2802 u114 114)⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R u27 Z1384 27),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z896 u114 114),(R Z3969 u53 53),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1563 96),Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z4045,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,(R Z2641 u123 123)⟩,⟨⟨(R Z521 u91 91),Z3756,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1251 121),(R Z4151 u114 114),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),Z2836⟩,⟨⟨(R u70 Z677 70),Z3885,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2144,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3413,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3987,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1623 96),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3599,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,Z1769,Z2730⟩,⟨⟨Z556,Z3789,Z556,Z556⟩,⟨(R Z1293 u58 58),Z4167,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1999 71),Z2858⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R (R Z2194 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3454,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4007,Z986,Z986⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z437,Z3652,Z437,Z437⟩,⟨(R u71 Z1153 71),(R Z4109 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1824 u44 44) u52 52),Z2766⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,(R u27 Z1327 27),Z2040,Z2897⟩,⟨⟨(R u1 Z798 1),Z3931,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2253,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,(R Z3955 u100 100),Z854,Z854⟩,Z1526,Z2313⟩,⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,Z1687,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨Z1212,Z4131,Z1212,Z1212⟩,(R u6 Z1912 6),Z2811⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u121 Z2104 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z3973,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1575,(R Z2376 u112 112)⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u6 Z1077 6),(R Z4051 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1743 u100 100) u114 114),(R Z2645 u123 123)⟩,⟨⟨Z527,Z3761,Z527,Z527⟩,⟨(R Z1263 u91 91),Z4155,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1958,Z2840⟩,⟨⟨(R u7 Z688 7),Z3897,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2156,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z164,Z3424,Z164,Z164⟩,⟨Z953,Z3993,Z953,Z953⟩,(R u96 Z1627 96),(R Z2433 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3611,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1786,Z2738⟩,⟨⟨Z568,Z3811,Z568,Z568⟩,Z1298,(R u71 Z2004 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2201,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z996,Z4011,Z996,Z996⟩,(R u1 Z1650 1),(R u121 Z2531 121)⟩,⟨⟨Z448,Z3658,Z448,Z448⟩,⟨Z1163,Z4113,Z1163,Z1163⟩,(R (R Z1876 u5 5) u53 53),Z2771⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,(R u27 Z1336 27),Z2064,Z2902⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),(R (R Z2271 u100 100) u112 112),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3959,Z863,Z863⟩,(R u27 Z1546 27),(R Z2323 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3524,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),(R Z4036 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,Z2621⟩,⟨⟨(R u27 Z486 27),Z3719,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u57 Z1225 57),Z4136,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2815⟩,⟨⟨(R u70 Z661 70),Z3877,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),Z2112,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3382,Z88,Z88⟩,⟨(R u27 Z913 27),Z3977,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1615 96),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3578,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),(R Z4056 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2682⟩,⟨⟨Z533,Z3776,Z533,Z533⟩,⟨Z1277,(R Z4159 u53 53),Z1277,Z1277⟩,(R u7 Z1971 7),Z2845⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R Z2166 u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z3997,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1632 96),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z417,Z3632,Z417,Z417⟩,⟨(R u7 Z1130 7),Z4088,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1796 u100 100),(R Z2747 u125 125)⟩,⟨⟨Z576,Z3818,Z576,Z576⟩,Z1309,(R u48 Z2016 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3921,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1480 u125 125),Z2211,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3483,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,(R u1 Z1658 1),Z2548⟩,⟨⟨Z454,Z3665,Z454,Z454⟩,⟨(R Z1187 u32 32),(R Z4118 u53 53),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1883,Z2782⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2074 57),Z2907⟩,⟨⟨(R u65 Z826 65),Z3939,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1511 96),Z2276,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,(R Z3965 u114 114),Z876,Z876⟩,(R u27 Z1552 27),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4041 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,Z2630⟩,⟨⟨Z501,Z3733,Z501,Z501⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4147 u114 114),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1941 70),(R Z2830 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3881,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3981,Z928,Z928⟩,(R u96 Z1619 96),Z2422⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R Z551 u44 44),Z3783,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1286,Z4163,Z1286,Z1286⟩,(R u71 Z1991 71),Z2850⟩,⟨⟨(R u71 Z717 71),Z3905,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2170,Z3200⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4003,Z978,Z978⟩,(R u96 Z1636 96),(R u57 Z2490 57)⟩,⟨⟨Z427,Z3642,Z427,Z427⟩,⟨(R u71 Z1146 71),(R Z4104 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,(R Z2752 u125 125)⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,(R Z1318 u122 122),Z2023,Z2890⟩,⟨⟨(R u96 Z777 96),Z3927,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1488,(R Z2220 u123 123),Z3247⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4021,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z463,Z3690,Z463,Z463⟩,⟨Z1193,Z4122,Z1193,Z1193⟩,Z1890,Z2793⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1377 27),(R u57 Z2081 57),Z2911⟩,⟨⟨(R u65 Z834 65),Z3943,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,(R (R Z2301 u46 46) u61 61),(R u96 Z3305 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461110 ok2461110)
