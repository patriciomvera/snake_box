import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 170428463366166) (lf 136355549880548) (lf 3277149)) (node (lf 10537345171) (lf 1679561) (lf 69826572574767) (lf 14362001413)) (node (lf 6375596055) (lf 14966972619) (lf 208915598639164) (lf 10200875032)) (node (lf 129205167055019) (lf 69825364418639) (lf 3293455) (lf 125358956118106))) (node (node (lf 1237127) (lf 8389107771) (lf 1062978719843958954) (lf 3539303)) (node (lf 118207768879251) (lf 1477229061658452038) (lf 1144045712696787118) (lf 12080701492)) (node (lf 123705863954585) (lf 8855378520966094717072) (lf 141304358756543) (lf 14362001448)) (node (lf 129754184655018) (lf 140202699612367) (lf 3424553) (lf 139653278580836))) (node (node (lf 1679517) (lf 516143) (lf 68726792429645) (lf 3473779)) (node (lf 101715631349897) (lf 120410416455883) (lf 8892402629997261095088) (lf 16107233392)) (node (lf 55528894275619) (lf 12617996333166656798742) (lf 141304224751857) (lf 131953475846196)) (node (lf 16040452263) (lf 6778806339) (lf 3359031) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 4094042145) (lf 139104396091565) (lf 3473789)) (node (lf 837756402579759250) (lf 1712333) (lf 3080313) (lf 14362484822)) (node (lf 26940786663461) (lf 51133398278171) (lf 3449251) (lf 15034024008)) (node (lf 483379) (lf 1603340847750594596) (lf 3547567) (lf 483379)))) (node (node (node (lf 1335443) (lf 16644513944) (lf 1925227) (lf 3342687)) (node (lf 1286297) (lf 1630279) (lf 8523735119) (lf 15704342533)) (node (lf 12819112095) (lf 16040845519) (lf 2097405) (lf 117657945423896)) (node (lf 1417261) (lf 123710025195735) (lf 3490073) (lf 138553095848026))) (node (node (lf 79791760533807327459983364) (lf 68723570860061) (lf 68727060930667) (lf 3342701)) (node (lf 1253401) (lf 12101460473106039095304) (lf 1657386792662171696) (lf 13422878792)) (node (lf 2617548835) (lf 5839151123) (lf 140203773386943) (lf 15704342568)) (node (lf 7449485359) (lf 8265145767599913156766) (lf 3162411) (lf 139653681234026))) (node (node (lf 253959) (lf 8523341855) (lf 139104396091627) (lf 3408249)) (node (lf 50031738740763) (lf 120410416439491) (lf 811091) (lf 16912539772)) (node (lf 55528894341157) (lf 135254830145686) (lf 1157564759124410608) (lf 109963645616186)) (node (lf 3288719401) (lf 811043) (lf 3506487) (lf 3288719401))) (node (node (lf 663569) (lf 175926021586976) (lf 9298240007368016167084) (lf 3408255)) (node (lf 4093911069) (lf 5436465223) (lf 141303956300009) (lf 15301640209)) (node (lf 1333091880732491784) (lf 14899962010) (lf 3383707) (lf 136352864600136)) (node (lf 1482805) (lf 15906709733) (lf 3457353) (lf 1482805)))) (node (node (node (lf 73733) (lf 11584834534455803985946) (lf 13355938164705535475754) (lf 3424613)) (node (lf 1237015) (lf 5839069255) (lf 132507192090831) (lf 17046683653)) (node (lf 14966579355) (lf 12396576851988690042896) (lf 210015244632126) (lf 128653061865496)) (node (lf 3288703013) (lf 123710025162959) (lf 3211553) (lf 16107962480))) (node (node (lf 368645) (lf 8389107757) (lf 59930565189709) (lf 3375473)) (node (lf 10330573015638421454856) (lf 15638077641) (lf 132507192074449) (lf 14630838362)) (node (lf 3422871587) (lf 52232775721031) (lf 1153061708313116862) (lf 17046683688)) (node (lf 4228243495) (lf 123709957996704) (lf 3178801) (lf 138555109113976))) (node (node (lf 1433745) (lf 8523341871) (lf 130307900350669) (lf 3506553)) (node (lf 120407194837147) (lf 981897982156300482) (lf 2023651) (lf 327697)) (node (lf 2751782947) (lf 66526426882121) (lf 1157563659344281824) (lf 125356808634426)) (node (lf 7583703081) (lf 15369789603) (lf 3440955) (lf 7583703081))) (node (node (lf 1712273) (lf 1630403) (lf 1957999) (lf 57349)) (node (lf 1286299) (lf 6375989319) (lf 140754200477928) (lf 16107044881)) (node (lf 10994736874783114616866) (lf 68725718605853) (lf 3244301) (lf 15034138710)) (node (lf 169328347856932) (lf 196819964149830) (lf 3211601) (lf 169328347856932)))) (node (node (node (lf 188423) (lf 12752216218) (lf 129207851638955) (lf 3408231)) (node (lf 5838675991) (lf 118211393167559) (lf 140203773485263) (lf 10201653272)) (node (lf 1318945) (lf 123709085556937) (lf 141304358953199) (lf 139648178307096)) (node (lf 7315365933) (lf 140202833862815) (lf 3227941) (lf 128658162139236))) (node (node (lf 9887797121271134814212) (lf 1564735) (lf 68727060930661) (lf 3482023)) (node (lf 101715631349911) (lf 58829979623499) (lf 141303419314385) (lf 15301927012)) (node (lf 15235113123) (lf 52232641372183) (lf 141304359002337) (lf 119858847760436)) (node (lf 12819243183) (lf 140752589553824) (lf 3391797) (lf 12819243183))) (node (node (lf 1695879) (lf 105015844126878) (lf 139104396091621) (lf 3375485)) (node (lf 102815008776339) (lf 7315628109) (lf 17114783959) (lf 12482723857)) (node (lf 319523) (lf 1794139) (lf 3219847) (lf 138550948364346)) (node (lf 131953275027600) (lf 1876069) (lf 3408193) (lf 131953275027600))) (node (node (lf 10109185075051814371347) (lf 15235342531) (lf 8523751535) (lf 327685)) (node (lf 4228128799) (lf 14027448519) (lf 2072701) (lf 16912449553)) (node (lf 129204227498147) (lf 69825364451415) (lf 3162383) (lf 136353804124246)) (node (lf 4228177943) (lf 136905372803301) (lf 3424599) (lf 4228177943))))) (node (node (node (node (lf 1204359) (lf 136901614280857) (lf 131957033566408) (lf 3162463)) (node (lf 1253523) (lf 1876169) (lf 8523735147) (lf 14630469637)) (node (lf 6375858207) (lf 16040714443) (lf 1711436585126035516) (lf 98966247473176)) (node (lf 129205167022243) (lf 69825364418591) (lf 3326223) (lf 128657491050586))) (node (node (lf 1368199) (lf 33539064504365) (lf 1071985919098699946) (lf 3359083)) (node (lf 118208171532435) (lf 12101460473106039095304) (lf 1974385) (lf 12482723847)) (node (lf 123705863938201) (lf 8855446076609906966672) (lf 140204310388959) (lf 14630469672)) (node (lf 1433647) (lf 140202699612319) (lf 3457321) (lf 131957099724906))) (node (node (lf 1679533) (lf 516127) (lf 68726792429613) (lf 3539315)) (node (lf 828750302635278472) (lf 129206509478091) (lf 9445818464107209818288) (lf 16643981319)) (node (lf 29140078370853) (lf 12617996332616565440534) (lf 141304224751841) (lf 136351522422836)) (node (lf 16040583343) (lf 6778806307) (lf 3408183) (lf 16040583343))) (node (node (lf 139273) (lf 1441185969645944864) (lf 139104127590605) (lf 3539325)) (node (lf 981871590655615122) (lf 15906513101) (lf 25233924184) (lf 14630920282)) (node (lf 1333091880732508196) (lf 52232909905947) (lf 3482023) (lf 125357748158536)) (node (lf 417827) (lf 195720318328868) (lf 3359043) (lf 417827)))) (node (node (node (lf 1597587) (lf 1531963) (lf 61030211084331) (lf 3514795)) (node (lf 1482905) (lf 47833655337027) (lf 8523735087) (lf 16107044869)) (node (lf 14966595743) (lf 1712209) (lf 2072812) (lf 119856968712216)) (node (lf 3288703019) (lf 123710025195727) (lf 3522841) (lf 139652607492186))) (node (node (lf 83572548509830) (lf 4094074925) (lf 62129722712141) (lf 3162479)) (node (lf 48930482233367) (lf 1477229061658451976) (lf 1657386792661942320) (lf 14362001415)) (node (lf 2885984291) (lf 6107586627) (lf 1153061708850118878) (lf 16107044904)) (node (lf 3154468903) (lf 9371954918371161129118) (lf 3195179) (lf 136355548954736))) (node (node (lf 385055) (lf 4228341807) (lf 132507057873101) (lf 3424633)) (node (lf 50031738707987) (lf 129206509461699) (lf 811059) (lf 17046683655)) (node (lf 88253503491431971867082756) (lf 135254360244374) (lf 1157564759124410592) (lf 117660227125306)) (node (lf 7583703087) (lf 7181459523) (lf 3522871) (lf 7583703087))) (node (node (lf 1187977) (lf 175925887369248) (lf 8855504637150434525356) (lf 3441023)) (node (lf 6241394717) (lf 6376005711) (lf 141303956299961) (lf 15302008932)) (node (lf 1400875) (lf 14698496154) (lf 3178761) (lf 138551887888456)) (node (lf 33538661834789) (lf 129757943210210) (lf 3490121) (lf 33538661834789)))) (node (node (node (lf 303109) (lf 11584825526706189451290) (lf 130307900137643) (lf 3457381)) (node (lf 1677910035) (lf 5839052867) (lf 132507192090799) (lf 1105937)) (node (lf 12819095703) (lf 12396716465226540220432) (lf 210015244501054) (lf 131951596797976)) (node (lf 4094042157) (lf 140202833862871) (lf 3277089) (lf 16644833400))) (node (node (lf 630789) (lf 8389107741) (lf 59930565189677) (lf 3408241)) (node (lf 1261056276323049480) (lf 15638012041) (lf 132507192074417) (lf 1835015)) (node (lf 6644129827) (lf 48934106488855) (lf 1148553160883421374) (lf 102266661453876)) (node (lf 7449468967) (lf 140752589668512) (lf 3211569) (lf 139654620758136))) (node (node (lf 1695889) (lf 8523341855) (lf 130307900350637) (lf 3539321)) (node (lf 102814874558611) (lf 1053955576194228418) (lf 2015458) (lf 1187880)) (node (lf 3154452519) (lf 48934106505241) (lf 3162371) (lf 128655343566906)) (node (lf 91882494582086001678942224) (lf 15772442819) (lf 3522875) (lf 91882494582086001678942224))) (node (node (lf 1204243) (lf 1663171) (lf 7584211051) (lf 1105925)) (node (lf 1319069) (lf 7449731143) (lf 140754200477880) (lf 16107315312)) (node (lf 102816082665643) (lf 1567303803656044572) (lf 3260685) (lf 125358687682646)) (node (lf 169328817643556) (lf 196819964149798) (lf 3342673) (lf 169328817643556)))) (node (node (node (lf 319495) (lf 12550750362) (lf 1071986469458690250) (lf 3424615)) (node (lf 2080563219) (lf 927851487757353094) (lf 140203773485231) (lf 327687)) (node (lf 2214846489) (lf 132506252353741) (lf 141304358953183) (lf 12080021544)) (node (lf 11879686315) (lf 122610245099727) (lf 3309861) (lf 131956697071716))) (node (node (lf 1417361) (lf 516155) (lf 62129722662957) (lf 3359091)) (node (lf 10805780617) (lf 58829979639883) (lf 141303419314353) (lf 15704342535)) (node (lf 124256223805603) (lf 12617996333166656897094) (lf 141304358969585) (lf 15033860148)) (node (lf 12819226795) (lf 1859683) (lf 3424565) (lf 12819226795))) (node (node (lf 1433759) (lf 139650795946142) (lf 132507057823949) (lf 3391869)) (node (lf 120407194820755) (lf 14027432139) (lf 139654621749462) (lf 13422362641)) (node (lf 385063) (lf 52233044189267) (lf 3227907) (lf 139650460008506)) (node (lf 434227) (lf 195720318328930) (lf 3440961) (lf 434227))) (node (node (lf 1237139) (lf 1646787) (lf 7584211023) (lf 12080021509)) (node (lf 6375612447) (lf 14966989007) (lf 68726792364093) (lf 16912621692)) (node (lf 129205167038635) (lf 52232909938719) (lf 3211535) (lf 138552827412566)) (node (lf 170428463464486) (lf 132506789388489) (lf 3473751) (lf 170428463464486))))) (node (node (node (node (lf 1335431) (lf 12416614552) (lf 136355080077512) (lf 3211615)) (node (lf 1286291) (lf 1876173) (lf 7449960527) (lf 1835013)) (node (lf 10805829787) (lf 14966972615) (lf 17181941996) (lf 102264782405656)) (node (lf 837765199746654370) (lf 12913148743045081579550) (lf 3391763) (lf 131956025983066))) (node (node (lf 1630343) (lf 68723570860085) (lf 1941613) (lf 3391851)) (node (lf 711652314142883974) (lf 1477224663142154248) (lf 62129856946225) (lf 12483354682)) (node (lf 725166411895472272) (lf 6107619411) (lf 140204310388927) (lf 1835048)) (node (lf 3288719399) (lf 140202699579599) (lf 3506473) (lf 136355146301546))) (node (node (lf 112161730035856) (lf 1040447) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 1269787) (lf 129206375243971) (lf 9445818464106941382832) (lf 16644104312)) (node (lf 55528357437477) (lf 135254830145734) (lf 141304224686305) (lf 138550545711156)) (node (lf 8781505959783715651750) (lf 876643) (lf 3424567) (lf 8781505959783715651750))) (node (node (lf 270353) (lf 175926021685296) (lf 139104127590573) (lf 3359103)) (node (lf 1286173) (lf 1941709) (lf 25233924184) (lf 1835025)) (node (lf 1333088032240467976) (lf 122610245001371) (lf 3514795) (lf 128656283091016)) (node (lf 417811) (lf 15638241507) (lf 3457347) (lf 417811)))) (node (node (node (lf 1597603) (lf 11584834534455804051498) (lf 59930565173291) (lf 3375461)) (node (lf 1482909) (lf 4899528771) (lf 110621361578709332567638062) (lf 16643981317)) (node (lf 10671579287) (lf 62127843434569) (lf 2089087) (lf 15033630744)) (node (lf 3020251173) (lf 140202833862875) (lf 3195163) (lf 15302656100))) (node (node (lf 109960827576454) (lf 4094074909) (lf 62129722712109) (lf 3285391)) (node (lf 1261056276323049494) (lf 15638012103) (lf 1657386792527724592) (lf 14362402902)) (node (lf 3422855203) (lf 6107586579) (lf 1153061708850118846) (lf 16643981352)) (node (lf 4228243499) (lf 9371954918370892693662) (lf 3244331) (lf 138554572243056))) (node (node (lf 9961593105864873607174) (lf 8523341883) (lf 132507057873069) (lf 3449251)) (node (lf 10404368998033204142098) (lf 129207314800843) (lf 679987) (lf 17046757502)) (node (lf 88255274378863047984037892) (lf 1108007568553853078) (lf 1157564759124345056) (lf 119859250413626)) (node (lf 3288703017) (lf 15772459235) (lf 3359035) (lf 3288703017))) (node (node (lf 1319057) (lf 1597507) (lf 9298240007368015970476) (lf 3473791)) (node (lf 6241624093) (lf 7449747535) (lf 136905775456441) (lf 15704342545)) (node (lf 58827831861283) (lf 122060489179290) (lf 3178765) (lf 139651399532616)) (node (lf 1387141674136125476) (lf 7449894951) (lf 3195211) (lf 1387141674136125476)))) (node (node (node (lf 1105927) (lf 105015911211163) (lf 131407411962059) (lf 3539301)) (node (lf 2080579607) (lf 5839118407) (lf 140203907735759) (lf 1187975)) (node (lf 14966579351) (lf 123709085573321) (lf 1720444884026638398) (lf 136349643374616)) (node (lf 7315267629) (lf 123710025162911) (lf 3359011) (lf 16913268860))) (node (node (lf 368669) (lf 68723570810925) (lf 68726792478797) (lf 3441009)) (node (lf 10805780631) (lf 1044949476249747592) (lf 141303419347177) (lf 1835143)) (node (lf 87650737709102135901454371) (lf 52232641470487) (lf 141304359002361) (lf 109963242962996)) (node (lf 7449600047) (lf 1153045214564843680) (lf 3309873) (lf 139654889193596))) (node (node (lf 1302663) (lf 140200551866543) (lf 139104127639757) (lf 3187075)) (node (lf 120407060603027) (lf 1679437) (lf 17114800375) (lf 12080021521)) (node (lf 3154452519) (lf 66526426882073) (lf 3187075) (lf 131953878499386)) (node (lf 132503030849709) (lf 15772442787) (lf 3350935) (lf 132503030849709))) (node (node (lf 3422740499) (lf 1859779) (lf 69826572574827) (lf 139269)) (node (lf 1302559) (lf 7449862223) (lf 136905708339384) (lf 16643981329)) (node (lf 129204361732267) (lf 1826911) (lf 3293453) (lf 128657222615126)) (node (lf 1507509) (lf 196819158614054) (lf 3359063) (lf 1507509)))) (node (node (node (lf 581639) (lf 104466155389082) (lf 1071986469458690218) (lf 3457383)) (node (lf 5838659603) (lf 963883583311200390) (lf 1080995317913600174) (lf 1105960)) (node (lf 2214830105) (lf 132506252353737) (lf 141304358953151) (lf 12482723880)) (node (lf 15906218155) (lf 140202699612375) (lf 3375401) (lf 136354743648356))) (node (node (lf 1679505) (lf 4228341791) (lf 68727060930637) (lf 3391859)) (node (lf 12416458905) (lf 58829979607107) (lf 9445818464107210014928) (lf 15704580202)) (node (lf 29139809902627) (lf 12617996333166656897046) (lf 141304358969569) (lf 125356405981236)) (node (lf 16040452267) (lf 827491) (lf 3473717) (lf 16040452267))) (node (node (lf 1695903) (lf 4228358193) (lf 132507057823917) (lf 3416479)) (node (lf 120409073901723) (lf 1679563) (lf 2039929) (lf 13422960712)) (node (lf 11208507526) (lf 52233044189259) (lf 3350935) (lf 117661166649416)) (node (lf 3959857203) (lf 1603340847750594596) (lf 3473729) (lf 3959857203))) (node (node (lf 1269907) (lf 1679555) (lf 7584210991) (lf 12482723845)) (node (lf 6375596059) (lf 16040730831) (lf 208915598770268) (lf 17046683665)) (node (lf 102816082649251) (lf 69825364451407) (lf 3244303) (lf 139652339056726)) (node (lf 170428463464470) (lf 136904835899593) (lf 3490135) (lf 170428463464470))))) (node (node (node (node (lf 1597575) (lf 16644513972) (lf 136355549880520) (lf 3318163)) (node (lf 1482899) (lf 125358017413314) (lf 7449960495) (lf 15301640197)) (node (lf 10805829783) (lf 16040714439) (lf 17181941996) (lf 109961363914776)) (node (lf 1053937981860438178) (lf 12913288357382577569822) (lf 3375385) (lf 136354072559706))) (node (node (lf 40134926082057) (lf 68723570860077) (lf 62129722712165) (lf 3309933)) (node (lf 963857191810515078) (lf 1477229061188665352) (lf 1657386792662171728) (lf 13422362631)) (node (lf 1008894837821505680) (lf 5839151171) (lf 140204310257855) (lf 15301640232)) (node (lf 4228259887) (lf 140202699579551) (lf 3522857) (lf 138554169589866))) (node (node (lf 253969) (lf 8523341871) (lf 132507057873125) (lf 3375481)) (node (lf 50031738724379) (lf 129207314784459) (lf 9445818463007429755056) (lf 16912449543)) (node (lf 55528894308389) (lf 122060220711062) (lf 141303956250849) (lf 139650057355316)) (node (lf 1450033) (lf 811075) (lf 3473719) (lf 1450033))) (node (node (lf 401425) (lf 175926021685280) (lf 9298240007368016167116) (lf 3383707)) (node (lf 6241361947) (lf 1695823) (lf 25233924184) (lf 1835153)) (node (lf 1333091880732508168) (lf 14899962058) (lf 3547567) (lf 131954818023496)) (node (lf 3959840787) (lf 15906676963) (lf 3375433) (lf 3959840787)))) (node (node (node (lf 106663500726406) (lf 11584834534455804051482) (lf 13355938164705535475786) (lf 3391845)) (node (lf 98966516727954) (lf 5302198343) (lf 140203907735787) (lf 16912449541)) (node (lf 12819095707) (lf 62127843418185) (lf 210015244632158) (lf 125354526933016)) (node (lf 7315234859) (lf 123710025195679) (lf 3178785) (lf 15705309290))) (node (node (lf 237585) (lf 8389107765) (lf 68726792478821) (lf 3309935)) (node (lf 1261056275853262856) (lf 128107132035271) (lf 141303419363561) (lf 14630469639)) (node (lf 2886000675) (lf 1761367) (lf 1153061708849987774) (lf 16912449576)) (node (lf 7449468971) (lf 140752589668560) (lf 3309867) (lf 139654083887216))) (node (node (lf 1302673) (lf 69823216705583) (lf 139104127639781) (lf 3473785)) (node (lf 102815008792731) (lf 129207314768067) (lf 203416228479026) (lf 10201735192)) (node (lf 1368103) (lf 1108007568553853078) (lf 1157564758855909600) (lf 15033909306)) (node (lf 7583703085) (lf 15369789635) (lf 3391803) (lf 7583703085))) (node (node (lf 1450129) (lf 11880144581317376917571) (lf 9298240007367613317292) (lf 3539327)) (node (lf 10805813403) (lf 7449731147) (lf 141303956185273) (lf 15704662122)) (node (lf 10994520702001000833058) (lf 68725718605901) (lf 3195149) (lf 119861129461846)) (node (lf 169328817643570) (lf 6644359207) (lf 3178833) (lf 169328817643570)))) (node (node (node (lf 73735) (lf 12752216234) (lf 131407411765419) (lf 3359079)) (node (lf 47830836387863) (lf 118210990497987) (lf 140203907735727) (lf 10200743943)) (node (lf 14966841503) (lf 132506252353743) (lf 1720444884026638398) (lf 138548666662936)) (node (lf 4094009381) (lf 140202833862863) (lf 3178789) (lf 17047486590))) (node (node (lf 630829) (lf 68723570810909) (lf 68726792478765) (lf 3457393)) (node (lf 12416393367) (lf 1663051) (lf 141303419347153) (lf 15301640199)) (node (lf 11476983971) (lf 47834326425623) (lf 141304359002353) (lf 117659824472116)) (node (lf 11879702699) (lf 1153045214564843680) (lf 3375413) (lf 11879702699))) (node (node (lf 1433735) (lf 140200551866527) (lf 139104127639725) (lf 3219847)) (node (lf 120409073885339) (lf 6241787981) (lf 16712130775) (lf 12080783412)) (node (lf 335911) (lf 66526426767385) (lf 3195139) (lf 136351925076026)) (node (lf 97318457409680) (lf 1053967672365564066) (lf 3375425) (lf 97318457409680))) (node (node (lf 5570224147) (lf 13624729795) (lf 62129856929839) (lf 10200743941)) (node (lf 2214846487) (lf 14027448523) (lf 140754200363192) (lf 16644186232)) (node (lf 102815948431523) (lf 52232909938767) (lf 3326221) (lf 131955757547606)) (node (lf 3422871575) (lf 196819963920422) (lf 3408215) (lf 3422871575)))) (node (node (node (lf 1122439) (lf 4094124085) (lf 1071986469458493610) (lf 3506535)) (node (lf 5838725143) (lf 1646665) (lf 1144046262788145326) (lf 12080021511)) (node (lf 10625473221738958618640) (lf 8265082710607389065360) (lf 141304358887647) (lf 13422362664)) (node (lf 15906250925) (lf 122610245099679) (lf 3408169) (lf 138553766936676))) (node (node (lf 1417373) (lf 8523341883) (lf 68727060930605) (lf 3424627)) (node (lf 12416393353) (lf 12175328519692063703115) (lf 9445818464107210014896) (lf 16107044871)) (node (lf 55528088969251) (lf 12617969311018801217558) (lf 141304358904033) (lf 128654940913716)) (node (lf 12819226791) (lf 7181475939) (lf 3522869) (lf 12819226791))) (node (node (lf 1695919) (lf 4228259873) (lf 139104396091597) (lf 3441021)) (node (lf 120409073868947) (lf 15906480331) (lf 25233924184) (lf 14362001425)) (node (lf 11678310534) (lf 52233044189211) (lf 3416479) (lf 119860189937736)) (node (lf 3557187619) (lf 195719848542244) (lf 3522881) (lf 3557187619))) (node (node (lf 10403111059) (lf 1876163) (lf 69826572574799) (lf 13422362629)) (node (lf 4228112407) (lf 13893198023) (lf 208915598770236) (lf 17046839422)) (node (lf 129204361715875) (lf 69825364451359) (lf 3260687) (lf 15034171482)) (node (lf 170427658059798) (lf 136905372803273) (lf 3539287) (lf 170427658059798))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1876148833b0bf618e430e83f091af10a427e48d581be0db420c821a8c47188c20848d389b20d22468c42507d5233e1128500919b192427048cb89ae13ca325c3750ad1183e27084390c9515a62b4860e91930ef444048c78cca18c63338630918b127c20d48c38c961382460c8530cbd22fe23983c507e122f61ea84d29177076c0f6420987261b9a103c2070116082245cc8a709a522de0a3880a916b10941ed48b382ae0fca419c157099e0fcc419863c916307ec457c66b0b8b19342e248ad8cd622ae326861a915317f430585c8914f002400583d6914b07440b348a38bce191a450c1d10951227e41a81fc913b11d4287489b8fda0f7244cc099067915a62b486650ce9225e1df83dc8bbf14dc28245678ace177a44ac48307e1224e0a386d2912307840fe47bb8f761842447c64909cd223624183f2911707ec0b0826491130c9c2aa48878a8a1412442c4250a15220e21784fe9103055c1fa45c18b82199c2c3487f877e109c1ed45578cae155a2b7c56f00991f560ed81fc8f7b120c43a456d8ada00e2325c7bd0c95157e2af865b0f8515562aa87d490fb0a4419d487b845e1402412c5690cca1f1a2dfc5bf104a138243cc66b10a2137a2f4c6390bd121de344842f0d0d21d612285108b73080c2794589904619622b1c5630cf6004c33c81db03e216e42af859f0b1121a624787f48b13004c0088588905f16f40f94675848a144a338c815067517e632685f88bcf199c2fa458982ae05922c1c80d0c1915961fc88488ac700cc04586768067026401942a3878a02ce14883f081570f3426940338bce1a340558091012a0a8c340858309b21a441228681006619d400884e30ce2191c32786510af215a42b185650aaa19942f485890bde144428980b308f212241ba81190d161a141898347076e0a2418e8868904b159c32946038caa180a2c1c6810d0a160c41686908b07138c3428681048a20ba151c5e70d1a0254055809105461a3c27186470ad2199434285390a8a1a44345855d848a216a2a4c60905eb01342ae85828547004434684e30ca215942c480b30d0a046432785630bd2191c2b4866509f21a04019867510761a442a4824509462094289837505ea0d1c14486710af215542f78313054619fc18e83b08bcf02642f3485d844a083a424c4610d0d179e42486810156024426b834906960dd4342882d0d22091414485e6908b09c414d45e7802221142f3867e908b19e40ab8844909321741228848909b1224287484990ba1a0426b80ab01220d241a583750512212433f80110bcf144c33285690bce0a9a424c3750026144c33285690c1a1a142a185470d1e1a2c141868707c30ef421c83e081570264055456181be0872055c8490d1a0244340884d0d220914048884d0d221a141ab867f0156138432385690cca144423c868b063a1582439c51310e319942b4860f8c8e13822d3c5670b4d158627086470c92192c2b4855f0ac2199430785db0a221184134847109061a1c0e3868907f6111c26045a18c9a168242bc8230c19212634084d710e2212411c82450d2214bc1c9868490930244424884d0d212126048884910ad21c60558871048a217642e869090e3004c00886790d0a151c34581d104d2176c2b085a102d11186009881a88bf117c230486f8f7616ea436c3bd07e121ae1de83f490d30a8c33f48678bb2219632e85b890c71974307446188c20112430c7cd0b39217e305858890bb14f4342484589e20ffc422868b10b711e4288485987fe13c242bc4d706920dd428988458026004433285690b3a211242ac5c10cce175a429c4e110a31584325484d89b22132427c51305ea1442426c82d0d09212e26b83488b1b195c2c6484982ae19e2423c5690cca144a422c1650cf1210e11085008b47158c2d148418a72142241fc4cf0b6e199c31d483d88ca011241dc4d9105920e62808649106f197432d48358f9a16da419c55f0c3120c61ba834890570e7c1a746718cea19c427186470ad21994289851105ea20aa417c6470ad219941a483750726144c348482d87260d22415c48b009920a62b385be904b14fc27188250d21209e1ef85bd8c2616f2412c5110c8e208e333866490432034323481f8c96193431a481d851e0fc240dc3bd07bd206610685cd8ad217322f5c5650bd5205e2278506902b17e4326866a90270c941bb829506751fae3f585b89023151c278480f83ba08940f6480d8cce185a405c3bd07b9202626a853d09e5201e0ed88058cca15a4401c5b703dd20061f587ff85ca117402247f7860e1fda3fec18308451fee1df842708211fe61df842f081d188e32c86670c451fde0e180608feb135429d852a85bf0b7c0ce80448fe70b7c1b547f182c6185c333859c8fdf0f4426947ed8c1e1fae32e86488fd3027c04e87e28fcf171c3f2c6390c391f8e0ac815b0f831f0400047e189b2095c1d385328fbf086408b83688c27158c30947dd813207f23edc15703f51f6612b82188a4f149c269457b837e04ea2b7c57b0ab300e42ac856e8faf11cc1f947d58aa600023e9c0010072154c32a856c8fa307ec3e7c6470f9b199c2e0445588ae115402247cb859a1f261d083668f8f093428847c588721f0e11784fe8f8301342ab86570af51efe2bd804c8f7b13f43ddc5610cbd1ee613a827308351ede3b883510ec1) (q (ReplayFast.packedGroup 6 0x18341ee416980c6019c0b449d9818a0da24ebc3fd09e127561ea81790839274e04c87008047001c001802293a3009c0b349cf828e16fc48a49cd860224624e5c3c90f81272623c87908447077411149c788f21f1a4e2c3750122212a4e1c4830a210f2e1e585e113830cb400049bf89ae13c24dec86307bd26ee23a87c6904b138441286469373120c3e343cb879626de19585e0936b05540a887c09367120c47b49b185c20c7a4d7c72d13421eaa111c2230287050c0f649ad82ae22324d5c01303e126a62b3866e934f0f3422783ea934b055c4c749a387f20faa4d0c1d104c9267e12681fc933b21c4464488f8bc2223a4cdc3250efd222e0ee88c90cd619bc2dd85c50ace08fc10f888b12292666464866b03c21612371c0cb0fa517f63718007000600142fe499783a2199a177c2ef0f7d26562f0866893270ef42f0469d843e1a724c8c7970efe0de43b8498f83c207ea4c6c175083d262e17d8305056926264bc82790695261e11d822104c926163a9823b041d260e1428044930306f40e0813a92ff060c225841c92fb112c20d497b80be0c042118673030925e60128021069522361e2888c92e325c44bbc7a9085e1e824bac473081d25ce08880e092e31ea44b587a092df0ef421783da92db0884441496b877e0f6a360c6c10f4610bc3cd48c9849a144a437c7a111921cc242ac309093e016c1d646cd80b201541d646c987a6134a362c6bd0f2501ae239878e805b01ac01646c1885210e43cc46bd8ee20d5438646b984e609f435446b5844a10e4352886f09fd1ac61de86ad82ae17841fa8337866e07fa354c41b0ce611ba352c147101d1a8616782c7050d1a760ee8699828e07b234ac23b04c91a4e1fe84f48ce7106c0ce84228ccf078411d815703f6197642a82648caf1ee41e6828505a2106a030c145101500a603180170051001e0038060800b0014030400380060182007c6c1001d1956356800e8c9b1b2400746458d6a003a321c6c5001d1906366800e8c7f1af4007463d8d52003a31dc6a1001d18e634c800e8c5b1ae4007460b8d3a003a303c6a5001d17f6358800e8bdb1a5400745e58d26003a02bc057001d015602a800e804b009400740238046003a00fc01f001d005600a800e8bab19cc007405980b2003a010c021001d00e62ea8038809b181c02645738c5a15ca2adc62d0ab5000632280008b3319142cc45e38cae17b22d5c6570b5516a632a85a88b0b19342c245e18cba18f203cc65d00f1173e32e85ce8b03199c2c045778cce15da09ac6670269174e2f085d28b1717842c545958c1617f2137c63904dd133e32184ce8b0b18fc26745818c76133a2bfc641099d09be2f2826e8aef178c13741358b2a04d203cc58500f101362c0804c8ae715fc02640398aee00e22b8c5710071156e2b980388003156c00047fd87aa1ff2498c3511261160e1de85828fd300643f447e380361f8a2a9c0130aa5249e1de8926854711cc15141d380ce074a08fc065023d052e009814a829b004c0a6431180d20c42014c01100510c4e0348312926b135c49a42e380e20b8a422c02510890a76012829c8537009414d402d803e00b218fc071063d0c8e0388322864301c419041d780de075a0ecc06f03b1049603681248057007c01547f7804a1fda052c0210149057e011815e814f0084053412780da049a0aec02302b9246616e89188aa70ef41e383c9000205342a986550b2d25a61e6845107d5259e166836692cb231c2884963859a106a4aec95d09c525860f685bb8c9a16ea312c65d0c49257e26a852c92bb196c324495b82220862225c44b089a01124acc17b042d15e62bc804c92af06740c3495589b20e4c2974953846e14020dac1b5036607ea4a8c23703dd15d601c86070ae9253e1bc83250675253621484fe88d311a425345578aae00024a5c4cd113104de09b82168cb7197432d84fe929311c4299494782b20f241f949458906143a4a1c183042d250626b84f4927f0e74299493d9042137a318c93d07e1185e3188616927b132419f493b895211a627f88370c65119e233804308d124e61de847907e5186e326861b07e524de020803f08d524d60898933822e0d22498c29109be228c1a0438384a60e0c289492f81320d4c19f492d87ee24ae30d864d0cd61442494c7250f221e5c3a781d1047e09923f5c7eb03d9249e270882107e92496110875285c70b8c18f492383c208ec0fd463d8c7a133a488c15712220fc2490c49704aa14b248fc4d710b1246e0a3891b116d247636280608af319542bc491b8b7a07b248cc27305a5160e1f8858307b5245e2a8852a8c571954315491583ba07b2489c8f5067524463f381fa921f076c3ee490d89aa14ec278490b885e13f2256c1d10959242627484d2920f0ef421c83da920b0744255490389aa14aa480c183043517d633385f5067d23fe2a386e68c23193430848fd83b621ec47dc65f0b8a07f22e5c5e10b9523e623c88f790e2143a47ac7e50bf518de33686390c6e1b4e36984a891e722b428748f188f2143a332c6670cca1572477c35709cd23b6460884291d719b425588e98c7218da473c4d90689239626c84d291c70a0c36e445988b2177a470c4d90a55237e213889691bb11e414886710a1d07e60fc83f691b707f43f481fa8afb15f402648d985220cfa369c1d10da5) (ReplayFast.packedGroup 6 0x160432c48d186020daa44bc149112d1f5e22984510089167e0ab83c703fe0274000458b867e23d41fa425f82ae02641488027125e17ec2ff85a30b16172c0b380b104be08022b5c293052a1f02040c4eb0a1202022afc5cb099d020627684d10ad61e84468856b0f421ed40ed84d70efa13b426886ff0dfa1b2c3488a3f0f5e157c2cf85c30c3218cc51b873102ae08bc0e881ff03f61f5c33381630952027404f823904821d6c09e847b042e0fac4b489430f7e06742ab804504da02043204a378abe170c0ed84d70efa1c6404c8a368abf157c3da4a3f8ad61e843da81db09ae1df427684d1147e1db4148873102ae29145208618948b0fd41e287a91487111c1f54a41845e26ba51fc56b05061e822b5c4d70ad61df251ec31d056928ee138829c8ad70ef41ec81db0dfa1b2c3988157028e206c3068615101a1f342d3886f07e607fc0b28291052a06d404f80990ad528e60ce821a946f07fc0ab8730946b076c117891a946708844cb481f894e207c27041ab835604bc0b74a2f87760f6a47dc24503b623ec3e14a2b9142218c3194a29848615e22f9c4ff09fa08cc11882d70be5288e30885bb07ba132c0f646a194061a841b5410b8216049248aca2b07b520f63738005000619122f7c235088613fa188c3c303be1782081c439077a11e4517851102060fc430c88ab106e18d427f825d0951040e1de8439144611e4517850f05e220f400e8511122a040c1de84391452129c2bc85ef07b6184c33084fd05ae0c42517c3bd087224e241ec479077a10e441e850f127324e4335483d88f228bc23c8439146612a441e84610c1a184c41186610a22097427f4a33877a10e45114a2f877a10e45148a238c6a24e630883da907b007423c83bd0872129c254830f07b6183430988230cc2144427e84ff122a20f407681930ab1245623c84390362069c49c88cf8c2e12a244fc10d014920f617881030f7d20660fe81b103fd0a2e193828b067d1f5e3d48627878a1f5a300c005000e00821bec37d1099174e1a583051089166e1ab83530ef10f2e1bc87728267151428440fd81fa0f2c395824d0d3619e436881330ba619a442d418d825606340b841338cf21b4411281dd0a2619ac33485bb106e173c46784ff142a0834107843d0872039c2ba83730b360d842c28133029a07b21e5c0fd0796189c11f86008ba708940ee88370b9e233c27f8a150ba6083c21e80e706e5180641e88190c0120f60ee889e903311e44b28a288c03180451186628c4f28bc1e541af835e1efa300c225119e180440c43cb922a0f2a206c3c70b090f2e11281dd0d7e1a2c378824d0a2619ac33488370b9e233c27f818f041a083c07382d90aea189c2b885bb03ba1a944078445027a10341e583728ba70dfc1be822503ba233c50a835f06de0dc410785590ba61efc337883c9463138432489f990ca27e2517c6f10d1608940ee824d13f216dc41485cd0cc6083c467835f1031088e2e9866281fb084411180fd1117152439740fd84460774108888b0a921b1c37c87ad047e087c07e4a0d945e21942ec8a0c945f077410f81ee8a93150c28443858a920e1250dc8ab0bf20d4c50d48df828e237a111c2230e5a1cac11f8a0b90e2216a111c1dd044503f607e8a0a945b0c2c1db4a2b8c2615fa514c06900ce12aa41ec24f09021442231c463107905a60b481470dd1289e07983b8944b01b403883b89443007400c833e8ad715e4014c56b005128761e285e08be70c4401c85f2844728745108a250d861bd411f8222944b13843298a238ace2832510c1dd0f56287e10f89ec935f21940f74915847e282c4d48512844726bc10f80fd8bb617642eb85bb0b9e208c1118915041e03f41064a1d847e144c335866f10a2159c27089af843e26ba108c2110e75286e1488a1987e2132419d4a17887a13f250ac227142710fc27f48eb91d61442507c3c902a20fca4ffc27313e70b74143421184221e5a4f0c291054124a61458a0e91fb069c0b34211842227fc39289290f2a08fc11289e106ea27cc1ac89911096180404888fc93c308fc11281dd100a144a300c1dd06be1802494c7250dca1acc0ee820b0a821e4411f821f1252176c2ec85d70b76173c4118223122a083c106851301fb213c288813d01fa06bc3df847513c1284641b85c2941f0c9c19d4a0d847e282e10f89a0940b28141b34a098b5205c2503c7a5077e1e724ffc72513fe1e4a502c11106d5280e078807d011d280610f820e93ff09343e7c15709c21f3c4c749fd889e142a4fdc2d90ab127862d58170933f05ac20e421193c21cea0c7c22709fe063c1064061888601820f3c1e1133d0336106821103ce03324fac2db063d1b5e36b8003000e001431d49e18f2e27d40ee89e1044a1dfc11f89f90b6e20a42e688230cc6083c289835f119d27e60ee89f7844a07ba4fac79706b22784392823f13e71b9434281dd044a20644f8c65f13df16ec0f7481983ba089446784ff05b220641b980e70c03083c0f785bb0ba10dce1b9855b0c0127b62df81ee93d7001430549ab800a190a44fc563113e26aa40cc1dd103100ce0088033015d27a6163831e9033088c0c788190b6d279e3f2857e8ce30e04338884c93cb11e43a049e387860f042ab49e18a121e524efc4830f1d27761e683ea9063170c33481fd0a26024441849db8b02))) (q (ReplayFast.packedGroup 6 0x86a57ac05d00be096a579c29906892826241873e908708c40e78264825f194c2b386470f9a19242e788370442078442188ff142a263c107820d05b2039c214856d14fe04bc5044af1892a14aa015c03b00552bbe17b89f495db0c841d74aeb91d212a2574c1030e812b9e0cd81d6955b0b3c06f8aad00ad2b9647f858911912b8e241861a95c307843994adf8eaa1d4455b871c95bb1d440a3871c95431ccc1108aa095b7044c12c4ad98eaa10e43a8407f80fe03820e0c03b0a5e070429546018076000c3004ad7877a0f6a551caa30e812b560be821685b70bdc16d832295a7279c45f4ad18302085a567c3a5159b12642954acb83861272560c03b000a001c001864c8383044c3fb4023838200ec0114abd885e10e43ba848f0eed2ade21c8a3484bf0d4c12f40fd8a1a03f244bc433112d26262688988956700ec0788044956310e449d413f802604fa2b5c01d0ad503f60f480fc936b006c4da46b984ea1ae252ec3bf156125ee184897a912b0f1444a408189aa0202029c2ff00a50f9e1f38ac0913f01fc44f4023800a008a512c22f1175286e1128a1292cb0884523493d844a13fa448c24515491bfe52e86208df708bc50946f7844223fc5408a468de7060c20e46ef847622420d3c26704d6069c0e946eb83b607fa1e1c3c302520f72373c48b0a2206c4370408f8016023a0c9c19303a51b861de83f28dbb21c428846cf956e138230dc245077a055c49583f2853b1124285403b80761b9a13bc47512ca2282038c1570c3501b626b84d280a709dc14d404f8892141201dc29d0df6289402786dd00761bdc29e854705061bfc37981030dd501460758266809f2af4036807107620dd4377804f00a21b842878a1b0cd5014655986f709ae24f2027c06d00e20ec41ba8675053a1bec0298051009e1b3c04586d7045e19ac2dd805300a2013c367808b15761b5a564c22f1577076c0f74ab78c8e208c43a403b80da01c41d88a2500762adc37f851b09a51bbe5128abb0a8e1bdc29f86ee958b0c941bc887c95772aec55ec6ff144a00ec038806d09a6146c1d84abb88f21bca35cc27f0d7118c61488630957310fc0e784a8955709442884a6b81be0da249ec03b09a523fe11084fe91e308c4132429d80e201b428485430a721bdc14e83750761238e12287dc913b0b3c1b3429d8dfe091443986fe84f309e414e4893832a09922f6c351127a0a8a01dc6e7144a17b437b803b0df614e4377cab70dfd1b4e06f821a807701c4036803b1571192e21783dc88db076c36b406f864a00f60ed85e0807700ec37f85ed0c961bda01dc4f900de1bbc01d803d08da0f34237420994d6137a037c20900de1bac36986f30ddf1b9c29f8a248da717b437b83bb087218de1ed861d8c26131e32784e080df17b437b86e106ea0eec028804f00a60f341f286ef00de1bcc23986e7071a17f419288e306a21872037c07100de130428f84c68bdb09d455586eb11fe1bcc56283bb00a2013c029863707aa17b404386d70da61bfc55e88f10cd618442dd88928da714d437d843907b6184c33087c48c6f2aac37588ff0de62b14377842708e618dc37f85350df625bc43186330da518de47f86f308e62aac3758427157a18dc44e4aab91fe1bcc13a84d1077601c40368051009e014c01e83cd07a20a0c14d86ef05a617b436e847300fa020c03d836b0d9e0d2c2fe86e1064a2aec55548ff91fe2b12563c0df06d52b1651286e6958709d41434ac184ea2a7a55fc5e10b861f724cac325132a2a4255ec07100da2aee1ba8ab987621b9a55bcab30dcd224e44983df099607c2053c0c30106029a559c4e100e201b4323882315652ad651d82b495670ec41ba86749563109c2074337899a0cda4f9c7b913e52abe3ad89ad0ea52ab61ea857b8af6085a51fc4fd0a0210f4114856c867720342f38a1906760d0424484c9064e0ca451f4a19901a179c50c4aab86a618724e0c32b138118a618e83ae888b11041ed41a98a22213c54481a90f7d0f8e00983e2807300e43148444955313843f6887e91a323441b44aa78d9e001400380030c712a960ed81fa954711cc39f4aa18e361d044cb8732934b26943a54a9f85ca0a1a3f5c3790a1d1f4e16e82d0828b076c3f584e0827f051409f87d2953b05040ef81f0815b0264056434f85360d3a54dc21f03ba246a54cc23306e2140254bc103001d2a4e1928a92952b071c26043c187820f7a549c37906792a461bc8512951f0d9c546c30908352a2e24c83a10a652a2607c80fb0a252a1e29984af0a5d2a160e8822f12752a0e13284ff150320dc2ec4a7f836206941324a7d829e08020a1c22b028529ee12a821694f308ac0f6819104c929de17883f094eb070c12d4a738302095410e4a71845e09140ed866b0cde16ec2e2856703da07ec0b08a6f845e0992536c1db0486027c0fe4a6b914621f2534c4750a21299e289884f0709299610284f294c702bc2e081fe942727c427f425384a607f40808512846b08d45094a6184a602540fe4a5f89c6228c19f4a5d8b9607fa52dc09f067929663e681fe94af0e8c1b34a5589c2160432340e984d203a41324a53871a14ba528c22512b9293e12881b50a21293612281fa9497051c44dc89b09c129260e88162948f074434a4a458b2a24ba520c1570c1528fe1fa8097136928de21c800e92d3) (q (ReplayFast.packedGroup 6 0x1b4c5df4bc196c61eba5deca710ce929be57e8677042a029c44e8a6b13f60d9c02b862d00b205ec4ff850b15822ef43208103001e29bc3148bb8977b029c10a867714d6227402b805915fa142c56089fb02f60d9c5de84d1082a14ac5e086130c9e1384321853d10792f06517843914de003a5decbbd08392efe0e187b900ad2ede0018bb6977b14942694bbb92ce000a33bcafd0cee09625dcc00710792c0e5bc83688cef029c10a81c3131a1ee41638057037206ec33b498d838626345814bb78c8201641ba86430a2619ac42884df06a22cbc1c4883c976b22b44e148cf83a211cc21488ce975b29ac5d683669767000c1808ac697631e9c4d6872e967b077459e4aaf955e1c724d2c9a50e412ebe3c8878f17221c9233bc08510e500ce0198676974f1ea421487ae940307745004215974e029c59f80df175a035c10a8afd175e096c0dc805704fa21ca5d7c36704aa1f241c680070c892eb648c827300b12b7656e873297570a442c14ba9810e015a5d3cb3f021e2de25d2c7530ea21d5c554875497430ac44d844bb897606825c9c003001d2e460ab862696f301f45bc4b7d8d8213fa4b8c9710f69211e17084c2814f029c57e800517262df45c8884696fb0f445c748479726029c57e800504aa2cfc285891906ce0dd406b81b90376070c11c884716fa2e825d1c22f0e792e865b28b9f0a262e1c335861116d52e7e3d087470e6225dc51a4b7d801a2e6c5ce8b7d08052e761ff84c305c20a1a5cdc4ef03e9211e5c9850b014e24641b3837515fa001412a8239108e0bda5bec28110e706840224847908e21cc3da484789c22df4323884712e12e4e0538afd172600125ccc76b0f4e1dec3d68717172f02641654b958ed61e9c3bd85ed0f592e4e5c8805b00122de459f4b8b8d822e2c3cf4b9187aa2e025c7c1bf02fa04ea5c6c25504ae00125c5c7a7084e1eb25c4c7a10f522aa43d74b878e4e1e645c2c9c3170722b44d649c9939214425c0c1c3037610725bfc7310f6a1e843ad87a90f5e0744239822115610bde17b87b296fb183430988230c9e144c27087b296f708443ad875102061d525bcc0f101c12dde3db879296eb1ed444687a6814f029c5b9c05f00ba096242ec1dd10b92da639b873f05461cd2468c3c507e507660ab8724814f017c468821516d2076400680a707fe0a1c16e87c915e92dc63b687310f521ed43d0877d0e320a444b7815701322c543064b6b96b62daa5b7c7990ee61d8c5b6c29111292dae1ef896f0e7e051c39440a783b2029c57a42f78f4a1e743d889c310ae25ba160c4830f490ace2418798814f234406b805d001a0e843e482c105fe0bdc14382b311ce029c103c53f075d029e0938207014e07d450141d980be234410a81d916d30f445ae41d991a2035c10a8403050207625b3c15711192d963cf872f0e8a18560ed861496c71cc43d08ab70e8d2d86148876696bf08545aec15f02752d6e1de83c50f312d2e5a5813a83b3011402f81d9034121e643c851290ff1dcc3bb887f0ee92d66141840696af076c3e84b558e861d0439f8aa90e792d4e3f181fa96a3035c1b4839f169f096c10c4a97952e18b25a6c045058e25f25a5c1bf04b52086370882109c12d263128618968f05545a2c48707e52d0e1ca8391166700145994b4185c20ee2569c3c515a52cfe468891906d52b9e26181b715cd27ce268897d089627ca371c0c70dc528ae2148a8491bf237c2138a2a967b089449e82238446083a59dc5b5034d2ce621c84fc966f0c841dc4b358372130a599c003000e19020cfc4c5097a067c0eb4b318b3215c2597c0070006001432a4aeb88522baa4ecc9d9041d04361c7810c94df12ec25a81a093f70da41b380d7058e0112479c24507da23ca0cac22f0bb6197c3358a6f04ce1f0c43d8195035203ac4fd4b2d8b8a16141e388da90cf099443381ec9657135c1a2410b8772042c1d74b2987fe2432479c22f0d4b076c40285108b7b237c2de86a4911b120c479888c964f20dc47f483f8d3a0ef441f412f847604ba592c8c10a0105fe0bf8004964700ec28544b989720eca590c21b021e038a58fc5370a112c7610381f491270a441bc875e833306644494b1b82ee085a231c4910926000a01dc03b08c51f5e01d87d6930700ec4c1497f807625fa4bec03b12f9001601d8004800700ec00140078076001a3ffc03b0ffd112e01d844a88bf00ec22f42df80760b7a400c03b10011fde01d87f6808b00ec0224455807611523e8c1570fa2138258cc35509cd23661a888d88c970efc32549ab8076001c4d5491d80760e841d1891c962f09143d74b15901a1f344408b13899607fa56dc24503f904be09784e0869b22fc3f381fc855f0e4c4aa88e10386096456d8109069a0abc1db4b1180760e4c4aa88e104ae1fdc473491f8a8e247a587c4e7047604ba4f5c03b000e27aa586c30306cd2c2e03d80a492b7045c4ad461582ae0ef40a383df0c1a18543e685a7105207ec0b1825d03d914561228514961300ec0028003000e181a581c41b1606107a583c4d10a4a106a582c03b091e25f420f852d16070f540dd818485970a441a982a311ea0d020c3c00d0596061a086c03b058e0114068836880ff043403f44b7876612dc1d84b01816a03cc0924aff88521cfa57ec11715f12bee110873295f3043c1b44af781ae) (ReplayFast.packedGroup 6 0x1ad43a342b180fe021c046802301160a041588ba1021613a425d8bf714de22f402b8a96983b2dfc60e89b8984b09345c340238a16008a611cae10eb21eb43978be302ae11e445887c6984311e45388874982f22cc38d4023982e0a1403f83fd07f20f945d08023183a26e43da4c1d97da307407e8c1f84421d044cb871a983b1c743ad87550e661d4c23c8a2a982b03f457f871a80472a3c190890900462a843a7852701fa2fb2011ca8f17ee0ee407981250106008c3208c150c0d306e4cb8728918b301c54788c4982f01fc5f4c3e517d12fb63ad87af14661cc25f4c4d317a313b40fa4ba1974201fc5dbc5350a112e865db80a700fe2f445f68be90eb22e843cf4be980fe029c5db8bd117da2fa4608c75115ba1d5439983e1045e20ba5f4cbe90f361cac5fac8270e812fa65508c0517bb0ef421c8be897a313541ff8bd10a762a1c4ff804106d614b41d183a1092e2f725f6ca530f2a2fb45fa4c0594661c9a5fac4d50ea21c743aa8ad9077a0f6c4318633114211cc3a988bd010e181a5f6c4d5097622f4043860b17b328cc0074bb780fe2ec626a8c10972f1d243aa874b0e0a2e5c3a94ba18e5e1d14413c3bd028e209c34e4ab183a22ac2529c4d50a7a294a57fc15712450e7e110822f0e6501fe285807f073e2f624dccbb1115a26e252bc09903cd166e5f6859b06aa1d724d4c0eb04d5209621484a88a9711d43e389a912c912ce3aa80fd0e8112be3a980fd0e7d118e57f8740882f08ec3ad439f80fe017448c8a04830b3014287407f873e01fc1f28a57182e0fec0c2439f80fe0f94547828514ae305c2578ba1095e28142a58c190966105c1cf8368830b2a3c231841d05ee20940c2836917ea2c24001823f176e18f20c2c185130605d45ee4825951e2fd4599446388e2124c2318b09166620944d54c1995ce1072439c7c70e9d12be1c7836902ba041425783b589620ed220bc15d01a2105c4394c17880e0a0c03f4a8f859a2a3a011c17f00452a361668a8c97ef29bc1c78bf706d1305607e863a94df0b341c58366804710740118a6f093d304e3b3871316c224ba0d6c213041e06b40b84bf381a2011252bcbf3074601fc609805b07ca295c1b482dd01b6057402a841716b9304e1d1805d181b24641b34bf397e60e3458140d5800603545f7804497e701fc141840717b21f2c5d0807f07ca123c20e8c13181a2fcc1b44c0d891e107417b8185181a260a609c07f18230f942694c0f852222024d2c74b04762692606cbef17b9061601f80d500ae0612605c7570e5a28cc3d54c09923210641d0853096632cc40a5407b80f600825facc07058e0bdc20e817517e9301e20d81bd0841301623c88c90ea92a5e0018ac1000a2a5c5994c0383de1cf2600c1ef0e812ff60018bfc97ff0bdc02b4bfd958200143168907001d2fde02d849f02b92fc61b382cd16062fc402d849e97df126c0ba841c97d30f6c5dfc7bb1279273e20c8366933b0e241a244bb92e22f5220cc303123101fe200850b00fd10561a5807b12f10bde1ea817f0839057606880db17de011203fc4bb05ee1014156815d0832281420a807f073f0e7c5df407f86d203c403f8347177d10660ae82f7080a12ec1408bfc82bb0bdc0ae84710926118c248800513d626ac31681571041057617b840509761f3c0538281160624541ba82cd133a2fdc1ea841917d2273c0ae804503aa07125fecbf106ea0e3c4ce82110eae1d4456e8bfb89c22fe63f6881a97ef10744ce817f17ea05d44e78ac097eb01140c2808500ad26760468087008a27543208607133a190a48ac367122a0daa4e7c00313d62c244d586d70c5a08844e744bb880a0ac417b848f0976134420d841d058e2fc45f9c51b15cd2fc61b48b03156601f45f7c9d500a912ee05382f7150e0e8c247852d080a134c1ea8be9050201145bc84bb08320daa5f4c08d010a2b8430586070c8608ec3e84ae183b62b824b8cb3f122b04445bc42f78a162f6c5ea837517d20e2417b8b5b0f421d6c3be87b512e225dc39881e10c1a055c48a880d0f9a0cdc1fa4bed8e120d443834be997aa0dd45ed879705ef0bdc27086490c8e218c41189b917d2144a5f5c2110e9d2fa61268be893731d644dc87a697d31d444b7875297cf08fc3a84be593fe0d9a5f1c23f0eb10bde3ab824d05ed2f860a3874497bf0e841d18bb897bb000c0704207871a081a5edcbd507462f665bc8b3e8f9f1d6411d87ce97af13843d24bd586ce2c0c02e891897a711e424187a297a30fe41ff8286979f09541d08006979b09ec2024bcb82f6108210ac117042920f644f83468fef0e7441e87f711c12f263bd8745121e1c5a5e3c48f08392f162148bc388e62a125dfc4db09a52a86550874496f71d2c04c870496d32da43a04b518f4e1dac3bd82a30f592cd60e1852a95fb27843b04a6f8276015a513c21116f61d62293c21f0a4d1f3e3ac87b10f9e1cba41ec4d9073a0d1233bc1c31669149e3ac87ad132e1cba10ac05d021e24641b640a78472029c10a8677107a0f945c0827f15fa0a0c14285250a4e2ecc02c863d176e0fe4190849f083a05ec022890916a2289c1d645278a4a2e0453589fb00b205ec20e81a10966127a292c52713f605ec20e8525015520f641e8afd177e096a41ecafd14de2efc10a852907420e343dc883c977f19dc10a80a70376)))) (q (q (ReplayFast.packedGroup 6 0x271c3ac4c438eee040c3bd49f5898627d420f4c41890a1fa22b4c3e90ad21e841de87b3184a138261fc1831286086c08780d7186f112c61b482f905e0f7a61ec1bb043130ee0bd821a987303ac0d342a980d2018c36f829105512cee02680eb167506c60d88510844f110c11384fe986f0f540ef800509260bda61ac3d3059e19ca619caf7058e108257bcaf7008915a601184b50a1215a41f4872d0f3a30cc2b487b10046109439683e90f3a112c0468a350e8530ce57187a497af1ccc525871c8ad315a41f4840505022f5c1ba8023089a2acc1b44c3180ca019c1344c2f800627aa616c2e907e130a610c821701ae30a20aac15509161b82615c2d907b530a60bd804480a3194c2b38649106e08cc0288500984f218c2208ad6980f007400d83f491e307344784bd787d22d6c603879917ae30963248c1d90c622d645a8022980f138432388230f792e7e45987268ff318945cf87f897cf2f9c3244bf78f8e1d520fcc3c707e104061a8829103f218c2058c101016123f611281dd041903ee0aa88fc816303ec058411d823a15ba5f4cbd30a212f9e312840e87d30fa40114b57848a1eca3e4c25704aa000c3e449ab83b61cd4607871a8f9308e412a825713550b2616487c8935726ac4f58b570dad2bc61d08af097b71dac148877a979b055c4d681db0fce29325dec82313861e3a45fc7a7117e1eb25cfc2b706cd2dc600189aa96cf00140038003165e0d4431e4b1b97022b421a7c0070c020d3a0efc2cd0922106a0a8c0df043104d609e81df02a204d2164c2c900b12a3e164800693671cbc3d88b570e89256600380dd06d901fe03f87a09213125c29846cd845e1d0a320c23f082d18ee390877502ae234220ac8d107ee0a443b2438b82e6085a13ec3bd016506de1e283f483430094010834680db1d2457f871e8047008c0368958814f2d6c0d0406d804601b405341a18c2222ac1ed8b6e814f09fc13d840280db18ec053863b004609cc13a8365034201b41fc837517b6190420a867480db18ec03680a78a821412036c02304e60dac06b827d008a09d431d8a050d9a0d940d083ff07f2029c03681b707151b361d08139000d0e2e3da8b7101162e7a0dbc50d075a242436641a1804609cc13a838f0716001c60384bb004609cc1c7838b000e18ec1b580d70a8e06dc13e804503aa06824acc27306cd12e625c83b0908f0b6427f47bb84761d42320c75b0f6a08843dd463b8c82008a0dbc1b70c751b36366819b042d1b3617d83090985190613f8bcc8c7705cc0de88470089160e45580b286cb28145478c07000d04ee26a852e8273135429d892080470d9409d80230272029c285858317ee2eb22c1c9cd158e281432083a1073a2f9c31f863b0c9a19542c1863f001e10a45e1860a8b070fe41ff853b0c5a18f44af842f052211c42c14641939a28141ba8641042e05f4002838b0f1e1e5c0ec888c8c832b1c31f864116ce182a1f2c9790d990d9601180a70a160d944ac89fa86cb26cc0538023128604ec09c836509aa2ecc007863b0c9a02ac3168ab70c150d964d980a70046250c1f28365158e0ac21f2c9b3014e008c1f28365118926ce0538023128604ec28589b309aa14ec247852c936704ec1fc802307fe27fc563813900b2015c5f28a05177904ee09d84051366008c0538217043205ec06b8c2282770f9458d89b30046029c5ac83fb17d2060c09b813a97d32a3c5f48375091e0e8c1ce838d17660bdc32a8b770c86182c31e829109be193c32387e50bce2204264887c97670e8c06f8a7317652fe6270814717f12c6e01189b313f605ec0538216955f120c39447bb8f421ea43dd87b493672c6c0118c1d139a0dac06b89b3014e2abc2024c238502011260ec0231366029c5fb4c1597a6143a58dc9b30046029c5fb89cd06d62c6c06b898297ef2c6c5f8c36706d20b7406b80449367008c5d68375139a2b1c321863f17e226cc3204bf1871a19125f4c37517d20d961b28218977b0dd45d986d716662b045de89ea97d32b1c20d86430c8211c447b4aaf85022aba5f0c17702752e86398876d0efa097c38c46238852188c4a64b9d83b62b4a529cbe10e5d0e6e117894c850f060c10e4139810e022c5298023163a2fa428580a7174227fc5f2836b17e20a1c09c86cc850f135c1cd829b113e0d2a09ccb1d0046142c5f48a53014e2e845f289ff17e2100c1438043140a0eb402f830902722e725c3c245170d2e7648481d717392fc604384d509a6191409cc139042d2e86043808d17d20a045d0804509aa085c269817702f60f5a529cb1d010e02340538a530116008c5f4850b174227fc1438be5140a0b841c58be70562151c0854be795aa00125d0c28107fe011458d82b0955f2c6c02247bb92de1eec4414a278e422b8c3ba4915891e2d32011c50b00450ab63a886150e3901fe5f38b86804701fc011891500460ab420142b180ae016402a8a96855b2e841588023055a289a4dcc79f0f5a1cbc42ac4790c350ab615684ba882b26e4335861111562abc3c7896f18490ab6140807f011a011404382ad05622e845f8885509ae22f420a48558d9a21544ea4bed97da1ed2158c07f00460ac448ac3ff09d327fc48a42b18046100c5d08023056230745d08023056213a41408bf106ea19d4611866b0b8a305460844e98f421d6c3da87af0e62) (q (ReplayFast.packedGroup 6 0x17140ed8a6d0b0a0c9c194856b00020fc423d857c992f08e44a14c6b83b609146354c4398861dca64ac8ab0c75324e30c8880933f267c648c3f91219267e1de84cb07762d6c3cf87270f76123c57f899f0b8522a63878899913222a46264c8f98ae1dea646c8a10c2e22ca645c3fd098932263d0844f0f51321e4798a4c898b13142784c85840a13da262c08109ed0b8e26282e3097d320e45b872a990314ec24b852c98ff000c00380050c7908f611e8a0098fb10ec0a4880a8b3f0f242cf42af89b20aba51fca15147d09de213827681ab036c06a4c6d894631b2567c4d9159d2d4e0fe809f013a2d4a2f9c0690be52ff60038bfc96d713445ae4525879a14920d4c067035126ae26589aa81ab258c06a467187b22daa14ac2950ce12a5e0038a96955b104c5564b1582ae2c5251bc007146d2d1e1e28b46979f077450d4bb3976629aa09ac3c902692d0e08b8bce905b135c416497f87aa25fa320c20b0c81166e26e859a8fa70e4c5a1418780be061a139c2730fa50196032806704d531ee23d87be890f121c0ad88d098f308bc0ab81d10cb92226194888898ef080c27b4c75856a28ec1838b730a6531ce29d8af9027531360f08c4c98e32fdc3c84c6f83c2157c57f4c478f2a1e34623879698d716140ca4c6993de0652608c78d0f2e1c94571878e80ff01fc1b480f10046115425d4bf58e561d545fa879a980b1dcc39b872111be1dd25cdc73d084e1cfa52cc21f100d219e0e8886680ff0fa403f49e789aa02aa32ec65d15490cde4f380b280ff01fc19b8a591707149c3a24a59866e29645bf879a94b30cdc03f83bd14b210e460888ff0cbe184445a4a598eaa1cac3a08a9b084a008a293c5270eb11956001862c8c731eb423c87b480ff0fa460c8337080601fc26a8c690c722e6c09d852b16e62b2a31cc4d5117a008c13d84250116021c32a862d0c1618e430383bd07b602640f0815714b218325bfcc050ea101fe19b8c6b16fe01fc5e989b902062e0a636cbd308e61ea2635c3370806306413d808705622f4445e4bf794661c925c9c00517252496492875297071e8c3958b8317ed23d647a83f698d3306426b834911ce2e6c0e04c65858e0d9a356c0030d590cde60c83ff07f20cdc632878d07fe1d3c3b887610e4a0a441de856898cf22bc1004c6589ae3172631c9bd0c313186406886e98bf002c052433786d20cdc25c4c5d868a014c1b34c5b8efa120c3ba4c598eca120c3b642b385661e8262bc7590ed61ac43974c55813207fa111c1e1044223fc11d822298330fa460c4c5395fe1caa628c4730eed313e49b850a989b08ec3ee4c1b877a1cf2492c9251835312602e805b0939258e24c8962821b04341b34c1d85ee035402b4975878a25d260cc2c9080104be34386e90f3604bc3a84af389fa14041108ad8946f000c0028a370c5927a624e853292df136457946b1852215a657f87e71101054612b815100a9077e223841d02f627ea050c3cd091e111c05081df18310b261f482c8866f04145bc42c98ad22c7c2b482c9071a25ba164c3370ad21ec43ce82c90d6214fc4b7c3370f2512d6431896e85930cdc2b489e904aa095c5b884b515e213442b4825504ae2dc4535836916be0b225ebc2cd1891177e1b3805311cd112622485de8d630ef42988bd7091e186435887a497af14c423883f302ae1cb24f4c33713d21d5a4cfc221106e173c47f820d084a267a4f4c33717ae170c4f44bd7866e1e741de8c1c93d32bfc39646db83c21782358c7f908e214c229bc2a90db50cde25a8569066e0e343148404866f15a425a85370fee27a45ad86b1189a0dd435e84df0c92193c32387e50f9a179c3728bd70d0e1c9c3b98157168e0fd419b8a1d067a078c0f28c24989b1ac42b484b50a6e1fdc4f48b5b0d7a137c5eb86490c9e191c34386e90e4e1dcc3f287cd168e055c45983f508e20cdc2988a1d0472078c0f28201184b027c2b546bd81161af25ebcc2509bd1ac64f4878e8d5b0014003862c8a6f15a429b838d0ad2138432387cd0c9e1f9432484b50fee14244f486ad0d621e7a356c9e9189a1e3229bc40509c2193c3f28569096a1fdc284853713d22d6c3568471189e2e7a358cbd70d6124fe3f183f4896b12d401146ad89c2191c3e6864f0fca19245ad893f189e1c9c3b9873d03b61ab2627c4e10c8e1f3432787e50c921ac4626c4e10c922f5e4318b6a8d631d143bd872f03b61ac249fc4d9127e2bcc3e4496d87ea07dc2c045378a6e14244b64a8780ba017c24a82590a6125b62b4896d071a14dc3148be492db1f3c27089e90c9220dc4b647f7873a136454387f7073a234e08988d28a6f15a429b84e10c9220dc3e7856913d214fc4b6c78d0e9e25b43c74b078f1a10bc3c749eb95fe1c9a058c0b1004e074a4f4c023089627a406b8569089a11242128b1d13f61f2c1b583a317660b3c5828ac10dae00143168a3513d52c1612a894300ad27a60118449084a2c742708649106e27a447f87ce93d31d441de8bd68d3308bc34c41df83be0e8418f40a18082010c05041df891e14ac29884d1160e077c4f4436587a60b3c1b2469983b61a6248ac39d11c1028648a8b05008900860508020960b13441638b04834b1f94474847d0dc2069425446d382f61b4a625c0df00b115a61f485690801312633989fa988f040c3c84c458f5a) (ReplayFast.packedGroup 6 0x2e8c6014297845e27b2143c7b10e861b34509427994760b820a8c3a10746001a050c0a10a6a14f43ca8279014214ec26a8151073a212c595828705b60c8c4b78297010618040d0825515a90b6e0a8839d09aa31720a8c4d502a202ac050853b0a7a054416d873b04f21e444b1872517861e3a16dc4d5014214ec29a84d3010e32ba0a8c0a10a6a09e426a853d0a760b6c45e815112b2134c364849d17710b6e5c588a701161f845ad82db12491f865d187e085b70b6c3948ab70e7d24963cd8741146a1caa453cb8b09a6229c5ad872500d6323246ac2430ad6162a453cb8b16b61bc434587130eee1e6c3d1872b0132055c45385c30c3207fc1008b4707ea079412181e30ad5229e4318a2e8fef0e8424c82cd17ae0db41e98c4a82a301740a84527877a22040a38c62893b0e8446a805885b711cc65c42cb877a267a13cc2cb014214ec29a808b0a7a2a8413c852685970b2c26a8323014214d429e879505b6127231eca0306d10b6e165807f014214ec29e84d5005631d416d8366893b18f424e465b985e265c584463d814214f429d84d501561e4449283c518e218f224ec0a10a7a14ec24e42cb814214ec29a853d059609e40458b8285971354050853d0a6a14ec1ce82cb01561e5432d879108721e3232dc7710e9e1c3462685618442196c2e1449d8f222dfc1de8bf70c790b2e1ce8375014214ec29a853d093a028429e85350a760b2a24ec283172d0b2e13c8b8b16b60b2a13cc79117ee1d3a050c4d504f2127445e89590a12328405084d30d9202ac1dd85610a5a2a2c2388ac1000630bc51b8c8d001d15864ac8ca10fee14ac1c685608fef11c424c8cea8ac30e845dc449d89aa127405085091542149c2b089d715be2fd45ee8b7e8ac313c41f48402893b1424050827909aa22f424e852f0a5a2a2c1d1849b1582000c617800717b22c2224ec27909aa22f428480a109e201fc1d1852904b21ae45d441b993fe127420f40a189aa09e4434838d07462bc405081391771028613c8869071a2ca405084d5091e14b45788561037606e424e89f48c7b1d2c38e8749133e1c1224ec9ff07ce108a13cc4d504f20e84586852a859732f43d6427989aa09e43fb849d0a5614b448a83750746001c0018005165e18fc12c82cb0b72142463c42cb89aa001c0018005001e11cc553850901320b2c31e89d719d51fde13c84d5094614243fb88a70b7224341fc84bb1942328c45c8007000a2b0461786ad03b608bc31f842f12351fde3fb89be914f2ca4251827909aa229c6508cbf194a001c001800518fe18fc1e28c2f133f1bfc266825e914f09e42b08b290a1213545cc852f07462c244cf88a6973309642948c72914f2a9c63f8b2f161230bc0f086fe8ac313543fa852d0746096213cc56104f22ca426a8497190206e417184d307ce008a2b0c38d181909e626a82790a5a095425d427989aa09e4284808309e2134c66e8467004509e626a84d3038606f42b0850909aa14bc1ce8279005632bc23388a700460b82453c375042e2e5a2b0c4d50ac2134c26a88a713ae1424297839d06ea2e5e5cb8c7117311bfe148815701321bfc4404cfb8a8613c2515c7550e3a1d4c3ac8a2b0e6533e62e287d499ef1cf467ac773121e1c3a602cc050eed33ce3d788a10e6111360bd844d083909de3da824504ed33c64d0873099df076c39e4ced848a22c2675c25704aa2e3400386ad00062b04617800f077a10e46464ce98406202263cc25704aa08e436b8b8d000e000c5608c2f18f2003a673ccd50e2d339608483b699c7040c30d872a915b1ed43d6872f0f4e33444568b9084ef1ed43cf87ad0e5e09dc3d34ce18f5e1d1c63c87308c731ed43a2872f0c72076c66fc157116133761e783d100ad07160ab8479116105ae0b581c499b71dcc3b18c0f0e4d1626289858909fd2f3636b8c2f000e2f3431f438b87160112040c0810e8d33661e6817b0fae108266bc40309e122ee2db88ba96932d242074cd58e26040c3874cd39512099a668cbd310e932ee3bd876b0e2e097c39747e1971632ec3cd428780ba1f8412b828718912ba63a3874515d21cf25bac72f02ae2dd2667c6890d761bb42b74ccd8d0e1adc374856e99971d3c57f872499931d6457f872e987b30f410d4c598ec6316430d871e998f10bc39f4cc1906e20c2191ccc106910b8615a82e106453316629875499871c7430d87509983227c1b44c1597a6305433588ab10d92ed65da889497372e6c3a048b1916214424f8c9f10a0132fe26a81390a762bc46508b2e997b1e9c3978473191932ee393879f0f320744239893a997332343924cb783ca000265acc6d191932ce5c387a0996325640028b8d050d1fce3f9846e995711cc6554caf87a20f3c007863f0c9a182c656c473085232aa5d3c7b50f5e1ea43988ba718da32ae5c886178c2e228257bc45115ed32a601183ea839709040e5826883f30a4c0fc4963884a10a43c783cd12b2258c653ca731771329626a8713027214ec5788ca1154d328e26a8ca2990f09042b54c6b83b6321c6354ca38e8204e429d8af10dae32861d18c9f84ae14ba64ec1db0b09326e0e584a8960b007400c801b0b1529ce12b828692b32c1406f8a72850f037414381508cab09545c68257000e19520a8c05b074605441678958960b126c0c08b0507a60b3c2114c999156))) (q (ReplayFast.packedGroup 6 0x5460b98a7a81a303441b380a1175a2fc448c841902ee017c0a88b6b122d05461b38077175a24645ad896f05ce2fc40bb82170a16138411c84250c92193c32388630fca1f341ed887f0f321e6c34386e90d6e33bc46d847303f104360de8529042d03d63dd8cf481a312ec056c3a307422ee412a80770502086406b838a80ef043405680d1091e01dc0a880a106d2319429f87cb113a039c2958b7109a22f942238c1c81a3054407a807f00ee02b4050822901a2088a114c10d015a054407a8c650f96028403b88410f620da4062889d0eae2dc424d8223079a09d460e4223814201dc086815110821ec41b480c50f5603d43ab879d0872088a103c7d707d5034644e836901a2036c3eb82df0c85043605080770f2503d603b80ad014225641668a7316e101de056815100ee22741b480f5040e01fc086820702a22c0a103c0ad02a20d9c16389fb1852114c292410d821a036c22982df00a9039e44e836706d20b1c068844b02b901de056807701420b2407380f582a22f92073c3cd148501de0a885df01420d3c1698b770aa20adc5dc80f50a1a137c32785e90a6e01dc33f82070ecd01de5bb83590f221d3c0f084df0c9220dc50a864f0bd214dc2e786850d661dc457e807705d60c3c1c386050c12180c2ac82f5147e08a4073824b041d0ade0568151069e01fc15b8794869f0e6c1698151015a27ec0218c290da6095c1668cb1000e003c31884d9069d18c6056815113f6010c6148257059a31fc3698007196217540508b7709be193c32385e90fca1f342f38537165e0a2c0458aa6859b126416687fd0fed17de49e8425083622741b482c702b915463e580ac87370e6c2fb8151015a02842a8863109321f243f684d90a5e2274089829b10551fb63b080a116ee05441cd80ad0c62137c32787e50c9220dc3e4847100fe1fb43a788ff084a22741b480db00aa0b7c097827d15791fb61cd85f701421f3a3e4c2d3015a18c424c8bb88c630e6c2fb80a10aa20b4c0a8853115f209622fbc15100fe0adc056452388aa142a1cdc0ad05a60e6c24c8ca687370284056815113f60d042a889170a6213445eb87c88683115c28542d3814202b424d815112b201fc16982b70aa214ac29884d1170210941a08b7709be192441b88ff0e9d0d0605080ad02a2256403f82b70f9d0b4e0a880ad12b201fc24d80a1122a154415bc9a717c90546050838d02a21e4a150ca151502210a0a8c38d073a02845bb8151042b137c32387cd199505461c683a3074205440564207961e1d220a8c959177101de26f86470bce193c3f285e9052224c4494887d0542286403b809f09920bb449f40ad82a208541b38053015a13644ce40ad82a208541b382b71082028405687690f4a1ec43bc83410f560b4c1034341878a11cc2148b4905450c6e3bb8c4d0e250b4e18b8918815b12ec0a8821506ce0adc42082d30682022c2cd831b015a1d9c3b283c508e610a45f384de815b054410a82d30682022c2cd80ad0d121bb43ba87a30e22137c32786470fca1f342f3828b85220264497828b0c621324266832908f60fd43ee82430fc502b60a8821510820b4c1a0808b06360d9c15b8359073606242cd84e30c92193c3238651106e18942f487e50bce217c01985370a4625344ae85010eee1c4c21a80ad06e5148e119852309f60dcc4ba82d713c21dda291c3c5180e13f446b84350eee1c4c2b68291125e0fd40ac8888873705445f840ad81d602b218dc77b16a21c5c3f2864f16310b4e1b480dd06ce14fc103831b062e0b4c547825512110d061a0839b0e7e1276117845b83b627b21cdc34109c21924327883710ca1f945b4822f0736076c60043418142054410a884106d2035c1b38b9505920d0210ac21502a22f521f3c49d0e8908560508215059205441b4836701ae0d064ff8bad0ffe0b7e1e883ea842b0d040a8836701420b7c2a883e71812085412c43e785be02842a8834102a20d9c1b48a6b01ba2a3c32280050606245c29884d116bd0b7e25d81510a120da41b380d705be085c28e84d307ce142a16fc2df0a150d0602f8151181909d6212822282a3054425d417d89be1fb456b415182fa2c7c1c6839d06ea028413a8341074602841d0827516e205f416481510fde273413f8ac700ad0d063d887a50f3a0c8c3b4877905220f1437a868d16ee12d42fb8619175624a41a08c4107e909d60be80a1059209d445c81518a46146c0be838d074226c425e845b02a21ffa13ac38d139a2b1c45c827f04e922e60be80a1163e0e741c68b7706ea137c32785e90a6e191c2f387e50c922d6c66d88b9124905461d080d706d630f40a882d2924b2d6c347877b0ed61e9c3cf8291126202cc4948c4110d522e625a87750eca303c394417d82fa25c213ac7ef0c8905f613a838d07460e844e6827f158e1914002817d171a085a1ebc089164509d613a838d073a028459f83d71172146c28443d796b62ddc1eb48b99172313c4b9427581422d6c1ce838d16ee09d428d850907af2e2c49242758142258c26989f504ea2b541eb49f587460e840a8800507ad258e1d183a1073a2d0c12a8b8d123a2cbc0018c7f0c7e17b400749258f26137c324864f10c61f9443f83db0f361d8c1518798914f1ec411187568d6b1e743d8872d0eae1ad43a1449d94021d62191c7a50f3a10bc3d842db8f3e) (q (ReplayFast.packedGroup 6 0xa0c27684d505c2152454b4297800e001400182830c5a30bc14b82b590aa2cca14bc0ad10122ee20d0c3ff147902b65b880050006001c056800f052e06844bc837509b223e4599429796e22cbc1aa8aa701161b5c5b88b2f06aa2a9c0028007000619140ed808913da0a5c10f864d0c0e2104285825b08aa255c10b40ad856a2dc40038005000630643228005000e000c30082730a362a9c1aa8357165e31fc4c481a107f60dd43e9862d185e055c27088f7111a1924238815d10c602b420d451b84e6001c002800301161b5c28d8b6707f618b45fc8c2e8a37001400380030c0226240d083750fa6022447b8471090625f40ae42b596e200140018601056a31fc5b3835713122a9c28d851f8112200228dc007000a000c5dc8b6703421f4c1c4860106ea26241398a9f11ee11c4241841b02b90ad600280070006009400f82b5063a191218fc09d0fd20fdc1fa847d13950b8e171831f033d146655a898b075d0aee15d8485081d0c7e18f804303ad14162e284a98e1a31343a744199296238a20bc21b042e043c53a44018472085c1e1c245082d0efe4c78b7b04010eb64bb87b487531e043c4842f0f050e8e0468044874319044c7439d87260eba1cdc2e7108a0174585428f82ae0a3c23d83f6871b19d41228cf90cd50e2e3a38ac90f690e1e2eb88230bb6171433a89c515b50d6661e8b4e869f30f412d430f822a2c2a17ac73b05d709143ea42e789ae174c42542db80ba04544228b2a85170d4c145428d82ae1baa0c8c28d051e1f020b0c80b09520f0c0c8816116610b361178c68823b099413381c902390b261d4807707590ade3d586270f490a1e621877c84eb218c3258141112e20dc1df890b110630ac0f582370bc215c44e0837284531db438c873109ae2e843be81d58992267a0bfc1570fe222ca0bec24511c605ce2e2819482d711d443a40f781f203dc0fe4169800e2e4a0b3c5af02dd05760038003000a18fa097c35109bd04162f984ac81eb25540e188e081df134465440db88fa036a073c15702cd038646887a681b7056c37040d584761d4a068c22113b1028e11d874e8143071c0b5407780ee028c050838d0a7e18a2050c0d50f96034405080a3091e039c5dc40d181420da406a895900b62de2056c42515ad02861d183a11772035405680a100ee028c1648281091e036c04680d081b702b403b80d50a3622f413d8ba8815b02b45ef40d1889601140ea84be815b02843c983a300ee028c06a827b01b62c7c056839d0142034206dc083011230dc02b40d18d8a137c324886501a103560508b1d00ee0a0c05080a3163e2d9406a87430646076c14340d589c2192443188650ce202ee67782da814b1b540b486d08147028c1c6836900fa02ec051838d06ce0b1c0508077050621041b480c5113a1f2c06a8a7300aa041445e83b30a32057421288a709c219244318ad70149035606a8b710c3a2ff206ac05b0936038402b83d501dd0296097879e814705cc07a80a5017601dc050817f01aa13644b7834901460d6400140d581aa03d405280bb177603d405280db06d103560508077050605fc07a80bb014a2ecc13a82810936245c26882290d8a0354212817d0f19035606a836882ff0c3c07ac077050602ec1d080a50746000c4ac817f01420e7411486c504ea137c32387cd01e9092e39784390e5503d63c882e701ea10e43ca4229810602920bfc0bb074202941d1800312b20e7403b80a101061e4c14186c5110a0b9a052c0bb0452259c0508077050608a413d80bb069e0294539805507aa09d412588e502fd092e05d807704f6029402a834f14e608a4050824a82ff1b1414082b70506137c324864f10c620dc3f2817f08e20764370878c856f2fcc1b4424b85060a04044804504ea13843248863106e05fc23884e10c92219457082b704961cf215bc4e10c9e1f94324886315c20ef460b83df13da2b741128a5282ff0f544ea842515ae1cf43a885f70f3d029611482f502fe1364052834882ff0bd41a780a100ee0a0c13d80bb0d8a0b3415b83d5000a05fc24d841d084a0b9c17542b78c5a190c32682b7001d0bd61a7822900ee09ec05d80a105ea13640d0800506b3126c48b42f580ee0a04044804501420a0c1a7822904f602ec166807f05e90d3e114830f80ee0a0405d82d3011218f2173c4df0c92191c43187cd15ae03d607a873c85a70d04022422985a608a215bc43902f908a605080bb00ee0a0c13d82b705ce0e8c1d0839d0d8a08a424d805705ee109417584df0c92218c56b873d0ea229443cf42d3814202ec03b828304f60adc17383a307420e741408089008a0b4c17ac279003e0f54002827517de1384212864910c62b5c39e8751179e1e7a175c7430eae1e743d88bbf15ad0b9e1d082cd9962191215bc0a1073a01dc15b82830d8a1e34285842505990b4e050807705061002166c17d0f250ade03b80bb04f60e8c1d0839d0112115428280230a3e09e417b801e84eb1ad43d5424b8ea21e7c1128c0281c3016c4ac80e084530e8c1d0891d15822c2436b8a3714a103be020803f0d5211bc1678bfe81a32b8439d874f13ee1e5205dc07701a20e341b4828310820d9c23389190046017418a82ff07620ad407780bb0249088e3d389750f59034606884ba82e7028458e40d181422c74068828300ed034605080d10f25) (ReplayFast.packedGroup 6 0x11964c1827f010b021402a41df879a077a127c48b049e144222ac3c7136d0e862cd87790e2a0d4c3b44059820e0ec202bc4750f55015602a805900ae000a1acc56107410cfe1bc878886731efc6138558863f07843a542f18a7e20ec1c983b3020e2c02170c53f072614c213cc0911075097654881ed902a2a4a0d6c3a7074a000a0bfc01900361baa0b1c5ab0aae032c0d6415d864a0cda09ec003072e2b32080c3790ce903fe286853d098903ee252826a81eb1c8c34e8780817b1dcc4548750815b2dcc29683090a5d001e043850b000e023401d4007800e1424285854100860b942354043811a1152012c2e51565001e28584250a12150429a85430116010c01f8457033a11940fa82170436001c01584ef09d6037444f825b09a62b0c02f83bb04f20b84659884b05120dd460a87af196a1cc2007c0e306b1001e5908216800b0e4c07a4003803e2dc461780ad001e2ccc27386470f9a208c32787e5000a001c00180250c02055c1228201149a132c33a83f506ea0ce41a38b2e802b213424482f107ed003e00f8b71015a13943248865000e0014001800f0c5a007c5b88c2f015a005436b81db09ca051c0f6864f0c8e168c3e68157154a09740b14015803e2c72007c525158202f400f813d185e007c5b880ad09c6194c2b386470bce192441b80770bfa001c00280030bca175400a8601164a13fc1b7864506e220ec29f8b2f001e204c014843f134211f4514856c817b007c5b880ad09c6191c3e6864f0fca01dc2fe8c2f000e001400185e50baa00540ab80bd02ba003c07d8325005211c423e817f04721f4410084cb03c60794612896c81f71804597883b177100a632387cd02ae193c3f283f3099607fc0fd80ff078e0fdc50785e70b46040404c809d0ad6155401480fa82ff007c5b880ad09c6191c2f380770bfa14b429884d906ea2cbc192887d050631fa0aec077088e123c32b40bd985e055c00f8b71015a149456084e30c9e1f940ae83c5090e23441fa82f3017a007c09ec22f163a1b5a05ec01f16e202b427186470bce192441b80770bfa001c00280030bca175400a8601164a13fc1b7864506e210dc41d8559165e1efc192837b14b5007e05e8b33048a00140018007003e003c617847900e3055c28888b10cd6132c03840bd800e001400180bd0c1504b60ee883e817b00140018007003e003c05e8b2f03a201dc2fe8325177214f426a80ad0bca17540ab812d0132027404f8aa70b721b5c18f8aa504720904296852f08e20dd419f856b079204f40bf433f92260fda18fc0bd165e027c0ab80050006001c00f800f00ee17f429e850d015a17942ea80150b8e17242d187e50b2a058c40981470d5a322c63f829111020f1c18f412d82ae00140018007003e003c05e8b2f03a201dc2fe8325177214f426a80ad0bca17540968595067e0cf41ba837b0596171c2e288e90bb604ec295823908e209a4255811914590b2e0ff820103ca078c643412d82ae16942e4816303fe080409684cb03ca090446a4297864a0de446e4127828e26f205ec0050006001c294401f800a001c0018025003e0a5c00380050006182c1658aa7000600140038529165e049c356829107f202f4599824502ae11b444086210b962a9404586d688db0eec1e28a4302b90b2e0028007000614a45978c2f0563267c264825e824f000c00280070a522cbc0938aa7059630ba0bec5410a1105a60ed817c824f000c00280070a522cbc1488c2f0116149c36b40bd817a324435640bd8006001400383bd0c16000c002800709aa25e4597829100ee17f4192899f11022a9c30c808b08da1782056c2b1154e02f40b48003000a001c0568529165e049c59984d5165214ec48685b918fe0fe461786d702ae0a44316886b028e0ef46314127977202b409382b1154e080c36b81db185e09140018005000e02f40b485e50baa00542a38bcd02ae07ec2e28195009e1932093c2b1154e02f40b48007000a000c00f86010186022c28d80f30c9a049c2a2804f17990ac605e81690006001400380ad0a522cbc012801f06a60a5e63f81a1177102f60018005000e02b42948b2f052e31fc05e82b106a62ee455388090a862ccc28d8ac08a53135c4bc451b800e001400185e50baa005404586d7056b09140ed82cc856302f414b8c7f015a001c002800309e6135426b8b33165e0a4423c8245148224b205ec29718fe128c05682b1056a135c5978353177202f455342b58562001c0028003056a142432640bd817a2d0459b42b5856202b414b8c7f000600140038979165e0d4c55382030dae02b414b8c7f000600140038979165e0d4c553822f03b6022427884a30522196c66b83e90bfa0c94569815d050a09cc66c804485630a5c63f80ad000e001400184eb12f22cbc1a98bb9154e02b429e8b330a862b0410186d7184230ba14bc4a3015a00140038003004a007c14b851b056213bc1708cfb050614f454b42b18a522a9c15a8ac109460a5c28d80ad13ae001c0028003056218b451b8601004a0d2c59783bd185e0a7c2ea815701323234238847b0a5a08e410085378b86171c41b88e9020914a625182970a3602b44eb82b5158230bc0038005000618b41018ab70dad0ad615a852590822ee215ac0ad09460a5c28d8c2f000e001400189d7056a18b228dc0ad000a001c0018025003e))))) (q (q (q (ReplayFast.packedGroup 6 0x8e44208464874f1d540e88733102e1d641cf865d047218543a742f78a6e0aec14184d507be18a42098acf0d920a6c473834b0e0e0e9c010849b05ed18a63aa875308e62edc515453789aa29921efc2bb07f224341ef87330a6e151c3a7453785760fe438e89bf05061d2c3a4808b05621c121efc17d0eb21c740ab875b0cfa1b6435183c302e50cc61e7805485770f7c38283310e9e1c74274874b05762ca4158874889d314f426a83931076070459542bb8e3a055c3a883310e9e0f7c2a487590a3614f433e875508062b643e9829f055e0aec30a847b047214dc1df43df86621d3c3a883bd19d21ccc56e83df10821d621efc39f105d0cc63eb874f0a8e1fa40be87590eb61c740ab833107be0ffc31484f7078619ac53885c50e66080c1df43df8ea21fa43a5875b077a1d2414888810c3e165456284e90e990cc63a8871d0fd21d2c1de83310cd618a43a4829106a6220438286190116218c56e83de8c531f5c3a785470eb618a433a433182ae22ac43583310666055c3ad83c30fd91fa63a8875b0e3a055c26b83c30fd221ac1448b2b06960dd404887ed98ce19d23f4c6210fca172c33687e18402271433a47d78eaa1d6c23c8cc28fa71d4c2398751084e0aec38e47cb89960fbc0ff47c983b6091466f47138726239a383c3a5074e2c22314c3750c511bfe59d86fb984e1b9c2b7463d93c60f6a2cfc27f0105058629a895e806f00dc0b045298a1a3162248c4cb0b3d0f961de83e488cb05f4294445389f21f8215dc3bd1919038e03b88c4810f0f1415d4055810e0152069c0d300a9036606c80548107020c02a40df81be015203ec07d00a901ce03980548017002c07140098012038a14bc353052d113e07f8712838b07143914413889e279c2098453088e109431e83c30c7e1b4c37d849108c91bee22789e7084a111c20982450c7b18e467086fb0d161afc378863d0e811bee67086270daf1f0c32c882310b51b4e12287b4803f13540d68c9f003d1b1619e887d01321c1a35cc6570eed1ab63a7870d11321dc232bc77b0e9628cc390413d89aa14f430a825704aa04f230ac53d09aa04ec296849b073112b666488af18890db6209836d00ee06145f54451849a2cf2209c08d0fad0ba617483f6830b1f5c209808d0309104e2298451156506163eb836906ea0e24044836d00ee113c223842507d2104c0c2874515ca1cca0c2c18503b60f0c33586fb0b8a2f22209c4ad0e8d0db63eb80d708a6195c209836d0fae035c61e895b0c2a000a32bc3cd15ee30ca30ac3cd00ee2a342288af5185103fe045874101fe1e1403b8b170f5e1bc435f868b0c2a1eb431ec17302ae1caa30ac6ad01ff022c3a081db0c2a195c3c880ff0c7a1eba32bc6570f5e18545d884028d6b0a4419283c5143a324a32bc08b0c2a14343a081db0c7b18f43bb83790d6918f628687410de21afc34584d705ce024431e82b506ea1eb41a28791108a0be42a183ae8c9b27fc35c8a9f0835185630a872b0c9a01dc3c286c504721b4c3cd83bd0f2214f404589550e821ddc11783250cad1b4e32683fd0a361e42362c6150e56055c0458741045e076c55289af0b85193639581570c2a1bc435f868b0f5e2c5c326817382e62a9232dc3bd1522265433581e303ca17144558201184a21aa318c1db0cb5185632687ad0c62185235ac72b0f5e2c5c33a88af0fb5185635a87770e56135c4eb86150f351ad63d6864d0a12076c141879b077a14d43d78b17132a1ab63c281bf0ce30224291465b828e192a32bc1db028e160445d464d81161d02325c195045e2582322cb3f05022aca321c9df0f2d19064a2864111291626122822f0b1119061ba8289165518fe12287468c7b1ebc1c68740837f12ec28485430f1e06fc0be85090c63150c3c841bf837e05f403b8b3f01ae2c8c6598427048a2b5c42b8be8837f14242a180770f2d057e0df815e8c5b11e467646278e361d1c4f28071848a01c217ec39311c1010602082fd075d182e020860982120eca303c74115f61c6c558873c824b339c38c4041876601040924605874a125447046038932126c0014601819e256c10c8113068d17f6108871c8bef22343ba45f3899a1324192875f0e461bfc38545e596b617822efc5c30baf218c0a3881a8bab1dcc3a58737025a1c82250c7630e6a1d24096871e80bb017402d84a08ba708fc3a645c98e521c7c5b687208b5f14b408b852a8b57000c16484970fe9169639b8a9b0e41166e08b852c87970f2c3c0404180822bb22b5c729085e1c9a098c3c90bc204c41fa45618e561c744dd87288aa3265c39245418fce23420ebc1d709810e661cb83988a5314d409d852d18920c2618482c88a4f08e44af4525887a1b8a28dc4d50a7a13c2277c3cd088e268a1ccc399000513162a384c4895b1d6c0ee83d9081227742128c8914361ed2248c22f084a111c3d787c30cc6159c64b8cf088771244249800287cb11ec61684a685db128c679873105da12b212dc7e71165043e0f0855f131d003e0878c3d0302085c44f825500b6135c03e80f1001e1b244258389117a0f92087c4d7021e060c26983d300aa01ec03e821904b624cc001425b89ae017421d825a821f135c10b821b08ea043c44f800308770e941a4416198fa10ec0b044878ece1dac081876288eb086c10b810f04b511b612b82550005) (q (ReplayFast.packedGroup 6 0x109421c841d0f121dec1dd832518dd04663a2871b08720462098c51b07fe14f426a829503920aec058817105e204c409642f18e561ca43908393069214c4048823911ce0a241a6413182620afe1c9852a82e3146c1ff82bb016201dc095cb8b16b604ac096c1710e8904ae096832502561c8a096c12d05531604306865907ba1f14529412d825a1caa150c7750ef610bc2d2429589aa14f457081c98a5a14ac12a839882e32a8c30341318ef61ddc2de877482571e243c285bd0f0502c626a8295016204c43fe84950ca902c63dd82bb01620a540be879f17461cf467780770f021a1c35b86e90a7a135453280a90e4e27ac2e185c5106e21942e784550bb628940a188fd140204ac37180c70192032c1b785570002140c2c885ad086a047c0b881c904c50a5614a85490f3d0a560588ba305521eec3cd82a9057602c439e82a100ee1e0467786870d6e1ba414a82bf078e0f244f785d10cbe280429287c2857f1604401429580ee0a543c042a9816201dc3c08cef027a2d6c5be865f0b0a0a5619284e90ee502c639385490f3e02c43cd8295027a1e640178caa852b15243cf80b10f361c9c51982ba816314f426a872719d21c3c42c8763056202c43b941c183c21f720d8cc130eed04c629e8139073204ea08cc6f70e81041e46387ea816324345948547003e20ec1c98a8716560a6c62f8935020e0ed4170407590c60f6a017c4f900ea0c8c01783ad02321f24293842f0dda1aec43b824501621f4c318856a81630464058402f89f201d4191802f0fae2ca4360411989f201d419186c1101213e403a83230d8200bc3eb80a907fe26fc58383ff063a00ac28c4075823213e402383ad0d8201d41aa8b0705e21fa203ac11909f2138432385e700ea011c1d68077075200bc3eb87f70d822c1c18e853f075e0e741cc87e90346204c3f88097864a0dec04b833c82331f2427c84e10ca6159c02383ad005e1f5c3608425160e0c7429f808b0fa608bc1d783b90732046424b826b038e130a03ac4f9008e0eb403b83a9009308cc1b88b24808f13745ad84f909c219243278647106e1f94411804718321bfc1d4856b0cba2a643f64047805e1f5c3608b07063a138432985670c8e208c32787e50c922d6c212856b008e1bfc3f682491512144413484711529011e27c802f0fae1b04583831d09c2194c2b38649106e1094119850106e203ac1d4826b038e130423888f706ea273a017c4f9061e0c8c27084f9061e0c8c03a83570f9207041d6887710a200bc0238049049206544154075838213e41d6830f06462d6c43b84df0c9e21443f28c07005e011c12481950fa601d4058c08b0f9101d60e084f9075a191c411802f04921444159844313860144058402f89f207041d6864710460ca45ad864f0fca1c1c6038649106e01d419787f70fe200bc119850106e20e1433a4075838213e41d681b1061e0c8c5ad88770fee1fa4097835105222c14324864f0c8e223c14a85e90fca208c2f382a9026206cc44a838311b2253c3df80750bc6155c15f8576838306c427c830f06462d6c0e087e9064f04bc148864f0c8e1f942f3896d11b10706583839309b21b0429f88e703820d220d8c1b1064d06ce1fa81b307e115161248cd28653122c555432789f20c3c1918b5b10ee1b0425187e9025e0d441488325064e0ca4324864f0c8e0ea441b85e90fca208c03b82a9180e02cc1fa83ad05661c1c1c18443136a1bec11985450a0106c627c86c103620eb41788b06836313e4187832309c2194c2b386470f9a208c32787e5099a2d6c3fb82450e0e1ef41298a4f00a2066466740b189f20c3c1918b5b11de193c3f28707180e194c2b3865110be191c411864906ae21dc3fb86c109461bb43cc85590df606c42d982490236144c0588268861f0a7c40a87e9103605961cd82e7061e2caa09fc13f02c9007e29d81390c0a007a40dc81b1057022c3e9481b845e149c5ad882f028e15aa40ac29f16b613e4148881b075201dc1d68245105619ac4558814905713e403b83ad0a260dd45f2481b89f20a445ad86c1064a2c1c2a3856b11020ac430c87e50f9219b408083ad0bc213540ed85b90fa52056440856a8fdb2d6c60388770fee1fc43f68b470f3120461b8895290170c941a8888e9013151c58347fd8a7e24841cc852a8fef110421a87988a4f13742b5815709f20c8c29388650fee080c5d187d319de07ba293c4f906461fdc30c85c316b61b041018b9f0fa611c41598aa50a76149a3fbc4f9064613e43fe84d50fed1ff636084f909e614ec3fbcb8707591fc63f887990886333a3f8c437085e33323f6c42f08861bb437d47e98eea10bc3b947d78eca10bc3b147d3998e1cf23e4c711085e1c3a3a9c3990a611bfe426848914ed151632388230c9e1f9437386530ace1bfc324404f8a8a013a383c48910391c160ed89508d4709140ca465d86fe092428941b1891606c441041eb877a218c41b85e107c207ac27f41ed86a607b2314c243023609a229bc8bd00a907b60f6810087bf1f6c26588b285ef0fe440842bb87be1d5438e82f702ae0aec141874901161c1401382b1114a1d2c2ce84d7101a2e44055875285ef1c741ef87550e660bdc3ad83a788f21f2217bc2f70a7a1d3a17bc4d50e3a2b841ef875502ae0aec141874905ee1d2c14883a70ea60f1423989111456) (ReplayFast.packedGroup 6 0x19d43a341498c9e1f9432387cd029202440ab816103f6132c0ae83f482c308e431f84d90a6611c41fb815d85120d1a0a4c157040207fc11c863f099613640a189491165050e1c9873a827f0e6464f8002800b1c6c0ab802b040a1c0c09f873d0286001426a84d70e8e18fc39b809904021cec2e387e510d61b8414481a113c9001639e84f507fe1d0442a8747000a1cea0a1c71b040a04fc381873505621cdc26b84f509e6100c2a3873a827f055c38186d50cf61a7c1418735004e0ac439b894105ce0fe4048874103a222942ce85a30f9a2c542ee820103fe18a412081e503c6064209ec50d0c7e1b72096c17d0219044e3f387da821b143431340f58f6a1e843d78ab70e61035626b80f4814b029426b80d501eb2cac1a5839516150356052839a816724e466840a58116029420180a509ae002467d80b313721ed2059c009014a135c67d80ff016603540818b6281ab135c3d0873d0f3e33bc1228cc10f8502ce57480b908722f041d38726814b03fc052854309ae002405980ab174d02ce004862709ae02e412286d7015602ca05cc6d30c7102ce4568ba708c610a41d38728814b135c052834906960e4442240a589ae13cc05c80a506ea0eca052c0090c4e0024048854903b60104398828d0b8621941c540418cea19ac2e28ada8013135429e84f30082002441680b901650026002853d0082135417b80ff0b72146c1fe80f501aa00245708077078a210462b80a50e6a04ac38d40a5878a11cc5e2871f02ba1c8a004c0050a92035407a84d505ee010407f853d0b72146c1fe80090e6a1c6c09587448013001406a80f50082135417b80ff0a360ff403b80090e3e1c8c14883251739002606a83c509aa001417b853d014a072462484710a9203d402080ff0a360ff403b8bc50ed60a440ed8911047214bc1cc8089037a09fc10e800900f9035607a80050a7a010405284d505ee03fc2dc851b07fa01dc35d86ed0d121e0c3b287290e7e0a440ed815701aa07242a484710f4e2a141fb843d087e1864310815d106e172c248887b06e215c206ac15703b61d9414886890dda1aec15d80d5043e2bfc2b485c30b8e0f1c1e488650b9e1f940a18985041a10541478163019206ba07ac0a501ea1dd2052c0050a7a135409e861508260f340568b81014903d6002853d008213542dc87370e420bdc07f8bc5027d02ce1c983b28083001428d83fd0a7a135417b8041027a185420983cd16e62e041cc860a8083001428d83fd0a7a135417b80b30726043407a8c490081043629e8b108167001428d83fd09aa0bdc03b80b30e561c8438f87230e521c041518291064a291430f40b3800a135417b80b30eea1ddc62881d1027e209464a86348167001428d83fd09aa0bdc08980b30ece32b42a4876a8167043408980050a360ff429e84d505ee01dc09682bb039215242f98471197602cc095861f0b2a06c2096c291021a15a2095c8cf0545044e002851b07fa04243b2410d800a146c1fe83c50eca1ca43ba810985621c42058c47d18f502961cc860900050016052853d0a3602c409d81c3000a12542588ce50005001628d8005080502c628d8005014a0e6424b8402800b001405280b10a7a01dc08483990936125c08682bb0226043415d80a502120e6424b800508e202c467481490a9204b2086c0a5021204341cc41138a1204aa084c5490a7a135442c8161014a11c4084811319d5042629e84d510b202940b081c3000a11c405882bb04b204241db830b025a05242dc80ff073e10e4234412d8e5e0ef409641618a7a04ea096c25b15fd04ae150812b03ba04b2002c53d072605c40028113862a0eba002c3931096146c29e80a502c2044c002800282273124089861482e314f4052851b080605861c98497092a12c400183b702122552052c53d09aa0afc052413f8a921dea052c53d09aa0724052816119d202c428d8077057607841de840302fa08ec647813f0e461c043908325157d04fe110823b077a07840ab87db18de170c2e385f310c6173c2d1876f0eba1b7c3558709088a083c195832d004e031c09f4161814a14f426a851b19d2072415d80b110b205c40a4824b0c2a058439787ad04760702125c0a50162135429e81c919d2146c42c81710292092c2a487ac8497135429e81c90a36216467481710292240c1cc81bb16e608e403b824b04f609cc21183d500a9092e44581c1857607843ed85c70fca2e442a487a682e3135429e81c9055d052603b82bb047613e435c811902621e143958325077a31ba098c43911fd0466110865f0cc617142b38cc504ca07440e08700814b02c41de81190a7a13540e482bb014a1cd438d856905120a44389873681eb14c45b9860a814b02c408c853d09aa13cc28d8295039201dc201820501ea02941c982e1105a21a411c80910bca170c0fe40f580ee135429e81c9057604c4279832501ea02dc4164131904e1c8a07ac9a50bbe1c82052c3bd080605f464782bb0baa16142bf85e10b0212842e886130b461f942e185b705220cdc2b28445014a301c07a880f036605040a4823b14da280406386e30ab20bbc13741198a7a142428d83ff0a7a1354279829503920aec0588077026214ac1c9820501fe04640b887230e42092c1de8325055105c626a853d03920aec54d86150a7a1354295839903760e4c0e482bb00ee))) (q (ReplayFast.packedGroup 6 0x6e0f0875680330e441ca8002802f016c355816d09ae04fc00d801d00320eec1e283bd0d761adc209801707ee11c40bf86cb08f213bc35f417f8a5a23845c081ac8033301c00bc6210b96169c02d86ab02da006c00b80190d3607fc10081e10576229412286bf003e1b2a09fc13f02db1b0c00d801909c2193c32387e502d904fe34d801b002e006409f86cb0a761afc452859d101a05b63e68b13180d04fe34d801b002e007435985470d7e11e41fb86210b4e229202dc16d0d5e0c9402d801b002e006400e813f0d86078c1a185fb0bd21f9443583f507ee1adc1e284710d76104c0bf86cb08f21afc3598547097a0c2c18e82a50d4d05fe00486b2827f04fc1a8817f0d4d04fe09f816d82da1b0c0ef81830d4d077e00d8019003a04bc32786470fca179c1fa84c911b1060e0b686c302ff006c00e8283030505b603b86cb0036005c00e86b302da1afc23c817f0d2e0fdc30f85eb0a921b1c08186b705061a9c1a982a682ff006c045869f03b618b20b6c17d0d8e05b4045869f02fe20d4564416d8036005c00c801d0d2e077c353835314c602bc26685f50b0d042e079810a80b7006c00e805b0d6e0ef4435861910c605b445a86ae82db05b4361801d0036016c35b886b0c3e165400c83250686078e35983790012010202dc6b302da1b0c1fc86bf0036006400e800900b611e41fb861f0b2a0fa4357832506f20d0a0b6c01b003a05b40c1c9270d6d05b60c183510d4e0fec0b6418389ba306409fc6af064a04fa0b6c4dd16b104fe27288a3144103660f18cb6819f060c0bd80d9019e0b1402240e78f0a05f43c340d3867e1dea008c0630022005c2b7406380c61b42034c473103d019e29f87fd1242125409f406581a60112031c06700c6039c03286f50b46131a032c6e500ca152437c406580ca1bc40338069051a18d4255847902d9019614780651862088411c86d9048a1bf426a801f001214ec297852d12b60c22147c5db051b1684033806301cd09be1b68c3b0fe5096e12d837106de15d212dc50109fa08cc220857482c3035c0b04259877a1dca125c6c30d1a1f02123c3cd178d08a6020821d80121dfa0b6c6fd00121b9209ac16d0269082606f821a83ab01043d941c9940a0b241b340b7879a02da0d8c0dd071e0da20bac3cd19510556249841d02ea2d3209bc1550916091c49540f5850e0f2c1bc81030f1103560ab8a48816f0db46544081816e0b9a020c7970e6201043b6805b0f5e05f43da808101161c6409b84d705ee1e841de80d5051221bc2b486190576003c017807481031d1c02d87af098a0fe43d083bd0e62051c0be87b5045e20ba02dc4a30392016c3d084130362003425181c900b61e841e68ca9050a03d40c1808081eb016c3d084a3039203d45f641b180b61e842cf84a30392016c3d08041045202aa09bc77d06a607543be80990522055c497858b0bfe132c2e581b081eb150c40b405b80b615243da405b894601043b6843907b202943be8ad70522318430640418082151c3d782830f42150c3da84390e620a7c348805b0c26218c330863305da041202dc2830082151c2a187a10f6a241c3d7404180820ffc02d874717a20724060c6c90a6d016e0f4805a81031074210830305a1016e05f80090e8e0a0c004854901e9010602d850709e2134402d80c1062a0c6405f800900820a0c13d8081137204dc642810d01fe040c37486b70d0e0ad209bc08d00aa011408c89d509762f840af81368233260424f408189a207245f6815d1636000a020c4f109a2016c0608315017e002402081c917da2c6c24f82730835010605f800909e2135c020844f162e1cac3c2877701322a440ab8c66808311e4060830b00821c8c12281d111d5010627884d701820c2c020872f0ef607440404041817e13c426b84d100b6030418a831909ee04640868203017e0024141808d050e335402283790fd6026433580410c22078415d8273179600bc56b8cb28233002405f84f109ae0a0c14387eb14e2041e08187268103041c255405b817e016c07f84f718ee109400484f109ae0204141854901722ba414387c303b6162412288fb0206197c1c080190ac60cd43748b2c80b7030418c80bf001213c426884d70a120a0c005c42508ce11bc143803f033a100408c8217082e11d410d8b8f0ce6016c03e8aad0015046615d8bed095a046447f40c1875e13dc104802b01820ee2104c98b09e2135c55a40bf8a8e0ffc4df81df09ee0c7410480bf0341082651d805f060e067a0efc31d0a8e0ffc01589bf0a3107263cb8549174d07065f08054837b266c3b841718ee21dfc39d81710e1906c662a877c835f14d42784171864a076c55f414381320d4c12e406b828601ac636414397a6050c3d7406b801201aa0b1c7ad08e61e9a0b0c15d187a0da41b583010005057606e87de82930d44104414380121e42027c83909bd00561e88330800b00143a180150e8a050c0278746828700543a2813d90821cea04bc54115fd013e09e89e51412013c39d40158e3600143a181570e061b5433d869f09c2192432786470ca61f9441187cd0ace2bfc39980970e7201dc3a3863f027a043400a832914120144478820108e219d404a83750672077c39e40978c8e179c3e6874302ae1b5433d81430e6e0d5404c832514be025c16541438c8e208c0a483750286) (q (ReplayFast.packedGroup 6 0x1a140b4873a82db01c43864143827e01c426a800b00821dfc0a1809903da1d820a1c13f09aa002c038877f064a026426b899100821344141878d011a09ec14083bd048a19d402a8045133219ac15d85c514fa2f8209fc07109ae1dc2012c02503c20aec00381db09aa04b4020402589aa135c00580711322010433a866b0b8a0094003808b09521dc2012c17d09ae01c43b884d50082091426a84d7001601c44c880410cea19ac0de85850cde159c2e285bb0f221cec17a83a7013a29e401281f0826f1cdc192873881eb057c2e2816c81a703bc01540c388f2055c49688930a2a19ac2e288ab07bd01c6268807101a60fe428f80c300e2034c1fc85471909030e069807109a2023406140d380e2034c045800b09aa010426b80bf01ea1c84391871f0e0209140a140f580e202fc069808b09ae03d43b9870f05621d8a07ac15700e202fc069808b09aa002c0208137024a1d7c33f80f4826f01c405f80d3011a135402084d70c36289c23889f2824b0ef40ab85f30522220430c861f10c61654230892f0e1603d612281370341034e03884d50016010426b80b982fa03d405c80d306f21a0c0c2873881eb1a043bd81850e6d02e612280b90a260e3433587390bf20c941a18291017e1cd205cc563048a05f4289866b115602e40c287391836265405f89aa81731e7c3c48745077a0c9464e40718016135402084d700e2152414380f5048a049457481db071a158c0c180b8824b13542a4804109ae002c03880f50cea19ac2fc85c5048a0a1c268808d0116049404c8c4d0832080415d8353029e121c611827b038102e63cf8789077a2652038c54909aa010426b80b90eee1c8423c807081731354020819103ea043405c813f01fe11e443a866b0b8a22ac4a3889102b6055c33c88f302e904fe14184d50016010426b824b043604fa0c8c28309aa002c02084d709a213ac2768251011a31dc103824b00d6064410dc1570435094627684eb09aa002c020810d190a02e407f824508f2076c0e288b111e62652125c7210e461cac38082970e3d086e2f9837911261d7c3c2870b125e11e447a413f8506135402084d7032211e43458777089e1d9c5b08099004e0d4c09f8587015d06460ab850f0cd617142fc88ab07e6251c1fb84c90996086c340875d0e1222c453087cb04a2024c0c8421b82ae1b1419981fe81eb0a1c1bc80f50f09036604c8200802f005c06c406380c6096a10bc063049500e6031803883c7005c03186a283bf005c0318a668163005c03180b08393005c31e41c380c6005c37d41b180c6005c3184173802e018c0b941a980c6005c32541a180c6196a01bc063006d064600b80630321065600b8063067100a600b80630051061600b80630569060e00b80630599047600b8063023905fe031801704e905a6031801702d105e6031828a82ef018c5a94175802e018c64c416d802e018c6354161802e018c371415f80c6005c0ca4155802e270209fc063002e0cea090c0170351046600b8490822f018c1b94115802e155a000c017000103be00b855481c7005c03187be818b005c031857c814f018c00b857880db005c0318572809b005c031804c80bb018c2ad405b80c615d2021c0630ae100b603185588057018c2b64025802e154a006c0630fc5002e26b84d509a2002c59f84bb01ba00342128025033a085c015827f169601f2015c04102be2f8406f8bad04f60dd433a80a70cd5003626b800d00162cfc2a484d50082008c016802b017e27fc1b383750cea2dd4335802f014d00b613f82df00f900ae005806b09ae00342a484d500820a1c5c582771966040c5d5805d0ecd002e016800d005629bc2a484d509a2010c046808b00160d940718055058e011408c89d48017135426b84d105ca002a021c02d001a00ac537854909aa01042688ae901fa0aec0d8800300860b941378c29155a070c354404394de06c400184d1163500b602d800c805713bc0158089017e00b44f9402b89ae29bc51d84d10056068435089ff011a281421d897c801b1354268800d050601b414080c50086311c13d808d00aa0114225817902aa2d72021c0430a150316006828100da0a0c26a8041018a311c07783c31392043415d84d50cd619a42e289eb0bae17f2077c16105a5031603684d504220aec090815d087501b6006828309aa304202ec645167e09ec25d807d02ee0172006c00d022a06fc08b80ef084a11740ce8795018a09fc03640c580d61354020873b018a086c15d87c713f219a2062c4d50e760104062813f08a20aea09fc4d50e76010410b8239177a19643e140ef81de003208bc00d022a03bc0128b3e822b02dc006c117022a003421d89ff1409003608a811709ae134409089ff03920d9c20d800d12f50486268844d02c22d3208ac4d5008204543b0878f052209145da4115822a135c26a87750ee61dec62d812106ea1fe430c863a8243135c26a80410bee055c3904117822a1354623411589a205f40df89ff01c60dac22b8024801b003454f402d805a10ea061c3f9100101b602a84bb00bb1354268857b08e9016e0c28174805b00b426b800908e20174090805b09da01b42a383b280db136c0208375022e044410c83c30576145c33585c51156269403680c308262772061c27d13d5016e0908547018613dc2588115076d00763ab8c6f0e59) (ReplayFast.packedGroup 6 0x90c071426b845e2c7439c425f801e2c7212dc00f09c21e1a128c5b103a508a61e48000841303f438d41fd85020214022401580161a4c00a820483f713643028921000606b464f41e982b609040fd40f78ca6159c32387cd048603dc13340b1894a02c407cc26501f209aa0e5c2331351071e00183ab0692227c61e40b9838e02fc005854709e607a40a1808103fa071c0f481430412072c004804103d202e2104c00b0a8e13c401180890895071e00481c683fb002402081cb005e1f0c32c88230cbe22ac30881e903fa02fc2298103190507f60fe88b70e5219042e441fd8f3219045b741cb801205a40e3c041045e076c122818500261a2c4338678836b19741be80a682a7096c3b941438016151c532412b857603f402040ad8a76002c056859b0b5503d63c8878f00d60942047c08f153d02be0fe85c1015d03662a480c280db01b408f40c3818603d406c40c38ed6030c09581648187030c3cf83bd02561c5c3bd899f0e5d01b6036859281b303643da80c3137104ae045872f02ae03643da80c30f3e1d142ef8890820b076c2ef87da8187036436980c302561e9a061c0b705061e540b487ad01b21b4c082877b0f6a030c397412b850604145ed80d9176a1ed2082c00b020a0fe40a141058f2a0a0c05240f5817e1e5206cc0090f29034606883d307aa020a068c64d036a180a04bc7b10f4a1eac1e284730c4501760058375012e03444c8800f0a761c943c881d101ea18d432f805d0ee20dbc1b8837b06ee1a140e3878d156e10e445081050e7613fc238829f046200ac0458533014e054c386823901b2218409541c783960344007805d0d0a1dc41bb837b06e20dbc07a865f0bb61c9404b89910a761e440e8873b045e08d40e341cb81a2003c02e86850ee20ddc1bd837106de03d432f8725012e264429d879103a2022c38681cb09fe08c401580a702a6090406c85c70b460a0c09541cb8e4a034402e8771001e1a141bb837b06e20dbc07a85db012e264429d879103a210fc27d81c78056099412080a680bb03443b881c70ec2003c04b89910a761e4407a865f0e4a285c1bb837b064a1a142ed84fd0a0210fc119805d0056164c05381cb04be047a0e3c0d1012e264429d879101ea197c1418b390f1904ae4e8876081eb03d409583cd034104ae04b80d1132214ec3c8878d0872184456b40f5812e03444c8853b0f221e3c04b80d1132214ec03585c50e4a003c21480f50ee20d741b7837102562a1439d412b8d0a022c386872501a2003c1bb837b0f1e10a40e88097132214ec03588a1127618cc11886250056103c05380990996206207ac78f0e4a074404b80d1132214ec03588d715d61982068c0f50576078403b80410e4a2bfc2e185cf047e0dd406840f580ee0104122800b012e13e42a680f50f1e0dd424189c30cd21fe43c6812b002b0054269412b8e7629c439240f582ba0dd44fd843b186a03d204bc00b06ea04ac04b878f10d226440e382090575071e04b878f02560dd443489910082082c11f81c703c211c443986690b9e03420e3c72502560884114866715fe071c2e184bf084a2c9a04bc00b06ea04ac137899102760aec392852b08e2055c04b413b801604ea137c72500ee01041228b8484b708840e08720825704ac63882ba84af197c2e28afe8453002c1ba822902560fe412d813b8a5e14ac12b84950275096e005837513223044104c15d13f622f421d817b186a0822095c771001613e43c8825b188e0a0c3b08725025602ac3c7425b8f22002c1ba852f0a56095c238813b09321e3c128c429049b1e443928617175d08a61ba822900fe2642114c2bb044208a41ba83c50f1e21a42a88790845331c43b883ff0ec21ac4392421d8e7627e410dc5c3199505de324864708aa1f340bb41f1843e2012086c7250d7a1cec3db81db021a0716141878c8353022c39d412580b616d2086c1470b7e07c2073cad10ea5003e10e800f05760104391810d0f02137434181c501ce1e242e981250e72051c0ee81a8824b1dfc0e28785017e151c00585b902ca0492007c00f0e7209343c482290081070621c81d11505003e12882030436003c0e081258ede01043bf8723021a1e0405f81250ebd07060e0804084a304343bf8781049a1e24020800b09e6151c081878484371e0c10d8040849b15243bf4229821a1e043918683048a06c210dc723021a2b8c3c0420188fe038a086c10d045107b61e688e482e709140b9410d821a1dfc2a381c183821e120ebc24502ae05ca086c10d0e16075c3c2872303da1dbc3bf82b1017e1d7a0f6c1d70f0a0fe44df41d7843a071602081c1848a11e4288866b0b8a22ac1ef8722821b1c8c10e8041048a1a0c0ab810d0f1205cc0458738821b1c8c26e80e702fa07041d382bb000e04320e0c1e1049a07120dec5c514ad06d616d82e6833f14ec3fa82e305f6067a0d0c00b09a5044e0898b90832302b4005800908ca14d40be813b159616ba0bac3a512dd05b602f849503ad04ee00582c900062cd409d416980160bda0a1c4f10a8e1e5202bc06b00ad04fe076811680af015c3d240f5987e05ec104407180361602010c0210691009626586470f9a00a408c81b50189002e012800b00e21e52005c13f00e2002c26a80410d0a1dfc1928245028603d439d4143811601c426a80250f2a04fc020816d0286)))) (q (q (ReplayFast.packedGroup 6 0x122408d8441023901ae594802280bb00240be80c3001602a4003877100ba01ac335806d00ee003c59483250ec20d4c356406d800e0aec464804080d700240038771001602a4282401f8bb619ac0748269109e1974036400b80121c3404580090e4a01ac0be844f000e0aec26e873b141a0754005832f014604140e2801e80d700240618007043600243868007057627e40d4400b80121c34003821b10ca14d400480070576002c392806b102e16e43c6869d0e75008e1978009003e01d2004c007057603640048041001601ec0b4854709e213cc0118203078601f404085c30b8a218c41b85db0cd62324427837500fe003c1e5837906fe089c1de87210d021c2422282210239020600382bb03c21f6c0f389d31349008e06c80b9000e0aec38d802304ae23fa011c0070576036403d80b90016151c42c816918361c6c27884250046020409b8c6e80f703640048041000e0aec04180ad01fa01ec25982090a961cfc05b81d10012010400382bb01b2088411f800f152219bc2b3826480f702b400382bb0012010411f808300f60234052844f0ece009c2278353000e0aec0f08099015d0236045800900820cbc00382bb0e0202cc52b85c50cd615841e6808d040d02ce004804107d2092a056c07b015a02043bb40ad80f602940408720814b001c15d8a3301b1020e00382bb0012036402080ad044208fc03d80a502a603f4041808b016502b603d80a501fe030203dc0ad03ea001c15d80d900f6088405f407b800e0aec05681e100120f0c101828301b20104005844f0d161cac3cd822101820e1c418826711e220dc03d811b11fe2bcc24482d90239030600382bb01b20884345800900820f0c3bb831b0b86171441b85cf0bb619ac47f8af30d2a099c1c18a9105b203ac06640bf8012001c05683c304060a0c15d80d9008202fc0598152817f001c15d81e1050603640048041070e259408340b381661c043938a57142204c2059c1c112ca1c3c0de85da815b0a0c06c80090082001c15d839f096604ac041c71b0e7a08fc0e04081814a01f62a388cb123e01f203ac007057605940458210803f007c03a407d8102059203ac0090e4901ae003800b0a6a064202acbb70185007e003801f00aa01ac3bb8bb70cad01ae0f680550016100c0d784f501a2030410240558012001c00588690a76123c05681110a5a06b40dd81b8803f007c061817d00d6055c00382bb00aa314c2a087a280ab002400382bb03c21e3c0518112803f002400382bb0ee2007c386808b0439007e0548164800f007c03a8771000e01d403e805507b2020c6088b290ec1020e003817d018601d403e805505221e3c25a861903b221aa03ac00702fa030c02a83d9003e01f400580090172151c05f80410a5209145138291176a1cfc39485b90211001e03e806b00aa0ef41ec801f00f601d45c581bf000e003c6028b9b064a076c41981430e5501ee00480d919c6010203ac07d00d6093202ac4dd00ea0754004878d00f6137403a81d50a760fe409c801f001204ec594819f00aa0c2203dc4dd00ea07540048bb70166030a03ac01f00fa01d406c8245018605f44e4866b115601ac31d807d00ea030c0df800f01b209140be89c90cd20c9403d81db143a1e3a03dc007025901d603e8b87048a01d403d866b11561714122801f00fa0a0c1ef85c880f7143403e84dd00ae0acc0b4864280eb143400f807d17d2144433a82b302d2017200fc07d00f6020c00f8041170e01f4041801f008203d4557807b02fa030c0178b5b02ae091403a85c30cd21f8207ac08302fa030c03e807b005e007c0208b5b048a24e42884083810601ec03e806b01ea030c003818081eb020c059c07d01e9020e03e807b16b6002406c8041196600bc059407b80f60f3c0d0407b80161fbc03d800b10960d2c1828083002a0a6a0a1c4270e5101f60a182190016050c4a186c900f9050e00581430d9201f400588bc8287240400586c90016134c0c3815d0472050c0c4852100120eec03d8083109605c20c4c1870016020c532414382860214291414395ea002c26983bb0156061c0ae82390286020c0b88935038d050e06180b915d2020c0a14187801603020aec15d00ee0d3a0c0c7910f1a1cec3c788df0e49004e00981f282f70aec3ab40d3857a0ae4069412188ee326a088c447079a1074141841b15de2b9a067c3d50de5033611f812104c21634016818b0199003e007877e80ab04443ec4047861a11ec253400f801e1e1c12f8739008e12743c44047819e003c3c3804709c2199432340478f0a011c0998788808f1e140c3817b04b6192441b824500a2193c32388230d0621440af87390a2211c40c0818909fa109411887e5031e011c046897f0f7201520c7c68307b2023402282d50e4626b401c418984621a0c09f82d507450606122868303021924329826b106e159c0cc84fe82f7003c3c382450d061d340bd81e104421384324826b106e173c0c7418783fa061c0c4800f0f0e091434184e104d719240288837108e045a0fec00f04d5061e007826b0303003c592878682f7003c3c388ed0e99053e13d81fc808f003c3c384e10c92218c00787870f021e0c023896a8143194c2b386470f9a19242e7823b0141033e420878a814307841108923130e08340a780a080cb06040bd80cf00060b0c0c3806484df) (q (ReplayFast.packedGroup 6 0x11605983d3083500060aa840d000100de2408200804325fc01b84d107a6008201bc41b089a00dc0224059813e02740554019817a003a001c01905360c840018059068d031e05f80c08143008c038842500d6031c44380650142018c02e80cd03aa03440bd89f90b862bfc03b40d18a7e00240ed81fb00be1ad403b40cd80ea0612063c4250062142c032404b80d6109402540a180d61094141804b8142221c025409b80e61422043c42d085600aa03ccabb00b901a60aa804280b7219434e8076809701c40368427002d00c6038842900d90046008873a804f136445e8341029d004642080110e7a009c00587410e8a10e402e8c1b0c6d009e02e80110e7a1cfc013874509c212d432440278012004458f873f00ba1cf460d867b0e822a8c5cd84e11042226c324864f0252218c31288e9034a00c452e87fb010e22840a582bd0b2e16a405380ef02de032419681e5013601e2008c05d0cf6002402d84a300161cfc034873308b21d141cf82830e6a138459286490c9e191c329836f06e220dc2f487e50f9a159c47f8437005a16cc2f8804b0e060d5c06683130556034401380c7002103461e28a7f168903361e284851039012e2d9859101522bfc0d3811f0096031e0e980f880d3016c005805d0e7e0f14004873b0a7e07ec39b8283064a0c9c39a405b80ba19ec3a080c7027a1d1406880d70e7e118c1e280cd09c201a446182330462192432782d70c4a23a43f2805b082204844a3816681af031c02e84e101ae07b439b40d780ba19ec014871a81a304f460f8744819b1d1402e88c11299031e39d8aa3018e14e440b40c780ba138432488370e8a03343a0847d08f6017433d80090ca6159c063873706f6038c06888c309fe0dbc1b8823100590346252843f087a00b411981cb164903361418aa300ba002439a81ed0e6e0c940a440c783da2a8a012c09f004900d609183b0806300d4018400f86d6003a061c367001d03061b4800e817f037c00740bd81ae003a05cc0dd001d02de1c4800e81670b3c0074037858e003a018c031006d02be1f181c8815b23cc0b94007800e0b0204bc007012d02ae0038216814b001c50340a3800e0e82050c0070645023600389b28117001c5ab4083800e1b32040c0070f9d01fe0038ba480fb001c605407b800e2d5203bc0070e5901d6003868c80e7001c2a74071800e1e92036c0070f55019600387b080c7001c3b4405f800e1de202ec0070e85013e00387148083001c26d401b800e101a00bc0070f39002e02f84490016017403b800f0946006c136806b021a01043b883250f2a0dc41b7878d0d0a0ef426f888f0c92218c3928061002e010a020c7950f1a043403b800f0a1a10241de84df009e1924119823110c620dc42484fd00c611043178043002e01b200dc00700be0104224800b00ba123c25180230f26043426f801b0f2a192441b887b0e75006e08684df0c8e179c32787e50c9201dc00787710e76204c3ca8077001e0c9441b850d08120dc41b7878d00ca17bc34283bd0622033c021802b00e600043158293003607e2036c4e10c8e1f3432787e50bc207a40aa8159128e249c179848c80bf01b402f8ad1091e017c03684490016001c3e7879309c202843a7405f80da017c020807704aa09cc4c6406d89b2123c0d6853300da01c4469800280e3001c020805d091e0a6417f82f9080a107c260819b02d901b60d688e680cb1d3c4fc873a8083002c212805d00d61e3400ec61d15ad006e0d9848c8017123c02e853f05fa0194005804100ee003c00e87590ef61e7c192801a803b01b4003848f00ba14fc17e800b008201dc00e800e80db123c02e800b0082102429f8753034601dc007850d09461384324864f0142218c41b87e50cfa1d441de871d02ae22cc030892705e61234031862e80cb14fc284401d8ef21e7419283bd0039002e247805d0a7e08e4032846d0a12002c036831d0a7e042c1dc406d863a14fc1dc83af02460e64225867680370ef4637872e80170bf4204800700ee003c03680a900e21a3400d87790eae1ec43ce832504420ef4087800b0bc216042c2815b02b2027c04e85d90c1a1744222820d041e031c03a858f0056047c0c5826280eb16a4077818d078101c6036807500e20c943bd874b011628c409b4075899609641de86870ec60d44097864702ee179c409407180e20c9c3a486db119901c618f8a5480db01b400383a1099a0c943bc877b0e9613941108649164a173c1b0820e80db001c1d0806d0f3a1a1c05e87510ee613941bb81e102ed01b600383a1077a01b432384e300361de455f871480db001c3e685e70b0201c41df831f03c207dc46c874880cb14fc1cb8317075d0176032853f079a123c223841b00ba01dc573831704e50196055805d091e111c03680cf079a106c03281110a3a0862036c06b03da043410a406b800e1e4a02ec447048d015600388ab10a2138415b40418a7e039a011c007163900563da80150f5e04cc3cb40158e321ed400a83d70f4100561ec84a30e321ed40ea80890a462e22005c1e10abe1bba004c077001d001e00382bb00121c94005879109ba00540ea89970442015200ac00705760784004800b0f220764316400b8016002439280a90d0a001c15d817d0186088402e806b008208fc011801503b2078433383870f1a22c40e6826706b2) (ReplayFast.packedGroup 6 0x5fc3c7400d80060014623800509c2192443188490f2e1cec001879509460054270864910ca08dc592800d028e011200ac4e10c9220dc1de88630032191c411864f0fca214401a824902bd0016002800900220084270864910c620dc4328849005620442f787c30882010c512803f002900ae01084e10c9e168c00187ad0e5e294c06a4015802a10e40f54021800a004401080050006002c3d3868f0a7e0ef400880090e5e00ac266832506561dec26c839303f60d143ac8289024e1a7410f8a9b0c3216dc218843310da173409a81610816084a015c3bd002200f42704021801600ba00ec3bd09c2192441b85ef10c610e430781eb07c213fc615814101da01a409f400d89c2191c411864f0fca1b9c3248c27077a218c41b80190ca6159c00e8a8904920144092800c803b0ef437f86e7006a013411985b518722c9200cc44309fe065c1ee4005800a01bc270864910ca006434c8730803301bc00284e10c9220dc2f788631092191c411864f0fca219400e801902061b9c613872b028e21ec01080568033138432488370bde218c42486530ace191c411864f0fca27e401580190e3a00cc1178545006900ae1de86ff0dce128c00c88370bde1c841c1887b0386029c12881ca8033219434c4005800600740378ae90cf61d1c60d871b09c21924327864710c6309c3f2882300c21b9c0398737000a0064010c4e10c8e208c0da8049005500163a384e10c9e1f9432388230dfe1b9c38d864910c601843e6867b0c7e001433a805100420dfc0ca40738e8e138432787e50c8e208c37f871b0c92218c030867b0706070c31f8050803b0074037402f805e2d6c2708a4b0c9219e40bf8728803b00bc00e406f8006294c5fd403d807a192202dc0b50971015e0228116809f138442881e2808b03b40f9403381ca204422580b70066030201dc23713d900d61de86ff0385008618e832f0e8e02dc01a863f089614440ef847104a600845704037800607540328075011606c200fc0c30182014c41e40158e82076c4c9400f88aa08a42f0400d84d2064c1334003800601ac00a8283001a0054007800b0036269a007c003001a2c7c270864f0fca2eba006c00f007600dc251802300061a143cb84e10c92191c329885110ca208c3e6856706fa1974194804d0b6a00340ed82450fa2007c53c81d28077000c011873a806f000c04d4027819208f200ac03b163e009c0368027004600ec008801502f600dc2ec821f148e01da01bc02300760044013801502f6016c00b4027802a008c57080030076004450f874e802b011401d8015006e009c14084d9163e037404f4037806e000c3c64037800600ec58f80370ce202aa01bc03b163e008c00180110ec2138432488631092191c3e6864f0fca00243c888650e1a076c06d83bd01a2178401b8243012a1f5201bc0c5153a055200ac00300d6000c011803b021a138c324801100121e343b883bd00dd003e0018023006e00540074045800601aa01fc14102a900ee00180370075003639d82f50126076c00688908077000c035800301e100de284829d00e500ce02280b90875005604480d68007210400a80030112036200ac0150006022c0ea867100da01c4534866d11d2015c05088a100ed005600180890a46000c05484f9002a1384323882319a1006605b89ff0185000e0998003004600dc04581d500da01745018033003205ec10f8807138d00ce141828100662fa452c807e806f000c0118a03006e006457088530cd602f4570887513ca27b410f855d0ea900de011828305022e2403d803315c20f0c03f81f117d100ce04f8a390a1500665018523120200fc0a7400f9406003a001c133004600cc04581d50032280c01b800313fa01744038be88007008c02e821f000605ea01bc023002e017408280768033008c02e806d009e028c02f890f0132170c2e2825d10ca19ac534807113fa008c02e8523003205ec10f80788067023c01989fd09c2192432388631046008c291850b084a2a7c1388005006e1e8445b8730806f19d407e8375055a0d1c3008b0a8067023c4fe80230146139c32387cd10461924431803b0a16109401b80a309ce194442f80330c8e179c3e6864f0fca1c643b687af02f21df201bc24519ee03fc54880f910f2144439b837f006e1f5404980ae811f00ec047809d0046280c00183c300462b844388be9017b1d1c50f875a80070a1413f821915ea30f4001409d8146139c323882301d203343be408f8046142c49b808e807700ec4fe803b0046037c05184e70c8e1f344118523003203d433a8375013a030200cc9ff003100ee05f802301be028c285803b001e02f41e184e70c8e208c3e680f501ce29a425740bf8046037c05f850a81bf02dc50180c0817f13843238823017e037c3be40bf817e11ac0ce84250802138432387cd02021cfc38887a901320baa080c4e10c8e1f34324886312d633da07fc70915221c6207cc7af15221dda006c455001903d638c875b189a1df2007c00f139a030206bc50901ae142a078c7970c861b3a074c10101bd039e18d875481bf1dd40b5877681bb05d40a8846d035a27a206cc45f110d035e22f807281a30ef423d881c819b1ebc3b687a90bda075205fca0305ba003a059c24104dd02ae3c7878d15521e4204fc46b0a1502760788522808b02f4022897f017d))) (q (q (ReplayFast.packedGroup 5 0x2c01a805d010601b40ea847901161a92005c007000a0f6400580210e8e1ebc34884e1045e076c324864f0c8e194c07b8b25028a00ec41b88e90fca1f342b382350f8607a421e801d008600b44a3859901c605340ab82e91209002e009800a803b03ec05880eb0059002e00380790015004e00980070c7e282c3a0400d82ae192432380290bc21f3423d802503fd002e505802e800f003401a8083000e002c05080710022076c00483c5003a017c19285810cb213fa00ec00709b2003401a8011003a019c0bd89f90476170c13c87d4803b01ac006c00d000e00440058009006e007c00c803f03b60f1440582830039003600384d90022002c00f803f002a076c0ab84e10c9e191c3f287cd001a06da00fc007001f1274008400d83fe0a24048834a800f012c0078007006e007c31f84e10c8e208c4e185110e7e11c41e68447019e1134006401f809e004e270864910a22194117801303c5003e270864910ca01ca006c9830f720212003c007006a01d402e81d502f6077411f8182800f001c01b83d90946003433d874700661ccc11f84e111da1924323865300a20dbc41b88230ace007c47f400d801a0084518875a801b001c0158045001a01240ee84e10c92191c2e7882300c2009c1be824f11920d8c065800f018900ae1cf800715c20f0c0f789f10b6e20a441185cd0cea0d7c1ad885d099e19f4056401f8332270c01c4007805600dc1418041006a07540318083003e014c02f80710142001c1e284ff0b06197a020c02b006e010401086910e8e08bc59284e10c9220dc43287c305b2014c3d484370e0a045a020c02b006e013400f84e10c8e208c02086750fde0dd413f80c680a7007c1e6804109a5007e14180b7003e015c061807700a60b7c02d8346803f02dc00f404d95c20f0c02687d10e350136026839f15c227b203bc7ff01e612da02bc0b70b3e007a015c06b00561e5a027c07900ad012e01a807500ba07540eb807680571cec0158685009d00de00280370016012c052805d00fe14fc00b807703b6002401a81471236276c112832502f607ec02f4037800a017400b803700ed01fe002806a8007000c04b407b8006058a03cc0030da501ce001838a80df000c45f406980060382032c0030445018600183e680af000c046404d80060202024c00317c50116001868e807f000c3d3403580060192019c0030e8900be00187ac8057000c3ca402180061ed200ec0030ed50066001877a802b000c397400d80061d62002c8cd0006001443280ba800b000c0028795000a0054270864910c621240068011003a1e4200ac003001a002c008800509c2192443188490f2a) (ReplayFast.packedGroup 3 0x20c03a8009001a003c10581ed006201c400187c3078a11cc32f8585127622ac02a832d039e251c0d580010b59003e002800700fa00d2006c00b002200140ed800700da00d40418075001201fc00b883b077a10e43e280910cbe19842e288ab1446161447487d502820cb419583e5022a02ca002c00b00220024003800f008a00bc27081db000a0064192800d00290016003800f005e002c00884e10c9e1f940ed80090c9211543128045000a0074115822d03da01ec01f8013128e0cb406980ef010e019200ec00b08b6004200dc01b07d5003e007800a8027193c3f2800b0022001c03d806f00d20fbc01e400b800e)) (q (ReplayFast.packedGroup 2 0x29b41dd83c707920a0c031800f008e031402c859902321bac0a683ed1571003e00b842500350036002800b002200d4003806d03b60024000805f064a000c00b87c3084a00c41e6801b000a002c00480350022001c03681db00be0c940018283002d000e1de89690f8900060058011000a076c003806d006a) (ReplayFast.packedGroup 1 0x8c0058011000a076c003806d00ea00d4004800100be0c940018017001a197c33085bb0b8a16144748a2503d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h51 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h108 h110 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u98 := (R (R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110) u122 122)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z421 74)
  have u34 := (R u98 Z1693 98)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2695 u84 84) u115 115),Z3746⟩,⟨(R u74 Z448 74),(R u106 (R u98 Z1730 98) 106),Z2815,Z3919⟩,⟨(R u7 Z704 7),(R u71 Z1999 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4015 u84 84)⟩,⟨Z1045,Z2399,Z3388,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1485 32),(R Z2751 u125 125),Z3792⟩,⟨Z504,(R (R Z1820 u34 34) u52 52),(R Z2858 u115 115),Z3948⟩,⟨Z772,Z2060,Z3247,(R Z4038 u84 84)⟩,⟨(R (R Z1105 u82 82) u94 94),Z2422,Z3510,Z4152⟩⟩,⟨⟨(R u70 Z278 70),(R u32 (R u27 Z1539 27) 32),Z2770,Z3839⟩,⟨Z570,Z1880,Z2908,Z3972⟩,⟨Z854,(R Z2195 u59 59),Z3301,Z4059⟩,⟨(R u71 Z1155 71),(R u57 Z2496 57),Z3572,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1601 32),Z2794,Z3877⟩,⟨(R Z627 u69 69),(R u98 (R u70 Z1944 70) 98),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3996⟩,⟨Z952,Z2283,Z3333,(R Z4105 u48 48)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z2566 u34 34) u58 58),Z3620,(R u57 (R u27 Z1229 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1426 u84 84) u91 91) u96 96),Z2700,Z3757⟩,⟨(R u106 (R u74 Z460 74) 106),Z1746,(R u51 Z2823 51),Z3929⟩,⟨(R u71 Z720 71),(R u71 Z2004 71),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),Z4022⟩,⟨Z1057,Z2409,Z3437,Z4138⟩⟩,⟨⟨Z163,Z1491,Z2755,Z3817⟩,⟨Z527,(R Z1824 u52 52),(R (R Z2881 u52 52) u64 64),Z3956⟩,⟨(R u1 Z795 1),(R u57 Z2080 57),Z3257,(R Z4043 u84 84)⟩,⟨(R u7 Z1120 7),Z2430,Z3517,Z4161⟩⟩,⟨⟨(R u7 Z292 7),(R u32 Z1544 32),Z2781,Z3859⟩,⟨Z596,Z1889,(R u57 Z2926 57),Z3976⟩,⟨Z863,(R (R Z2219 u105 105) u108 108),(R Z3312 u96 96),Z4078⟩,⟨(R u32 Z1168 32),(R u57 (R u51 Z2503 51) 57),Z3578,(R u32 Z1168 32)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2801,Z3882⟩,⟨(R u6 Z647 6),(R u7 Z1965 7),Z3083,Z4001⟩,⟨(R (R Z977 u28 28) u52 52),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3341,Z4110⟩,⟨Z1269,(R u98 Z2579 98),Z3656,Z1269⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1452 u61 61),(R Z2722 u61 61),Z3778⟩,⟨Z474,(R u51 Z1754 51),Z2835,Z3937⟩,⟨(R u71 Z727 71),(R Z2033 u48 48),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4027⟩,⟨(R u6 Z1069 6),Z2413,Z3470,(R Z4143 u48 48)⟩⟩,⟨⟨(R u6 Z259 6),(R u32 Z1496 32),Z2759,Z3826⟩,⟨(R Z552 u28 28),(R u98 Z1837 98),Z2891,Z3962⟩,⟨(R u1 Z806 1),Z2175,(R Z3261 u125 125),(R Z4047 u84 84)⟩,⟨(R u7 Z1127 7),(R (R Z2483 u108 108) u110 110),Z3545,Z4165⟩⟩,⟨⟨(R u71 Z302 71),(R u27 Z1552 27),Z2785,Z3863⟩,⟨Z610,(R Z1900 u69 69),(R u121 Z2936 121),(R Z3981 u84 84)⟩,⟨(R u51 Z902 51),Z2231,(R Z3316 u96 96),Z4083⟩,⟨(R u32 Z1181 32),(R u121 Z2523 121),Z3593,(R u32 Z1181 32)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u98 (R u65 Z1670 65) 98),Z2806,Z3895⟩,⟨(R u74 (R u70 Z664 70) 74),(R u7 Z1976 7),(R (R Z3099 u108 108) u122 122),Z4007⟩,⟨(R Z1027 u5 5),Z2339,Z3375,(R Z4124 u48 48)⟩,⟨(R (R (R Z1293 u10 10) u28 28) u58 58),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3690,(R (R (R Z1293 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1477 u89 89) u94 94) u125 125),Z2745,Z3786⟩,⟨(R u27 Z484 27),Z1777,Z2846,Z3944⟩,⟨Z739,Z2048,Z3242,Z4031⟩,⟨(R u6 Z1077 6),Z2418,Z3491,Z4148⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1534,Z2764,Z3830⟩,⟨Z559,Z1860,Z2902,Z3966⟩,⟨(R u65 Z837 65),Z2188,Z3293,Z4054⟩,⟨(R u71 Z1144 71),(R (R Z2487 u108 108) u110 110),Z3564,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1581 u91 91) u96 96),Z2790,Z3873⟩,⟨Z618,(R u6 Z1925 6),(R u121 Z3037 121),Z3987⟩,⟨(R u51 (R u27 Z913 27) 51),Z2276,Z3320,Z4088⟩,⟨(R (R Z1214 u84 84) u96 96),Z2541,Z3615,(R (R Z1214 u84 84) u96 96)⟩⟩,⟨⟨(R Z391 u10 10),(R u65 Z1682 65),(R u51 Z2811 51),(R Z3905 u84 84)⟩,⟨(R u7 Z694 7),(R u71 Z1991 71),Z3158,Z4011⟩,⟨Z1037,Z2394,Z3382,Z4129⟩,⟨(R u27 Z1339 27),Z2684,Z3719,(R u27 Z1339 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1417,(R (R Z2696 u84 84) u115 115),Z3750⟩,⟨(R u106 (R u74 Z451 74) 106),(R u106 (R u98 Z1733 98) 106),(R u51 Z2817 51),Z3921⟩,⟨(R u7 Z706 7),(R u71 Z2000 71),(R (R Z3183 u58 58) u61 61),Z4016⟩,⟨Z1048,Z2401,Z3390,Z4135⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1486,(R Z2752 u125 125),Z3801⟩,⟨Z513,(R Z1821 u34 34),Z2859,Z3951⟩,⟨Z778,Z2061,Z3254,(R Z4039 u84 84)⟩,⟨Z1110,Z2424,Z3512,Z4158⟩⟩,⟨⟨(R u70 Z279 70),(R u32 (R u27 Z1540 27) 32),Z2771,Z3841⟩,⟨(R Z578 u108 108),Z1881,Z2909,Z3973⟩,⟨Z856,(R Z2196 u59 59),Z3302,Z4060⟩,⟨(R u71 Z1156 71),(R u57 Z2497 57),Z3574,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 (R Z1608 u28 28) 32),Z2796,Z3879⟩,⟨(R Z628 u69 69),(R u70 Z1947 70),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3998⟩,⟨(R (R Z973 u28 28) u52 52),Z2289,Z3335,Z4106⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R (R Z2567 u34 34) u52 52) u58 58),Z3621,(R u57 (R u27 Z1231 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1428,Z2704,Z3763⟩,⟨(R u106 (R u74 Z463 74) 106),Z1748,(R u51 Z2824 51),Z3931⟩,⟨(R u71 Z721 71),Z2011,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z4023⟩,⟨(R u6 Z1060 6),Z2410,Z3439,Z4139⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u32 Z1492 32),Z2756,Z3818⟩,⟨Z534,(R (R Z1825 u34 34) u52 52),(R (R Z2884 u52 52) u64 64),Z3959⟩,⟨(R u1 Z798 1),(R u57 Z2081 57),(R Z3258 u125 125),(R Z4044 u84 84)⟩,⟨(R u7 Z1122 7),Z2432,Z3519,Z4162⟩⟩,⟨⟨(R u7 Z295 7),(R u27 Z1545 27),Z2782,Z3860⟩,⟨Z599,Z1890,(R u57 Z2927 57),Z3977⟩,⟨Z866,(R (R Z2220 u105 105) u108 108),(R Z3313 u96 96),Z4080⟩,⟨(R u32 Z1172 32),(R u57 Z2505 57),Z3579,(R u32 Z1172 32)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2802,Z3883⟩,⟨(R u6 Z648 6),(R u7 Z1967 7),Z3085,Z4002⟩,⟨Z1004,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3351,Z4111⟩,⟨Z1274,(R (R Z2589 u82 82) u122 122),Z3658,Z1274⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1453 u61 61),Z2736,Z3780⟩,⟨(R u27 Z477 27),(R u51 Z1760 51),Z2836,Z3941⟩,⟨(R u71 Z729 71),(R Z2035 u48 48),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4028⟩,⟨(R u6 Z1071 6),Z2414,Z3472,(R Z4144 u48 48)⟩⟩,⟨⟨(R u6 Z260 6),(R u32 Z1497 32),Z2760,Z3827⟩,⟨(R (R Z553 u10 10) u28 28),(R u98 Z1841 98),Z2892,(R Z3963 u48 48)⟩,⟨(R u1 Z811 1),Z2179,(R Z3263 u125 125),Z4049⟩,⟨(R u7 Z1129 7),(R (R Z2484 u108 108) u110 110),Z3546,Z4166⟩⟩,⟨⟨(R u71 Z303 71),(R u27 Z1553 27),Z2786,Z3864⟩,⟨Z612,(R Z1901 u69 69),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R Z3982 u84 84)⟩,⟨(R u27 Z903 27),Z2232,Z3317,Z4085⟩,⟨Z1186,(R u121 Z2531 121),Z3596,Z1186⟩⟩,⟨⟨Z368,(R u98 (R u65 Z1673 65) 98),(R u51 Z2807 51),Z3896⟩,⟨(R u74 (R u70 Z670 70) 74),(R u7 Z1977 7),(R (R Z3101 u108 108) u122 122),Z4008⟩,⟨Z1032,(R (R Z2351 u42 42) u48 48),Z3376,Z4125⟩,⟨(R (R (R Z1295 u10 10) u28 28) u58 58),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3696,(R (R (R Z1295 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1479 u89 89) u94 94) u125 125),(R Z2747 u125 125),Z3787⟩,⟨(R u27 Z486 27),(R Z1795 u115 115),Z2847,(R Z3945 u84 84)⟩,⟨(R u32 Z745 32),Z2051,Z3243,(R Z4032 u84 84)⟩,⟨(R u70 Z1086 70),Z2419,Z3495,Z4149⟩⟩,⟨⟨(R u70 Z272 70),(R u32 (R u27 Z1535 27) 32),Z2766,Z3833⟩,⟨(R u74 Z564 74),Z1866,Z2903,Z3969⟩,⟨(R (R Z840 u82 82) u89 89),(R Z2191 u59 59),Z3295,(R Z4055 u48 48)⟩,⟨(R u71 Z1150 71),Z2488,Z3566,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1585 u91 91) u96 96),Z2791,Z3874⟩,⟨Z619,(R u70 Z1935 70),(R (R Z3050 u91 91) u115 115),Z3991⟩,⟨(R u51 (R u27 Z916 27) 51),Z2277,Z3321,Z4089⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R (R Z2562 u34 34) u52 52) u58 58),Z3616,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z396 65) 74),(R u106 (R u98 Z1721 98) 106),(R u51 Z2812 51),Z3907⟩,⟨(R u7 Z695 7),(R u71 Z1993 71),Z3178,Z4012⟩,⟨Z1039,Z2395,Z3384,Z4130⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z2685,Z3721,(R (R (R u27 Z1344 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1422 u84 84) u91 91) u96 96),(R (R Z2697 u84 84) u115 115),Z3752⟩,⟨(R u106 (R u74 Z454 74) 106),(R u106 (R u98 Z1736 98) 106),(R u51 Z2818 51),(R Z3923 u48 48)⟩,⟨(R u71 Z714 71),(R u71 Z2002 71),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4018⟩,⟨(R Z1051 u69 69),(R Z2404 u48 48),Z3403,Z4136⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1488,Z2753,Z3803⟩,⟨(R Z521 u91 91),(R (R Z1822 u34 34) u52 52),Z2863,Z3952⟩,⟨(R Z786 u96 96),(R u57 Z2076 57),Z3255,(R (R Z4040 u48 48) u84 84)⟩,⟨(R u7 Z1116 7),Z2425,Z3514,Z4159⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u32 (R u27 Z1541 27) 32),Z2776,Z3854⟩,⟨Z580,Z1884,Z2910,Z3974⟩,⟨Z858,(R (R Z2217 u105 105) u108 108),Z3304,Z4061⟩,⟨Z1158,(R u57 (R u51 Z2499 51) 57),Z3575,Z1158⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2797,Z3880⟩,⟨Z633,(R u98 (R u70 Z1950 70) 98),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R Z3999 u48 48)⟩,⟨(R (R Z975 u28 28) u52 52),Z2317,Z3337,Z4108⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u98 Z2570 98),Z3627,(R u57 (R u27 Z1232 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1450 u61 61),Z2707,Z3775⟩,⟨(R u106 (R u74 Z466 74) 106),(R u51 Z1749 51),Z2830,Z3933⟩,⟨(R u71 Z723 71),Z2017,Z3211,(R Z4024 u48 48)⟩,⟨(R u6 Z1063 6),Z2411,Z3443,(R Z4140 u48 48)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u32 Z1493 32),Z2757,Z3823⟩,⟨(R (R Z550 u10 10) u28 28),(R u98 Z1828 98),(R (R Z2885 u52 52) u64 64),Z3960⟩,⟨(R u1 Z800 1),(R u57 Z2083 57),(R Z3259 u125 125),(R Z4045 u84 84)⟩,⟨(R u7 Z1124 7),Z2433,Z3521,Z4163⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u27 Z1547 27),Z2783,Z3861⟩,⟨(R Z602 u5 5),Z1892,(R u57 Z2928 57),Z3978⟩,⟨Z868,(R Z2221 u108 108),(R Z3314 u96 96),Z4081⟩,⟨(R u32 Z1174 32),(R u121 Z2519 121),Z3589,(R u32 Z1174 32)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1640,Z2803,Z3884⟩,⟨(R u6 Z653 6),(R u7 Z1968 7),Z3087,Z4005⟩,⟨Z1022,(R (R Z2328 u105 105) u125 125),Z3372,Z4112⟩,⟨(R (R Z1291 u28 28) u58 58),(R u51 Z2607 51),Z3663,(R (R Z1291 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z88,Z1468,Z2738,Z3783⟩,⟨(R u27 Z480 27),(R u51 Z1763 51),Z2840,Z3942⟩,⟨(R u71 Z730 71),Z2042,(R (R Z3236 u59 59) u64 64),Z4029⟩,⟨(R u6 Z1073 6),Z2415,Z3477,(R Z4145 u48 48)⟩⟩,⟨⟨(R u6 Z261 6),Z1499,Z2761,Z3828⟩,⟨(R u74 Z554 74),(R Z1850 u108 108),Z2896,(R Z3964 u48 48)⟩,⟨Z814,Z2183,Z3291,Z4051⟩,⟨(R u7 Z1130 7),(R Z2485 u110 110),Z3550,Z4167⟩⟩,⟨⟨(R u71 Z308 71),Z1575,Z2787,Z3866⟩,⟨Z613,Z1905,(R u121 Z3026 121),Z3983⟩,⟨(R u51 Z905 51),Z2233,Z3318,Z4086⟩,⟨Z1193,(R u121 Z2532 121),Z3613,Z1193⟩⟩,⟨⟨(R u1 Z382 1),(R u98 (R u65 Z1676 65) 98),Z2808,Z3899⟩,⟨Z686,(R u7 Z1978 7),(R (R Z3102 u108 108) u122 122),Z4009⟩,⟨Z1034,Z2382,Z3378,Z4127⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3716,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1480 u89 89) u125 125),(R Z2748 u125 125),Z3789⟩,⟨(R u27 Z490 27),(R Z1798 u115 115),(R Z2855 u115 115),(R Z3946 u84 84)⟩,⟨(R u32 Z751 32),Z2054,Z3244,(R Z4034 u84 84)⟩,⟨(R u70 Z1093 70),Z2420,Z3508,Z4150⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1537 32),Z2767,Z3835⟩,⟨(R u74 Z565 74),Z1869,Z2906,Z3970⟩,⟨Z847,(R Z2193 u59 59),Z3296,Z4056⟩,⟨(R u71 Z1152 71),(R u57 (R u51 Z2490 51) 57),Z3568,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1589 32),Z2792,Z3875⟩,⟨Z622,(R u98 (R u70 Z1938 70) 98),Z3052,Z3992⟩,⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z2278,Z3328,Z4103⟩,⟨(R u57 Z1223 57),(R (R Z2563 u52 52) u58 58),Z3617,(R u57 Z1223 57)⟩⟩,⟨⟨(R u74 (R u65 Z399 65) 74),(R u106 (R u98 Z1724 98) 106),(R u51 Z2813 51),Z3911⟩,⟨(R u7 Z701 7),(R u71 Z1994 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4013⟩,⟨Z1041,Z2396,Z3385,Z4131⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z2687,Z3722,(R (R (R u27 Z1345 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z1423 u84 84) u91 91) u96 96),(R (R Z2698 u84 84) u115 115),Z3756⟩,⟨(R u106 (R u74 Z457 74) 106),(R u98 (R Z1742 u66 66) 98),(R u51 Z2819 51),Z3925⟩,⟨(R u71 Z717 71),(R u71 Z2003 71),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4020⟩,⟨(R Z1053 u69 69),(R Z2406 u48 48),Z3432,Z4137⟩⟩,⟨⟨Z161,Z1490,Z2754,Z3816⟩,⟨(R Z526 u91 91),(R (R Z1823 u34 34) u52 52),(R (R Z2880 u52 52) u64 64),Z3955⟩,⟨(R Z789 u96 96),(R u57 Z2078 57),Z3256,(R Z4041 u84 84)⟩,⟨(R u7 Z1118 7),Z2427,Z3515,Z4160⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1543 32),Z2780,Z3858⟩,⟨Z590,Z1886,Z2911,Z3975⟩,⟨Z860,(R (R Z2218 u105 105) u108 108),Z3307,Z4062⟩,⟨Z1163,(R u57 (R u51 Z2502 51) 57),Z3577,Z1163⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2800,Z3881⟩,⟨(R u6 Z642 6),Z1958,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),(R Z4000 u48 48)⟩,⟨(R (R Z976 u28 28) u52 52),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3339,Z4109⟩,⟨(R u57 Z1235 57),(R u98 Z2573 98),Z3652,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1451 u61 61),(R Z2721 u61 61),Z3776⟩,⟨(R u74 (R Z468 u66 66) 74),(R u51 Z1752 51),Z2834,Z3935⟩,⟨(R u71 Z726 71),Z2023,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4025⟩,⟨(R u6 Z1067 6),Z2412,Z3469,(R Z4142 u48 48)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1494 32),Z2758,Z3824⟩,⟨(R (R Z551 u10 10) u28 28),Z1831,Z2890,Z3961⟩,⟨(R u1 Z804 1),Z2170,(R Z3260 u125 125),(R Z4046 u84 84)⟩,⟨(R u7 Z1126 7),(R (R Z2482 u108 108) u110 110),Z3524,Z4164⟩⟩,⟨⟨(R u71 Z301 71),Z1549,Z2784,Z3862⟩,⟨Z609,Z1895,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3980⟩,⟨Z898,(R Z2222 u105 105),(R Z3315 u96 96),(R Z4082 u48 48)⟩,⟨(R u32 Z1178 32),(R u121 Z2522 121),Z3591,(R u32 Z1178 32)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1661 u34 34),Z2805,Z3886⟩,⟨(R u70 Z661 70),(R u7 Z1974 7),Z3096,Z4006⟩,⟨(R Z1025 u5 5),Z2337,Z3373,Z4123⟩,⟨(R (R (R Z1292 u10 10) u28 28) u58 58),(R u51 Z2610 51),Z3689,(R (R (R Z1292 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1476 u89 89) u94 94) u125 125),Z2742,Z3784⟩,⟨Z481,Z1774,Z2841,Z3943⟩,⟨(R u71 Z732 71),Z2045,(R (R Z3237 u59 59) u61 61),Z4030⟩,⟨(R u6 Z1074 6),Z2416,Z3488,(R Z4146 u48 48)⟩⟩,⟨⟨(R u6 Z263 6),Z1500,Z2762,Z3829⟩,⟨(R u74 Z556 74),Z1852,Z2899,Z3965⟩,⟨(R u65 Z830 65),Z2185,Z3292,Z4053⟩,⟨(R u71 Z1139 71),(R Z2486 u108 108),Z3563,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1576,Z2788,Z3868⟩,⟨Z616,(R u6 Z1920 6),(R u121 Z3028 121),Z3984⟩,⟨(R u51 (R u27 Z907 27) 51),Z2243,Z3319,Z4087⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z2537 u115 115),Z3614,(R (R Z1210 u84 84) u96 96)⟩⟩,⟨⟨(R u1 Z383 1),(R u65 Z1679 65),Z2810,Z3903⟩,⟨(R u7 Z691 7),(R u71 Z1988 71),(R (R Z3104 u108 108) u122 122),Z4010⟩,⟨Z1035,Z2393,Z3380,Z4128⟩,⟨(R u27 Z1336 27),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3718,(R u27 Z1336 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1482 32),(R Z2750 u125 125),Z3791⟩,⟨(R u27 Z493 27),Z1799,(R Z2857 u115 115),Z3947⟩,⟨(R Z761 u48 48),Z2059,Z3245,(R Z4036 u84 84)⟩,⟨(R u70 Z1099 70),Z2421,Z3509,Z4151⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1538 32),Z2768,Z3837⟩,⟨(R u74 Z567 74),(R Z1876 u5 5),Z2907,Z3971⟩,⟨Z849,(R Z2194 u59 59),Z3298,Z4058⟩,⟨(R u71 Z1153 71),(R u57 Z2493 57),Z3570,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1595 32),Z2793,Z3876⟩,⟨Z625,(R u70 Z1941 70),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3995⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),Z2280,Z3331,Z4104⟩,⟨(R u57 Z1225 57),(R (R (R Z2565 u34 34) u52 52) u58 58),Z3619,(R u57 Z1225 57)⟩⟩,⟨⟨(R u65 Z405 65),(R u106 (R u98 Z1727 98) 106),Z2814,Z3915⟩,⟨(R u7 Z703 7),(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4014⟩,⟨Z1043,Z2398,Z3386,(R Z4132 u48 48)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z2690,Z3724,(R (R (R u27 Z1346 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
