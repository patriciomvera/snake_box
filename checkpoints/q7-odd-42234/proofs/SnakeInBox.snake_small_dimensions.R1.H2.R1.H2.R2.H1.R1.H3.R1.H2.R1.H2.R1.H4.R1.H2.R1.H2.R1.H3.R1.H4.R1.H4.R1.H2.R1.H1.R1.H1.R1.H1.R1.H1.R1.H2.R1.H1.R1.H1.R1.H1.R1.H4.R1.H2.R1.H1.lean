import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2432431 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754468700348) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 122610245066955)) (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (lf 101716705222793) (lf 47834058006599) (lf 17248788697)) (node (node (lf 702645114753925252) (lf 3309935) (lf 702645114753925252) (lf 702645114753925252)) (lf 7583703087) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 6241361947) (lf 15436144742) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 6107619411) (lf 140203907735783))) (node (node (node (lf 873787397950718084) (lf 140754603065534) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044227608580) (lf 138550948364346) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1144019321196232862) (lf 68725718556701)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (lf 12550791339) (lf 127007486173379) (lf 59930162520133)) (node (node (lf 14429642899) (lf 11275378728) (lf 14429642899) (lf 14429642899)) (lf 3959840803) (lf 15906480331) (lf 15973843146)) (node (node (lf 14832345237) (lf 12483436602) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 50583239802900) (lf 62129856716849))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 16912449620) (lf 25841275035683) (lf 25841275035683)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 43985364615176) (lf 1062977070777794724)) (node (node (lf 101715631349897) (lf 15436128358) (lf 101715631349897) (lf 101715631349897)) (lf 33538661720085) (lf 6375989319) (lf 16175177957)) (node (node (lf 10805829783) (lf 16644186232) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 122609976533143) (lf 8892402629997261095088))) (node (node (node (lf 368645) (lf 3162383) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 17114587295)) (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 10404369013426366930962) (lf 11275395112) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846776247694688404) (lf 62127843418185) (lf 9298240007367613317292)) (node (node (lf 10805829785) (lf 139648178307096) (lf 10805829785) (lf 10805829785)) (lf 8389107741) (lf 136903761928345) (lf 140754200363192)))) (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 999920078253867210)) (node (node (lf 385055) (lf 3326241) (lf 385055) (lf 385055)) (lf 8560118005452542083208) (lf 56630687883331) (lf 999920078052524192)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (lf 7583703081) (lf 6241755211) (lf 132506789159081)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 6107586579) (lf 140203907735727))) (node (node (node (lf 303109) (lf 141304359002353) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 119860189937736) (lf 99517413499043) (lf 99517413499043)) (lf 4094042145) (lf 12839492372788570325020)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (lf 3288703019) (lf 8486430125394151096454) (lf 59380406698052)) (node (node (lf 18143619768341) (lf 12483338298) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 14832738501) (lf 15973564586)) (node (node (lf 2214846491) (lf 1187924) (lf 2214846491) (lf 2214846491)) (lf 105016045559987) (lf 1761367) (lf 62129789599792))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144907794593103878) (lf 126458199326806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14161600707) (lf 69825364418591)) (node (node (lf 5570256915) (lf 3211591) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 16644087928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 29140413874196) (lf 14027448519) (lf 16980484325)) (node (node (lf 12819095707) (lf 17046839422) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 972895731106496662) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 131956831289446) (lf 26940786647049) (lf 26940786647049)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 46732801122323) (lf 3277151) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 1486237360290627659) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 12819308711) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 2617548835) (lf 11274977320) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 52233044189211) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 8523595838) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 999919527894007962)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (lf 1342097980676988962) (lf 98531217821735768226848774) (lf 1153042465383121056)) (node (node (lf 10256777031044682629126) (lf 1106053) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132503030833321) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 14698569923) (lf 17114718415))) (node (node (node (lf 1351813) (lf 17249067249) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (lf 4161142816) (lf 139103053766861)) (node (node (lf 1319057) (lf 3309875) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 1646665) (lf 130307766132933)) (node (node (lf 17593863946260) (lf 1089620) (lf 17593863946260) (lf 17593863946260)) (lf 1466531) (lf 1695823) (lf 62129722662957)) (node (node (lf 2080595991) (lf 14630920282) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 51682885648406) (lf 132507192074449))) (node (node (node (lf 110512261243017) (lf 3211529) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745435815) (lf 139652339056726) (lf 11745435815) (lf 11745435815)) (lf 46734143692867) (lf 14967070935)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 128107668906181) (lf 60480052314150)) (node (node (lf 50031738724379) (lf 17046741118) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 14966972619) (lf 16980484269)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 16711885015) (lf 1728691))) (node (node (node (lf 1286277) (lf 3277077) (lf 1286277) (lf 1286277)) (node (lf 26391030824968) (lf 136355548954736) (lf 26391030824968) (lf 26391030824968)) (lf 918844288368394372) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 13893214411) (lf 132506789404841)) (node (node (lf 120407194820755) (lf 1106004) (lf 120407194820755) (lf 120407194820755)) (lf 12819259543) (lf 16174948557) (lf 69826438291503)) (node (node (lf 3422871587) (lf 126455112319016) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 423388948615282714) (lf 8389361724)))) (node (node (node (node (lf 1597575) (lf 141304358887615) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 51133398294557)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (lf 11611234467) (lf 118211393167559) (lf 6913024067)) (node (node (lf 10671562903) (lf 1187973) (lf 10671562903) (lf 10671562903)) (lf 1466419) (lf 3984911095072614334532) (lf 16040960203)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 51132995624981) (lf 9372026984762097385646))) (node (node (node (lf 188423) (lf 17249018097) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 15301640276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 1135028616763637916)) (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 43985364631620) (lf 129757943210180)) (node (node (lf 88520954929301) (lf 14630821978) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7449747535) (lf 68726792429613)) (node (node (lf 6375596055) (lf 15436226662) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 122610110882003) (lf 141303419314385))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 14967038159)) (node (node (lf 14161207443) (lf 3244369) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 50031738707987) (lf 1187975) (lf 50031738707987) (lf 50031738707987)) (lf 6936804533563976614036) (lf 16040845519) (lf 139104396091597)) (node (node (lf 2214846489) (lf 125354526933016) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 136903762043033) (lf 141303956185273))) (node (node (node (lf 1679517) (lf 3277079) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 139654620758136) (lf 128104447402121) (lf 128104447402121)) (lf 1026932878649892996) (lf 17248805073)) (node (node (lf 86321931657363) (lf 3342701) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 981871590655615122) (lf 14630838362) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954128022) (lf 5839167571) (lf 16175194343)) (node (node (lf 3615787041520735256611) (lf 139649252048936) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1135011022429913260) (lf 122610379350219) (lf 141304224522429))))) (node (node (node (node (node (lf 286725) (lf 1153060608667254972) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 122610245066907)) (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (lf 128105521225897) (lf 56630151028807) (lf 17248788689)) (node (node (lf 810731505810817156) (lf 3342703) (lf 810731505810817156) (lf 810731505810817156)) (lf 3288703017) (lf 1679437) (lf 128108474212521)) (node (node (lf 2214830101) (lf 16107044871) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 5839151171) (lf 132507192058063))) (node (node (node (lf 1089541) (lf 140754602934462) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 139650460008506) (lf 95119098552483) (lf 95119098552483)) (lf 4228358193) (lf 12839352759550854397980)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550758563) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 14429708439) (lf 12080021509) (lf 14429708439) (lf 14429708439)) (lf 3959840787) (lf 14027432133) (lf 15973843114)) (node (node (lf 14832607389) (lf 13422362641) (lf 14832607389) (lf 14832607389)) (lf 279256166205571098) (lf 46734747664404) (lf 62129789829200))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 17046683732) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 114912455614661) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 16107044869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 7449731143) (lf 16980517101)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 999917878962176198) (lf 9445818464107209818288))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 1663051) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 12080021511) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 10805813401) (lf 98967321215016) (lf 10805813401) (lf 10805813401)) (lf 68723570810925) (lf 1117012018962432152) (lf 140754200232120)))) (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 999920078253867162)) (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (lf 8560118009301034123400) (lf 56630687948871) (lf 1153043565163249824)) (node (node (lf 47830836387863) (lf 57349) (lf 47830836387863) (lf 47830836387863)) (lf 91882494582086001678942224) (lf 7315497035) (lf 136904835670185)) (node (node (lf 6241361941) (lf 16912449543) (lf 6241361941) (lf 6241361941)) (lf 16711622809) (lf 14698602707) (lf 17114718439))) (node (node (node (lf 565253) (lf 17249067261) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (lf 4161241136) (lf 14832853197)) (node (node (lf 401425) (lf 3162419) (lf 401425) (lf 401425)) (lf 3020251173) (lf 8486466154191170060422) (lf 59380406698020)) (node (node (lf 13745439023113) (lf 13422362629) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 15906480325) (lf 1941613)) (node (node (lf 2214846487) (lf 14362001425) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 52232641470535) (lf 62129655382064))) (node (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 14161633475) (lf 12913148743045081579550)) (node (node (lf 3025491222364862709779) (lf 3227975) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218149) (lf 128107132035271) (lf 60480052543558)) (node (node (lf 7969822190145161560200) (lf 16912449541) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270245118056103956) (lf 14966989007) (lf 15906676941)) (node (node (lf 14966579355) (lf 92369177608216) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 999917878962077846) (lf 811059))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 26391030841380) (lf 136354877866086) (lf 26391030841380) (lf 26391030841380)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 1486237360290619458) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 13422362631) (lf 120407060603027) (lf 120407060603027)) (lf 12819308695) (lf 16174948559) (lf 69826572574799)) (node (node (lf 2885984291) (lf 117659019165736) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 51133398278171) (lf 68726792364093)))) (node (node (node (node (lf 1597573) (lf 69826371108926) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 12482936890) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 1810525)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (lf 1342104577880981547) (lf 98531217821735768159698950) (lf 6913040483)) (node (node (lf 87421443301523) (lf 139269) (lf 87421443301523) (lf 87421443301523)) (lf 797232803100295312) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 14698569875) (lf 17114718383))) (node (node (node (lf 1613957) (lf 141304224751857) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 139651399532616) (lf 125906229469349) (lf 125906229469349)) (lf 4026925088) (lf 139103053766813)) (node (node (lf 1450129) (lf 3195197) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 13745371906056) (lf 14362001413) (lf 13745371906056) (lf 13745371906056)) (lf 1466515) (lf 5436465227) (lf 68727060930637)) (node (node (lf 4228112411) (lf 15301640209) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 47834259308566) (lf 141303419347177))) (node (node (node (lf 6198790635083801870468) (lf 3227913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 14967070927)) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 119310502109321) (lf 131407277777063)) (node (node (lf 32437673615379) (lf 139271) (lf 32437673615379) (lf 32437673615379)) (lf 103915996995749) (lf 16040714443) (lf 139104396091621)) (node (node (lf 8191210140627843104918) (lf 10201235480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 14564384921) (lf 1720498))) (node (node (node (lf 1417349) (lf 3162391) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 138554572243056) (lf 101716168335525) (lf 101716168335525)) (lf 8412634141899923931268) (lf 14967087321)) (node (node (lf 83417800140907063963435012) (lf 3195245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 120409073901723) (lf 14362001415) (lf 120409073901723) (lf 120409073901723)) (lf 12819161239) (lf 16174948553) (lf 13503521126143398363182)) (node (node (lf 6644097059) (lf 131952670539816) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 414381199000682522) (lf 68726725247036)))) (node (node (node (node (lf 1335443) (lf 141304358756543) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 68725718605901)) (node (node (lf 1695879) (lf 3162411) (lf 1695879) (lf 1695879)) (lf 12550774955) (lf 127007486189767) (lf 6913024035)) (node (node (lf 118208171548823) (lf 10200743941) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 14027432139) (lf 16040960171)) (node (node (lf 12684894365) (lf 12080021521) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 46734814781461) (lf 1974385))) (node (node (node (lf 319495) (lf 1157564759124410608) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 15435874388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 1826911)) (node (node (lf 1812111379) (lf 3326271) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 360328107062231048) (lf 129757943210148)) (node (node (lf 101715094462613) (lf 15301640197) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 5302214727) (lf 13429734148748914294828)) (node (node (lf 6375858207) (lf 16107044881) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 119311441748119) (lf 141303419314353))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 15503515811) (lf 138553095848026) (lf 15503515811) (lf 15503515811)) (lf 46734412161093) (lf 17114587351)) (node (node (lf 12013756563) (lf 3342673) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 10404224882845128286226) (lf 10200743943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 2214830105) (lf 126454038577176) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 16711885001) (lf 141303956054201))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 139654889193596) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 14966988961)) (node (node (lf 99516071190675) (lf 3162479) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 13893198019) (lf 132506789388489)) (node (node (lf 1286173) (lf 15301640199) (lf 1286173) (lf 1286173)) (lf 101167016493206) (lf 6107603027) (lf 17114734831)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913244) (lf 121510733439179) (lf 139104127525053))))) (node (node (node (node (node (lf 286727) (lf 139104060407996) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 122610245001371)) (node (node (lf 253959) (lf 3244321) (lf 253959) (lf 253959)) (lf 6789194545579406164104) (lf 56630687899719) (lf 17248755921)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695672361) (lf 5436448843) (lf 136905372803273)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 5839151123) (lf 132507192058031))) (node (node (node (lf 73733) (lf 1153061708313116862) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 13422461000) (lf 99517145063587) (lf 99517145063587)) (lf 4228358177) (lf 12839492372788973043740)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 7895918115861830975622) (lf 12080685108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11289668610479358230546) (lf 14832771277) (lf 130857723052202)) (node (node (lf 8117414157133615939732) (lf 13422960712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 270248416591036442) (lf 414377900465750036) (lf 62129789829168))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 69825364451359)) (node (node (lf 5570224147) (lf 3342661) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 7969714099905612644488) (lf 16107217008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012708) (lf 7449862223) (lf 16175177933)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 8191327264458147414166) (lf 9445818464106941382832))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 138553766936676) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 46730922074131) (lf 3162463) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 50033081278531) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 12416606375) (lf 12396716465226540220432) (lf 69826572574823)) (node (node (lf 725166411895472272) (lf 102265856147496) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810909) (lf 1794139) (lf 136904768684216)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523726942) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 138550545711156) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 999920078253801626)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (lf 8560118009301034107016) (lf 98530627489893313900199942) (lf 1153043565163184288)) (node (node (lf 47830836371475) (lf 1105925) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849709) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 6241624093) (lf 16912539772) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 14430134467) (lf 16040911055))) (node (node (node (lf 1122437) (lf 141304358969585) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (lf 4161241120) (lf 16980353243)) (node (node (lf 663569) (lf 3195187) (lf 663569) (lf 663569)) (lf 7315234859) (lf 8486466157489772093574) (lf 55531914428452)) (node (node (lf 18143619768329) (lf 13422862408) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 15906611405) (lf 68727060930661)) (node (node (lf 4228128799) (lf 14362484822) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 52232641372183) (lf 132507192107241))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342766243) (lf 136353804124246) (lf 11342766243) (lf 11342766243)) (lf 945866985711370435) (lf 12913288357382577569822)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 128107668906183) (lf 60480052543526)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (lf 32988905898004) (lf 16040730831) (lf 15906676909)) (node (node (lf 12819095703) (lf 98966247473176) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 999917328870719638) (lf 679987))) (node (node (node (lf 1417361) (lf 3195157) (lf 1417361) (lf 1417361)) (node (lf 22542538801160) (lf 138553901154406) (lf 22542538801160) (lf 22542538801160)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 13422878792) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 14027432137) (lf 69826572574767)) (node (node (lf 3422855203) (lf 119858042454056) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 52232909905947) (lf 8389492828)))) (node (node (node (node (lf 1204359) (lf 69826371108926) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 117660227125306) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 51133398294605)) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (lf 11745468587) (lf 118210990497987) (lf 6778806339)) (node (node (lf 10268893331) (lf 1187845) (lf 10268893331) (lf 10268893331)) (lf 1080961229026328720) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 981902380672499858) (lf 140203773452495))) (node (node (node (lf 1105927) (lf 17249050873) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 14362001492) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 16980353229)) (node (node (lf 1712273) (lf 3277117) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 17593863946248) (lf 14362386518) (lf 17593863946248) (lf 17593863946248)) (lf 12550824099) (lf 5436465223) (lf 68727060930605)) (node (node (lf 6375596059) (lf 15302008932) (lf 6375596059) (lf 6375596059)) (lf 105015911276715) (lf 51682885550102) (lf 132507057856721))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503532199) (lf 126458467762266) (lf 15503532199) (lf 15503532199)) (lf 46734412128323) (lf 17114587355)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 128107668971721) (lf 128108608413863)) (node (node (lf 50029859659795) (lf 1187847) (lf 50029859659795) (lf 50029859659795)) (lf 103916265447589) (lf 14966972615) (lf 132507057823949)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 136903762043081) (lf 2039929))) (node (node (node (lf 1679493) (lf 3211543) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (lf 1026930679425286276) (lf 17248805081)) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 13758980291) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 855785096216887446) (lf 8855378520966094717072) (lf 13503584177088541343790)) (node (node (lf 3422904355) (lf 136350717116456) (lf 3422904355) (lf 3422904355)) (lf 139100905971869) (lf 423388398255423514) (lf 141304224653533)))) (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 131953878499386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 68725718605853)) (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 127008023060679) (lf 13060754226330580041762)) (node (node (lf 14429659287) (lf 10201636888) (lf 14429659287) (lf 14429659287)) (lf 3557187619) (lf 13758980293) (lf 15906463915)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 2287666513556575436826) (lf 51132995510293) (lf 62129856946257))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 16107044948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6644359235) (lf 52232909938767)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 40136872591368) (lf 127558718357668)) (node (node (lf 119309428007063) (lf 15301910628) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834773) (lf 6375989323) (lf 13429788193594314162220)) (node (node (lf 3468267126628559306774) (lf 16107315312) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 855787295844221082) (lf 122609976631447) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 15503581351) (lf 139652607492186) (lf 15503581351) (lf 15503581351)) (lf 55530505183301) (lf 14967038111)) (node (node (lf 14161240211) (lf 3178845) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 10201653272) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 1712209) (lf 139104127590605)) (node (node (lf 10625473221738958618640) (lf 131951596797976) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8389107765) (lf 14564270233) (lf 136904835801273))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (lf 128104984289445) (lf 47833655337027) (lf 17248805025)) (node (node (lf 99516339626131) (lf 3211631) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 14698537163) (lf 132506789388457)) (node (node (lf 1946378261) (lf 15301927012) (lf 1946378261) (lf 1946378261)) (lf 104465954029718) (lf 5704933443) (lf 16175194319)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 1135011022429847708) (lf 121510733439131) (lf 140754468831452))))) (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 126455917625396) (lf 801734203301724323) (lf 801734203301724323)) (lf 8523341883) (lf 120410684874907)) (node (node (lf 647175) (lf 3277089) (lf 647175) (lf 647175)) (lf 8560118009301034123428) (lf 56630151012419) (lf 1153043565163249872)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 7583703085) (lf 5167996997) (lf 136905372803241)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 12416524441) (lf 6107586627) (lf 140203907735759))) (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 117661166649416) (lf 125905424130211) (lf 125905424130211)) (lf 4228259873) (lf 12839492372788972978204)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (lf 1417261) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (lf 1482931) (lf 15906513101) (lf 15839346858)) (node (node (lf 1302559) (lf 688145) (lf 1302559) (lf 1302559)) (lf 279255615845777434) (lf 50583239688212) (lf 508967238280806448))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 10846892702916925472774) (lf 125358687682646) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 3422773267) (lf 3162439) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 128106595147973) (lf 61029808365607)) (node (node (lf 7969822186296669536392) (lf 16643981317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32988906012692) (lf 14027448523) (lf 16175177901)) (node (node (lf 10671579287) (lf 17046683665) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 999917878962176150) (lf 9445818463007429755056))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 139653278580836) (lf 26940786663433) (lf 26940786663433)) (lf 97926681115943859833552900) (lf 122610245099679)) (node (node (lf 46731190509587) (lf 3244383) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 1486230763086635074) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 12416606359) (lf 14027448521) (lf 62129856897103)) (node (node (lf 1335331) (lf 109962437656616) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 52233044189259) (lf 1153058409375531192)))) (node (node (node (node (lf 1204357) (lf 8523726910) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 139650057355316) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705567) (lf 990912328639266970)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 98531217785703672605851654) (lf 1153043564894748832)) (node (node (lf 10256524826167014998022) (lf 1089543) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132503030849705) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 3394471143134332141588) (lf 17046683655) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 136901614280873) (lf 14430134419) (lf 16040911023))) (node (node (node (lf 1220741) (lf 17249067257) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 131954818023496) (lf 99517413531813) (lf 99517413531813)) (lf 34088887386144) (lf 14832853149)) (node (node (lf 1187977) (lf 3227955) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 8486466157489704943750) (lf 59380406452260)) (node (node (lf 18143619751945) (lf 688133) (lf 18143619751945) (lf 18143619751945)) (lf 1532083) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 6375612447) (lf 14630469649) (lf 6375612447) (lf 6375612447)) (lf 103916399648939) (lf 51682885648454) (lf 141303419363561))) (node (node (node (lf 79791760605864921497911300) (lf 3178761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 12913288357382309134366)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 128107132035269) (lf 56631426072614)) (node (node (lf 32437539397651) (lf 17046683653) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447603) (lf 13893198023) (lf 16980484301)) (node (node (lf 14966579351) (lf 102264782405656) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 14564384969) (lf 6577340466))) (node (node (node (lf 1679505) (lf 3227925) (lf 1679505) (lf 1679505)) (node (lf 26391030841352) (lf 139653412798566) (lf 26391030841352) (lf 26391030841352)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 46732801155093) (lf 3228003) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 688135) (lf 102815008776339) (lf 102815008776339)) (lf 12819259559) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 6644080675) (lf 125355600674856) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 423388948615282762) (lf 8389492796)))) (node (node (node (node (lf 1335431) (lf 141304358887647) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 68725718605909)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 127007083520195) (lf 6778806307)) (node (node (lf 118207768879251) (lf 1089553) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026295952) (lf 7315628109) (lf 9150666052578913616040)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 51132995625029) (lf 140203773452463))) (node (node (node (lf 73735) (lf 17249050865) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 14630469716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 16980353181)) (node (node (lf 1204243) (lf 3162431) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 17593863929864) (lf 14630469637) (lf 17593863929864) (lf 17593863929864)) (lf 12550824083) (lf 6376005711) (lf 68726792429645)) (node (node (lf 4228112407) (lf 15435874321) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 423386199232135190) (lf 141303419347121))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419427) (lf 131956025983066) (lf 11745419427) (lf 11745419427)) (lf 55530505150531) (lf 14967070879)) (node (node (lf 12013723795) (lf 3211601) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 50031738740763) (lf 1105937) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 16040714439) (lf 132507057823917)) (node (node (lf 2214846493) (lf 119856968712216) (lf 2214846493) (lf 2214846493)) (lf 68723570860061) (lf 119311441666201) (lf 141303956185305))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 138555109113976) (lf 128105521160359) (lf 128105521160359)) (lf 1026932878448541828) (lf 14967054497)) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 14698520779) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128038) (lf 1728595) (lf 13503584176538181550126)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 851282596235411612) (lf 122610379350227) (lf 141304224653501)))) (node (node (node (node (lf 1597603) (lf 140754603065566) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 136351925076026) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325151) (lf 68725718556749)) (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (lf 11745452195) (lf 118211393151171) (lf 1876069)) (node (node (lf 10671546515) (lf 11274616837) (lf 10671546515) (lf 10671546515)) (lf 3557187603) (lf 14832738507) (lf 16040681643)) (node (node (lf 12684861589) (lf 12482723857) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 50583239802948) (lf 62129856946225))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 16643981396) (lf 1368103) (lf 1368103)) (lf 3615931174303144902723) (lf 69825364451415)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 43985364631560) (lf 129757741613220)) (node (node (lf 119309428007061) (lf 15435874309) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 7449731147) (lf 13429788191944442740780)) (node (node (lf 10805829787) (lf 16643981329) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 118211661586583) (lf 9445818464107210014896))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042054213) (lf 17114587343)) (node (node (lf 7748434236364146507923) (lf 3195229) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 10404369013426501156891) (lf 11274616839) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 828761849185206420) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 10805829789) (lf 138548666662936) (lf 10805829789) (lf 10805829789)) (lf 8389107757) (lf 16711884953) (lf 140754200363224))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (lf 128105521160357) (lf 56629748359235) (lf 14832836817)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688745) (lf 14698504387) (lf 136904835899593)) (node (node (lf 4093878299) (lf 15435874311) (lf 4093878299) (lf 4093878299)) (lf 104465551376534) (lf 5704933395) (lf 16175194287)) (node (node (lf 12013838499) (lf 12080283700) (lf 12013838499) (lf 12013838499)) (lf 1135011022027194524) (lf 121510733373595) (lf 140754468831420))))))
set_option maxRecDepth 524288 in
private def p2432431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e405880af1852309c0a281070b6130a64d680b1015e30ac1c1814a984726a44d685790c76308c4ca8c29185703846074c29816202bc0a2836b0295309e035891901a60412612c41707ed308e1e284010b62303c094842c9843007c00d85f70cb6165260fc0b501661dec3a187c2983b0c243d24c1b8caa1a3260cc5790b3d305e05980af182b0e245e34c138b2605da608c38f0fc1303e2bc85a0981b096c3714c0b84b61b7a604c62d1001301e41487fe980b20a43fe4c03864e0d7a600c385064e0d6a5ffc4850d9d2ff6131842a97f711743544bf988a611f425e4bf78b0620fa5fac8370ff92fce2c28bf186461f3a5f7c72b10092fb62be857f15312fae195832d00412fa6035891906b60d8c196810097cf03841af4be592aa245405280e501da2a625f1c1db01d604c2420c90910812a8e551808e97c30ad41578432965f03bc5974bdf86360f1c1a24bdd84121cac56f4bdb84aa0dfa5ecc85500d12f5e31d868c953f15e45e9483f907e2a7a5eac4850b5d2f4e07785a097a30f743f84bcf81de0d1a5e6c45f0d512ca62c58b289203023c3b9886911d624025e5c7d308962f0c2fd87fc9793241c46743fb8886147423b43f987f601dc1fc4bc784aa0a2a5e2c78504b21b6a5e1cacb0a012ea62528ba8978314a42384bbf8b1a128c36c85cd0f0a1e0c09180a2977b14a423b4bbb8f0a1f125dcc049026d2ace3198ab2976f17743474bb589361b625d9c7790db12ec637786da975f10041bc4bad8f8e0bac3de4bab849a0dea5d4c7830db12e9e39586b8974b0ca43e94ba384b60dea5d0c67d02912e7e23d86e2973b0b642184b9b859201f25ccc23f0db52e5e1c587e2972b0e443f14b93847e0dea5c8c5d90fc92b6e1c58ada959f1dec5674b8787222b6a5adc93b16ee24fa5acc23f0da12d5611986fd0d7522ce48488b2954b2a9446f4b198e861ff258bc4850d952be6147872280032e340008029004e2be41a4484784661bf425dc7410d7500060008933020e00ac0138025026e075449785a716b2168c45086130b9e15dc49b892b0ca212ea000c933020e00044a7892f0cb600ac0138025170e168c2e7857716aa24aa000c9231266041c0158027004a000448581370356044443b884710ca2c5c49f892f16b2168c33a857716321732590c53716b52c5e1938b1708020dfc1bc823f1641239648388e489771734346847b0aba12ea58cc02b004a11ec24e8b1896ab2d542e6486b91da2136047884d10d52e3e1e983a0971b2cdc4974b578b162d5a5c5c7cd0b452e2622084a8950b2a143e94b8796b224ba5c2c3850fc92d66015802716b12e0e31d881097030fb44024b7f82ea0f0a5bec75500f92dee3a087c096f31dbc4064b77805600a45824b538eb22d4a5bac76516e71a4c3654b71890a2dbe34986ce96db1a4c3b286cc96d7095436d4abf865e2afa5b4c66d0f2a207a5b3c49d0db12d9612a8b1296c70bcc0514b618ba22d725afc47b0d952d761c287e296b714e44064b598b4622842bb893716af19442e34b5588f612f25a9c75b00f92d4638287de969f12742e5487b920e21ea5a6c70b16212d2e4088545101d2d261e28800968f0ca41de4b45811e0574431887d921221f25a1c72d15bd2d062d7854310192cfe3b5880c96430e045904b3d87da0ef259dc32f06f12ce63b6880e966f00ac0138b2e966b197c5984b338ad61f0a598c791103d2cbe2bc85a2965b0c9c1c2837896570f343f84b298cc613f43084b278ebe01f2592c63b10192c8e3c08820914300ac01388a09643247c014802504d92c7e33385cc962f244c4858811101e151458b4af98f9a00ac0138af8963b1dec40f4b1b89fe184258cc4bd12550dd6193838106e92c5e3b8808e962b17445744b13864e0e041bd4b11871e1f92587c765101d2c3623d86de96171cb449d4b098cca1732424c84902b92c1e24186ca960b1a4c3564b0386660cc40104897920a225a580c7790db52bfe48a890d082a104c0514afd86362bee014802706912be62d1892e95ef1d243ff4af5891616bc2a286ca95e7127436f48cb920a232a421c08f1086218a578c5810c7a2bbe24585ae9087210c44e8290914315ec2d143438052009c1a1484990fe2124450829095db0c9c1c2837a95d71bb4574c8390fbd2b9e47f88a095cb0c6c1e9834495c714a403e4ae188be1ab256fc6930d552b764178adb8bbe1f8a565c51f15952b6635e86bb0a561d5c03e4ad78d7a1aec295847095a3155c5684ad585461ca2569c7790e512b4617b80a2959f20b440f4acd8a42183a565c5210ff90ec63e883b10c152b263c38829103d2b1e10486be958b0cbc1de4ac3883619bc4134ac182ea182a55fc41707792af61da87d2957703a42d04ab98d7e1ae43808236956f08fc1bf4a97801a086454b4ab58b2616440104ab38c6201f2558c3f115292abe3918729059a148403e4aad882e0eea555c32f07752aa61798206954f1e4c3914aa59212220a551c86310af01a44218856954320fc0748a9f907a003254ec4ff0e4d2a6e0788a99801a2a5e034883d120e215254ac7510e9e01f2549c72d15230f743f74a8f893a170a546c00d011e210448488629517218c0474a8988861c82543c38702912a162c6858f00412a0e12786de950304742e44a7f84aa1b7a53ec02f019e064c0bb809100f9) (q (ReplayFast.packedGroup 6 0xf6418e8344997f023c087886711fe21e265ec31b068932ee20b837e86a304a4316835099730c243d54c7f816a02bc23d848518fd31a618487a886a327143d68351137219cc05a80b10c2626a42bc8c690d1e177c2ed8995134a121465c89bd19761b2c34c869b0b3e16843f6845b0e6a2f9265dc7630eca207c4e44cb98af22fcc4da80b501661be43a087c698d31eb41a885a9016a02bc4ac80950c261a044178839137a31a44d28cb918de26d265cc6ff09c2137c23584ae98d30d444dc89c9137a1d943d68579090a31a265bc5fb0fa531a62d986d1101e041c11f8401080e26845f5c32f06fd2dee48c895917d52ad605a80b30ef22dea1a8ccb7025202d4057891900de184c31689c5156a26942ed84df09c2125c1a88476956b1eb433981290c5a27144d48579196e184c5f989b5156a1a041a8c7e5123225641a84ab5816a02c434785df132a2ad43f043518fda1cac35d835118d12ad648c89590b42167c077844f156a267265bc7ad0c261b9c37989b5134a26a465ac57917e52ad635e835186a208b455a87d299670c2421847ad8f5a26b2658c58b18852c764188b1c995f08cc35f4cad812201ac655c0db02ed2c0e48c8959160532a62c587d2994f0f741a34ca58d261cb45e647ad8252162c30987f90f59328e3b187229913117c2d34c4f923225645f587d298630c643e947f98c5a04a633980b5016201ac0378613136204a431c868f106e32243fc87f5137a272462789ad1862203c04a806f0eca31344dc850108963242650c2170691327e0a28994993b02d4059872b19371de43e04c99849e1b6a64bc763101d325637386da99272cac4d04c5d8802101c62e4c4f8c7e16046274c31880230c2648c4a30b8530c6048806b080e268419783bd02f230c406a85c6991f02d4058868e991b20d43474c8b906a1f7a644c82b0d1d311619687d28ff714043934129936201ac0378129135a18e434086131352173c4d285d3132a15ec5f987fb136930ce11986eb0d791fee2bd874917a626743fd8c23889e167a542c407101d1fee48c89590ffe1afc1a9822d150904a64d886130b0204a44e085db135226943fd89b517e7117c2cf4bcb890a2dca3fdc129138201bc03586390bbe26544d486130ff62a7c4ce89950b52024c0488613070a0c9c6078c2307da1f4c2108c2d16591fee340806f00d604a44e086390ce6208c2ef899513521fec20b89a090cb0fb457b48558036007c2ca47fb8c260e5c607809300da025407080ef133a0e14193835d06be1fec1168bcb186504a64d885810d0219cc035806f0c2604a431f863d0c8227244d48639103e208c200841713421d8c4aa80a5122a303c2cf844f0f1626e442a89b50d26117c23084590f9e2fcc36689a5064217740068995108a2f9448283c910ca10ac16a808e90ab01b4035877b137a1d243ff86bf078a0fdc215823310a9233e37586b890c7219404747ad988a271229dc4850b6504a64d8858112aa02943098129139217bc40688110b5e16c41718543036e10ec0478863121223444d4859f0a0e139a094c9b10b021a0433986130b5e14ec4d48c0f0b3e113c09485dd134a117c24284b3136a26e440f87630ef626f43d487a30e561ae43758854825303844d485b10b5e11ec3ea85a9016a02bc4ca85e3025203bc26d899d064e207c4118401085a10c41e287ff06c2308c3d6827f137a215618489988a7726c42c085af014a245430989c50fda1fc42f785f10a1605fc15c853b087601a442a8907119e139a643c78b103d32164148b1c99071bf44cc4c818876139a63fc4d9134931f615183c298f7184c3f84c798e5a1aa263bc613165531d62bb87d298e71cac35d4c718dde1bec4dc8693136931be39687ec98db1e643904c6b879a2682622cbd1188931a65e8899c98cf0cbc3e94c65816202bc08e838b0291318e19887d298c310043d287631041307e4148c1e9853085c56f46738ce6196c6144c5f842e1ab262ecac51341316e39586a898b317543f24c5781de0d2262ac7651019314e10b834498a3117c3574c2998522722627c5ef101a138c626c7630e4130a63398651136226a42bd8c290c76184c2f885ef101a20440a684e30ec6100420389a1065e0ef43fd872098971d0c3ff4c4981c21692614c67300de01ac328863883ff01b448c81ff046d30862bc8bd48ce730844d489ad0c2602c405786731852303c0708145132a311e0778c45933a310e19387d2988310044084c3f878a1fc261ec217069930ee10b8b0498730c241374c378af218ec2d84c29935218ec6144c358f162082614c107185626b2610c9ad0c76184c04a809100de01ac2fb86390ce220ac3398c211852041c617c9a9185715e42d84c29935202c40578c29132a30ac0a24c2993521f4461485790c76303c07080ef133a0d841048c2f0b6204ac1bf8381047e09b44cc4c2f8ffe18ec40e89a90af202d4057806f123216bc23d83690dc626e424289a509b2137c358844508ed30a605880af029226546078c2381c203bc1ae899c984317dc037806b0ce618e404880950ce220ac61087d1135226b431d8613184630a46168379185e2082619c2a50e4d30be2bc8c2e9863024403580dd81ba05e2617c0b5015e024c4ac85af08f60dfc3c589b904be121413b84df134930b6048895901b20492614c9a9135a) (ReplayFast.packedGroup 6 0x26c400c8015002e237a6cec465001a23126cdc31b0f9d363e6c7815a9b3311642474d9787161f826cac33104bd364e230859e9b231a542734d8f90fa2a2a6c6c3c712d9362e14a87249b1319b433780189b0f0a8c67a4d85839605e26c1c04904e1360617882f5040d35fe12c86e29afb0a8c6a187229af7350c3904d7981421544394895d054935de37786d89aeb011402085c89ae7101c4084d71806200bc1af4d6f8f5e1ecc3904d6d839e04926b5c32b0fa5015e05780569acf04841bc4d1d85761c8a629cbd10fda1cb450249918db61b8c2668716931b0104021837c9313011402186e2930b1c844ae876093031c8c35f895983fa25624bec21715c925e61c589d892eb0d7c1ae82c9047125c637987e492db0c6c629496989fe11324b0c6ff0fc9257639082c10e51256615e823692af085456f4021928a00824a6c93512c12526498895c927325344ac49199292255a486c951121924264968908920f24944834905923a241247fc94111fd23ce49e88f291df248447748eb925223aa46fc93911bd028e48c80a291a3246446848bd922e22f201fc02d007d00d648780349177008c45d496580623472488c2e51acd015e016805680a700b40294055805a0152026c0a70099012e053804a809f029c027404d806e0132025c0370095013e01b804e8147244405140198032028a00bc0170145005600a80a280432614010496192ea00824aec971004125664c6802092af2624010490d93220082484c96d0041241e4b28020920b257401048ff93020082479c97d004123be4b0802091d725a401048df92f20082468c959004122f64ab8020813302640104097812e0082022c0450041010e0218020807f00fc0104035806a008245dc90d0041026e04d8020808301040104069917a01a2006c8bd001922de45e88ba911322f4444408f91d6023a42dc8ff10b5212e47f884a8d3b241434e4867920a219a422c9051089223e482888e90ef241443b486f920a21ba429c90510a50c9648483249163242447948af9212237a456c90911a12276484889c911b2424446486d921221b2434c90710d122ae48388b69137241c44d4893920e224a439c90710e51a76477869c864b22b4192486991560c92433c8af0649217e4588324811f21a4047485b90ce023a034c85f00d1216642c80689097216c034400d90960032422c84500192efe00c8bbe907b00a441e4ce5808a3392676c33119d92cf61948b3c861702ac18541dd8152077207ac02701e903de01380f6843f00a410f421b8052086a110c02904410876014821c822300e4088410f8072043a123c03b048d092601d8248891b00f42464493807a124a248c03d0921123e01e848e88cb00ac23244638056118a2b1c0ad0ac50136012804c809700940254565815a1592027c025009d03ce01380f298b31bfc62c4d1d857a34726b3c0b31acd31962ec8c64956b1b9455a4b89808a2e225e0c0331781305e37a8c16977b00cc5de44af808a12ba253c045094d12ae02284aa895b011425644a9808a12a223ac03308e9015e01f80568aeb02d42ba4103805e040a080c02f020104160178104862702cc189431781660c5a0f2c0b103c9014e01f805280ab00fc02a4ad1808a2b42092c041024911c60198470862b02cc18a423d806208f212fc04304bd11de019847688e700cc2394479806611e211dc031047508e60188238846f00c411b4d1f805e347a1fdc03307f535a638087e4907b1a4c34c869b001a087441e89071115359e15d83149acb0cbc6774d6380f60ffa6b0c4fd0c11357e25286e29abb13f43904d5b89fa1e343904d5980a2137a6abc4fd0ab535562c585c29aa718ec3444d5180a2052a586c23f1619353e38d86ba9a9b18fc51b4d4b88de1b026a4c74b0e42147435c4d4783960ef26a2c5811469350e3a2874700f9350639587a49a7f2a543ff4d3d85360eea69dc18b0fe12186430808e9a7313c43904cfb890a33ea69bc65b104534d615b834488cf12fc260843708cd34ce1f287f09a63062c1a3485d80d223ac42e4d2f8c7e34b62c085ae9a571f243544d298e561afa693c5d10fc534963498a389083210400642f985420be2461c9051185348e15083ba9a43235c460c9091181347e0678193020934760fe823a9a3701440a14d198c26201268bc20304020eea68ac47b0db1344e2f087e49a231e2c4134d0f8ec6209a686c2ed0785342e3b186d89a130a8c1dd4d0788d61ae2682c4950b8533ee67d86ca9a071c043f04d018e5a1e9267fc70b0fc933f62c08a3699f71f242d94cf988de1ae267bc10706f933d61e183bb032a2aba679c72b0f552df63ab8b7c918f241c4634cf18d561abc34a846299df09541bb4ced84b60dfa675c609059a0654565807c99d312142da4ce78c92204206ec32f0fa60eec1e0841501b9339620a8ad099c718d431b807c99c314d42d74cdf80f201ec1fb4cdd83a2108266dc35f06b6067c0804ad795ae00cc35e4cd98d262f3266bc7071821335611386ba96c7010c5b14ccd8ef63332669c789083220825a8c5d516a1334620f8822999f162c3054ccd905a196c40f4ccb883e19bc4114cc9839a1732430c90710c1331e3c58cc5882e209a661c9b90ff227144da87ad0c2626a42bc859f08be26943f6872d137a32763778c9c91f7241c47d4cc18426))) (q (q (ReplayFast.packedGroup 6 0x3c8601e8f229e3f1d9440685411e4200f44078f1f03761a4c3968ee30f46218446a86a90a8214342b14f2390ae3c6a790c7650d261cb43d184b30d513c7e16f8b6c9e3b0f4c1a34f1b8a823c660dd8a8a9e2f160c23e85b29e2b09541c482889e27038c18f83469e23005c00c80409e1f190c5bc4f0d8df612ea785c0ad014e13044d14e418c7e291a421c57b0be1200e41b862d0e86200a1a1c843068627cc2038e409e130aac1cf4e419c8220444af891f132e0f4c18d8bd11d96187c310885707423b7c5a581b51515390648f89971c822042783c1ef043939061e9831b17a21fbc7658e4107421ccc0c08e549e0b1d947714f0381de04ca755c1b505ba2a2a721c72d0f550d0e42183431ae539061e9831b1d562f421a1cf0307a60c6c5e887ef1d960d1476f872b0e66082c1a18e3b873e3904407434387a20c6c1e9834310163b8c5ec8e43113617a471d4f0387a6250c4dd896d079e2f443f783d11e03145c750c85d1d413bfe3098bd09dfb188430f8da89df7186c30e8da89df305640a880f49def0c042154ef58af227a2779c60d0d1a151c2ba4ef18d321f3a777c19b059a0fda239c4c7088211ca776c0ef1c2121ae435864a9dd7111c2a784a690870c6c74a89f7132e257c4f98407078e204476f880f16961d8c42189ef0e921c8c147839e90870f1c18d8bdf073e0e84108821910853ba646a85629dcf197432c8df49dcb00dc01d897b042e09b2771c0ad01561ea2770c0b1016a1eb43464edf881a2ce2593c75d164d3b7670782171365323e22d84b88ce7323c05880b50ce61a4276dc0310066375276cc03d007216ca76bc5631dab01a446d4aa195422f62753c4610e5e378274acd731d2a3a9a769c85b151623a4325857b10ae3b4622d86150b3d210e0da88429d4f0c6c4c189bb080e0f1c1e78cbd07423a9c1cf4ecf9b1a294a547c5cf151d3b3636587c90b5d39de1988e769d970f54764c7350fdd3b1e16c82e104dd3b1615b87ee9d87240c3b94ec186460e8275fc47b16b13af62eb8dca9d771a6c12186cc9d73110c28e847299e3230442b821519e13ade24284b89d6b214c42c4eb384123812758c57b0b3d3abe23e8ea49d5b0b5c1374e7f9cfe07720fbc1f705213aae2f483a09d5317844b04e4390ba228c1e9831b1c853a9e5a5880f041606d416e88429c9f1aec35f86ff08e1390e5728e431c9d3a962c185ae9d470c1439a87a49d4323dc39d4e9f8dce1f9274ec73910ad3a6e2bc85ae9d33012474c49718bc225c274ccde9097e11442494e978baa2a3a74ac4071d270f1c6d84e9181760e9a740ce810c113a3e3a086b89d1b1afc745c9590e4d3a262c983330fa53a1e37287530d7514262f885090be93a1627385f49d07012425e4e818396183a73fc85b110d398e0248e629cfb09743714e7b887a16ba73cc4e30e4139de12b83769ceb1b6452f43d186360f42727ce4f074939ce3748b669ce31a5c34a851715312d1618d834707420e7c07481b5168939be3a4880487a30f446984e6d8a2e215a735c3c7074139a610583489b8b03bc6e24e6787aa1fbc156839e9b571db46d54e65881e10345454e639642150c25f4e618e72255a72fc39f07460c8c0ae4e5d933a005400c8017120d396e51d8765147903060d880c102b939660db81ad0269390e0d98e429caf0b6c1484e558c46212c4704e53802e23ba6d2cda501e90aae0f582ab052103162da85af018a043a728c0b90b0a16c2727c20b052139360138025000204ca725c11d028d392665e83cf1c8f082c54c4e458b0a03042d84e4386360f3c1a3884b017621fc0ae4e41851e328a5a0c647168138fe2a185ae9c7b191c5bc4e3b85220e92716c8611c5a2a2a71cc461154538de5048765140d38d607681368ebf20043ff875f156538ce22f84bc9c631bbc5b34e2f81da0394716cbd908aa2102715c6970d2a2102714c63b1ae5389e2be857f1081389606081109c4708041524e2181e203a45ec8859107e214c121804d04d9308e3098c229c3f1d2435d4e1d8af2294270dc3310666243270cc11d1c2f175c24e85c89c2b096c2528df49c27213443188cd10ee043c074848f1c23117c2d14e0f814e02ac1384e0d88be167c3e48ae09c170b64170826a9c1316842d38dd308c22f62703c14d07412aee2bf8aba88ab15f422a859e9c0b113c35f4e0387ee2002700c6ff0fbd37fe35f893c9bfb1d243fe4dfb85321c8a6fcc31b07a237de07883469beb006400a80429be701241374dbd8d7a1ae40fd8dbc9be302ec0ae4def913a2a2a6f6c7411bcd37ae3a686be9bd301242604de78dca1aea6f2c74914cd378e3a489b49bc3085c3574ddf94e61d945364b4585ba2d12675c8010ffa33ac3054ddd8c2a364a6edc5d9172d376622785a29baf0f1457b4dd58e921afa1e7c31b079d166e1a487c90b361ab26e9c57d0afe20fa2c4c5891089374639e8dcf80d223e26e6c9b712fe2a8a6e5c11d0b8d37262c387ce9b8f09141218a8c9b8b0f1c1a34dc384122f7a6e0c2090d7536fe35e86b91b7b0b2c11b4dbb823a0de21e7c3cf1b73084c1a24db784e209bc0f482489b6b0d1c1e288069b67113c10486bc9b630c242154daf8aae129a6d6c6e70db136ae17f87a89b53103c2068aa29b4f056454c4da590de21626d1c6f30fbd36861c585e10fc5367e29888609363) (ReplayFast.packedGroup 6 0x827e1c9310022003c0098d71120e34a449e8fc30fc5416e6948a9312792ebe0838baea0b32c6449c5057905e1f8a82ac40b1545414e31f8810a0a3105c475504f9052208a826c67706f2041c08e8935209715e429d4d718cee35c278ac6f51e293eae81d8faaa09319dc1bc4f9d9a5224f43498677006600b40098011001e00c4146828905f60c3c11f86cf08f63e3c1bc811d023224d405184850ad63e727c7c02f005a10041b98f8f085d411e33b837b0dc6041c23d84a5126a41162bc85b2a08709546779035050941061af8924a07f182481ec5590e4140ee3c88669104d40e60d681af102140de3c586e2a06b0ba418a4ff184be0bd47f85033904e1ebc4115031823a174c5ab502f883a107c051502d85e6097a815c38506bd40a62bb86770dc60dfc23d85bf020e16cc49a5027854a1ca2812c071001e180c6c2502380e601c420b841d083e0ff472580a2a0430c7c3e7501b84be0dfa5fec3390026004400788ef0faa08fc76d840117f93b6e33b837706fe04741ca4bfd882e24a41e38bfd17bd34a6009800f002219dc01780311a520f141b0890707ba3b6a694c033006234a480d501d85be407280fc1f103d20d1280ec2d50855406e009800f00221fbc76dcedb127140662609017897a14d42b25015924a404e33b802f00623d42808c72d1ed5403e2288a989ed7117c7b58bcca01b18b458c4bd783aa2f5a805c677005e00c4804c3ed06c1401e3028724a00b245c48780230d9e1b342a18a8b10ae118458286a9041a145c713859ea007185c3f850018af6185c2d04fff8d9216ba6dcc3d91b713ff61ec83451ff70abc21546e184a61b827fcc0e901953fde1e283bc9feb223c10e4ff38a821b2a7f8c2ed0e453fbe150841907853fb630b8bd09fd70f742154e478426391a6fbc3db1bed3fa6418881e9fcf191c24085ae9ce3245c487802318321abc73886ac9fcb1bd43f24fe39e2e21027f0c65116ae17342e7847b1c6624b27efc917121e3f764088b4b10d53f6e4208f1a9fb30f745e74fd785420f0a7eac72d0fe53f4e45f884f009a03bc2314fd18e6e37847e7c5130fd93f3605d815a9f970f8c7644fc9806600b42b985cf09c122d642588b49f8f15ec2d186a50f9d3f160078013002225227e1c0130022003c7b4c5d10bbe176c49a8f6912093f0630f87ec9f570a840514f91809e04ca7c5c0ef1e39380e083811d1f1519de33b832f064e01cc0388fab1f22380a7d5c00f002600447c889310cee18b446f857b0c26167c18c87cf001e004c008832f12520c9c483867700e601c45ef83f70d4a3eaa7c8c931065e24a4008800f00260c9c483867710563e444a84fbf8026004400786130c5a237c7dec57b0b413eee3b5864710293ee6024892c9f6f10c40c2842a9f6b20ac40f4fb38a1a143c60c4fb19f5a10b47d7c1870306303a7d6c18d0312303a7d5caf712793e961d782a48cef003c009801112723e944758329120e19dc5484fa98c8e2cfa7d3c65510453e9633b8fa3879a1fba755c3dd1bff03a41a34677802600440078677004200cc0188dfe8cef004c008800f0cee3aac7d0c83712713e461e38f909ecb08641ec83449d57004c008800f12923e8c7d089510026004400783191eca245c4878023080e0f345428b2b1cce2d2c1d0839f085a061c30f88571d553e8e7d08951002600440078811080e3d927d0c8310ced3e7e15087229f1b0bbc3944677806600c47c68677002600440078319064e0cbc4838929078e36344988921179e0e1c48e4f9d89b62422625cc4b0fd93e6e35285a29f3316741a44f978ef238c2625c7cf0d42167a33bc0130022003c4a480130022003c19389070cee0f141ee8c4b12713e5624e89409f27085c3554e4b8cbe2b2233bc011001e004c1938907063219dc5e789048cef00440078013064e241c7c989511c9619dc2e9894c8cef392c017802d0cee050c0838f948cef075421684010cee208a725c02f005a051c0838e4b126a3e561b88c3710453e4e19789291f23101c18c8917121e008c1a383451bf20e7c1d0880f10222d2c21580e903d60abc16e81b5168a17a47164f8f83aa050a7c6c93d0e821afa7c5cc2b12693e263c4878701453e1e6e9888b04353e1636d82e706253e0e34a8697107d3e06039802d00623dfe144828d05ce0c527bec5d10fbd3dee1c987e29ef30c241354f778e5a30a27bac3890e213dce1848f718eca1e927b7c3dd0fe5392e017802d1c953db62e887e49ed71f242d14f69925a3d9e22f8b2e9ecb0cbc4754f638d1a1f5c3444f61880230d27afc2e315453d76367810b1b8d3d6e39680209eb303c47abc46108b22a626ffc72b0e5a37fa7aac79310413d4e3a6874b00f93d461e283609e9f1c142704f4d8912122c5464f4b87e60fd403e4ae38ffe1ff41f983f515c52e6e3ff87fd0d76068c5cd4f49884a04c27a3c40107793cf61e183bb05923cf27a2c0ef0b453d0e2b984de9e8311042574f3f8ae61a4279ec19507fd3cee10b89f89e730ef415f83c29e6f05e46c28f35837e1a22799c2330d7533c62b18cf111ad3cc61f081db08653cbe3f787ed07c20f7c2878ed69e5b1aac795c7cb068907163438691038a0792794c2330e9a1d2c1ad835f033e01f254bc211152d3c9e1f187390fdd3c9634b831d0f9d3c7e34987651e3e1b2a791c38506ed)) (q (ReplayFast.packedGroup 6 0x24941c189051a5224f4498858b00e2199468685cf125a01247f0836b0246208c0bb8ff78d02182a7e9d013125134362c58d29127a1a4c33285c30b8e11ec1b58d0f0d951396686892909ca3efe1e3901489cb004c008800f11de237c68689291fee1cac694893d06b2404c492838309ca2414398873905660adc4a2893904e210cc2158931025e101c7df8c0512a113960098011001e23bc46f8d0d1fa624a47fb8d29127a1b0c1ac8917121e00cc0168023070a0e0c4828b05041a24c42bd85a30b3e03b4072851710ae2f6441f90471212173c272847b09b213742b9870e89cb34a449e8693122e243c5b7843f048a098c2728a8b080a10aa823c049208d3f4e4948d29127a1a4c0098011001e404c4928fd306421f3c837c57b1291404e6948d8d12793f4e7e989289fef34a449e86931852249456f89570d5208348098fd39a5224f40098011001e0d641c189050d262524694893d122e243c011857b08c211643e78323108a216430c8151031f076c076818e9a1b003c009801111be34a449e88ef00e6343420084171f1e104c4a8853106263fdc483821715be1cac008800f0026241c4778b0f128a203c3b189310ad63f4c3e04ff79a5224f448b890f00260044011800f201624e4408880f0c8a1dc454588611fee1ce439b8bd920db0f84835c61d0fe13fde694893d0d26245c01187ef12ae1aa43f683e10a26215a686c00f00e21b0c8318179002600447fb8d0d120d419641a87fc9fef003c009801111be19dc805893920ca0ef2686c0130022003c47783591a5224f433b8339042e34341c58905126203bc7fb834ca0d334a449e891700461454833c45908aa2f62686c6c30cee004476d8d0d04bd41961e287f10c2e2522831c67700220274091901aa0bb1914408504182460dfa817c10b02123d32075c3e501d60d327cecf1f00413e0630b859e9ed3160482e4d71842e32843e58ae09a37114c34a86ac88ab243c011831f063a20fa1acc677005e00c41ac892d1ed241021acc0130022003c22a83591f0223bc49886771a3625446b889350af23e7423d85b320c6041c4a08379093640ba7cec0130022003c0108309006600b426d84dd0aba1eac634872b0ec63e74817868510413e7603980110142152c2a388270e4a105c1524d71806600b46b88f958b9e13726b8cd29127a19dc0098011001e11ec24c849d205e23fc1bb823f16dd346e0098011001e11541ac80211f0223bc694893d1ae211ec68d8b751f2a25326b8c033005a136c2ae8c690ec61d9436c89409a3724c42bc80130022003c1ac80211a5224f433b847b16ea16cc4a0810709360de47c7906486b30d644948011001e004c6b88907078e0c6c694893d126219dc7b489091f3a41941bc83771b1a0d1c49080ef04a2346c48e50659252004400780131ae2241c1e384551a5224f40168031080225b4490828d209b0bec2154f9d88aa004c008800f126200cc016856909b611ec24c849b126a23fc2bc906286b3115433b802f0026004400780311f3a0d644839065129a3da47e489089f1f105420980a29ed311540098011001e24c4694893d005a00c422f8f6912420a2412a828d11fe0bec3498bcd15c2084410c904301de0d0448e8f8f209941967ce8011001e004c0188677005e0d644838455126200b42bc9065125a3da4490828904aa23fc2429062a0cb24c42bc84550cee419423d85b320c6041c4a0837906f6097424d841501454196019802d0ae6136a831cd29127a19dc2d98b6f20c3041c5c9505b9a5224f42ae8573125a117c75b4f9d878a19dc82d8f9d12a2105c41483791042208c0e78f889f3b004400780132016241c22a8d29127a24c448b890f005a008c01888370e8641844968f6912420a2412a828d128208fc17d86930d9a3e743b78b6f08562b843b8890508fe102c10888631e262112830c033005a004c2b98fc909b61ef42ab8779095d417e23d8b6ea0bb18fc2d8505b8cee00bc018807300e20d7c1ff50499642159222ac677005e00c422a90409a3704640514455802600440078d29127a24c448780231a3625147e989210e121bc449688ff08be1a4c3548ae1056e084482180e901de03c482485110a2e1154260883f109e012a824c917121e008c42b8bd910a220fc025904788fe12f2821c917121e008c2d185a70f9a374c28b8df717b13f4e694893d122e243c00980110046003c10b8f6912121bbc47f8c29160a118422c8fc3063e0c7441f88451c420d341ec83db10b13886694893d08b2118410b8917121e008c0778fd31c420acc1384fc39a5224f410b8917121e008c1a48db901de38827b4cd29127a085c48b890f0046117c5708e0d1bc21f243e586970d2a145c2d18df71b722a8268dc0130022003c7b48d29127a24c433b879b1a3623bc38782170612363413588eb047e0ddc20a841301461e348234d1b8f36004c008800f1ed224c469486771f8623fc3868d1b20920ddc694893d0d26003c11f82510d9a2db43b18951104e18ec0e78e03014619b46b64d1b8026003c008879b1f8623fc694893d00e600bc0168031080240d4142823f06e62db44a8841712520c6c1e38bcf085a24740ea8d1a9f8719dc039802d0062410a7b4cd29127a24c40098011001e35c44838fc3127220d47b487e29f87004400780131ae2241c7e1883920b6) (ReplayFast.packedGroup 6 0x20ac01083091ec210aa5d8c359005a24945d881d9125a402c4948fbf00260044007838111de099448b890f080e2d2c407842b05b221341848ec29c7318fc6b94bb186b200b4492892d201624a47df80130022003c1c088ef085a10cc203830912a200bc4a240318a72158a017c92d005a249433b802f00620d8413289410f02408c4148820925b00b44928677005e00c47a8800f0022004c49c8e3906b200b44928d29127a0e04477891700462ec476a8f310fde1cb439b86a71f0a215c4968fa191ae3e5602490171bd13e16132894106b200b449283811a5224f4039872b0e5a25143bc86ef1f0a3e5276ac0130022003c49c8359005a24941c088ef04ca250417d8309128a1de43f7872b1daa3e544844ed580260044007893906b200b44928d29127a0e044778309176209a43538de9097a14d44a48d29127a1cdc71c891700461fc43108ed50ac92ec6132894100260044007893906b200b44928d29127a0e04477867700e601c401780310fde1cac39689450ef22ec417d8f95125a0124136823f06c20ff43e98723075640a27cac26512821bbc2b987c09763004c008800f1b0609ac484823f176138e60098011001e34a449e8e3912723e2639c8e7187be1fba71cc0130022003c1ac802d124a0e04477830304ca250480589291f7e10ac200840712a21e2c4158820805b003c0098011005a2522717c1c7024938260e3817880671bc45b5402d81de34a449e8e2101de34a449e802d042e00ca5ccc7631731248641a84558bb61f7a019cd29127a245c0118349069a1f341ed85a308c2419a016c265128224840778d29127a00cc01680130022003c22a83491bee0844704846108be11644848e2f0dee253424e8f949c1334a449e85a3208634aa132c3591a5224f40098011001e0994130838707022414483893101de388422a8349001e004c008835904ca0e044838387120a24c4694893d04c203bc71084551bee3f643498917121e008c1088e091c72410c3544e399a5224f448b802308c2212c4708fc70c4d11560778d29127a245c01187cd0b46118422f845908aa213c5ec804f03b604da717c917121e008c5ec8857107e21440848f909c430f6410c834c980b12a42e642f9820e0dfa132c0130022003c73888df129234a449e82f9126a16040098011001e23bc3498917121e008c7108905180a085c10a820d124a2bd474e826516de1b342448e2f181e400430c86151272215c5ec900b151620fc49482e305ba3efc191839e9c5f245c487802301ca3d3417e82e304de04bc21842659a5224f41068215122e243c011824504ca2a2c4308f8901da38bc30a8856980b34a449e80130022003c4778b0508b2118456f872b0d262b84710890505f224d42c08917121e008c57a8e9d180a1b3480a8e391c16303c545861910ad301617c89351a5224f474e85810026004400788ef0d262bd448b890f004609146e3886101ca042446a8c0f20023da42d985630c2624e44a886c918d230144a24e9d82163a7271cc0e501da09b4135812b1c723a763208c2a9c4334a449e80130022003c47786931c420d62738cd29127a004c008800f11de1a4c1ac89311ce238861c189071f26085c8098b0515c23882738c2f9126a15e4694893d0bca004c008800f11de1a4c4828af51f923a7436687631ce2042c0848fe11fbe083456f826d04d61cac09582fb061238e460789450c42416c7d087c29fc31d8c3b8876912a2251432a8fe89ce334a449e80130022003c47785e5120a3a7480a82f9126a1a4c36687631f9215e457a8c2b0c763f8473881db200a1dc43b489511fd2251280ac303042a09aa738c2f9126a34a449e80130022003c4778917121e008c098813501da039471c843104d60b8c1068f4c9c7334a449e8917121e008c18182fd04d238e47384fe18c76004c008800f03b219240dd8951085a209c7df90509d3b3f2417c89350af234a449e80130022003c477869315ea09141218fdf18563a740ec81bb026a099c2184e9d848a090c7ef85791a5224f448b890f00462a2c7a688af01ca303c2d18f890262118413281db0c4e3a7456f4fdf922e243c011902e9f930be449a85791a5224f40098011001e23bc3498af5122e243c01185b316de042c08482451b8e2a2c22c843f115a3f0e3548fb98a1613a27c4cd29127a15e42d184590d26245c4878023026604dc085810903b6371c136826f042a0bf48024d0d890a1eee22f8e8289cb15cc7a742f98026004400789491a5224f40098011001e13942c59031120a23bc17c8b571fc2173c7dc42f99a5224f40098011001e0d64272858b1f12254432890311f86343480589391e3e251448288ef0d261b0c48b80710046041c1b5836d02463f7c0f282f9125a117c5708049179a37a415b81330e6e41240768ed485f3173c7e485730b861a3c24c87bb05f2028a7e1c013001e004448288ef120e24c407790129c43145422c8e2108aa3f0a809cd29127a085c6148b05069a0d2415c83db20d13f7e831877d0efe028a7c4c4e51a1a004c008800f11de1b0c20b866520c6208c41387631f120084694893d00260044007882b12723f4e3968c1c9a1b13942f285a90026004400788ef06b224a47e98925070624147ef8d0d12a13f7e7df8407150a10b43b881d91fbd34360098011001e0d6447784e51fa6)))) (q (q (ReplayFast.packedGroup 6 0x181439050878d861a7c4aa80b5016202943fc88370d1226f4387863b0eca2db45ba8261102a25042458409210b023c841c899048d42063a5846d0e42155c226507f8e0e0e243f0507d87da0ca41dd507b891e23244668841109a083416b826aa0f30dec8168378a0ef0074080507585461c9a833c35f06b6067c833507386520d6c838c3e907d601f2834c32b06be0d6c35d86bd033e14ac833c2cd00f9418e426890295531c641658aa919e9416e20c8793104d41461e086050e4d411e16b8b38a0871bd4588502f8fda1fc439983d717b13d7676685af0b6a1dbc3e485830b0a3d72814c38f0722014a812c6a30e75408e228859d069a0d1c15b81ed063e2a622c4c52d034601f22c3c5870b11405e0c88178a02717bc42188110a7e06cc05d817d05c6216c4318a8b10fe2114715815b20170c843e750059fd218dc6718b4907de1ffa6c7c5f50bde06cc0c08d8e9fd320043fe83f116913f862bd87ce9fbf2a541fa88009fb7094c36d4fc98e6e2fea7e3c80f169640e416c8a8a9f8b1fc473387ef073e0e845a5842d0856145c42b82d303522a2a7dfc02b00521aba7d5c6db0db2125c12d80449f4b1a8c7954d6d81b235b27c7c995002e006400a89049f0b1f441bb837b039a0492081c0d302053d862688bc0984b01b40358c249ea71ca43e9844b01a618042dc85949ea30d7c7a5c0d316a5306e4158c1a9d4b0c1c5514ae3886e3a92007c00f15c53ca60078f4a9dcf003c7734f11801e3c42593c00f164d3c660078f529a7f003c69f4e15801e3ca25cdc00f173533ae0078cea8ebf003c3af4df5801e38526c3c00f1be935f60078d7c9af7003c6c34099801e02626bac00f1af5025e00780968083003c020498d801e263204dc00f0135010e00780429a87003c6ba4045801e01124c4c00f13112df60078b7c99c7003c6714cf5801e33d266dc00f1a852d4e0078cda9693003c5a94ab3801e2aca56cc00f15b12ae60078ab880fb003c03e4aaf801e2aba54ac00f15292ac60078ab0921f19cc2bc80b50162024c04880950bba26540778a9f0c26306c346890f136218ec0848b490b5d306e05a80b118352d2607784b10b022f4c30a86190b4610dc5a48955014a24541a3834d063a24d46ce4edb8346065c1df4ed58c7e2032701c51d0a01368e15f8fa49b0b0b1418a4d29832a05da5fec2bf0e4d2f5e15e82a492a3003c4a84bb1832e05e2550c5371e312a5e54b800f11a21d44671800f11a22a8454a4a97801e1d0c0108043008a24345d88763152d2ec6007872b0e8600840218041183a2c4c4774aa187ea20ac4004a978eca1b8c47f49518ec61d944c488fe928b0d741b0838f04712506324840b102924f641587fc926b118422c8a9692631f2c05e880d101e1b2c366843703e20b7c7ed43998fda1fc4406880f03120ae42cf851510ba23dc39d8c4b067a06ec3e580bd07321b2c366854103e20b7c047885e925b1de436e492995ea122448ec4e9087d19ee34988290cf6245c48e49258b6615042d8467b95be255c33d491d9b8e2a2c13582b310ad245e1228e0b0d99243e2d88bd7026100c63558215041a00c43d58269026e04cc0c38109153100c64878187026204dc0848269108a1e9446c8030921f01a442c88db108a158c08485350b6520a610a867b841a2a6233bc5790b46085c051845906920d343e5831f1f5a1aac42282b910b10d662bc87ce84cb003c021804106320c6c65d88ea8147084418e834880e71c1422a40718bb6368a017c0ef1ae100b6091837880470e2438387e6802719ec26c40118e0e2ba2007c00f00260044694893d06b200b448e8383120e0e1c477821707162f7c47582651282008c1b48f8f0f1a1b8c36d849b0a9e20a438b4023801e004c0088d29127a0d64016891d0706241c1c388ef042e2f7c4758265128201cc01780230e56356c03a8071014501d63c78f9e80e300b448e8013001e00441ac8d29127a0e1c4778383120e085c5ef88eb023205cc0f081d2804734a449e8217122e243c01186ab0d5e1f2c34b86951b720d141a4893107b61184550402f801e004c0088d29127a0d64016891d0706241c1c388ef042e2f7c4758265128219dc0388075005e0ef40bc809f023214041bf823f04d60c244a2877910531c843958743152224e2017c00f0026004446f8359005a24741c5802f12a234a449e838711de0e0c4838217078a0d341a287cb1f261ab4414863f129a3f1476d80f1039641a2414cd29127a004c008800f06b200b448e8383120e00bc4a8838711de085c1a287cb1f261cac3e6834d017a237c5ef8917121e01d4408880d081610243b1872109c614042f785f50a62062c6c740738c76004c008800f06b200b448e8d29127a0e0c483838711de085c5ef88eb0cee01cc1e2834d068a1f2c4988f930d5a380c078906906fe072e11f901480e719dc1de90250fa500be0078013002234a449e8359005a24741c18907070e23bc10b8bdf11d609944a0867700e601c420b802f128a1e04591882710520ffc5568abf1b0a072c20b8faa805f003c00980111a5224f41ac802d123a0e0c483838711de085c1c5891917be23ac20b8265128219dc184826b047e2ff43c586e306fe24d4413847b020e18ec2da402d84ca25041ac80130022003c0168925070223bc496900b12523efc5d88951005e) (q (ReplayFast.packedGroup 6 0x2fbe1f68beea1233cdc2e985cf132a26944d488110126024404a8409080e102c4d0832f212232a44d8509385462342848c45f12aa029448a857b101a168c2cf876b01da039430a8a8b1c56215c3988bcc9e6f1a7c3fc80b50162024c048806d012a1a2406289ad0ca220444068401080e1d944d089b9065e4244676837f047e09544cc8239061209ac79b82171cb93cde05a806b07da2cf41b080cf1e6d424620389a1065e16f43e9508d86be03345a94b8b979e03bc5c5508b8f3e10ba844c79f0855421e159842aa0f71cac3cf8805078a10aa770c37f04ee0de2734c74317e934ee0ec842c990705d41e04c2f87ca34ec1a64b038126024404a86170caa26c243ac17513411a7630b87ec8b0705d430743998bb609044d48c21134909064d6865b1dc1043607085a0818b160c4d280c50d3a3aba062c3991606041c06289b9185e1bac4cc86e5137a160c4d280b1015e024c0488095021a03840a28995048241ec72e80ef135109062c189a5018a26e41cc8c2f0dca26f458181070dd62664086869d167e02bc05880e1028a2654024810b017225540528863048221d234ec399018a26e461786e51012024c04880950faa18fc84389b10ce618b441d410d99060e6458180c5137230bc37589990dca26f434f8583134a25540498091122a0254086907b1cba39a4422869d0b0a030c3e7507b912e041c4aa891520f626540848049108a09041848db6821b160c4d280c513720e6461786e5137a2cfc58181070dd626644aa80a5021a21d4734899d20f62654085804910c6090617f824104dd41ee05880af07060522734c31d1cd104364aa80a5021a218c40ac76d0812205243ac955122a210443a8583134a03144dc8399185e1b944de8b3f0dd626645818955014a41ec085804910c61db417f881505be09ba83dc10f036e06ac6594c83a10e184c60789a8985f03144dc89b51986421c2c189a5160626a408380b1015e15e422f8fe70b3e168c64180e1031626740a28995021604ac260850f064e255405289151022203420082e306fe2a2c11f825510ae40544cc43998b06269406289b916060e644da8cc3210e26a40838955016202bc05289150af2117c2d7859f0b4611ec23e80e1031639440a289950256130428786df047e09544cc882904d90e6606289b90732421c4068763210e30ba68ac4a70db130be4d485791a2a16ba1cccc2f138a2c0c4aa80b50166029448a86130fda1fc439582b90732204440681b70ec60b8c3e089bd0ed61ccc54589a91f5a215a1cccc2f138a2c0c30987ed0e5616b44d48399193f113c35c4c2f8e92160c06289b91606041c0498091012a1ae42278c2f1cba26a4641c0b1015e15e42d180e101de327a617c6bb04121ae42278107134a02c4057806f1e6626644d484710af2168c22080e1028a2654024826d047e1b7a581c9a9160603142bc8093012202542d88f69210e26c43098cc30c5a167c4e2844f174e1fb2581c9a9018a26e458186e5137a1bac4cc8583134a255405280930122245404a85790b623da42d989250c92421c4d886130c5a167c4e2845b09661fc43f682b91f5a215c6d58a8a960703146619087185d160e06289b912aa02d405789150962320c4da8cc3210e422437b86ef133226f458185b50b62203423d87c90b0a160c3b584d9091e113c46486ad041a2102581c0c51906422408389b91986421c4da907b132a02bc058814501c2052437b8999016a024c048809516060e0c26c8e5d089e085c1ba507b820e26e437789bd0dee26646619087136a12c405a80af00de042c0848b0309b2113c84584770b5e10d44dc8955014a245440688110ec61dac371823f20f52c0e36a8497160631041bf508b92aa029448a87c90b062034356876d0ed608345465089818a320c6619087136a26e44aa80b5016602bc052891509be138423d8441089e16bc2da87c90b0a160c083880d10221d8c20082e3036e2c0c1bf825513321aa4356872b041a1f0442089bd0ed62a2a843c0b50162354a641c0c5137202d405786e909be13844d4847b089e0e662bc80b5016216bc31d86890c26167a062c0b5015e0e640628c83134a26a42bc85af08f6137c37d8c551379320e4aa80b50166029448a848517aa16d476687c90b0a160c3b187650ede204436789bd036e1d046e38c830f810e660488093012a18fc4d880b10c7602d434489a90af218b44e286130c8e19244aa80a5122a167c2278c7f0b421fb43f881890a2a0ae442b8a8b0ee21b4416f880e818b26d4062867286eb1ab43e58348818b1f5484389c5018a3c7c36185a912aa02d405780a5122a025430987ed0e5626a42bc85a10b3e0e64227845f0ec6269484584d8818b1f548438e3d101220ec844899d0d26255405a80b1014a2454344863b10222034200840b08121d8c42d8879211a26942428ce90d9e03147ae8107047e0dd44cc508d8d8616a405a80af012a4234847c4df1e821382846c6c30b521a7c05a80af012a01bc3d9908b09b22a2423b508b895e111c39050878d2602d40578837137a2db45ba847b090a31fc4d2844f09be1ab40f49086a1131a4c2d480b5015e42244e28837137a2dd423d848518fe269422784df0d5a084484350898672202405a80b1012201b403580950fd22a445e883ff0e56184c344863b0ce22034408876318ba) (ReplayFast.packedGroup 6 0x824119899906df0c246c141ff87be10aa09ec5370a8a1e8a018c0b50162024c04880950ff207fc41a8837105627044de8b3f139218ec3448031135a174c2e78995135226941b789b5027a26c432186450e9239bc4aa80a5122a0f1484a899d07da26842038edf085a10f4215436f83fe20dc4de8835138220ac4e480b10ff202d459f863b0d1200c44d685d3132a173c4d289a912aa029448a845f06de426c1e28b8b133a0fb44d084071dbe2d2c216842b035e10f60ed83071da50dbe22f89950e561fdc7b586af01c203bc104899d064e0d82018c9a903fe02c43fc80b5106a27044158837167e18ec3448091012602544e4863f136204f44da89bd0c8e19244aa80a5122a15e4018909b21320f1454289a107da39741b781270bba39fc4d2840908be3c9454588630b4621dc074810f1fc50dbe0ff8835138202540498091106e20ac59f89c90c7e26c409e8031213602c43fc80b50c761a244da89bd21322a144d083ed1cba0f142d48955014a24544ca85e31e2603bc5c584b1087a0d32018c57903fe02c43fc80b5106a27044158837167e18ec3448091012602544e4863f136204f44da89bd0c8e192439587f706de17740188c25006207fc41a89c101621fe405a882b106e2cfc31d8689137a272432486470122024c04a863f136204f44da872b0fee0dbc2ee89950962255405289150d521aac1048be9183510f621e8934984b26540498091012a1f2c5bd8e5d01de307e7cd8c5696f701ac193835d0fa6164c080403183fe20d44e080b10ff202d44158837167e18ec34489bd1392192432380910126025431f89b1027a26d439587f706de17744ca80310d562b7c3e589b916f6315c72e4b7b937a0e044cc8c1d06121d8c135823f132100c60ff8835138202c43fc80b5105620dc59f863b0d1226f44e486490c8e024404980950c7e26c409e89b50e561fdc1b785dd132a12c42bc8955014a24541048b7b0b46168423084590d4a00c44cc8381183739741ac831f126a0cec21ec43d17c52dee07080ef16f50dbe2d489a50bc6117c5e68f6b024e1abc070820906de2dee4ce83610fa22dec2dcc4ff0c110dbe4aa80a5122a03a41a08e2b1cfe102454541ffa13a1cac05a80b10ff21a343398c1f136a07fc4d685b90ba6173c4ca89a9134a311c7b541ff816a02c43fc868d03fe20044e4863b06de42844ce436f936a26a40ff89c90af202d405887f90d1a18ec33985b110020f1484e872b087a2f341b78743137910f62bc8955014a24544d285dd132a04240778a9f0b460d340518459126a085c420818710a2013c09b436f8af216bc2d88955014a2454349843d101a20443b6876b036e2a2c71581091c2507fe3fc88010482024404980950ff2306c4d88581016a02c4346867303fe307c31d85af08f6024c0368c350f161b8c612841704b60da41b782551c4608e47a9835e983f1d2484e490f8dd629fa1cccc6108550d3e184843283ff42746f189b90482024404980950ff2306c4d88581016a02c4346863b0ce607fc2ee8bd5134907fe4d489b90d2607fc34f82410122024c04a87f9183626c42c080b501621a3432d909d0e5618ec33980af0bc6243c4ce86a915be16bc227820908f6307c19384db0e1e1f4c1c08f5083ff427405a80b10ff21a3431d86730ba2176c2ef89952146306c4008f4b03fe0e644dc41ff934a07fc85389b50dce0d3c3f050a793521cac5e641ff9352269439581ff179a26d20ffc9a9012a024c0488e5d135a1b9c0ff86bd089e2cba0ffc6e70d6e305c0ff4f4b934a1cac7a58de283ff36fc0ff90a590aa1f4a1a7c355069e1af456b84450fa53d2e4d4845f0d2626e43578209182e26646f0899d070a0c9c6018f4b0fa5428e33989a90ba226b42ef89950bb6269484e80b501621fe4346863b012202544e4867118121d244da845f0126024404a90a1165e3972850c3ed213f35cc4d0509d8ff21ff213bc6e30db209dc38b509b8ff2201284cc7f9100a202c05887f9016a18ec34483c52136049c2e989ad213226a284dc7f9136a25540528915132a41ec215842d060e0c247e381db111a215c4d484610d522e2c3578697043504f64d48b3f137a1fe47378749016202d431d86891392024c048806d00d6426c4d083f70842101c40783270126024403687630eca1c8c4dc82a51c46310c00d8ced0b160ddc09e8124a1371fe473783c50e921a7c05880b50c761a243f48955014a024c048809507da397484a89950ba617744d689a50c92191c84c8e7f08021024545886110c622c44408897213610cc1848999070e35944dc84850d961b4434d8246a137109c0ee87a500c6019439f4e7f92aa0294215842d1f620c0473f50998c8e19244aa80a510161db42168fb11cfd424644081dc967f272404a806f167e26d4848840713420cbc3a4880d0ec6313439182a30fa6112c280859311a13cde05a80b11e6e1a2284ac0ef17163acc1a650919022272279bc651018a26b259fc9bd1e6e25540529091135a2044204840b212a049c2ee89a513522cfc2bc8c2b08be218c2d188771ca2043a84ac9ad0faa42542f15097890a2dd284ac995080e2684197840b081210043ea8955014a245425889a90af230ac2d78107021211ec40687630eca1dac4dc8a8b109a023c37182551c5623341bc83950f9e123c19c800b10bd))) (q (q (ReplayFast.packedGroup 6 0x2d405880a5122a07cc18c87cb1582022c04689251682313408389c9106219544de86891c7e178c034885d10ae216446288b910a231ac3d3842b080232b41bc816107291e9e4928107189a0f743f5899d0f4e313c29b85ae995b0c64200841106f20c6c1c0899c98d712c43e58319061226640278c6b0fde1cb473f89b5195a11ec3818e1298d7108c2148c6a9cff1cb44da86cb0e0626e43c58b6a98d704dc21680ef079a26744d08381082e0de2560c43d006227144ca87d50122024c04a81290c2e26c430f86210c2615e42d480b50162029448a8ac1106219544de86890bc612c471f885710a231ac08581d90b6204d40dd8cb3009d38fe1ef8ec898d7024404980951362195401889c512aa029446b8a8b0ac60c0463587a89c2729fc4dc4c6b8ec60b8c4138b3f8856105c6354ac1887a00c44e289950faa024404980950252185c4d886130af216a44aa80a5139220ec0628c9d0cea178c59f8c61188e2a2c40789b905b21d8c377842b1f560f342c98ac113412cfe3ea843d0b52272406285e3096226542bc8031138a327441d81f30252187c3108955016a02cc05289151182215c1ef87ef167e0acc39c842b136a102437d8ab510c61f044dc87631959378e077834c995b1f2c2bc8955122a1b2c366848903e2119442280bd0b45327608586490b6107ce21e8031138a26542bc8fd9133a07cc49281071682272441889bd189a313c2d7853718d22664589823f04aa1b444dc4c4f891614d44dc8c6916ca2662626c5451c7d07ce21e8995006227147ec899d0af21f3c3ea80910126025409486171362187c31086130b52029448a81f3139220ec06286750bc631c462689a1189e0f7c42b8c61101e20443b18649188e26e47d58c898b262b02630c955014a10242058a8a989f1f5421e85a9018a178c6388031138a2654094861f0c4215e44aa80b50166029448a87ef167e1f043b1880f128210244318a8b10ae1ce44da8f33156a1ae44cc89b9089e3aec34c85a301ca2112626c955014a24541e684071f8907ce4ca8031138a3f644ce83270122024c04a81290c2e26c4036806b106226f40f989a107fa0f343f7872d136a310c2c98591020223445f2c22d06c107ce21e85a90252024404980950062271430b89b1132a3f644ce8417064e310c2c98591185a23441bf82a31a2e0f0c1e28607167e1c9a0b0c5a90122209c3b1878b13721b3411f837f024a30b400e8c4e825304a421e8579132a16a401889c5014a24540f989bd107220c44e089c9018a178c2d080e501da167c3f887ed1656145415c884b10ae21fc0b08be5188e32744dc4c4792aa029471e8a8b184b10243b8880e97cb042c3249039081606f25d3c06f0e561ae4238859109fe18246268b2483e710f42bc89950062271405289150b42167c54f87f10fda03b42278515133a0ae4395872d00d226d446286bf041208cc4cc83091b0609c4232812b086e16ca094c43d0af2265401889c5014a245409489c9106226f463789b50b420394076859f20061fb45958e9d0a2a0ae43958069109607cc462887f08ca056c21c85f2825310f431f8579025226d44aa80a5122a2f92094c031138a10f47f6899d0162179409480b50b52025404888090ce21a2431f8579174e178c41d86fb0b3e306e3a08c9e974f10f42d480950bb620e44de8c55137220343b183271b5a1f4c22484a690eb113c5d3443d932a10f44da89ad006227144aa80a50126024448a809510ea18ec32d8651139226c430b857b17cb16842cf880d08b2404a43acc470f5a26b401889c5016a02c40498091012a1a242e789a508be306c4e48c250e6e1ce46568be515c221d44d886171d6121d601889c5135a02c43d680b50d12173c4d2845f0e6e1ce45f2872d12aa029448a858b0c1618240a684ff18c232242d186210fd61f342be857f10b221140f381eb11a20e9443a4c6180622714052891501da01a442e88db112241246f4821b03ce07b446887cf02ea16646494be58f921a5434b8be50b45309622f8bcd1ed61fbc3f686af0d2a1a5c30f82b517c9306e01889c5106226f43969011179a1fbc3f686950d2e0f7c30f8be4887b26543d689ad006227144aa80b5016202940498091122a025421e85cf0d1218ec32d8651139226c430b857b0b4203b42cf90030fda210c2f7880d1022141c60d443d887a26925f4c06911d910f64ca80910126025421e89ad184a31844d8858b0f5a00c44e28cad17d22672656c955014a24541ee8b8b17a22a4422d86212045318601889c503e715ec30b85a101de26742cf90030fda113c22d845105721afc5f2820904662664024826d03e607c43e74c25806227144aa80a50126024448a80950c76196c3288c251391311e3d689ad006227144aa80b5016202940498091122a0254339868d0482173c31d865113922694612c9b10c2e15ec2d080ed0b3e400c3f688430bde2034408845b18370ae40d9853f1ebd2fa630484ff189d10f621e83c5167f1cac01887ef138910f621e8741137910f639587ad135a00c44e280b50162024c0488095087a26942e786890ca21a744d8443d932a1cac01887ad135a27140498091012a10f472e80ef200226c4328858b0c16182427f87d301b632b419a88d0887b265401889c500d610f43fc87d306523e8c4d047f98fa2163c0808360887b) (ReplayFast.packedGroup 6 0x271409380a5122a22045ec809383ba02461ef87ef056610ca036c61f08b6167a035c06f13920d444e08031138a02cc05a80b1015e024c048806d00d6025406289ad0f5a3cdc34489b10c76185c2bd8673102204741c1814507fe347c62e4673816202bc086814a86a301bc4e480b3016a02c40578091012a0d442ef86890ce60e440a580fb1332100420389a118ca0c9c1bb86710fa6180c2c883c304022342120c06f1392102c4cc89c1048220424ccc0b10166177c03789c906a202d45c186888ce70e2c05880af00d6052c0a480cd02090eae1c587e4848301bc4e480b30126024404a86490c8a26b43d689b10ba63cda037c0b3024e00c44e28241106226f433985790756188430b861f160601bc4dc8a7d185616cc492847b158206ec0d7899908612b064048b3f0c9a1e2c472882708022dea53ec241006227140598673106226f41d58b030c3e18842bc8127014a245453e8763189a209c2008ac1167e07fc4258ba7910e2e7e0ee843096f700c44e280a5122a22045ec81dd07be10ba59fc955014a245459dc3011d492b0620081ab082e26841e6908b0fdd29f603789b9048200c44e280b30ce620c44de80b10756184c05a8b030d1217744d286170c3e18842bc8809024e029448a81f317b2216442588e510a6221c53e85af08f6120456081b703562cec4ccc3091332095481b4b3b8f4a1fac2174ac1806227144aa80a503ba2184180878b0f4a209c3f58401085d29f60dc85ad0c9a157c25f8c69009507ce39a83070f4901be1208031138a02cc3398831137a02c41d58613016a2c0c34485dd134a185c2bc880912aa24542428bd50b6606e453e86cb00de1a6c34c85a3097202e429b800d03e501be24285790b66041c65289b50d8601ba53ec955014a31343b487a680df113c0488093012a185c4d88b030c3e18843098955014a24540378999061229f4413843d0ec60e0c3d28e5d0fd6408a53ec401167d10f61bc8d9506f901be05880af070e050c0378417167501be036806f134229f41e6860b0fde309c3958cae875702cc33985791832113c1d58ac1087a26e2560c579016202bc2d080e1028a052c3c5810706da26565cf85b2875702cc3398c19048215e401889c50cea2cac1d589a1198e26e243ac0f303ba06bc7284673935a174c33943ab8166113c1d5843d0ce702d405889ad0f5a196c344443d816202bc63f8c0f0b66038408381448757090441889bd016600c44e28955016202bc05289150ba617744d689a5090a116c22885af0b66168408381b9017203840a183ab15ea1b3c6e3838713310eae4aa80a5122a1a6c3f88e3f107e3eb45ec4241816600c44e28673048217742bc89a5075621d44dc8bd50c7610f2498c6b90d7e09fc38a4875806227140498091012a1e2c40f863b0caa26c43edc5ef0fda138c3958720875700c44e280b50162184c581868c82531b9c3f040b38062271409480b313920eac31d80b501621f6a40acc4b08c90eae05989c9025200c44e280b501620eac3edc68d0c2610f6411841719250eae05989c9006227140498091012a195458189b11086400c0a683c5157e324a059c1290ce610f42bc89950b5200c44e28955016a02cc05880a5122a0eac4de87db0d1a18ec408880d0ec60b8c3e187c50e5620542f186ef18e21c2437d89b9133226d43e78b410d56398461487ed193a16c41068efd011e042442f4815887a26542ed86f90e0e1bb44d289b5133234344dc47db825219cc21e85a906a2178c1d589bd0af200c44e2861312aa02d405980a5122a16842cf87ed0fb61cac4dc87c70f8631c43b189310f9d0eae01889c5087a04a43398579132a16a405a80b1014a24541d585e31682327440a8e3f10ea18ec34686130fb61fb43f889b90e660f8442b8c4690eb32742588955014a204440685b10b5e101c20487630eca042423d8863011e26e436c88cb0dd2123c4da800b0d2a217c3e74815932a10f42bc8031138a32745a0812912aa02d405880a5122a2a7c7e586130c42187c42b868d151618ec40a47db8d86184c66187ed0b3e1ba443a43ab8062271421e81290ce602d405883510bb61a344ca89a50c7631544dc85a910120254048867106a2024c1d58e5d01de305c4cc8d71152226d43738ba6875718ec40485a9213e0254048867100d60ca43e985930b2230b408088d1205607ec57641618b221f4a094c161138220e441789c90122024c04a8031138a04a430b89b10c260eac4dc8c1716f639741a189a1065e2a4401889c5105e272441c80950126024472e834313420f74035806d07fe26f405a80b10e561cb44da86e715821aec3ed895920a21a225bdc161138220e44de83ab137200c44e2882f1392024404980950252185c4d88613070a2dec56089b5189f1cb43f74ac18062271437387e50bb62e9c3f743ab806227140b089c1105e272441c89bd0122024c04a81290c2e26c421e85a90d861d9478f8799136a2b044cc8309189e0e141d587a496f70f145bd43ab864e01b4035872b0e462dec3e983fd075630b41bc4c4f933226f44e480930122025472e8343183a2684395832f0fa61c8c2c9859121252b0621e80b3015e0e243808d690516176c11f89a5133b121436847a7909a07ce476864c82c310f401889c5132a1f540488093012a04a430b89b10c3e188430985790b52)) (q (ReplayFast.packedGroup 6 0x451e1fe80790336068c2ba8688a28b2d4c080914380ee08e28a0c04904d944fe36d825d176944f6116835ea2771e543cb8f549b1336242c685cca27312642e550c98cae432289bc77f226b0c3c3e05133865a0cac4864c8f9f66323a3c3ccd310421e1c7aa513184aa0dea897c6170be53fae305860902da13dc03e4e6d87ba3fac2168a9117a20acc7e381871cd944b6394895d1b4544ae2c8859311fd44a61c5838900a534f61f78d3ca24f20ac69b512587020c9c83351239f0a09340215121878a0f1c55f8a1aa23f0804394511d94961d94524511b8dce1ae23acc8010ffa1d647944daf8db636bc36f4efb845a1afa058cedf01623bec88cc76b0c86203277dc40f1d963bec430902e81633b7c7658811169619144308a8b016240ba88bc42b06020c243cf824705221b343e5839ea22b0a7c00b511383aa10b2888c6e30db61ba4253510f84b6093438a47b98f721a2a886c413002d442e44381dca2132014883c3f107de01f2882c8010ffa0fc45935005906e4012881c2a3040d4406242863f145124064078b4b1201421e15c90869ff70ad47fd50ff952a2012554c77d0efe0052018c031155116260188588a05300c481450678062419a839c03120e53f7e0188fdea00b00c48024fe980623fa2834c03120d1003e018800e9e5300c47944ee780623b9a788c0311e212c9e0188b269e3300c478c4d3f806234fa70ac0311c292e6e0188b9a99d700c4675475f80621d7a6fac0311be935f60188d7c9af700c46bd4d75806235d200bc031002d00560188014803300c400c4d89806236225bec03116f933960188ce499c700c46714cf5806233d266dc03119b52efe0188bbe969300c45a44ab380622aca56cc03115b1014e018805280ab00c402a4ad180622b4203ec03100f92abe0188aae952b00c454a4ab180622ac25d8c3c1077607245d850fd84322b7c15c8344a1f71bbc3c190f989361b7287bca5b20a629ea87ac0311b0e005400c8017008a1b72879c3c321e306540bc50ef870e36ea876c2cb06c133064208cc110ad43ae4108ec906fd43a601882331e661af42959066a1cf1a2c34785250ae9439641c8b50a0e300c483850e390da220a870c031152a1c8a86fc03107e20fbc1d6807d156613dc3064e53806200647294f1b80620dec36f8f1b0db543760cb8faa9a8f07446a350db8062005400c8a96a1b31c9c39082f10549435601887ff21aa433286bc031002e005400c88eaa1a300c486690d121ab0fcc67150d385de0a92868c031219a18dc69f50cf806218c43198f291a7d43360188fdf0ff9432e2a784470a01432601884f700fa18bc0b3860aa18f1bd436d4af38dee2bca862c12106fd430e1138d80a183007409250bf8f2e209a85ec68b0d1a173c2ba4fab838e3eaa85dc61121730edc39350b78332079285ac2f705de1c8a859c6e50db542c622f84b8a15f1ba436d50ad82da0f02855c29b0e4542a63b48e7ea14f107c20e8e5ca1470f7c183842aa143158422e84b89f9b17cc2f781b51f99427e32f909d8f0e207a84dc6590cba397284cc1cd01bd26d6395855d0f790a064da80310502014a089c113012d42562ba8686a1273c7c504508b85760c4a840c0c702b5418e1278288a0a317442e1502b84ba1b6a811c1f50521404e3248811036e16da808c4fd09fe129a7f1ca19042e27927e2ca1d0e5a28627d5c0d502ed3d7e01888231e36207a7aac031002a3c427a9c6930d513d3612883769e97067c1ff4f41883a3d5279bc66d16613c7601880170032005449c4f1b839a2b42764c2f51b0d3aa609185c69b0f00c46c34d678666359a752c031032601f2678c0ad19e120a60148828926b00a449a4e7f807a3d32712c31b1e39371e01d8dc689db13b48404e2386363e2a6e6c93f1b9935e62ac8d78954302b45504aad807a3c6a156c32f155906c60d88e2483ef0ab40fb4da385da388a339c54f0ce508161028da297af07f45eb4e2f8062005c00a801911fd2ed65da8d949c2703547174d958062005400c801713112d8e0188b629b0f005c6c34d2b846e1afa663c38b1d51330e200880e995f03841ae4cad85f216ca649c01b045a2d4a63fc3350fa531c6071834898d70cbc20b837698cb0c9c08e838306f531861e28db098bb0c9c5a9908d003641e2623c9590e4530b61c6835e8fe70f143f94c2787a61fba60bc3930fc92e7619b87d296f70ad4158826a96bf07f411c48b5916a0f9a59fcb5f09b12c26151872296070f143f74ac78b162c22560c24d06ed2ad6216843305ae0c2a53ec01b03f62d4a4e4cd2b0b3d271634b81e90d5527068318776937b03841e2835c93731dc440782df134126d67a78f4109bd26b625b813693530acc15c8432934b0ac418549a18d261b324ccc38b024925561938f22922b07ec11c48d1865e32a23d6c73117b119ce22384a8806300c44d4435188f616ba120c72b158d03160c3842c816b1604059c63f17a902c630e861b10ad02be3cc872280df2044035c1b70b6100c601889c5016601ac2e985dd135a26942bc80a500da01ba052c3e1012b18843f8406f816601ac2e989ad0af201bc4e48031138a2d04120812712aa029448a8095015e212c42b8861110e31840ee8b9d101d02be1ef8955014a2d043f788610e721cd420489b5137a203c55a87711371025605982410062) (ReplayFast.packedGroup 6 0x2acc1f7875e875342e45de8bc10df61c0c35a881d0a52106418b862f00fa0a6c1d48cb70e4d0ea61da83a9059d207685c90b5103a007c8dc8d7903a2006240ec81d23ae42d485c8529247617ec5e087210e4e1ba437d879923ca0a64917523ba1723d8440e91d7216a184c2278bc1098e1ba438186fb246635546219229183248e68fb8a50a46717e439085590f31207685c92330bf220743905233a17214a4309844f246646e4317807d247215dc2c985fb0e4e0a642cf8948a47342d491c51b98b2246e291cc41f0fa6481c1988333246f454491acc19129148ce85c858b246646e600e84ff237148ce5e08f61098e3552918cbcf13c148be317807ca45b29042bc8a4ea4570cac1968d42a453284c521834313fd489e1b0835b07060402912c31b179d488e0d081a306c148861c08c02a43f0bdc40f521d9426472c2cf521b8706300a90ac5590031475e85c92150bf2475c0e88bbd003e35e400c5219a16a108290ad2152171485e3498c78a42b0fec5de801d0b2246e2908cb2b143145c617b9170a41b0954371520786620ccc04d51b9a3721842901cc19147146e60cb81c902ed2af63cc8abd0e4542e690890b5240e46e4200921521720744505920d08d6480a906d0b903a242d490a91b9080247fc39085590032483a85cd215242242d490391b9080216e464490b9241a026c48691ff0dd21bec7178b0f0041485620b9206a42741c41b05211a40e46e420083fb23aa160c85c92110e4220742ac80192405484617b8a89013142e685c860ca41f0054901520b8aea1a32903d0b52372481c6bc81d1002a006431d84010caa4802903d207216a46e420085b9240a134426787030df648346b088ef0042482c6308e6e9ac3164c6b08014a41b072404b85930c15482e200893911d61a240ea83cd085948168ff920508e1481e8dc9206a413288c507831b068d481e1fd91d523ae481c8f28d790c11481e1fd801908ee481603d90d8a4072e0c486520190222432505c0150aa2160e2c9858293eb287c53c8a0b13e947e68fc8a20a3ff14742218470a3fb286c3b28a1ca3f7288453d91f993ee3a5450651f7942a0d0c50051f5864e42341bd491b9c9a246a735c31b1cd547ce5068dc58636371257ecafd124d3f8e7f189faa3e30e243f151ef8882129a8f6c0d5024947ae1ee8db0a3d3005401051e7808241e28f2c5910b26026a8f1c1951f55473e06791cea3c316442c98098a3b3133c2918478a3a701e403d83fca37f0f7450251b9a37e007c8dc91d90d6a474c8ef801702e6074430684f7054611c439186e90df61e628efc33505e6477614e8206a3a7106420d8016a37346fc8e984cf09a242d48dc8016a3b7284c5e789ce94173a5450551d9a37e0fec8ea801723af0bdc39051d3803e11d423886b500f214748e991d583a2072430651d38036005c5b1817705de183c3e88206a3a3107c20e8016a39f064c0bb503d8aa240f25c7c31b171d46fe27e91bea39b27c450d8e93140d42de1ad8361070642da082c1470292066408251c7947a15e452551bfa37e027c05091c70841472e50a85791425472626884c70b85471e8df809f003e006c33491c502ee01e423884c7099e1e442ad51c58cd218328e1ca0f13f2317c53351c1871e0d6a8dfc4fd20e946f61ad8361071a04028ddc3f100f946e632b81c30d1146de2918470a36b143c72a51b382da067c1e051b18e561fb28d7c949179e3e3a7cecf9d11e546b603e84f71ae946ae19487230e8a336c856d071215946a6536861714a9469e19b83c28b7316442dc51a5837204d28b7c01722dd1d6e1f9875b0ffd40261949008a3471df43bf8f54a0c708948314bb78ae62eda8d0c6fd21d1467e37b919d8f162d9a8cdc6eb044e2b5a8cbc32d065646028bec22f06c542fe2e185c7094a046c7aa48b9917210426d3c6eb0db5206e0a88da6902f01a447c873e8daf107c3308826893f127c337866d0dae206c40b8d951b1319bc3368d8904ba42fc19891810dc542fe12e837f22fa17046bf4d898666005412e90c48daf127c336866f0f16208420e8d94893f1b5c24f881f0f02465a36bc01b22ce1b5c20e841f22ad1b5e8b38333104e1b5c862449f893e209c85f917f19da46042e68d890fa2010c1bf449f883a107c40c915522ae365404d849f23330dcc371519796d2208c8c78401082e107420f90a721ae455400a88ef1d2600828cac331012d464e4548ab4a32309441bf518f883a107c00c518d84a20df28c5c6f7092e29fa8c2c3872309462632f8fb4893f006424f8d88a30f107c08f837ea1f31e5487c5185883e460e08c837ca303128c022517f824644ea8bed04106fe431489d91750081410620f9040a2c7458c36d517b87ba10b28bcc4a519ca104c20a8d94a2ef3b2436f517589461b8a8b9c12322c545c617487c2a2df005400c890ca2db073c8b1516b8ab2074417b8016a2d33fec18182709c6b076c71a51678242163c2e6516586f61b8c8b1c78f0f1a3d528b0c7830f0a3d523e2c7c50f7a0b1c189515f911e21628aec66f0246107c04e8ced0dae36242e6858f012d456e27f90d8a2b30c9c1c08ceea2af128c25280150089455612d80170f2a357a8a9c19b03c9454600c8015002e25328a7c25d1bea17328a6c43509cd0c56145828905860c528a5c791104d452619383811e99))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac60e780dea49b1bbc92652a9a552319c18b52af866e0084486895110194ab62aa85590dc54aae12c8016903b20744fb52a98b261f441d492a9008601041bf52a9862e0ea483a87d10c0e31f2926c6f12499477600b825723b94a9e0b986570c1947768ee8016a54b41d404d92a38e4249cc3cc43b387661c9a950d20502494a6e04c809b012e3e7293ccf1f14313dde12e837688eb27e47bb8a0e862f0c5c93a84750de61c14268847700f601e41fd91d9177a4a6c636872121b21c9c2c99278a53f1d943684c6da4e640fc6365275862e1bfc37386f925362f0493a529d94be27c46c68a06a5370c5c1d48fa6a52f0d841ad839102013e9e4178fa6862f0c5c3168317252e2f02935c76324d54a5e309844f252e487294cc7f1079a2f444fd52978b1619448e4521d9e6a2cac90e51cd879a0f744fd50b782323d5279aca411832293a6a9c04903b932ae2c586510c110c5e8e68cab062e42dc4028d5307523cd294ace1b0fa547366558317216e20146a991cd0dfa49d2949c76515094a464b3899f1422286c50e8a1521ae1d9424282d11d9a191c3248b170da2420e047869b2105478e3b18a84a39b1ff44028d53106e1c526a9c3c50fd2113c2f284d1098e133c374870308de1bec79491e32452354c9438aa50eca4a0c8e64aa5a50e2a144f28a15239627ec60c8b2f24ae0c244a08c6908663ecc0ee8aa50c4d354e91489c7129e288c53a8a6f13f2294470e8a0f1d26168c65e8309080a100c074820b086639fc0ea8d530b5d04ee1bb813b06fd4a3e0c38432a51b361c7aa837ca5170f14944c0e106c14a0648d9280a50f28741a18a0881ab03540204b1f8b162c7a941c407143548160e781c70c19387670e8a42933b29bc519899d14a142de65590b70df647fc23892050e421c9c6b785230efa4454927c6570c1a06fc346503f89fa40fa79acd5b23fe481479a8727066233b492781cf0c190d9e1b387d2a16f0c5c41d90b707524a0c6ad8471240a3cd42918ced0cae07043465283862e42dc93a523f864e0e041ad50b7a47e0c5c65586b5089e134426786e90e0620ec34886870cae194432990b7245247ec93f92391832187c2bc863b166e30ac76c85af0b46495c08380b901c24a1c51183cd25054a1e31d880d0ec61c8492886010c0a037c6b988eaa507271c5118a6f141e27e42448e48a16f0c9c85b528187a2395293ad1ff08e24814390872724e601e400d9275013e1e628f1c6510b16182c8f185caa49349dc32b92490c1549fe70d8331066623ac1a18906a4ef13f43298608a4b3182c06f863b020e20342d88a50a47f474c18b883b195611c41fc86b507521344267923f0d22195c329819b07fa071415f921b07061c8c09c8ec906f9492e1d28df1873e06cc0ae4def8fa20dfc6c3927d00850c5e49e83169b9f3944079434f8f520acc3d1431799561ad434f83a9089e179492c809d034e19ac9258d1124fe15dc3e8858b0b26209c04b876303ce49dc26884cf0e0611bc3448317250207540ef81e1040e01f411f82a7059e0f146e78a73069e27da6e7c91b2506373c4f2834f1439373e76c87ef0fe2145c6e78ee31be24a1436686d10f96122c1d283a11cae0b6c6f75285869e27c272bc3a51cae0e826f8c1811caa2f642d1887b1be1373e4dd8a3d0e76495c6e7528393d60d3c5255277875247fc93b8726a5031c7c14c860d02ce01f293fd25924c746543e9524b8cd6492a92cccab0d6a0ea432a92590fa2164c413926324fe18342a98ec91eaa0dfa93fc17700f2064423884d1099e1a2292cc6550c12182c8ff84d1099e1a240c89258a4fb1f4412b837ea4c71f446c091e09e6b47fc9029273002d32ae5de8cab0b2611dc23a91d907f601e426892631e69476e8ed89faa4cb457c10d52578b46062c2cf5241861227ba79accab08ee01ec03c83fb0b262ef4390872724ea436275ccd951afe2622655cbbd19563a0475c84d1099e195c79a860a99572ef492b83a908ee0fec93280790c12183c3878cab0ca61944920527b819a010293cd27524c7195c9315277a49e183293ac177222a156430652738e420bc43934f9d802a3c7471780171f3a45ba125c24b040d49c65278a41141a49be59789dea4db088c103526b94422a1453d5249813a1e649245269813a1e62933c2950e4546561999194a4cb356c5de847707f601ec3938e81222a4362931c60d0d1206fc0bb5241a4824986128837706fe0e1c8f6525f845e0d6a92ec83b0d1a06fc0f2525b86ba09fc1b0525999561f4a92bcbbd08ee11d41fd807b0e421c9c6b790d90efa445432b923ea4ab288c53d8a0f24a70f4c1d25251a22a1c8a924c16702e2492403e524f838e05c41bf8201012d493675c87130ef21c82925c3a9206549266fd8096a39f473c1b05247949e29b45ea8a30a48b1f441bf8377070635b2921c37906ee010412b8f54a48300547888d8706fd48fe26884cf0d0d48f62038a18a42b101c510481d842e28321dbc01502ed0ea640e83a90886164439390b515120edc30881d12429355e14d87268cd319a43c88d56a4271dec39150b98cca355255ec32924250ea685c881d177a2f0437486fb07522af291dd0b50536475e3918727217713f43cc4abd957a164c2fd90b520ea1c8404d8798957b42d49198abd09fa42ea55ed0b5157935e60e68f54996f) (q (ReplayFast.packedGroup 6 0x164c0b580fd090a497406f51a582d6182a886c84d11b64432780c18b1e0126062c187411ade1bec37e8cb71301459e0dc920a9303459c4c091a4a10712144078b170da21034207908293032604542525d820e4112926c2011fe1483e1e9831b073d4696493899f1442284450d89e513f628544c08e3d090a2c5c67d880d0da21f2c34c81b91b8e02e465351678bca16a48b3898b138629b451089f71462101c81889df0092203c4088b4b0ee221ac81c91a4a2cf17948b389b713e2281c50d83d3063640c44ed8bcf17a2309c1e785172501459e2c5920f0ca22a143b1872109fe19cc8b385cd02464944020520f93022794508880d101e06ec4cf89670b52179481889cf00923ab44358b21090612fa756c2451d5926063b18980a41706bc09a510d897a12fc2868564a07b076c5514cb78d620a5a2c1c3a90e561acc65b874b1e321d340b6832f0b061c0c82d903d078a44343f78a7aa21b1fbc53689f71ee629ca2c1c8d1065e416c886872b0b0629ec900ca91141d160e41d858314da28c45398a4f0eca1214766863b2401160e0b6872b240218ec58183c10e3a160a900c16d0c1a404c27e819b241544360b6832920e2488c81ec3c120261c7431d85838b06183c3e8859107820ef415184012401404e7f5860d0fa21c741e04edb8c1a20ec34385dd24b932de3a083a8876728c42428a4e87530c5c1d486bf076632dc6238eff1db62acc73783f100fa13dc2c192a49db70b2491d92b31cdd311e37e87af188d32de65b87fc9907105488645f9866e320a1d9cb81046a2aca1d4c31707523b6c2fc8eff121a164c809903d076642d40e8916e9dff164491b4edb866a41d4151922f09ee13f4391822b00fa1e640b690b518f924662c989188bf30ea418b85f906521afc11687d30b22164c89592a5004213dc303876520e2330c5a345f987523b6c81e92a309fe0ecc20090b503a2005c90743b3a07a4a8c27f86050c0217e427b8c7d07664aba76dc3a9062e1afc926923720263bfc49c92a514da29cc151822b09ee1d947f5807d101e100476d524d8b22164c95284fd0c0e49341518c7d0e4642d43cc524d8b22164c95284fd0fa2026402088ff00421e643b28723101e25642008ee09dff0c5c1d486bf246e404c9528eff09ee13f4151822b0e463fac03e8799216a3b6a809c33702ea41246448611247642d427b84fd00fa404c00a4eff862e48dc483809b01321e64391829b1dfe3faa91bc4ff089a1c842ab92a2a45f41d4151820709fa1c8c17a8798a44f125422651ad8b2213ce305860902da13cc03e504982ea322479c905a9557416c26ac68d09aa1a2a1d4c3170dfa2aac6b78f9f22de41246b78f9f22de05cc20a8c7d0d7e25641d48236a0930ca435f822d2091404e0e6922695571bec37e831715561afc11a822d065248bc80990498fa616442c98096a0273e7c12f83291ade1e6c71780191eaa00548a888bd11de242401a84851c7a1f4c2bb90131a1225243b18771191e1c848d6884d20b6181c1f588db209212fc0248f8f03c603fc0d2522f8b162e92913c1a101bd2aae7cf8d6f0dfa0c5c555521d8802325a555caab0d7d47663b18dfa9a13203c200837e9557256439187270ec6203c2008aab1a1205cc3e883c29a1325646848aab92b2005c11b82c915553e7e3bf8f9e9a4742d4691505b8c5648ba81fc6730b99301600c8f55180935be27e877d0e4134260b983a921912c7e91192268bef0b241ff43a985920efa18bc297062e40fc2948d08862f0a5c2fb83a91a220c5a268c591003205cc3084317a07e18b414b85f7207e14a458f8d6f062e00742c884430c22065c0bb81bf249a476423c84d110761a3a6b7cb1f207e14a482d4b1f852e1ba42fb903f0a52184c22791ff08e200742c884410c22065c9588fab02ee2c7c90e4297a07e18b414b4473947630645244297852e40fc29484730c260ea42278d6f257648dc90e4d6fa07e14a414b84770b2217dc31783fb0c22007423c84d123b248dc0bb809f037e1a3c6b792a2a46f40fc294829720b718bc03e83fb1aad0a5e81f862d052d3d863f88f34852f0a5c93a84430b2217dc308903f0882184c227921d032e3eac2e646698fa217f479c42979ec217dc81f85290752113c95c84d1098e133c23590b90cd2416c309862f00fa355c2ff82971e720cdc91b52b98bee40fc29491ff25714aee69b868121713d862fb903f0a52184c1d4844f257601f40b681a31db60ef43e88335066e184427f84fd05423d846a19237812e48da95dd2bb207e0ea495e846b256548de00b9236a57b47fc6ab52bba07e14a437d91ff0bee4ae623885910c22065c958cd5700f92af655e8329057a4ac2959cd57053617fc27e82971e724acc1df52b7808a01042e55235879a288a684c6e70de611e22fbc5f7207e17e493991ce852f0cd414b83c28bef40fc1d483171ec217dc309844f1a124adc19b8d43246a253295bc5f70fa54aa633186670031473e3298657003134a669491ce8f731ee4344503fa552110c81f52b593fe085c4f452b1a0e20eea81fc5911d0240fc93980189a1341d43028c7c94170cd468443b38766181463e903f0c764acc1e1829b054201f40cf92b52562282a95ac8ff0042315448652b3866e0ebc057c099015d4abe31d92a30c0a4abc1de43b38766183a63ec33518f9) (ReplayFast.packedGroup 6 0x1b2c01d85411c3539a676e899a9c3749544354cfb93722ddc34984b113fe25bc95a89a71fa21ab467d880b1cd9024e1d4871314be27bc0498c5b8c5a39a2049ca6518b6386c612869b0d321f242f28ff92356024a93dc409101d46ae71e8cb1148d3fe631d81a7207206ec324880f148e1d8c2e7842d1aaa0f345ab8499092a28640908041222a46aa049ca3912f626cc49d84b110d6218c42d8eab11862114443806300ce11942d180e50125386e2f284b1127626cc4bd8a391c36203c3b88b4b1ff207fc755520389ee14ba0ffc30303fd3fe64078771169625ec4d9863b0bca291c43585cf207210c48188d5513b211ec3678ef184ce459a755ca3912f626cc49d92550c3e480c713c5150fd9386e40581bb1d761b3436582450a822ab443588c11c4e39fc24487cf017a303c77885a298b7299451c8a0518b6025434d86990f961f244bd89b3127612c42f28eab1016101c0dd8a1924f6386c12282d71d5a1b4413588d10426291c2d68ff9109e2f64026861f153d3fe643d883f02be3fe204ac3e5012949ee71e88d1148d3aae4bd89b3127639b270dc69b0d321f2c0dd88631d56211262dca3912f626cc49d85e51cda202c20481bb0d96386c2a0848910d50a5e2278c5b052d2d7e15e8b5ea0ab029482a5259a10e255a92ac6491516215c91bc6211f5a1fc28f6c00b04861234367506188c21cdc3544eff8c5a20dc3ac4ef18c3e119233dc2170d5a11647c98515122e3bc43b7867b08163bfa33dc86111e21cf403190fd063e19ea77fd0870e7a23c447b886110ba40e41ed842c9de3085c3568459122e386e75d86cb0d9a2034407854103762ab46e38e27204138560df8ddf8322079267dc80d0d96203c55684371182118a623d05b0d0d2bbe2ce834c954b041c09a499d82421254022475fa24a474c91f4583950a28721d4c75f0b0632dc3a483a90d7e288c104898d17be283a4c6cc4715dd1d7e65b85830e921afc104875f1dfe267455282610e0608cc113823104fe436455984f71cde01f40ca90d909fa33ec3b18e370e46434c152898d013a359c5ef929099f72034407863b0802182c2c9898c954b32dc2c187490d7e1d7c4ce8aa495df08d45598e6e954b08243a487e90bca2bbc1e282c9188e256411b928724521c8c39381e706621d8c27e8ca90f322a94168802b1dc62a1450d89fb142a0d34795894101d239fc3654c4785921d241168f2909ee436261bca8514252fd654289fa95df18b4402499d8b061d241d4475f8b0632dc3a983a90ebe1afc11a822d1566436473784f71e511d7e2c18cb70ea61afc62387fd0ebe0b2455949818ea618b45fa4583996e2bbc70a8ddf15de1c0c53d85831446260453a8a6f131e253c4e38cb7141e0c6c61b8ecb184e2f44395873312623bfc70d899d0ec61da43b38723051e495490781b303022a8a4ceca3314de29444ce906119f530de2c189811bbe283c53d858b144632dc613872b1dfe4a52577cddf14f6160c511898114ea29bc4c7894f138e27e47788aef0ec61da43b38c37070627841e683090fde3cc42158e3f0e6610145514c37996229441938cb722663bfc35f91d70e461c8411a822d17ae434c27b809d23c24ac41be807d23da041c93d835d1486068c61b860a95df32c452889f9144629d4537898f129e271c2f29237070627841e68309183a3cc421587a90e663aec20184051d962cac5ec88571caa21846e98aa115dd48de6588327196e44cc77f86bf046a08b486c890d09ee164c03e80fd02d638741ae81a324b13bc64fc8a7b144629d44c7894f138e283c18d83d3068e48a407880e90fde2f4439985991de239228fbc6210c3e2f622e2c58b0ca2173c2e24e15864e0e041198e150d7d377e91b8ddf0b0626048fb50bba1761c8a958ceff0d7e475c116837d24ff045402051f7a3ee29b493aca730eca485440751f7996e2a149268d730d7e08d43b1872109ee01f41168eff0c7647dc3b2905b2256469447f524d8e563e8a8fbceff0d7e1c8c3908235045a2f5c27b905b004247848fb52378b06260491b870324e948de2c18a211bbe260438a84b1143628743b2899f124e32dc406863b1962285471e92370e563cbc3d152379dfe1afc11a822d21b2416c47584f70b2647de8d2807ca2671acc3a590669dfb1a643654ddf8b06260493f870323f648dc89992290686258c491899b23f64a1c8fb8ddf0af210342078b411d96218477e902ea46f1c0c9438cb714361d94406863b101e06ec91b51d79fe2493412b91d6a503173426685c6a46f4a1c50d89fb133e259c493923723ee38f494092af8e562a42940cfcb0d7e08244ac8c2f0e461c9c27e879905a22a2c42b8733152149fe2c189810e2a49d42038ddf901e377c18d8e368483309c1208ae4a4eb098465b8a211422287450d8765133e259c407880d037618ec91b8a15090a2c5c32386d10d360b7c84252378b161f4c198833311d616e491b86132361377e4078e371bbe49761e98c270e5638ea899c58b0b9e19446aa87d3092a49fa4c0c583196e1d044c0925d0d7e08d411690d909fe44cc48685930fa5497653d8a230e8232dc507831b07a61afc507920b84120d124c0ccb713021d0435f82350b0608b486c84f700fa13fc37d83271962482c3a0822d080e203c3b1872317ae4784621520b9422286c4758a13142a))) (q (q (ReplayFast.packedGroup 6 0x28c45208a210d26117c5708c190b3e1f347c381e903d6268440585450ee20e9c0da886a9cd308bc18882a70c76179461f82cf05320a5496485931cd2184427e80151c37069c70d92cd9656286a70dce1b25972cac5094e1ba5961a4c8d589b916ee1fb439b845f1e16386c7fc8b4aa5972cac5084e69865a39a2964cb2b11d509f631d83a901261c2413e872b0e8e336c0b692c7257a2992963c72b0fda1fbc30983c520254af65368a3119b2290284cc16d20b6404c7e7c19b0d1909f61d48fcf012618ec18b827d2132281290ec4f720e9426653292b90506426482d807d191205b490e88f2a1334ae414d909917a2184c644860b24ee23cc0b992bc84fb18ec13e52c5834201f284cc7d10e461c9c3b18607101e10041e15049866e412484c8014a57313fc6b78f9f09a142b619490ad00f93f3e18b863b01261c241418fcf2572416c03e85b9191205b490e88fea57328ec5168a6d08be0a6c1888a9d2572322447f8335049a49b295cc29b153a184c2cf87c925713f3e18b82830c76024c384869304fa3f3c82d807d0b7232247f5816d0aee162c5bb91ab243a241c45e8939129225347938f6113722d0492a521d854631f490e87229f9f1a4c31d82610f36179414d8311153a3f3c64492bb04460cd46fd820725871d8c11f89a0a57b3e7c00b4fcf85362a7430992bd1f9d4b062fd8d569f9f0a9c130894b1316270c5188a41141a2b8422f8fcf0422167c1e287cd1ba627246fb8bcf109e2f6495fc04b0a22130295ed2b917a227fa95ccc3f1f9f0b3c2fc820904462b84484427d862e09f4141c5711f9d09f695c827d050641ca959c3e906224aca95dc035117622f449c8c4712914ae61949071256601f482d816d0b7232241e082a30082010c58952b3853608bc16752b19e522002594c175066e412459483c30cce0a8400a4d7b866a35ea54dc31f15354a5619b9048a52339b492cc40920a9489e3b7848b0d95468e27f922695df0134138467b865241c4788456f815202ac218409387521c4c049867b13e2297c62d8aef0ade468a577ca6d147635cc50d881108020cbc78883c520e21fbc3f88a071f4a085c57786ac8cf7316c33d51ed802a394a8ddc5350d95401e7888d3d23753ffe79488048cf7024c1d487130cf628e453289ef0f3615cc8d1897b136635cc4068a190ede1dc405288110802102c1978a8b10c222c44408f11078a41c43f787f1140a187c39d82131352247e1a680ef03b919ee049867b13ee27a44cb895f123e20343b787711f1236644084ea596f236a44084e69819e0d8233dc3a90e2615cc8d180931cd2194433d80a70156269c4d5826f0af23ffc406467b9ae63cd434991ab16ee1e6c33d8a41146a284c7b08e611c7a203440887630802102c545832f10ae05ec66d807d0536401c79c467b8d2646ac5bb88111d4a398433d4e6987521c4c0498e6923d93c461de83bb02da4082734cf111cd147b66b98f350d2646ac5bb8573234647b45208a131ec239844068b7910221d8c200840b15160cbc42b817b19b601f46fd8f39053605d454e8948a3db1a4c8d58b770ae6468c3cd91ed1cc219ec92c51ed8ae6468c3cd8ea59e6a1a4c8d58b7716f220446cc867b9d4a19ec5064d999ec24152049cc5b0125118e06181308127024c1d4871308c627c46cc8a6c85af382c40782d705be09aa8d1c745062e3f3a6ccc63b096221a47c48a3b014a24fc4bf89b71492191c324857908e6215c92a888311920bf42048431101e0774170826f025e04b42d18d99208911ce51d84610c3e11ca231c09308c627dc4f4899712be247c3cd85e5188f26e47b080a51f123fe442e8857169622a4545830b035e10c2434c5730b9e2d5c09191a310d21d1c3d98c4699f7041c09848698b1635542e38499092a048492892b688c70ea4389857301261a4c31d829719f60ce47e78f1108c63cd475288689e6b09143b889a09d4b100490a832920e20eec50583bd053608e4752836090d31a4c8d58b7724b221a452786471482293c79a86491f622a8a79aca4108c23cd4778c5170d5121a65a591ab0c7617942d485cf2062355443589df08f640e43678ef10861118e43484629e230c9c05580a91e2210c2434cf611372398434991ab16ee17947fc8b4b24aa386c81c8868a0430a6c03e48699cc21a4c8d58b7709620294218842d10ae2f641e688c923da374c3e78869017a002424686cf04c61aac3f585a09f9f1d1427b862b0a5d3c4605580a90802101c219899f078a0eec50583bd053605d482d85b91179118e7b089b91cc22ddc34984b10bca118c5a589a723563c4451a86491516215c062c3e1018a1fc2788cb4b134e46ac31d85e50b52173c43581a7207210b46aa83c5079a2d5c24c8495142604840208f110826282a231c9a70d2646ac40581bb13421b2c2a08aad10d623042d4848908c53d8639b8fcf1ea5118e4d38e6116ee3c8423183e1160a3d84131928e99f71a4c8d58b770f3639a467d8a0d0cf6290267dc6932356408467d51ab807a00ec36750218bca39847fc8b4b0d2641844dc8b770c7612c470d9255207206e481091ab1401408634990611cc22ddc10b80950d5a215c5ec885908b223248f68dd3204221128d5cb770d26173c8d586cf08f635528d5ce6d0862099c818813513993fe6349906113722ddc40581bb1342) (ReplayFast.packedGroup 6 0x19da3dac32905060a841e090ad0c0a05b46c547138d261f3c190832320c218845ec8bc90e2624a441f47af9ba62fc441f43b198b60ec2389c4590b2e1f3c1918321107d0ec604988690e2631ec1d887b30f6a0b3455443b18b72322448682a3076235bc39181730f5e1ec41e18dfb83861a3263dca7b078a31ea434cdfb0e270ea40498a6714f6288c7d187390e6e0f345378693131e253c4e385e5148602945ec885910f6223c43487131466098422f8ae12326456c10d5193800e0c840f5924a90d32f245218693131e253c2f2886914a238741ac8af506460c84274883f08b2122421f4dfb812637ec64485b9121a0a8c19a8a0b078207240b68cdb1add37ee53d86131656288c317905b19b637ec14d92b90efa1dfc2fc916f121a05cc7f4c335078137ee14d92b91bf617e44864fcf8c5a3fa25a4c7b51f9e2d227fcc2ef0779304e3048c130c19362e66d877f1b15166e2cd87ce9f9303bc2d34ea590a24b52049cc5b012539961e3842a956b061c55a4e1b8e721aac594c2b50fdd2b061988ac08ee735cc4fd467b815a029c4d58485097d0d2e1288d8681b711fc21f409381b60ea4049870904c21e6c33d877316520d2c5158a651472286450283d306362f3c4ec8c212062291a1a5c7730d260d2c4a5898b1462290495e8a21141a2b8415b8e1a86973a945bc8fc912de269c4978a1313fe0c6c1e98f6117a20b3c4088e651b5222740c581810696084472b4fc98d262de422f8ae100523d845e68f0b2356204439c915b1ff227ea752c92b12d6268c5088a2513fa3d8416780951d491dce4db893f145a297c51d8a6d140e3c9c04a880d10220b8c6238bd911f61dcc667c5430a7242c2623cfc90f9201b2594c709188e28ac5328a39101a20443b184011af630845238b2911e613fc4ae8d750e421ca40b682a125524b1a623c70904c21e6c3498ccf1296262c4e18a3114824af4506845f15c2086410892bf0a2e1cf447888f71ba6311a667c6930e1209843cd85e51ec226e45bc8811199e2ddc8d591a5134e27fc79383dd17a2102c72a808f030e464a8d2cb770d26117c5708bcd1e160adc6cc515b812a08445ec8dd30f9e420e19f85a2999f28944fe89a312d624ac7938d988cf7036c33d8ccf242a2042667c67b01b60ea47d58ccf250620427d5cd731431333e667867b01b6024c3848283210601f40bd8b79101a20443b88fab1ae6284a7d5c69308be2b840148f61179a3c2c8d587391b523eaa841c2a716f2203440887711ae63eaa7fccda90c420f5c3f84fab9426249c4b3899f1b31333e33d80db01261c246b98a108cf7036c40884010cf60a0e3a2831705052fb62d3859f01e22fb2554d09919b525363a392b2859f1ce41ea87ee84fb0b7c2a081bb10d5036e06d8cdb0e8e1ed43d980930e1218ec0fad05b0d0e1a340f18191199e178a06dc27d075207d450c8a6501261c245158a5f12f626cc06d83170c76098451c82cf140a0c6c1e98bd1179e184c4ec828300fa078c3dc85d3148e191c92e880b21050b3e0fa827d01b618ec04983a904460c5c141905b00fa0b3c4a688f2859f1c24112832b1ade077c0b387b90c16162c55441f581b60c5c13e80930e1209843cd81f51296262c5368a31148228843498ae1257a0adc16783391c370c6c10892bf0f9e374c28b88f10e790b3e95e8a41146229b43498ae1056e270c4a5879b0bca0a0c967807d0a2e05ec6e841f584fa036c049870904c207d411183170c760a0c82d807d129a05ec31d85e51c363eac6b781670c1615dc2c582cf06361f3c92e869325050b3e50389fd13fe266c4918963059e28027d5c79b24cd386e2f28a1313f6249c4b3899f143623ac7938f61137235bc5ec8ff9034e2d2c43041f581b609f40fa80929adf35bc14ac295002d311e92b885c8447007c8ad41f586720c5c31d870904c20a0c82d807d0b72088c0fa894d8b2646920fac63b20b616e418b828300fa1c240fa894d188e1ebc3d886870d1a078c2f14c479ade0cac112870924a2077c3dc8aa98bc603fc616494d929223fc01a8909117a22ec4a682cf88be1a4c7b089b90c8e1ab47a982b724a907d60bd905b0b72162c65592770c1643240a684071f460f347c48a850e6e0e8c1d0876305ba07d41489251114622f445d885c852b1dfc928422382f618ec2f28a111426249c4b3899f1436117c3498f6113721ab47a982b71ff221745a5889124aa086c50a81e70b16469447540db84fa18ec1d480db14ca286411185b915522a148ec88f28447184c9084171a4d637ea06dc27d0c76386c06d8a210b722aa454291d91271036e70d827d0126311c18880770c76088c2c9860b24ee3eac0b880db076e0a541fc82cf04ea09fc1bd42238c7616e4188879b0bca09841fc822324cf4aec47f422384460a641674c478c7616e43cd85e51552311c14c832b1bf649b43b1823f101e26849414aa98b26182c93b8171002a2aa49334c4784c223fc4a48035117a22ec6234e1b854e09f4049870904c21e6c3098e1b25a64afe4a5898b14da28c45208a0d0d26117c570859f042215fc2be88451ba6272447a884f0b4e1cf407792bea5ab012c26052d38c264a62968c4ff12b939a695b922b01f630b270dc5e501260984384827d054e0ce4967822f062230fc73482cf052a35bc70d8018a59f252c4c589c314da)) (q (ReplayFast.packedGroup 6 0x266c25889ff0d261aac7a987a50f462dd423082af153714d476b434b862e2cfc14180130752024c386834b140e276c3168a9b1492083c51d8b2f0af2442450d831b1b361a9462b434b8752024c386870f04c2004c141831717ce2a6c1078693235620148838d050eca2db47718a85142a472c4a09227069534166828a0895370ea4049870d17ce2cfc18b858b2346083c32885cf2492182c6ef8a9b0d11355614d85f88c6318c488387fe9aa305d404d4c7b8c621ff259fcd5118f60f1414180130bca35543958ab1167e35ba6aac3a901261c342ee8d5118f60f145f3870f00a20a0c00985e5062e083c8838d6f1aaa0fdc0f1819f070e052a6b7c9b712fe281c51d928314360c6c1a380f1150a20445a58b449aab0b141648b6d047e0e1c1424d5198f62f9c14180130752024c3868a6914121a4c14b85dd1a0a1fdc54a8ab103c62874714868a9a0b083c8838be1143931ee5f3828300260ea4049870d0e1e31ec87f81e3100a1cac6828b3f140e4a0c50d83c706360d1c0708e0703492cfe1d480930e1a177438780510eca1e8c2ae8b3e9a0b078c03b80790bba01440b690130ca6195c1c38d04967f1a4c3b28297167d34160a48f55065e104c7884c7b8fd217944dd898314d2282434990ff02f6201439586ab1ea6086463d8a1d080e0f1c5428d7316962d1451e4c7b83c601dc0bd8943137617940b69013034a19440708a4b147a11844348c0e97cf18b40094be1880e0f1c18d8e3a952f08245f342838752024c387870d002618b414180791ffe1cac5f08be70412089456f92832256204431d85b90c1605ac54b4be787ea48fa5f0c62d00f23ffc1fa8077065205b480390ad20260bbc15186530cae436a141c62d152a0c5c14188048e2717741c680ff03c63542141c62d219a3ca43fb820f8ada480a0b8d0cf2199004e049817114ea0ea45338a7b0e5a48040b8828314a229ec1d48a6714de024c53a8b4304121a4c14b872d131e253c4e3870d09621c3c130883b1f46288c5218e1d20c22bd400989e1014a1c4c61585af021604245f081f3041e42a25f0cbd910ae218446b8769155b158c3d147138962179431d8713054e2f840ea8aaa8e272f6442b88e510a21934027916680270e342ee80510e2618ec61585af020e11ec00981488e2717741c6871320e50a0e1d4817114ce29ec0498a750e5a48041d480930e1a19440b88a6714de1a4c14b8a7b14ea1cb4387883b1f460a0c5114aa9867e1ab2434c0690b8b238c31344738b22164c891434b901e1f3c16f81f1210909f662a8a6082e3024c1d4870d096205c431d865104fa29a452f8a6d08e60d2a13ec27d14c22994523876510d109f63498677076246ac9138b770d26203440887650ee226ec5398e1b1b3105c604983a902e209f45348a5f14da2a4c503427d82e2024c41d83a90e1a09f45308a65140a1d944348a4717a2173c30985c484fb05c4049883b07521c3433b827d09aa075455483b10d26489c8d58b770af21f3c5f38a73138628343b28b751e4a0c7c407880d091221042048aac97cf1a4c8d58b771e3e3d844dc8e1b1376282482a917a95530ea4049870d04fa20ec63d4a9b8996355213ec6930c26416c153827d076215e460c802b08c2116460791ab0d262aa43e789c3141a0c7454d427d8b521a4c2f291ab155229cc4e1876516ea2db4407827d10192aa678f84f38fe20f745044171812620ec1d4870d096205c45348a5f14da28ec63786130c3e31ec1a5c72d147624fc4bf89b7149215e45a08f890fde3cbc3d187ab0eda108c92a881082e3024c41d83a90e1a13cc0b88a6114ca28643b28b2b10d2184c63d8a4682e3024c33b869310760ea4386870f02e20ec42bc83810f9e0c645f384d51ade2aa46b7867717ce0d2c682807c9adf06640cd835c9a0b01dc11781e520ce2d4c00e859324910d2e2ee805103c60784343807d0ace08bc1ad82c506960a125f3c61320b6303c1178be682e3024c41d83a90e1a05c463dc5cf0b8b162c34384cb0b8505c604983a90e1e13cc1c0870d0b16173c62d86930c26416c0b8822f024e171262dcd0524551716846835b0b8a30fc23d8bf196ea29ca0b8d05b0c260ea4049870d1076173c389870f052e1ed41c6822f0b16468c9158e6906b6419c61f81708f6b273c59589de89e7024c41d83a90e1a1c3c3da8a6114ca1d9443484f3148d21a651c8579168207cc406880f08123aaa279c58b0b9e13cc3899071247d1ed634983a901261c3c386883b052e19dc14183b10f6a21a483883eb155315b427b8eda90d3322419485b92536089415191bd23660d823dac3290c2618ac82d8c0f20e208bc94444f3845e089482d84f319124a6a389c62b0ada1a1a33bca3d1e3e29021d8ca4b1e3e293a141c58b23460a0c64484d50c163fac93b929b037e0fa41178f9d23be282a141c3290c5e18ac82d9071045e0a6c2fc91bc8127024c53782830e1228cc33b83b08507024c1d4828313f2299c77f8a0f106e36347e78a2285070a0c04983b10e1228cc53786778ca2294431d8e1d17a90a0e0498283144629ec1d483b114ce0f343f887ef0e7219445288a2314de263c4a789c70bca290c70e871285070ea404983b114de29ec329865722de19445288a670d26290c141867720e21ed233bca6720c227e44c7894f138e283c8e18bd10b3a) (ReplayFast.packedGroup 6 0x310c2ef85930b22456c62e51a59b3627328d1d18506321f3a8c2c35b04122b828adcf8521d707ec0214ef59dea27aa86ec5d11de3162c5ab85c30ce63bc2867c09f00f218ac2778c1298f71d7463d4ef18c124374308420f81e2083a729c89b0555377e50e8c1d13c9357659388050d7e0b241fb4633846648821dbc41d104d05de04f801d09f205dc30840d781ae18cc00983b70e1e1d24316893c956739bc30589078592065403e470d9cba2f7c86b43b781ae0edc65b87491eb61afc5598223041208cc1138e6f07ee0654305859311d62f7c48343b781ae18cc009870d105618b426a8fb50f221e4c1db860d10931c6449e41a9817606a2169c17d035310ac21682d303522122555c1231ea924c62898ef08d6728143498a06873b0f1c50442979106077206bc2970d66004c31980d70e2a0e743c989311e3a358465b86bf17ae2a749318593155608b449c493180261acc3c982970c66035c38a839d196e24c46ae85910b26025c6b086bf045a2aaa6b0cf190e3218bc6b04aab8b22164c04b87d10f261afc5eb822b03f61c9c82d84f70c0e01f40ef8aab10320fe40d2813b020535763e984ab0e9a37ac15e8a9d232924c676490d7002a394c1208e5d18861f4400c8015002e008486b8f5506fe0f3438ec4011b611ace009863301ae1c541ce86d7219e004c14b863301ae1c541ce8cb7104e100470390eb16c61cac359862f0b7224c462187d10b2634a4306871d040e3e8c47549319f462874266c9e523d627ea1cec79109fa43f482d84cc83eb1e446ae40d7852e1c0c3198cb700263d6c82d85b9073a12a406b81f514da28c45278485219e1d8c3c986d11e3a08fc25587d10b2624e411382070e361afa255d05b219218220fac013052e32dc7ad870320b616e4319839d03ea164c25587931262025c11386bf1e321c646b0c1670c1924c67648f5521ae09045898e5c8957004c14b8cb71eb61c0c82d85b90c660e7425480d7104e1b5c875817b095507d60098297196e3d6c381905b0b7218cc1ce84a901ae182427b90c90aea01f40bd81f51ac21e4c38c8ec910323d54498837c9ac31c0c41384ab8cf61004703872b1f46249c4b38a1b143a28445098a152396435c60f806d20960b440dc813d21462a8a06bd05b0b72162c2e687d301ae0cc4020439d8b7232dc04f80a10a621e4493b84fd1bbe35842bb87d10b161ca43068c13104e1cac35984ab051e05340bd84011a52156c2ae915b1442283418d83c70739456e7d1892712ce286c50e899f1422284c50a8c1f0f56412c03681b921460c04551512b857a2a7285cc4992171448e1168096a1fb13f44ae50eb9e32381a7adc2311bd50a5e00982971eb6401e40f8b778f222dda7adc0130c660a5c803879110460bdc8c7841f1eb5401e0098297103d2dde41182f716ed39a627e8984852f401c5368a650d26004c52086331cd21c3c14b8a6d0d262884867876310321b2c366847b047e1e4c4b48f1d230a46544ef8377070247ca867c827210b1b5c20e8f1ca00f18cc8038a69207f297c7e78a1aa00f004c73486330e1a1c3c80388190f2620242f2903f210a24ec4d98a611432291c51c92111d9615e4052861f0c2601a42dc88ed1eb6069c8ca8ee1020e42b661590a9924a1932842c7930ec61a4c4d082970d9608fc23d89691eb646541bb8ee1230e09fc02082070e3e0a6482d9204a07f162c8e491a32502048c7ad5007802639a43199006a027070c0e68148a00f209c77f86130b72107c20e8f5a9f9f1cb47d14f5ba1ae3b6c7d14eff8fda1fc41e68fc49db7005400b8f5b11e513362b3809f0ab6471460984cd03221a2276bcfa3143939a600984fd0f2218cc04f8e69130a3aae03c852d182539a627e80130f221c8271dca41149e2a7c50643b7837e06441db4e299cba0f4c86b4e07a16a377e3918bd70d7d18ce31980128f0f0cbc3c3467b936e19ec4d14787882e1e1c8754d99802e00644794d8b8ec633126b7ca25144e27f4682c5791b35307e50d8a151422472c5ea4be7883a20825bbc41f1e39199633281cd03921844940903e953710646bd8098952f08bc91f49698b2225a2471c117008118ce418877b0caa207a16ac76913420b543d243a98e5e2f6405183491ba61a9c2d142838536355454e890c841f03a449a40938e5e2fb2009c2830752299c53786930126263c4e380130e1a083c3958a9502f618cc5078a4306960c7c2bf87ce8c67004c1d480930e1a0a0c1078a950e56299c53786930e1e2a5c355420f8c5a0c5c1078a431ffe283c47189e10c6603bc51183c72411238e53a8a6f0c5a0c5c1078fff141e290c533898f129e271c3f485e50c66288c18d83c717be37e487e920901d20d2c49a872f00d2238c3138c1920622942141c2830752024c3868a9b00252cfe2b684d8953718b452f8a610eca2a1450c8633152a1d44558816d164a404a319c62d062e083c884434b8d260d2a2e2ca950c662ac4400434b95be24d4354428380262a6c1a58283167e2a540bd8a0713b624fc4bf89b70e561fa42f28a3b01de17143e487cb183d171635586a90432171254dc09307521c34009828306961cac54a817b17ce12c4682876516ee2b7c7a98ee30f462dd410c850d153534163f485e51376250c4c18adf1ea6086451e85c588c224d403485c515752f9e5048e371246)))) (q (q (q (ReplayFast.packedGroup 6 0x162c2e885c720a2035c24a84e51efa20bc5379283024223fc4db897f127e39b46b58a0689cb11d42e88dfc88eb13946b7847514be29844bc85db212e20bc900497994be139406b8eef14320f3406b87e7207e25e49128a0488eb139406b8475143646cc50a882f103e1d8c5e58a110bb6286c71491b288eb13947c28f4f09ca035c84b882f08ea49ac3f285df1369425e27280d7207e49ac7d39097103d40fe1c287e09e9f13947a78f859f9e29a27a7c5db1bfb139406b8dfd1ddf20bc3f2847587120e1423a4e29905e1f7a6fec0d70fbd35be2728bbd942628e47e78a3c976f00bc5084acf940e27c44ed802f1459139641c80d71efa37f471480d7070a0e241c584e5143227ec4f289cf005e2eda272cdfd22520e2c1c483851c522b3c52f8a49140e27c44ed802f165e28b422785db09c92b3e6fe8385177a24ec4bd89b3140a2b3c8d28a66977b20e406b87df1bfa0e141e6838912da37f41c485db070a0e2c7148acf1ade27344fe8d0d13c52ede50885db0501050641c8573176e1a1c0a08f4f09be11045de4281907215cc3478687033a416c0f2809f05023ade3a387c69c53284c51c83850712470a6b7c31b1add37f606b88390fc135be1e68afb179e27844ad899319d7101c7364b538cee28e2483c0cf06ba0d7c8e98906936b310c401c3270b2616447c290eb16a50406349845f17963adc35487631369033e0678193020113562ec8c1682ef2f5c39340d781ae05dc26a871d906a18b46fe44d581ae05dc38e88030f3633ac06b81770e2220d43168c0909aa3bbc3fe480381ae05dc401871d8e160e2441a862d21ba1c72401cceb01ae200c3828a1d1693477c530480382ee035c3888833100618b45a487fc99d7035c0bb8c13906a18b460487fd1e521484293924f1d552dde41a81708e3b2b6c2398cea895720d48f5417782ee29b450d8d6f14d2035c5bb8e29140e0f4c255870113e21c747d344ab82ee38a45038b7701ae28ec6b78a5f1f4e20bc40f8c130e1628b4255845f14921e44417881f05ee38bc0e190e70bbe2cbc4ed4e2981ae2ddc41791a2982705dc5368d6f14d2297c3968b7701ae27c4417881f0ec630725bbc17716ee281c6b7817714de286c06b8c1314be32de3808342982705dc5368a1b1ade29a43968c2696ef05dc5368d6f14d2035c901903e82ef035c0bb8b77196e304c4178adb200e20bc40f8fa7083e2b4417b879123b225a485391d11c5200547c7831b179e25228ecc823103e3d0420f91d896ef2ddc06b81770dfe43725bbc0d702ee1c046098d6f23f635bc60980d702ee32dc380922924d248e45bb8241124e267c511896713ca1d947d48c1d0e6a1ccc9484b7793f619969498a0e82ef05dc06b8c131ade19947d3882f0802207c84b870b16ee48445308a1913de3a4c5025211a4223f3c2665211943a477e4f98d8d1411425e3b19211083e107484b8791231e474400a88f2a12f1d8c84b8fcf23bd425e5258bcb145d199606b858b09564a042ea81210246170c24c84951ebe3d5495b87d9083a39da255c58b0cca035a0bbd2671ade425c0bb922b20b505de06b92670e16425c255847902ed425e2dc80d70e16304c6b792491952425c935d26b228e4802935d1b3238e298450486931b35499e6098d6f08eb49a48fd91b324ce11d45335269a50e29d2933cf1f24c70d0c502525d94e61d9453d525594c21d94533524b813e49a2908ca6514622f2c527417781ae48443858d6f20b64374317922b02ee49243e9509794e629945188a7b212e293a924c33106664a6a915c7d10b26164494d824d053249b290cc52d0ec148466b78c130c26482694c91fa9bd708d46f5417792d205dc25651a3a346208a8f3c01723d1304e06b8c130e020e141938cb72266310c35f85930b2208b48f34c938656324a901c701196e0e141938c432266164c2c886bf23ae08b4602c04115d9199677887d71046207c3328f3705ee3012609c0d724061c2c86e8c12a40b117c5195203982635bc388858b01ae175462d87d29827035c6098a65149e480c417881f0ec62f2c8f58a30a40735bc93a8a7aa3d7176c5ae4c1381ae304c8f58d6f14c24806533876523e72a1450c4c1381ae304c8f5cfa7105e468e40f87930f22468a8efca15179628428d1c41f1d923d545764c1381ae477c3858c13228f3c7c5218ca51465304e6b791b301ae477c1c7870b0d2629d451e91c7145e468c2038c130bbe203c3b18fa30e56474c3918e69057e451a609c327071e11cc3e944ab80f201ec27b862b0956304a8efcd6f01ae1c442ed91df105e2d728efc0d71ade3c8c8d9d1b314453c8e926832723ae2bb479181cd2431366600a8d98a3b31e4486b51c9841246f60708c02a36749e450e4d6f9ade46f406b86f90e0e4a7450d4d6f81ae1be45678d6f14ce1a4c51187050e0e20e486e8e1d22b6366c5074d6f9ade290406b86f914ca1a4c3828a210e0e20e486e8a4f0af2456c6cd8a0c9adf035c38290dd0df235bc49d897b136646cc50291a5a47a39b26b7c0d70e0a437438391bd1ade249c4cf8a1513ca284c8e58967142227ec22f8e610b3e38f430f92909adf1a4c3828d6f0e0e470c1e691a512db27ac4b68a00a34b117c34988390e0e15e456d91a51a1a2cbc4f151c393d236344ff51bd81ae1c1486e91b390721c1c8adcb5d070a) (ReplayFast.packedGroup 6 0xa8c8eb90750e4640a427e82f70f31477e165823ca3bb0b341ff4acd859a2b325d5c11d175547662958478a3832d8c1bd51a58082010c1bd51858d264612636d1a518d946e60b68f1898db1d2c27b8c6d23ca4a8a8d2c74b2439468e11991c0928f251c51d4acd8ec248645664c059d1205840218c04a3371d5467c518d865208b4881518780ee08d456c5147872244ba636c74b09ee49cc9518c6d246613b43088175254944f6380838f21d144be194907120e60d7411a80ff00f944a635f83170d7532ee6c38f55065e32ea88bc30913f140a619783769dfb122477e4fab82da0f0a791c6f91d1d31ee63d91069dbb3b744cb4d138b8a18c2682c3010f4918c631887fc95372a6c19b81751fdd305e2f0870b182d134627f84d095371e4c1508a9b09fe1ca25f0c925091d2eb663e832f06f20dfc1c4825e96ef204440684010ec635ea5a9c20f06892ace27f82a3012d0ec61d88a46928f2d4c52148ff8202195431d8947143627ec51188ff175929c61c28a7691ff040447f81010caa284c329863b16ee286c50a8a2123662f843828d04928f29c44a381010caa344c5594e018e023cca6f2c7011621344e08088ff8ca61be447f8d059072176c2b987e72052423a559c3852406310c1d5880294ef176c4b0494794e229dc4a38b7714d9251e52f81010cae194c7178fa30e561cb44a38a6894ef29c45bb8a7694f320d4866494790721dfc4a34a77820218ec53b8d730202195453d8a6714ea451c2ed8b4d1e4529de41c907f22b5251e4a3915a94e3040432a8a0f0c761dca48cc7051a2513961c3918c84fb246431d86570ca6195453b827d1436435c3498a1914460ce45d68a7109c9298e2ed8e0084fb195431d8a630c5a20d43fe8b1914f21a4c6f287490d2609f2531c6550c762acc31d86551a0a35cc5318a51184228ca272d11709ca3eaa88bc4e514cd3416349863b0caa35cc6824f3f8bb637f61c487e69a0b29ec5338cc71bf929c63a08a7094ef246432a863b14ee2ace50d8a799ae629ba53bc9190caa194c32b863b14ee285486b8a2314260ce4559862d106a1ff440082cd07ee066c5f0872b106a288c2ed8a790d2228742ae87650f452ace5598be198422842559cab3175b315450e4ab394424abc5384a798bb63cfa53bc9190caa18ec5318d051ae62942538c8390e0a15cc5d64a6b979e27624a3c30f128d298e6b98a4289cb1be42724a3f802a006451f4909802a006400b8908949b3d047c74a3f802e252250fca1f153d25b61e3896c943f184c58c49f5878e0c6c5e78d8d1395261e16287c293032aec1a549478e0e1efa48cc10114d6035c19c89470c5a29343498a6313021d2470f8e6f0b7224f466f89f51566089c48c49478202293453b810114d61a4c50f8a3f130e26fc4a38a7914e2029434d86991d960f1c18d8bd10c3e37fa53cc10114c6287c06b8741222e2f8453c4d598bba15cc6ac4dff97b237fc41f51178e8220c43bd88250f7a1c84703857323fd29360808a3f143e0c6c1ac8a4ca1bb101473550db81e21682862c73104322b7a817cecb205d200e2c588029b1310746c44031866a00c2853c57b225d426619991868eb70ccc8624759906e1d6c6718758a12f1e2c417881f0caa197c41081d116c61b8c6ca82ef0e5242d429090caa0d3421c88b43a98e620ea25a2c545168933c67df8cf09e5f02b4797504982ea41227e3c0ab1f8d415603b90989f0f00a47c34b1f864e2c7a828c09d24c13e7600c8f9c9b131e5c6c44031854600c276dc0191db5358632b8d60957b01ec55e501786624772806c01f23353fde00b90da98b71f4462d4a9b8f262a6a7c5c31b24a53e168dc85b89beb09746fa4f7d8caa3ed27afc32b227906fe0df90169adb16f46b64e038886380a2c4c2cd0b113d3e05480ab086535be3b4901d0d99304e3b38a8a8203035c0808d6f106a18b46098c090ffa337c54a819503361f7c306868d0bb613f42ba4eef8e921ae4140c2810d7526363a4898d0d753a2e3fb8d4b1e5138a62ea85c7133a170a6b7c10106cf20cc80641018202035c2e887e50b160d9c2e34bf7846648fa4dac58517ed241611690688203035c482810092f320e481f41018202290451080d7141a0c6c1e383ab179e277a272c4e517e1241e2ef89b48203035c0808905870a0c9c81f83ab10061f944838ff68ccb158c3d444738bb62d32080c10112f235bc2398927133e286c5098967144627ec50e8e6d17a23f2c71e84090c3e4152239c97901ae04042398a070cca2822239ce8907560c6c6fe8343071211cc3f287e10fa61a0419885b912923e2c4824dfd8636290c7c589e08757177c1d54979905e035c3ef8fa70bbe476420f881f05ee1e4474490a7231e3e3c8e8831b1f162522080c10101ae20e44bc907f17e135be50a8933135625cc5008ceb14a12fc63a086b90d7647fc74549b587261f9a4bcc83908a923fe3a086b90d7647fc11a822d21b113963a086b90d7647fc118822721b111d61168ad6850347fc0bbd27302ed040623a810109ca162c828847b0ba2299453680d715d205065f88a7a820311d45208a4f14da035c47f8a7b24ea293c5328a6d107205040808a30828320e42ed87e702820a0247fc47514da299406b882f103e1d8c3ef85db179628c2272c58b0ba2171c828882f1ebd11d623a90dd08ea)) (q (ReplayFast.packedGroup 6 0x181427f8acd0bf12e7632b91cf002a365478e91ed00421d8c76d8c1c931302bc26881610cae17f44cc898916ff1e3c150872916fe13fc02249898cae473c00a804285e30bb417886da89a3058405792ad18ce096c8f24161815e13440b048ff94c227744f9802f145d134660284fd0f1a43f48f2905b0c110586057816110721bb43bc8bb310064a348d6858b09a1200e14d87470e4513463ef85db094d0586057816119061342318c4c30d11134694088fe82c318c405788030dea1b9c0b085910b26262401089390ec616442c988ef1fa623ca0b0c0af10061b9c37a863102c24a342688b9d1912355400a858900e92e765ce87630f1e3c7400c91ed1db630740104b9d931213fc4c248038c6202bc5598161251a2e744cc92951006010c3a684ff00321e3c4c24b9d815e2acc268c4d1173a025a636c0791ac5301627e878d15a92eb62a9854f18192ace2c88593008526662fe8b6315a21b6a4b0cff92091010e02180450dbd243600c801724c1241e5218a33141e27e44f0802f14cd200e94a928100ea006400b8045100523fe6bd878f002d200e8bb8eb88cd30e246b245fd8dbe3b2436c45f78f1a2ed223cc5530a9e1b62239c6db0aae1b7a1dcc46f220d04061c88adc815f02bc32a83b90201106620d841919750ee620b8fa6857720e4383890684fb0e247a6416180f618ac7f540af815e19444688100815f1f54057827c82734a6c4ef40af815e176c09c870515d104e623983b9015e176c25583850bee258415d92030ace194c1c283291886058427e85931006479495282a308f20d6c1e0835d03f617f457681390d110aee05785db070a1f944b084ab06520ddc1bc82bb20e20fa4315856d122a42341af81391ec6194c4868f9c88e70ee423980ae8bf33fe42fc833501310ee61dc80af0bb610542098cff133223fc5598f9d0ca610542098f9d065e10040b0923b09fa19a42c991e506d24a9415191df040d2ace05785db19fe0ee420984150dfe0cbc0b08e8915661cac3a6905b180a2eb48b74c058ca613f48dc4bad802e47b4010895118392ace35d92a512b242ea4ccc0af0bb633fc1dc8413082a10046638adb071620d47ce86530cd348ec27e91e515aa48043b1872b101e29bc5338a0f185227e21dcc3b9015e19a4486c09d01420cbc1508161078605d46028c7f013123fe2ed88350c5a20041f891070ada0712334c5db19fe0cbc47f8c7b0bee3e743298567252a04945d6837f02da385412f8d1707fe1a243348c7e91ff176c67f832f15b60e2c41a837706f217dc12f8d17022a26640b691dd23ad17de32b8ab287733eac4868c6d11fe319c197859307723c444cc85f702da3c649174fab815e365e2ed8cfe96ff0cdc5bf490d8c5a24322fbc9591f5617da47fc657250102be3ea80af04f911e683883ad0b12148430642bb86522d1c1dd816d02ea2d7c94b40af857602bc3bf82bb082611e2256c2a119e911e615d80a1095a02bc47f82a10e461d1466d847902da469c6cb50558cfe1f7a6cbcd7b12d2026215dd2a9015e20e48ad80af11fe4aa495d82bb10722b6c559877d256d0aee05788ff25524aec6cb8839065e2b6c55992b70ad641543e18313058a01dc15d92bca0ab15ac41c9054a57b07941e08f630bfa319a82ad05519b54aee31d86530cae45444848a3f184238ba6cbc0af107240fc05788ff2552365c41c8ab3256e15ac3be87c4a57329045328a31141a27dc01789dea56f3e3c8f68d99121228fc0178e5c9b2f02bc41c8d96a5670c4c15d82c507754aa6057907f907241fa8d6d05b23592fc600f8dbe91ff02bc37c88391a0640fc5f840af8faa02bc13ec27d11fd4a9e50c8a1b1446287478f8a20a5430ca47fc529d85363c643934d138bbe3dec38887de959f2b3c52f40af815e31ee41a8d12921b20d463d8800815f02bc32b8653065e319c74481610c062432944d2890d72148403e43b18762292294dc9db13ba3c7c4ec51b98b72322495291b90c194a3682d8fea93330cbc1e1829d04022eb44cc9028815f0cbc31880af02c248ec2c9929b05464a34200920309fa1ca43b1880f14de29445198bcb14cd4a362c9929b18fa282c0b68607254a47744aa8385049a200c38883aaa4770cbc0b08c7f253605d494a861109fa480a602c7d1248637bc1c58e12877316448f283b8815f02bc317905b1e324b046ab829b247631fc27e84ff0e464a5404c8798815f32242dc80af180a05b43038f192549301605785b919122acc318860d09fa243257fd039085924363e8928d0802320c2098aff180a00d449c88bd121a39b472e528d98fa0ee60208dee815f16e464492770c163fac63f87d307721d3405752898d7a0b2c35c528189a205cc94a8c7d012d134604e809f09a149e61c98d68956705cc04e832f082a2eb41e18f39252a046482d8ab3254118c641a862d181218c41f891070a4e2b2c3468687254e177c0f2526d94ea1cb45335093940e283c5069093140949ae17a8728a4cf24ec4bd89b31545498602280410b99470608e838b238236ea929c4212519493e1878251051549265368a6524671a4c57044d58e0e13527fccff9078148ae3e387bd05d60c4a90ec30f05152e461c88b90a433222c10e521195da2d8c5964cff871233fa681c3891a052a9655285cc9e9b0cbc2098f4ca407104c20a8f9ca403) (ReplayFast.packedGroup 6 0x2f3c526870d1b6210ac10491ed05f60e1c14644cd8c5a3df442491d4850f171486f880683eb20c44158c231aa20a1c50e81f514e50a1e6118287099a07d60fa8fa2899b308c6a88655106220ac14384cd01ae1adc4fd8a9103eb1cac0fa44cd8142354432a8791207610046028d5b1b4e43f4395905b258e3e8c26642879aa213f44158831163e0a1c778868119550a1e6a88655106220ac58f80d714420a1c18d8bfe850f20ac4188d510caa40ec58f8a6d149e035c5108a4108020a1c5ffca0d0d6f2ffc6a886550f2240ec7c2920709fa027c62181f521fa493c2c986b720b634a25ffc82b0caa35448678791106239a2143c98b078e2f3c1a283471d2639947fe89df041203a44fb82fb107a0e1c146828700a208fc5ff8a30963f35443c880a10caa2c7c6024d5189fa1e4432a8ad523ca4a3430892d11aa1308e41588310caa2a6c94080d7076e3f646118a4b143a29cc51e89bb130629a48c783cd104e1d8c84c90a90f961b3480e90baa1530f344a1898313761fbc1ac872b0d261a6434d8a611656448c30f8a09068a0adc95e50998032479a611cc231fb319541db92810b1642a4091890c984719541db882b15364a0406b85e50cca308c7ec909902a61f2c3e6906986360c8483451939eaa361c8eb5069a45e0f347d18ecb1f820294395872d20d245445009123148d41a67a78d6f166e2bd442c885d17b2225c4518861080a41a20a9d099245e0f3432a83b7101217945958fa31d9602947a786130e561cb42dc9261034e054c4998a47205e21ec44d912314020d1c1a280e92326057472b41539d9615e459b8152a4c33b2c9178015002e454445d857902a7054c81750998caa0edc51f89a7125e17945958fa31d96145c395872d1caa28e41e8912313fd3f6632a83b72502035c51d8e2f149215e47ec831b1f46281c395872d2246297a7ecc1a7136e24fc1e687cf1f463b2c7e080a50e561cb442b885914be220c4479123140e4a947ec81ef043a077413092849847179432a882b153619941db928101ae29b45278a411e3a1b5c61187cb24c1308e36b8763083e20ac52085791316270c32a86cd0d9642ec11f847b08060c041229099184639944fb8939141a0e0456052618ec63bf48569260a1771b5c3b1841f034e15e432a88090bca2bd436686cb0f4e08fc23d8c2b1846041c85d52618ec6262c4a589c30d261a6c5328d61224628341e38345257a0c1c15b87a4a247310c2c8859322461aea856cfb325a61e8a332c3b72502284c4938967133e288450a91cb1436435c94a81a70dae1d8c0f98fb1215a1f2c7e08af5162e215c59d88d70cc942b677e81f31f62435c0d3899f12ce249c4048fc10f9e2f6434d88e5107e42b408480b9194e498294ac99f124e202420088270ec61e4c86b81a703e63f040528bd910ae22ac47288d70822023418092c10cc94a06688841d25292a6e32a8a9b250142a632a8b57158e173c34085b90951054e472889b10f61f3c34c869b107e395c0608e4502a642a2969c5150a2e3062967c6eb1e6542e630f88569de3195485c8ef085ff0bfc43052c7813e310c1938e8923ca08b45d68d28a4c3435c4fd9261139d338609e8ce10f454b0661092c120953f063998fc0a58306e432652bf9e5e32e295ec3c71bf237fa58fc655104e100436b8a211b4e27dc7498db1141a0f141938c430b2647945d6822d163e34a290fc6551efa0bdc4114eaba43e34da668c797103d19ae3358cd08f131e245f34c059a224a5420f84fd1ab63aac60252bb8dea3042954d223252d47de22384a68eaf1d5c3e051c58dca1b62486c01512192d4e5a9859ea05f3b2c8fb902e9a5334a48e252a594362f7c50352959a221e2c20f8d94984716e46118968a503105c81d92811975498620f8fa6a49f310c35e822d23c9413e51e904f1592107c51f523b84660e341ad51e99dc62cdc3d287a31f662cea8c7c41f23a2463c8f44fa7864e3e9a6d3c2551b4d3e9e08c8fa6a45f00f401c904512e5480e104920181c240221dbc793076d15be2b78b3b10ae0f2421551df8792215a8eec6e70bf9475e72e8b1323d946e66c39036a35b00e465f496d92da28028d3cd8d13d11b8637b86e0a32b28bc5e68a608f6f1edc1728722a2ef09341bf50f984aa43e28adc41d04ae0cc41bf5145870e01449274edd9dba266a87acb0514c943b620e9190a17746541bf50499ffe3ca48764feb8e1e3eae02984da96e328c45278b7114c93e9e1c183789f3b297c5158b17148d2a9623d84b515493c467888a0c9ec72c9c03e880505921aea358ca73183a27da18bc6b1062d3c467358a209db7094c6d34eb9888e1b62709c255062935fe6c68a0c9ac7384c1bf4d55802a006401f41a983d606a263dc78f1fb530163c68e68978b129c2fe4b9d95ae36fc11b807b08e12dfe12a83891e3633ba566c479088e17f24c4d14512e918163c787288c070e444b845f98f163652268cbc5002d05860b080af09a21bb42aa85f9178a262400b45f9815e058426886ed0aaa1de45d9865713322dfc87a45558aaa156436c44d198f613440b080af0bf21f442c8858b0c062b343028017053a0f0c4cc82f70de6129c6bf4acd8bf213440b080af23c22acc37a86e7173917e663f85f8931305cc302c1d118f917e605789890dce1bd42688161173a01d43c782a10e52))) (q (q (ReplayFast.packedGroup 6 0x22f445d803511d620ac0108e5d0e1a287c13283cf0416113c3e7859f0d32185495e40218bf247b47aa8019002e361c00a8759064e00841bf83090802375c2154a1f802e006400a881312721c341048dd49027005c00c80151292035c56e89b08bf3005c00c80151292204c8b780d7136215ec50f82610032005c00a80351eaa361c65d88eb23262c4c13283c70f9e1c341a38ffd0bf203a45314143902645bc06b89b10af6287c1308019002e005401f8f55197623ac8c98265078e2f3c2d08f8f01c20e1c8898142943f204c8b780d71362006400b8015143e2d4678e894915bb185c65d92c8943f204c8b78a1f22a210048934a1f84c2464c409916f002e006400a8a1f12722b74475882b0f0f1e1c7404add902645bc00c8017002a09942008f551b0e0f1c1be8387235d287e409916f01ae26c42c0840104c2006400b8015006a3d546c38a1f11d60f347d1837d1626464c1c3870d04ca3e3c15b87cf1e2617e4531c83d1c5d287e4098cbb22dd204e00c8017002a3d546c388ef1025254646e851717b2188c15b8de2925b160431f8d8f190216ba409c019002e005401a88bb117a204c78e8e6d04c2464a409cf550032005c6c38015102623be200840717d623aa409c017002a00644098021008a361c64b86e3161e38ba409c019002e005449688130ec623ba496c40723a9204e41b8019040a2024409874323ae20dc3168013100e1efc1e2904c91df006400b8015150a4752409c017003200540228d87102520b62b9870909bd204e378892c8f0f2ac481d46c78536338a102c20522de005c00a80190f0e00847aa8d8712a2165654288eb065e3422102c81322a2006400b801501ae20bc4d886c70bbe176c4a485951f1e20b419c851f12722f0c1028017003200544a48909102645444778f6711e523be38087491de23bba102d2b715ee1d243e982050e4d20b67aa92111cb91b1e4178019002e005436391f111dd1b1e409915101ae26c42c0882f002e005400c8787004222f445d8f551b0e17e47178cbb15da23ac72e831b1b1a36645318adb12123e3c0248c390f9e0f1c34c86c7105a3c4c6e381bd82ae07642028641021606f2416c4850c7a3b32409c5d1002e006400a80451eaa172c32d8019002a005c6a1916f0f0e00844a880451eaa172c31d8def0802204a25dc6f909751e1e41c8017003200544a48787234a0e247aa8d8715da397456e8f8f01de20b48a88b51002e006400a894923da3d546c38aed1cba24246b88d990df22e72416c017003200544a48787234a0e2456e8f8f1eaa361c5768e5d008a00fc50f90d7105a4ada50fc017003200544a48a9f015e26c400b8019002a2524309861720b120b62ed8f428f0f3d546c38aed1cba2b747c78019002e0054416878711d6388c49c8ccd143e454256ec38b15ba469600c8017002a469419792529e871c147a151df8ae613628eec63f18a9475e5e18720a1c301dc14d90e0a1571d3485551d5a00a23aa842c81f1042197c84251618c76196c9234b4f8b9e2d3a4b2c5230a521a32488c96512220a12874c32721d1045e08d811709a20102861c5c1039e17f270bce171c62046c8b0475b8f9a0d1a021c90f0946095437584731b4e1d6c021833119da430c55551c98d0e1a3c8c7c19d03c92ff61c48d68888716240d186bf0a52110c5fe807c9aab26bc06b89c6902b15ec80187ed0b3e0ae40c4851517b2212c0348871118a23e48c7881501e60cf46aa87ce902b002405e8814a31f15ec2cf851508be1cea89cc0090176429c421853d8a7a139a75cc3cb23bd3456865872095673ae423c8d1493131644559825b1b5d03364ba80cd131144ae00f8dae9c3b387406b8cfca2471de43df4cfd99fa2cc451a50fda002168c86fca3108be299267ecb3119f925e63768978a1af47143c191dca1ab19742e885c6a19f196c34350bb94f649744064f4b9e723d2c1de50a9943a28645ba8a1aa0d3497c03e47ad8e5e1eb281ec83515b540ee400875119c5401e7958ae0820b04740824fd9846a01f2579c25515e5120e23f848315193e1621b848c84c72b7c3d289c5055e098c9324f7d8cb244e2778c8351d031ffc3fe83ef19c5356e3e78f25069a0c7c41f83db17b135567c1873a9aa31bd43f04d378dea2dfa694d1c90b453476215842d05fa40f2642cda324d531c642688cd0af230ac2d78cbf0012123a611ca431c3a168a602c07d164e33e25ffc0d700252cc62bd857914892c7e1d88a50958f0894126828895370c7c6384a998dd21ae2526c54d0ab21a3a51fc0bd03122a62172c31305ca0ba41dd49358af62972424c83521a91ade31a8f288cd70e4c7f2466587123f940574655926a168a2e2c6e708e6444228fc617153d080e10187d108e61b6c3c787191d02005a266c7910f1612a2143cf190d7e08d411690d90a3e01f20fad12b04450726521920514cd035e32a81f5166207d406b86551e8219ac40f877b2131054e3a38d1d0f7d035e0fa8655190e054c06b4171846a1aea0a9c6550b1634dc755890d039a072414340d782e22a6c2668655190e035c2f28f410cd6199451f8e2f22a2054c2bc87cb20d1133632a9006850f2d5c56386110b9e19ca0b8c655190a487c41184cd213219547be862d02e2487c3c585b91046100414380d7099a435c51f8015002e39746aa8265078e) (ReplayFast.packedGroup 6 0x5dc4ac8f559c06154c3914daf85461ae478e8e0320e903de09a8137017203da5f8c4730dbe36bc8f78bf08da7007c00d90eb0da61aea3bec77d0efe004a6adce210692028c1a6831f07b63d5a614c2170d2630a43568e210692145422c87cd1ab53d460bb86be875303bc3988f510b462e2c3e683a89ea303bc05186a715360d340c68f568383070c0e0837e9e971bdc1c485db0fc93d0e3b391bb0f45115e420845710ad0f0619483c09e3b1c8c2a987269abf1e346af4ef18b1a162c290c7230e5214842804ecf86520e141ad835d16be033c1e04ecd8fa63ade2c7858d012d378e1ee8de29d67104c7eb4eab813e02842104015861232e4395801492431c2c490433b83e21a4c30a861904c621647ab88970d5a499419d8eaa84c7431439882629d5707c46b782469d1b28bc5188a2b1e3e28b219fc33f0b493a0619a90a49c1319bc0094c898b72322404b4d1f815e3fb452e41bf80f231b470483bc822b0eac2ef8839065e02bc408880d16ee10043b1837706f2045404b87d319ea112c176872104be1cac6b4827904ea261403c81bf252e0f143f790bb14d906fe68f814b18da06fc1de4d1f9a3e3d2a1fec32724360d744ba822907f939761c28905046638bc1939079170a04942dd8c429c5f0c9c1c29079013a073412f89549baf1af435d852b20cd37262bd90010b3e01b407680e5201d2c6e2c88b1a9b4b0a8c7f4440d8ee210344074d99a1961c926cac6991b91361e418909e9aeb196c06b89d70c26185c4ef882b1f6a3aac40080130a9a454c3464d43894634262e18659199b172486185c28597338c8664239859608e2664c5550bf932ee3e88f50992f02843c69026991b3efc49d4c818f1a2fae3c7801281334604371809916c5026e2c98591012d02660e88cc8812f025c04d80990025146e3bc80790e8a1f0428d8d749787185c5214bb18c261fb25cdc7450ae21ef21d4c18d07512d4612a86f116012cd62ef8aea9627290c30b8a5c961b1e143c1801295bb3b9c2e64a6b8c7e296a531c49b1aed28fe2878cb8943f27544f58a27146a00bc52349f5870636ea416c5dd00a220b24a4d18f0d0d25160f08688800f084400380a3068a06246d24939883a107c87c8012921b035c17790b50e521d2c8654909901a0b8c40848f3966a004a477ce81164e18dc1f8880085830b043f148df98722c3425e48bd8e921ff435c88bb8a522e6a409c79f08651f762e88c8a8f63107c00945f9900218dc69f459586720f1c1a2852d13ea4ad226dcecf13d90b0641a8b190e8618dc67187ff057e2abc3bf877d002617e42ca84db0eb20b0450788350f0e27ec58c862d140627fc3a186350c6e1ffc67182c5057e2abc3bc8a070efa1dfc75b87dd0df21c143838a0513fa1ec44b687fb8c7e30823d8c013213632340e0803f0ff517e6316857719fa174432e90d509b607046464595906a1d0c58c86370ffe338c16282bf155e1e1c3e7831b07160e2450989cf13ca136c75b86f90e0a2edc50c452d94d628e226dc8350f624152160c8351632338c3a187ff057e484a022c38506b900d641a8034807f16342e34035807e058401a403f87da20044328329003634fc03b81a1128900d61f687ff100214b4432832917620b0403e92a9034207f44a24021865216343e940199b5e112436f40159b063acc6f44013804245bc00b8019002a011400991b91c5d008600c8017002a3d546c380210ec61652010c0131b2a38ba009c019002e00547aa8d87004245bc4778019002a005c010916f161e20444078b4b09b6204c8a880130d8a0d644a440138d8600841028015002e00648b78b0f1022203c5a584db1026454482988df00261dc445e80350c922a2c84c803f117617e44848573211e25242ee8359208a3e3c34d8699021221022fcc02122de17e48f6880f0ee22d2c00c8017002a00d445e8811161e136c40991510c92216c4438861117623ac4a48fb1191e07745ec83030861204e010916f0ee218ec00c8015002e17e48f68045117a00d47aa85cb121a173c2e985770b1624247c787cf1362012436286452219136e010916f0032005400b85f923da203c3b888110c762d2c5878045117a00d47aa88130d92136c8a885cb121a173c2e9858b12123e3c4d8864511d5136e00b8019002a252410285f923da00848b7880f10261b243e687cb0ee21d8c5879099169620443618045117a00fc45d803520a6192482288df1516216c0618013115a21e46e3810f11d624242b984db0f8a113c41b8c19087e3c7430f84e891d7012488648138032005400b8949040a1f2c2fc91ed004245bc3678019002a005c4078771161e42645a588110d86011445e803f117600d440991511f62414c24284890c92237c48482651516004c2b98e5d09b61d642278f1d183207fc85c48138f9617e48f6802122de1b3c3e683190032005400b88110c762c3c84c8045117a22ec01a8f551b0e172c486837f0b9e174c2c5842112123e3c80289b108fe01248a08f1d2002400c8b481ed00da28fa386cb790ede150436842658f960c7418f88451b8e218c3b886cc8043035c4d88019002e00548378019002e005406b89b116a2006400b8015004223cc349870d1cba09943e7470d9fee20ac49e86b70ffd082e3a48e8c804332ec00b8019002a204c49c85f923da252406b89b10af6)) (q (ReplayFast.packedGroup 6 0x320a5d1c14b174602bc52b4ba387fa266650e86039656170630b8a3c87fb29cc41a8da08297170450486030722177c7f280572076298456d883514e628bc04c8a4b147a471c22f8c190b46185c0708a57029605840f183fc8b831704530866b8dce0eaa2e0ca3d0672425c53a85c108be28bc81e8a731fda295c0b08f4b250d170604c8a4b0af22b6c2cf85c1106a29ca2e0c339212e29d430b8a570bbe0584335928681330e2c08e80990fa22e8c75b4099871617646e58a810132359c2e040998bb22a042528dcb03a247045688331066602622aac99908e615541b9914e8b8346042e08cec999b1bcc5b3c49d18163adc5b34bb184123c52526c6f50712293211dc28b051244ac188823a96cf33345b34a4d9e2a2f1c161823a9397176c02a494987123f921fbc19f05920d5c1fb49118836004a347c7df04161c42082c19d1d6e1f4408283931755041602b819d071606742ec858f020916fe50990d7139d06760ce86590cba004c6b6858f0b1a37bc292c2f7159d070e2c5858f1d6e2b3c8b58c7d21e2282a0cecef11d6e067412d85250b7e070c6af8c828b7f1bb475b825b0ba21f4467683770b7e048c3ec8c0d212a1536526854d1291070e3768eb704b617443e88eab03861f641bd85bf0246303417b8012838742540e190e68a4b06740df8eb704b61744778858b162a1f7460584730db616fc3b18ced133245e417b81c30802149440789068a4b47ec7c7872b0e962ec466e41bf8fa234da0cec5d11de2015475b87d1033a20e441a81bf071209345fe8911040e251c1048525249228c2292d093128e378c09cc13913c106fe2c58ef10a4a1a3c4ee89db13c2272c3b283090f4a1cac0df468f8b163bc42928e9714e6283451889f70d1e084c1b7468f8b163bc42bb85251d2e296c5208a31141a03bc4fb80491c6a168430a8a6d14f629cc3b289c312962f644078ef114f6270c4c584010812102c6cf8ef10b16163c2c68eb70fa212a42e581230d1e490a0dfc58b0b1e163475b87d1037d3a5e2c58eb70b1e16343e88e97147a290c51d8f3d13d13a5e2c58eb703ce3a5c2c7858d0fa22f4430b91a914ae29744f68f3d8eca307439581bf854641d43918f1d0ce614043cc82f7037e172a74bc99b12c6248c5038a09140627fc4fe8a0f13c6185c1848dc90f731cd47b8468f80260dac2929017053a3cf20f2d1e313f506762e8858d0fc60e248198e970b96048c0ce9095016617443f183890fbe163481985cb02463a5c0ce90950df2004c2c58eb70fa2079403b823d1b022b3a0f2c1e50f721a3c2b88638a12b439c84a81e4833b1744778858b0fa20674343868b0ad638548a98801077a14968fd92092452185c49b8977135e280c52e8ceb142d06762e887df1de2162c3e8819d03ca1a3c2b585250e2219fc31c419d8c2618dc0ce819703461a3c1de856b241140ce2548549013e4722778c82f19953a5e2e5836b0fc5392e336909c959f3adc88a8ef095931e443c9801292db47442528c0c8cff19fc29487dd050e1f6464988339d6e310a33fc7010fb90d9e070863285830bbc73e91f70c0902ce41980b316c24014160867f0e0e3a5c88940b3a00a25b4160916f06ce19fc3768833146e28ec51a8e4b0166290a3c4ceed13950b06160867f10661e24567903315921ec2567c2c110661e247f4496d8cfe1c143838e9712d90b0633f87070e0a0b0474b900512db1d648a842c18eb219fc38287071d2e20cc4b68ddb058228144ec9005230643e2160c83312da376c33f86ed0e0e0b0450389f1005e276a160c96d10661a4c160496d86ce19fc38286ed0e0e3a5c4198acf12da283c53389f914de072461d4acf94a627b4501802f15b6275a4b6d0050cfe1bb48b787050e0e3a5c419896d0c7e2b6c5ea8acea3070c6c2ca516f86ce20cc67e87c905831744160516994ce288c6c689f892db291c4b68a14a2a328ac4fe8a111b1a279a889ca392386284a50fca1f140143e64fd8a1321af28645db89e48cff1d0c33f50d5880e285a06fc0df012d336650d8a1119b2284a08fca230636283a020c11f008124d649a8a429c83292431f8a548f8f3904529467f90661ff43ff81a30fbe18d403e82c50cfe1f1a45dc8bb0ff93a5e37c8833117933362ea86f3093a3a5c2ac8ccc9d833ae47608840a12b439c03c819d2129430e37d919a9e6f1a6c3e781f10d9d337666e84210d12027c2ba484998860edc75b9244859b1d8c55742cb906a212416582cd0bf1332e79b8f411996004a294c8350417082c2944f7f80aa0b1e1c78233259e0a341638f7ea17735ec75b50b98bb20e4438086e7064e047463289f5226641e410090131e3a2d8a7bfc2331efd11d600f8474a14b21546b5509f85860c4a84dceb718cd426618987c0a11f0cac196809695131bec70f48658e922a246ea43f590ca0fcc1fa8b2720dd21964158af681ff03fc432506f99c624f2432c38306b90a1e4328749219a2bdc00781a3050d41663a492cea0ab03f404b504f898646da7f4c65f1fd140ee1c885df1d3d409e37c903e9c971e6c725878900261984827500f905e174452191dd14693f667ec835a95973adc5d245298e922bdc3fe81a300fa0b242218e4e84171d3c3fe8acb0a52082a7fbc01f089643627f4c66100250cde19b8096839f073c0094fd7870e460a7c7c6b90d76) (ReplayFast.packedGroup 6 0x236c5ea85af22b611ec2828cb913ee1c0c87684d706660452282c5630a0a143c2f748e58e92005c52d87411e32078c0bd872b024e293c2c08a7314da270c4c5894b0d3e290457891dd14f623946158c21248e16bc08385dd09122a1c4fb86b119721da47d9856311e6235c0db81ab12d12a1e0288a8692d3215c183843091e730ac2c08a8b197e230472885a30b42185423248e595e216044e1898b129618ec32091e90ec61da46878cc51516100451083210b663cdc65f800902b202e476086150b410c8624486c50f9e0c8419188409093005c3a487410e5603f42fe884911ca23cc19649618bb62ff2479cd0317fa23cc51e8a3b201e28da479c69d1522280a472c5fd105e340a424c5fd0ba22ff2410ca030686285a347c80d1ae647f22fec74909161d0439585fd14da497435846778d3a27fa330c40b167519366338a168bfb17dc3a0872b0bfa28f451d8f7313d118c601f89dc8bfb1cac3a080170bee1a7452b89ed1ee629522fbc48b01fa1d2453d92af141d171600b8a5d0e921cac53d85938d3a290a2c8cb9d088a36fa2c4c85518c513b65ea8a28898b059463e448b905e122c261cf41083e23ca07ec32701f9081e1168206891720bc1eac823104208163c98fe881fb03f43e9913d0e9a1d2c1c2913320ce2414717907901b2397404b91470896081420e8c851091081615282050f221ca207ec3270e92005c78c874b0e821cac1c2913320ce0e147b680fd065b29cc53d8a4f14da477452d40fd870a1f942ef8e5d01fa2c0c1ae431794ae27b44eb836f14510ac68d48a3a84b33154536424b94f6497440740d19d1203420cbcc7b0b2d064612a8c7b062903466318096802f034406b80170e921d040cb85e51e3205ec39581910076096412582b1149e24cc52889ab149228543b2880d027a3f047658da9101d092e5098a41148624bc4d3824b14750ac639587410e923c640bd80d7032e005c0688191007609642f28579166e0ac45118a7b1aaa29bc7e08ecb205e215c47288d7065a04f432681b90b66412c18b432d9d36308424583178d922ab2158cb370af200ec5a082b1143629b44db8edf1f823b2c6e68da919cd0ac62bc8b41166e00ec3b28b0f18aa3b8c85687a30f4a06ec16f886110c623545ec88970ac60c142428f37048d09664a182588323034406b80170e921d040cb8f1902f61cac0c88943130609664dd8a7314ea28f45348a1d0fde1fb41ea861f17b2103452585e11b52339c430416b82d6025a0c8c191002e1d245368197249a286a0c8c74901ae065c2f28f1902f61cac0c88a131482290c49789a704971d943d187ed1d9646d20c8c0d70e92065c78c817b0e560644493899f1442288c3b2880d0fde3f043d286d1101e0ac48238f2083231cac3a087490bca035c7d18a7b1316270c92e87a3101a04f4368880f1dbe103c43588611f66121477440d181a21d3482d80d71e321d2c3a487410b16194493b860b032220ec85e4203844e092a0b3c5c70b9a173c254401782ce080c27e8719062e005c2c58c62802f005c12c832c862f080c38c84fd02ce007c068874d20b6035c78c874b0e921d040ef86572192162c88881fb062e2b5c35e86d908e7130c2628688862f1ba42ba84728407059c3a4874101ae03443a6905b032e3c646558203062e1ca46d1832d0ca618340c886e30a9211ce41d868c865b007c888431782ce1e346b0801684070a7c30241a389da005a0b3c74101ae1d3482d81970346025c2c885b909fe473c31d8651190a1e3c101847b1886369c0b3420392d20c5c36e41a38e9a416c2c992771e3205ac3058657002619443078719003a1d040cb81a30dd2129c73e41a382d6416c2c9860b0cae194431d801301ae164c3e985fd1db60cb423d8167a4523a6c91c40d18e9a416c0cb8f190e92059c00e859302d6182c93b86510cae02bc3738c45178a1f4c03880d10cfa0fe40d241678e9a416c0b380970b7213fc8e780af0dce0bc4302416783461d3482d81971e32059c05786e704061f4c30385890f1a44b423941a38e9a416c78c8c630b1602bc37385c50c1a13f438c8ab3192a36b40d185db03f6005c35e81df0c61171632b86530c02162610284eda22a18120d1c01f04b217120cbc1971e3205b43a6905b0cae194c00981a309fe0cdc75941a38346478430741a398fa45ac56a41a1866e1f4a0cbcf1902da065c63e8da50346183427e8c82832f3c640b68b1b066e1d346448197012e16240d0859312c1065e64491e509fa18440cb817500fa13b404b45e18af22d022dbc61f07ba4a4443089a9110225440ee4337866a0cda2cbc5f700250ff62e78f7c82971f243f685970d5104562358096807f177c01f8835007e052c08a8f7b172a1a3a01fc03f105e2e5a01fc14b022a02bc52b8a750b6e414c52583fd1412047463285e10c76372c01f85cb1d6e19cc2548557223d17864088a748b6f0ff45048a75147a052c0578a570af604545178a6908022cb4083811d1496121431f85b687fb052c0578a57147a3fb45394115982e2e8c1fe8cc7022a28241c58661029602bc2f08a568cc331ac20b882f10462084330865f1d91178653083dd029629a43f48a75200619da08ac14b07fa1fa45d18cdd14960e2c2f080af14ae2e540808a750c7e04525eecbdd040d3376197838b0bc204744fa90791efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e45cb491999b2288c50d80af1426285c50a87fb14220e2c48c91b31ac1336666c8d170bb6415a68bc3d519b2286441780731a2e0e144fd4cd99ace33641ea8a2099b328647e28cd89acf28640578a17142602cc51086171422117c7584d61a07a2882294c5291a8720d46814d1794422a4c50e4ce78422130c7924cbf857e1c8a655c9311b25322612a817906fd32162a282d910c10856398821518a1316675b8c65155a09447734c458af617c42f7913902b6022c27342318462338a60bc65d02362d3a5e2c621175703b42d04ba38c3e389c60c4b959ec226e45514b458e620f6410c8f2c965b102c6734b1b8eda49ea40ac81520012b7610087228b370c7c074834889871f243e6859a87ab20ac26183d488af38ac35586a90422115a559cae308c9058e020816301bd2ab62e98dca896712cc2cf4a879bf22d12131c06704c527d63498f428507035c14149ad82d21f4a4c4ceb715b925a62c589888f6f0bac3db490d86622eaa103c32b040d03fe19380fe91cb16346a147b39d6e38a2337c32f1d65198619389f486671e2c3904179a31605a61988178812f05a404b416382c6025a0b7c16f012d0486090809681f303e404b40fb81f6025a0bac175012d034e069809682f30ccc04b40d981b2025a05bc0b7012d007600e81788037006c0bc412580360492071c0e31885163e53989f706de28c2299c9d313ae400c4ef435f8932175c2e540e39d6e1f44071837b04020de48e8835f1e323c721afc7d101c60de42c7837b1d6e47442c690eb00f20d7c1ad866107fa2b5c238910f0d7e1ecc725435f8fa2038c1bd8eb706f2474420b858f0b1a43ac100825b033e0d7c1fc87e90a65198662c81048a67045478e40e39d6e163c3e880d70246038c20b8c6b040243cc68b40e39d6e047464985770d3e038c4e789fb142603bc2d08a1301ae285c08e8d6d024616ec75b8617144214cc8e8912681c7048c2c7811d1ada16ec2c687d101c6209c3c8924281c73adc0f38401083a47448aa80e313a627341e385331aea1fc44ef40e381c6371406b8a030a6628342a6d1cd200514ce415854d1f69038e2bb89ff1b0e0f1c18d896f125e28ec51e8d9b068e1a64071883f197a36c47fe92188a4b3aac29284208a1b281c51d89db2242489450d45078b961724337866d159d14162ae814383aa1a2208ac74914da0454472801714b629042bd87410b5229cc4e1898b0e56141430a832111e6167c65c87ab0f4628c422789f706021d8c92e87670eca1c0c286865b0a0e14cc0a181a7109a23b4327414382862b3c48685c28a67159c24c84d68a0f15ec30a859f0a0e17ba286c53324b914163a4874114e629b4520811511ca005c78c817b0e56198428287a50a1a1004299c65b1a1d14363a4874114e629b439587ab0aba1e943b1811511ca1d2478c843103aa196c3448cc5144239945068c43064e488c1168eb68a0b1cac3a087491e3205ec00b8a730cc2296c2bd89c31316252c3a58309060e27dc42e8bd9114614143b18767167614cc31d81bb036a143423d85c31d6e089c8928cc51e2114ce3a48763002e296c2bd898b1296196c286847b0d8a170c75b81e70a6615ec0ab87af087617d2286c7490e8229cc6878401061227dc1838301002e296c79b82911b1628840ab850d074514ce6628a208a0b1d243a08a731386262c4a58f1902f61a7c395801714b60c1c42c853316761e8c2ae806911b6234c2bd89690c7606d42b1850503c61a24309859f135a17ca282c7490e8229cc18489f7060e0c0428249698e921d0453989c31316252c78c817b0d3e1cac00b8a5b060e216429987a30aba01a446d88d3061227dc330857b0e96158c32d8a870c261a240ea81e312d2277a543c57b0b3e17bc4d6c45109cd14ce3d188c30af6157c09e85330a6a1b2c34d86990bea119442280bb0b4519865398a5b1386262c4a58a7b24ba092c78786610f4923963a48a410e8229cc00b8a5b1386262c4a58f1902f61cac4728a7b24ba092c78787a30f4a102c1908b3a91cb173c3a4874114e6290400b8a5b1386262c4a58f1902f61cac51888f3135a196c47249ad8ec61e4c3c887a30f4a004c2af81a7167523963a4801714b61d045398a3111e615ec4e1898b12963c640bd874b0e56209c2e989df11ca1ac43d187a50abe2cec0ec896992d2283407789ad1e8925a6119912491cb1d244ef8741080229cc4b481d9086210b418488e492d31d243a08a730ece1da44ef84011386262c4a58f1902f62a2c59d885708563fec1b788e591ca27da479c57b1da123963a484170a1b28841e38a0d04661d7a282c74913be16a44e1898b12963c640bd8ed3035e06e409880e101de18cc50643218af61854286859e822b1d243a08a7314da005c52d8a4f1e32477453d85811386262c4a5817b0e562bc408a85b10b6618ec3208a4123d21d8c3b48cc515160c8451041158e92293c47289df0212042c00b8a5b14da2bc478c874114e605ec3958115080243dc20b8a210b02270c4c5894b148247a43b48a8b0ade0c8403386151e6e38b208ac749149e23944ef81090216041c00b8a5b14da2bc42c0874114e6270c4c5894b0e56477453d81150f461e9477e83011516210434d8b170d9616b442688db0a0904565368af10b02270c4c587630ed2343c842884d0c763fa48b086750cf2) (q (ReplayFast.packedGroup 6 0x2e145e88a0e8b8b171479e85db0de6322c62c85db0de63d62166c3eb059a34022e2c5db0de617147accb85141d17162ed86f3191629ec66385c513c21aec5218f438412378a79ec5db15d53c8639187270aa61402768c8db0ac52d2603984550dfe1bcc0388b490bb64a4c7684a8d8776105420980128ce3028404e86708217042c0848a8c9e2b2304232493992724562778ceb70db21b6c25292aa9dcf102c0ec917a9db711ec6974d299a521ab2769d25d14d93b465348cff13e20c2441a85f90f0e0f14941842a808b03841e280449d931de43914ec588b21ab2760c3e31d8a3caa5e3c6f7178d3ace31e864110c53aa637b8b6a9d4b0bc484587c0808b0c9c0224d2b80f61d746954c5994f62e465338a9314e909e613c85d118b249e402b90b917213a5e53d8a6714de072490b4c5984f22e441c880990e222e864868c58872720d43c3427987563a5c37a83930ba23dec0828dc5023a0d445568ba10ce6196413c801306fa2b447c64e9787563a5c04c87109d2f0eac2e8927900ae041456d87d9023a2e865d085c69af3187442c4c138ed2304a5f3c2f71af1207e40f8be71fd13a263e989751976034c8a19076850f185c595420b850e082a72ec45f090a2f2c25c879d0d51372630b8dc89c5b275c0778a369c5328147e78a089c4f4a1c038880923f63f3c9314e098dea2daa11dc9790712095411d49119222208a6f7c5810c82042c2d848158c2e20526acc051158e15cc2ee8d5909c2110407d927f028d377e06c80d3028d371632e8ea89b671fac2cf4da18d9e0b843654aff88162bfa6cfc66d1c1134ce30e8d3297d32fa43254d8b8af6361e22f8f809aeb1bc412a86dc9adb01246db4a7f870e29fa664ca830b92170c08d8cc895072a0c75b41178946129408b4a7f823a29fc8988d67894605a2037c64900dd035606a81c70035035606a81c7003931e65ec87ad04321aba5fccb790ede3fca5cbcf1b06ed2a0603385170a1e115c6f08ea4949b117c3e486ad179a085c10c82111ba6213c5ec85170a22169c26080ef00950d462e98a8085271dbc58342238c8a102c40841f9852607e20c8c6a51f310406607859f15763d62038c2230202064441a8070844728840c881010de6088c2ed8b85253106465cb8a1d020228440c88099139e17444a489e506a216fe37388bc86a328445cb8a1d1432284c22f8101032217444a4835118f2288441a8b5d0b7d06465098a1123962e5c111810117e6286437383ab139e01545268389032129368e58a131422088c0808b97143a2fcc50c86e7117a27921a8c10106a2425c51143518f9604045268a190dce2fe46b38a1706a228543ee85d111ca28845c291cd15ae482c4fd4d6797f2293450c81011ac31b9c4b443518202293450c87c90c7e20343b183511b5925a64b48d17802e03440fa86ba97f3293450c81010dce088c2ed8c8b170a2ba694c8a20949b2e5c50e8101149a1bcc2ed8c8b170a288454989fa949b284c508845f0f92088c2cf45bf972e27ec2df8ae915b50cc637a8b7f1e960eac198832700aa29325cbcb9715d604025cbc5df1426088c08089cf12f217444fd8a9f142906fe52681bf18c52d5e11f8b0095d327ec50c8a1d106a2a4c5104a79870a0c9c12d8a788447088c5094a7986ee2bb42dcc1cd0249088e08082230b7220be37985db170916e608082230b7217443098a791442185c50b858b0ca2170c251908f195116e608082230c2620bc821838f0dea4aec2ef8675106a015451090630c2e285c04d85b911bf423c3e9482f942204041118979143a279441786e72076273c45ec04911be36cc1b7482f93ca2854080822312f22874493899f12ce286445e8835105e288451186210c3e3f147d482151bbe215c3b68b2d151522f650c89e5044628548e5845f02022e1c4e785d912f228744cf89670b46062c024836f17f237a42b088288bb303942d14223820227ec11186ed0dce1bd43798a1d143216fc5498d60844704041118a150ba21f744728a210c2e285c5ab81010242048c12d9162844717642ef89cf117a088c51088350fc20e2441a820b21f1088e4fd85790202249c4cf89670c2e187c50b80d7144625a4736822316824962111ca910e560a9c11180d08bb3322c51086170c3e285c06b8a23191628844fd8927133e259c2ec87de917b04042ed8c8b1442185c50b80d7144614a450a861f13f6249c4cf896700e2176641c8a1d1cda3f2c7d492588a5312742c586510b8504062ec8a13015e285c08086ff0a52185c5108835117914a62ec81010dfe176c5c28b9680e720e40394101815e285c50985d914362ba450e81010c2e28842948835070a0fd468b410195d228740578a171426176450d8b97070a04041e2900314420fd441a8d1794461f8c8ee85d1142904065cb8327070a2ba450e8a11015e285c2ec8a1b1802468c104822d13ca41e41b789cf0202047451191dd14293366104836e972f17644fd852917a22882574c0af142e284c2ec80b30df2288430b8839162a0eac81f8a15139e2a7c4fd49198df22ba22ecc5d9015e33645118a1b142e284c48c8a110ff628542e88b972366288441a8c8b1eea1f8a48cc5db12322e5e059883914422d742a649198bb6273c8d98a2119fe20d42558fe313f617e407783c50699176648c85d919b2286c81e8a212366) (ReplayFast.packedGroup 6 0x37c226dc09507a61fc4613831b0b3203a43e7815d0366483c5c784db03ed2bee1e9850d0f361fc461385171f962b9c801861d148624bc4b788591d2a32f42c3c3d30fe21874613851715ce0c6c2c38cdc8a1b2b9c1e9831b06720e5c61387f10a2e2bec572834707a20adc425885d10fe21c444888a305b6053405d8d2302ba400c2f58ef912de1f3c0938d17173a28d41308e490d32127c2864d238112101468fc2ab241d0b6e1e9831b07423e2c16d82aa9a2f0f4c78987f107a2309c28b8ae706362bec57282b710ba228c44885810f9e2e740f78e571db217a473d8e4899bb14cc3e74cd9947a1cb451c4cc7a00625ba659c6930e82325651c861714a52e463498a468b0f17ac2c381eb1f1514ce15b915f1739005e2998017051e035c0578b9101ae2d4406e40178a66035c14780dd0e022b9410480170d7514ce14783d3091629748018a4289b702240ae428f86362a442038bd10e56483c5c7828f1966331c34f84db1d9228ec0578693192a28da26dc3d306362f3c80184db1d9202ba26dc3d30fd2136c15d8532998f32cc3cd8bd1080e2e3c0c08a910a2e0c6c7338ae715f63a82659cbd1080e2e3c0c08a910a2e483c18d8e6715ce0f4c1a3802710ba22443188a93197a07ac74a821c8c6328f45e78630992b17ac3e74ae7934e2b9c5e84be19bb21b025cec6a31e0d2b9e30b8d55184e020403f805907a60c6c2038347241e2e3c074859902ba1f3c43f8ae703ed2e1675b8e1896cf0c9c632902d1b752ae623d904494e301d4009498d9e520d8407085a6920f1f445f28eb6905f0ad49328bd91052231c0848be10b651f5e21c84e68f8f1a5c8054093812627223d9c7cd063a3d5c2cf46079096216443f884508723f322dfc11d06fe33b412e85bf002517ee7bb90b706f116fe2e98eb71b8906160c28189026d14962e888350fc61f4c4d6836522e9050600f8f20820720bc01a80dd015e0504292880d128e3b4c3b281028a4b251c057803f14ae29cc30b8b2b00e214943b18ecf07d60e1462e8b5f155d149640680dc828300d44a380dd015e05044c18943137627cc5308a5714e629a473086930c8a190c30b90611e6a21845ec83e10fe1050631d8035128e037405785db0aa6316c0a085250207040c52f4525806a251c06e80af0eca3c7c5298617165601c41c287b319ba29f466189548283176c62d803514da0e143d9814100e233740298c5d14fa2d7c4aa8c830ace126476784d91e3a14ac8384141870a29941cb814108f6170c2e5811d024629f429289548aa72c7c3e38e410c7e077e78f8a5a82073c7c39691a90fd900d637f8a71006a2d9c2df403594e2331c01a86ff0aa602bc0b080171a2e0fe48948a990206026c4ac822b02ee11bc391807d0c0e17ec3c781a503be165a2a9ca71006a03742a9807123f648a41a182871405154e01a8cc714e21bfc633832f10aa154c6df872b10923c64227846b012e03643378597082a0f0c1de871b078a066c6d681d308f618ec48387d71d362802483c7ef14811f5e3f7926f149d1c162b6846f09c11ad665989ea8bef353451a45bf8dfe17f405785538d761ae44ac846f08d63c8201ac6ff006a1c7428fce1f0e92256435c8f550e4d00d637f8035131a00d437f8e1f0e9205dc35c8e0308de11ac0508bd71e4111d604d87d288ab3a9439143919aae2ae20fac4751d99011680180452001037622a80dd14ea07d441c839112322b6c483445581ba29d40fa824190722d720faca4301ba29d40598a7b10720e442e885df14a238744f081f5015e297430b8241141e40fc37c81c90b3d090653a80b30a3e29ea0fac3910bbe174406e8a7510721bb44bc890702522fc412d83650b221f4a06ec391146627e422a8a67041616fc06e85df0fae278445e870481bb1154533839113f2037400f81f504821cac2fb874b0dce11c46de8c1d0ec63252120c1f501ba007c3cd845514ce082c1c8824102c20cd415190750e463c848ff855318da446c691879884831154533839104821b9c140911a848307d422a8a670416290c53d8d1f141d07d606e85bf08aa299c1058391048208b419586bb0fb20d6c35f801f1c9e47fc83a91d281bb115453380dd04821ad40b09129013607d446f46b588aa299c10580dd0b7e0e4449a8b850dce1f643828a6f0f360e44519827914a20c9c2429079020e16ca120c45514ce0e4451989f90bee1b9c81d88bd13c103764fc830908aa299c1c880dd0e5617dc3738b9d1b7e1e942208d0a81bb1154533820b19b2037453d8a0f048244a452e828397862f42120c6b50755037622a8a67041629ec5078ab90d7e0b2415e80dd048201c206ec0770506037266cc9e108aa299c1058a7b141e0f7466c8d8794860584680d00314b9336622a8a67041629ec50780711c46290a62cc88503b916fe1c88adb08aa299c1058a3313c227e42df870593c227e45198a4314f602bc52e861717a2283c1c28cd918b9082e41a820a88ab27e422a8a7b106a0e4c86880711b1a283a2e2c385064e29e474444558e0a0e445198a4302c224d46c38a5c872317145378d0108aa20e441a8c59141e299c53d8a750e0a0ca43968b4304121fbc1e2835b07223b3a382c72d1f4601c222ac45523d6283a22acd0108aa1c1462c839322d1340637f84550b8a176c41a8a7b015e290c52e86170dfe))) (q (q (ReplayFast.packedGroup 6 0xe1c7f8441194ae02cc52c4315a1962612175ca6b149d02ae36c8e6923ee2612053cc5315263252041c6bd08822b5a040cd9f217d01fe30f8d9280bb01640128eb5009d016e02c8025006e2a8a02cc0a7137e0bac02c80af135d016603f808100b6020c02c805d05d6373420889ab014e26fc24589c70c7e02ac2ed89a71842268a055c0a7137e122c4e38315014e26fc05589970e0e137218ac0a7137e122c4e384db138601fc040805b0106016402e82eb1b9a02ac4cb838917fa1f9c9338839062913764dd8411135601fc040805b0106016402e82eb23ba373226dc0a7137e136c165899a89b7269c26e80ef09b5137649084db9326029c81e89be8823029c4df80ab132e0e2420880a7137e01fc040805b0106016402e82eb1b9a02ac4cb848b106a20e42e889c7138626ec6b48f1f24cd10460538d27137d0c5678f89ba85d702ac4cb80a7137e1bd41c4894904aa35442ef85db1072015460a831505d638220e7ceb703f61aea09bc82b11762a62056c09700f9029e05380ad1375029e053899b1e9e0f1c4cf8587200a270a056c0a71336161c4e180ad0821029e05589970702073c05340a9893242342e182251d6d029e4c983270156265c1c080a7015204dc07084db06b90bfe1c08468815b3b8c3b180ab132e029c0568765136e09543718b6b08f61bdc25f89a2839f02ac4cb8ba113561f54041808100fe017402c805b1886073c17f85dd08d2499c26e87090dee26ec6e68bff0fc226bc4e191dd082113760288ac701f6111422484dc88d31c0c87442ff8156265c17f89b321d202ac4cb86eb0cf510461ea89c6839f269c0558997174226ac041808100fe017402c805b0c66499c17f81cf24350bfe4d389a308be3c2a0e7c22f044a17740288713028e01f4083927f0ada11a455c84d8815702ac05485510822270c2f587631e9e10c42c383cd0802266c4cf8d7b039e2b2c4d541cf839e01fc040805b0106016402e82ff1b9a17ac05480ab0862202c053826f0d923a6c4d3466589f6004a2f5c0ab014e073c2a88411138609bc11f880f0bd6264c20084070b0e267c4cd832907060dda2f5c07f0102016c041805900ba0bfc6e681cf0aa210444e185eb1dfa203405580a704de090c707879b12a602a44898921026a02e42d6883f0d96222c47886930e76087c1a087ee8bd7073c2a884111386203c20080ab014e09bc11f89ab134e17ac33289928bd731942f546658156029c137823f0152248409a80ef020e266c193837e8aa324d40e74411913e098419c8e0f1dba08243a98a891c0a3c2a0e7c551138e073c4dd84111386098476e875309b6301a2a8c1cf137610443ac89c28823161c44f41cf938e02ac05688b7138610444cd8665000a08fc4cf8417065e1ea43d5837f0ec61cac3918721198a0a842a881ce88230ce445b89c300fe020402d808300b2017417f8dcd0156029c05480ad1c1e32e41378f4f08621cb412183cd043e1044455888a916f1fa445b889f9336383c1048327014e02a47a783c506c20d6c0708383113d22de03f808100b6017405580a9015a383c10b8cb91e9e10c41e3873f082222dc47c493593760bfc03f808100b6020c02c805d1e0a3732490c0a7015204da44fc13713251f8605580ad1c85199605580a704dd17ae4cd8587815602a41ee84328a531d0476442ff8a5226ec17f80ab014e3b8c5cc826e8a530bfc05580a716ae09ba286c2bf19c50f4641a85f885ff016c02e807f0102020c02c82ff24ce098476e8e0f04120c9c26d83d106c1136e1e28f4e87a7128c37185c322da17221e8c3d101c202b44d38f6b13461bbc65c89ba87a3038439586a71e161bbc4dd872d134e270c68c85a685ff1ba44d186e5137602ac05380ad1c1e1304104844f19e61afa16dc7d31d6e1124253854f12ba325a0d9c80f101a06ec0d982db151626bc76a89aa85b725dc76a89728367191c3218a4482bb1e9467082fe81fb3aec1218b6f0a86123206ec0fd0bb603744908a7b02ba0f7452186651a01057606e80fd0bb62d3450740fd81ba057438082db107206cc5078e0101fa40ec7bf41b382ba037438081b3075627820d9c15d036629ec1ee8a4301de361c7128a2285b7057468180dc8367350c06e4181906a1f820aec0dd06620b6c52885d1030229d40d9815c85b7072452180dd05b620e415d8cd713c22cbc50742db94de28cc52180af126a299c53a81b3194a29ec8688d13141e3bb44f041b3906a3a5a0aec15d0fc5060600880dc82bb0e2406e40c98b9e14a2002c50d019200141e9831b068e2b944fc83cf12fa00a416d8ae7184e3c043f8400584c200141e983d10fe1032661383d30fe2145c57282b700520b6c573831b080e483c5c781eb0302217447b815d0f9e17ac064415d856e4092064cae5184e0adc1e987f10a2e2b9c014885d1146212c43f831b1cae03240ae80890366347a002c31b15ce2b9401483d30fe2309c28b85330f9e0adc42e88a3068e166472a84db0bd6001472b44db95ca309c15b83d30fe2145c0148ae70b0e35e216dcafb0a1a1e6c613872d1f960f4c3f88ae509b6290c74a8b9d03023e2c16d81eb1fea227a5cec029184e1cb41e987f10a2e3f2c573831b10962174299887f1122228c3e7821d05b603245ce44db95ca00a41e98ae7063640bc43d889b05b6136c1a34b9d83d6) (ReplayFast.packedGroup 6 0x171a551cf89014a175a550c84510ad13b62768a549517349451d4a8997222922543ccb514bd2a0e41f85d68aa72f2c529405980b231520aec84d0bad016658f863f0aa6295a01bc03700b20572299c0590a652a0602c8ea0905f00dc02c882e8127016401b80928f67016401b87b28c0f00dc02c8606949b00dc02c8a4c94ff00dc02c8eb294d700dc02c8a80902b00dc02c8814821700dc02c810a94b3016463c49c7806e01647ee410180b200dc08049c3806e016460945b780b200dc2db445780b200dc22b49c180b200dc64249bf80b200dc5ca426380b2098a4ddc0591d710cee01b805906750ea601b805907511eb602c87ac930300dc02c8980800f016400349b780b200dc72349b5806e01646144483806e016424149b380b200dc6ad49af806e01646e4426580b200dc13249ab80b200dc4e0492d80b200dc49649a7806e016463849a3806e01647ab465580b200dc32a495180b225424cfc03700b23472475c03700b223aa4cdc05924c915be01b856e8f4f00dc02c87a6932f016401b8b52932700dc8f4498f80b240ba4c5c0592359261601b89b4930700dc02c8dfe92ff00dc6ce497d80b2374240bc059102d25ee01b8059167525de01b805919d51ebe01b87ae841f016401b820e90d30164434434b80b200dc1a54973806e0164948496f806e3e1a435c059006e21aa4b5c03700b249624b3c059006e44324b1c059006e2fb2480c059006e240240dc03700b2206a4afc059006e39b24adc0371f0502c602c8037016122d602c88b492a7016401b8cc0926b00dc02c8d8e9227016401b8f5c921b00dc7e34829806e0164414490b806e2a82468c0591cfd22ee01b8dd2913f00dc715486380b200dc724486180b200dc543485d80b200dc6d4485b80b23952006c0370019210601b8840908b00dc422483f806e20fa42cc03700b22a2a42bc03700b2218a426c059006e2182425c03700b2213241ec03700b2216a047c03700b2023a40fc05910951fce02c885c80d3016403447e180b221623bdc05910ad175e02c8bd88b8301646e345b9806e20f22aac7c322e20c4a266c5dd1f55123e3bd881e855f2bb44aa8adb0b7109be85d8ba4832f1bdc0cb41c39abe2faa043c0d50b910216466848e8107170452b4081949e303c520403d995e400201dc61718dd00e632c865d002500de0e1897f006e00e44b7803b12be00f44ad922f026622ec070896304aa18cc1c0832716ca25ec091889f12d612748b2403d8076257c4b781c312fe48bc2eb896b113e25ec3758a7e807725bc917896f038625fc01d803704da082401e89631dca22ec4ad8c3913063a1c4c58fed206225da01ec081131e02144b38037007609b410481c312fe25bc01e8c39080e260c40787631c6225ac25e845f12f647143728082810b016401b803b04da082413782af0b5202044c7896f010e021401c890b099a19844ad8133026a03b407090091316109c21488110fde1fc4801851717d113360e1897f007600dc2008413082a004c61c84a513062c3460691991d6e2e0c2e64081807602044af80370fc225cc0e1897f099a25ac2aa86ef1872260a2aac1c3233a25fa266c4cd12c60c9c4b787e112e6244c040895f01ae25dc2bd803b006e09b4104859f0b42113c22f80e112f61afc1fa83610e561fcc4c544cd81021f844b981c312fe0ce424f40818fc225cc4b781c312fe00dc01e865b124225ac04086eb11a102064b781c312fe1f844b9865b124224344b189350946020475b824f099a1b6a040c1c312fe196c490896b010215544ad40818ba602043cb8fda8aab035c4bb857b038625fc07785a308be25ec021841f0aa924d60e1897f0cb624844b580d712ee15ec54185c30ba6256c07785a308be243c4bd4921893a1bdc5418a8e8baf1bdc24e85d7199124363f08973038625fc8cf896f0fc225cc48980d712ee15ec4b5890d0b3d244e06b8977038625fc30986171316196c41591270ffa33445b492b10026149c6fd490d838625fc227845f186625ea468ce3312f522ee01b80391e05227e01b803d1c6512fe37c8b14838712fc4c787e112e6070c66544bf8fc225cc44f88bb097e1f844b9889f0cb22ab225fc4bf0fc225cc44f811d0ba62ab46e2863b0026310427248bb9d6e12fc45bc3871219227e45b84bf92be070c01d8037007a09bc44f8b6f0da20bec4c1897b0ec61d043df87c30df625ac2ae84be916f256c45b8963006e00e409980ef12dd22de01d8037007200f45b7813306ce25ea455c7551a95070e0e1898b105620dc4c7889f13051d4e1c08ba0838700ec01e8b6f12de22ac4b187e112e600ec01e875301ae25dc30b87f1079a1b444b38763198a2b0c5d2866d03851d4e02c88ab12c625ec19387e112e625bc3a987e9007600dc485898f1076227c05291ab0f921d046548b5512ee257c30b90030d3a09b45bd83c51d4208241b08515189122ae455898f01ae25dc4b78fed1056262a455c89f130620dc3f0897313160f74002896711a2331c4bb489f807600f494f47538cf600ec01e88390ea5003e119800f0d81212641c88491e461ef42b58e030e411f8601c803d208a25ba3a9d29f130519ee24580dc8bd71bbc5dd82e916450b06755842105ee0b022c3c32704aa45641c08f1a8aa30a8c14d816f02ca13d403e44dd813e2a3226dc37f06f2)) (q (ReplayFast.packedGroup 6 0x65406a42c784661bd458882c70d7a134c146441181d203c454143ff8cde004a1fcc4f722590fde858879d17990f463e88bcb090a1d8c5b78723047e2f7217dce371da90b0e1c3927f06f50a2e3f988a88513126c2b484de84d30a24161828a84cf0f440fcca5d081607fc49b80a5165a022c0fc861f103e21c43bd88c9207210b41e68a170fe60f1421882fb101e1d8c40881b90c76257c50187eb148a098413383f713ae459c098804904d216741fc8a290d5e1f3c2b98e3114a6295437d8cb30f810fde19485d3023a19841c18c650b9645e41ad902d045a1372133c5770b322ab409889d683f3102c0ff8937014a29144af8811207210b41e68a1707ee175c44d863b0862203c04487ed07fe15dc3e487cd11762ab44eb916704d2099c0fc43ff926e207c438806911f21dec46487f30ec61e6c2d083f918961cea1fcca450f9602f442f80f3001607c40f69141145212343678e3114a90fde30f87ed0a2a167c1f5c57718cd0f460528a5d148a24dc137864b10d623b447382fd184a102444488cb14aa07fc407843100d21d8c0ee861f1c621fb451485111d3109be52e89371ae620444068909142e1d8c1ab8a03080209ba1abc0a517a216dc54842e5965a02942bc8b4117a2257c54884090b6d0b163848d5883031bbc3c085eb0f8905062458129828203743ea89370302104452d90d50252257c5014129946e060452b897914aa01cc51482c50252294c193838523090606162814100e203740c089ed21aa0f4452d83cd1b610b161e28141030204a41ab83f905ca0b144aa82c912290d5e0a080dd21aa06044f687d51b621042172c1411d560f140c0812907f2474c1938385058a2d7c1fb82c912ea245400f8aed0a022f9c172883916ba174415742e582521d8439242c581ba050486a818113da06846d88a5683430e1441c8979170e31720a0c1810252294c1c98a5b0342280c1728a9314ae20e4548872b02821054209877d002615ac4c3855482830e4c52d812914a6068450181811526295c548872b10720cbc1728c6d058a0fac1ab807d05363ce4557814101aa1dfc80d43578726296c0c089ed0252294c0d08a031526295c41c8a910e560b9416283eb14aa1cdc39c80731452085c49b817b17a248cc42d42c5865e0b1495983ff032a19ba172c357107206040d08a030726296c1ee8a910e560b94200841508261df4009856b209a1f0a172c32f1072282c1dd83bd05360a8417283eb04be0dfc0e3877d1666004a1f5c6ed22450d5e0d08a03072612ea0d0c38502520604194839314b627b452984dd07d606844ba8d6b0546215455785d10ec61f8c41c8fd314ad0686094818109ba0fac1e2839306ae19ac83b8cbb034119ae0948a5314b62e1c41c8c4f14ad1376194835d06b62d7c1e084dd019e064c00d801d01f508ee3b5885883bf32440d0418184761bd40ef8389030108ee3ea81df082204a452a866b0916322c2ed85d101ba08ec514466b94aa19ac0ef883523e119ae3858a290faa077c20881290916174406e823b948a1d942a941df94b604a4529823b14ae1cb43358a55146e19ec50181df2086176c51480551762314233dc23b0977295c0948a531526296a11dc66b14aa1bd409482bb097617442ed8055047512ee25d866b8916037452d812914a63c7c52b8707107219ac52285d11bf919ae24580dd14b604a45298f1f14ae20e4383866b1e7e28a2335ca370916037452d812914a63c7c52b82bb13ae20e43838c111ece280a25dc94914a9077e15d8a57091603742ef812914a62e1c821883503be295218bcc9315950a36146882100a904a633d8129062e20e452b4317862e12ec3b2866a862f082c18b89ed0612296c3d48c1d1d4614444bb466b8cd629524bbc20b14b624dc4078b2112d628da3ecc77b121512ee4eb831713da04a440484bb12c228a4024883914ae29543b2880f08022a14038836f1872082411f90290fb231cc60e4961907200d225dc129101220e452b86e7062e27b44eb8035117a28a21c7cb1b10990c5e4b08317140608cc4bb805509760a361198701071e0a2414682e71b0a30024bbc317140620862ef8de4862f0c5c2ef9278862f258451487010416296c094893700aa38b441c838914ae3db45228cfd194e25dc18c807104fa384c52a8765090a16cc5d7880e841720d4094cd030252082c52d41299a06122c06e8c29006a04a46ed85d116ba067463388208253340c614848b006a31241c28129170e3174104831698e303640d04c49891630a452280dd14ae24dc5018a911f961ccc51b8fa912e530a624580dd1a0624dc37c903f14062c544bb8071146e280c5488bd1014a145c3cd869f126e2a0425d82a71d0208da613c65b104d305607288288d6f433435b8d3e9827215c44b8246822707840898144980f27042eb4bff8b1e277a5f6c169024241e25f5c4131ced2e465c884e697d33fa44134bd9844a48825ddc38d22f92e7620b8d63157d2e662b78858972b1e343944b91915a21625c7c25b00312b668438a8086db1d8c6d340df82d20db406f475780ee1d5c1618ad8970711ec8e247b1883a1ec25b4c84d1dd12d5e5d48b0d16a740ac00947738ee6283a59dcdb113dd22ae1198381115641ca591d0711ff12bee0c6885a95cf299c4d08a6e95cb1da46824ac38492225c42b4ab991c6) (ReplayFast.packedGroup 6 0x3cd49138c9d0bde12245c84045860e1ee201fc03f014e01146588140814f052406680a71496291c0a9872d0d3a0502053c03f070a0c9c0a48103037e10041bc8107055e029c0a042af891609067b480dc837f122c06e815320a605020a9c149007e040c053c0af02c219a402b83850916054c2e285df014d054e19382c108ea096c4aa40ab8dea431c1fc80aa829300fc0a4903b02a5052601f8149070a324c193847483432ebc7b44153815e05260228140824b0bd41768cf4808b011401f40cd807e20e48138125007e20e45c38cd712f205242e881a1064e0e140fd8aed055e03320a4c241007d049601f883916c20274050803f10722e1c66b8327070a484409280cc820b111c39440d18e46422c3e140a783c204640a4403f814e00fc27940a7807e050430b857b01a2040c5028bf313f900fe01f88390206041201fc0d1091603743f48153007e0584713403f81a2040c0a0803f145e00ec515403f8282054c01f80d10206029c30b857b17e62812053c0a711fd054e081803f00aa034424580dd0fd219a40df81412536424c2bd80ef21f900fe06881030fd2122c06e85df15b620e401f827902a619a44a481411d1a0ec430b91dd150d054e56d8839007e034424580dd0fd212ac7134105815e05843768aeb0ba21de45808bb302a6368c8088ad281a303440a0848b01ba149437386f9020a14b417d8a008a5b0344279410581a205047f681030a4a1be408286e70916037471b8a850a59149606881410c2e040c292810518ce4a62296cc6700e114961d580d1028214b47f686171a0620e4292848b01ba28048ee8a0716562dfc19780708a5b03440a086170af6040c24580dd09e627f44f18a01139a01245968e351656303c072815b8c7e2d0426a85f110fa056a279cfed0281034606881038916176c081891919fe00d2081c073091613cc03880dd0206365c1a141038fd2122c2ed810309e638a403845259496282401f8a9f13b913ce24587e900e6176c08181610282185c27984ab82c2050430b8c5282072d3408143658bb6122c5a690e502050cc601580270b490cb66698e4b1b3e2442163c979058d0bae6c48d9e85970bac165882685d71e543cb917f0f62004c676915d1d6e41046b385cc85971ec44b684a51d6e46642e6420b8f161f4c688896d1d6d034606880ae817702ec0be815a82530bb412f40d182c23582064cedf138d02ce02c80c905d604a424580dd00e2101c165820b065a28042db8835016618b40578c0920ca337c54a819503360344779809b0ca6195c30081a281a3183c27f80d0865b20d42e887e3071220d42e887e3207a06743ee80b30e2237143e9852506ca070a105d03d0596122c38e820b0cfe0374038840720a62802094c2eb00b20324094848b00e202cc7778cb701b904a6175805901920cb403883c7063640f4296848b01ba01c405984ab0b2a04a419883428253122c06e8407207a02bc0948b3120a6289c77689d48b2b12ac24580dd016628d41a18331091603740578a3b23ba04a2255c8350ba21f8c81e831b071216521c9c78913cd0cb61758071078e0c6c02c80b30c610bae1c98058819301642ed84ab19161c2c41a848b01ba0e4c5a4405980b201cc02c82eb0baa33fc1758059199a01642458103141a0cb4532881d14e627dc52082eb019204a42bd894b14da3c9487a8315a18a3a9c22c841113690bae175848b14f6016419681610cd2040c71342eb891629ec1758a4f091604a453d8059065a35cc76a881114421d8c76984011e960cbc5bb86f30206342c8158497062a2ed4636864b82de0ef22b4c4590d2a1aa215dc4610c2a306202cc48b14820cb45328a7b129628c486f864b025215a402c83270cf627dc15d8a7304f2293c1758fa9042a306430a86190ef61356111890910b10aee02c856910722e1a02cc6bd0576135435e848b0c960cb453d8a730662016453644d58d7a15a426a82788d7b28341968a65103a1af45188a410ad20e2c19685df10721f9c37692488d7b0cb45328a3113ee290486f894b14e63a9c3568d1b042a1a5c2088d708cf715a4245864b025228c45208a7b1a6e29b415d87fb04f2293a15dc2bb0ad32904245864b025215ec19690df13be15a47a28a0c8cd709348814569864e19ac4bc8d370ad20cb4245864b02520e14520857b21be300c07085a28cd70e14520848b0c9604a42bd832d21be299453686931a51192e1968a650cd227dc32581611afe01c2334c331015d192e057832d066232c405783270c9629e423a464b8916015c1c28327015e05842ef847504b60ddc80982c08aab15540ee45fd9096236a2f5c95b0d59155641e8886897f158c03488da865b0cb43738555097e05844b444bf897e293c24590f70bd629cc2aa8a31065a1b9c2458a7b0802485433483ab13ee22f44ef45eb865a2cd44bc88390aaa12fc3738d0317e236f422792708b6f414c094432d897e122c0578a7b05d6122c53d84bf015e203419687630df221222c7c779216512fe25f8a730aaa28c413c85d113be163c3738bfd117a27da2c7c5d117fa155413c89df0b6e0e1462e82090b1d16de2aa8a4104f2277c24580af025215ec50680ef1bb2155413c85fd0d7e15a61048bfe8193032405745558dfe122c53b85db071225843ef41fb83f6097a269c4171af50cae1958be48977)))) (q (q (ReplayFast.packedGroup 6 0x97452a876f04de28da417c65b14ba18ec40890d50b7a2e923fdc75914051f9e3f387fb140606a4410d005142d1fee3ac87e78cb6297431d87fb14ae196c52e80390fc618ec19787e706fe0a8429f47e784ba315452a47e38fc610743f347fb9ae6285a3f3ca5d0c7631023f1c4010c763fa44088a5c840b1f741028a5c8fbf280c0d48a168fbb1d8c59247d58b0a1f3a3b0d0211e41156617b81d10ab2004a2a8cbf910d502b6150829b0aa2004c27884fb015915a6024848511d61dc4756880e82a724dc0a9820d0ec215a441747c58e6e1dea3e1c47b0d9e2952392c45f0e5a1c9435747bd9dbe21344c7479780de2132351c69317f226fa33fc03915590cb652e8831065913a619789ed146e38b4074838721de35945228a550eca16e4366922709d114fe1dd83c307e20352274c1e9182506a61cb81a921aa297400283d514b506a61e3842d06360d1c0c18ffd17be0e7c0d48e6a890f018c0ee44778f521e9415b85110ef5071649b82b7103e21c43bd88d70bae2f24353869f0d46295c4cd88bb04c2167c3b085a30f9e184c05e81530cfe20fc52281271f2a10d40298a290b9e15cc7cb8a5509d211ec24391df08ee01e40e2883104cd13a621f8b730a7e13a20a9ca570fde0adc49b881f10e21dec46b85d717921cac2bc87b90f2e1a8c2d187cf03da02f44cd883f0cfe24a452a87791f2a28a437785730f7a20c40a98a5c8f730adc5404797926e1fbc15b86a715011e2634d88448f03187c3c08bd114051e0630f8b2b142e0ca43f6851518ea167a3bfc61f183214547b747618d4e36ca392c72d029624dc03687ef08be3dac5e682b50b3e495c1a08697004a266a38ec71d004a31ba38ec72d148a3e8c50b871d166201fc49b89ed1ce2175c3f783dd14061c2c52e8b1b165a1784426471d8c423eb47ea4711989a3382385c32901ae202420b83811e9a0ddc67783791fd208fc37c8107104e412c3b18a29134211a435e470781ae20240028fa31f9e280c39586bd04661afc3198c43089e03842bb85a3146d1bfe1e680250fe11be653780d714a91af652980d714cd19fe2d1925701e519ee5a08ba302b919a619a91028c633adc2e645df97a229022eac1790fa516de58690b286e70dcc78d45b58dd2127475b8123024211ac566844c8b5f023c45c45998d262dbc6d08c128b2b08fc8a0452d93da035c4fc45258a2a2a02158c2b10c36185c497877a856324dc51b861f0ef5088601289ed146e188430f89370fd21cac3f587350e5a0884292877b14a60ac444a84f30a5a280c11986bf089e08cc1c0863301c2168c3e48cfd0d9a2e8411f91f48a5b0d14795831d1ade091c3664525844228dc31089370c3e1cd43bd88510e5a294c395802513da1bac7998a03121e14946f1834d08f628a4025859d0979149649b8af316d629143c582e514b9088651b8621126e187c39a87e1111e1cb401282210a66087418e8ca70b321f3a279c79f138606b621581ad086512d651b8de3146e03bc2d08621126e187c7e587e1111e168c25a800b08b2009410e44b581de1684310861f1f96175c1ee83471e2607b441f43f98a521de475242fb83fe0c0c1ef84090aaa10ca10fc96b0bae1dec40789c111062e7a012c309004a12ac121821f0856428c21883c50fd60f741e6877b183a32e444188d70ec614e42b183f9207207640d581af16260bec25a89ff14260c9c1c18cc5055a105c1bb82ed1fd112d630b8c2b142e2914225c65b1989087e184824309560094309821f1d4631a460e85d70ef615743f5888311ae10cc0ea81ad03ba13cc406844b1626185c25a85350abe3a6c5148a450cb6173c34444b5896a2132279c8d7121614dc25ac2df1be6158a225c3090486087c60e87eb086606b425580251d461dec44181dd03aa175c63487e9101a2c4c2258cfd146a16bc2d88535025a213416f8c388897157420086130cb61a2468885cf056228942af80491d5a2132121c3e1251d087e171840109560c24012844b011606dc0d6840b037610cc58987eb07be0f7465c92bf0bae1f84449888f043e012425a82fb0b6a090c30b8a030cc22912121c9ff0cc228d210fc763061230e41388db7048633a410f8ca5184e28d2255c733147d0096012802904e1112e1718401089611d44268e3f0bad11d651b87e90a8a1d9c3b5854305622c4c74d8d110cb62912225c7e90c2e0ec465c87350bae1dec42689c3223215142a182b11626344432d8cfd0b5e28d21fcc30903ba0ec41708df2852f1dec14b43b18f3a14e43f7884d07be175a1c8c1dd08650bee4e9861713ad0bd601180b2855f1e4c6cf4153965a178460c884d12d61fac484880f138210aa0a4d1071cde08c470f4083916e3ada039d0871ff62b7a00bc01700e1008e01f80af14762f44011803f029227a424580dd146e0ce403986f90dfe020c91480570eca30740a9832f0e56177c13c838b0fa63a046ef844508960e42039c03f146e122c06e83ab02a628f458a8073037f28d405a8a2482a700fc24580dd06721e6c01a9229065e47743e9819d1469052601f8a3720fe020c681900f17f9008e245803f147602bc3f48947029220e424580dd0046176c2e88a25146a33f42fb8bd4829300fc2458a39015e28dc5e8861b0c3a037451d892f13d23cd473081038bae03361118f0f1099029e31f86931226) (q (ReplayFast.packedGroup 6 0x21647d684230ef6064e7d987aa8303054c4158a5d21aa102c2048a3700ba291420083ed167a0604402872b036629548ac89ed183a1d8c6bd874921fe08e40c9900883671cac51b805d148a2cc43b287110f4621344c98fb311aa05ec2b18b270aa506063098ce3181e038455e415382a6296c0d9818119c60fbc1f987de830310041028181104629720c0c1b30302054c52d8a3700ba29142008b31126e102420590d5220a0fb48838a531406140c5a281c503ff3e940fc86790b3a303c55d87b3132d07e692b80f10d4e26ca0e2ca3700ba29145a28b31126e1c44796884d10ae084410b84e90ce906ce0a985f914b506060a98a5b00ba100410283c50846060467181b3104a1ffc3b18d408367100452e90d5065e34f20c0c3c502a6200452d4153946e01745228401040a24dc0a983c507c20f7c1e683dd0846285c50181810442187c0d9876308ea20944b58a5c83671e9402e4181865228dc2008c19181e03845058b47077602b43f6844f00ba24dc395872d0e66294c3bd87e111861ae435f872124b608243b189ed04d61ea413882df121612dc55941538fe2017411087ee80bb295c02e848f14b9020e0418aac80bb295c02e8a5302a629543a082ed146e24dc052818116aa280c5e88a910c3e2a0454882b307ba3b0461281ad17f20d5a0c0c2ed14ae0174529815314aa27b40c0832f184a28dc0528937038a100420581f90ec61df44068ebb03fe16a42bc8ba30bc23bf42fd81b305f62304420856908ca17620ffca4510d6048c55b870c83f30cbc52b805d14a6054c3a087230e4235ec25680ad04be0ef41bf810703f2291409081230cc907e61768a5700ba294c0a98a55146e24dc17290451856280c88090c320e107161768a5700ba294c0a98a55030230943a08a37126e257c40781ff14061d8c621872305463adc5228b2d0bf506061768a37014a285c86a83cd0561054e3a087790dca2d448e283f90ae2345202eca5705da28dc49b80a500ba16a42bc807f038a29747c48aa30bc22cb44b581810bf620444078a5505c2270410f8b5113da37cc0a941c594ae081458e4181965a26fa0a9c9ed14520bb452b8a3700ba15e403f85a9014a1dbc49b86c3030229740fc8f890bc217ec48482d702a6087a02eca5705da28dc49b8a450f021f8c4eb805d14aa3e5c514845f038a1f242d180e516a2227c7d089ec838b295c522805d14aa3e5c51482ed146e1e04052876f15c22f340e28b51041a27b202eca450fc60bb451b8781014a1dbc5018327040a1a4c133847b00ba28a45708bcd041207140f3820d1d6e27b42e68381211901763498a450fc6275c1768a370f02295c052893709620cb44048f8915462fe4612805c84cf1a4c52287e313ae0bb451b878114ae02943b7893716de36843f38a29065a20247c48aa317f201764b5884d04ce204402e91668fcf2b845e681e903891f8e3b78a03040a3194556811d0ba608fc75b85cb04b6417c52a476f85da0f7451b893717a21fbc310861f0e72175c7d28ce70e0f22ec3e7831f134619f655485a285db0bb452d459d8b3a388443446798b3e1ab410c88688ceb303c71085a30a2611642eb8845063e37da176c2ed14ad0ac621687ef08561fc484382b112190cb62b98a5d1062173c19690cf18ee285a338c7651f52121458b86d10d36304a233c12f08cd19363f881db03162ee2276cbad17290bb68028a1703521fea137cab7134109762658688830315cc4188180840b18ec102825d05da193452e867504de29542768a53148a3e245968909146e17ee52289371662029433d44ed948a28dc5c18e9a84df13b4176864d14ba09743388a450fc6081431d8d73165a2de450b8909065e17ec13092b30cf2294c37d874104dd19e631d86750c9a297412e8b79148a2cb4484884d126e3d845518a368bf7023c45485fb140613b417689ed0e1219d43268a5d0f3618ec49b8381058a275c6b98a171156294c7c4830b1e6226fa2fdc6750c9a297412e8a45126e17ea276c64d14ba19d412e8a45126e13b450185fb85ca28da276c64d14ba18ec176825d148a28a46b98a17065e20344848b2d0f361f8c27686c322b227b433c89d7070617ec29885848cf3193452e863b05da097452286c3101a2424596879b1cc616164258ec289db28a4757893714aa13b4674848516f21f242c281070d9e08fc2e0837d070227b233aca5b0c9a2974176863b1ae62082326c2ed091f20c424742ed85da29747f48a570fc60814326882b14b6196450b832f0959196638386ff13d919367a08a5c89770e0450142ed85da295431d8c5514ad0bb61768a5b14ae097452287e3040a18ec25d87d10c9a28dc74d8c2b08f6041c77086d88c9b1f443f1814104ba2914102863b13da0c246b98a171af61e1c33a867d146e3a6c615847b020e1b8c11f8c3904d60de402382090c9a280c1ca8217028a294c43280d28c9b0e0c59e80cf201112ee31d8d730c990bb652b825d148a18ec49b88111f5228dc5d18e3f12d509be3df86790f81097632d8a5d0cb200e43f1863b1022435412e826f05420cbc54684bb078509be32d8a5d0fce050452d8a0315221cac3f180390c76204486a832f0cb208148c8837f06f20e5417682570ba62a3475b85c918da366212ec7e30072196c52e87e714b618ec406881121aa0cbc205882f06fe) (ReplayFast.packedGroup 6 0x154462a40c984420094501805d146e24dc51481410191088602e802514062f441108a908283018c1ed8df701e20d343e6831d063e168c2d0845f08a2061c41f843311160c2410e40c994b628dc0a08a2900ba009450181a9142e0cbc0468a5d126e0fbc52982fb07e60ddc1bf8107023a275c1ca8e2d0262010c0ec8a5507ea0d5c06443f58eca1f2c18e831f1636120c36543f394b624dc51b805d004a280c51483ef14a60bec0468a5d0352285c2008415082626c45878d5f14a90fbe5a2809286af28dc0128a03011a041c08e89d71c5a3d245e742fb828201740128a030352285c197808d0f360bea196c25b1d990bee3a487d3039e443c75b40c994b628a40a0805d004a280c0d48a17065e023451b879b126e3ff40498a530e921f4c75b82a31b5e3c748878c830a7e0dfa049c45f149a3d142d1859f01d229ac4344025812627b402e808d064e032452d86ff004a285c1768c3f05c90bb651b805d13da009437f8a17011a081449b8a5505da29746628ac9208230fc20b82ad0e36282c7f842ed808a1d947e080a5101e203458d87d918d108be1f682e48193024c4f683d501920fb4046822f14aa0b961938ba51d6e096c1518d5f151908be04989ed07aa03241f68a5d064e01743b28c1d0e5608bc133cf1d1519032650b805d061202342d48a5d21aa03240d9d0390861024e0468205012606cc133823307ea0c9c1c08633010648fc8468cbb033e0fb41bc90771d56059a133c1b301262954529826700ba0f5452e90d5161d099e0498a550d2606cc10fc3ed043e48fa117c72b0d8e2e0210fc209045e1aac6718bee8367024c52a805d040a296c0d98a531f9e3c7c50b8a5d070233149618c6a836708cc02e8a3714b606cc39582211656285c19486bf089e169c94587f08367296c11987ef078a48fa0a9cb091d6d024e0468205124228a40498a5b02a6294c0afc23318664b3c295912482a701743928a36812728dc0468205124228a482c8a5308be024c309863719c618d42cf86b7045e15dc340898d232e170a049c05d011a16a4866882b14ba024c5c08805142e43541e28d73150a03240da876315f20e8a049ca370e561d3c6288209224902360498a0302a6296c0af8a53011a140c7948a37030229120afc0931406054c52d808d0a063ca451b8a4500ba1cbc2308c190a1e32e435789ed025f082491f408d825e1cac51b8a450366294c0a980931406023449b8fb105ca27b4133815f0d5608247fd8869237a303a0afca37148a01740d982e513da087c598812f0e561c440468fb114a6024c501815314b624dc3e586970d2a3f7c4158a5d16362cb441e885710b225ec43f8887108a15bc0af843085cb28dc522805d03662cc4097872b0e2202347d88a5302a6296c49b83091b62307465c8431078a0ac43e586970d2a17e44158a5d0eda2cb441e885710b221fc44388450ade057e0ee80e50212057c06542b18d562f347fd84be84cf024c25d41ff90ae0c8c422412f946e291402e81b314a6024c0a98a5b011a24dc7d881ff0c26338c60c8c0f054e11643bd87e1110621bc10f89ed061210c443a80e5025e20a4138421f82a6296c0498a0319c60fcc54b41ff946e291402e808d1f62054c52d8093140624dc49e8b8114ba285c7dd8edf165a2e620d9c0931406054c52d83f514ba023451b8a4500ba24dc7dd8fb1165a25ec21583c5030339bc3098ce31832113c6f5409382a6296c0468a37148a2cc402e89370352285c7d880930366294c0c088ef0c6a1d74415880514ba0f147dd842d085625ec32481ab0b6106ce0498a37011a01745228fb102a62cc449b8b4510d23c940804093946e023402e8a451f622cc449b80670a063ecc0c08a531d4e1cbc2308f2513da1e8c0498f451ea6168c3b18a5501d22dac53586f7145106060d48a1702a6296c883832f1cde1d2431b8ce30ec20a6c94e84fb1519054e0a9805d011a28dc52290a314ba2cb458d85fa82a701740468a37148a428c7d88b31040a24dc32c8a17198a2b240d3815314061dfc25a829722f5054e102805d0cb2285c6628ac9082e344419783b7146e2914046870b214a3e9c4f6825f18c22e72046c05d146e060452d808d0e3a294a046c69f028228dc522805d02a607143cd81811076296c59882050cb206cc50b808d06020b8c16f87a90f4a33147d982210f16306452a8efd0da212cc2328d210ac507160db81bb185506ce0d9818114b601740a9879b028220ec32c8809146e291459882210e2216ba0d9c18114b646c40c08a5b00ba054c3cd81411076196450b8a37148a30642278bd114060ca410284011a22202459886bf046608b47f885af05f224920c0c153080220ac52e90d5065e060469e8ce28303060450181531056297486a840b08121fa451b805d148a2cc449b81c5078a1fdc1f7910707e2140c10f8a5303662d140ff421f8a061fa451b805d148a2cc41338e8118ce087c3758d2b089e3ea42cf925710b222bc31342678d3e140c501814100ba1e6c1028a550eca3bf4133826106123aec63484330aba075434482b109621c5428f42b1946e24dc51485dd13ae2cbc789897e84cf01744f68671145211bc38186b8843f1aec602823704aa00620e2c8050e5639bc0d9c1811406054c4158a5d21aa102c2048a3700ba29142008b31126e294c5a28711038a))) (q (q (ReplayFast.packedGroup 6 0x922c6c6670049162e32b80248b13194c01245698ca200922acc62f0049154e31680248a7f18ac01244fd89fa0092299c663004913be277802489ff13fc01244f789ee009204dc09b004914ae2c580248a43009c30342638c2e3112030c06104c5147e274895081fb13a44314007801603f2001c003000d0fe63a083f888ef00a423b44579f7e115a1b9c02b1365050630b913880bf017c0a04371865e2e7206bc57f0bb1035606b80d485d70dc41b9420b85d6082a208c02708210b0e0b482c282c705a40b144cd87062d9a1e9c58d07a5042e26684d68003000408542c587060b1228dc029136d139601589a289bb00a44cd44db805625fa24fc383093d0cd619a866a85131bbc14444b58dee24e2245c0290a6511a61978a8c888b0e04563441b8f06298a1dfc70922890bde1c382f687570e3423441718e9a05c21cac441209d0bde08e88b71d6e0bda0bcc0510dee05e21c5c60d00490bde12a913106fa05a425191750ab21732134c611004905e612a8179178e09a481a8cee85df1c243819092820b047445b8eb7155a0d4401c825109ca0e2c17782f7020a05a21c5c11d070e0dea12cc25914e50e16174837e802300447f543658022443a13bc01104ed0d560088990862f00441ca42f5802220ea166c0110bc50b2e0088714858f004438b428f80221c3a146c02b125e3064499427d8bde17cc0da908084f3160472285f0848312241208efc84df156c27d8120848336843ba41d181ae321c0e88fe916c60bbc81b8605088e1482059ca65016629b20cec4450d7d058608c84da80430cbc00f841b0042310c7d384450d7e08cc7f88c6b06aa2e7206ec3370c9502ce3b1826e815b1c8c0568720815f0cbc20b80ab895a2fa204ccfe91a2101c62cf85a101da268a01fc0d70049008e17582ca802f3edc2188b4b04461552008c0b3007e1fa424580dd004601c42038099002e27fc0088979058e410c2e885db150a20443b180ab0bed0046059803f091603740578025002217448298a34802302cc01f87e9091600446f28946802f02cc01180168133008c038848b01ba02cc01f8099051e27fa04cc0b3007e27a40118071079a122c06e840702c202cc04c85d10a3d0266059803f13d2008c03883cd09160374203809912f2058204cc0b3007e28d4245802300e2037420380af013105866d88a3c8133414c012408784ae00e202cc29b07760efc19b8d57153a111c0434035847a19a2011c28d00b200fc01a8099004627fa04cc035033a058404c858904fa0e1471784b5218231c2011c02300b100d60ce848b051a01640b080990b1200fc13e832f0fa600d44bc877910061bb44ff902b0db20c4c28d90cb255e1c8201ac059007e28f413c838513fe09045498035147109e602c803f147a09e44e989e90fca176c5128241117a171213cc6f30dce1714120419d851a01640b080990b1200fc13e832f071606743e98971166a28f412083ab0dce28e426e872d1605090601f89ff152628e43738590833b0e2c245828d00b2058404c8589007e28d413e8025065e41e408382408133122c1468059007e0cbc2e8851f01320e141b28279033a0c5c4a3419d851a01642e8851f065e00fc04c836504f228f413e89e9070a0c243e982e51d3e32ec51c8b5f059902664ff82f5013233340ce87d28a3f00fc41c8aeb16ba008c4ff438988921b5406c837e84fb09f4146c7e9016509f683f828d00b200fc13e83890916251c4a486f51c260eac4e5428d84fa2ff46818059007e176c41c851f051a27fa28fc70117fa340c1c483ab0bb620e401180551c2513a60138029069912ee10b8f9319420d140c487ac896b0c9c1bd8a7d20f112ce468831f0fa904fe077810e82230f6c5f18f130221037e08e80df1d6e33b48bc8c0c81bf04741978dcb0b9a128c8bc8dbb06fe33b409f80df02de37d224fc3271e5203fc83442a9880e2434214887d0ef60aa472f448d87060c9c79480ff1fb1120e34a849288eb4234770435f8cc21ec408e866d06bd0fce24984b886af3c5442c434f8f923e6a06ac3290706105c07f8abf01aa0de217dc2b71bee175c40b8693042222ec3e742ed863e2112110c6cd0da21a642464205907a23a20ebceb705463c720d4c2ad198a0a846cf40c9820e33b2046c1a521fd0176151907c804b08140468025140606a450b80c900ba0cbc6628417093e45fc5ed405d819201740128a030352285c0468205065e0f5452d83dd05da020c4eb8e2d0eb612d2064c05d004a280c0d48a17011a081452e80c903ae29543b2834f05f60fcc0ea89d71c5a33ea0ebc1d70192088451b8025140602341028937169e2a3c24e811d0aee3adc4eb8bd31e8a302c289859d0dd2294a1a7c1d7011a03242e78a5d0442017451b8025140606a450b8205126e1d9417d89d706ae1b2c23d85c30aee2f4c7a286130a261a24434855d069d0d5e102808d00ba009450181a9142e032452e876507e61f2c1ab8b0e87e7173c19783fd0b96171c23d8eb70da2320c55b42fb8b9e0cbc556811d1d6e0ff42e58c8308f62d641bf41d7811a03242e7805d004a280c0d48a17065e297451b85a9040a37dc3e58b1b05f6075c0ed89c713ae100408e837f169e172c11f87c285f7017451b8025140629746fb8b1b0f960f6c064808d0b520814216843308160c244f6892114aa) (ReplayFast.packedGroup 6 0x1d8467647918ad2154c3c2c52b0b891e0e22882ec8f03158c63447758c8a14446348b1b16d11dbe33080ce8ec30ddc08e83168c9f21640748840846b338c30782352401180e0fc88688b73026c301441d94364a0c7358d73029a1072176c31d05d9055e0ab90dc83df100c77b400d83de16e40068841061223e44e187a50a221cfa102c2050c9d1d3e1ed87ac8e4b1cbc5fd471d88f6166238bc127062d1c5679284b28877002421d89348e1f05b41de470b85be2b9a27ac4f50e411c2627b802502eb05d40b9877c82f30e1c0bc4701950a1b5c3388a148dff203c37ac40714290f461518a0b08d2100427690531466299c1e88a6e83a710540e946f38c621bb68298b0f14911b9e0f684dc8dbb042449646d794ea101c50e4679885610b40ec8678890344645198a51090218f4696463194ea414c52544f98a021ca21bdc4f90c610ba65338f5314dd0a161938225049a2b041bd8285039a0ba421046d58d261d9c58346c793f225646518c6880d706ec03546b7878a441c215842d0a0619e60ed897a8cef1afc104834c8cdb13dc393417582da19ac6be81748cd713fc390462d8a5618b2333c96508e119961508aa68cc7089c12786688c5f174c01c8eb70c5e2ae232cd27320ea004c04d858b0b89176e27e85db20ea192a11dc76d0475194e3c686528aeb15d439046578e42200c2bac4f700f9069635486af0d2e0ad426e40f982da36940d2809b01f213fc01245278a4e15d2329c4fd0e41194603e816d0b61192e299809b0c7313f4318c5890b8918be2e988e48c5b13dc2e2462b9dfa0002187c553061d181e2e786068c2333b4318460f8c263ef42a945c99eee183a043c5c906fe172c0438eb68c1f2aac1bc46098dc646646068e7d1311181e3818cd51d6e172468381208c0705d42d8429d96aa15cc37d91872455095e3e881c106fe1a2409182cc84071f4475b829d24fa095c73b811d0405176658680332056004c2b5909f0f8116361c1912e8953402c3d7407780f601dc2ec444d803e128c75b844c8893172c22484a88407081c10183168a8f1b945ab45338a7e156403e44fba3fe4a22223c5531701107631d85b0873311bc79442f1870624142664299866e004c26882f105310e265df858d16ad0c3e04d85c4857f1bac3c28253061e1b743e083950d710a660ba83c284bf14ac3e940cf87da41f459e80cf06ba0d841c08b5e821703bc6fb8c570146175c35388bb0b4502ce2c685330025028605780a10165036e07284e48143027405083270f262b3c3e940b3891e0a7c39580af1b3e0f540598ccb01b6020c3308c65099a206456e40db9b3e00fc06d8cc51f8a042c396860282170a1c51c40db9b3e332c3958327007e1d8c3c88ac9103241040918379047e0e0412f81fb003e08040b387270a0201e43fc83c501b6400c51c40db8e5a268453440b39b3e0a7c24780af064e00fc0598791198a29042bd87d3148228845368a650d2629cc4a5872b1e3a3adc390829903fa368c0f384e307f6153c278854718ca01f465d817b07021eb4147810b0f5e28c486f80da8167367c3d88013104e048c059429f8e5602bc193878b0e460afc815841d1cfa0a7c1c487d28667293c74d8a40857f1cac3c5872306660c9c36b8fe90132004c662854f175a434c5eb86e3057e0da41ad41d18e5a2cea057c16f015e074436b83990e560ccc22384fb1cfa004a1ccc3d5141a05bc7d187ef0c1227ec1e2809905420ab20e8c78b02dd02be303816f03a2281405781378f16369a057c3990e560744502816f007e183c4ff8137141a0a1c3c580af13f504de37481368c1f0e6439581d1140a183c4158af7127a41bc5e082c90d7d183e4f183990e5605bc0e88a05007e28343c583330e46256430785010a3a1afa307c78b0cbe452c2008db1015e47321ccc1d1140a278c184803f073219dc506439990562bdc1e283988c1305bc20b87b113f61e548c48fa3141907460b7803f03a2182450641d18f1620ac8c481d1186905be1ea816f140a123c5048a0d007e18263048c6e82df123c0b743b59d6e075c20c8a0a82df183c4fd83d5141a0ed45048923015e2b240f989ff082e00fc2bd8617200602947e083c50bae2afc5058bc9029a05bc2f885f3086a14f2307c3d5141a00fc1e6900313fd0ed63b183b510561d248378cbf15ed0ed650683b50c7628243b18827080202bc4fd91cd21123e8a1dac763007e0ed4500865b1f6a28344ff860b8c2e15ec3ed43b5876a1d8c01f860b0e4627fc01f860d089e30643098617127a2832306c6b90d7e1c0c4ac43b5940e1d8c01f83b50c171cac33b81148c13185c4ff43b593fa00fc1da8a010b022f521dac7230e42196c41391ff1c0e0ed45848ecc8c0f123c50446058f960e9a2dbcb630b6d18063778327172d17fe12d8b96864314dc7d9832110d514463d285110f5102a62e780390152004a179cc6505e619822fdc039010517de27e85c4862b00ac18a406180c60182001c31d000509f63e6827c87f31b941fc41918f9606422f2c57b21f9178e03d9048815b2c2405642eb86d60baa2edc077253917662f286388037179400d401d8bca00722e8c5e510a914062f28500804b183c01245c58c1200922d8c60b004905d60ba802482d705ac01244f989f200922cec5ff004905b60b6802482e705cc01245918c02)) (q (ReplayFast.packedGroup 6 0x146451343af865e34f41d78a470a333b540a943af88be0d4c592808c86a715ec45082c1101a495c321884d12f61eb43d242779f52495c426817f8f5a264a0b5ca25147228d461b8bcb1daa05ac51d814f0f1e1e34099c58b0025025e20087630eca1dac405823b109a21f4456816b012e286450a89271422472c09940978802054c04b8a2b144e053616089a70dba30aa04bc57b065e35ec47980970e42138c77585f502fe02ec7084097952a2ac41de814d012e45342fa413388be384492b8e510f5a04ca0b5ca35142628ec19781531a5e3da423d810704ee0de203dc08700f6203c3a487630eca1c8439191ff1baa1ae410482bd03fa338c737816b075e0d4c50d82cb04662f7c71b43539d9a233c1a98236875f0ebc766416b8e921d8c391872123fe375415e8ce31cde0f140fe87651b62204431d816b20a6292446789ea82d71d24335830f013605ac2d8407b80f6203a241c99312f61cc410ac4bf0f51053e2a980df21c2023206fc78f0f1a004c0b9838b09ee1c64884407b810e01ec0a7821501be088c3f285690aa614ac50c85b1029a39ac6218a0481bf021c11d807b029e0854515876514be24ec2d4876d0ed61d8c0bf84a3094a037c50c89c711e626ec59d8679020a276206fc93b102218ec06f89d90d6e11a415082a30026037620a80dc842b19dc10a43f38f421e7c8588483179908563b6876b04761d943b183f3109a16a410a892b142213ae4e3845d8af60b044dd856f085a060e30c81830b410fce42588db109a16a410a892b145a054c2bd88110c76037c4e882c10cf20e840c68baa87431eb414842c18af63772148c56312f61eaa10ac45f138e15ec45088f324ae1dec3d68ffb18a1053e043807b0ed61d943b1814f127628ac523905302a62cb450c823b1ae605fc23d85ad208905fe52f8e750dc60954163414f810e01ec3b28763029e069c111817f165a28545248d73058206d47358a011886456404d82c704b644aa0bfc22302a5053e3b6876b0ec61fa411d817f029d06c68ac8b65039a0b020a7c14f113a21345c6857920a63ec43d681b114221f1c2b7806708c20a442d187d50d5106c6457888d17e60fbc5e68c510c4e1a5c7fd8561034b32e410d417f82fe053e0a78a2682ff414c0a9414f88be213449989c70af623cc92b897b0ef629643d6842b042a0692099c89f179901ee5128a3900f604cc509814f1ae6088c0da852b1cd6310c4ff414f8b521db43b587650476215c465814f0ac21c9422e869507e5053e49789bb1b6219e44f4810513a504ce3b187651476054c8708ce3072e16a4512892f0eda1dac3f487e5102208ec41e8857109a18ec4568879112e232c06f89d3029e1f2434b86950492124c850867909ce04cc0c6817f0be504ce457887d0c521eb43bd897b1f9a17cc5a290150f5606c40d284b70265053e49787250cf2053c0bd83db152a2e044ff414f8f5a1dec7fd86aa80f71d9451d8a25125e1dac3b187e9146a414c2a9815314262cb411d807b061e05ec0a787250add0c3e54a8574829f22bc45687cb0d2a227c275814f00ca1584397845d0c4a14620a7c9bb0ade053c1d0407b80f61d444ae8fff1dd648349144153a1c20cbc046858b0b12004c150841319e902362a9830f09ee13fc883807d0b7205b46d24087810e287436b808d0e922a143b187230e4247fc6ea8209057a07f45ef8ce3141239bc7ff835309ee3b34318408d8fd2021c50e86d7145e28f45a58a8514c202342d481530fbe19de11186058a561e4427f89ac82a72a14517881114c21fa416c82dd1cca3edc50483270fa615dc2958bf30bd218143ed408d945e28f45a58a8514c2117c40887e91496471c3188fb11832192470885530fb603843e586930b0a0b6416e843108560e9c0ea83c5029a0232043c1530802102c204832f1a7a338c33b80870e921f9c5c08ed51496319c3b081d71d6e080c3cc8b08810f0cbc5178a3d14c2117c3878087101a2c842a090b0810f16a442588db010e1ffe435880c810f28f4530845f065e15ec4798565216211ec3fd811d0ba6021a3fdc32f147a27740678f4514111c3e51e87e91496471c7f38c191daa495c41e88e10c4e140c883870f00f919de200832f1a7a338c51e87e90ec6202c6bd87fb0e9212b47378b810e420f148838a0923fe19dc6a48d2b09e23754077827500263f5c4ee47fb8ec628bc530845f199e023c2c288f70d263d4c6108ae10e560adc525873d11e615a433585b882a71fec3a487e7101e18c43b1815318cd1fee51e880f145e298466787630fd21fec2d487e50fbe1d8c168877105b20b8401c8a690856037c1e289dd1be627cc12a8d5f22ea004c2348415054603723fdca2f14c2117c3f48a4b0c623ec460c85530fb61a4c4088a690c760c3c27f8eeb181a16e2187cad5061d1f9e3a485db0aa61f0c32c84f7220d1f9611187e38ad2154c29587910b6213dc0b6910721fd1f7e22f808f0b0a23dc7a980730e7a23cc4e347db94c228bc4a18ae1232a24c47fd897c8b5b3ec42d68c8f0add1f665a58b1b138e21642bd88f324ae15ba155c45f16962c6c2bc8b2d24ae168c0478859109a1eb44518c51179a0aac3eac7cb1d22227a3e1c55310091ece32081ab835630aa3cac61917551e4e04d8c428193007c12d8c0d222211ec75580c920891d86766804304b6) (ReplayFast.packedGroup 6 0x15ec708925701c2033c507811f14b203a44ad8fe08033288c20184050392299c5218a751466253c70e8c2324ae038400c82c103fa025c52c8481109907f65218ccf010d01ee02e805b144607245338a4314ea28cc4a7807b14de0ba43498ae102a6294411b8b73134211fc0f481fd0e56253c0b587af141e017c3d6423782a629443958693129e1e7c1fb8e6508fe283c0b581fd8af6495c25487ac82d7154c3c884f71ffd054e3498e5c80f7017402d8a230392299c5218a751466253c03d8605058215ec708925701c2033c507811f1cca0f1c5ef8a590602394c1cf40cf94660c9c3e98eb704b62f6463282c713f2278436f847b1d0501ee51181c914ce290c53a8a33129e3874611925701c201ec00c82c1012e39940ab80ad890225ea04bca43144638743e382c117e6184c61180e124ae29444a78a0f064e310c2f185d1012e30743d28c51060e137204bc72b0e621eb47fb90d90fc202dc271884512b611f421f407b9466299c5218e1d17e6184c53a81c91846038492b8a510d86288c4a78763199e0064160809705a20c047328a0f219a0c9c62185e30ba20a9416d87230db21fdc92d82c68033299c53a8a33129e1fa41f78a0f1886026c12d8bd9058e006202dc05d0392290c53a805b02d6033c200807b02a615ec197822f0b5a283c67a8d7b1e8a0a8475b867f13c101ee06781c914ce290c519894f1c3a29446118bf324ae0714070861300f60b040568a0f168a2cbc52c80e90902207c4ad897b110e2b840ee83410865033e0e48a67146607f4067416b94ce29d4519894f14de0ba43498b7313421cac398872f15c211fc0b585d7041207a445d8e1101c210448048a0e83fb290c4a78153058215ec7089257045e283c52c8f4501d2256c4f08ae1020a3cea0a9c569029d033e02d81c914ce290c519894f1c3a29446118bf324ae2f2c070861314de01ec16080ad141e2d145978a5901d2207c4ad888715c20d0421687b303b901ee06f807a80b707245338a4314661d8c667805b08020b8c6bd80871d6e054c537869307ee11ec19783511a7a27840678625141e15ec7a2416b80be495c507857b088d054e3b18a43129e1b0c117877702a6283c47d82c100be2962043c2e31486253c70e8a5124ae07144d5884d0f5a3d4a02dca331486299c66787630392021c0b58a6f05d21da4349872b0e621cbc3cf879d07ee2c24260847b1d6e0d444f08fb70862076402d416b8b52290c6678763129e1b0c0a982c10af6384492b822f141e296407488c712b60fcc57083410855021e0e48a67148628cc52880871466299c5218e1d17e6184c0e48c2301c2495c5288ccf0ec6253c361807b0582025c0448301015a283c5a28b2f052e10c2056c32f07da2e04621900906ba0f441c08238812f1ddc4d588fd11f637bc320886d14b2373a043ca6f05d212143ce90b080f743844a787e9029e0fbc187858b0b12283c1f8816d2542004a02ec08700f6100420584070812025c056805d14263bbc4938a1103fa20340b586c3059604144e7860511e6190c42c820317ea017c1fa80ef12f611dc1a44203864e0e04119847482d7203434f87e91436010c30289e511e6190c60e883d10ae023c443889711ee05ac15c873e83fb1d243b187650e421c8c50d91ff0086375415e81fd106608da02ec0ad012e1d2403d8401065e319c0eb8eb70406004c6bd805d0b5a492a099c235170102b604b874900f61024203840b010e1fa40568eef142a28447d4883d10ae023c443889711ee04cc76a87c3078a05ac361870104c20b2a0b5c69f14361bac4f28309183a36dc28884330e7e012424341338e921d8c3b287210e46286c8ff8eeb0dc6375415e8da2815b1d242048407081610043f380ad1daa20345138933146a0cbc32188f31a7a20f442c8ce3110e39bc5c083c51402017c4bd8477123e10ca056c7e70e9210043b187650ed608ec6bd8721015a438445691ff167a338c6ea86b91cde08dc88386eb0a0613d452480b71259025e03d8409080e102c0438097075e04cc5098a191422117c1a986048267100420584070812025c0b5832f1a7a338c28c8625101a04cc4508643145627f442b884b109a0d4c16088db08b20e841768df682670cbc69e862519c614642d487e9026616b45ad85bf0be6281402f83f511e6446406685d712f621641ec84770689189667185690a561e442d884f702da01f22f9c45f0daa0d4c3ff45bf94be281c22f805f06a60fba0b5c32f1a7a338c28c89ff0b7e16b40b545bf94722d14512892f14762a2c14989a107ea1c9442c884d09761dec60983db203d16b63c7878d0b92004c2df831702462f6a1d7c08700f6025c2048407081610043b1876b101608ec426887d115a05ac2d68a19124e284422f86050af623cc1d745ad810e01ec20080970ec604ca1d7ce1124ae02ec3d685f51b222f320b5ca13026735ec84d40978812101c2058401012e05ac0998a19142a249c13b8a1082670ebc099892b1456289c2bc8ed50aa6037c516869315ea3bf442b851913fa15d617683588a330cbc1f680cf01fe43fa099c3af0fd20cbc69e8ce30a32291c7d48ed5011e23dc06f8a5f1f3a19c424287cb183a323c395873f170236e450240df8f1e1e3409980de8a33117c1a9880d0c76053c5ad827710d61b54524427788be15e413b43af875e))))) (q (q (q (ReplayFast.packedGroup 6 0x80a113c4f70a5d080e4a085790bc22c6c047884d10ae226446a817f00ca495c2b184590f4631a435087cf03e20bb45b68a0683e307c412341df827e0ca440784011a7a338c28c41c9827e04bc4978a39146a07244ff8ed5128200645458a3b03be1b2a0fec84d0976304c4e2874f203d077e4068b1b0b561c5209fc12f072e005425887630eca1dac3b6813f03be07f45238a5f0af2006431f8e9b0446414c042c84b087602120fec76d0ed61d940fe8a49127e38dc2bc8b2d017221340fcc1f90f5907f63b6876b0eca1d8c1cb84b1003215ec111823b115a05344998a011e4a3aa44f582170b36227c7628840829b088c829863f0299077e51c8a3513fe28ec00c85811e4a088c047889904923aa44f492b51ef104fe046878703be04fc52341df825e072404680150962025c3958a9502f61db43b58223109a15ec64680ad08c2185435792030b4907263c3808d146a04fe04b87f520a6100428c412f928628f45308a4b238e04bc504813f1daa250400c8a690d261b2c6128714827f29845258c4d12863c9459681c914d21dc434984b3109a20f442b87cf208a21e433a831f027d04be525812f1daa02361f68553088e023487f871b02da0f02097d1c714c204bc51e408d87da0ca42a9844721fe1d440b6808d1ff2351c2c48012825f292c62683ed12862cb40e48a690ee21a4c42c88ad03be1cac54a86a9025e05ec23089f312ae1dea0efca4b072e2e0422386130c7e18c415d8279125904be09786aa83931b0c00c8585081218c20d2c52b151d068e24e86e1007224820c0c7ab19720c1c10d416b88b22a820a7c88d1f6215bc03384611f660694357412b950a05e44e7410b8e5e1cc41d4810b0f9a2f4a087c3290edd037e22c82ec819f116418f82ed09ca215c064c1c51f6102e65a285790eda1dac6738b2d0476215c426867501e203a422b40ad91aa0e8204bc32907da2e04671829b04cd01ee75b880519c618dc11487f880bb1f3c8418ae080b72e3c04d40198aa6053c06f858b0b124384187801307e205b41508ff90e5213fc19b401580ba290c53a801900f6016c2008097017200540568eef019e0b2c2bd810513c2080c7a28a0e815b1d2452187e707da441c2bd8a0f1e8a278405686b9020a0b2a056c5d323fe11b43909273254641d447180390aae172a00aca43146602e41e28401015a3bbc51180cf0dd615ec47989f90b3e168c92b83090c2610cc0ea8015141e1d845ef80e902d210d428d40158cc2310c4f08eb7002a33b42ae85bd0b761a22056ca4301721d243f3807507da15ec01c8a0f1e8a27842e981df0fa21d8204bc07b00321d2402e8a751466113c6ea86b90412025c104844f0d721bac4fc830906de09ac13889e1047e12dc2e983d30d8e423c77d8ecc80b701ec00c869f00ba290c53a894f0fd2016c05c83c51b6227e40568a6f0192288c067857b0b460d9c507811f17be055c6cd80e91b2a3ff400640cf8e92154c29587910ad205ac2d891ff032a3572064ca4301720f146d889f90fce0fb42bd8a0f1e8a04144f040ad948602e41e28db113f202b43758eee81731d2473787c30c263ac2056c74914861f9c03a857b0b3e184c7378b81078a283c6d88b8b13f2278480686eb0c5d016e03d80190e92017453a8a33089e375435c820900b6025e1658233044e283c75b8bdf18ce288a02dc44f1baa0824521845b0e921a7c4a787e900b6233c51189f9061236c41388fb7079212dc40b87aa80f7006402e8a4314ea28cc4a78e1d14a201ec5378c21209612140dc8c8f012e308c2cf9257097212f405c812b0c26157c737897b078a02b44408390815b21cc0874097812e100402e8a4314a228cc53a801900f629bc82581070e92113c6ea86b9059609fc13a837c812f01745288a4314ea28cc00c807b14de1214647904b184206e470e8749129e025c22791ff1846167c92b84b9097a1c8405c812b0c26157c3b18e6f12f62c5c77e83c50d3610bc4228c58812f01745288a4314ea28cc00c807b14de1214647904b184206e43a4894f1baa1ae410482cb04663d6c5078ce300be2f7c7378a23078a1f9c056842a80f7294470e8a4314661b0c03d8401038a033c7778a230dd6100c4fc8309012e308c2cf925701c2184c73783c5086606040648481109a21644d5888108ee0dbc0ee40c98c263bbc37589f914462944521894f0fd2032443483cf141d06062b085170f5503263a486531ffe310c3c984f7019208b43698efb0346486c922852304ad025e0678a2300f61d2422780971baa154c104817717be13dc7ff8a0e819f29445218a3300f6071470e8749129e1f9c47980971846167c92b86131cde2e041e28a0f165e03a4240897b086607744408883110a21cc42682e3021e11dc78b82ed0689025e5288a43146607143618749089e3754467820913f21204184826b04e20b7c25b89ab0f5101ee5288a4300f63bbc51186eb13f236c474983c50302283a03dca511c3a290c519894f0fce23cc02d859f24ae184c73783c5085a10ac24087b312f5016e3a48a43089e3754467820913f20c246d88271078a12dc73782350d8d006602e8a4314ea28cc4a78a670392016c511807b080a100c00c8a6f05d21b540a9872b109a29443d6805f24ae283c2bd816a8033016c03d805d0392299c5218a751466253c00c86050582) (q (ReplayFast.packedGroup 6 0x39c11190390a561e4421685c709fe0e74095cd6b0241039e349880f0ee228f44a187e9138e21642bd88b10f8e1f3c191884108b23d4c84380cf85821cf2064c49d01922a3a027c019002a1f8c02785310c8620344088b7916ee1d8c2008a69170a068c087832f062e1722027c04f147a00643f1857b14c216a400a84b1101a18ec322880f08021024087832f10ae282444b88cb019e29a43498b7313421f3c7c28c3b03e1033e24e8a8f0b5a03266068eb6809f006400a84b10fca0324534877110b2215c426888111961f9451e87e30af629844a185a90582013c4f98007019e495c30c84590b42039c42240cf94c2250c067877b024e255c06fc1dd1351013e4298a3d0fc615ec1308105009e277471a80cf94c21a4c51e894319561dec0398401021e1fec3e780df1411032600a80190ec62984361822f0346161450489f3042e382a043c431134a10b200cc0190256299c53a8a511486387400a808701921c444928107030231a44fc80cf14de1a4c57a41818a6a14dc74d40cf94ea253c0bc8b6513c2042c50740c98256299c00c8087144629d45288a431c3a253c00a84b10302069c2028fb1032627e40cb8a6f0d263bf403980cf070203246944193983a0c241244181929e12c40468df924ae3ec40978a0f089e1004201830910ae27e44299159009e29bc71a8b7313c211ec2ee849f00a22cfa046c4830e5e264a043ca2314ea29445218e1d129e00542588c4d011a29bc3b4808713f20c2409780cb080a10c40d781aa825f0f2c7d784328197213411c80670159021e511808d14de1a4c5288a431c3a253c04384051f6201cc06580cf823e0d62065c693070234a422c80c988c212a42eb408784c20234537876914a2290c70e8c4d0ec6253c25889c310ae2134429812f009e021c2278461015a05ec6fc8e35152a283c4f085dd093e014431a856d09ea14bc26c84f1095d02365288a431c3a31343b1894f0fd21b0c75489f9061202344d58777080a06b447e88fb1f6226ec3d68192811b29445218d8d141e0c9c1848e1d129e100c1708ec703de382c7d88431202a0f14104820d06b60d841c180e113c2308c607812d08b21184272886910360c8c0654019872e04ac5338a7514a2290c70e894f002a12c4046801914de2b9c3498af500c2033c4fc8309048a08540648180819f294403086931c3a2bd44a784b1043e283c0678301203a0f6c10a41818b5e3ec411c401994ea290c4a78015096200640c082c103aa120c298863d0e22249474d872b020e14d403a8c69002627e420a8c8883ab069c0bf8197222d060600c8a4302f6186454a8c0f012e03c4507408d872e29445218e1d129e12c4626818114de1a4c3b481d5141e023410f82c113f20c240bf884d0b5e3ec405641d58ed21a4c5288e1d189a2d14067ca51148638744a783591e4a033c5548c2283031d8c1cb894f0fd21b0c00c8ea9058227e4184817f13560b8c1708e0b1f6236c480a8217116905fe0e287b3086105367d98cb8825f22342bc8fb10f5a15bc03384610d52168c3578697113e03a410d412b825e00540a691f30256160c37f84b1171a30dc5428b2d1daa203458d8fa90af2286c42c808f109a1a4c101888d1132235436687cf0302053e0f880650f0104ae37f84b1186e2a14596880d101e287449386470812213442788d502fe01942b18c6913ca013c71a812a829b04bc00a814d1472291c92a8a610eda1dac50c923d0ec62cb46b9823b1276053c7d8856e829f297c96983210f563aa4920414d825e00540a6911d1cb62e342588b2d0d1e18fc323814f04762234323876d109a202c7d887ad017206020a7c579143a29a43e387710d2621643e788ad064623444208459087e3ee47a9414d825e00540a68a4b146a2854203876d0ed624cc3b1814f09d608ea0a7ca15080e40e475486b4829b2cb436180150962053c31f90531ae6242436b8a130ed608ec456814c829f2e345968763002a095c3b5876d109a053c19c81d50af207e405c41d59d5248a20c0c84d11aa1eb40c0414f802a095c12e8579165a1db43b5884d04762e340ea89fb080e1f1c0a78fb10f5907563b6876b109a235411d88b30aa62e343b1801509621fa47548c430136079c606825b08f61b6c1aa8e9b099618ec40586891f6241ec0ea8291029e10b403383e683030a4423083210d5e1aa434b818084bb284c4ff8d730c76101c2a9876320f63aa462189e901360c2465c825b086215741aa814284af154c59686c30ec6287436b8d73120218ec16c8e6514120c9c75487d3013610c4606825b03aa1b6c1aa825c84931cc410ac511042908e642c884d0ef61eb42308f52846f250476a8b1b1f52080e42c88ad10ae1a4c2bc8f250f9e12cc17684591f8610fa0efc6f70b0d07263b6876b0476213443e80ad08c2185428480bb0b4904fe10b8f2504923de2097c7e9025e04fc0e481df040624ec5238a051daa006452f82359dfa25042bc85e11636216442b82ed0f9e37dc34d89931082166c55d851705f5080e0ef81c9027e04bc00a84b104062804499880d101e2c6c673840b046a292454489a117f2304c10b8315160908d65a286c3003215ec88c88591096215c466849104521f2c44f8df70b3603a43bd86a50c2a1692114c57b0f9e0bb422c843f0d5a179c19f4203802a12c45c68ed50032) (ReplayFast.packedGroup 6 0x1d644ff801b16a2469c50940978e8620dc04b40bf873e0d1c10880bf0bda0b4a0a4c45909ca211440d861914fe210a099ca4913b60efc2fd412d8af6186486d412b8c26338c307859f054e116420840fd80923b1a068ca131c7228d204bc7fd0aa61d643a18837200a2bdc3fe80d119be025c67140e7801e1d0c3bc872301a320dc58c850d0bf1025e1648f1d0e4e110c280407b906e154c58c4071a00a003a00dc7790e8620dc03a880319c6201c883857117361bc406840159c2a16c2008c1730b1616c2007c0e70022005425887e90036003c04181150c0a01c491492690af601ec4a78a6f13f2288c08f8a0f06120f1c1a38d9b01e203a434d869901fa21040ab89c30a2101ee03d8765161e44645fa834313ca1024066830918d22354095407b94360d0c5034071810601c46218eb700f60e6477d40838b9e1ba44728169026501c624684cd0eba11bc77d400f8036039c00880150e06003c3a486051c3e181c0968177092a126466f850080b328ec5038bcf13b5006e0738011002a1d2403880970106492c00d90b518ce075c3cc401b82921f9c3a485cf003639bc5058ce30c6e3adc02c401ba20e0fc42378d2b003631f20a6c32f21de104c2fd41338dd212746058ecc825b201411886ba801f1c0c319823317ee067c7458b27001d039e00880150962039c4a78a4314ea29440998a23030229bc0a68af1025a27e4097c30900ce04bc0bf8193983a31a42888215210e158c20185fc825b1c0c17f8e1f1b86283a033c76915e20c24097817f109a220446a819300ce0f241488433056e07741388f79025a1b2482241938bae05f49698cb8829b1d24511894f0fd2154c3e18085078a3ca408f8a0f1bee0d141048e1f1baa1c0c22789f918320f3c43492d3029906060cb81928267039c5218a5114ea253c008869f002a12c43f487e70e9201c40998a6f0106283c57887631dfa05244fc8309183a31a4288856311ae236445882ed1b721cfa0a4c7490e0633e40a4417d9f6612fa073c011002a039c0be8181032e1bb4347863f0de9065e3a486e91532387c237846b02ee11e428041818dae18c20bec0e700221d2400a87e90aa61f0c04283c51e5205f40c081930d1e065c5fa8a85124e285411a8a1a832f1d944058e3710c2286a0c9c5530e9202143e186e91532387c7b1846b02ee066c0b487d3013616442398c0a83031d245099229080e1c0c66a8b0f0136175451d417d947a287436b8a09029f20444308a8481cf00443a4801509620cbc3f3809701061d8c09f8ed5101e10040738d3d0e06301403c8148827f3b54525412b8a22158a073c9eb101a44641848774810b15b4237822681071d24870872319c618341dc8e6e80e300443a48097002a1ba454c8e1f08de11ac8838149066e2564133404f8af618fc62a8e9b0bc22cb44088b1b010900661118f0f1636304a008c0150032013c2e784b10022020c5218a67015229bc0738ae716e611ec038810f8a5615a42e14071847e01845b986931446253c2bd87c70f9e047c1918c6513c201c430c833b061231a429a821481cf020c00a8019015229bc0088a671486013c2e784b1021e15ec3b486931446253c2d4814f0f8e1f3c507832301ce069c09589e10cc20bcc210412b880a07641608073086210b43cf83090796137456f410f8a5615a43c885c709fe0326631812081530324054878f0071020e00880150032013c041923d101e2c3c3b180c914bd020e58d85cf0b5212c40418a85101a30dc40789270c76102c0548a1b215211ec2a085c310d6215c0658577119618647c2859e815303248b98b4e8107173c3b187650ed6032450d8b5b1cb64a0c0548223010502a650d8d730c76154c2958791083a171c27f812b1c6d020e22e823a8023005400c804f0fc6020c4a78a4314ce15ec0548a6f0d2605f45738b73047e11ec0088a0f021e27840858bd3027e0b044fa87a30f4a186478984230561043e197811d06a20ff41bf8c831d6d00462e7810f043e00446328413051e014c3cc856709bd05f65378a6714861f8c25887630022283c0a7c7690d2615ec4a785a90f9e339c18f80e7027e278408289f9061226d419e81ac827f15ec0858bd30c320d2a008c10f0022104c01c40e78ece15ec4e182050196210430c84590be205f42d240a98106299c521894f002a0064027849d045e2bcc50789f9042e3de411f86e30ec6070c60e8c1702162782041c0190fc6005402785a9096244641118b1b10ae214c46580e7065e020c51c8a5f24aa2c3c1108401047e043c1bb837f140a041c08e89d9062e03bc1308f9081072d6c58d91190446213446a8857112e21642d484b1015220344078401021e04fc2bd80830d26053c5b640838af618ec46588970b521244041413f96b6215c4658897151628ec4ff86cd16ea07f47c28c5f03e102a65ad91191636088c42b88cb10b222b41cb85a909621d8c3b28e5b092215ec05481c900ca18642f885ef02fa139c22c85a4815315ec5ad88970c760044041ca07045204fc44f89f10b36020c3528f4513b50046197810f082a104c00983fd0ace126408e836b0ab602a41fd8010829f032c0a787ce81cf006400a822f065e03243b18cc30b59032624e8c0d1cfa3adc01c8a8e809f298453a80150032013c36b8b4b143a173c2d48d73101e18ec3b180c914d2))) (q (q (ReplayFast.packedGroup 6 0x339c06b87c90f961a4c03f8c4b0146276a06bcf27012a418438385d6808f003c4a589df245a29b452786930f9e49c49138c9d08b20bb46128856805f003c001879b141a248c5028a0f140e00bc02380d7024e036e40a827881af281c4fe86b305262814570800f141a27f44dc845f1ea61cdc15b89230f36035c130896b014a1dec4df88a72072021a06bc00f139a28344fe845f1246278c110820d1bd23e544d788d50ad214ac42690391549011e5028a0f0006281c017800f0b9e281c3598a0f140a248c5068047023a08f430b87ed0e722fe411180a5137d011e2e78047019315dc2bd810f047a12540644047801e283c4e685cf0ae6281c3598a05141a035c13082ef0f9e2fe44dc8f61178a036c22784e109ae011c23d8b6f1e6e304c8b380dd9cb2204206dc6ad1ea60adc37340d7801e27343598a0d0f9e281c5fc8a051ec2173c2d4892313c62f1473085d7137e231c0d39039000e1df406b80db08c6139206bcf530b3e1cac30b866b0a56032411e402f801e28344918a01043e38f491b806f137e1ce45948ade8007123c00780d71482290c4ff8a39005e0014509800301ba28d2001cb51024e09fc512800f148227fc793892f13d24ad47e88c2f05ae000c2eb89851fce1e5a0d2c21719ce3c9c04a8fd10b36175c27285ea81af099401780d7034a078c07c8005051e037450c428f84ca00bc06b81a503c603e400281a503c603745088fe3239a401a07cc00f14ca28c486f8ce701f1078e3bc86f118f6326431740f9801e27dc40e8d711bc22b847068d1b1e56145c15c841081e301bc33d40d781e209943bc802f024e1e6c5a8800500e203e450c8c671006205406b809a81f30994078828f000a00bc5a880710ef2049c3cd881502d21cac66d87ef03c615641e280f914223f8c628428f81e20a3c132429797460a462f08972851f3fb413a40f1801e099453d8a4f001e29944a5879b16a227dc40e827f146235c45708c5101e23e9496982b912f909fe3bc82751db635da132c00f141a2814491802f024e1e6c40a826504f315a42958aac84cb087c0078a0d0f36248c0938815001e28343bc827513fa2fcc30981690e56336c3f781e3078a03e48e641698ca619ac2538169181a099213ac7790dde35dc580849704b605a4132c09b0fa508f62b4852b0b8d069660b86ef1c2e2c34778402f891e00ba0c8c5c509fe16e205fc4ff089901062b481a4805f003c02080bf005e290400280dd142500be7cb8b5101ba003c0178a19000a2992017c02f000a27945db89ce81bb1de45a88c6710063adc06bc23d04b619a2017c00f13be28c401789f68147028c2eb40bf801e01047cb85a90d861e6c5068a0513fe27344fe845f188e2d443bc89e3044237a47ca847b0a6a23543718e7d181a231c4c48493086a0482051c0ef014622ec2d1819104e90106007891b16a20c5c06b80bf1472290c4e98a41256a0f747c48a91008203ac54d83450e6e289418e87e11a36211205fc0d716a2037404a826514ce38744f083dd017d09965a880dd012a0c5c48d879b008209944f789d9148e2a446f1877f04262a02020c7790dde35dc580902b092e096c2cb816900820de4200895e81bb003c13c8a6481af003c3bc8b51123628345028a0f13fe2734500821f13c6035c7c480a5165a17845d1867b0dde35dc4b582d11602125c4cf859704b60f1406e91cc84f3003c4ef881d24e203bc1b94265801e4ae404a891b04ca0e4c793807f143e085c2eb806f16820b5c42640d7801e4ae450289ff139a28044fe89e30442311c91b845f08f611f406b86e31052165213ac7cf178a0c7418f84e484cb3bd410b84c284bb14ac75e41fb85e607ec63242578a5602cc11842498c2616c2118c5f70b6205cc009422f9432284c5e68a108453227c354422785be37ca110c9cd13c61eec4fe413f949618fc51e813f20a63a6c61582e30a8606dc2c2421f93fe15e4500421b8af63512107c51d0a01080e18e831b0f962bc425988570b5e1b3c44b8db103e107e6969881707b234d20eac507055e172a0e4cb45038704b40d18f250f9e0c7c272867c835736543c487ce83471f2c1608f651e4a1a540cfc411069e0d22007c3d5001d067632f8fe90f624522069c6330466067406940e38702038a0cbc323032d066e34981971ea61ab4398817d09ba019c634419788b2139441f8307079206b405641818d2622ec4b788f115be1ab4230873c800f001c1068ae0817715ec05d412b8afe15f42eb8829118e22ec57080068177168405d8842823f0e0c1be40978bfe026a014c40b081208e2013c02b004e00a41ba892280e32cdc499401b8cd626b2007c01b001e025c5338759141e290c4a78743106e1e6c3f480711446047c1e38df91b1a48c47b289f916a204145378a5102564b4c4be412b8d261aac354834b1302083c18f86131b69039e03585af05c61c2a03dcec504c9006e00780e7200a006c04b87590f3601ec1118181184a3c3c0668859113a04ac203819706360f1c7848bde832f2274450857b140a1acc16080730f9e26ec81185d702a20e8a095c57b0eb220dc50c89fb16323c94160812a83034a0c50d8a071202203c16c8e6482ef030c49640bf81de3c4c32a834c8037025c3ac89ff1472006c54590051426101c18d83c717be366c6b98e6b1ff602fa00dc0971472) (ReplayFast.packedGroup 6 0x3c2ef4301801e2ffa17fc00f07650206007808085f7003c7694139801e04e2125c00f04950bd600785e485df003c86f42e9801e48b2171c00f163d0b7e0078b7085b7003c92442d7801e3c42169c00f0d610b26007925c858f003c8fc42bd801e251a158c00f0f690abe0078e3a854b003c93a42a1801e1d7a14bc00f248d0a4e0079270851f003c90a428b801e252a13fc00f05e909de0078a0c84e3003c4ef4265801e290212ec00f14e509260078a6c846f003c53d4221801e28c210cc00f149d085e0078a648423003c4fb41fd801e28820f3c7390f89078e5e88a910a2e00144af8e3d165a309442c884d115a22bc45888810e76018c4d482b70c46077454d892c816702cc0e4c4fd04d1070e20b90511fdd021e4dc8f610d26386c0db9039081603141458086836f1a4c5fc89b90d46023c1f088a9156a1fc20d2c1a507ae41aa0d2c2cf0d262fe47b089bf10ba41720d1c0cd20da175a0cfc7cd064601bc468884b10b234bc469891d108105d612a8c6b070e0dc2099c419095a0262085c7330c361fb2081c0110203194c53840f9801e288490a831b078e2a146b98e6515fe0b644e088a51ffa0c2a07ac5810c7e3b545a0806f12121612075c06304260c0c6dc834d08660c7c0ee90e301e9035e007894b12f902e6637872d0fde063488c861b0172175c58d8223109902e615a83050d5e1eac13884b719e1024e3bc807f8ae61bbc22a40278b02414c76a806f1fce0b8c2c240198af606aa001c00f000600644ff8a3914822a4c51e4019801e000c00c8a65140a46fc013407b8d3631a41234027801e29940138fed0d79009e530800f14ca24ec3f8861f0c2e00144af8fcb143225ac6338fa90a56291a00cc003004e006401f80af1fda003c01f857b14e629b486281c28033003c8498b5b00322a4c7938a75044229a200cc00f21262d6c6738ed314e629ec536880d1342203c3498c2517f2102c11b886b03fa0064130807a804f000c013803f015e3fb4007803f0af60724539402780fe009c007807f14f6003c0018a73168a252c06b80b9015228c402f8bcd149a068c04940b9801e2c6c4a58a4f017217845968277101a1e8c42583211da1035e007800314e62d144a5810b0e5e277c06b80a905ee03e206bc00f19ce252c527922d0386180c080407f801e28340018a090e5a31bc30b8fa30fde27ec036c3c518ce026c50582a309da320a02ec5790bc205f46d580f0804f3c9c02e802701ad01763e587c90d2e1a5403f819e808f1d1c299402f8c26185c2b4825d0029000e001802f14722a2c02e806d001e1e6c49789ff148228ec5128047146a00145098bf91e4e3d8408183eb0f9e3c9418f80ea820705ec69983e519b615a429587f102ea0922075c0690bae236c41f856508a611fc25c404797f23c9c02387cd01b6012c4df40db8c9220440db8ce880bb00bc51c800314762a2c4ff805d00db123c521405d801e29040028a1307d6003c520892f000a284c0238a350b9e0174295810f047a31fc4ce405d801e29044dc892f1e4e3d84699810280970f9469887f0808f26e45fc8f270f9e3c94037831f11a226fc2d985991316085c075402f891e00ba01ac617051a2052017c00f00061e6c01780471276299453380350096017406d89d880bb003c5328a2b000a286404a879b01de17942b4852b00ba01b45e980c98c2616c4051c16d19b605d2036c00f01de299449d875b07c6175c45d81e715021fb4309819080bb187c22d8fc88097003c5328a2b14be24ec5238579090a38f4037806d1e6e01740258ec112e5012e6d0804a80bb15e4036904b090a02547a2810908a220fc00085d71d82368201ac003005e011c5338035148e003c532893b0f360174093881503c501760078a65012a24ec3cd89d901de400400a86130a661fb42d382a70a49005629585690b9e15cc00a8688806b003c2588a6514be24ec2bc8095006a1a6434d8ba31d8201a420888c508ca168a01ac57900de297c71e893b006a3094025c5790f9e0c7c18e84b31316411201ac00f0af229943e7831f063a01bc0028a19012a297c71e80ef17a63d145d190010c26136c21a843715c63684367863b24ce08fc60985b9054e098401a40478f36000c017804700ba012c3498b5b01ad012e49f8a2d08be012c3e486970d2a38446238f2708210176007879b129628c486f8a6d0d26012e57082170422086402e87cd149a22ec032884f11aa258c80c818d179e012a023c003005e011c06480a3026629bc349894f000a339c8308f27012a288c2eb88bb0f9e0c7c272814d1e761ab2099c00316b63c9c0d2813304431a4c7b08bf912e504ce2d48127026627c2051c00f14f629b43498ce701461f3c2bd81e38ad20972051c69317f21774051811d044608f2064c02f000603240f1894f14de1a4c06bcce701ad078e6738b5b1e4e078c34980d683c70a5c52440c9801e000c5368693149e48b453d8047005e339c3e7922700de028e03d82610e3a20b203dc00f0d26252c4fb881d00f5011e0178003008e003c05181e3019108362958c668193003c3cd89df001e29b434985cf0b5212c45fc80c9001e339c34980ef12961f3c65585a3063e1164176884111ea22544648f8516de36840f88f93187a0ae439e4047801e011c051ca7b129e028a023c04703c72d6c051cf27012a)) (q (ReplayFast.packedGroup 6 0x3c00080030d3e12c40298a0f04ee281c4ff8a010c2e18fc5d1905318323a6c204840b04d1014e0298283046d014e029828b04920864132863f20a638f418f880d0812102c24486c50aea215a029c2d71fda1a7c118400f80020444000800f06160004186800f00a6069c0498001013a0a2c11082650af623cc0968f0f184a033442b85d707b2027c13885d30531027e7a28783179d027604e8fed01d61c5c0a2409d813a027c00186fd065e048c20a8a9106f20dfc395824d04e626245c486c0801f000c029809d0126000400785cf061d003e00783170235051604e811b8246105421e400f8b9e1bec2b9865d03c2046c34485cb001e05142648e8e861f0cbc6e28123082a45dc75b41458e0a4b140a240538002014c088c2370506283a029c00100a60444185c92304ee281c4fe8c2513fe400c47983df0345044600081110619084e3f8861714750446088805300020c2c14582210422309411180cd11020994479812d0bae0f6418182130866360c0ee430b8f360c3c6998f0f12360cfc4f480eb144a0c2c1ee8c25044623ac30d8f1310b211fc4a9430f824e3fb4075411180020c3402985a901260004187828b04423c3c6128223019a215c43b814d04e20444132857b11e63d142eb845107b20bb45e7430f80061a7c3cd814d1e1e246c19f89d3144a0c2c77383dd1522309430d884d034622fc46a8091056e159413dc4670699049630b857b0fe21fb41ef83e1184a3c3c11181a310b21454285887d1f9a1692029c5cf00061bec2b98093024a09ec18b805309be126424a801317d62fb2186c24905af3fb451d427b8b9e1bec2b987411e1a1df489b87210f82004c2a7827b09bd0496049832f023a0ff40098413024a0dfa075c92f13d20f743f8861b184a088c07581a2848b23ac02482451d8e1b4215fc93f14760cec5244299813e19746e2812308910a061e7821084d338f42448356835b283c50389fd016a28020acc249043202d411040938002000c34f879b0126248c507827713f6101c59580c50c36045e56c8fa28127045c0008093051609240fe828f06360b5c0ab8f0f081a35cc2f681590356215a0a1c219051e414a08bc343046d03e651180c9850e290a049c00100b700140fe854d142500be31d81428003000c00086e5005e032407c858b02e6024c02d8011061a09a2049c0030ae6045c2ac853316fa024c37283111935045e008809b0e82198c04940f981921b94586811700b603e42ac853316fa06b414c801280b71b9402d40f9822e2c3437280f916a5094e129921c81f31b942c480f8822f2c3437285730502045c15f428188360a0215fc341061e004c3a082be861f43ec2c4837b049e16e2186c55909f50a6618687bf0d061f02140c4d1013506b606486e50ad6162402d80f9022f1d5c29940f98b6217140b684fa81931b942958ba90712032400885590ef21d0432b40c98dca16dc14c402f829e0004001869f0f3600bc13b89fb019247342038a0104ee248c4ff8ba30fde031456c40c984ee27ec00185a90a8e069c8e68bf5080e10ac16c89c6805f0004361879b005e032410c81fd051e03e45968e6505fa2402064c02f0002000c8e680c904ea1fbc395800525322bf450a8a11139e257c6f38b2d0812082461783450a3e1f347f3884c81931b9414086e50ae617743a086530126326c15f8311002614cc2c58944805f000400186e5005e032413881fd078e0c6c5e782648193000400186e5005e14ac2b480410a8e048c2e6833d094600144e78f4315ad00be29585d31a12045c11e4001805e000c0008a43046e253c50783dd019229443bf8bd10fde184c310872b0d3e1e6c2ed86591f3e2a0427b84ff00260a9c843858b00fa100426285b8819314ac2b48237141e03245e84001805e000449189ff04ee281c0d68a01043e48dc0378c250cf60a9c1ef85330fde421c20080a303a601da0d6c02f035a000a159caff10d5000601780030e82028c2ed8f9f0026000449f824917a2184c4af80110802074e63e809a8003000c3a0802f0bb63e7c00981a7035a028c3cd81d304ca08641748e3d184a212c46d82b304420bfc8258f37191e159425c84510002046413842b380061d042ed80a30df6046464f829283a71a7c3a082311f3e074a118c79b125e078c51a41d38e82176c009858b0461046633780130b16078408c81d28463028c038895f17a210043098c7d013608c20d6c741014615a429585b104d2156429984ff0cae0a6c19b877d082a0f0a017c02f029f08dc1a18a0e805f00bc0d6827704ca07f414783c7029d06b68e681ad124627fc50389fb1402087c20380c50fde103484380f0835b00148e68a1b124e28545098ba3061e38f43f7862112e60adc15980911bc606b46128554805f000c34f879b06964734017892313fe27ec20380c516561fbc30f8ad8805f0d2c01780030e820014187861305290d2e295856904ee09940fe831b078e2f3c5568270805f0d2c4ff89fb005e2caa1a5c33d005e4a6214ac52b0ad218e42e2867309fe1734091829502410a063a082811d1d0aa6154842a8687001451143418a5225646f6433f8c2e15ec5e98814867b09940028a128677185c54f88148667004c250916480ef0044051863907fd003e0078076863f003c1994259801e096218ac00f254d0c3e0078ae88617) (ReplayFast.packedGroup 6 0x1450480af141e3ea413b8923001a369c3b1880f03e627fc7e0896a8087000c00280af141e00346d3804303c9001600282650002016c10c82e904ba000c006804b046e00fc096805f04220c240bf809303fa022e197808a81270f1c18d81ef17be10cc5e781dd1102220c4268c4d08ed017e09b800c80970014132800100b60864174825d0516000c00686c3165a3ea458d804b10ae20f442c8897110e024c10883091b6e025402f804901561dec9698561197102ae59683d9072102560068003000a016c174821904ca0004025809304ba2c6c5968fa910ae230c429832f072e1a7c110804f009a1ba409382af165e0c5c30985130bfe119421a815d15c5024e1978da704aa243c672847b1959016e002800d00b6008c11b405b800a0994000825d0516000c00686c31636012c02182110612016c88c82230af6213442c8857109e225c6db812d01260f643bd88f30c2a2f4c02640938002016c00282650446097458d9119109a0034001804b0086084418486c310ae225c6db812d110236c42198401028a354c110405b800a000c106804b801a00040fe82c706da2a12002c00d000a012c02d832f0506022e20b878b0155016e02d80048097022c02580048087369c4878ce50085022e00280010129012e1ee87f10c3a3f2c2748aff005b2c6c08d4005809600fc1ee800d0fe2184c548872b000a04040818173082a074a002c08b1f960f743f88a910a2e13a4002814f005a0a4450a408b80020f743f88a910a2e13a453a8a3d149617844af8aff0c4225cc204814c809714ac1ee800518ce14ac13c87d30632476a006c04b02de00fc00080030d3e022c145824904ba099408a800d04322bc40968093078a0f1c1ec81fd082e0cbc3328be914161d8c5648161034e0a4c088899281270004045825d009605bc124803f04ca0034096821915e2000c08a828b0d3e202404981fd082e19945f487631592069c4c981f90f9635bc1014093809605bc01f857b0636366c0ab81ef1b2a0d1c34d864e801b012c045816f00060454665865b001a0f141e381fd082e0cbc66283bd055a0ed48a58ac902ca071c14d871f02ce171c2e6807d08821a14340852e801b012c045824902de099432d8003001a07f420b832f198a037c5649041024608fc36686d10f9611ec5e781d50ba609c2006c0010096022c12e824902de00fc132857b0516000c34f831b1b362f7c0ab8d95179e0d1c13880e9020a0a04006408b809605bc01f809305ae0004025803f02de02544048e1d07ba042c3f886170c3a28d44978fcb15221dec2eb87e100b2220c5e48efd05da1f3c1a281ab09163c4c0458309072102567f68a3c8127012c0b7803f061a0254025816f07ba000c01f800102161fc430b8093125e3f2c5488417065e196c3958059104e0edc5649041024608fc368847b03aa17344c485cf06ca073a04ac04b02de0f7401f8001200628f2025c001009608dc5078a6f14ea253c0018a9307ba1fc400286131f962a44511872b0e660cbc02c8a430c2e18842ed87e10cb213fc04a8a511dfa03ac1768ebb130502562b481e104ae16e4855822b1b01016640984f3030e1dea025c00100061a7c025828b04ee092412e82fb04ca203402c823504310166000825d161e0a3c197863b080216a402c8271023a174c1bf8ebf0b95016613b800104ba2c3c20481bb01de025409e8059060e0f647b882b7069904f60dd83210a221e8c2118515171502566fb812d0f96154202cc1bb051601a43bd88f910b21cfc09e404b812a016404a821d1f96012c49f8a3b14923f04148421d800229a44a18a3d14960f7471e8ba317a21fbc3108973165a30940a6c091056e21346f19090812b00044918a07141238dc4ff8045161e10247e080a500f725ac3f08b2117f21c3444b807a80b308c402c8fcb009624fc51d89f112be0f7457f8fc1012a0c244b5823b16421ea2025cfcb0eca2c3c1ee8bd1152213a428b804b12d602945908bf918d2090a02cc2610462000c34f80051f96093449f8a3b14360f747e080a5029a01643f089db063a223c10e8de2849b3f2c1308b0f07ba2f4454884e90a2e012c4b580a517f2090e2458f2a8463000451e894300061a7c0528fed17a22a4413c861f13ba1ee46f1404b87ba2bfc58d87650346012c42d83090485012e0d1885b00961f2c18e86cd17f2304a113c0dd1e6208520f1c53f0e9613dc2ed8658810b14fc3a5808483c314ac2b485330c5a19420c2c40f20b9057631d85b881bb078402480dd030a193206ecfa90092057406e877b047621644079047044d037632480dc83c31cd418287ef056a360a0d6c74d0a65057639985610fda144c6f441558a7a098a0a2ce730fba12743748c0b0b6a184208dd11902160572088c515102d022e2c0808b0c82055474240eb8fe61f8444882ed06b21a6c208821d069102567e58fc1012a1dea008c0110c72004a06fcd0f022a19946cf409f961e097204ec7410efa1f02000c48f0001024e801802c80a72c3489f402d867a27fa000c00300022d441a0400f882a00b2000c00100061a7c3cd800f00a602740d68bd10c2e0afc0498a42813b056411b409387ba2f443f780930c3618747268f0f184a033445f88d50bae078c2b282b7135209ec513409387ba34cc5e88a9109d2088c61280cd0c36220406f85d680a7)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec80185a105624b343f683c501c203b407282b9120e1f846188018813f000401e80b70182246c006803f1332042c07c8a3b142628944e98fa31c7e2cac1e680e300b218740f780eb013e31a42eb855f109900f600080b7018203e4006803f1012040c70e803d019f185c2cf87ed089e1cac35f80cf0d7100f600080b70206003401f8127018a03e45098fa3188600f439585d101a5040e05b800d007e049c062810b0206185c2bd8331021f012c80186170fda0ae42bd80a50b42207c034887111a60504079410d80021d4c16582f0820700042e9800d0cb6040c3a989e8818302dc07c800d007e20240608999021a3874049810f0c2e16842cf90031f820ac496687ed01da0394227872b0572207c3f08f5110fe006427190a7073609f2087c10d016e0304049800d007e26642588a3b142628d44e983cd037a38fc7d18b2b02162bc402c861d12f60852086c001001a03e432d85cf18b6038c000800d0cb603e401f809f0206185c2bd9003078a1f4c08689068207040c006803f021628ec4978a131f460f341848b2b1d96016421986130a0a31a2081c0b7001a266401f40c1800202dc07c800d007e049c1d580ab018200f6000803f064e0e0c081810f20060f1401e410f80020c9c01f89e91f460f343e98db10e5617442008ff106ed030604980c0820700045098a150c2e400c4de8c0e815702ac00640f9816e003401f8eff0c2e2ef2066cb2b143903164a180c1902a28f205bc48f001902ae1af8000813f27a414389e4812312145788090813b468400040919bde0912042c81513a5005634e8a12801b00341248237051e027c042800d046e0a3c0fe8015046e099482982190af6092414580ef04223c3c0c2840d150a213442c8763022a024411088f3137610b421583030306175a048c001064e1bec2b98e8f02e21aec3e0846b045a0c4c1738121070902160068237051e07f400a800104ca1e6c11b824901de08442068a8516961d8c08a80e90cd61c8410c84f7165a021411082ff08e2412c4758efb016e262a006c00d01f20244006809d127e286c0588a68813b024400680150d3e02742038b0f1286033204ec927143a2c3c08580450812068a048c00d01f200340488a1b079a084a04ac3fd16c502463cd800d002a1a7c0488407079a02548018fa3165624bc0554091801a249c0928a12801b02440068a6f129e288c53a83cd16563e8c76581ef01d21ccc52880591dfa290c70e8621131e21ec44d84a903ee1f2c34d839f074a20fc0e280c11c8a24943d3400d8122003449f8a1b250629a476580e9149228ec2bc80c5168203c404487bc801b024400a869f01d2024c04e80cd142a472c50e8c250019027672d8c3681230054048809d144503ae2028d3a813b00041e68a43129e29bc3cd869f01d2211c0428e1d14a227e451987ef165614ec28b8621020e2a048438303056e10041358d83047e047c4f04091812224fc50d928314760f340748a49174610b404a8b2d0551024600080e90f36005434f8093108e02140758127019a307c50a91cb14262cb461280a50c8e19ec41e910b0121021600085730df61d040428e8f02e20a7435d846b00fa08b482a809b0c96058c00987b7013903be423800081d7246c07580cd880e0332075c9e5139e284450a8b2d184a01242428e3d12cd03a6295804681bf1c440be40cf84660b2a049c071125d016e27f908e808f310c0004015802a016c145824903fa08dc10b82190d260994174804706b1016e00a805b14de253c5288a2314ce1a4c59589311f9e3e8c70d8e1d14861f1c3108af503ce175c47e82410f5d016e02d809314bd03365878b2b012a3e8c055d0870a2e2a0202dc05b015502be595805f012a0b3c7d190530e6e216a02dc0150d262d6c70d89b900b628548e58a13014a03c202dc1a500b62cb43518095880e031202dc3cd080e2bfc4e340478f8e1a4c913832300de32ac206816b033d005602d821704921a4c132823703fa0a2c2068bf9051e0a940578f5308b20bbc00a857b030a1f1c0ff87ce802b09e404a8047002902be10b8249161e35cc3498bf9081a099484380af019a23c406740af8096085c12490870e56099414585a904f221ac04a829504e207640da81b90442184c09a82db17e601243e6818103d60e9a02dc05b14be299c049ca19127648f451c8b0f1656031430f811680b7016c5378a43129e288c0498b2b0e561cb4309861714ea09e400a829480b7016c055c93f14364a0c51d805f879a2cac062861f059e35cc5428aff180e10aa02dc5a90d262d6c4dc8bf900b6069402f868f079a0aca02fc1a51ec2017c395809518ee0a5204ac52b0b9e3714087823d0efa126424a92510241016e025869317f226e470d8b5b1ec216a4509805b034625ac05282791022271c3f087f30256273c0ec81b911961f3c0988007017a217a049c69320c21fb430b805f8d26386c3f687ef1ea60f5c57d84590bae052c254405b862a286c4938a2314321e6c043404b86720002021c09b002100160528003963603c2000c005000628040008a09015e283c58d8277124627fc10f800d814a38fc07840038002001450480af141e2c6c13b892313fe0294001822320060f7c08d4003800a000c4f1820d000a02bc5078001141209dc3b98bf5239a202c6d84003800a000c0218a010002) (ReplayFast.packedGroup 6 0x160412a915916ca107c083913b1329005e0258001053e008c10c803f0b02123c12e871110121b0c200806b22b2005c16940198096000414f880905161b0c25884b50422008c10c848f04ba0b4c1848cb90a7200642158fb7079205f413240198a72101400bc4031355005600080270006005412e8019044208dc0fe800d0d86057c1088033051e0c2476f8b4b030a023c44c8d6d002d00f6200880f0ec61822019c0010006009c006815f0422005412e8019046e07f4147827f01d22a146d88763078a05a40d6805a804f0034001801504ba00641108237042e07f4145826505de0a3c5428d7305561d8c10c802704220c2421881af0fb1009e000838104aa2d9417b917500aa0a140904019804e00340208018804f000c11b800d0152050a00cc003002a097410b823703fa3b7c145800d016e0844132828f1ae60c246d88b4b08623edc0d78859109a26ec3d684611972143c4e44015801a009c3cd8003046e07f400686c3042e0a3c00a8221150a35cc3b1826505de006447981850af62fcc92b89010bd20b8416c82dd006610ac1d3821116f61f2c06b8bcc8033003400181fd046e0a3c10b8015044209946b98a850f3600641748e1101c20004001823704322cb40fe8a8504420a3c00686c300ce240410882fd1c163b1c215820900920f14138838306c500660008763044216a413c827100aa006410886f1070235d48ac8b6504a611140e69156803301248b38ec7138d00560018237051e003400a90531f2e086200ac2750019000e025800d002a00f400c8059200648d4000800d000600f400c80590c2e1fb439592cf019a1ccc80182b90af60cc403f810e8033003400c8003007a09fc04f87ed0fde184c1e2805b8002016c023808301363c6400f825b065603fc1038199059a1c6c348868b0a96444204fc00d0032000c01e872b04fe020e0008327008e03a40b4809b19021b4c00f8efb0b160704333407f8162279458d83091e62088c08d405f8af203c202dc0010a5615a412f805b0b8900f6001800d004f1b9403f85291b46163a001c019001a000c01e8eff0c2e017c04180271f9e28e2041c04b053e3b5a02fc03d00063bfc30b8059925e027a01ec48f0006006401380c9000600640138fa30f3600343618b2b030a185c3f58c37080e35cc215854505b21612013ca111426362c50c401b96163232002ca251486009c51a4003803200fc00d8eff000a1cac76b8c8d0fde063401e805900be288c5098a151432472c7c4800280b3003400c801b007e3bfc0028067007b184c01f827f0a5615a431c85b10a4e0162002c01b007e00f4074809300be288c50e8a13142a28648e58f890009017e02f8a751f9e299a02fc0931f460f3402f8a61247a2cea02fc72d147a1b5c02f403d807e0064006803d00cf06c4000403d8ca600f202cc68d0d0e174c70a403d800245645b290b51555006e00c803d00361cac66d87ef00020f140bd83cd1422284c50c822f13ca03fc6238f6b18a21a5460a89ce803700343bc801b003205a200dc001001a00643bc852b0036476405f88de807b2d440064019801a006401e8001007e1ba43c581711a9242bc36c8da30936125c27c403d801a006402c8083043600f43f6872b1532113c0334083801a020c00c4059801a0064020c0010dd2011c04d825b045a42bc6a782068033012c0068019002b00fc14f8fa3002900660208019001a3bfc054803c808301040608c8d015e01643f687ef031a3e8c5098a15239638fc00140af803202bc50e40c18032003405b80411f8a0f3404980af0e5a074491e8a66815f006453a8a6114961b5c05740418082003205bc1df0001025e04b8c42813f290c04f8a12815704fc53a409f816228f200cc48f003101fe8c3800080cf167c9654051800215cc37785dd071a014441690630512125c03380fb0225019e58691350025006600c800c80b33e8c511401980323e5c3bc8275007a1fb4395807e807b185c0688a428033000412a83810c010036000800d007e02dc00c824904ba016401e821900ce08841328153042e045419387d30ba2034c1658dc10601019e000801900b209c401e8219001a00fc2c080b704ba09240fe828b096206f457882650156027c10b8067042208cc3198703054203845f040678612019c0c9403d803202dc00680c10002099401e832701c60b2c0fa40c18032016413880b704ba07f4006803f0962099405580c104ca000401f857b0cb6173c62d87d3022a3adc1168efb0d76113c26384cf0b3e168c0ea861301c2048c3449153120d0306025803f0af6092414582170d260b043e380a10f9e3d4c4fa81968157054430c83cb031d016600c8249001a00fc02c82190b0202ac110853b020e030408a8001007e0c9c1c18c430ba2034c83c40c18002092416f832707062e4a055c0010032016410c80b7001a09240fe825d051600fc258826515e2027c10b83ab025e084204fc04b15e2160434982bb0f8e0d64191819b00c60f2c92b81ef0291016605b800d003202ac132810d007b012c124821705de02847a94019800202dc006803f101203e406080191c3a033c00688090032387401e80b70182246c01f8999021628ec5098a25146a274c7d18e3f16560f34242853b15e201640f78f370c550066000803d016e246c006803f1332042c07c809f0c2e)) (q (ReplayFast.packedGroup 6 0x105408087ed0c26016c02140178006010400b801d020d005e02080170d390106001807f00060104037801d813e006420b837901e22b242698be924fe19bc06a8195003901be05080418082005c04a8005007e0b8c15e8b8d00de027435e86f90a5a054c07d406f802e001415e809505c61fbc7d68579171a29d45348a610bc201bc1ef89be808301cc04a8003013e010407180730143005c002869d057901ce001809f002e034a020c03f0082098404a800505c60af45c68005007e02541718fc1002e1fbc7d6857900060e5c388809d0d7a1be40738693168601cc1ac81ed01e5027600b80938fde3eb42bc806f16360f7c33d40418006027c00b8095000a29d44a18a6914961fbc1e283df07c2044459686a314c1005e00b80410e5602540018019022a140c05080c50e6a024c6358c670ba23fc2049c1070c2e025410d87f101260272083c0c5012a28d451d91dd14850316002812701890286001804100ff078c08a401780821cac001809f002e01fa020c72b00060284020801918d6105c0788ac916123fc2020c041012a001401f82e3057a49b45c685790bc2029459681030e6a2c6c33d410394c229a439c89be81430014001809f19b20254050804101c7105c0e1811f229604840094041800a336404a812705c649b431f80410e5a315452f40a1802e02540028003007e0b8c05086130a7e14cc60780c101c2041a050c05b01363d3400840958006027c0508003000a025402b40d396060442050c32d019900b6111802c80ff01fc087810301a6038a04ac0950219015e13c85d3000a000c04f8019020a02540668dbb023a02840078057082e2d8c0a3803901c2172c25282f50579048e04f872b03c20a6c04b826682031cac0804121882a03c204ec1270b42062403487e111a621bc0a0809c81f727d495f40d38d7e47fc236907501f5001624780048003034c000411f833a000208dc15f0001046677d8000822f2fdc00041158b1a0002050c2f30001012e02580a08227012c14f402180420002088d23b0001035606a8000821f0eac000410797760002081d12f000103ee07d800081ff198400040f7809603da07cc3c1000103ce02584dc81e33e9c00040eba31a0002071cc2d0001035e7af800081a3456400040cf99260002066cc650001032602588b4818341c400040bf80960c92058c35b000102be1ae8000813f0ca4000409d809603ca04bc3e900010206116800080ff08cc0004067844a000201ac381000100661c18000802f0e340004005800600140338083002e08dc00c81590002005c0018329000a020400c8265010615ec2e98057046e163401a84cd0eaa03846ec8efa802f1e6c0938017129e01fc0438004802f000c002801700cf00043728329070616346eb875500ce176200bc001010600640018329000a02043cd8127070616343aa8017099a07ec632800f202e080478e408980020e0c04b405980b20002043c0010006078c2c640838002000c02cc05901362e92040c001071a027203bc0010e823e7c0b890988033001400c800280a714cc03b40198002430c2c640058032001411b805300ae09941108217024e020411182f501c200d42e982190bc2414c31f8f69081239444c5408184ca09e4174808917e5014e00282170032084411b84b1024e000c1cb8053012a09241748219184a1a4c5a0806f109a215c3e7884f009a02040448f690186262a040c04b043209941458081183202f422c85c110ce07b4136403580020e0c0a38107023a3da410c40159476088c0434005810600643cd809f000a299c5198d8b148500160008127000602bc00a86c3006a1fc41e282e500090056000838300060ca400a85d3099a36ec08e82f3001e00e42e5867315a22b52057c0010706000c194861701521b0c0028c65023a0bcc007825b1bea2622041c09f00321e6c093800300a602540418015824e02a414688150fe2005451c8a3b07be102c043409580020e0c1948c651b76047400780948153185c30d892f13d228e451d8e611e6a068a04fc0030146016408c809b0b120722029c05300010226001861300ef016404d8076810f0f8435140538dde014c033c4151f4d0156001805500b2026a00cc003004a006411b8087000209942bd875300ce086431f8296810f0b140004019804a1e6c093801901060004001879b024e1d4c0338016803300943cd81270032020e4a7807f902a290a00cc01904c21e6c0938b5b102a28e451d82231f1206da01ac57b0069009600180010652253405180590a66026c012801109ee2c8a035c5690f09019e000838d0de235941758b6480b30004051805880b70004112833480ab000c051866f00a901661518da520e21d14336405580aa000400180a3168e100420a8811002618ec0e440558002000c1e290710fe21d14309870880a3290c51c80871475006e00d894280832e3440a40358b3e00ac40a40278a7e1624277838a80471e3427e895c803300043898cdb00a1005e0498815037e28ea00ac811006a18fc51a400d84421604626821104ba0c2413883011bde01246f981e91d8e2b0a001c015000607f4006804b007e202414586c3053e0064110802304321604247825d0e22005c013821105a636c41848cb907960f242188561103e01a444389030eee00ce04482e11be60772013c001007e) (ReplayFast.packedGroup 6 0x3d3402d81f1001e00e475b8b6f0efa004c23d856b04de173200ac00b04ca15ec0028271042e0a2c17782f524ae03943d6822880231004068400b802a00140058011007e2024361801d006224bc4e98a3d0fde0f841ef810b0ef623f400d89e91972307429c877701fa4afa00dc7ef078a000c0ba80030f1606a200ac48f0023009400a801b002200745218a3900fe28f2008c0030016004403687ee8023000c005872b020201d40b98415158a31f41e2809b00221fc2012c00b002a009413f80328023184c008403b813e019c127910280670954001809f000a00d406884151e9a004c05b9165255a0b342a491c8804b002c001809f006a09547a6800f1abe004a00ac79b00161b0c00280151236009400e8085148628e44f480f51f12088c51a8f97144a0124836803b0fda1fbc30d877b0fc2220c43780f7084a10a44078033120100ee39b804903ce1f8446b886f1f2a03dc3538d83084e2432012c00b00061de44018052802b2d44005c025002a00fc005800516b600c43f687ef0c36187430b8a3d13a628e451d89e907be27d47a98cb905aa1dec3f092bf096e216443781d901ed00c600e8cd8804b123c00ac015004a007415e402b9bde160400183970de63da431f8d2f1682102408484d5087624d445684e700ca186c0ad4025800a005409c800b004a0b8c5ad82bd0af248dc01589f914ce29bc9368a751cc2343406f8cb88057001409c800b246e2d6c0158a6913e238fc06e805c805748dc612802b1f12017a015ce3d13de298492a8309008a089a012c003013e14ac0f085690246025c14d87ed0c26099c12b806b0062064200ac00b000a0054041821b004a007449789d3147228ec4f48a351ec200ac0534025800a002c52189f914ce253c53789e114a2185c60c8c0f0d26118422c80ed01ca20a435589171d3a2bc40f38858802b002c5ad802500561fb43f882b9003a290c00a8a38805702a45e140258006028c0f08097053603e200cc00513f2278452880911465002e005803f003200762bd861700060e5c3f8859f07c20f7c01590010fda1454034881f11a621fc7e6843902a90066005848f007e0984001892f147a336451c8a8b1476042c63786ab0c3a0b543f78e1b13ea0f142eb80f3109a07b40d387cf159206a410d400b8032002c17182bd004a185c00e4025857a48dc2bc8b5b0fda1fc493692d305722cb45a0896b00be2ce4081401d8006016c04d80350c26064431d80111856104c1288cf6801700645ad82610f360144012800516b6000c1cb821b0c2e40048018017010a02941ef859f0fda039428a8521150201a440f800b1e6e312c469887f04c6150400e40278016139c7e64019800a00645ad8139057a000c04f8035001e3d340098531004e185c2bd90030fda3ac45e282b924da145411185d7071e040a013c0351e9a095c30981230fd9006600c879b04c2000c04f803516b60144800900301c20f14057401d89ce09f200cc003014614ac04f8035001e19bc0598012802f292407a8a6e800b005c0028003004e006408a803b05a600f400e82fb0242010a01ec7630006045400b8005013e00fc07482fb01121ba43a581688077005c00c80030236043c1248221007600740828237016a086201dc027002e006408d8249000a0974087822115ca098401f80e9046e086406d86708033006400b8003013e00ec00e823700ae00f201dc017042e009c002825d024e00fc11b80e9043209941748b4116362cb442b883d10a6225c470803b04220b4c1848cb905923ecc6db804d17e63dac0c5862680770064001809f04c2016c01d825502423d3419982c28077009c00b800505f609244d08adf03d2091a013c019002e000c04f8027003a08dc01d803d843218fc0d088108077005c0018005004e007411b801904ba027c0668dbb001e100458782491bea00f2013c087000a005c12e828b00060e5c10b8265004e00742bd82370076084488c83091636088c42687ad0c323edc5f98401009e03fc10c403b802e000c002801d046e041410c863f00de0962013c017000a099410b825d0516049c01f8237004e08441848b1b01d2086417485e1165a215c42688530f5a495c22f86a715dd009e00b803f046e0014132821704ba0a2c13080e904320ba42f08b2d1636215c42688970f5a495c17786a102f21f3c17d824903e2268200bc041004e000c00e85930006005c090803b022a010e03c8f19008500ee01380c5008200ec34e863f171a28e4039807f817227a2039c01700df3104068403b804e031404a8a47007628d2020c72b002e0014001811302420104037926c8083000c00b81210e560104037c115008701d46408d39002501060018017024201043968027012a001466c8a47190218fc3054041818a009e0018017013e00640908041008e045404d808101ae096c80b80b102760eb401340418006005c0908019008200fc04a809f020201bc03980430d7a14b4528894f1c3a0c243d587ef0e223cbc1e28f6b01c202ba021c07300de01040218095148e24cc4f58c6f0612187c3108f89183a32e458d876b076225ac0d9407380de010449789e914721fb43f78f8909562bea037c041007e0254002812714ea28f44f9894314961fb45d187ef0c420f7c2f0805f103e25ac59682fd174d010e5c680928083005c00180d10826))) (q (q (ReplayFast.packedGroup 5 0x1f5c7e64013800a2784003800303c6030408b89f9061200442008413082a10c400981d90bb6270c39580368023030404f8010802f003c00a80710016006400b8f0f0c2e400c34e86f31d620ae428a896a8033292453480a50bc22e8c5968b1b1c7e373200bc071014a309400b8fc1008a1d9403d8b0e802f3094052800300e2001c04f8a4b00be078c15383df018201f43f7816d1e8e421a00aca43000e003c001800b000a027c51e8a3b13a628d4587802b0802078c0608011958a0eec0b69020801f001c004c0050006027c00487d30e963adc06080cf01d60da4505400b8022001c077800f00161e6c0018a6f00b2006430b86fb18363ac2008c00f001601c43cd80a500aa185c801869d002e3c3c1118eb10572309442685150bad003e003800b0e8200140018a3b1486274c51a8c251c7a016400183971daa414c7b485810c7e1d8c0848e791269002e0038741000600260748c671d6e075c00f8119041e41d2003c00f000e000c04f878b001214c4099400980160994003800904ba0014138803f042e0b04007800300221b0c00a880905160e5c4bd801b0e621e944d582d1082e026200dc25d0516175c064884d0cf20b44200809880230014138803f0006027c74e820b0431003e005800700120974002827104ca092401f8217002a0a2c008800f04322bc40a9808d0ed2032a00ac57b0f290046005821704ca001c004825d0492003c008804b13e90046005800700120974132801b0b5200fc40482170516000c1cb884d10b2004400a80630962032a00dc21700960b52008c83d040a08e443f86190175003e01f800504e2000c0d38e9d1592112c10c4009891e001e0058265000a09c411b82170516001c12e8b1b0012088c2bd91190582213442c801509621e5405640098006027c005800504e2085c1328007001208dc12e8b1b0516003c10883090022086417485e1165a213446e801b0f5a32e47d9862717e602b200dc1db1f5a10ca008c1e1012e0a6c0118468801f000c11b80110076203c408809b0ec618ec0c88533012e0a6c4ae859d01f1002612e82370516092417d869316da2fe4125823f00c2100401481db01da0be40984007801609940028271046e085c14580030f3601642bd82c1000e03d412482190ef23e5c11082ef24ae00241088e831f2a11ec46b86e303961dea004c00b000e2d441244007801609940028271042e000c02c82c10af608dc11183970d2626e45fc808f109621643e78899119a234c00d8219001e084400380bf0af6002405e80c3018e139c2d082f5026217d430985cf0ae600ba00dc003072e414c0bb8f68801f0984001809f006a) (ReplayFast.packedGroup 3 0x13c76a84b1001900460058249000e004c12e824b080208dc0018009043247740f180108027002c0038237000603bc004821900b23b540ac87630df615cc03b400b800a001c005891b0d3e000c1cb8009002a278452880130b0241b4521861720061a748008eb107be1cac96980e5089e175c5408521153221ec5e48481004d004e003801300150056003800b00121b0c0098015002e02aa00ac005123641b400a401782361b943bc83f91d1e0e5436c40159c7e00b2009c003001f011c04d825b01d5002e007801500e2002c0018397002e29bc5288e1d14ea02947e08e3f0bae1dec43d8bc90026185c8008af11d62)) (q (ReplayFast.packedGroup 1 0x45c1b88129055900066338417013e19940008ff117d20dfc564802101b1002e008800b04ca08dc003801704ba001408d86c300060e5c004800f0432) (ReplayFast.packedGroup 0 0xb0006022c005803f000e00140018c6700121744000874b0182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2432431 : (runProg 6 (evenMask 217) (s2432431,get4 s2432431 0) p2432431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h91 h106 h112 h113 h117 h122 h123 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2432431 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3207 u122 122) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z4053,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2313⟩,⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,Z994,Z1751,(R u112 Z2473 112)⟩,⟨⟨(R Z469 u106 106),Z3824,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u32 Z1172 32),(R Z1900 u69 69),Z2688⟩,⟨⟨(R u6 Z642 6),Z3968,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1403 91),(R u57 Z2076 57),Z2837⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3259 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,Z4088,Z871,Z871⟩,(R Z1584 u96 96),Z2348⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u117 Z1045 117),Z1784,Z2547⟩,⟨⟨(R u91 Z516 91),Z3906,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u57 Z1234 57),(R u70 Z1941 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3988,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,(R Z4121 u106 106),Z899,Z899⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨(R u1 Z379 1),Z3633,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2593 u122 122)⟩,⟨⟨Z570,Z3928,Z570,Z570⟩,Z1286,(R u7 Z1976 7),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z717 71),Z4010,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2214,Z2908⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3382,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z4149,Z951,Z951⟩,Z1710,(R u112 Z2418 112)⟩,⟨⟨Z421,Z3746,Z421,Z421⟩,(R u7 Z1129 7),Z1851,(R Z2645 u123 123)⟩,⟨⟨(R Z605 u5 5),Z3946,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1320 u122 122),Z2023,Z2805⟩,⟨⟨(R u112 Z772 112),Z4031,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1497 32),Z2269,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z4059,Z845,Z845⟩,(R u32 Z1543 32),(R Z2323 u125 125)⟩,⟨⟨(R u7 Z295 7),Z3475,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1001,Z1760,(R u112 Z2483 112)⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,(R u32 Z1181 32),(R u6 Z1914 6),Z2692⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1410 91),(R u57 Z2083 57),Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3292,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4104,Z876,Z876⟩,(R u32 Z1601 32),(R Z2355 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1060 6),Z1795,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z528,Z3912,Z528,Z528⟩,(R u121 Z1249 121),(R u70 Z1949 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z3994 u106 106),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1455,Z2170,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z161,Z3324,Z161,Z161⟩,⟨(R Z924 u27 27),Z4126,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1681 65),Z2401⟩,⟨⟨(R u1 Z386 1),Z3644,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),Z1829,Z2613⟩,⟨⟨Z578,Z3934,Z578,Z578⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u71 Z1991 71),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z726 71),Z4014,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),(R Z2220 u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4154,Z963,Z963⟩,Z1720,Z2422⟩,⟨⟨Z431,Z3754,Z431,Z431⟩,(R u71 Z1144 71),(R (R Z1876 u5 5) u53 53),Z2676⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,(R u91 Z1353 91),Z2043,Z2813⟩,⟨⟨(R u1 Z795 1),(R Z4037 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2280,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z4078,Z854,Z854⟩,(R Z1560 u27 27),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1027 u5 5) u53 53),Z1771,(R u112 Z2487 112)⟩,⟨⟨(R Z500 u27 27),Z3898,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1202,(R u6 Z1921 6),Z2696⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u121 Z2107 121),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3298 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z4111,Z884,Z884⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3560,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1799,Z2579⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z3918 u106 106),(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),Z1958,Z2766⟩,⟨⟨(R u7 Z697 7),Z3998,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2891⟩⟩,⟨⟨⟨Z187,Z3352,Z187,Z187⟩,⟨(R u91 Z929 91),Z4131,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1695,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,Z1839,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z3938,Z590,Z590⟩,Z1297,(R u71 Z1999 71),(R u117 Z2788 117)⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R u112 Z2255 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3417,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4162,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,(R Z1741 u106 106),Z2434⟩,⟨⟨Z440,Z3810,Z440,Z440⟩,(R u71 Z1152 71),(R u117 Z1881 117),Z2680⟩,⟨⟨Z619,(R Z3958 u106 106),Z619,Z619⟩,(R u91 Z1360 91),(R u112 Z2051 112),Z2824⟩,⟨⟨(R u1 Z806 1),Z4042,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z4083,Z863,Z863⟩,Z1575,Z2336⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u117 Z1037 117),Z1777,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z506 91),Z3902,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1216,(R Z1926 u166 166),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,Z2124,Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u112 Z3307 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,(R Z4116 u106 106),Z894,Z894⟩,(R u1 Z1647 1),(R Z2380 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3611,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z554,Z3922,Z554,Z554⟩,Z1269,(R u7 Z1968 7),Z2771⟩,⟨⟨(R u7 Z704 7),Z4004,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2197,Z2902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4137,Z937,Z937⟩,Z1701,(R u112 Z2413 112)⟩,⟨⟨(R u65 Z409 65),Z3691,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1120 7),Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z599,Z3942,Z599,Z599⟩,Z1316,(R u71 Z2004 71),Z2793⟩,⟨⟨(R u32 Z745 32),Z4025,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),Z2259,Z3096⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3427,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z4166,Z987,Z987⟩,(R Z1745 u106 106),(R u112 Z2469 112)⟩,⟨⟨Z448,Z3817,Z448,Z448⟩,Z1158,Z1889,Z2684⟩,⟨⟨(R Z628 u69 69),Z3962,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2067 57),(R u117 Z2833 117)⟩,⟨⟨(R Z814 u145 145),Z4047,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1529 u96 96),Z2304,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3208 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z4054,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1536 32),Z2315⟩,⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,Z995,Z1752,(R u112 Z2475 112)⟩,⟨⟨(R Z471 u106 106),Z3825,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u32 Z1174 32),Z1905,Z2689⟩,⟨⟨(R u6 Z644 6),Z3971,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1404 91),(R u57 Z2078 57),Z2838⟩⟩,⟨⟨⟨Z35,(R (R Z3260 u123 123) u125 125),Z35,Z35⟩,⟨Z872,Z4089,Z872,Z872⟩,(R u32 Z1589 32),(R Z2351 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u117 Z1048 117),Z1786,Z2548⟩,⟨⟨(R u91 Z519 91),Z3907,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1235 57),(R u70 Z1944 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3991,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,(R Z4122 u106 106),Z902,Z902⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨(R u1 Z382 1),Z3635,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1826,Z2594⟩,⟨⟨Z574,Z3931,Z574,Z574⟩,(R (R Z1290 u28 28) u154 154),(R u7 Z1977 7),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R Z2217 u123 123),Z2909⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z4150,Z952,Z952⟩,Z1715,Z2419⟩,⟨⟨Z424,Z3749,Z424,Z424⟩,(R u7 Z1130 7),Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3947,Z607,Z607⟩,(R Z1321 u122 122),(R Z2033 u48 48),Z2806⟩,⟨⟨(R u112 Z778 112),Z4032,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1499,(R Z2273 u106 106),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z4060,Z847,Z847⟩,(R u32 Z1544 32),(R Z2325 u125 125)⟩,⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1002,Z1763,(R u112 Z2484 112)⟩,⟨⟨Z481,Z3895,Z481,Z481⟩,Z1186,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u6 Z651 6),Z3975,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1411 91),(R u121 Z2102 121),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3293 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z4106,Z878,Z878⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3553,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1063 6),Z1796,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z529,Z3915,Z529,Z529⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2753⟩,⟨⟨(R u7 Z691 7),Z3995,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,Z2181,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z162,Z3327,Z162,Z162⟩,⟨Z925,Z4128,Z925,Z925⟩,(R u65 Z1684 65),(R Z2404 u48 48)⟩,⟨⟨(R Z391 u137 137),Z3645,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1102 70),Z1831,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z579,Z3935,Z579,Z579⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z727 71),Z4015,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),(R Z2221 u123 123),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4155,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1722,Z2424⟩,⟨⟨Z433,Z3756,Z433,Z433⟩,(R u71 Z1146 71),(R (R Z1878 u5 5) u53 53),Z2677⟩,⟨⟨Z613,Z3955,Z613,Z613⟩,(R u91 Z1354 91),(R u112 Z2045 112),Z2814⟩,⟨⟨(R u1 Z798 1),Z4038,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2283,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,(R Z4079 u106 106),Z856,Z856⟩,(R u91 Z1571 91),Z2329⟩,⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1028 u5 5) u53 53),Z1772,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3899,Z501,Z501⟩,(R Z1210 u96 96),(R u6 Z1923 6),Z2697⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u121 Z2109 121),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3301,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z4112,Z886,Z886⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3599,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1800,Z2580⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3919,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1962 7),Z2767⟩,⟨⟨(R u7 Z700 7),Z4001,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2896⟩⟩,⟨⟨⟨Z188,Z3353,Z188,Z188⟩,⟨Z931,Z4133,Z931,Z931⟩,Z1696,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z403 65),Z3670,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1113 7),Z1840,Z2627⟩,⟨⟨Z592,Z3939,Z592,Z592⟩,Z1300,(R u71 Z2000 71),Z2790⟩,⟨⟨Z735,(R Z4021 u106 106),Z735,Z735⟩,Z1488,(R u112 Z2256 112),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3422,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4163,Z979,Z979⟩,Z1742,(R u112 Z2462 112)⟩,⟨⟨Z442,Z3811,Z442,Z442⟩,(R u71 Z1153 71),Z1883,Z2681⟩,⟨⟨Z622,Z3959,Z622,Z622⟩,(R u91 Z1365 91),(R u112 Z2054 112),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z808 1),Z4044,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,(R (R Z2301 u61 61) u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z4084,Z866,Z866⟩,Z1576,Z2337⟩,⟨⟨(R u71 Z310 71),Z3517,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u117 Z1039 117),Z1778,(R u57 Z2503 57)⟩,⟨⟨Z507,Z3903,Z507,Z507⟩,(R u57 Z1223 57),(R u70 Z1935 70),(R u117 Z2730 117)⟩,⟨⟨(R u70 Z673 70),Z3983,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,Z2126,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3312 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,(R Z4117 u106 106),Z896,Z896⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R u1 Z373 1),Z3612,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),(R (R Z1821 u44 44) u164 164),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z556,Z3925,Z556,Z556⟩,Z1274,(R u7 Z1971 7),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z706 7),Z4007,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),Z2200,Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z939 91),Z4138,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1704,(R u112 Z2414 112)⟩,⟨⟨(R u65 Z411 65),Z3696,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3943,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),Z2005,Z2794⟩,⟨⟨(R u32 Z751 32),Z4026,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),(R u112 Z2266 112),Z3097⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z4167,Z989,Z989⟩,Z1746,(R u112 Z2470 112)⟩,⟨⟨Z450,Z3818,Z450,Z450⟩,Z1163,(R u117 Z1890 117),Z2685⟩,⟨⟨Z633,Z3965,Z633,Z633⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2070 57),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1530 u96 96),Z2307,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3209 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z4056,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1537 32),Z2317⟩,⟨⟨(R u7 Z292 7),Z3471,(R u7 Z292 7),(R u7 Z292 7)⟩,Z998,Z1754,(R u112 Z2478 112)⟩,⟨⟨(R Z472 u106 106),Z3854,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1176,(R u6 Z1909 6),Z2690⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1405 91),(R u57 Z2080 57),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3262 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,(R Z4102 u106 106),Z873,Z873⟩,(R u32 Z1590 32),(R Z2352 u48 48)⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,(R Z1051 u69 69),Z1789,Z2551⟩,⟨⟨Z522,Z3908,Z522,Z522⟩,(R Z1237 u27 27),(R u70 Z1946 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z682,Z3992,Z682,Z682⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z4123,Z905,Z905⟩,(R u65 Z1675 65),Z2398⟩,⟨⟨(R u1 Z383 1),Z3641,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1827,Z2606⟩,⟨⟨Z575,Z3932,Z575,Z575⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u7 Z1978 7),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2218,Z2910⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z4151,Z954,Z954⟩,Z1716,Z2420⟩,⟨⟨Z425,Z3750,Z425,Z425⟩,(R u71 Z1139 71),Z1863,Z2674⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,(R u91 Z1350 91),(R Z2035 u48 48),Z2811⟩,⟨⟨(R Z786 u96 96),Z4034,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1500,Z2276,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z4061,Z849,Z849⟩,Z1549,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1003,Z1768,(R u112 Z2485 112)⟩,⟨⟨Z487,Z3896,Z487,Z487⟩,Z1193,(R u6 Z1918 6),Z2694⟩,⟨⟨(R u6 Z653 6),Z3976,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u121 Z2104 121),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3295,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z4107,Z880,Z880⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3555,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1797,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2764⟩,⟨⟨(R u7 Z694 7),Z3996,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,Z2188,Z2886⟩⟩,⟨⟨⟨Z163,Z3328,Z163,Z163⟩,⟨(R u91 Z926 91),Z4129,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1687 u113 113),(R Z2406 u48 48)⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),Z1833,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z580,Z3936,Z580,Z580⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u71 Z1994 71),(R u117 Z2786 117)⟩,⟨⟨(R u71 Z729 71),Z4016,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),(R Z2222 u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3413,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4156,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1725,Z2425⟩,⟨⟨Z434,Z3757,Z434,Z434⟩,(R u71 Z1148 71),Z1879,Z2678⟩,⟨⟨Z616,Z3956,Z616,Z616⟩,(R u91 Z1356 91),(R u112 Z2048 112),Z2815⟩,⟨⟨(R u1 Z800 1),Z4039,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2289,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z4080,Z858,Z858⟩,(R u91 Z1572 91),Z2334⟩,⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u117 Z1034 117),Z1774,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z503 91),Z3900,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1213 u96 96),(R u6 Z1924 6),Z2698⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),(R Z2112 u106 106),Z2849⟩⟩,⟨⟨⟨Z88,(R u112 Z3302 112),Z88,Z88⟩,⟨Z889,(R Z4113 u106 106),Z889,Z889⟩,Z1640,(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3602,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1806,Z2583⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3920,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R u121 Z1260 121),(R u7 Z1965 7),Z2768⟩,⟨⟨(R u7 Z701 7),Z4002,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1465,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2897⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨(R u91 Z933 91),Z4134,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1698,(R u112 Z2411 112)⟩,⟨⟨(R u65 Z405 65),Z3689,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),Z1842,Z2630⟩,⟨⟨Z593,Z3940,Z593,Z593⟩,Z1306,(R u71 Z2002 71),Z2791⟩,⟨⟨Z739,Z4022,Z739,Z739⟩,Z1490,Z2257,Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3424,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z4164,Z981,Z981⟩,(R Z1743 u106 106),(R u112 Z2467 112)⟩,⟨⟨Z443,Z3813,Z443,Z443⟩,(R u71 Z1155 71),(R u117 Z1884 117),Z2682⟩,⟨⟨Z625,Z3960,Z625,Z625⟩,(R u91 Z1369 91),Z2060,(R Z2830 u53 53)⟩,⟨⟨(R u1 Z809 1),Z4045,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1526,(R (R Z2302 u61 61) u173 173),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4086,Z868,Z868⟩,(R u91 Z1578 91),Z2339⟩,⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1041,Z1780,(R Z2511 u53 53)⟩,⟨⟨(R u91 Z510 91),Z3904,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1225 57),(R u70 Z1938 70),(R u117 Z2736 117)⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1449 u157 157),Z2135,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z4119 u106 106),Z897,Z897⟩,(R u1 Z1656 1),Z2393⟩,⟨⟨(R u1 Z376 1),Z3613,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z563,Z3926,Z563,Z563⟩,Z1275,(R u7 Z1973 7),(R Z2777 u53 53)⟩,⟨⟨(R Z709 u143 143),Z4008,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1477 u125 125),Z2209,Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z942 91),Z4139,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1705,(R u112 Z2415 112)⟩,⟨⟨(R u65 Z412 65),Z3742,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),Z1849,(R Z2643 u113 113)⟩,⟨⟨(R Z602 u5 5),Z3944,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),Z2011,Z2796⟩,⟨⟨(R Z761 u48 48),Z4028,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1494 32),(R u112 Z2267 112),Z3098⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z990,Z1748,(R u112 Z2471 112)⟩,⟨⟨Z453,Z3820,Z453,Z453⟩,(R u32 Z1168 32),(R u117 Z1892 117),Z2686⟩,⟨⟨(R u6 Z638 6),Z3966,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2072 57),(R u117 Z2835 117)⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1531 u96 96),Z2309,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3210 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z840 u113 113),Z4057,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u32 Z1538 32),Z2320⟩,⟨⟨(R u7 Z294 7),Z3472,(R u7 Z294 7),(R u7 Z294 7)⟩,Z999,Z1758,(R u112 Z2482 112)⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,(R u32 Z1178 32),(R u6 Z1912 6),Z2691⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1409 91),(R u57 Z2081 57),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z4103,Z875,Z875⟩,(R u32 Z1595 32),(R Z2353 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,Z1794,Z2560⟩,⟨⟨Z527,Z3911,Z527,Z527⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1947 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z686,(R Z3993 u106 106),Z686,Z686⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3322,Z141,Z141⟩,⟨(R Z919 u27 27),Z4125,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨(R u1 Z385 1),Z3642,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1099 70),Z1828,Z2607⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u71 Z1988 71),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z723 71),Z4013,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),(R Z2219 u123 123),Z2911⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z4152,Z957,Z957⟩,Z1718,Z2421⟩,⟨⟨Z428,Z3753,Z428,Z428⟩,(R u71 Z1142 71),(R (R Z1875 u5 5) u53 53),Z2675⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,(R u91 Z1351 91),(R u112 Z2042 112),Z2812⟩,⟨⟨Z792,Z4036,Z792,Z792⟩,Z1506,Z2278,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z852,Z4062,Z852,Z852⟩,Z1550,(R Z2327 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1004,Z1769,(R u112 Z2486 112)⟩,⟨⟨(R Z495 u27 27),Z3897,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1196,(R u6 Z1920 6),Z2695⟩,⟨⟨(R Z656 u142 142),Z3977,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1416,(R u121 Z2106 121),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u112 Z3296 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z4109,Z882,Z882⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3557,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1798,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z538,(R Z3917 u106 106),Z538,Z538⟩,(R u121 (R u91 Z1255 91) 121),Z1952,Z2765⟩,⟨⟨(R u7 Z695 7),Z3997,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1459,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2890⟩⟩,⟨⟨⟨Z164,Z3351,Z164,Z164⟩,⟨Z928,Z4130,Z928,Z928⟩,Z1693,(R Z2407 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,Z1837,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z586,Z3937,Z586,Z586⟩,Z1296,(R u71 Z1997 71),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z730 71),Z4018,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R u112 Z2254 112),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3415,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4157,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1731,Z2427⟩,⟨⟨Z437,Z3769,Z437,Z437⟩,(R u71 Z1150 71),Z1880,Z2679⟩,⟨⟨Z618,(R Z3957 u106 106),Z618,Z618⟩,(R u91 Z1359 91),Z2049,Z2823⟩,⟨⟨(R u1 Z802 1),Z4041,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3245,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z4081,Z860,Z860⟩,(R u91 Z1573 91),Z2335⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1035,Z1775,(R u57 Z2497 57)⟩,⟨⟨Z504,Z3901,Z504,Z504⟩,(R Z1214 u96 96),(R u6 Z1925 6),Z2699⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2122,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3304 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,(R Z4114 u106 106),Z892,Z892⟩,(R u1 Z1644 1),(R u112 Z2371 112)⟩,⟨⟨Z368,Z3606,Z368,Z368⟩,(R u6 Z1076 6),Z1812,Z2586⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3921,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u121 Z1261 121),(R u7 Z1967 7),Z2770⟩,⟨⟨(R u7 Z703 7),Z4003,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R (R Z2196 u59 59) u171 171),Z2900⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨(R u91 Z935 91),Z4136,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1699,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z408 65),Z3690,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),Z1846,Z2639⟩,⟨⟨Z596,Z3941,Z596,Z596⟩,Z1312,(R u71 Z2003 71),Z2792⟩,⟨⟨(R u32 Z742 32),Z4023,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1491,Z2258,Z3095⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4165,Z986,Z986⟩,(R Z1744 u106 106),(R u112 Z2468 112)⟩,⟨⟨Z446,Z3816,Z446,Z446⟩,(R u71 Z1156 71),(R u117 Z1886 117),Z2683⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1370 91) u123 123),Z2064,(R Z2832 u53 53)⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1528 u96 96),Z2303,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3258 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z4087,Z870,Z870⟩,(R u91 Z1579 91),Z2346⟩,⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u117 Z1043 117),Z1783,Z2541⟩,⟨⟨(R u91 Z512 91),Z3905,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1226 57),(R u70 Z1940 70),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z676 70),Z3987,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,(R Z4120 u106 106),Z898,Z898⟩,(R Z1661 u161 161),Z2394⟩,⟨⟨(R u1 Z377 1),Z3632,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z569,Z3927,Z569,Z569⟩,Z1277,(R u7 Z1974 7),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z714 71),Z4009,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2211,Z2907⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,Z4147,Z947,Z947⟩,Z1707,(R u112 Z2416 112)⟩,⟨⟨Z417,Z3743,Z417,Z417⟩,(R u7 Z1127 7),Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z604 u5 5),Z3945,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1319 u122 122),Z2017,Z2797⟩,⟨⟨(R u112 Z769 112),Z4030,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1496 32),(R u112 Z2268 112),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,Z992,Z1749,(R u112 Z2472 112)⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,Z1170,(R u117 Z1895 117),Z2687⟩,⟨⟨(R u6 Z641 6),Z3967,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2074 57),(R u117 Z2836 117)⟩,⟨⟨(R u65 Z826 65),(R Z4052 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1533 u96 96),Z2311,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2432431 ok2432431)
